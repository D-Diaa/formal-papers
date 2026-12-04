/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Variational.JetNoether

import PaperLib.Analysis.Variational.SmoothCutoffTrace
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Local Diffeomorphism Invariance of Higher-Order Euler–Lagrange Equations

Proves under standard Lean axioms that local variational symmetries `(X, U)` of an `n`-th order
Lagrangian `L` on 1D curve jet spaces preserve smooth solutions of the higher-order Euler–Lagrange
equations `Variational.jetEulerOp L u = 0`, together with positive and hypothesis-sharpness
witnesses for higher-order Euler–Lagrange and Noether conservation laws. Bessel–Hagen lifting of
divergence symmetries is developed in `PaperLib.Analysis.Variational.BesselHagen`.

## Main declarations

* `Variational.eulerLagrange_eq_zero_of_variationalSymmetry`: local diffeomorphism invariance of
  the higher-order Euler–Lagrange equations under variational symmetries `(X, U)`.
* `Variational.exists_harmonicOscillator_noether_witness`: energy conservation for the harmonic
  oscillator under time translation (`B = 0`).
* `Variational.exists_secondOrder_noether_witness`: second-order (`n = 2`) Lagrangian extremal and
  conserved Ostrogradsky energy.
* `Variational.exists_variationalSymmetry_eulerLagrange_witness`: scaling diffeomorphism invariance
  via `Variational.eulerLagrange_eq_zero_of_variationalSymmetry`.
-/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Set
open scoped ContDiff Interval Topology

namespace Variational

/-! ### Local diffeomorphism invariance of Euler–Lagrange equations -/

section SymmetryEL

private theorem isInvertible_block_shear {q : ℕ}
    (D : (ℝ × (Fin q → ℝ)) →L[ℝ] (ℝ × (Fin q → ℝ))) {a : ℝ} {u' v' : Fin q → ℝ}
    (hD : Function.Bijective D) (ha : a ≠ 0) (h1 : (D (1, u')).1 = a)
    (h2 : (D (1, u')).2 = a • v') :
    ContinuousLinearMap.IsInvertible
      ((ContinuousLinearMap.snd ℝ ℝ (Fin q → ℝ) -
        (ContinuousLinearMap.fst ℝ ℝ (Fin q → ℝ)).smulRight v').comp
        (D.comp (ContinuousLinearMap.inr ℝ ℝ (Fin q → ℝ)))) := by
  let M : (Fin q → ℝ) →L[ℝ] (Fin q → ℝ) :=
    (ContinuousLinearMap.snd ℝ ℝ (Fin q → ℝ) -
      (ContinuousLinearMap.fst ℝ ℝ (Fin q → ℝ)).smulRight v').comp
      (D.comp (ContinuousLinearMap.inr ℝ ℝ (Fin q → ℝ)))
  have hM_app : ∀ w : Fin q → ℝ, M w = (D (0, w)).2 - (D (0, w)).1 • v' := fun _ ↦ rfl
  have hbij : Function.Bijective M := by
    refine ⟨fun w₁ w₂ hw ↦ ?_, fun y ↦ ?_⟩
    · have hw0 : M (w₁ - w₂) = 0 := by rw [map_sub, hw, sub_self]
      let w := w₁ - w₂
      let c : ℝ := -(D (0, w)).1 / a
      have hvec : D (c, w + c • u') = (0, 0) := by
        have hlin : (c, w + c • u') = c • (1, u') + (0, w) := by
          ext i <;> [simp; (dsimp; ring)]
        rw [hlin, map_add, map_smul]
        ext i
        · simp [c, h1, ha]
        · have hM0 : (D (0, w)).2 - (D (0, w)).1 • v' = 0 := hw0
          have hi := congrFun hM0 i
          simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi
          simp only [Prod.snd_add, Prod.smul_snd, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
            Pi.zero_apply, h2]
          have hca : c * a = -(D (0, w)).1 := by simp [c, ha]
          rw [← mul_assoc, hca]
          linarith [hi]
      have h0 : (c, w + c • u') = (0, 0) := hD.1 (hvec.trans (map_zero D).symm)
      have hc0 : c = 0 := congrArg Prod.fst h0
      exact sub_eq_zero.1 (by simpa [hc0] using congrArg Prod.snd h0)
    · obtain ⟨⟨r, z⟩, hrz⟩ := hD.2 (0, y)
      refine ⟨z - r • u', ?_⟩
      have hlin : (0, z - r • u') = (r, z) - r • (1, u') := by ext <;> simp
      rw [hM_app, hlin, map_sub, map_smul, hrz]
      ext i
      simp [h1, h2, smul_smul]
  exact ⟨(LinearEquiv.ofBijective (M : (Fin q → ℝ) →ₗ[ℝ] (Fin q → ℝ)) hbij).toContinuousLinearEquiv,
    by ext; rfl⟩

private theorem exists_param_inverse_contDiffAt {n : ℕ} {τ : ℝ → ℝ → ℝ}
    {a' b' c δ c₀ d₀ : ℝ} (ha'b' : a' < b') (hc : 0 < c) (hδ : 0 < δ)
    (hτ_cd : ∀ ε ∈ Ioo (-δ) δ, ∀ t ∈ Icc a' b', ContDiffAt ℝ (n + 1 : ℕ) τ.uncurry (ε, t))
    (hτ_deriv : ∀ ε ∈ Ioo (-δ) δ, ∀ t ∈ Icc a' b', c ≤ deriv (τ ε) t)
    (hτ_end : ∀ ε ∈ Ioo (-δ) δ, τ ε a' = c₀ ∧ τ ε b' = d₀) :
    ∃ σ : ℝ → ℝ → ℝ, c₀ < d₀ ∧
      (∀ ε ∈ Ioo (-δ) δ, ∀ s ∈ Icc c₀ d₀, σ ε s ∈ Icc a' b' ∧ τ ε (σ ε s) = s) ∧
      (∀ ε ∈ Ioo (-δ) δ, ∀ t ∈ Icc a' b', σ ε (τ ε t) = t) ∧
      (∀ s ∈ Ioo c₀ d₀, ContDiffAt ℝ (n + 1 : ℕ) σ.uncurry (0, s)) := by
  have hτ_cont : ∀ ε ∈ Ioo (-δ) δ, ContinuousOn (τ ε) (Icc a' b') := fun ε hε t ht ↦
    ((hτ_cd ε hε t ht).continuousAt.comp
      (f := fun s ↦ (ε, s)) (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt
  have hτ_diff : ∀ ε ∈ Ioo (-δ) δ, DifferentiableOn ℝ (τ ε) (interior (Icc a' b')) :=
    fun ε hε t ht ↦
      (((hτ_cd ε hε t (Ioo_subset_Icc_self (interior_Icc (a := a') (b := b') ▸ ht))).comp t
        (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt
        (by exact_mod_cast Nat.succ_ne_zero n)).differentiableWithinAt
  have hmvt : ∀ ε ∈ Ioo (-δ) δ, ∀ t₁ ∈ Icc a' b', ∀ t₂ ∈ Icc a' b', t₁ ≤ t₂ →
      c * (t₂ - t₁) ≤ τ ε t₂ - τ ε t₁ := fun ε hε t₁ ht₁ t₂ ht₂ hle ↦
    (convex_Icc a' b').mul_sub_le_image_sub_of_le_deriv (hτ_cont ε hε) (hτ_diff ε hε)
      (fun t ht ↦ hτ_deriv ε hε t (Ioo_subset_Icc_self (interior_Icc (a := a') (b := b') ▸ ht)))
      t₁ ht₁ t₂ ht₂ hle
  have h0δ : (0 : ℝ) ∈ Ioo (-δ) δ := ⟨neg_lt_zero.2 hδ, hδ⟩
  have hcd_lt : c₀ < d₀ := by
    have hm := hmvt 0 h0δ a' (left_mem_Icc.2 ha'b'.le) b' (right_mem_Icc.2 ha'b'.le) ha'b'.le
    rw [(hτ_end 0 h0δ).1, (hτ_end 0 h0δ).2] at hm
    nlinarith
  have hex : ∀ ε ∈ Ioo (-δ) δ, ∀ s ∈ Icc c₀ d₀, ∃ t ∈ Icc a' b', τ ε t = s := fun ε hε s hs ↦ by
    have himg : Icc c₀ d₀ ⊆ τ ε '' Icc a' b' := by
      rw [← (hτ_end ε hε).1, ← (hτ_end ε hε).2]
      exact intermediate_value_Icc ha'b'.le (hτ_cont ε hε)
    exact himg hs
  let σ : ℝ → ℝ → ℝ := fun ε s ↦
    if h : ε ∈ Ioo (-δ) δ ∧ s ∈ Icc c₀ d₀ then Classical.choose (hex ε h.1 s h.2) else 0
  have hσ_spec : ∀ ε ∈ Ioo (-δ) δ, ∀ s ∈ Icc c₀ d₀, σ ε s ∈ Icc a' b' ∧ τ ε (σ ε s) = s :=
    fun ε hε s hs ↦ by
      have hdef : σ ε s = Classical.choose (hex ε hε s hs) := by
        dsimp only [σ]; split_ifs with h
        · rfl
        · exact absurd ⟨hε, hs⟩ h
      rw [hdef]
      exact Classical.choose_spec (hex ε hε s hs)
  have hσ_left : ∀ ε ∈ Ioo (-δ) δ, ∀ t ∈ Icc a' b', σ ε (τ ε t) = t := fun ε hε t ht ↦ by
    have h1 := hmvt ε hε a' (left_mem_Icc.2 ha'b'.le) t ht ht.1
    have h2 := hmvt ε hε t ht b' (right_mem_Icc.2 ha'b'.le) ht.2
    rw [(hτ_end ε hε).1] at h1
    rw [(hτ_end ε hε).2] at h2
    have h1_nn : 0 ≤ c * (t - a') := mul_nonneg hc.le (sub_nonneg.2 ht.1)
    have h2_nn : 0 ≤ c * (b' - t) := mul_nonneg hc.le (sub_nonneg.2 ht.2)
    have hs : τ ε t ∈ Icc c₀ d₀ := ⟨by linarith, by linarith⟩
    obtain ⟨htσ, hτσ⟩ := hσ_spec ε hε (τ ε t) hs
    rcases le_total (σ ε (τ ε t)) t with hle | hle
    · have hm := hmvt ε hε _ htσ t ht hle; rw [hτσ, sub_self] at hm; nlinarith
    · have hm := hmvt ε hε t ht _ htσ hle; rw [hτσ, sub_self] at hm; nlinarith
  refine ⟨σ, hcd_lt, hσ_spec, hσ_left, fun s hs ↦ ?_⟩
  let t₀ := σ 0 s
  have ht₀_mem : t₀ ∈ Icc a' b' := (hσ_spec 0 h0δ s (Ioo_subset_Icc_self hs)).1
  have ht₀_eq : τ 0 t₀ = s := (hσ_spec 0 h0δ s (Ioo_subset_Icc_self hs)).2
  let Φ : ℝ × ℝ → ℝ × ℝ := fun p ↦ (p.1, τ p.1 p.2)
  have hΦ_cd : ContDiffAt ℝ (n + 1 : ℕ) Φ (0, t₀) :=
    contDiffAt_fst.prodMk (hτ_cd 0 h0δ t₀ ht₀_mem)
  let α : ℝ := fderiv ℝ τ.uncurry (0, t₀) (1, 0)
  let β : ℝ := deriv (τ 0) t₀
  have hβ_ne : β ≠ 0 := (hc.trans_le (hτ_deriv 0 h0δ t₀ ht₀_mem)).ne'
  let Φ'_lin : (ℝ × ℝ) ≃ₗ[ℝ] (ℝ × ℝ) :=
    { toFun := fun p ↦ (p.1, α * p.1 + β * p.2)
      invFun := fun p ↦ (p.1, β⁻¹ * (p.2 - α * p.1))
      left_inv := fun ⟨r, w⟩ ↦ by ext <;> [rfl; (dsimp; field_simp; ring)]
      right_inv := fun ⟨r, y⟩ ↦ by ext <;> [rfl; (dsimp; field_simp; ring)]
      map_add' := fun p q ↦ by ext <;> [rfl; (dsimp; ring)]
      map_smul' := fun r p ↦ by ext <;> [rfl; (dsimp; ring)] }
  let Φ' : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) := Φ'_lin.toContinuousLinearEquiv
  have hΦ_fderiv : HasFDerivAt Φ (Φ' : ℝ × ℝ →L[ℝ] ℝ × ℝ) (0, t₀) := by
    have hτd : HasFDerivAt τ.uncurry (fderiv ℝ τ.uncurry (0, t₀)) (0, t₀) :=
      ((hτ_cd 0 h0δ t₀ ht₀_mem).differentiableAt (by exact_mod_cast Nat.succ_ne_zero n)).hasFDerivAt
    have hβ_eq : (fderiv ℝ τ.uncurry (0, t₀)) (0, 1) = β :=
      (hτd.comp_hasDerivAt t₀ ((hasDerivAt_const t₀ 0).prodMk (hasDerivAt_id t₀))).deriv.symm
    refine (hasFDerivAt_fst.prodMk hτd).congr_fderiv ?_
    ext <;> simp [Φ', Φ'_lin, α, β, hβ_eq]
  have hloc_inv := hΦ_cd.to_localInverse hΦ_fderiv (by exact_mod_cast Nat.succ_ne_zero n)
  have hcont_σ : ContinuousAt (fun p : ℝ × ℝ ↦ (p.1, σ p.1 p.2)) (0, s) := by
    rw [Metric.continuousAt_iff]
    intro ε₀ hε₀
    have hτ_cont_t₀ : ContinuousAt (fun e ↦ τ e t₀) 0 :=
      (hτ_cd 0 h0δ t₀ ht₀_mem).continuousAt.comp (f := fun e ↦ (e, t₀))
        (continuousAt_id.prodMk continuousAt_const)
    obtain ⟨δ₁, hδ₁, hτ_close⟩ := Metric.continuousAt_iff.1 hτ_cont_t₀ (c * ε₀ / 2)
      (by positivity)
    let r := min (min δ δ₁) (min (min (s - c₀) (d₀ - s)) (min (c * ε₀ / 2) ε₀))
    have hr_pos : 0 < r :=
      lt_min (lt_min hδ hδ₁) (lt_min (lt_min (sub_pos.2 hs.1) (sub_pos.2 hs.2))
        (lt_min (by positivity) hε₀))
    refine ⟨r, hr_pos, fun {p} hp ↦ ?_⟩
    rw [Prod.dist_eq, max_lt_iff] at hp
    have hp1_dist : dist p.1 0 < r := hp.1
    have hp1_mem : p.1 ∈ Ioo (-δ) δ := by
      have h : dist p.1 0 < r := hp1_dist
      rw [Real.dist_eq, sub_zero] at h
      exact abs_lt.1 (h.trans_le ((min_le_left _ _).trans (min_le_left _ _)))
    have hp2_mem : p.2 ∈ Icc c₀ d₀ := by
      rw [Real.dist_eq, abs_lt] at hp
      have h2 : |p.2 - s| < min (s - c₀) (d₀ - s) :=
        hp.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))
      exact ⟨by linarith [(abs_lt.1 h2).1, min_le_left (s - c₀) (d₀ - s)],
        by linarith [(abs_lt.1 h2).2, min_le_right (s - c₀) (d₀ - s)]⟩
    have hbound : c * |σ p.1 p.2 - t₀| ≤ |p.2 - τ p.1 t₀| := by
      obtain ⟨htp, hτp⟩ := hσ_spec p.1 hp1_mem p.2 hp2_mem
      rcases le_total (σ p.1 p.2) t₀ with hle | hle
      · have hm := hmvt p.1 hp1_mem _ htp t₀ ht₀_mem hle
        have h_nn : 0 ≤ c * (t₀ - σ p.1 p.2) := mul_nonneg hc.le (sub_nonneg.2 hle)
        rw [hτp] at hm
        rw [abs_of_nonpos (sub_nonpos.2 hle), abs_of_nonpos (sub_nonpos.2 (by linarith)),
          neg_sub, neg_sub]
        linarith
      · have hm := hmvt p.1 hp1_mem t₀ ht₀_mem _ htp hle
        have h_nn : 0 ≤ c * (σ p.1 p.2 - t₀) := mul_nonneg hc.le (sub_nonneg.2 hle)
        rw [hτp] at hm
        rw [abs_of_nonneg (sub_nonneg.2 hle), abs_of_nonneg (sub_nonneg.2 (by linarith))]
        linarith
    have hdist_τ : dist (τ p.1 t₀) s < c * ε₀ / 2 := by
      rw [← ht₀_eq]
      exact hτ_close (hp1_dist.trans_le ((min_le_left _ _).trans (min_le_right _ _)))
    have hdist_s : |p.2 - s| < c * ε₀ / 2 :=
      hp.2.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    have hσ_dist : |σ p.1 p.2 - t₀| < ε₀ := by
      have htri : |p.2 - τ p.1 t₀| < c * ε₀ := by
        have := abs_sub_le p.2 s (τ p.1 t₀)
        rw [Real.dist_eq] at hdist_τ
        linarith [abs_sub_comm s (τ p.1 t₀)]
      nlinarith
    rw [Prod.dist_eq, max_lt_iff]
    have hr_le : r ≤ ε₀ := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    exact ⟨hp1_dist.trans_le hr_le, by simpa [Real.dist_eq] using hσ_dist⟩
  have hG_eq : (fun p : ℝ × ℝ ↦ (p.1, σ p.1 p.2)) =ᶠ[𝓝 (0, s)]
      hΦ_cd.localInverse hΦ_fderiv (by exact_mod_cast Nat.succ_ne_zero n) := by
    have hev_left := (hΦ_cd.hasStrictFDerivAt hΦ_fderiv
      (by exact_mod_cast Nat.succ_ne_zero n)).eventually_left_inverse
    have hΦ_eq : ∀ᶠ p : ℝ × ℝ in 𝓝 (0, s), Φ (p.1, σ p.1 p.2) = p := by
      filter_upwards [(isOpen_Ioo.prod isOpen_Ioo).mem_nhds ⟨h0δ, hs⟩] with p hp
      exact Prod.ext rfl (hσ_spec p.1 hp.1 p.2 (Ioo_subset_Icc_self hp.2)).2
    filter_upwards [hcont_σ.tendsto.eventually hev_left, hΦ_eq] with p hp1 hp2
    calc (p.1, σ p.1 p.2)
        = hΦ_cd.localInverse hΦ_fderiv (by exact_mod_cast Nat.succ_ne_zero n)
            (Φ (p.1, σ p.1 p.2)) := hp1.symm
      _ = hΦ_cd.localInverse hΦ_fderiv (by exact_mod_cast Nat.succ_ne_zero n) p := by rw [hp2]
  have hΦ_pt : Φ (0, t₀) = (0, s) := Prod.ext rfl ht₀_eq
  rw [hΦ_pt] at hloc_inv
  exact contDiffAt_snd.comp (0, s) (hloc_inv.congr_of_eventuallyEq hG_eq)

private theorem pushed_variation_integral_eq {q n : ℕ}
    {L : ℝ × (Fin (n + 1) → Fin q → ℝ) → ℝ}
    {X : ℝ × (Fin q → ℝ) → ℝ} {U : ℝ × (Fin q → ℝ) → (Fin q → ℝ)}
    {u v : ℝ → Fin q → ℝ} {η : ℝ → Fin q → ℝ} {a' b' c' d' c'' d'' : ℝ}
    (ha'b' : a' < b') (hc'c'' : c' < c'') (hd''d' : d'' < d')
    {τ σ : ℝ → ℝ → ℝ} {vε : ℝ → ℝ → Fin q → ℝ} {r δ c : ℝ}
    (hδ_pos : 0 < δ) (hδr : δ ≤ r / 2) (hr_pos : 0 < r) (hc_pos : 0 < c)
    (hτ_def : ∀ ε t, τ ε t = X (t, u t + ε • η t))
    (hτ_deriv_all : ∀ ε ∈ Ioo (-r) r, ∀ t ∈ Icc a' b',
      ContDiffAt ℝ (n + 1 : ℕ) τ.uncurry (ε, t) ∧ c ≤ deriv (τ ε) t)
    (hτ_end : ∀ ε ∈ Ioo (-r) r, τ ε a' = c' ∧ τ ε b' = d')
    (hσ_spec : ∀ ε ∈ Ioo (-r) r, ∀ s ∈ Icc c' d', σ ε s ∈ Icc a' b' ∧ τ ε (σ ε s) = s)
    (hσ_left : ∀ ε ∈ Ioo (-r) r, ∀ t ∈ Icc a' b', σ ε (τ ε t) = t)
    (hvε_def : ∀ ε s, vε ε s =
      if |ε| < δ ∧ s ∈ Ioo c' d' then U (σ ε s, u (σ ε s) + ε • η (σ ε s)) else v s)
    (hvε0 : ∀ s, vε 0 s = v s)
    (hvε_out : ∀ ε s, s ∉ Ioo c'' d'' → vε ε s = v s)
    (hvε_cd : ∀ s ∈ Icc c'' d'', ContDiffAt ℝ (n + 1 : ℕ) vε.uncurry (0, s))
    (hv_cd_Icc : ∀ s ∈ Icc c' d', ContDiffAt ℝ (max (2 * n) (n + 2) : ℕ) v s)
    (hLv_cd_Icc : ∀ s ∈ Icc c' d', ContDiffAt ℝ (n + 1 : ℕ) L (s, jetProlong n v s))
    (hsym_ev : ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ w : ℝ → Fin q → ℝ,
      (∀ t ∈ Ioo a' b', w (X (t, u t + ε • η t)) = U (t, u t + ε • η t)) →
      ∀ t ∈ Ioo a' b',
        L (X (t, u t + ε • η t), jetProlong n w (X (t, u t + ε • η t))) *
          deriv (fun r ↦ X (r, u r + ε • η r)) t =
        L (t, jetProlong n (fun r ↦ u r + ε • η r) t)) :
    (fun ε ↦ ∫ s in c'..d', L (s, jetProlong n (vε ε) s)) =ᶠ[𝓝 (0 : ℝ)]
      fun ε ↦ ∫ t in a'..b', L (t, jetProlong n (fun s ↦ u s + ε • η s) t) := by
  let Gv : ℝ × ℝ → ℝ := fun p ↦ L (p.2, jetProlong n (vε p.1) p.2)
  have hGv_cd : ∀ s ∈ Icc c'' d'', ContDiffAt ℝ 1 Gv (0, s) := fun s hs ↦ by
    have hjet : ContDiffAt ℝ 1 (fun p : ℝ × ℝ ↦ jetProlong n (vε p.1) p.2) (0, s) := by
      rw [contDiffAt_pi]
      intro k
      exact contDiffAt_iteratedDeriv_family k.1 1
        ((hvε_cd s hs).of_le (by exact_mod_cast show 1 + k.1 ≤ n + 1 by omega))
    have hL1 : ContDiffAt ℝ 1 L (s, jetProlong n (vε 0) s) := by
      have hv0 : vε 0 = v := funext hvε0
      rw [hv0]
      exact (hLv_cd_Icc s ⟨hc'c''.le.trans hs.1, hs.2.trans hd''d'.le⟩).of_le
        (show (1 : ℕ∞ω) ≤ (n + 1 : ℕ) by norm_cast; omega)
    exact hL1.comp (0, s) (contDiffAt_snd.prodMk hjet)
  let Wv : Set (ℝ × ℝ) := interior {p : ℝ × ℝ | ContDiffAt ℝ 1 Gv p}
  have hWv_sub : {(0 : ℝ)} ×ˢ Icc c'' d'' ⊆ Wv := fun p hp ↦ by
    rcases hp with ⟨hp0, hs⟩
    rw [Set.mem_singleton_iff] at hp0
    rw [show p = (0, p.2) from Prod.ext hp0 rfl]
    exact mem_interior.2 ⟨{q | ContDiffAt ℝ 1 Gv q}, Subset.rfl,
      isOpen_iff_mem_nhds.2 fun q hq ↦ hq.eventually (by simp), hGv_cd p.2 hs⟩
  obtain ⟨uε_v, _, huo_v, _, h0u_v, hv_v, huv_v⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_Icc isOpen_interior hWv_sub
  filter_upwards [hsym_ev, Ioo_mem_nhds (neg_lt_zero.2 hδ_pos) hδ_pos,
    huo_v.mem_nhds (h0u_v rfl)] with ε hsym_ε hεδ hε_v
  have hεr : ε ∈ Ioo (-r) r := by
    have h1 : |ε| < r / 2 := (abs_lt.2 hεδ).trans_le hδr
    exact abs_lt.1 (h1.trans (half_lt_self hr_pos))
  have hmono : StrictMonoOn (τ ε) (Icc a' b') := strictMonoOn_of_deriv_pos (convex_Icc a' b')
    (fun t ht ↦ ((hτ_deriv_all ε hεr t ht).1.continuousAt.comp
      (f := fun s ↦ (ε, s)) (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt)
    fun t ht ↦ hc_pos.trans_le (hτ_deriv_all ε hεr t (Ioo_subset_Icc_self
      (interior_Icc (a := a') (b := b') ▸ ht))).2
  have hvε_graph : ∀ t ∈ Ioo a' b', vε ε (X (t, u t + ε • η t)) = U (t, u t + ε • η t) :=
    fun t ht ↦ by
      have hmem : τ ε t ∈ Ioo c' d' := by
        have h1 := hmono (left_mem_Icc.2 ha'b'.le) (Ioo_subset_Icc_self ht) ht.1
        have h2 := hmono (Ioo_subset_Icc_self ht) (right_mem_Icc.2 ha'b'.le) ht.2
        rw [(hτ_end ε hεr).1] at h1
        rw [(hτ_end ε hεr).2] at h2
        exact ⟨h1, h2⟩
      rw [← hτ_def ε t, hvε_def]
      split_ifs with hcond
      · rw [hσ_left ε hεr t (Ioo_subset_Icc_self ht)]
      · exact absurd ⟨abs_lt.2 hεδ, hmem⟩ hcond
  have hsym_pt := hsym_ε (vε ε) hvε_graph
  have hτ_d : ∀ t ∈ uIcc a' b', HasDerivAt (τ ε) (deriv (τ ε) t) t := fun t ht ↦ by
    rw [uIcc_of_le ha'b'.le] at ht
    exact (((hτ_deriv_all ε hεr t ht).1.comp t
      (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt
      (by exact_mod_cast Nat.succ_ne_zero n)).hasDerivAt
  have hτ'_cont : ContinuousOn (deriv (τ ε)) (uIcc a' b') := fun t ht ↦ by
    rw [uIcc_of_le ha'b'.le] at ht
    have hcd1 : ContDiffAt ℝ 1 τ.uncurry (ε, t) :=
      (hτ_deriv_all ε hεr t ht).1.of_le (show (1 : ℕ∞ω) ≤ (n + 1 : ℕ) by norm_cast; omega)
    have hfcont : ContinuousAt (fun s ↦ fderiv ℝ τ.uncurry (ε, s) (0, 1)) t :=
      ((hcd1.fderiv_right (m := 0) (by norm_num)).continuousAt.comp (f := fun s ↦ (ε, s))
        (continuousAt_const.prodMk continuousAt_id)).clm_apply continuousAt_const
    have heq : (fun s ↦ fderiv ℝ τ.uncurry (ε, s) (0, 1)) =ᶠ[𝓝 t] deriv (τ ε) := by
      filter_upwards [(continuousAt_const.prodMk continuousAt_id (x := t)).eventually
        (hcd1.eventually (by simp))] with s hs
      exact ((hs.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt s
        ((hasDerivAt_const s ε).prodMk (hasDerivAt_id s))).deriv.symm
    exact (hfcont.congr heq).continuousWithinAt
  have hLvε_cont : ContinuousOn (fun s ↦ L (s, jetProlong n (vε ε) s))
      (τ ε '' uIcc a' b') := by
    have himg : τ ε '' uIcc a' b' = Icc c' d' := by
      rw [uIcc_of_le ha'b'.le]
      refine Subset.antisymm ?_ ?_
      · rintro _ ⟨t, ht, rfl⟩
        rw [← (hτ_end ε hεr).1, ← (hτ_end ε hεr).2]
        exact ⟨hmono.monotoneOn (left_mem_Icc.2 ha'b'.le) ht ht.1,
          hmono.monotoneOn ht (right_mem_Icc.2 ha'b'.le) ht.2⟩
      · intro s hs
        exact ⟨σ ε s, (hσ_spec ε hεr s hs).1, (hσ_spec ε hεr s hs).2⟩
    rw [himg]
    intro s hs
    by_cases hs'' : s ∈ Icc c'' d''
    · have hG1 : ContDiffAt ℝ 1 Gv (ε, s) := interior_subset (huv_v ⟨hε_v, hv_v hs''⟩)
      exact (hG1.continuousAt.comp (f := fun y : ℝ ↦ (ε, y))
        (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt
    · have hcont_v : ContinuousAt (fun y ↦ L (y, jetProlong n v y)) s :=
        (hLv_cd_Icc s hs).continuousAt.comp (f := fun y ↦ (y, jetProlong n v y))
          (continuousAt_id.prodMk (continuousAt_jetProlong n ((hv_cd_Icc s hs).of_le
            (by exact_mod_cast (by omega : n ≤ max (2 * n) (n + 2))))))
      have h_ev : (fun y ↦ L (y, jetProlong n (vε ε) y)) =ᶠ[𝓝 s]
          fun y ↦ L (y, jetProlong n v y) := by
        filter_upwards [(isClosed_Icc.isOpen_compl).mem_nhds hs''] with y hy
        have hvy : vε ε =ᶠ[𝓝 y] v := by
          rw [Filter.EventuallyEq, eventually_nhds_iff]
          exact ⟨(Icc c'' d'')ᶜ, fun z hz ↦ hvε_out ε z fun hm ↦ hz (Ioo_subset_Icc_self hm),
            isClosed_Icc.isOpen_compl, hy⟩
        rw [jetProlong_congr_of_eventuallyEq n hvy]
      exact (hcont_v.congr h_ev.symm).continuousWithinAt
  have hcov := intervalIntegral.integral_comp_mul_deriv' hτ_d hτ'_cont hLvε_cont
  rw [(hτ_end ε hεr).1, (hτ_end ε hεr).2] at hcov
  rw [← hcov]
  have hae : (Ioo a' b' : Set ℝ) =ᵐ[volume] Ι a' b' := by
    rw [uIoc_of_le ha'b'.le]; exact Ioo_ae_eq_Ioc
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [hae.mem_iff] with t ht htI
  dsimp only [Function.comp_apply]
  rw [show τ ε = fun r ↦ X (r, u r + ε • η r) from funext (hτ_def ε)]
  exact hsym_pt t (ht.2 htI)

/-- **Local diffeomorphism invariance of higher-order Euler–Lagrange equations.** If `(X, U)` is
a `C^{n+2}` local diffeomorphism along the graph of `u` mapping `u` to `v` with `X'(t) > 0` and
invertible Jacobian, and `(X, U)` preserves the action form `L dx` along variations `u + ε η`, then
`jetEulerOp L u = 0` on `Ioo a b` implies `jetEulerOp L v (X (t, u t)) = 0` for all `t ∈ Ioo a b`.
-/
theorem eulerLagrange_eq_zero_of_variationalSymmetry {q n : ℕ}
    {L : ℝ × (Fin (n + 1) → Fin q → ℝ) → ℝ}
    {X : ℝ × (Fin q → ℝ) → ℝ} {U : ℝ × (Fin q → ℝ) → (Fin q → ℝ)}
    {u v : ℝ → Fin q → ℝ} {a b : ℝ}
    (hu_cd : ∀ t ∈ Ioo a b, ContDiffAt ℝ (max (2 * n) (n + 2) : ℕ) u t)
    (hv_cd : ∀ t ∈ Ioo a b, ContDiffAt ℝ (max (2 * n) (n + 2) : ℕ) v (X (t, u t)))
    (hX_cd : ∀ t ∈ Ioo a b, ContDiffAt ℝ (n + 2 : ℕ) X (t, u t))
    (hU_cd : ∀ t ∈ Ioo a b, ContDiffAt ℝ (n + 2 : ℕ) U (t, u t))
    (hLu_cd : ∀ t ∈ Ioo a b, ContDiffAt ℝ (n + 1 : ℕ) L (t, jetProlong n u t))
    (hLv_cd : ∀ t ∈ Ioo a b,
      ContDiffAt ℝ (n + 1 : ℕ) L (X (t, u t), jetProlong n v (X (t, u t))))
    (hgraph : ∀ t ∈ Ioo a b, v (X (t, u t)) = U (t, u t))
    (hpos : ∀ t ∈ Ioo a b, 0 < deriv (fun r ↦ X (r, u r)) t)
    (hjac : ∀ t ∈ Ioo a b,
      Function.Bijective (fderiv ℝ (fun p : ℝ × (Fin q → ℝ) ↦ (X p, U p)) (t, u t)))
    (hsym : ∀ a' b' : ℝ, a < a' → a' < b' → b' < b →
      ∀ η : ℝ → Fin q → ℝ, ContDiff ℝ (n + 1 : ℕ) η → HasCompactSupport η →
        tsupport η ⊆ Ioo a' b' →
        ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ vε : ℝ → Fin q → ℝ,
          (∀ t ∈ Ioo a' b', vε (X (t, u t + ε • η t)) = U (t, u t + ε • η t)) →
          ∀ t ∈ Ioo a' b',
            L (X (t, u t + ε • η t), jetProlong n vε (X (t, u t + ε • η t))) *
              deriv (fun r ↦ X (r, u r + ε • η r)) t =
            L (t, jetProlong n (fun r ↦ u r + ε • η r) t))
    (hEL : ∀ t ∈ Ioo a b, ∀ α : Fin q, jetEulerOp L u t α = 0) :
    ∀ t ∈ Ioo a b, ∀ α : Fin q, jetEulerOp L v (X (t, u t)) α = 0 := by
  intro t₀ ht₀ α₀
  obtain ⟨a₀, a', a'', b'', b', b₀, haa₀, ha₀a', ha'a'', ha''t₀, ht₀b'', hb''b', hb'b₀, hb₀b⟩ :
      ∃ a₀ a' a'' b'' b' b₀,
        a < a₀ ∧ a₀ < a' ∧ a' < a'' ∧ a'' < t₀ ∧ t₀ < b'' ∧ b'' < b' ∧ b' < b₀ ∧ b₀ < b :=
    ⟨(3 * a + t₀) / 4, (a + t₀) / 2, (a + 3 * t₀) / 4, (3 * t₀ + b) / 4, (t₀ + b) / 2,
      (t₀ + 3 * b) / 4, by linarith [ht₀.1], by linarith [ht₀.1], by linarith [ht₀.1],
      by linarith [ht₀.1], by linarith [ht₀.2], by linarith [ht₀.2], by linarith [ht₀.2],
      by linarith [ht₀.2]⟩
  have ha''b'' : a'' < b'' := ha''t₀.trans ht₀b''
  have ha'b' : a' < b' := ha'a''.trans (ha''b''.trans hb''b')
  have ha₀b₀ : a₀ < b₀ := ha₀a'.trans (ha'b'.trans hb'b₀)
  let τ₀ : ℝ → ℝ := fun t ↦ X (t, u t)
  have hτ₀_cd : ∀ t ∈ Ioo a b, ContDiffAt ℝ (n + 2 : ℕ) τ₀ t := fun t ht ↦
    (hX_cd t ht).comp t (contDiffAt_id.prodMk ((hu_cd t ht).of_le
      (by exact_mod_cast le_max_right (2 * n) (n + 2))))
  have hτ₀_mono : StrictMonoOn τ₀ (Icc a' b') := by
    refine strictMonoOn_of_deriv_pos (convex_Icc a' b')
      (fun t ht ↦ (hτ₀_cd t ⟨(haa₀.trans ha₀a').trans_le ht.1,
        ht.2.trans_lt (hb'b₀.trans hb₀b)⟩).continuousAt.continuousWithinAt)
      fun t ht ↦ ?_
    rw [interior_Icc] at ht
    exact hpos t ⟨(haa₀.trans ha₀a').trans ht.1, ht.2.trans (hb'b₀.trans hb₀b)⟩
  let c' := τ₀ a'
  let c'' := τ₀ a''
  let d'' := τ₀ b''
  let d' := τ₀ b'
  have hc'c'' : c' < c'' := hτ₀_mono (left_mem_Icc.2 ha'b'.le)
    ⟨ha'a''.le, (ha''b''.trans hb''b').le⟩ ha'a''
  have hc''t₀ : c'' < τ₀ t₀ := hτ₀_mono ⟨ha'a''.le, (ha''b''.trans hb''b').le⟩
    ⟨(ha'a''.trans ha''t₀).le, (ht₀b''.trans hb''b').le⟩ ha''t₀
  have ht₀d'' : τ₀ t₀ < d'' := hτ₀_mono ⟨(ha'a''.trans ha''t₀).le, (ht₀b''.trans hb''b').le⟩
    ⟨(ha'a''.trans ha''b'').le, hb''b'.le⟩ ht₀b''
  have hd''d' : d'' < d' := hτ₀_mono ⟨(ha'a''.trans ha''b'').le, hb''b'.le⟩
    (right_mem_Icc.2 ha'b'.le) hb''b'
  have hc''d'' : c'' < d'' := hc''t₀.trans ht₀d''
  have hc'd' : c' < d' := hc'c''.trans (hc''d''.trans hd''d')
  let Φ : ℝ × (Fin q → ℝ) → ℝ × (Fin q → ℝ) := fun p ↦ (X p, U p)
  let M : ℝ → (Fin q → ℝ) →L[ℝ] (Fin q → ℝ) := fun t ↦
    (ContinuousLinearMap.snd ℝ ℝ (Fin q → ℝ) -
      (ContinuousLinearMap.fst ℝ ℝ (Fin q → ℝ)).smulRight (deriv v (τ₀ t))).comp
      ((fderiv ℝ Φ (t, u t)).comp (ContinuousLinearMap.inr ℝ ℝ (Fin q → ℝ)))
  have hM_inv : ∀ t ∈ Ioo a b, (M t).IsInvertible := fun t ht ↦ by
    have hΦd : DifferentiableAt ℝ Φ (t, u t) :=
      (((hX_cd t ht).prodMk (hU_cd t ht)).of_le (by norm_cast; omega)).differentiableAt one_ne_zero
    have hud : DifferentiableAt ℝ u t :=
      ((hu_cd t ht).of_le (by exact_mod_cast (by omega : 1 ≤ max (2 * n) (n + 2)))).differentiableAt
        one_ne_zero
    have hvd : DifferentiableAt ℝ v (τ₀ t) :=
      ((hv_cd t ht).of_le (by exact_mod_cast (by omega : 1 ≤ max (2 * n) (n + 2)))).differentiableAt
        one_ne_zero
    have hτ₀d : DifferentiableAt ℝ τ₀ t :=
      ((hτ₀_cd t ht).of_le (by exact_mod_cast (by omega : 1 ≤ n + 2))).differentiableAt one_ne_zero
    have hcomp_d : HasDerivAt (fun r ↦ Φ (r, u r))
        (fderiv ℝ Φ (t, u t) (1, deriv u t)) t :=
      hΦd.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id t).prodMk hud.hasDerivAt)
    have h1 : (fderiv ℝ Φ (t, u t) (1, deriv u t)).1 = deriv τ₀ t := by
      have hd := ((hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := Fin q → ℝ)).comp_hasDerivAt t
        hcomp_d).unique hτ₀d.hasDerivAt
      simpa using hd
    have h2 : (fderiv ℝ Φ (t, u t) (1, deriv u t)).2 = deriv τ₀ t • deriv v (τ₀ t) := by
      have hveq : (fun r ↦ v (τ₀ r)) =ᶠ[𝓝 t] fun r ↦ U (r, u r) := by
        filter_upwards [isOpen_Ioo.mem_nhds ht] with r hr
        exact hgraph r hr
      have hvcomp : HasDerivAt (fun r ↦ v (τ₀ r)) (deriv τ₀ t • deriv v (τ₀ t)) t :=
        hvd.hasDerivAt.scomp t hτ₀d.hasDerivAt
      have hUcomp : HasDerivAt (fun r ↦ U (r, u r)) (fderiv ℝ Φ (t, u t) (1, deriv u t)).2 t := by
        convert (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := Fin q → ℝ)).comp_hasDerivAt t hcomp_d <;>
          rfl
      exact hUcomp.unique (hvcomp.congr_of_eventuallyEq hveq.symm)
    exact isInvertible_block_shear (fderiv ℝ Φ (t, u t)) (hjac t ht) (hpos t ht).ne' h1 h2
  have hM_cd : ∀ t ∈ Ioo a b, ContDiffAt ℝ (n + 1 : ℕ) M t := fun t ht ↦ by
    have hΦ_cd : ContDiffAt ℝ (n + 2 : ℕ) Φ (t, u t) := (hX_cd t ht).prodMk (hU_cd t ht)
    have hu_n1 : ContDiffAt ℝ (n + 1 : ℕ) u t :=
      (hu_cd t ht).of_le (by exact_mod_cast (by omega : n + 1 ≤ max (2 * n) (n + 2)))
    have hD_cd : ContDiffAt ℝ (n + 1 : ℕ) (fun s ↦ fderiv ℝ Φ (s, u s)) t :=
      (hΦ_cd.fderiv_right (m := n + 1) (by norm_cast)).comp t (contDiffAt_id.prodMk hu_n1)
    have hv_n2 : ContDiffAt ℝ (n + 2 : ℕ) v (τ₀ t) :=
      (hv_cd t ht).of_le (by exact_mod_cast (by omega : n + 2 ≤ max (2 * n) (n + 2)))
    have hv'_at : ContDiffAt ℝ (n + 1 : ℕ) (deriv v) (τ₀ t) := by
      simpa [Nat.cast_add] using hv_n2.derivWithin (m := n + 1)
        (by exact_mod_cast (by omega : n + 1 + 1 ≤ n + 2))
    have hv'_cd : ContDiffAt ℝ (n + 1 : ℕ) (fun s ↦ deriv v (τ₀ s)) t :=
      hv'_at.comp t ((hτ₀_cd t ht).of_le (by exact_mod_cast (by omega : n + 1 ≤ n + 2)))
    let smulLM : (Fin q → ℝ) →L[ℝ] ((ℝ × (Fin q → ℝ)) →L[ℝ] (Fin q → ℝ)) :=
      (ContinuousLinearMap.smulRightL ℝ (ℝ × (Fin q → ℝ)) (Fin q → ℝ))
        (ContinuousLinearMap.fst ℝ ℝ (Fin q → ℝ))
    exact (contDiffAt_const.sub (smulLM.contDiff.contDiffAt.comp t hv'_cd)).clm_comp
      (hD_cd.clm_comp contDiffAt_const)
  have hτ₀_img : Icc c' d' ⊆ τ₀ '' Icc a' b' := by
    rw [← show τ₀ a' = c' from rfl, ← show τ₀ b' = d' from rfl]
    exact intermediate_value_Icc ha'b'.le
      (fun r hr ↦ (hτ₀_cd r ⟨(haa₀.trans ha₀a').trans_le hr.1,
        hr.2.trans_lt (hb'b₀.trans hb₀b)⟩).continuousAt.continuousWithinAt)
  have hv_cd_Icc : ∀ s ∈ Icc c' d', ContDiffAt ℝ (max (2 * n) (n + 2) : ℕ) v s := fun s hs ↦ by
    obtain ⟨t, ht_Icc, rfl⟩ := hτ₀_img hs
    exact hv_cd t ⟨(haa₀.trans ha₀a').trans_le ht_Icc.1, ht_Icc.2.trans_lt (hb'b₀.trans hb₀b)⟩
  have hLv_cd_Icc : ∀ s ∈ Icc c' d', ContDiffAt ℝ (n + 1 : ℕ) L (s, jetProlong n v s) :=
    fun s hs ↦ by
      obtain ⟨t, ht_Icc, rfl⟩ := hτ₀_img hs
      exact hLv_cd t ⟨(haa₀.trans ha₀a').trans_le ht_Icc.1, ht_Icc.2.trans_lt (hb'b₀.trans hb₀b)⟩
  have hv_cont : ContinuousOn (fun s ↦ jetEulerOp L v s α₀) (Icc c'' d'') := fun s hs ↦
    (continuousAt_jetEulerOp ((hv_cd_Icc s ⟨hc'c''.le.trans hs.1, hs.2.trans hd''d'.le⟩).of_le
      (by exact_mod_cast le_max_left (2 * n) (n + 2)))
      (hLv_cd_Icc s ⟨hc'c''.le.trans hs.1, hs.2.trans hd''d'.le⟩) α₀).continuousWithinAt
  have hzero := TauCeti.eq_zero_on_Icc_of_intervalIntegral_mul_smooth_tsupport_eq_zero
    hc''d'' hv_cont fun ψ hψ hψ_supp hψ_sub ↦ by
    let η : ℝ → Fin q → ℝ := fun t ↦
      if t ∈ Ioo a' b' then ψ (τ₀ t) • (M t).inverse (Pi.single α₀ 1) else 0
    have hψ_out : ∀ s ∉ Ioo c'' d'', ψ s = 0 := fun s hs ↦
      image_eq_zero_of_notMem_tsupport fun hm ↦ hs (hψ_sub hm)
    have hψ_nhds_out : ∀ s ∉ Ioo c'' d'', ψ =ᶠ[𝓝 s] 0 := fun s hs ↦ by
      rw [Filter.EventuallyEq, eventually_nhds_iff]
      exact ⟨(tsupport ψ)ᶜ, fun y hy ↦ image_eq_zero_of_notMem_tsupport hy,
        (isClosed_tsupport ψ).isOpen_compl, fun hm ↦ hs (hψ_sub hm)⟩
    have hη_eq_out : ∀ t ∉ Ioo a'' b'', η t = 0 := fun t ht ↦ by
      dsimp only [η]; split_ifs with ht'
      · have hnot : τ₀ t ∉ Ioo c'' d'' := by
          intro hm
          rcases le_or_gt t a'' with hta | hta
          · exact (hτ₀_mono.monotoneOn ⟨ht'.1.le, ht'.2.le⟩
              ⟨ha'a''.le, (ha''b''.trans hb''b').le⟩ hta).not_gt hm.1
          · have hbt : b'' ≤ t := by_contra fun hlt ↦ ht ⟨hta, not_le.1 hlt⟩
            exact (hτ₀_mono.monotoneOn ⟨(ha'a''.trans ha''b'').le, hb''b'.le⟩
              ⟨ht'.1.le, ht'.2.le⟩ hbt).not_gt hm.2
        simp [hψ_out (τ₀ t) hnot]
      · rfl
    have hη_cd : ContDiff ℝ (n + 1 : ℕ) η := by
      rw [contDiff_iff_contDiffAt]
      intro t
      by_cases ht' : t ∈ Ioo a' b'
      · have ht_Ioo : t ∈ Ioo a b :=
          ⟨(haa₀.trans ha₀a').trans ht'.1, ht'.2.trans (hb'b₀.trans hb₀b)⟩
        have hMinv_cd : ContDiffAt ℝ (n + 1 : ℕ) (fun s ↦ (M s).inverse (Pi.single α₀ 1)) t :=
          ((hM_inv t ht_Ioo).contDiffAt_map_inverse.comp t (hM_cd t ht_Ioo)).clm_apply
            contDiffAt_const
        have hψτ_cd : ContDiffAt ℝ (n + 1 : ℕ) (fun s ↦ ψ (τ₀ s)) t :=
          (hψ.of_le (by simp)).contDiffAt.comp t ((hτ₀_cd t ht_Ioo).of_le (by norm_cast; omega))
        refine (hψτ_cd.smul hMinv_cd).congr_of_eventuallyEq ?_
        filter_upwards [isOpen_Ioo.mem_nhds ht'] with s hs
        dsimp only [η]; split_ifs with h
        · rfl
        · exact absurd hs h
      · have hnot : t ∉ Ioo a'' b'' := fun hm ↦ ht' ⟨ha'a''.trans hm.1, hm.2.trans hb''b'⟩
        by_cases hIcc : t ∈ Icc a'' b''
        · have h_eq_end : t = a'' ∨ t = b'' := by
            rcases eq_or_lt_of_le hIcc.1 with rfl | hlt
            · exact Or.inl rfl
            · exact Or.inr (le_antisymm hIcc.2 (not_lt.1 fun h ↦ hnot ⟨hlt, h⟩))
          have hτ_not : τ₀ t ∉ Ioo c'' d'' := by
            rcases h_eq_end with rfl | rfl
            · exact left_notMem_Ioo
            · exact right_notMem_Ioo
          have ht_Ioo : t ∈ Ioo a b := ⟨(haa₀.trans ha₀a').trans (ha'a''.trans_le hIcc.1),
            (hIcc.2.trans_lt hb''b').trans (hb'b₀.trans hb₀b)⟩
          have h0 : (fun s ↦ ψ (τ₀ s)) =ᶠ[𝓝 t] 0 :=
            (hτ₀_cd t ht_Ioo).continuousAt.eventually (hψ_nhds_out (τ₀ t) hτ_not)
          refine (contDiffAt_const (c := (0 : Fin q → ℝ))).congr_of_eventuallyEq ?_
          filter_upwards [h0] with s (hs : ψ (τ₀ s) = 0)
          dsimp only [η]; split_ifs
          · simp [hs]
          · rfl
        · refine (contDiffAt_const (c := (0 : Fin q → ℝ))).congr_of_eventuallyEq ?_
          filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds hIcc] with s hs
          exact hη_eq_out s fun hm ↦ hs (Ioo_subset_Icc_self hm)
    have hη_supp : HasCompactSupport η :=
      isCompact_Icc.of_isClosed_subset (isClosed_tsupport η)
        (closure_minimal (fun t ht ↦ by_contra fun hn ↦
          absurd (hη_eq_out t fun hm ↦ hn (Ioo_subset_Icc_self hm)) ht) isClosed_Icc)
    have hη_tsupp : tsupport η ⊆ Ioo a' b' :=
      (closure_minimal (fun t ht ↦ by_contra fun hn ↦
        absurd (hη_eq_out t fun hm ↦ hn (Ioo_subset_Icc_self hm)) ht) isClosed_Icc).trans
        (Icc_subset_Ioo ha'a'' hb''b')
    let τ : ℝ → ℝ → ℝ := fun ε t ↦ X (t, u t + ε • η t)
    have hτ_cd0 : ∀ t ∈ Icc a' b', ContDiffAt ℝ (n + 1 : ℕ) τ.uncurry (0, t) := fun t ht ↦ by
      have ht_Ioo : t ∈ Ioo a b :=
        ⟨(haa₀.trans ha₀a').trans_le ht.1, ht.2.trans_lt (hb'b₀.trans hb₀b)⟩
      have harg_cd : ContDiffAt ℝ (n + 1 : ℕ)
          (fun p : ℝ × ℝ ↦ (p.2, u p.2 + p.1 • η p.2)) (0, t) :=
        contDiffAt_snd.prodMk (((hu_cd t ht_Ioo).of_le
          (by exact_mod_cast (by omega : n + 1 ≤ max (2 * n) (n + 2)))).comp (0, t)
          contDiffAt_snd |>.add (contDiffAt_fst.smul (hη_cd.contDiffAt.comp (0, t) contDiffAt_snd)))
      have h_pt : ((0 : ℝ), t).2 = t ∧ u ((0 : ℝ), t).2 + (0 : ℝ) • η ((0 : ℝ), t).2 = u t := by
        simp
      have hX_n1 : ContDiffAt ℝ (n + 1 : ℕ) X
          (((0 : ℝ), t).2, u ((0 : ℝ), t).2 + (0 : ℝ) • η ((0 : ℝ), t).2) := by
        rw [h_pt.1, h_pt.2]
        exact (hX_cd t ht_Ioo).of_le (by exact_mod_cast (by omega : n + 1 ≤ n + 2))
      exact hX_n1.comp (0, t) harg_cd
    have hτ₀_deriv_cont : ContinuousOn (deriv τ₀) (Icc a' b') := fun t ht ↦
      ((hτ₀_cd t ⟨(haa₀.trans ha₀a').trans_le ht.1,
        ht.2.trans_lt (hb'b₀.trans hb₀b)⟩).derivWithin (m := 1)
        (by exact_mod_cast (by omega : 1 + 1 ≤ n + 2))).continuousAt.continuousWithinAt
    obtain ⟨t_min, ht_min, hmin⟩ :=
      isCompact_Icc.exists_isMinOn ⟨a', left_mem_Icc.2 ha'b'.le⟩ hτ₀_deriv_cont
    have hpos_min : 0 < deriv τ₀ t_min := hpos t_min
      ⟨(haa₀.trans ha₀a').trans_le ht_min.1, ht_min.2.trans_lt (hb'b₀.trans hb₀b)⟩
    let c : ℝ := deriv τ₀ t_min / 2
    have hc_pos : 0 < c := half_pos hpos_min
    let Uτ : Set (ℝ × ℝ) := interior {p : ℝ × ℝ | ContDiffAt ℝ (n + 1 : ℕ) τ.uncurry p}
    let Wτ : Set (ℝ × ℝ) := Uτ ∩ {p : ℝ × ℝ | c < fderiv ℝ τ.uncurry p (0, 1)}
    have hWτ_open : IsOpen Wτ := by
      rw [isOpen_iff_mem_nhds]
      intro p ⟨hpU, hpc⟩
      have hpcd : ContDiffAt ℝ (n + 1 : ℕ) τ.uncurry p := interior_subset hpU
      have hle : ((0 : ℕ) + 1 : ℕ∞ω) ≤ (n + 1 : ℕ) := by norm_cast; omega
      have hcont_f : ContinuousAt (fun q : ℝ × ℝ ↦ fderiv ℝ τ.uncurry q (0, 1)) p :=
        (hpcd.fderiv_right hle).continuousAt.clm_apply continuousAt_const
      exact inter_mem (isOpen_interior.mem_nhds hpU) (hcont_f.eventually (lt_mem_nhds hpc))
    have hτ_0 : τ 0 = τ₀ := funext fun r ↦ by simp [τ, τ₀]
    have hWτ_sub : {(0 : ℝ)} ×ˢ Icc a' b' ⊆ Wτ := fun p hp ↦ by
      rcases hp with ⟨hp0, ht⟩
      rw [Set.mem_singleton_iff] at hp0
      rw [show p = (0, p.2) from Prod.ext hp0 rfl]
      have hpU : (0, p.2) ∈ Uτ := mem_interior.2
        ⟨{q | ContDiffAt ℝ (n + 1 : ℕ) τ.uncurry q}, Subset.rfl,
          isOpen_iff_mem_nhds.2 fun q hq ↦ hq.eventually
            (ENat.natCast_ne_top _ ∘ WithTop.coe_inj.1), hτ_cd0 p.2 ht⟩
      have hfd : fderiv ℝ τ.uncurry (0, p.2) (0, 1) = deriv τ₀ p.2 := by
        have h1 := (((hτ_cd0 p.2 ht).differentiableAt
          (by exact_mod_cast Nat.succ_ne_zero n)).hasFDerivAt.comp_hasDerivAt
          p.2 ((hasDerivAt_const p.2 (0 : ℝ)).prodMk (hasDerivAt_id p.2))).deriv
        change deriv (τ 0) p.2 = _ at h1
        rw [hτ_0] at h1
        exact h1.symm
      refine ⟨hpU, ?_⟩
      change c < fderiv ℝ τ.uncurry (0, p.2) (0, 1)
      rw [hfd]
      have hle : deriv τ₀ t_min ≤ deriv τ₀ p.2 := hmin ht
      dsimp only [c]
      linarith
    obtain ⟨uε, vt, huo, _, h0u, hv, huv⟩ :=
      generalized_tube_lemma isCompact_singleton isCompact_Icc hWτ_open hWτ_sub
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.1 (huo.mem_nhds (h0u rfl))
    have hτ_deriv_all : ∀ ε ∈ Ioo (-r) r, ∀ t ∈ Icc a' b',
        ContDiffAt ℝ (n + 1 : ℕ) τ.uncurry (ε, t) ∧ c ≤ deriv (τ ε) t := fun ε hε t ht ↦ by
      have h_mem : (ε, t) ∈ uε ×ˢ vt := ⟨hr_sub (a := ε) (by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]; exact hε), hv ht⟩
      have hpW := huv h_mem
      have hcd : ContDiffAt ℝ (n + 1 : ℕ) τ.uncurry (ε, t) := interior_subset hpW.1
      have hfd : fderiv ℝ τ.uncurry (ε, t) (0, 1) = deriv (τ ε) t :=
        ((hcd.differentiableAt (by exact_mod_cast Nat.succ_ne_zero n)).hasFDerivAt.comp_hasDerivAt
          t ((hasDerivAt_const t ε).prodMk (hasDerivAt_id t))).deriv.symm
      exact ⟨hcd, hfd ▸ hpW.2.le⟩
    have hτ_end : ∀ ε ∈ Ioo (-r) r, τ ε a' = c' ∧ τ ε b' = d' := fun ε _ ↦ by
      simp [τ, τ₀, c', d', hη_eq_out a' (fun hm ↦ ha'a''.not_gt hm.1),
        hη_eq_out b' (fun hm ↦ hb''b'.not_gt hm.2)]
    obtain ⟨σ, _, hσ_spec, hσ_left, hσ_cd⟩ := exists_param_inverse_contDiffAt ha'b' hc_pos hr_pos
      (fun ε hε t ht ↦ (hτ_deriv_all ε hε t ht).1)
      (fun ε hε t ht ↦ (hτ_deriv_all ε hε t ht).2) hτ_end
    let δ := r / 2
    have hδ_pos : 0 < δ := half_pos hr_pos
    let vε : ℝ → ℝ → Fin q → ℝ := fun ε s ↦
      if |ε| < δ ∧ s ∈ Ioo c' d' then U (σ ε s, u (σ ε s) + ε • η (σ ε s)) else v s
    have hσ₀ : ∀ s ∈ Icc c' d', σ 0 s ∈ Icc a' b' ∧ τ₀ (σ 0 s) = s := fun s hs ↦ by
      simpa [hτ_0] using hσ_spec 0 ⟨neg_lt_zero.2 hr_pos, hr_pos⟩ s hs
    have hvε0 : ∀ s, vε 0 s = v s := fun s ↦ by
      dsimp only [vε]; split_ifs with hcond
      · simp only [zero_smul, add_zero]
        obtain ⟨ht_Icc, hτs⟩ := hσ₀ s (Ioo_subset_Icc_self hcond.2)
        rw [← hgraph (σ 0 s) ⟨(haa₀.trans ha₀a').trans_le ht_Icc.1,
          ht_Icc.2.trans_lt (hb'b₀.trans hb₀b)⟩]
        change v (τ₀ (σ 0 s)) = v s
        rw [hτs]
      · rfl
    have hvε_out : ∀ ε : ℝ, ∀ s ∉ Ioo c'' d'', vε ε s = v s := fun ε s hs ↦ by
      dsimp only [vε]; split_ifs with hcond
      · have hεr : ε ∈ Ioo (-r) r := abs_lt.1 (hcond.1.trans (half_lt_self hr_pos))
        obtain ⟨ht_Icc, hτs⟩ := hσ_spec ε hεr s (Ioo_subset_Icc_self hcond.2)
        have hnot_in : σ ε s ∉ Ioo a'' b'' := by
          intro hm
          have hmono : StrictMonoOn (τ ε) (Icc a' b') :=
            strictMonoOn_of_deriv_pos (convex_Icc a' b')
              (fun t ht ↦ ((hτ_deriv_all ε hεr t ht).1.continuousAt.comp
                (f := fun s ↦ (ε, s))
                (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt)
              fun t ht ↦ hc_pos.trans_le (hτ_deriv_all ε hεr t (Ioo_subset_Icc_self
                (interior_Icc (a := a') (b := b') ▸ ht))).2
          have ha''_eq : τ ε a'' = c'' := by simp [τ, τ₀, c'', hη_eq_out a'' left_notMem_Ioo]
          have hb''_eq : τ ε b'' = d'' := by simp [τ, τ₀, d'', hη_eq_out b'' right_notMem_Ioo]
          have hlt1 := hmono ⟨ha'a''.le, (ha''b''.trans hb''b').le⟩ ht_Icc hm.1
          have hlt2 := hmono ht_Icc ⟨(ha'a''.trans ha''b'').le, hb''b'.le⟩ hm.2
          rw [ha''_eq, hτs] at hlt1
          rw [hb''_eq, hτs] at hlt2
          exact hs ⟨hlt1, hlt2⟩
        have hη0 : η (σ ε s) = 0 := hη_eq_out (σ ε s) hnot_in
        have hτ₀_eq : τ₀ (σ ε s) = s := by simpa [τ, τ₀, hη0] using hτs
        simp only [hη0, smul_zero, add_zero]
        rw [← hgraph (σ ε s) ⟨(haa₀.trans ha₀a').trans_le ht_Icc.1,
          ht_Icc.2.trans_lt (hb'b₀.trans hb₀b)⟩]
        change v (τ₀ (σ ε s)) = v s
        rw [hτ₀_eq]
      · rfl
    have hvε_cd : ∀ s ∈ Icc c'' d'', ContDiffAt ℝ (n + 1 : ℕ) vε.uncurry (0, s) := fun s hs ↦ by
      have hs' : s ∈ Ioo c' d' := ⟨hc'c''.trans_le hs.1, hs.2.trans_lt hd''d'⟩
      obtain ⟨ht_Icc, _⟩ := hσ₀ s (Ioo_subset_Icc_self hs')
      have ht_Ioo : σ 0 s ∈ Ioo a b := ⟨(haa₀.trans ha₀a').trans_le ht_Icc.1,
        ht_Icc.2.trans_lt (hb'b₀.trans hb₀b)⟩
      have hU_cd' : ContDiffAt ℝ (n + 1 : ℕ) U (σ 0 s, u (σ 0 s)) :=
        (hU_cd (σ 0 s) ht_Ioo).of_le (by norm_cast; omega)
      have hu_cd' : ContDiffAt ℝ (n + 1 : ℕ) u (σ 0 s) :=
        (hu_cd (σ 0 s) ht_Ioo).of_le (by exact_mod_cast (by omega : n + 1 ≤ max (2 * n) (n + 2)))
      have hσs : ContDiffAt ℝ (n + 1 : ℕ) σ.uncurry (0, s) := hσ_cd s hs'
      have harg_cd : ContDiffAt ℝ (n + 1 : ℕ)
          (fun p : ℝ × ℝ ↦ (σ p.1 p.2, u (σ p.1 p.2) + p.1 • η (σ p.1 p.2))) (0, s) :=
        hσs.prodMk ((hu_cd'.comp (0, s) hσs).add
          (contDiffAt_fst.smul (hη_cd.contDiffAt.comp (0, s) hσs)))
      have h_pt : (σ (0 : ℝ) s, u (σ 0 s) + (0 : ℝ) • η (σ 0 s)) = (σ 0 s, u (σ 0 s)) := by simp
      have hU_cd'' : ContDiffAt ℝ (n + 1 : ℕ) U
          (σ (0 : ℝ) s, u (σ 0 s) + (0 : ℝ) • η (σ 0 s)) := by rw [h_pt]; exact hU_cd'
      refine (hU_cd''.comp (0, s) harg_cd).congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_Ioo.prod isOpen_Ioo).mem_nhds
        ⟨⟨neg_lt_zero.2 hδ_pos, hδ_pos⟩, hs'⟩] with p hp
      dsimp only [Function.uncurry, vε]
      split_ifs with h
      · rfl
      · exact absurd ⟨abs_lt.2 hp.1, hp.2⟩ h
    have hvε_deriv : ∀ s ∈ Icc c'' d'',
        deriv (fun ε ↦ vε ε s) 0 = ψ s • Pi.single α₀ 1 := fun s hs ↦ by
      have hs' : s ∈ Ioo c' d' := ⟨hc'c''.trans_le hs.1, hs.2.trans_lt hd''d'⟩
      obtain ⟨ht_Icc, hτs⟩ := hσ₀ s (Ioo_subset_Icc_self hs')
      let t := σ 0 s
      have ht_Ioo : t ∈ Ioo a b := ⟨(haa₀.trans ha₀a').trans_le ht_Icc.1,
        ht_Icc.2.trans_lt (hb'b₀.trans hb₀b)⟩
      have ht_Ioo' : t ∈ Ioo a' b' := by
        refine ⟨lt_of_le_of_ne ht_Icc.1 ?_, lt_of_le_of_ne ht_Icc.2 ?_⟩
        · rintro rfl; exact hs'.1.ne hτs
        · rintro rfl; exact hs'.2.ne hτs.symm
      have hvε_at : ContDiffAt ℝ 1 vε.uncurry (0, s) :=
        (hvε_cd s hs).of_le (by norm_cast; omega)
      have hτ_at : ContDiffAt ℝ 1 (fun ε ↦ τ ε t) 0 :=
        ((hτ_cd0 t ht_Icc).comp (0 : ℝ) (contDiffAt_id.prodMk contDiffAt_const)).of_le
          (by norm_cast; omega)
      have hτ0_s : τ 0 t = s := by simpa [hτ_0] using hτs
      have hcomp_deriv : HasDerivAt (fun ε : ℝ ↦ vε ε (τ ε t))
          (fderiv ℝ vε.uncurry (0, s) ((1 : ℝ), deriv (fun ε ↦ τ ε t) 0)) 0 := by
        have harg_d : HasDerivAt (fun ε : ℝ ↦ (ε, τ ε t)) ((1 : ℝ), deriv (fun ε ↦ τ ε t) 0) 0 :=
          (hasDerivAt_id (0 : ℝ)).prodMk (hτ_at.differentiableAt one_ne_zero).hasDerivAt
        have hvε_at' : ContDiffAt ℝ 1 vε.uncurry (0, τ 0 t) := by rw [hτ0_s]; exact hvε_at
        have h := (hvε_at'.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt (0 : ℝ) harg_d
        rw [hτ0_s] at h
        convert h; rfl
      have hLHS : fderiv ℝ vε.uncurry (0, s) ((1 : ℝ), deriv (fun ε ↦ τ ε t) 0) =
          deriv (fun ε ↦ vε ε s) 0 + deriv (fun ε ↦ τ ε t) 0 • deriv v s := by
        have hsplit : ((1 : ℝ), deriv (fun ε ↦ τ ε t) 0) =
            ((1 : ℝ), (0 : ℝ)) + deriv (fun ε ↦ τ ε t) 0 • ((0 : ℝ), (1 : ℝ)) := by
          ext <;> simp
        rw [hsplit, map_add, map_smul]
        congr 1
        · exact ((hvε_at.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
            ((hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) s))).deriv.symm
        · congr 1
          have hv_at0 : vε 0 = v := funext hvε0
          have hv_slice : HasDerivAt (vε 0) (fderiv ℝ vε.uncurry (0, s) (0, 1)) s :=
            (hvε_at.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt s
              ((hasDerivAt_const s (0 : ℝ)).prodMk (hasDerivAt_id s))
          rw [hv_at0] at hv_slice
          exact hv_slice.deriv.symm
      have hRHS_eq : (fun ε : ℝ ↦ vε ε (τ ε t)) =ᶠ[𝓝 (0 : ℝ)] fun ε ↦ U (t, u t + ε • η t) := by
        have hτ_open : ∀ᶠ ε in 𝓝 (0 : ℝ), |ε| < δ ∧ τ ε t ∈ Ioo c' d' :=
          (eventually_of_mem (Ioo_mem_nhds (neg_lt_zero.2 hδ_pos) hδ_pos)
            fun _ h ↦ abs_lt.2 h).and
            (hτ_at.continuousAt.eventually (isOpen_Ioo.mem_nhds (by simpa [hτ0_s] using hs')))
        filter_upwards [hτ_open] with ε hε
        have hεr : ε ∈ Ioo (-r) r := abs_lt.1 (hε.1.trans (half_lt_self hr_pos))
        dsimp only [vε]; split_ifs
        rw [hσ_left ε hεr t ht_Icc]
      have hUd : DifferentiableAt ℝ U (t, u t) :=
        ((hU_cd t ht_Ioo).of_le (by exact_mod_cast (by omega : 1 ≤ n + 2))).differentiableAt
          one_ne_zero
      have h_pt : (t, u t + (0 : ℝ) • η t) = (t, u t) := by simp
      have hUd' : DifferentiableAt ℝ U (t, u t + (0 : ℝ) • η t) := by rw [h_pt]; exact hUd
      have hU_deriv : HasDerivAt (fun ε : ℝ ↦ U (t, u t + ε • η t))
          (fderiv ℝ U (t, u t) (0, η t)) 0 := by
        have h1 := hUd'.hasFDerivAt.comp_hasDerivAt (0 : ℝ)
          ((hasDerivAt_const (0 : ℝ) t).prodMk
            (((hasDerivAt_id (0 : ℝ)).smul_const (η t)).const_add (u t)))
        rw [h_pt] at h1
        change HasDerivAt (fun ε : ℝ ↦ U (t, u t + ε • η t))
          (fderiv ℝ U (t, u t) (0, (1 : ℝ) • η t)) 0 at h1
        rwa [one_smul] at h1
      have hXd : DifferentiableAt ℝ X (t, u t) :=
        ((hX_cd t ht_Ioo).of_le (by exact_mod_cast (by omega : 1 ≤ n + 2))).differentiableAt
          one_ne_zero
      have hXd' : DifferentiableAt ℝ X (t, u t + (0 : ℝ) • η t) := by rw [h_pt]; exact hXd
      have hX_deriv : HasDerivAt (fun ε : ℝ ↦ τ ε t) (fderiv ℝ X (t, u t) (0, η t)) 0 := by
        have h1 := hXd'.hasFDerivAt.comp_hasDerivAt (0 : ℝ)
          ((hasDerivAt_const (0 : ℝ) t).prodMk
            (((hasDerivAt_id (0 : ℝ)).smul_const (η t)).const_add (u t)))
        rw [h_pt] at h1
        change HasDerivAt (fun ε : ℝ ↦ τ ε t) (fderiv ℝ X (t, u t) (0, (1 : ℝ) • η t)) 0 at h1
        rwa [one_smul] at h1
      have heq_d := (hcomp_deriv.congr_of_eventuallyEq hRHS_eq.symm).unique hU_deriv
      rw [hLHS, hX_deriv.deriv] at heq_d
      have hM_eq : M t (η t) = fderiv ℝ U (t, u t) (0, η t) -
          fderiv ℝ X (t, u t) (0, η t) • deriv v s := by
        have hΦ_eq : fderiv ℝ Φ (t, u t) (0, η t) =
            (fderiv ℝ X (t, u t) (0, η t), fderiv ℝ U (t, u t) (0, η t)) := by
          rw [(hXd.hasFDerivAt.prodMk hUd.hasFDerivAt).fderiv]; rfl
        simp [M, hΦ_eq, t, hτs]
      obtain ⟨e, he⟩ := hM_inv t ht_Ioo
      have hM_inv_app : M t ((M t).inverse (Pi.single α₀ 1)) = Pi.single α₀ 1 := by
        rw [← he, ContinuousLinearMap.inverse_equiv]
        exact e.apply_symm_apply _
      have hη_app : M t (η t) = ψ s • Pi.single α₀ 1 := by
        dsimp only [η]
        split_ifs
        rw [map_smul, hM_inv_app, hτs]
      calc deriv (fun ε ↦ vε ε s) 0
          = fderiv ℝ U (t, u t) (0, η t) - fderiv ℝ X (t, u t) (0, η t) • deriv v s :=
            eq_sub_of_add_eq heq_d
        _ = M t (η t) := hM_eq.symm
        _ = ψ s • Pi.single α₀ 1 := hη_app
    have hLint_v : IntervalIntegrable (fun s ↦ L (s, jetProlong n v s)) volume c' d' :=
      ContinuousOn.intervalIntegrable fun s hs ↦ by
        rw [uIcc_of_le hc'd'.le] at hs
        have hLv := (hLv_cd_Icc s hs).continuousAt
        have hv_jet := continuousAt_jetProlong n ((hv_cd_Icc s hs).of_le
          (by exact_mod_cast (by omega : n ≤ max (2 * n) (n + 2))))
        exact (hLv.comp (f := fun x ↦ (x, jetProlong n v x))
          (continuousAt_id.prodMk hv_jet)).continuousWithinAt
    have hderiv_v := hasDerivAt_jetAction_family (L := L) hc'c'' hc''d'' hd''d' hvε0 hvε_out
      hvε_cd (fun s hs ↦ (hv_cd_Icc s ⟨hc'c''.le.trans hs.1, hs.2.trans hd''d'.le⟩).of_le
        (by exact_mod_cast le_max_left (2 * n) (n + 2)))
      (fun s hs ↦ hLv_cd_Icc s ⟨hc'c''.le.trans hs.1, hs.2.trans hd''d'.le⟩) hLint_v
    have hderiv_v' : HasDerivAt (fun ε ↦ ∫ s in c'..d', L (s, jetProlong n (vε ε) s))
        (∫ s in c''..d'', jetEulerOp L v s α₀ * ψ s) 0 := by
      refine hderiv_v.congr_deriv (intervalIntegral.integral_congr fun s hs ↦ ?_)
      rw [uIcc_of_le hc''d''.le] at hs
      rw [hvε_deriv s hs]
      simp [Pi.single_apply, mul_comm]
    have hsym_ev := hsym a' b' (haa₀.trans ha₀a') ha'b' (hb'b₀.trans hb₀b) η hη_cd hη_supp hη_tsupp
    have haction_eq := pushed_variation_integral_eq (L := L) (X := X) (U := U) ha'b' hc'c''
      hd''d' hδ_pos le_rfl hr_pos hc_pos (fun _ _ ↦ rfl) hτ_deriv_all hτ_end hσ_spec hσ_left
      (fun _ _ ↦ rfl) hvε0 hvε_out hvε_cd hv_cd_Icc hLv_cd_Icc hsym_ev
    let Fu : ℝ → ℝ → Fin q → ℝ := fun ε t ↦ u t + ε • η t
    have hFu_cd : ∀ t ∈ Icc a' b', ContDiffAt ℝ (n + 1 : ℕ) Fu.uncurry (0, t) := fun t ht ↦ by
      have ht_Ioo : t ∈ Ioo a b :=
        ⟨(haa₀.trans ha₀a').trans_le ht.1, ht.2.trans_lt (hb'b₀.trans hb₀b)⟩
      exact (((hu_cd t ht_Ioo).of_le
        (by exact_mod_cast (by omega : n + 1 ≤ max (2 * n) (n + 2)))).comp (0, t)
        contDiffAt_snd).add (contDiffAt_fst.smul (hη_cd.contDiffAt.comp (0, t) contDiffAt_snd))
    have hLint_u : IntervalIntegrable (fun t ↦ L (t, jetProlong n u t)) volume a₀ b₀ :=
      ContinuousOn.intervalIntegrable fun t ht ↦ by
        rw [uIcc_of_le ha₀b₀.le] at ht
        have ht_Ioo : t ∈ Ioo a b := ⟨haa₀.trans_le ht.1, ht.2.trans_lt hb₀b⟩
        exact ((hLu_cd t ht_Ioo).continuousAt.comp (f := fun x ↦ (x, jetProlong n u x))
          (continuousAt_id.prodMk (continuousAt_jetProlong n ((hu_cd t ht_Ioo).of_le
            (by exact_mod_cast (by omega : n ≤ max (2 * n) (n + 2))))))).continuousWithinAt
    have hderiv_u := hasDerivAt_jetAction_family (L := L) ha₀a' ha'b' hb'b₀
      (fun t ↦ by simp [Fu]) (fun ε t ht ↦ by
        have h0 : η t = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦ ht (hη_tsupp hm)
        simp [Fu, h0])
      hFu_cd (fun t ht ↦ (hu_cd t ⟨(haa₀.trans ha₀a').trans_le ht.1,
        ht.2.trans_lt (hb'b₀.trans hb₀b)⟩).of_le (by exact_mod_cast le_max_left (2 * n) (n + 2)))
      (fun t ht ↦ hLu_cd t ⟨(haa₀.trans ha₀a').trans_le ht.1, ht.2.trans_lt (hb'b₀.trans hb₀b)⟩)
      hLint_u
    have hderiv_u0 : HasDerivAt (fun ε ↦ jetAction L (Fu ε) a₀ b₀) 0 0 := by
      refine hderiv_u.congr_deriv ?_
      have hzero_int : ∀ t ∈ uIcc a' b', ∑ α : Fin q,
          jetEulerOp L u t α * deriv (fun ε ↦ Fu ε t) 0 α = 0 := fun t ht ↦ by
        rw [uIcc_of_le ha'b'.le] at ht
        have ht_Ioo : t ∈ Ioo a b :=
          ⟨(haa₀.trans ha₀a').trans_le ht.1, ht.2.trans_lt (hb'b₀.trans hb₀b)⟩
        exact Finset.sum_eq_zero fun α _ ↦ by rw [hEL t ht_Ioo α, zero_mul]
      rw [intervalIntegral.integral_congr hzero_int, intervalIntegral.integral_zero]
    let Gu : ℝ × ℝ → ℝ := fun p ↦ L (p.2, jetProlong n (Fu p.1) p.2)
    have hGu_cd : ∀ t ∈ Icc a' b', ContDiffAt ℝ 1 Gu (0, t) := fun t ht ↦ by
      have ht_Ioo : t ∈ Ioo a b :=
        ⟨(haa₀.trans ha₀a').trans_le ht.1, ht.2.trans_lt (hb'b₀.trans hb₀b)⟩
      have hjet : ContDiffAt ℝ 1 (fun p : ℝ × ℝ ↦ jetProlong n (Fu p.1) p.2) (0, t) := by
        rw [contDiffAt_pi]
        intro k
        exact contDiffAt_iteratedDeriv_family k.1 1
          ((hFu_cd t ht).of_le (by exact_mod_cast show 1 + k.1 ≤ n + 1 by omega))
      have hL1 : ContDiffAt ℝ 1 L (t, jetProlong n (Fu 0) t) := by
        have hFu0 : Fu 0 = u := funext fun s ↦ by simp [Fu]
        rw [hFu0]
        exact (hLu_cd t ht_Ioo).of_le (show (1 : ℕ∞ω) ≤ (n + 1 : ℕ) by norm_cast; omega)
      exact hL1.comp (0, t) (contDiffAt_snd.prodMk hjet)
    let Wu : Set (ℝ × ℝ) := interior {p : ℝ × ℝ | ContDiffAt ℝ 1 Gu p}
    have hWu_sub : {(0 : ℝ)} ×ˢ uIcc a' b' ⊆ Wu := fun p hp ↦ by
      rcases hp with ⟨hp0, ht⟩
      rw [Set.mem_singleton_iff] at hp0
      rw [uIcc_of_le ha'b'.le] at ht
      rw [show p = (0, p.2) from Prod.ext hp0 rfl]
      exact mem_interior.2 ⟨{q | ContDiffAt ℝ 1 Gu q}, Subset.rfl,
        isOpen_iff_mem_nhds.2 fun q hq ↦ hq.eventually (by simp), hGu_cd p.2 ht⟩
    obtain ⟨uε_u, _, huo_u, _, h0u_u, hv_u, huv_u⟩ :=
      generalized_tube_lemma isCompact_singleton isCompact_uIcc isOpen_interior hWu_sub
    have hFu_split := jetAction_eventuallyEq_subinterval (L := L) (F := Fu) ha₀a' ha'b' hb'b₀
      (fun ε t ht ↦ by
        have h0 : η t = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦ ht (hη_tsupp hm)
        dsimp only [Fu]; rw [h0, smul_zero, add_zero])
      hLint_u (huo_u.mem_nhds (h0u_u rfl))
      fun ε hε ↦ ContinuousOn.intervalIntegrable fun t ht ↦ by
        have hG1 : ContDiffAt ℝ 1 Gu (ε, t) := interior_subset (huv_u ⟨hε, hv_u ht⟩)
        exact (hG1.continuousAt.comp (f := fun y : ℝ ↦ (ε, y))
          (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt
    have hderiv_Fu_mid : HasDerivAt (fun ε ↦ ∫ t in a'..b', L (t, jetProlong n (Fu ε) t)) 0 0 := by
      have hsub := hderiv_u0.sub_const
        ((∫ t in a₀..a', L (t, jetProlong n u t)) + ∫ t in b'..b₀, L (t, jetProlong n u t))
      refine hsub.congr_of_eventuallyEq (hFu_split.mono fun ε hε ↦ ?_)
      exact eq_sub_of_add_eq hε.symm
    exact (hderiv_v'.congr_of_eventuallyEq haction_eq.symm).unique hderiv_Fu_mid
  exact hzero (τ₀ t₀) ⟨hc''t₀.le, ht₀d''.le⟩

end SymmetryEL

/-! ### Positive and sharpness witnesses -/

section Witnesses

private theorem hasFDerivAt_jet_sq_coord {q n : ℕ} (k : Fin (n + 1)) (α : Fin q)
    (z : Fin (n + 1) → Fin q → ℝ) :
    HasFDerivAt (fun w : Fin (n + 1) → Fin q → ℝ ↦ (w k α) ^ 2)
      ((2 * z k α) • ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) α).comp
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ Fin q → ℝ) k))) z := by
  let Lπ : (Fin (n + 1) → Fin q → ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) α).comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ Fin q → ℝ) k)
  have h := (hasDerivAt_pow 2 (z k α)).comp_hasFDerivAt z Lπ.hasFDerivAt
  refine h.congr_fderiv ?_
  ext w
  simp [Lπ, smul_eq_mul, mul_comm]

private theorem jetCoordDeriv_free_kinetic {n : ℕ} (k₀ k : Fin (n + 1)) (t : ℝ)
    (z : Fin (n + 1) → Fin 1 → ℝ) :
    jetCoordDeriv (fun p : ℝ × (Fin (n + 1) → Fin 1 → ℝ) ↦ (1 / 2 : ℝ) * (p.2 k₀ 0) ^ 2)
      t z k 0 = if k = k₀ then z k₀ 0 else 0 := by
  rw [jetCoordDeriv_def, ((hasFDerivAt_jet_sq_coord k₀ 0 z).const_mul (1 / 2 : ℝ)).fderiv]
  by_cases hk : k = k₀
  · subst hk
    simp only [↓reduceIte, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.proj_apply, jetBasis_apply, smul_eq_mul]
    ring
  · have hne : k₀ ≠ k := Ne.symm hk
    simp [jetBasis_apply, hk, hne]

private theorem jetProlong_one_coord_eq {u : ℝ → Fin 1 → ℝ} {t : ℝ} (hu : ContDiffAt ℝ 1 u t) :
    jetProlong 1 u t 1 0 = deriv (fun s ↦ u s 0) t := by
  rw [jetProlong_apply, Fin.val_one, iteratedDeriv_one]
  exact (hasDerivAt_pi.1 (hu.differentiableAt one_ne_zero).hasDerivAt 0).deriv.symm


/-- **Positive witness 1 (Harmonic oscillator).** For `L = (1/2) (u_x^2 - u^2)`, `u(t) = cos t`
solves the Euler–Lagrange equation and time translation `(ξ = 1, φ = 0)` conserves the energy
`noetherCurrent = 1 / 2`. -/
theorem exists_harmonicOscillator_noether_witness :
    ∃ (L : ℝ × (Fin 2 → Fin 1 → ℝ) → ℝ) (ξ : ℝ × (Fin 1 → ℝ) → ℝ)
      (φ : ℝ × (Fin 1 → ℝ) → (Fin 1 → ℝ)) (u : ℝ → Fin 1 → ℝ),
      (∀ t, jetEulerOp L u t 0 = 0) ∧
      (∀ t, prolongVar L ξ φ u t + L (t, jetProlong 1 u t) * deriv (fun s ↦ ξ (s, u s)) t = 0) ∧
      (∀ t, noetherCurrent L ξ φ 0 u t = 1 / 2) := by
  let L : ℝ × (Fin 2 → Fin 1 → ℝ) → ℝ :=
    fun p ↦ (1 / 2 : ℝ) * (p.2 1 0) ^ 2 - (1 / 2 : ℝ) * (p.2 0 0) ^ 2
  let ξ : ℝ × (Fin 1 → ℝ) → ℝ := fun _ ↦ 1
  let φ : ℝ × (Fin 1 → ℝ) → (Fin 1 → ℝ) := fun _ ↦ 0
  let u : ℝ → Fin 1 → ℝ := fun t _ ↦ Real.cos t
  have hcd : ContDiff ℝ 2 u := by rw [contDiff_pi]; intro _; exact Real.contDiff_cos
  have hcoord0 : ∀ t z, jetCoordDeriv L t z 0 0 = -z 0 0 := fun t z ↦ by
    have hd := ((hasFDerivAt_jet_sq_coord 1 0 z).const_mul (1 / 2 : ℝ)).sub
      ((hasFDerivAt_jet_sq_coord 0 0 z).const_mul (1 / 2 : ℝ))
    have hL : (fun w ↦ L (t, w)) =
        (fun w ↦ (1 / 2 : ℝ) * (w 1 0) ^ 2) - fun w ↦ (1 / 2 : ℝ) * (w 0 0) ^ 2 := rfl
    rw [jetCoordDeriv_def, hL, hd.fderiv]
    simp [jetBasis_apply]
  have hcoord1 : ∀ t z, jetCoordDeriv L t z 1 0 = z 1 0 := fun t z ↦ by
    have hd := ((hasFDerivAt_jet_sq_coord 1 0 z).const_mul (1 / 2 : ℝ)).sub
      ((hasFDerivAt_jet_sq_coord 0 0 z).const_mul (1 / 2 : ℝ))
    have hL : (fun w ↦ L (t, w)) =
        (fun w ↦ (1 / 2 : ℝ) * (w 1 0) ^ 2) - fun w ↦ (1 / 2 : ℝ) * (w 0 0) ^ 2 := rfl
    rw [jetCoordDeriv_def, hL, hd.fderiv]
    simp [jetBasis_apply]
  have hu_d1 : ∀ s, deriv (fun r ↦ u r 0) s = -Real.sin s := fun s ↦ (Real.hasDerivAt_cos s).deriv
  have hu1 : ∀ t, jetProlong 1 u t 1 0 = -Real.sin t := fun t ↦ by
    rw [jetProlong_one_coord_eq (hcd.contDiffAt.of_le (by norm_num)), hu_d1 t]
  refine ⟨L, ξ, φ, u, ?_, ?_, ?_⟩
  · intro t
    rw [jetEulerOp_one, hcoord0, jetProlong_zero]
    have h1_eq : (fun s ↦ jetCoordDeriv L s (jetProlong 1 u s) 1 0) = fun s ↦ -Real.sin s :=
      funext fun s ↦ by rw [hcoord1, hu1 s]
    have hd : HasDerivAt (fun s ↦ -Real.sin s) (-Real.cos t) t := (Real.hasDerivAt_sin t).neg
    rw [h1_eq, hd.deriv]
    simp [u]
  · intro t
    have htime : jetTimeDeriv L t (jetProlong 1 u t) = 0 := by simp [jetTimeDeriv_def, L]
    have hQ : (fun s ↦ jetChar ξ φ u s 0) = fun s ↦ Real.sin s := funext fun s ↦ by
      simp [jetChar_def, ξ, φ, hu_d1 s]
    have hcoeff1 : jetProlongCoeff ξ φ u 1 t 0 = 0 := by
      rw [jetProlongCoeff_def, hQ, iteratedDeriv_one]
      have hd1 : deriv Real.sin t = Real.cos t := (Real.hasDerivAt_sin t).deriv
      have hd2 : iteratedDeriv (1 + 1) (fun r ↦ u r 0) t = -Real.cos t := by
        rw [iteratedDeriv_succ', iteratedDeriv_one]
        have hd1_eq : (fun r ↦ deriv (fun x ↦ u x 0) r) = fun r ↦ -Real.sin r := funext hu_d1
        change deriv (fun r ↦ deriv (fun x ↦ u x 0) r) t = -Real.cos t
        rw [hd1_eq]
        exact ((Real.hasDerivAt_sin t).neg).deriv
      rw [hd1, hd2]
      simp [ξ]
    rw [prolongVar_def, htime, Fin.sum_univ_two, Fin.sum_univ_one]
    simp [hcoeff1, ξ, φ]
  · intro t
    rw [noetherCurrent_one, Fin.sum_univ_one, hcoord1, jetChar_def, hu_d1 t, hu1 t]
    simp only [Pi.zero_apply, L, ξ, φ, jetProlong_zero, hu1 t]
    have hsq := Real.sin_sq_add_cos_sq t
    dsimp only [u]
    linarith [hsq]


/-- **Positive witness 3 (Second-order Lagrangian `n = 2`).** For `L = (1/2) u_{xx}^2`,
`u(t) = t^2` solves `jetEulerOp L u = 0` and conserves `noetherCurrent = 2` under time translation.
-/
theorem exists_secondOrder_noether_witness :
    ∃ (L : ℝ × (Fin 3 → Fin 1 → ℝ) → ℝ) (ξ : ℝ × (Fin 1 → ℝ) → ℝ)
      (φ : ℝ × (Fin 1 → ℝ) → (Fin 1 → ℝ)) (u : ℝ → Fin 1 → ℝ),
      (∀ t, jetEulerOp L u t 0 = 0) ∧
      (∀ t, prolongVar L ξ φ u t + L (t, jetProlong 2 u t) * deriv (fun s ↦ ξ (s, u s)) t = 0) ∧
      (∀ t, noetherCurrent L ξ φ 0 u t = 2) := by
  let L : ℝ × (Fin 3 → Fin 1 → ℝ) → ℝ := fun p ↦ (1 / 2 : ℝ) * (p.2 2 0) ^ 2
  let ξ : ℝ × (Fin 1 → ℝ) → ℝ := fun _ ↦ 1
  let φ : ℝ × (Fin 1 → ℝ) → (Fin 1 → ℝ) := fun _ ↦ 0
  let u : ℝ → Fin 1 → ℝ := fun t _ ↦ t ^ 2
  have hcd : ContDiff ℝ 4 u := by rw [contDiff_pi]; intro _; fun_prop
  have hcoord : ∀ t z (k : Fin 3), jetCoordDeriv L t z k 0 = if k = 2 then z 2 0 else 0 :=
    fun t z k ↦ jetCoordDeriv_free_kinetic 2 k t z
  have hu_d1 : ∀ s, deriv (fun r ↦ u r 0) s = 2 * s := fun s ↦ by
    have hd : HasDerivAt (fun r : ℝ ↦ r ^ 2) (2 * s) s := by simpa using hasDerivAt_pow 2 s
    exact hd.deriv
  have hu_d2 : ∀ s, jetProlong 2 u s 2 0 = 2 := fun s ↦ by
    rw [jetProlong_apply, Fin.val_two, ← iteratedDeriv_coord_eq
      (hcd.contDiffAt.of_le (by norm_cast)) 0, iteratedDeriv_succ, iteratedDeriv_one]
    have hd1_eq : (fun r ↦ deriv (fun x ↦ u x 0) r) = fun r ↦ 2 * r := funext hu_d1
    change deriv (fun r ↦ deriv (fun x ↦ u x 0) r) s = 2
    rw [hd1_eq]
    have hd : HasDerivAt (fun r : ℝ ↦ 2 * r) 2 s := by
      simpa using (hasDerivAt_id s).const_mul (2 : ℝ)
    exact hd.deriv
  have h2_eq : (fun s ↦ jetCoordDeriv L s (jetProlong 2 u s) 2 0) = fun _ ↦ 2 :=
    funext fun s ↦ by rw [hcoord, ite_eq_left_iff.2 (fun h ↦ absurd rfl h), hu_d2 s]
  have h1_eq : (fun s ↦ jetCoordDeriv L s (jetProlong 2 u s) 1 0) = fun _ ↦ 0 :=
    funext fun s ↦ by rw [hcoord]; simp
  refine ⟨L, ξ, φ, u, ?_, ?_, ?_⟩
  · intro t
    rw [jetEulerOp_two, hcoord, h1_eq, h2_eq]
    simp
  · intro t
    have htime : jetTimeDeriv L t (jetProlong 2 u t) = 0 := by simp [jetTimeDeriv_def, L]
    have hQ : (fun s ↦ jetChar ξ φ u s 0) = fun s ↦ -2 * s := funext fun s ↦ by
      simp [jetChar_def, ξ, φ, hu_d1 s]
    have hcoeff2 : jetProlongCoeff ξ φ u 2 t 0 = 0 := by
      rw [jetProlongCoeff_def, hQ]
      have hd1 : (fun s : ℝ ↦ deriv (fun r : ℝ ↦ -2 * r) s) = fun _ ↦ -2 := funext fun s ↦ by
        have h : HasDerivAt (fun r : ℝ ↦ -2 * r) (-2) s := by
          simpa using (hasDerivAt_id s).const_mul (-2 : ℝ)
        exact h.deriv
      have hd1' : deriv (fun x : ℝ ↦ -2 * x) = fun _ ↦ (-2 : ℝ) := hd1
      rw [iteratedDeriv_succ', hd1', iteratedDeriv_one]
      have hd3 : iteratedDeriv (2 + 1) (fun s ↦ u s 0) t = 0 := by
        rw [iteratedDeriv_succ', iteratedDeriv_succ', iteratedDeriv_one]
        have hd1_eq : (fun r ↦ deriv (fun x ↦ u x 0) r) = fun r ↦ 2 * r := funext hu_d1
        change deriv (deriv (fun s ↦ deriv (fun r ↦ u r 0) s)) t = 0
        rw [hd1_eq]
        have h2 : (fun s ↦ deriv (fun r : ℝ ↦ 2 * r) s) = fun _ ↦ (2 : ℝ) := funext fun s ↦ by
          have h : HasDerivAt (fun r : ℝ ↦ 2 * r) 2 s := by
            simpa using (hasDerivAt_id s).const_mul (2 : ℝ)
          exact h.deriv
        have h2' : deriv (fun r : ℝ ↦ 2 * r) = fun _ ↦ (2 : ℝ) := h2
        rw [h2', deriv_const']
      simp [ξ, hd3]
    rw [prolongVar_def, htime, Fin.sum_univ_three, Fin.sum_univ_one]
    simp [hcoord, hcoeff2, ξ, φ]
  · intro t
    have hQ : (fun s ↦ jetChar ξ φ u s 0) = fun s ↦ -2 * s := funext fun s ↦ by
      simp [jetChar_def, ξ, φ, hu_d1 s]
    have hQ' : deriv (fun s ↦ jetChar ξ φ u s 0) t = -2 := by
      rw [hQ]
      have h : HasDerivAt (fun r : ℝ ↦ -2 * r) (-2) t := by
        simpa using (hasDerivAt_id t).const_mul (-2 : ℝ)
      exact h.deriv
    rw [noetherCurrent_two_scalar]
    have h1t : jetCoordDeriv L t (jetProlong 2 u t) 1 0 = 0 := congrFun h1_eq t
    have h2t : jetCoordDeriv L t (jetProlong 2 u t) 2 0 = 2 := congrFun h2_eq t
    have hd2t : deriv (fun s ↦ jetCoordDeriv L s (jetProlong 2 u s) 2 0) t = 0 := by
      rw [h2_eq, deriv_const']
    rw [h1t, h2t, hd2t, hQ']
    simp [L, ξ, hu_d2 t]
    ring


/-- **Positive witness 4 (Variational symmetry invariance of Euler–Lagrange equations).** Under
the scaling diffeomorphism `(X, U) = (4x, 2u)`, `L = (1/2) u_x^2` is strictly invariant and
`Variational.eulerLagrange_eq_zero_of_variationalSymmetry` transfers `jetEulerOp L u = 0` to `v`. -/
theorem exists_variationalSymmetry_eulerLagrange_witness :
    ∃ (L : ℝ × (Fin 2 → Fin 1 → ℝ) → ℝ)
      (X : ℝ × (Fin 1 → ℝ) → ℝ) (_U : ℝ × (Fin 1 → ℝ) → (Fin 1 → ℝ))
      (u v : ℝ → Fin 1 → ℝ),
      (∀ t ∈ Ioo (0 : ℝ) 1, jetEulerOp L u t 0 = 0) ∧
      (∀ t ∈ Ioo (0 : ℝ) 1, jetEulerOp L v (X (t, u t)) 0 = 0) := by
  let L : ℝ × (Fin 2 → Fin 1 → ℝ) → ℝ := fun p ↦ (1 / 2 : ℝ) * (p.2 1 0) ^ 2
  let X : ℝ × (Fin 1 → ℝ) → ℝ := fun p ↦ 4 * p.1
  let U : ℝ × (Fin 1 → ℝ) → (Fin 1 → ℝ) := fun p ↦ (2 : ℝ) • p.2
  have hU_eq : ∀ p, U p = (2 : ℝ) • p.2 := fun _ ↦ rfl
  let u : ℝ → Fin 1 → ℝ := fun t _ ↦ t
  let v : ℝ → Fin 1 → ℝ := fun s _ ↦ s / 2
  have hcoord : ∀ t z k, jetCoordDeriv L t z k 0 = if k = 1 then z 1 0 else 0 := fun t z k ↦
    jetCoordDeriv_free_kinetic 1 k t z
  have hEL_u : ∀ t ∈ Ioo (0 : ℝ) 1, jetEulerOp L u t 0 = 0 := fun t _ ↦ by
    have hcd : ContDiff ℝ 1 u := by rw [contDiff_pi]; intro _; fun_prop
    have hu1 : ∀ s, jetProlong 1 u s 1 0 = 1 := fun s ↦ by
      rw [jetProlong_one_coord_eq hcd.contDiffAt]; simp [u]
    have h1_eq : (fun s ↦ jetCoordDeriv L s (jetProlong 1 u s) 1 0) = fun _ ↦ 1 :=
      funext fun s ↦ by rw [hcoord, ite_eq_left_iff.2 (fun h ↦ absurd rfl h), hu1 s]
    rw [jetEulerOp_one, hcoord, h1_eq]
    simp
  have hL_cd : ContDiff ℝ ∞ L := by dsimp [L]; fun_prop
  have hEL_v : ∀ t ∈ Ioo (0 : ℝ) 1, jetEulerOp L v (X (t, u t)) 0 = 0 := fun t ht ↦ by
    refine eulerLagrange_eq_zero_of_variationalSymmetry
      (fun _ _ ↦ (by rw [contDiff_pi]; intro _; fun_prop : ContDiff ℝ ∞ u).contDiffAt.of_le
        (by simp))
      (fun _ _ ↦ (by rw [contDiff_pi]; intro _; fun_prop : ContDiff ℝ ∞ v).contDiffAt.of_le
        (by simp))
      (fun _ _ ↦ (by fun_prop : ContDiff ℝ ∞ X).contDiffAt.of_le (by simp))
      (fun _ _ ↦ (by rw [contDiff_pi]; intro _; fun_prop : ContDiff ℝ ∞ U).contDiffAt.of_le
        (by simp))
      (fun _ _ ↦ hL_cd.contDiffAt.of_le (by simp))
      (fun _ _ ↦ hL_cd.contDiffAt.of_le (by simp))
      (fun r _ ↦ by ext _; simp [X, U, v, u]; ring)
      (fun r _ ↦ by
        have h : HasDerivAt (fun s : ℝ ↦ X (s, u s)) 4 r := by
          simpa [X] using (hasDerivAt_id r).const_mul (4 : ℝ)
        rw [h.deriv]; norm_num)
      (fun r _ ↦ by
        let ΦL : (ℝ × (Fin 1 → ℝ)) ≃L[ℝ] (ℝ × (Fin 1 → ℝ)) :=
          { toFun := fun p ↦ (4 * p.1, (2 : ℝ) • p.2)
            invFun := fun p ↦ ((4 : ℝ)⁻¹ * p.1, (2 : ℝ)⁻¹ • p.2)
            left_inv := fun ⟨a, b⟩ ↦ by
              ext i
              · dsimp; ring
              · dsimp; simp
            right_inv := fun ⟨a, b⟩ ↦ by
              ext i
              · dsimp; ring
              · dsimp; simp
            map_add' := fun a b ↦ by
              ext i
              · dsimp; ring
              · dsimp; ring
            map_smul' := fun c a ↦ by
              ext i
              · dsimp; ring
              · dsimp [smul_eq_mul]; ring
            continuous_toFun := by fun_prop
            continuous_invFun := by fun_prop }
        have hΦ_eq : (fun p : ℝ × (Fin 1 → ℝ) ↦ (X p, U p)) = ΦL := by
          ext p i <;> simp [ΦL, X, hU_eq]
        rw [hΦ_eq, ΦL.hasFDerivAt.fderiv]
        exact ΦL.bijective)
      (fun a' b' _ _ _ η hη _ _ ↦ Eventually.of_forall fun ε vε hvε r hr ↦ by
        have hX' : deriv (fun s ↦ X (s, u s + ε • η s)) r = 4 := by
          have h : HasDerivAt (fun s : ℝ ↦ X (s, u s + ε • η s)) 4 r := by
            simpa [X] using (hasDerivAt_id r).const_mul (4 : ℝ)
          exact h.deriv
        have hcd_uη : ContDiff ℝ 1 (fun s ↦ u s + ε • η s) :=
          (by rw [contDiff_pi]; intro _; fun_prop : ContDiff ℝ 1 u).add
            ((hη.of_le (by norm_num)).const_smul ε)
        have hvε_eq : (fun x ↦ vε x 0) =ᶠ[𝓝 (4 * r)]
            fun x ↦ 2 * (u (x / 4) + ε • η (x / 4)) 0 := by
          have hmem : (fun x : ℝ ↦ x / 4) ⁻¹' Ioo a' b' ∈ 𝓝 (4 * r) :=
            (continuous_id.div_const 4).continuousAt.preimage_mem_nhds
              (isOpen_Ioo.mem_nhds (by simpa [mul_div_cancel_left₀] using hr))
          filter_upwards [hmem] with x hx
          have hx4 : 4 * (x / 4) = x := by ring
          simpa [X, U, hx4] using congrFun (hvε (x / 4) hx) 0
        have hvε_cd : ContDiffAt ℝ 1 vε (4 * r) := by
          rw [contDiffAt_pi]
          intro i; fin_cases i
          have h_arg : ContDiffAt ℝ 1 (fun x ↦ (u (x / 4) + ε • η (x / 4)) 0) (4 * r) := by
            have h0 : ContDiffAt ℝ 1 (fun x ↦ (u x + ε • η x) 0) ((4 * r) / 4) :=
              contDiffAt_pi.1 hcd_uη.contDiffAt 0
            exact h0.comp (4 * r) (contDiffAt_id.div_const 4)
          exact (contDiffAt_const.mul h_arg).congr_of_eventuallyEq hvε_eq
        have hd_vε : deriv vε (4 * r) 0 = (1 / 2 : ℝ) * deriv (fun s ↦ u s + ε • η s) r 0 := by
          have huη_d : HasDerivAt (fun s ↦ (u s + ε • η s) 0)
              (deriv (fun s ↦ u s + ε • η s) r 0) r :=
            hasDerivAt_pi.1 (hcd_uη.differentiable one_ne_zero r).hasDerivAt 0
          have hdiv_d : HasDerivAt (fun x : ℝ ↦ x / 4) (1 / 4) (4 * r) := by
            simpa [div_eq_mul_inv] using (hasDerivAt_id (4 * r)).mul_const ((4 : ℝ)⁻¹)
          have hr4 : (4 * r) / 4 = r := by ring
          have huη_d' : HasDerivAt (fun s ↦ (u s + ε • η s) 0)
              (deriv (fun s ↦ u s + ε • η s) r 0) ((4 * r) / 4) := by
            rw [hr4]; exact huη_d
          have h4d : HasDerivAt (fun x ↦ 2 * (u (x / 4) + ε • η (x / 4)) 0)
              (2 * (deriv (fun s ↦ u s + ε • η s) r 0 * (1 / 4))) (4 * r) := by
            have hcomp := huη_d'.comp (4 * r) hdiv_d
            change HasDerivAt (fun x ↦ (u (x / 4) + ε • η (x / 4)) 0)
              (deriv (fun s ↦ u s + ε • η s) r 0 * (1 / 4)) (4 * r) at hcomp
            exact hcomp.const_mul (2 : ℝ)
          have hvε_0 : deriv (fun x ↦ vε x 0) (4 * r) = deriv vε (4 * r) 0 :=
            (hasDerivAt_pi.1 (hvε_cd.differentiableAt one_ne_zero).hasDerivAt 0).deriv
          rw [← hvε_0, hvε_eq.deriv_eq, h4d.deriv]
          ring
        have hv1 : jetProlong 1 vε (4 * r) 1 0 = deriv vε (4 * r) 0 := by
          rw [jetProlong_one_coord_eq hvε_cd,
            (hasDerivAt_pi.1 (hvε_cd.differentiableAt one_ne_zero).hasDerivAt 0).deriv]
        have hu1 : jetProlong 1 (fun s ↦ u s + ε • η s) r 1 0 =
            deriv (fun s ↦ u s + ε • η s) r 0 := by
          rw [jetProlong_one_coord_eq hcd_uη.contDiffAt,
            (hasDerivAt_pi.1 (hcd_uη.differentiable one_ne_zero r).hasDerivAt 0).deriv]
        simp only [L, X, hX', hv1, hd_vε, hu1]
        ring)
      (fun r hr α ↦ by
        have hα : α = 0 := Subsingleton.elim α 0
        exact hα ▸ hEL_u r hr) t ht 0
  exact ⟨L, X, U, u, v, hEL_u, hEL_v⟩

end Witnesses

end Variational
