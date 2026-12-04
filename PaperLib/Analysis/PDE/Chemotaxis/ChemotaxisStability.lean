/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PDE.Chemotaxis.ClampedInvariantBox

/-!
# Short-Time Lipschitz Difference Stability and Classical Uniqueness

This module proves short-time `C⁰ × W^{1,q}(Ω)` Lipschitz difference stability for smoothly clamped
chemotaxis slab solutions and classical uniqueness on smooth bounded connected domains `Ω ⊆ ℝⁿ`
(`n ≥ 2`, `q > n`, `0 ≤ α`).

## Main results

* `PaperLib.Analysis.PDE.chemotaxis_shortTime_diff_bound`: shared short-time `C⁰ × L^q(∇v)`
  difference absorption inequality for chemotaxis solutions with bounded smooth sensitivity and
  kinetics.
* `PaperLib.Analysis.PDE.clamped_chemotaxis_slab_diff_stability`: short-time `C⁰ × W^{1,q}(Ω)`
  Lipschitz difference stability for `IsClampedChemotaxisSlabSol`.
* `PaperLib.Analysis.PDE.chemotaxis_classical_uniqueness_connected`: uniqueness of classical
  chemotaxis solutions on `closure Ω × [0, T)` with `v₀ ∈ C⁰(closure Ω) ∩ W^{1,q}(Ω)`.

## References

* D. Horstmann and M. Winkler, *Boundedness vs. blow-up in a chemotaxis system*, J. Differential
  Equations 215 (2005), 52–107, Theorem 3.1.
* H. Amann, *Nonhomogeneous linear and quasilinear elliptic and parabolic boundary value problems*,
  in *Function Spaces, Differential Operators and Nonlinear Analysis*, Teubner, 1993, 9–126.
-/

public section

noncomputable section

namespace PaperLib.Analysis.PDE

open Filter MeasureTheory Metric Set TopologicalSpace Topology
open TauCeti TauCeti.ParabolicSpaceTime TauCeti.ParabolicC2HolderSpace
open PaperLib.Analysis.NonlinearParabolicRegularity (
  continuousOnClosureToLp coeFn_continuousOnClosureToLp
  continuousOnClosureVecToLp coeFn_continuousOnClosureVecToLp
  memLp_of_continuousOn_closure smoothingExponent smoothingExponent_lt_one
  duhamelKernelIntegral duhamelKernelIntegral_pos)
open scoped BigOperators ContDiff ENNReal Gradient InnerProductSpace Laplacian NNReal

/-! ### Section 3: Unified Short-Time `C⁰ × W^{1,q}` Difference Bound and Classical Uniqueness -/

section DifferenceAndUniqueness

private lemma dt_eq_of_u_pde {dt dx dv f0 : ℝ} (hpde : dt - dx = -dv + f0) :
    dt = dx - dv + f0 := by linarith

private lemma dt_eq_of_v_pde {dt dx a g0 : ℝ} (hpde : dt - dx + a = g0) :
    dt = dx - a + g0 := by linarith

private lemma cw_flux_combo_le {B K M_gr E_u E_v E_gr : ℝ}
    (hB : 0 ≤ B) (hK : 0 ≤ K) (hMgr : 0 ≤ M_gr)
    (hEu : 0 ≤ E_u) (hEv : 0 ≤ E_v) (hEgr : 0 ≤ E_gr) :
    (K * E_u + B * K * E_v) * M_gr + B * K * E_gr ≤
      ((1 + B) * K * (1 + M_gr)) * (E_u + E_v + E_gr) := by
  have hKM : 0 ≤ K * M_gr := mul_nonneg hK hMgr
  have hBK : 0 ≤ B * K := mul_nonneg hB hK
  have hBKM : 0 ≤ B * K * M_gr := mul_nonneg hBK hMgr
  nlinarith

private lemma prod_le_mul_add_one_add_one {a d : ℝ} (ha : 0 ≤ a) :
    a * d ≤ a * (d + 1) + 1 := by
  nlinarith

/-- **Shared short-time `C⁰ × L^q(∇v)` difference estimate** for any two pairs `(u₁, v₁)` and
`(u₂, v₂)` solving a chemotaxis system with `C³_b` / `C²_b` sensitivity and kinetics `(Ψ, F_k, G_k)`
on `closure Ω × [0, T]`, given uniform bounds `|u₂| ≤ B` and `‖[∇v_i(·, s)]_q‖ ≤ M_gr`. -/
theorem chemotaxis_shortTime_diff_bound {n : ℕ} (hn : 2 ≤ n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : TauCeti.PDE.IsSmoothConnectedDomain Ω)
    {d₁ d₂ α q B K M_gr : ℝ} (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) (hα_nn : 0 ≤ α) (hq : (n : ℝ) < q)
    (hB : 0 ≤ B) (hK_pos : 0 < K) (hMgr : 0 ≤ M_gr)
    {Ψ : ℝ → ℝ} {F_k G_k : ℝ → ℝ → ℝ}
    (hΨ3_cd : ContDiff ℝ 3 Ψ)
    (hFk_cd : ContDiff ℝ 2 (Function.uncurry F_k))
    (hGk_cd : ContDiff ℝ 2 (Function.uncurry G_k))
    (hK_Ψ3 : ∀ k ≤ 3, ∀ s : ℝ, ‖iteratedFDeriv ℝ k Ψ s‖ ≤ K)
    (hK_Fk : ∀ k ≤ 2, ∀ p : ℝ × ℝ, ‖iteratedFDeriv ℝ k (Function.uncurry F_k) p‖ ≤ K)
    (hK_Gk : ∀ k ≤ 2, ∀ p : ℝ × ℝ, ‖iteratedFDeriv ℝ k (Function.uncurry G_k) p‖ ≤ K) :
    ∃ (δ_stab C_stab : ℝ), 0 < δ_stab ∧ δ_stab ≤ 1 ∧ 0 < C_stab ∧
      ∀ {T D₀ : ℝ}, 0 < T → T ≤ δ_stab → 0 ≤ D₀ →
        ∀ {u₁ v₁ u₂ v₂ : EuclideanSpace ℝ (Fin n) → ℝ → ℝ},
          ContinuousOn (Function.uncurry u₁) (closure Ω ×ˢ Icc 0 T) →
          ContinuousOn (Function.uncurry v₁) (closure Ω ×ˢ Icc 0 T) →
          ContinuousOn (Function.uncurry u₂) (closure Ω ×ˢ Icc 0 T) →
          ContinuousOn (Function.uncurry v₂) (closure Ω ×ˢ Icc 0 T) →
          (∀ s ∈ Ioo 0 T, ∀ x ∈ closure Ω,
            ContDiffAt ℝ 2 (fun y ↦ u₁ y s) x ∧ ContDiffAt ℝ 2 (fun y ↦ v₁ y s) x ∧
            ContDiffAt ℝ 2 (fun y ↦ u₂ y s) x ∧ ContDiffAt ℝ 2 (fun y ↦ v₂ y s) x) →
          (∀ s ∈ Ioc 0 T, ∀ x ∈ closure Ω,
            ContDiffAt ℝ 1 (fun y ↦ v₁ y s) x ∧ ContDiffAt ℝ 1 (fun y ↦ v₂ y s) x) →
          ContinuousOn (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ gradient (fun y ↦ u₁ y p.2) p.1)
            (closure Ω ×ˢ Ioo 0 T) →
          ContinuousOn (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ gradient (fun y ↦ u₂ y p.2) p.1)
            (closure Ω ×ˢ Ioo 0 T) →
          ContinuousOn (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ gradient (fun y ↦ v₁ y p.2) p.1)
            (closure Ω ×ˢ Ioc 0 T) →
          ContinuousOn (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ gradient (fun y ↦ v₂ y p.2) p.1)
            (closure Ω ×ˢ Ioc 0 T) →
          ContinuousOn (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ Δ (fun y ↦ u₁ y p.2) p.1)
            (closure Ω ×ˢ Ioo 0 T) →
          ContinuousOn (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ Δ (fun y ↦ v₁ y p.2) p.1)
            (closure Ω ×ˢ Ioo 0 T) →
          ContinuousOn (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ Δ (fun y ↦ u₂ y p.2) p.1)
            (closure Ω ×ˢ Ioo 0 T) →
          ContinuousOn (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ Δ (fun y ↦ v₂ y p.2) p.1)
            (closure Ω ×ˢ Ioo 0 T) →
          (∀ x ∈ frontier Ω, ∀ s ∈ Ioo 0 T, ∀ ν, TauCeti.PDE.HasInwardUnitNormalAt Ω ν x →
            ⟪gradient (fun y ↦ u₁ y s) x, ν⟫_ℝ = 0 ∧ ⟪gradient (fun y ↦ v₁ y s) x, ν⟫_ℝ = 0 ∧
            ⟪gradient (fun y ↦ u₂ y s) x, ν⟫_ℝ = 0 ∧ ⟪gradient (fun y ↦ v₂ y s) x, ν⟫_ℝ = 0) →
          (∀ x ∈ Ω, ∀ s ∈ Ioo 0 T,
            HasDerivAt (u₁ x) (d₁ * Δ (fun y ↦ u₁ y s) x -
              TauCeti.PDE.divVec (fun y ↦ (u₁ y s * Ψ (v₁ y s)) •
                gradient (fun z ↦ v₁ z s) y) x + F_k (u₁ x s) (v₁ x s)) s ∧
            HasDerivAt (v₁ x) (d₂ * Δ (fun y ↦ v₁ y s) x - α * v₁ x s + G_k (u₁ x s) (v₁ x s)) s ∧
            HasDerivAt (u₂ x) (d₁ * Δ (fun y ↦ u₂ y s) x -
              TauCeti.PDE.divVec (fun y ↦ (u₂ y s * Ψ (v₂ y s)) •
                gradient (fun z ↦ v₂ z s) y) x + F_k (u₂ x s) (v₂ x s)) s ∧
            HasDerivAt (v₂ x) (d₂ * Δ (fun y ↦ v₂ y s) x - α * v₂ x s + G_k (u₂ x s) (v₂ x s)) s) →
          (∀ x ∈ closure Ω, ∀ s ∈ Icc 0 T, |u₂ x s| ≤ B) →
          (∀ s ∈ Ioc 0 T,
            ‖continuousOnClosureVecToLp Ω (ENNReal.ofReal q)
              (gradient (fun y ↦ v₁ y s))‖ ≤ M_gr ∧
            ‖continuousOnClosureVecToLp Ω (ENNReal.ofReal q)
              (gradient (fun y ↦ v₂ y s))‖ ≤ M_gr) →
          MemDomainW1p Ω (ENNReal.ofReal q) (fun x ↦ v₁ x 0 - v₂ x 0) →
          (∀ x ∈ closure Ω, |u₁ x 0 - u₂ x 0| ≤ D₀ ∧ |v₁ x 0 - v₂ x 0| ≤ D₀) →
          (domainW1pENorm Ω (ENNReal.ofReal q) (fun x ↦ v₁ x 0 - v₂ x 0)).toReal ≤ D₀ →
          (∀ x ∈ closure Ω, ∀ s ∈ Icc 0 T,
            |u₁ x s - u₂ x s| ≤ C_stab * D₀ ∧ |v₁ x s - v₂ x s| ≤ C_stab * D₀) ∧
          (∀ s ∈ Ioc 0 T,
            ‖continuousOnClosureVecToLp Ω (ENNReal.ofReal q)
              (gradient (fun y ↦ v₁ y s - v₂ y s))‖ ≤ C_stab * D₀) := by
  have hΩb := hΩ.isSmoothBoundedDomain
  have hΩ_ne : Ω.Nonempty := (TauCeti.PDE.isSmoothConnectedDomain_iff.mp hΩ).2.nonempty
  have hq1 : 1 ≤ q := by
    have h2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hΨ_cd : ContDiff ℝ 2 Ψ := hΨ3_cd.of_le (by norm_num)
  obtain ⟨hDΨ_cd, _⟩ := deriv_contDiff2_and_bound hΨ3_cd hK_Ψ3
  obtain ⟨hΨ_bd0, hΨ_lip, -⟩ := c2_lip_and_second_diff hΨ_cd hK_pos.le
    fun k hk s ↦ hK_Ψ3 k (by omega) s
  obtain ⟨-, hFk_lip, -⟩ := c2_lip_and_second_diff hFk_cd hK_pos.le hK_Fk
  obtain ⟨-, hGk_lip, -⟩ := c2_lip_and_second_diff hGk_cd hK_pos.le hK_Gk
  obtain ⟨lam₁_u, C_div, -, hCdiv_pos, hDuh_u⟩ := linf_duhamel_div_forcing_bound hn hΩ hq
  obtain ⟨lam₁_v, C_div_v, -, _, hDuh_v_linf⟩ := linf_duhamel_div_forcing_bound hn hΩ hq
  obtain ⟨lam₁_g, C_init, C_forc, -, hCinit_pos, hCforc_pos, hDuh_v_lq⟩ :=
    lq_grad_duhamel_scalar_forcing_bound hn hΩ hq
  set β : ℝ := smoothingExponent n q
  have hβ_lt1 : β < 1 := smoothingExponent_lt_one hq
  have h1mβ : 0 < 1 - β := sub_pos.mpr hβ_lt1
  let C_vol : ℝ := max 1 ((volume Ω).toReal ^ (1 / q))
  have hCvol_pos : 0 < C_vol := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let C_W : ℝ := (1 + B) * K * (1 + M_gr)
  have hCW_pos : 0 < C_W := by dsimp [C_W]; positivity
  let A_lin : ℝ := C_div * C_W + 2 * K + C_forc * C_vol * K + 1
  have hAlin_pos : 0 < A_lin := by dsimp [A_lin]; positivity
  let A_sq : ℝ := 2 * C_forc * C_vol * K * (d₂ ^ (-(1 / 2 : ℝ)) + 1) + 1
  have hAsq_pos : 0 < A_sq := by dsimp [A_sq]; positivity
  let A_pow : ℝ := C_div * C_W * (d₁ ^ (-β) + 1) + 1
  have hApow_pos : 0 < A_pow := by dsimp [A_pow]; positivity
  let δ_stab : ℝ := min 1 (min (1 / (6 * A_lin))
    (min ((1 / (6 * A_sq)) ^ (2 : ℝ)) (((1 - β) / (6 * A_pow)) ^ ((1 - β)⁻¹))))
  have hδ_pos : 0 < δ_stab := lt_min zero_lt_one (lt_min (by positivity)
    (lt_min (Real.rpow_pos_of_pos (by positivity) _) (Real.rpow_pos_of_pos (by positivity) _)))
  have hδ_le1 : δ_stab ≤ 1 := min_le_left _ _
  let C_stab : ℝ := 2 * (2 + C_init)
  have hCstab_pos : 0 < C_stab := by dsimp [C_stab]; positivity
  refine ⟨δ_stab, C_stab, hδ_pos, hδ_le1, hCstab_pos, ?_⟩
  intro T D₀ hT hT_le hD₀ u₁ v₁ u₂ v₂
    hu₁_c hv₁_c hu₂_c hv₂_c hcd2 hcd1_v hgu₁ hgu₂ hgv₁ hgv₂ hlu₁ hlv₁ hlu₂ hlv₂
    hbc hpde hu₂_B hMgr_bd hdv₀_mem hD₀_c0 hD₀_w1q
  let du : EuclideanSpace ℝ (Fin n) → ℝ → ℝ := fun x s ↦ u₁ x s - u₂ x s
  let dv : EuclideanSpace ℝ (Fin n) → ℝ → ℝ := fun x s ↦ v₁ x s - v₂ x s
  have hdu_c : ContinuousOn (Function.uncurry du) (closure Ω ×ˢ Icc 0 T) := hu₁_c.sub hu₂_c
  have hdv_c : ContinuousOn (Function.uncurry dv) (closure Ω ×ˢ Icc 0 T) := hv₁_c.sub hv₂_c
  obtain ⟨x₀_ne, hx₀_ne⟩ := hΩ_ne
  obtain ⟨⟨xu, tu⟩, ⟨hxu, htu⟩, hmax_du⟩ :=
    (hΩb.isCompact_closure.prod isCompact_Icc).exists_isMaxOn
      ⟨(x₀_ne, 0), subset_closure hx₀_ne, left_mem_Icc.mpr hT.le⟩ hdu_c.abs
  obtain ⟨⟨xv, tv⟩, ⟨hxv, htv⟩, hmax_dv⟩ :=
    (hΩb.isCompact_closure.prod isCompact_Icc).exists_isMaxOn
      ⟨(x₀_ne, 0), subset_closure hx₀_ne, left_mem_Icc.mpr hT.le⟩ hdv_c.abs
  dsimp only at hxu htu hxv htv
  set E_u : ℝ := |du xu tu|
  set E_v : ℝ := |dv xv tv|
  have hEu_nn : 0 ≤ E_u := abs_nonneg _
  have hEv_nn : 0 ≤ E_v := abs_nonneg _
  have hdu_le : ∀ x ∈ closure Ω, ∀ s ∈ Icc 0 T, |du x s| ≤ E_u :=
    fun x hx s hs ↦ hmax_du (⟨hx, hs⟩ : (x, s) ∈ closure Ω ×ˢ Icc 0 T)
  have hdv_le : ∀ x ∈ closure Ω, ∀ s ∈ Icc 0 T, |dv x s| ≤ E_v :=
    fun x hx s hs ↦ hmax_dv (⟨hx, hs⟩ : (x, s) ∈ closure Ω ×ˢ Icc 0 T)
  have hdv_grad_eq : ∀ s ∈ Ioc 0 T, ∀ x ∈ closure Ω,
      gradient (fun y ↦ dv y s) x =
        gradient (fun y ↦ v₁ y s) x - gradient (fun y ↦ v₂ y s) x := fun s hs x hx ↦
    TauCeti.gradient_sub ((hcd1_v s hs x hx).1.differentiableAt one_ne_zero)
      ((hcd1_v s hs x hx).2.differentiableAt one_ne_zero)
  have hdv_grad_c : ∀ s ∈ Ioc 0 T, ContinuousOn (gradient (fun y ↦ dv y s)) (closure Ω) :=
    fun s hs ↦
      ((hgv₁.comp (continuousOn_id.prodMk continuousOn_const) fun x hx ↦ ⟨hx, hs⟩).sub
        (hgv₂.comp (continuousOn_id.prodMk continuousOn_const) fun x hx ↦ ⟨hx, hs⟩)).congr
        fun x hx ↦ hdv_grad_eq s hs x hx
  let gr_fn : ℝ → ℝ := fun s ↦
    ‖continuousOnClosureVecToLp Ω (ENNReal.ofReal q) (gradient (fun y ↦ dv y s))‖
  have hgr_ne : (gr_fn '' Ioc 0 T).Nonempty := ⟨gr_fn T, ⟨T, right_mem_Ioc.mpr hT, rfl⟩⟩
  have hgr_bdd : BddAbove (gr_fn '' Ioc 0 T) := by
    refine ⟨2 * M_gr, ?_⟩
    rintro _ ⟨s, hs, rfl⟩
    have hneg_c : ContinuousOn (fun x ↦ -gradient (fun y ↦ v₂ y s) x) (closure Ω) :=
      (hgv₂.comp (continuousOn_id.prodMk continuousOn_const) fun x hx ↦ ⟨hx, hs⟩).neg
    have hgv₁_s : ContinuousOn (gradient (fun y ↦ v₁ y s)) (closure Ω) :=
      (hgv₁.comp (continuousOn_id.prodMk continuousOn_const) fun x hx ↦ ⟨hx, hs⟩).congr
        fun _ _ ↦ rfl
    have htri := norm_continuousOnClosureVecToLp_add_le hΩb hq1
      hgv₁_s hneg_c (hdv_grad_c s hs)
      (fun x hx ↦ by rw [hdv_grad_eq s hs x (subset_closure hx), sub_eq_add_neg])
    have hneg_norm : ‖continuousOnClosureVecToLp Ω (ENNReal.ofReal q)
        (fun x ↦ -gradient (fun y ↦ v₂ y s) x)‖ ≤
        ‖continuousOnClosureVecToLp Ω (ENNReal.ofReal q)
          (gradient (fun y ↦ v₂ y s))‖ :=
      (norm_continuousOnClosureVecToLp_pointwise_le hΩb hq1 zero_le_one hneg_c
        ((hgv₂.comp (continuousOn_id.prodMk continuousOn_const) fun x hx ↦ ⟨hx, hs⟩).congr
          fun _ _ ↦ rfl)
        fun x _ ↦ by simp).trans_eq (one_mul _)
    dsimp only [gr_fn]
    linarith [(hMgr_bd s hs).1, (hMgr_bd s hs).2, htri, hneg_norm]
  set E_gr : ℝ := sSup (gr_fn '' Ioc 0 T)
  have hEgr_nn : 0 ≤ E_gr := by
    have : Fact (1 ≤ ENNReal.ofReal q) := ⟨ENNReal.one_le_ofReal.mpr hq1⟩
    exact le_trans (b := gr_fn T) (by dsimp only [gr_fn]; exact norm_nonneg _)
      (le_csSup hgr_bdd ⟨T, right_mem_Ioc.mpr hT, rfl⟩)
  have hgr_le : ∀ s ∈ Ioc 0 T, gr_fn s ≤ E_gr := fun s hs ↦ le_csSup hgr_bdd ⟨s, hs, rfl⟩
  set E_tot : ℝ := E_u + E_v + E_gr
  have hEtot_nn : 0 ≤ E_tot := by positivity
  -- Reaction Lipschitz differences: `|F_k(u₁, v₁) - F_k(u₂, v₂)| ≤ K * (E_u + E_v)` (and `G_k`).
  let HF_diff : EuclideanSpace ℝ (Fin n) → ℝ → ℝ := fun x s ↦
    F_k (u₁ x s) (v₁ x s) - F_k (u₂ x s) (v₂ x s)
  let HG_diff : EuclideanSpace ℝ (Fin n) → ℝ → ℝ := fun x s ↦
    G_k (u₁ x s) (v₁ x s) - G_k (u₂ x s) (v₂ x s)
  have hHF_c : ContinuousOn (Function.uncurry HF_diff) (closure Ω ×ˢ Icc 0 T) :=
    (hFk_cd.continuous.comp_continuousOn (hu₁_c.prodMk hv₁_c)).sub
      (hFk_cd.continuous.comp_continuousOn (hu₂_c.prodMk hv₂_c))
  have hHG_c : ContinuousOn (Function.uncurry HG_diff) (closure Ω ×ˢ Icc 0 T) :=
    (hGk_cd.continuous.comp_continuousOn (hu₁_c.prodMk hv₁_c)).sub
      (hGk_cd.continuous.comp_continuousOn (hu₂_c.prodMk hv₂_c))
  have hHF_bd : ∀ x ∈ closure Ω, ∀ s ∈ Icc 0 T, |HF_diff x s| ≤ K * (E_u + E_v) :=
    fun x hx s hs ↦ by
      have h1 := hFk_lip.dist_le_mul (u₁ x s, v₁ x s) (u₂ x s, v₂ x s)
      rw [Real.dist_eq, Prod.dist_eq, Real.dist_eq, Real.dist_eq] at h1
      have hm : max |du x s| |dv x s| ≤ E_u + E_v :=
        max_le ((hdu_le x hx s hs).trans (by linarith only [hEv_nn]))
          ((hdv_le x hx s hs).trans (by linarith only [hEu_nn]))
      exact h1.trans (mul_le_mul_of_nonneg_left hm hK_pos.le)
  have hHG_bd : ∀ x ∈ closure Ω, ∀ s ∈ Icc 0 T, |HG_diff x s| ≤ K * (E_u + E_v) :=
    fun x hx s hs ↦ by
      have h1 := hGk_lip.dist_le_mul (u₁ x s, v₁ x s) (u₂ x s, v₂ x s)
      rw [Real.dist_eq, Prod.dist_eq, Real.dist_eq, Real.dist_eq] at h1
      have hm : max |du x s| |dv x s| ≤ E_u + E_v :=
        max_le ((hdu_le x hx s hs).trans (by linarith only [hEv_nn]))
          ((hdv_le x hx s hs).trans (by linarith only [hEu_nn]))
      exact h1.trans (mul_le_mul_of_nonneg_left hm hK_pos.le)
  have hdu_lap_eq : ∀ s ∈ Ioo 0 T, ∀ x ∈ closure Ω,
      Δ (fun y ↦ du y s) x = Δ (fun y ↦ u₁ y s) x - Δ (fun y ↦ u₂ y s) x := fun s hs x hx ↦
    (hcd2 s hs x hx).1.laplacian_sub (hcd2 s hs x hx).2.2.1
  have hdv_lap_eq : ∀ s ∈ Ioo 0 T, ∀ x ∈ closure Ω,
      Δ (fun y ↦ dv y s) x = Δ (fun y ↦ v₁ y s) x - Δ (fun y ↦ v₂ y s) x := fun s hs x hx ↦
    (hcd2 s hs x hx).2.1.laplacian_sub (hcd2 s hs x hx).2.2.2
  -- Bound 1: `E_v ≤ D₀ + K * T * E_tot`.
  have hEv_ineq : E_v ≤ D₀ + K * T * E_tot := by
    rcases htv.1.eq_or_lt with htv0 | htv_pos
    · have h0 : E_v ≤ D₀ := by dsimp [E_v]; rw [← htv0]; exact (hD₀_c0 xv hxv).2
      have hnn := mul_nonneg (mul_nonneg hK_pos.le hT.le) hEtot_nn
      linarith only [h0, hnn]
    · have hsub_oo : Ioo 0 tv ⊆ Ioo 0 T := fun s hs ↦ ⟨hs.1, hs.2.trans_le htv.2⟩
      have hdiv0 : ∀ y : EuclideanSpace ℝ (Fin n),
          TauCeti.PDE.divVec (fun _ : EuclideanSpace ℝ (Fin n) ↦
            (0 : EuclideanSpace ℝ (Fin n))) y = 0 := fun y ↦ by
        change TauCeti.PDE.divVec 0 y = 0
        simpa using TauCeti.PDE.divVec_eq_sum_single (F := 0) (differentiableAt_const (x := y) 0)
      have hraw := hDuh_v_linf hd₂ hα_nn htv_pos hD₀ le_rfl
        (mul_nonneg hK_pos.le (add_nonneg hEu_nn hEv_nn))
        (w := dv) (H := HG_diff) (W := fun _ _ ↦ (0 : EuclideanSpace ℝ (Fin n)))
        (hdv_c.mono (prod_mono Subset.rfl (Icc_subset_Icc_right htv.2)))
        (fun s hs x hx ↦ (hcd2 s (hsub_oo hs) x hx).2.1.sub (hcd2 s (hsub_oo hs) x hx).2.2.2)
        (((hlv₁.sub hlv₂).mono (prod_mono Subset.rfl hsub_oo)).congr fun z hz ↦
          hdv_lap_eq z.2 (hsub_oo hz.2) z.1 hz.1)
        (fun x hx s hs ν hν ↦ by
          rw [hdv_grad_eq s ⟨hs.1, (hsub_oo hs).2.le⟩ x (frontier_subset_closure hx),
            inner_sub_left, (hbc x hx s (hsub_oo hs) ν hν).2.1,
            (hbc x hx s (hsub_oo hs) ν hν).2.2.2, sub_self])
        continuousOn_const (fun _ _ _ _ ↦ contDiffAt_const)
        ((continuousOn_const (c := (0 : ℝ))).congr fun z _ ↦ hdiv0 z.1)
        (fun _ _ _ _ _ _ ↦ by simp)
        (hHG_c.mono (prod_mono Subset.rfl fun s hs ↦ ⟨hs.1.le, (hsub_oo hs).2.le⟩))
        (fun x hx s hs ↦ by
          have hs_oo := hsub_oo hs
          refine ((hpde x hx s hs_oo).2.1.sub (hpde x hx s hs_oo).2.2.2).congr_deriv ?_
          rw [hdv_lap_eq s hs_oo x (subset_closure hx), hdiv0 x]
          dsimp only [dv, HG_diff]; ring)
        (fun x hx ↦ (hD₀_c0 x hx).2)
        (fun _ _ ↦ by
          have h0 : continuousOnClosureVecToLp Ω (ENNReal.ofReal q)
              (fun _ ↦ (0 : EuclideanSpace ℝ (Fin n))) = 0 := by
            rw [Lp.ext_iff]
            exact (coeFn_continuousOnClosureVecToLp hΩb.isOpen.measurableSet
              hΩb.isBounded _ continuousOn_const).trans (Lp.coeFn_zero _ _ _).symm
          rw [h0]; simp)
        (fun x hx s hs ↦ hHG_bd x hx s ⟨hs.1.le, (hsub_oo hs).2.le⟩)
        xv hxv
      have hm1 : K * (E_u + E_v) * tv ≤ K * T * E_tot := by
        have h1 : E_u + E_v ≤ E_tot := by dsimp [E_tot]; linarith only [hEgr_nn]
        calc K * (E_u + E_v) * tv ≤ (K * E_tot) * T :=
            mul_le_mul (mul_le_mul_of_nonneg_left h1 hK_pos.le) htv.2 htv_pos.le
              (mul_nonneg hK_pos.le hEtot_nn)
          _ = K * T * E_tot := by ring
      have hmul0 : C_div_v * 0 * min (tv + d₂ ^ (-β) * (tv ^ (1 - β) / (1 - β)))
          (d₂⁻¹ * duhamelKernelIntegral β lam₁_v) = 0 := by ring
      dsimp only [E_v] at hraw ⊢
      linarith only [hraw, hm1, hmul0]
  -- Bound 2: `E_gr ≤ C_init * D₀ + C_forc * C_vol * K * (T + 2 * d₂^(-1/2) * T^(1/2)) * E_tot`.
  have hEgr_ineq : E_gr ≤ C_init * D₀ +
      C_forc * C_vol * K * (T + d₂ ^ (-(1 / 2 : ℝ)) * (2 * T ^ (1 / 2 : ℝ))) * E_tot := by
    refine csSup_le hgr_ne ?_
    rintro _ ⟨t, ht, rfl⟩
    have hsub_oo : Ioo 0 t ⊆ Ioo 0 T := fun s hs ↦ ⟨hs.1, hs.2.trans_le ht.2⟩
    have hraw := hDuh_v_lq hd₂ hα_nn ht.1
      (mul_nonneg hCvol_pos.le (mul_nonneg hK_pos.le (add_nonneg hEu_nn hEv_nn)))
      (w₀ := fun x ↦ dv x 0) (w := dv) (G := HG_diff)
      (hdv_c.comp (continuousOn_id.prodMk continuousOn_const)
        fun x hx ↦ ⟨hx, left_mem_Icc.mpr hT.le⟩)
      hdv₀_mem
      (hdv_c.mono (prod_mono Subset.rfl (Icc_subset_Icc_right ht.2)))
      (fun _ _ ↦ rfl)
      (fun s hs x hx ↦ (hcd2 s (hsub_oo hs) x hx).2.1.sub (hcd2 s (hsub_oo hs) x hx).2.2.2)
      (fun x hx ↦ (hcd1_v t ht x hx).1.sub (hcd1_v t ht x hx).2)
      (hdv_grad_c t ht)
      (((hlv₁.sub hlv₂).mono (prod_mono Subset.rfl hsub_oo)).congr fun z hz ↦
        hdv_lap_eq z.2 (hsub_oo hz.2) z.1 hz.1)
      (fun x hx s hs ν hν ↦ by
        rw [hdv_grad_eq s ⟨hs.1, (hsub_oo hs).2.le⟩ x (frontier_subset_closure hx),
          inner_sub_left, (hbc x hx s (hsub_oo hs) ν hν).2.1,
          (hbc x hx s (hsub_oo hs) ν hν).2.2.2, sub_self])
      (hHG_c.mono (prod_mono Subset.rfl fun s hs ↦ ⟨hs.1.le, (hsub_oo hs).2.le⟩))
      (fun x hx s hs ↦ by
        have hs_oo := hsub_oo hs
        refine ((hpde x hx s hs_oo).2.1.sub (hpde x hx s hs_oo).2.2.2).congr_deriv ?_
        rw [hdv_lap_eq s hs_oo x (subset_closure hx)]
        dsimp only [dv, HG_diff]; ring)
      (fun s hs ↦ norm_continuousOnClosureToLp_le_sup hΩb hq1
        (mul_nonneg hK_pos.le (add_nonneg hEu_nn hEv_nn))
        (hHG_c.comp (continuousOn_id.prodMk continuousOn_const)
          fun x hx ↦ ⟨hx, hs.1.le, (hsub_oo hs).2.le⟩)
        fun x hx ↦ hHG_bd x hx s ⟨hs.1.le, (hsub_oo hs).2.le⟩)
    have hmin_t : min (t + d₂ ^ (-(1 / 2 : ℝ)) * (2 * t ^ (1 / 2 : ℝ)))
        (d₂⁻¹ * duhamelKernelIntegral (1 / 2) lam₁_g) ≤
        T + d₂ ^ (-(1 / 2 : ℝ)) * (2 * T ^ (1 / 2 : ℝ)) :=
      (min_le_left _ _).trans (add_le_add ht.2
        (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ht.1.le ht.2 (by norm_num)) zero_le_two)
          (by positivity)))
    have h1 := mul_le_mul_of_nonneg_left hD₀_w1q hCinit_pos.le
    have h2 : C_forc * (C_vol * (K * (E_u + E_v))) *
        min (t + d₂ ^ (-(1 / 2 : ℝ)) * (2 * t ^ (1 / 2 : ℝ)))
          (d₂⁻¹ * duhamelKernelIntegral (1 / 2) lam₁_g) ≤
        C_forc * C_vol * K * (T + d₂ ^ (-(1 / 2 : ℝ)) * (2 * T ^ (1 / 2 : ℝ))) * E_tot := by
      have he : E_u + E_v ≤ E_tot := by dsimp [E_tot]; linarith only [hEgr_nn]
      calc C_forc * (C_vol * (K * (E_u + E_v))) *
            min (t + d₂ ^ (-(1 / 2 : ℝ)) * (2 * t ^ (1 / 2 : ℝ)))
              (d₂⁻¹ * duhamelKernelIntegral (1 / 2) lam₁_g)
          ≤ C_forc * (C_vol * (K * (E_u + E_v))) *
              (T + d₂ ^ (-(1 / 2 : ℝ)) * (2 * T ^ (1 / 2 : ℝ))) :=
            mul_le_mul_of_nonneg_left hmin_t (by positivity)
        _ ≤ C_forc * (C_vol * (K * E_tot)) *
              (T + d₂ ^ (-(1 / 2 : ℝ)) * (2 * T ^ (1 / 2 : ℝ))) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_left he hK_pos.le) hCvol_pos.le) hCforc_pos.le)
              (by positivity)
        _ = C_forc * C_vol * K * (T + d₂ ^ (-(1 / 2 : ℝ)) * (2 * T ^ (1 / 2 : ℝ))) * E_tot := by
            ring
    dsimp only [gr_fn, dv] at hraw ⊢
    linarith only [hraw, h1, h2]
  -- Bound 3: `E_u ≤ D₀ + (C_div * C_W * (T + d₁^(-β) * (T^(1-β)/(1-β))) + K * T) * E_tot`.
  have hEu_ineq : E_u ≤ D₀ +
      (C_div * C_W * (T + d₁ ^ (-β) * (T ^ (1 - β) / (1 - β))) + K * T) * E_tot := by
    rcases htu.1.eq_or_lt with htu0 | htu_pos
    · have h0 : E_u ≤ D₀ := by dsimp [E_u]; rw [← htu0]; exact (hD₀_c0 xu hxu).1
      have hnn : 0 ≤ (C_div * C_W * (T + d₁ ^ (-β) * (T ^ (1 - β) / (1 - β))) + K * T) * E_tot :=
        by positivity
      linarith
    · have hsub_oo : Ioo 0 tu ⊆ Ioo 0 T := fun s hs ↦ ⟨hs.1, hs.2.trans_le htu.2⟩
      let W₁ : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) := fun x s ↦
        (u₁ x s * Ψ (v₁ x s)) • gradient (fun z ↦ v₁ z s) x
      let W₂ : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) := fun x s ↦
        (u₂ x s * Ψ (v₂ x s)) • gradient (fun z ↦ v₂ z s) x
      let W_d : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) := fun x s ↦
        W₁ x s - W₂ x s
      have hW_d_c : ContinuousOn (Function.uncurry W_d) (closure Ω ×ˢ Ioo 0 tu) := by
        have hm_cc : closure Ω ×ˢ Ioo 0 tu ⊆ closure Ω ×ˢ Icc 0 T :=
          prod_mono Subset.rfl fun s hs ↦ ⟨hs.1.le, hs.2.le.trans htu.2⟩
        have hm_oc : closure Ω ×ˢ Ioo 0 tu ⊆ closure Ω ×ˢ Ioc 0 T :=
          prod_mono Subset.rfl fun s hs ↦ ⟨hs.1, hs.2.le.trans htu.2⟩
        have hc1 := ((hu₁_c.mono hm_cc).mul
          (hΨ_cd.continuous.comp_continuousOn (hv₁_c.mono hm_cc))).smul (hgv₁.mono hm_oc)
        have hc2 := ((hu₂_c.mono hm_cc).mul
          (hΨ_cd.continuous.comp_continuousOn (hv₂_c.mono hm_cc))).smul (hgv₂.mono hm_oc)
        exact hc1.sub hc2
      have hdiv_Wd_c : ContinuousOn
          (fun z : EuclideanSpace ℝ (Fin n) × ℝ ↦ TauCeti.PDE.divVec (fun y ↦ W_d y z.2) z.1)
          (closure Ω ×ˢ Ioo 0 tu) := by
        have hm_cc : closure Ω ×ˢ Ioo 0 tu ⊆ closure Ω ×ˢ Icc 0 T :=
          prod_mono Subset.rfl fun s hs ↦ ⟨hs.1.le, hs.2.le.trans htu.2⟩
        have hm_oc : closure Ω ×ˢ Ioo 0 tu ⊆ closure Ω ×ˢ Ioc 0 T :=
          prod_mono Subset.rfl fun s hs ↦ ⟨hs.1, hs.2.le.trans htu.2⟩
        have hm_oo : closure Ω ×ˢ Ioo 0 tu ⊆ closure Ω ×ˢ Ioo 0 T := prod_mono Subset.rfl hsub_oo
        let dexp₁ : EuclideanSpace ℝ (Fin n) × ℝ → ℝ := fun p ↦
          Ψ (v₁ p.1 p.2) * ⟪gradient (fun y ↦ u₁ y p.2) p.1, gradient (fun y ↦ v₁ y p.2) p.1⟫_ℝ +
            u₁ p.1 p.2 * deriv Ψ (v₁ p.1 p.2) * ‖gradient (fun y ↦ v₁ y p.2) p.1‖ ^ 2 +
            u₁ p.1 p.2 * Ψ (v₁ p.1 p.2) * Δ (fun y ↦ v₁ y p.2) p.1
        let dexp₂ : EuclideanSpace ℝ (Fin n) × ℝ → ℝ := fun p ↦
          Ψ (v₂ p.1 p.2) * ⟪gradient (fun y ↦ u₂ y p.2) p.1, gradient (fun y ↦ v₂ y p.2) p.1⟫_ℝ +
            u₂ p.1 p.2 * deriv Ψ (v₂ p.1 p.2) * ‖gradient (fun y ↦ v₂ y p.2) p.1‖ ^ 2 +
            u₂ p.1 p.2 * Ψ (v₂ p.1 p.2) * Δ (fun y ↦ v₂ y p.2) p.1
        have hd1_c : ContinuousOn dexp₁ (closure Ω ×ˢ Ioo 0 tu) :=
          (((hΨ_cd.continuous.comp_continuousOn (hv₁_c.mono hm_cc)).mul
            ((hgu₁.mono hm_oo).inner (hgv₁.mono hm_oc))).add
            (((hu₁_c.mono hm_cc).mul
              (hDΨ_cd.continuous.comp_continuousOn (hv₁_c.mono hm_cc))).mul
              ((hgv₁.mono hm_oc).norm.pow 2))).add
            (((hu₁_c.mono hm_cc).mul
              (hΨ_cd.continuous.comp_continuousOn (hv₁_c.mono hm_cc))).mul (hlv₁.mono hm_oo))
        have hd2_c : ContinuousOn dexp₂ (closure Ω ×ˢ Ioo 0 tu) :=
          (((hΨ_cd.continuous.comp_continuousOn (hv₂_c.mono hm_cc)).mul
            ((hgu₂.mono hm_oo).inner (hgv₂.mono hm_oc))).add
            (((hu₂_c.mono hm_cc).mul
              (hDΨ_cd.continuous.comp_continuousOn (hv₂_c.mono hm_cc))).mul
              ((hgv₂.mono hm_oc).norm.pow 2))).add
            (((hu₂_c.mono hm_cc).mul
              (hΨ_cd.continuous.comp_continuousOn (hv₂_c.mono hm_cc))).mul (hlv₂.mono hm_oo))
        refine (hd1_c.sub hd2_c).congr fun z hz ↦ ?_
        have hs_oo := hsub_oo hz.2
        obtain ⟨hcdW1, hdW1⟩ := divVec_chemotaxis_flux_at (hΨ_cd.of_le one_le_two).contDiffAt
          ((hcd2 z.2 hs_oo z.1 hz.1).1.of_le one_le_two) (hcd2 z.2 hs_oo z.1 hz.1).2.1
        obtain ⟨hcdW2, hdW2⟩ := divVec_chemotaxis_flux_at (hΨ_cd.of_le one_le_two).contDiffAt
          ((hcd2 z.2 hs_oo z.1 hz.1).2.2.1.of_le one_le_two) (hcd2 z.2 hs_oo z.1 hz.1).2.2.2
        dsimp only [W_d]
        rw [divVec_sub_at (hcdW1.differentiableAt one_ne_zero)
          (hcdW2.differentiableAt one_ne_zero), hdW1, hdW2]
        rfl
      have hWd_lq : ∀ s ∈ Ioo 0 tu,
          ‖continuousOnClosureVecToLp Ω (ENNReal.ofReal q) (fun x ↦ W_d x s)‖ ≤
            C_W * E_tot := by
        intro s hs
        have hs_oc : s ∈ Ioc 0 T := ⟨hs.1, hs.2.le.trans htu.2⟩
        have hs_cc : s ∈ Icc 0 T := ⟨hs.1.le, hs_oc.2⟩
        let P_a : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun x ↦
          ((u₁ x s * Ψ (v₁ x s)) - (u₂ x s * Ψ (v₂ x s))) • gradient (fun z ↦ v₁ z s) x
        let P_b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun x ↦
          (u₂ x s * Ψ (v₂ x s)) • gradient (fun z ↦ dv z s) x
        have hPa_c : ContinuousOn P_a (closure Ω) :=
          (((hu₁_c.comp (continuousOn_id.prodMk continuousOn_const) fun x hx ↦ ⟨hx, hs_cc⟩).mul
            (hΨ_cd.continuous.comp_continuousOn
              (hv₁_c.comp (continuousOn_id.prodMk continuousOn_const) fun x hx ↦ ⟨hx, hs_cc⟩))).sub
            ((hu₂_c.comp (continuousOn_id.prodMk continuousOn_const) fun x hx ↦ ⟨hx, hs_cc⟩).mul
              (hΨ_cd.continuous.comp_continuousOn
                (hv₂_c.comp (continuousOn_id.prodMk continuousOn_const) fun x hx ↦ ⟨hx, hs_cc⟩))))
            |>.smul (hgv₁.comp (continuousOn_id.prodMk continuousOn_const) fun x hx ↦ ⟨hx, hs_oc⟩)
        have hPb_c : ContinuousOn P_b (closure Ω) :=
          ((hu₂_c.comp (continuousOn_id.prodMk continuousOn_const) fun x hx ↦ ⟨hx, hs_cc⟩).mul
            (hΨ_cd.continuous.comp_continuousOn
              (hv₂_c.comp (continuousOn_id.prodMk continuousOn_const) fun x hx ↦ ⟨hx, hs_cc⟩)))
            |>.smul (hdv_grad_c s hs_oc)
        have hWd_s_c : ContinuousOn (fun x ↦ W_d x s) (closure Ω) :=
          hW_d_c.comp (continuousOn_id.prodMk continuousOn_const) fun x hx ↦ ⟨hx, hs⟩
        have htri := norm_continuousOnClosureVecToLp_add_le hΩb hq1 hPa_c hPb_c hWd_s_c
          fun x hx ↦ by
            dsimp only [W_d, W₁, W₂, P_a, P_b]
            rw [hdv_grad_eq s hs_oc x (subset_closure hx), sub_smul, smul_sub]
            abel
        have hPa_bd : ‖continuousOnClosureVecToLp Ω (ENNReal.ofReal q) P_a‖ ≤
            (K * E_u + B * K * E_v) * M_gr := by
          have h1 := norm_continuousOnClosureVecToLp_pointwise_le hΩb hq1
            (by positivity : 0 ≤ K * E_u + B * K * E_v) hPa_c
            (hgv₁.comp (continuousOn_id.prodMk continuousOn_const) fun x hx ↦ ⟨hx, hs_oc⟩)
            fun x hx ↦ by
              dsimp only [P_a]
              rw [norm_smul, Real.norm_eq_abs]
              have hsc_split : u₁ x s * Ψ (v₁ x s) - u₂ x s * Ψ (v₂ x s) =
                  du x s * Ψ (v₁ x s) + u₂ x s * (Ψ (v₁ x s) - Ψ (v₂ x s)) := by
                dsimp [du]; ring
              have hΨ_sub : |Ψ (v₁ x s) - Ψ (v₂ x s)| ≤ K * E_v := by
                have hl := hΨ_lip.dist_le_mul (v₁ x s) (v₂ x s)
                rw [Real.dist_eq, Real.dist_eq] at hl
                exact hl.trans (mul_le_mul_of_nonneg_left (hdv_le x hx s hs_cc) hK_pos.le)
              have hsc_le : |u₁ x s * Ψ (v₁ x s) - u₂ x s * Ψ (v₂ x s)| ≤
                  K * E_u + B * K * E_v := by
                rw [hsc_split]
                refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
                · rw [abs_mul]
                  calc |du x s| * |Ψ (v₁ x s)| ≤ E_u * K :=
                      mul_le_mul (hdu_le x hx s hs_cc) (hΨ_bd0 _) (abs_nonneg _) hEu_nn
                    _ = K * E_u := by ring
                · rw [abs_mul]
                  calc |u₂ x s| * |Ψ (v₁ x s) - Ψ (v₂ x s)| ≤ B * (K * E_v) :=
                      mul_le_mul (hu₂_B x hx s hs_cc) hΨ_sub (abs_nonneg _) hB
                    _ = B * K * E_v := by ring
              exact mul_le_mul_of_nonneg_right hsc_le (norm_nonneg _)
          exact h1.trans (mul_le_mul_of_nonneg_left (hMgr_bd s hs_oc).1 (by positivity))
        have hPb_bd : ‖continuousOnClosureVecToLp Ω (ENNReal.ofReal q) P_b‖ ≤
            B * K * E_gr := by
          have h1 := norm_continuousOnClosureVecToLp_pointwise_le hΩb hq1
            (mul_nonneg hB hK_pos.le) hPb_c (hdv_grad_c s hs_oc)
            fun x hx ↦ by
              dsimp only [P_b]
              rw [norm_smul, Real.norm_eq_abs, abs_mul]
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul (hu₂_B x hx s hs_cc) (hΨ_bd0 _) (abs_nonneg _) hB) (norm_nonneg _)
          exact h1.trans (mul_le_mul_of_nonneg_left (hgr_le s hs_oc) (mul_nonneg hB hK_pos.le))
        have hsum_cw : (K * E_u + B * K * E_v) * M_gr + B * K * E_gr ≤ C_W * E_tot :=
          cw_flux_combo_le hB hK_pos.le hMgr hEu_nn hEv_nn hEgr_nn
        linarith only [htri, hPa_bd, hPb_bd, hsum_cw]
      have hraw := hDuh_u hd₁ le_rfl htu_pos hD₀ (mul_nonneg hCW_pos.le hEtot_nn)
        (mul_nonneg hK_pos.le (add_nonneg hEu_nn hEv_nn))
        (w := du) (H := HF_diff) (W := W_d)
        (hdu_c.mono (prod_mono Subset.rfl (Icc_subset_Icc_right htu.2)))
        (fun s hs x hx ↦ (hcd2 s (hsub_oo hs) x hx).1.sub (hcd2 s (hsub_oo hs) x hx).2.2.1)
        (((hlu₁.sub hlu₂).mono (prod_mono Subset.rfl hsub_oo)).congr fun z hz ↦
          hdu_lap_eq z.2 (hsub_oo hz.2) z.1 hz.1)
        (fun x hx s hs ν hν ↦ by
          have hs_oo := hsub_oo hs
          have hgr_du : gradient (fun y ↦ du y s) x =
              gradient (fun y ↦ u₁ y s) x - gradient (fun y ↦ u₂ y s) x :=
            TauCeti.gradient_sub
              ((hcd2 s hs_oo x (frontier_subset_closure hx)).1.differentiableAt (by norm_num))
              ((hcd2 s hs_oo x (frontier_subset_closure hx)).2.2.1.differentiableAt (by norm_num))
          rw [hgr_du, inner_sub_left, (hbc x hx s hs_oo ν hν).1,
            (hbc x hx s hs_oo ν hν).2.2.1, sub_self])
        hW_d_c
        (fun s hs x hx ↦ by
          have hs_oo := hsub_oo hs
          exact (divVec_chemotaxis_flux_at (hΨ_cd.of_le one_le_two).contDiffAt
            ((hcd2 s hs_oo x hx).1.of_le one_le_two) (hcd2 s hs_oo x hx).2.1).1.sub
            (divVec_chemotaxis_flux_at (hΨ_cd.of_le one_le_two).contDiffAt
              ((hcd2 s hs_oo x hx).2.2.1.of_le one_le_two) (hcd2 s hs_oo x hx).2.2.2).1)
        hdiv_Wd_c
        (fun x hx s hs ν hν ↦ by
          have hs_oo := hsub_oo hs
          dsimp only [W_d, W₁, W₂]
          rw [inner_sub_left, real_inner_smul_left, real_inner_smul_left,
            (hbc x hx s hs_oo ν hν).2.1, (hbc x hx s hs_oo ν hν).2.2.2,
            mul_zero, mul_zero, sub_self])
        (hHF_c.mono (prod_mono Subset.rfl fun s hs ↦ ⟨hs.1.le, (hsub_oo hs).2.le⟩))
        (fun x hx s hs ↦ by
          have hs_oo := hsub_oo hs
          have hxcl := subset_closure hx
          have hcdW1 := (divVec_chemotaxis_flux_at (hΨ_cd.of_le one_le_two).contDiffAt
            ((hcd2 s hs_oo x hxcl).1.of_le one_le_two) (hcd2 s hs_oo x hxcl).2.1).1
          have hcdW2 := (divVec_chemotaxis_flux_at (hΨ_cd.of_le one_le_two).contDiffAt
            ((hcd2 s hs_oo x hxcl).2.2.1.of_le one_le_two) (hcd2 s hs_oo x hxcl).2.2.2).1
          refine ((hpde x hx s hs_oo).1.sub (hpde x hx s hs_oo).2.2.1).congr_deriv ?_
          dsimp only [W_d, W₁, W₂, du, HF_diff]
          rw [hdu_lap_eq s hs_oo x hxcl,
            divVec_sub_at (hcdW1.differentiableAt one_ne_zero)
              (hcdW2.differentiableAt one_ne_zero), zero_mul, sub_zero]
          ring)
        (fun x hx ↦ (hD₀_c0 x hx).1)
        (fun s hs ↦ hWd_lq s hs)
        (fun x hx s hs ↦ hHF_bd x hx s ⟨hs.1.le, (hsub_oo hs).2.le⟩)
        xu hxu
      have hmin_tu : min (tu + d₁ ^ (-β) * (tu ^ (1 - β) / (1 - β)))
          (d₁⁻¹ * duhamelKernelIntegral β lam₁_u) ≤
          T + d₁ ^ (-β) * (T ^ (1 - β) / (1 - β)) :=
        (min_le_left _ _).trans (add_le_add htu.2
          (mul_le_mul_of_nonneg_left
            (div_le_div_of_nonneg_right (Real.rpow_le_rpow htu.1 htu.2 h1mβ.le) h1mβ.le)
            (by positivity)))
      have hm1 := mul_le_mul_of_nonneg_left hmin_tu
        (mul_nonneg hCdiv_pos.le (mul_nonneg hCW_pos.le hEtot_nn))
      have hm2 : K * (E_u + E_v) * tu ≤ K * T * E_tot := by
        have h1 : E_u + E_v ≤ E_tot := by dsimp [E_tot]; linarith only [hEgr_nn]
        calc K * (E_u + E_v) * tu ≤ (K * E_tot) * T :=
            mul_le_mul (mul_le_mul_of_nonneg_left h1 hK_pos.le) htu.2 htu_pos.le
              (mul_nonneg hK_pos.le hEtot_nn)
          _ = K * T * E_tot := by ring
      have hring_u : C_div * (C_W * E_tot) * (T + d₁ ^ (-β) * (T ^ (1 - β) / (1 - β))) +
          K * T * E_tot =
          (C_div * C_W * (T + d₁ ^ (-β) * (T ^ (1 - β) / (1 - β))) + K * T) * E_tot := by ring
      dsimp only [E_u] at hraw ⊢
      linarith only [hraw, hm1, hm2, hring_u]
  -- Absorption: show the combined prefactor of `E_tot` is `≤ 1 / 2` for `T ≤ δ_stab`.
  have hδ_1 : δ_stab ≤ 1 / (6 * A_lin) :=
    (min_le_right _ _).trans (min_le_left _ _)
  have hδ_2 : δ_stab ≤ (1 / (6 * A_sq)) ^ (2 : ℝ) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hδ_3 : δ_stab ≤ ((1 - β) / (6 * A_pow)) ^ ((1 - β)⁻¹) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hp_lin : (C_div * C_W + 2 * K + C_forc * C_vol * K) * T ≤ 1 / 6 := by
    calc (C_div * C_W + 2 * K + C_forc * C_vol * K) * T
        ≤ A_lin * δ_stab := mul_le_mul (by dsimp [A_lin]; linarith only []) hT_le hT.le hAlin_pos.le
      _ ≤ A_lin * (1 / (6 * A_lin)) := mul_le_mul_of_nonneg_left hδ_1 hAlin_pos.le
      _ = 1 / 6 := by field_simp [hAlin_pos.ne']
  have hp_sq : C_forc * C_vol * K * (d₂ ^ (-(1 / 2 : ℝ)) * (2 * T ^ (1 / 2 : ℝ))) ≤ 1 / 6 := by
    have htsq : T ^ (1 / 2 : ℝ) ≤ 1 / (6 * A_sq) := by
      calc T ^ (1 / 2 : ℝ) ≤ δ_stab ^ (1 / 2 : ℝ) := Real.rpow_le_rpow hT.le hT_le (by norm_num)
        _ ≤ ((1 / (6 * A_sq)) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) :=
            Real.rpow_le_rpow hδ_pos.le hδ_2 (by norm_num)
        _ = 1 / (6 * A_sq) := by
            rw [← Real.rpow_mul (by positivity), show (2 : ℝ) * (1 / 2) = 1 by norm_num,
              Real.rpow_one]
    calc C_forc * C_vol * K * (d₂ ^ (-(1 / 2 : ℝ)) * (2 * T ^ (1 / 2 : ℝ)))
        ≤ A_sq * T ^ (1 / 2 : ℝ) := by
          have hc : 2 * C_forc * C_vol * K * d₂ ^ (-(1 / 2 : ℝ)) ≤ A_sq :=
            prod_le_mul_add_one_add_one (by positivity)
          have hm := mul_le_mul_of_nonneg_right hc (Real.rpow_nonneg hT.le (1 / 2))
          have heq : C_forc * C_vol * K * (d₂ ^ (-(1 / 2 : ℝ)) * (2 * T ^ (1 / 2 : ℝ))) =
              2 * C_forc * C_vol * K * d₂ ^ (-(1 / 2 : ℝ)) * T ^ (1 / 2 : ℝ) := by ring
          rw [heq]; exact hm
      _ ≤ A_sq * (1 / (6 * A_sq)) := mul_le_mul_of_nonneg_left htsq hAsq_pos.le
      _ = 1 / 6 := by field_simp [hAsq_pos.ne']
  have hp_pow : C_div * C_W * (d₁ ^ (-β) * (T ^ (1 - β) / (1 - β))) ≤ 1 / 6 := by
    have htpow : T ^ (1 - β) ≤ (1 - β) / (6 * A_pow) := by
      calc T ^ (1 - β) ≤ δ_stab ^ (1 - β) := Real.rpow_le_rpow hT.le hT_le h1mβ.le
        _ ≤ (((1 - β) / (6 * A_pow)) ^ ((1 - β)⁻¹)) ^ (1 - β) :=
            Real.rpow_le_rpow hδ_pos.le hδ_3 h1mβ.le
        _ = (1 - β) / (6 * A_pow) := Real.rpow_inv_rpow (by positivity) h1mβ.ne'
    calc C_div * C_W * (d₁ ^ (-β) * (T ^ (1 - β) / (1 - β)))
        ≤ A_pow * (T ^ (1 - β) / (1 - β)) := by
          have hc : C_div * C_W * d₁ ^ (-β) ≤ A_pow :=
            prod_le_mul_add_one_add_one (mul_nonneg hCdiv_pos.le hCW_pos.le)
          have hm := mul_le_mul_of_nonneg_right hc
            (div_nonneg (Real.rpow_nonneg hT.le (1 - β)) h1mβ.le)
          rw [← mul_assoc]; exact hm
      _ ≤ A_pow * (((1 - β) / (6 * A_pow)) / (1 - β)) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right htpow h1mβ.le) hApow_pos.le
      _ = 1 / 6 := by field_simp [hApow_pos.ne', h1mβ.ne']
  have hEtot_half : E_tot ≤ (2 + C_init) * D₀ + (1 / 2) * E_tot := by
    have hsum_coef :
        (C_div * C_W * (T + d₁ ^ (-β) * (T ^ (1 - β) / (1 - β))) + K * T) + K * T +
          C_forc * C_vol * K * (T + d₂ ^ (-(1 / 2 : ℝ)) * (2 * T ^ (1 / 2 : ℝ))) ≤ 1 / 2 := by
      linarith only [hp_lin, hp_sq, hp_pow]
    have hm := mul_le_mul_of_nonneg_right hsum_coef hEtot_nn
    dsimp only [E_tot] at hEu_ineq hEv_ineq hEgr_ineq hm ⊢
    linarith only [hEu_ineq, hEv_ineq, hEgr_ineq, hm]
  have hEtot_bd : E_tot ≤ C_stab * D₀ := by dsimp only [C_stab]; linarith only [hEtot_half]
  refine ⟨fun x hx s hs ↦ ⟨(hdu_le x hx s hs).trans
      (by dsimp [E_tot] at hEtot_bd; linarith only [hEtot_bd, hEv_nn, hEgr_nn]),
    (hdv_le x hx s hs).trans
      (by dsimp [E_tot] at hEtot_bd; linarith only [hEtot_bd, hEu_nn, hEgr_nn])⟩,
    fun s hs ↦ (hgr_le s hs).trans
      (by dsimp [E_tot] at hEtot_bd; linarith only [hEtot_bd, hEu_nn, hEv_nn])⟩

/-- **Short-time `C⁰ × W^{1,q}` Lipschitz stability for smoothly clamped chemotaxis slab
solutions**: given `B_u, η, B_v` and uniform bounds `|U_i| ≤ B` and `‖[∇V_i(·, s)]_q‖ ≤ M_gr`,
there exist `δ_stab > 0` and `C_stab > 0` such that on `[0, T]` (`0 < T ≤ δ_stab`),
`|U₁ - U₂|`, `|V₁ - V₂|`, and `domainW1pENorm Ω (ENNReal.ofReal q) ((V₁ - V₂) · t)` are bounded by
`C_stab * D₀` whenever the initial `C⁰ × W^{1,q}` discrepancy is at most `D₀`. -/
theorem clamped_chemotaxis_slab_diff_stability {n : ℕ} (hn : 2 ≤ n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : TauCeti.PDE.IsSmoothConnectedDomain Ω)
    {d₁ d₂ α q B_u η B_v B M_gr : ℝ}
    (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) (hα_nn : 0 ≤ α) (hq : (n : ℝ) < q)
    (hBu : 0 < B_u) (hη : 0 < η) (hBv : η < B_v) (hB : 0 ≤ B) (hMgr : 0 ≤ M_gr)
    {Φ : ℝ → ℝ} (hΦ : ContDiffOn ℝ 3 Φ (Ioi 0))
    {f g : ℝ → ℝ → ℝ} (hf : ContDiff ℝ 2 (Function.uncurry f))
    (hg : ContDiff ℝ 2 (Function.uncurry g))
    (hf_nn : ∀ v > 0, 0 ≤ f 0 v) (hg_nn : ∀ u ≥ 0, ∀ v > 0, 0 ≤ g u v) :
    ∃ (δ_stab C_stab : ℝ), 0 < δ_stab ∧ δ_stab ≤ 1 ∧ 0 < C_stab ∧
      ∀ {T D₀ : ℝ} (hT : 0 < T), T ≤ δ_stab → 0 ≤ D₀ →
        ∀ (U₁ V₁ U₂ V₂ : ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin n)) ℝ hT),
          IsClampedChemotaxisSlabSol Ω d₁ d₂ α B_u η B_v Φ f g U₁ V₁ →
          IsClampedChemotaxisSlabSol Ω d₁ d₂ α B_u η B_v Φ f g U₂ V₂ →
          (∀ p : slab (E := EuclideanSpace ℝ (Fin n)) 0 T,
            (p : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n))).space ∈ closure Ω → |U₂ p| ≤ B) →
          (∀ t ∈ Ioc 0 T,
            ‖continuousOnClosureVecToLp Ω (ENNReal.ofReal q)
              (gradient (fun y ↦ unslabFun V₁ y t))‖ ≤ M_gr ∧
            ‖continuousOnClosureVecToLp Ω (ENNReal.ofReal q)
              (gradient (fun y ↦ unslabFun V₂ y t))‖ ≤ M_gr) →
          (∀ x ∈ closure Ω,
            |U₁ (slabMk x ⟨0, left_mem_Icc.mpr hT.le⟩) -
              U₂ (slabMk x ⟨0, left_mem_Icc.mpr hT.le⟩)| ≤ D₀ ∧
            |V₁ (slabMk x ⟨0, left_mem_Icc.mpr hT.le⟩) -
              V₂ (slabMk x ⟨0, left_mem_Icc.mpr hT.le⟩)| ≤ D₀) →
          domainW1pENorm Ω (ENNReal.ofReal q)
            (fun x ↦ V₁ (slabMk x ⟨0, left_mem_Icc.mpr hT.le⟩) -
              V₂ (slabMk x ⟨0, left_mem_Icc.mpr hT.le⟩)) ≤ ENNReal.ofReal D₀ →
          (∀ p : slab (E := EuclideanSpace ℝ (Fin n)) 0 T,
            (p : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n))).space ∈ closure Ω →
              |U₁ p - U₂ p| ≤ C_stab * D₀ ∧ |V₁ p - V₂ p| ≤ C_stab * D₀) ∧
          (∀ t : Icc 0 T,
            domainW1pENorm Ω (ENNReal.ofReal q) (fun x ↦ V₁ (slabMk x t) - V₂ (slabMk x t)) ≤
              ENNReal.ofReal (C_stab * D₀)) := by
  have hΩb := hΩ.isSmoothBoundedDomain
  have hq1 : 1 ≤ q := by
    have h2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  obtain ⟨K, hK_pos, hPhi3, hF_cd, hG_cd, -, -, -, -, hK_Phi3, hK_FG⟩ :=
    exists_clamped_chemotaxis_bounds hΦ hf hg hf_nn hg_nn hBu hη hBv
  obtain ⟨δ_s, C_s, hδ_pos, hδ_le1, hCs_pos, hDiff⟩ :=
    chemotaxis_shortTime_diff_bound hn hΩ hd₁ hd₂ hα_nn hq hB hK_pos hMgr
      hPhi3 hF_cd hG_cd hK_Phi3
      (fun k hk p ↦ (hK_FG k hk p).1) (fun k hk p ↦ (hK_FG k hk p).2)
  let C_vol : ℝ := max 1 ((volume Ω).toReal ^ (1 / q))
  have hCvol_pos : 0 < C_vol := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let C_tot : ℝ := max 1 ((C_vol + 1) * C_s)
  have hCtot_pos : 0 < C_tot := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨δ_s, C_tot, hδ_pos, hδ_le1, hCtot_pos, ?_⟩
  intro T D₀ hT hT_le hD₀ U₁ V₁ U₂ V₂ hsol₁ hsol₂ hU₂_B hMgr_bd hD₀_c0 hD₀_w1q_en
  obtain ⟨hU₁_ev, hU₁_c, hU₁_cd2, hU₁_gr, hU₁_lap, hU₁_dt⟩ := unslabFun_properties U₁
  obtain ⟨hV₁_ev, hV₁_c, hV₁_cd2, hV₁_gr, hV₁_lap, hV₁_dt⟩ := unslabFun_properties V₁
  obtain ⟨hU₂_ev, hU₂_c, hU₂_cd2, hU₂_gr, hU₂_lap, hU₂_dt⟩ := unslabFun_properties U₂
  obtain ⟨hV₂_ev, hV₂_c, hV₂_cd2, hV₂_gr, hV₂_lap, hV₂_dt⟩ := unslabFun_properties V₂
  have hdv₀_eq : (fun x ↦ unslabFun V₁ x 0 - unslabFun V₂ x 0) =
      fun x ↦ V₁ (slabMk x ⟨0, left_mem_Icc.mpr hT.le⟩) -
        V₂ (slabMk x ⟨0, left_mem_Icc.mpr hT.le⟩) :=
    funext fun x ↦ by rw [hV₁_ev x (left_mem_Icc.mpr hT.le), hV₂_ev x (left_mem_Icc.mpr hT.le)]
  have hdv₀_mem : MemDomainW1p Ω (ENNReal.ofReal q)
      (fun x ↦ unslabFun V₁ x 0 - unslabFun V₂ x 0) := by
    rw [hdv₀_eq]
    exact domainW1pENorm_lt_top_iff.mp (hD₀_w1q_en.trans_lt ENNReal.ofReal_lt_top)
  have hdv₀_tr : (domainW1pENorm Ω (ENNReal.ofReal q)
      (fun x ↦ unslabFun V₁ x 0 - unslabFun V₂ x 0)).toReal ≤ D₀ := by
    rw [hdv₀_eq]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hD₀_w1q_en).trans_eq
      (ENNReal.toReal_ofReal hD₀)
  obtain ⟨hc0_bd, hgr_bd⟩ := hDiff hT hT_le hD₀
    hU₁_c.continuousOn hV₁_c.continuousOn hU₂_c.continuousOn hV₂_c.continuousOn
    (fun s hs x _ ↦ ⟨(hU₁_cd2 (Ioo_subset_Icc_self hs)).contDiffAt,
      (hV₁_cd2 (Ioo_subset_Icc_self hs)).contDiffAt,
      (hU₂_cd2 (Ioo_subset_Icc_self hs)).contDiffAt,
      (hV₂_cd2 (Ioo_subset_Icc_self hs)).contDiffAt⟩)
    (fun s hs x _ ↦ ⟨((hV₁_cd2 (Ioc_subset_Icc_self hs)).of_le one_le_two).contDiffAt,
      ((hV₂_cd2 (Ioc_subset_Icc_self hs)).of_le one_le_two).contDiffAt⟩)
    (hU₁_gr.mono (prod_mono (subset_univ _) Ioo_subset_Icc_self))
    (hU₂_gr.mono (prod_mono (subset_univ _) Ioo_subset_Icc_self))
    (hV₁_gr.mono (prod_mono (subset_univ _) Ioc_subset_Icc_self))
    (hV₂_gr.mono (prod_mono (subset_univ _) Ioc_subset_Icc_self))
    (hU₁_lap.mono (prod_mono (subset_univ _) Ioo_subset_Icc_self))
    (hV₁_lap.mono (prod_mono (subset_univ _) Ioo_subset_Icc_self))
    (hU₂_lap.mono (prod_mono (subset_univ _) Ioo_subset_Icc_self))
    (hV₂_lap.mono (prod_mono (subset_univ _) Ioo_subset_Icc_self))
    (fun x hx s hs ν hν ↦ by
      have hs_cc := Ioo_subset_Icc_self hs
      have hfu1 : (fun y ↦ unslabFun U₁ y s) = fun y ↦ U₁ (slabMk y ⟨s, hs_cc⟩) :=
        funext fun y ↦ hU₁_ev y hs_cc
      have hfv1 : (fun y ↦ unslabFun V₁ y s) = fun y ↦ V₁ (slabMk y ⟨s, hs_cc⟩) :=
        funext fun y ↦ hV₁_ev y hs_cc
      have hfu2 : (fun y ↦ unslabFun U₂ y s) = fun y ↦ U₂ (slabMk y ⟨s, hs_cc⟩) :=
        funext fun y ↦ hU₂_ev y hs_cc
      have hfv2 : (fun y ↦ unslabFun V₂ y s) = fun y ↦ V₂ (slabMk y ⟨s, hs_cc⟩) :=
        funext fun y ↦ hV₂_ev y hs_cc
      rw [hfu1, hfv1, hfu2, hfv2]
      exact ⟨(hsol₁.2.1 ⟨s, hs_cc⟩ x hx ν hν).1, (hsol₁.2.1 ⟨s, hs_cc⟩ x hx ν hν).2,
        (hsol₂.2.1 ⟨s, hs_cc⟩ x hx ν hν).1, (hsol₂.2.1 ⟨s, hs_cc⟩ x hx ν hν).2⟩)
    (fun x hx s hs ↦ by
      have hs_cc := Ioo_subset_Icc_self hs
      have hxcl := subset_closure hx
      have hp1u := hsol₁.2.2.1 (slabMk x ⟨s, hs_cc⟩) (by rw [space_slabMk]; exact hxcl)
      have hp1v := hsol₁.2.2.2 (slabMk x ⟨s, hs_cc⟩) (by rw [space_slabMk]; exact hxcl)
      have hp2u := hsol₂.2.2.1 (slabMk x ⟨s, hs_cc⟩) (by rw [space_slabMk]; exact hxcl)
      have hp2v := hsol₂.2.2.2 (slabMk x ⟨s, hs_cc⟩) (by rw [space_slabMk]; exact hxcl)
      simp only [space_slabMk, slabTime_slabMk] at hp1u hp1v hp2u hp2v
      refine ⟨(hU₁_dt x hs).congr_deriv ?_, (hV₁_dt x hs).congr_deriv ?_,
        (hU₂_dt x hs).congr_deriv ?_, (hV₂_dt x hs).congr_deriv ?_⟩
      · simp_rw [hU₁_ev _ hs_cc, hV₁_ev _ hs_cc]; exact dt_eq_of_u_pde hp1u
      · simp_rw [hU₁_ev _ hs_cc, hV₁_ev _ hs_cc]; exact dt_eq_of_v_pde hp1v
      · simp_rw [hU₂_ev _ hs_cc, hV₂_ev _ hs_cc]; exact dt_eq_of_u_pde hp2u
      · simp_rw [hU₂_ev _ hs_cc, hV₂_ev _ hs_cc]; exact dt_eq_of_v_pde hp2v)
    (fun x hx s hs ↦ by rw [hU₂_ev x hs]; exact hU₂_B _ (by rw [space_slabMk]; exact hx))
    hMgr_bd hdv₀_mem
    (fun x hx ↦ by
      rw [hU₁_ev x (left_mem_Icc.mpr hT.le), hU₂_ev x (left_mem_Icc.mpr hT.le),
        hV₁_ev x (left_mem_Icc.mpr hT.le), hV₂_ev x (left_mem_Icc.mpr hT.le)]
      exact hD₀_c0 x hx)
    hdv₀_tr
  have hCs_le_tot : C_s ≤ C_tot :=
    (by nlinarith [le_max_left 1 ((volume Ω).toReal ^ (1 / q))] : C_s ≤ (C_vol + 1) * C_s).trans
      (le_max_right _ _)
  refine ⟨fun p hp ↦ ?_, fun t ↦ ?_⟩
  · obtain ⟨x, t, rfl⟩ : ∃ x t, slabMk x t = p := ⟨_, _, slabMk_space_slabTime p⟩
    rw [space_slabMk] at hp
    obtain ⟨hu, hv⟩ := hc0_bd x hp t.1 t.2
    rw [hU₁_ev x t.2, hU₂_ev x t.2] at hu
    rw [hV₁_ev x t.2, hV₂_ev x t.2] at hv
    exact ⟨hu.trans (mul_le_mul_of_nonneg_right hCs_le_tot hD₀),
           hv.trans (mul_le_mul_of_nonneg_right hCs_le_tot hD₀)⟩
  · rcases t.2.1.eq_or_lt with ht0 | ht_pos
    · have ht_eq : t = ⟨0, left_mem_Icc.mpr hT.le⟩ := Subtype.ext ht0.symm
      rw [ht_eq]
      exact hD₀_w1q_en.trans (ENNReal.ofReal_le_ofReal
        (le_mul_of_one_le_left hD₀ (le_max_left 1 _)))
    · have hf : (fun x ↦ V₁ (slabMk x t) - V₂ (slabMk x t)) =
          fun x ↦ unslabFun V₁ x t.1 - unslabFun V₂ x t.1 :=
        funext fun x ↦ by rw [hV₁_ev x t.2, hV₂_ev x t.2]
      rw [hf]
      have hgr_eq : gradient (fun y ↦ unslabFun V₁ y t.1 - unslabFun V₂ y t.1) =
          fun x ↦ gradient (fun y ↦ unslabFun V₁ y t.1) x -
            gradient (fun y ↦ unslabFun V₂ y t.1) x :=
        funext fun x ↦ TauCeti.gradient_sub
          ((hV₁_cd2 t.2).differentiable (by norm_num) x)
          ((hV₂_cd2 t.2).differentiable (by norm_num) x)
      have hgr_cont : ContinuousOn
          (gradient (fun y ↦ unslabFun V₁ y t.1 - unslabFun V₂ y t.1)) (closure Ω) := by
        rw [hgr_eq]
        exact ((hV₁_gr.comp (continuousOn_id.prodMk continuousOn_const)
            fun x _ ↦ ⟨trivial, t.2⟩).sub
          (hV₂_gr.comp (continuousOn_id.prodMk continuousOn_const)
            fun x _ ↦ ⟨trivial, t.2⟩))
      have hw := domainW1pENorm_le_of_c1_closure hΩb hq1 (mul_nonneg hCs_pos.le hD₀)
        (mul_nonneg hCs_pos.le hD₀)
        (fun x _ ↦ (((hV₁_cd2 t.2).sub (hV₂_cd2 t.2)).of_le one_le_two).contDiffAt)
        hgr_cont
        (fun x hx ↦ (hc0_bd x hx t.1 t.2).2)
        (hgr_bd t.1 ⟨ht_pos, t.2.2⟩)
      refine hw.trans (ENNReal.ofReal_le_ofReal ?_)
      have h1 : C_vol * (C_s * D₀) + C_s * D₀ = ((C_vol + 1) * C_s) * D₀ := by ring
      rw [h1]
      exact mul_le_mul_of_nonneg_right (le_max_right 1 _) hD₀

private lemma chemotaxis_uniqueness_extend_step {n : ℕ} (hn : 2 ≤ n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : TauCeti.PDE.IsSmoothConnectedDomain Ω)
    {d₁ d₂ α q B_u η B_v K M_gr T T₁ t_star : ℝ}
    (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) (hα_nn : 0 ≤ α) (hq : (n : ℝ) < q)
    (hBu : 0 < B_u) (hK_pos : 0 < K) (hMgr_nn : 0 ≤ M_gr)
    {Φ : ℝ → ℝ} {f g : ℝ → ℝ → ℝ}
    (hPhi3 : ContDiff ℝ 3 (clampPhi Φ η B_v))
    (hF_cd : ContDiff ℝ 2 (Function.uncurry (clampF f B_u η B_v)))
    (hG_cd : ContDiff ℝ 2 (Function.uncurry (clampG g B_u η B_v)))
    (hK_Phi3 : ∀ k ≤ 3, ∀ s : ℝ, ‖iteratedFDeriv ℝ k (clampPhi Φ η B_v) s‖ ≤ K)
    (hK_FG : ∀ k ≤ 2, ∀ p : ℝ × ℝ,
      ‖iteratedFDeriv ℝ k (Function.uncurry (clampF f B_u η B_v)) p‖ ≤ K ∧
      ‖iteratedFDeriv ℝ k (Function.uncurry (clampG g B_u η B_v)) p‖ ≤ K)
    (hIcc_Ico : Icc 0 T₁ ⊆ Ico 0 T) (hIoc_Ioo : Ioc 0 T₁ ⊆ Ioo 0 T)
    {u₀ v₀ : EuclideanSpace ℝ (Fin n) → ℝ}
    {u₁ v₁ u₂ v₂ : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hsol₁ : IsChemotaxisClassicalSol Ω d₁ d₂ α Φ f g u₀ v₀ u₁ v₁ T)
    (hsol₂ : IsChemotaxisClassicalSol Ω d₁ d₂ α Φ f g u₀ v₀ u₂ v₂ T)
    (hbox₂ : ∀ x ∈ closure Ω, ∀ s ∈ Icc 0 T₁,
      u₂ x s ∈ Icc 0 B_u ∧ v₂ x s ∈ Ioo (η / 2) B_v)
    (hpde₁ : ∀ x ∈ Ω, ∀ s ∈ Ioc 0 T₁,
      HasDerivAt (u₁ x) (d₁ * Δ (fun y ↦ u₁ y s) x -
        TauCeti.PDE.divVec (fun y ↦ (u₁ y s * clampPhi Φ η B_v (v₁ y s)) •
          gradient (fun z ↦ v₁ z s) y) x + clampF f B_u η B_v (u₁ x s) (v₁ x s)) s ∧
      HasDerivAt (v₁ x) (d₂ * Δ (fun y ↦ v₁ y s) x - α * v₁ x s +
        clampG g B_u η B_v (u₁ x s) (v₁ x s)) s)
    (hpde₂ : ∀ x ∈ Ω, ∀ s ∈ Ioc 0 T₁,
      HasDerivAt (u₂ x) (d₁ * Δ (fun y ↦ u₂ y s) x -
        TauCeti.PDE.divVec (fun y ↦ (u₂ y s * clampPhi Φ η B_v (v₂ y s)) •
          gradient (fun z ↦ v₂ z s) y) x + clampF f B_u η B_v (u₂ x s) (v₂ x s)) s ∧
      HasDerivAt (v₂ x) (d₂ * Δ (fun y ↦ v₂ y s) x - α * v₂ x s +
        clampG g B_u η B_v (u₂ x s) (v₂ x s)) s)
    (hv_grad₁ : ∀ t ∈ Ioc 0 T₁,
      ‖continuousOnClosureVecToLp Ω (ENNReal.ofReal q)
        (gradient (fun y ↦ v₁ y t))‖ ≤ M_gr)
    (hv_grad₂ : ∀ t ∈ Ioc 0 T₁,
      ‖continuousOnClosureVecToLp Ω (ENNReal.ofReal q)
        (gradient (fun y ↦ v₂ y t))‖ ≤ M_gr)
    (ht_star_Icc : t_star ∈ Icc 0 T₁)
    (ht_star_eq_on : ∀ x ∈ closure Ω, ∀ s ∈ Icc 0 t_star, u₁ x s = u₂ x s ∧ v₁ x s = v₂ x s)
    (hlt_T₁ : t_star < T₁) :
    ∃ τ > 0, t_star + τ ≤ T₁ ∧
      ∀ x ∈ closure Ω, ∀ s ∈ Icc 0 (t_star + τ), u₁ x s = u₂ x s ∧ v₁ x s = v₂ x s := by
  have hΩb := hΩ.isSmoothBoundedDomain
  have hq1 : 1 ≤ q := by
    have h2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  obtain ⟨δ_stab, C_stab, hδ_pos, -, -, hDiff⟩ :=
    chemotaxis_shortTime_diff_bound hn hΩ hd₁ hd₂ hα_nn hq hBu.le hK_pos hMgr_nn
      hPhi3 hF_cd hG_cd hK_Phi3
      (fun k hk p ↦ (hK_FG k hk p).1) (fun k hk p ↦ (hK_FG k hk p).2)
  let τ : ℝ := min (T₁ - t_star) δ_stab
  have hτ_pos : 0 < τ := lt_min (sub_pos.mpr hlt_T₁) hδ_pos
  have hτ_δ : τ ≤ δ_stab := min_le_right _ _
  have hτ_T₁ : t_star + τ ≤ T₁ := by linarith [min_le_left (T₁ - t_star) δ_stab]
  let u₁_s : EuclideanSpace ℝ (Fin n) → ℝ → ℝ := fun x r ↦ u₁ x (t_star + r)
  let v₁_s : EuclideanSpace ℝ (Fin n) → ℝ → ℝ := fun x r ↦ v₁ x (t_star + r)
  let u₂_s : EuclideanSpace ℝ (Fin n) → ℝ → ℝ := fun x r ↦ u₂ x (t_star + r)
  let v₂_s : EuclideanSpace ℝ (Fin n) → ℝ → ℝ := fun x r ↦ v₂ x (t_star + r)
  have hsh_cc : ∀ r ∈ Icc 0 τ, t_star + r ∈ Icc 0 T₁ :=
    fun r hr ↦ ⟨by linarith [ht_star_Icc.1, hr.1], by linarith [hr.2]⟩
  have hsh_oc : ∀ r ∈ Ioc 0 τ, t_star + r ∈ Ioc 0 T₁ :=
    fun r hr ↦ ⟨by linarith [ht_star_Icc.1, hr.1], by linarith [hr.2]⟩
  let shMap : EuclideanSpace ℝ (Fin n) × ℝ → EuclideanSpace ℝ (Fin n) × ℝ :=
    fun p ↦ (p.1, t_star + p.2)
  have hmap_cont : Continuous shMap :=
    continuous_fst.prodMk (continuous_const.add continuous_snd)
  have hmap_cc : ContinuousOn shMap (closure Ω ×ˢ Icc 0 τ) := hmap_cont.continuousOn
  have hmap_oo : ContinuousOn shMap (closure Ω ×ˢ Ioo 0 τ) := hmap_cont.continuousOn
  have hmap_oc : ContinuousOn shMap (closure Ω ×ˢ Ioc 0 τ) := hmap_cont.continuousOn
  have hmaps_cc : MapsTo shMap (closure Ω ×ˢ Icc 0 τ) (closure Ω ×ˢ Ico 0 T) :=
    fun p hp ↦ ⟨hp.1, hIcc_Ico (hsh_cc p.2 hp.2)⟩
  have hmaps_oo : MapsTo shMap (closure Ω ×ˢ Ioo 0 τ) (closure Ω ×ˢ Ioo 0 T) :=
    fun p hp ↦ ⟨hp.1, hIoc_Ioo (hsh_oc p.2 ⟨hp.2.1, hp.2.2.le⟩)⟩
  have hmaps_oc : MapsTo shMap (closure Ω ×ˢ Ioc 0 τ) (closure Ω ×ˢ Ioo 0 T) :=
    fun p hp ↦ ⟨hp.1, hIoc_Ioo (hsh_oc p.2 hp.2)⟩
  have hzero_enorm : domainW1pENorm Ω (ENNReal.ofReal q) (fun x ↦ v₁_s x 0 - v₂_s x 0) = 0 := by
    have h0_eq : (fun x ↦ v₁_s x 0 - v₂_s x 0) =ᵐ[volume.restrict Ω] fun _ ↦ (0 : ℝ) := by
      filter_upwards [ae_restrict_mem hΩb.isOpen.measurableSet] with x hx
      dsimp only [v₁_s, v₂_s]
      rw [add_zero, (ht_star_eq_on x (subset_closure hx) t_star
        ⟨ht_star_Icc.1, le_rfl⟩).2, sub_self]
    rw [domainW1pENorm_congr_ae hΩb.isOpen h0_eq]
    have h0_le := domainW1pENorm_le_of_c1_closure hΩb hq1 le_rfl le_rfl
      (v := fun _ : EuclideanSpace ℝ (Fin n) ↦ (0 : ℝ)) (fun _ _ ↦ contDiffAt_const)
      ((continuousOn_const (c := (0 : EuclideanSpace ℝ (Fin n)))).congr fun x _ ↦
        by simp [gradient])
      (fun _ _ ↦ by simp)
      (by
        have hgr0 : gradient (fun _ : EuclideanSpace ℝ (Fin n) ↦ (0 : ℝ)) = 0 := by
          ext x i; simp [gradient]
        have hlp0 : continuousOnClosureVecToLp Ω (ENNReal.ofReal q) 0 = 0 := by
          rw [Lp.ext_iff]
          exact (coeFn_continuousOnClosureVecToLp hΩb.isOpen.measurableSet
            hΩb.isBounded _ continuousOn_const).trans (Lp.coeFn_zero _ _ _).symm
        rw [hgr0, hlp0]; simp)
    simpa using h0_le
  obtain ⟨hc0_z, -⟩ := hDiff hτ_pos hτ_δ le_rfl
    (u₁ := u₁_s) (v₁ := v₁_s) (u₂ := u₂_s) (v₂ := v₂_s)
    ((hsol₁.2.2.2.2.2.1.comp hmap_cc hmaps_cc).congr fun _ _ ↦ rfl)
    ((hsol₁.2.2.2.2.2.2.1.comp hmap_cc hmaps_cc).congr fun _ _ ↦ rfl)
    ((hsol₂.2.2.2.2.2.1.comp hmap_cc hmaps_cc).congr fun _ _ ↦ rfl)
    ((hsol₂.2.2.2.2.2.2.1.comp hmap_cc hmaps_cc).congr fun _ _ ↦ rfl)
    (fun r hr x hx ↦ by
      have h_oo := hIoc_Ioo (hsh_oc r ⟨hr.1, hr.2.le⟩)
      exact ⟨(hsol₁.2.2.2.2.2.2.2.1 _ h_oo x hx).1, (hsol₁.2.2.2.2.2.2.2.1 _ h_oo x hx).2,
        (hsol₂.2.2.2.2.2.2.2.1 _ h_oo x hx).1, (hsol₂.2.2.2.2.2.2.2.1 _ h_oo x hx).2⟩)
    (fun r hr x hx ↦ by
      have h_oo := hIoc_Ioo (hsh_oc r hr)
      exact ⟨(hsol₁.2.2.2.2.2.2.2.1 _ h_oo x hx).2.of_le one_le_two,
        (hsol₂.2.2.2.2.2.2.2.1 _ h_oo x hx).2.of_le one_le_two⟩)
    ((hsol₁.2.2.2.2.2.2.2.2.1.comp hmap_oo hmaps_oo).congr fun _ _ ↦ rfl)
    ((hsol₂.2.2.2.2.2.2.2.2.1.comp hmap_oo hmaps_oo).congr fun _ _ ↦ rfl)
    ((hsol₁.2.2.2.2.2.2.2.2.2.1.comp hmap_oc hmaps_oc).congr fun _ _ ↦ rfl)
    ((hsol₂.2.2.2.2.2.2.2.2.2.1.comp hmap_oc hmaps_oc).congr fun _ _ ↦ rfl)
    ((hsol₁.2.2.2.2.2.2.2.2.2.2.1.comp hmap_oo hmaps_oo).congr fun _ _ ↦ rfl)
    ((hsol₁.2.2.2.2.2.2.2.2.2.2.2.1.comp hmap_oo hmaps_oo).congr fun _ _ ↦ rfl)
    ((hsol₂.2.2.2.2.2.2.2.2.2.2.1.comp hmap_oo hmaps_oo).congr fun _ _ ↦ rfl)
    ((hsol₂.2.2.2.2.2.2.2.2.2.2.2.1.comp hmap_oo hmaps_oo).congr fun _ _ ↦ rfl)
    (fun x hx r hr ν hν ↦ by
      have h_oo := hIoc_Ioo (hsh_oc r ⟨hr.1, hr.2.le⟩)
      exact ⟨(hsol₁.2.2.2.2.2.2.2.2.2.2.2.2.2.2 x hx _ h_oo ν hν).1,
        (hsol₁.2.2.2.2.2.2.2.2.2.2.2.2.2.2 x hx _ h_oo ν hν).2,
        (hsol₂.2.2.2.2.2.2.2.2.2.2.2.2.2.2 x hx _ h_oo ν hν).1,
        (hsol₂.2.2.2.2.2.2.2.2.2.2.2.2.2.2 x hx _ h_oo ν hν).2⟩)
    (fun x hx r hr ↦ by
      have h_oc := hsh_oc r ⟨hr.1, hr.2.le⟩
      have hlin : HasDerivAt (fun s : ℝ ↦ t_star + s) 1 r :=
        ((hasDerivAt_const r t_star).add (hasDerivAt_id r)).congr_deriv (by ring)
      obtain ⟨hp1u, hp1v⟩ := hpde₁ x hx _ h_oc
      obtain ⟨hp2u, hp2v⟩ := hpde₂ x hx _ h_oc
      exact ⟨(hp1u.comp r hlin).congr_deriv (mul_one _),
        (hp1v.comp r hlin).congr_deriv (mul_one _),
        (hp2u.comp r hlin).congr_deriv (mul_one _),
        (hp2v.comp r hlin).congr_deriv (mul_one _)⟩)
    (fun x hx r hr ↦ by
      obtain ⟨hu_in, -⟩ := hbox₂ x hx _ (hsh_cc r hr)
      dsimp only [u₂_s]
      rw [abs_of_nonneg hu_in.1]; exact hu_in.2)
    (fun r hr ↦ ⟨hv_grad₁ _ (hsh_oc r hr), hv_grad₂ _ (hsh_oc r hr)⟩)
    (domainW1pENorm_lt_top_iff.mp (by rw [hzero_enorm]; exact ENNReal.zero_lt_top))
    (fun x hx ↦ by
      dsimp only [u₁_s, u₂_s, v₁_s, v₂_s]
      obtain ⟨hu_eq, hv_eq⟩ := ht_star_eq_on x hx t_star ⟨ht_star_Icc.1, le_rfl⟩
      simp only [add_zero, hu_eq, hv_eq, sub_self, abs_zero, le_rfl, and_self])
    (by rw [hzero_enorm, ENNReal.toReal_zero])
  refine ⟨τ, hτ_pos, hτ_T₁, fun x hx s hs ↦ ?_⟩
  by_cases hle : s ≤ t_star
  · exact ht_star_eq_on x hx s ⟨hs.1, hle⟩
  · push Not at hle
    have hr_mem : s - t_star ∈ Icc 0 τ := ⟨by linarith, by linarith [hs.2]⟩
    obtain ⟨hu_z, hv_z⟩ := hc0_z x hx (s - t_star) hr_mem
    dsimp only [u₁_s, u₂_s, v₁_s, v₂_s] at hu_z hv_z
    rw [add_sub_cancel, mul_zero] at hu_z hv_z
    exact ⟨sub_eq_zero.mp (abs_nonpos_iff.mp hu_z),
           sub_eq_zero.mp (abs_nonpos_iff.mp hv_z)⟩

/-- **Classical uniqueness for quasilinear parabolic chemotaxis on smooth connected domains**
(`q > n`, `0 ≤ α`): any two classical solutions `(u₁, v₁)` and `(u₂, v₂)` on `[0, T)` with the same
initial data `(u₀, v₀)` (`v₀ ∈ C⁰(closure Ω) ∩ W^{1,q}(Ω)`) agree everywhere on
`closure Ω × [0, T)`. -/
theorem chemotaxis_classical_uniqueness_connected {n : ℕ} (hn : 2 ≤ n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : TauCeti.PDE.IsSmoothConnectedDomain Ω)
    {d₁ d₂ α q : ℝ} (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) (hα_nn : 0 ≤ α) (hq : (n : ℝ) < q)
    {Φ : ℝ → ℝ} (hΦ : ContDiffOn ℝ 3 Φ (Ioi 0))
    {f g : ℝ → ℝ → ℝ} (hf : ContDiff ℝ 2 (Function.uncurry f))
    (hg : ContDiff ℝ 2 (Function.uncurry g))
    (hf_nn : ∀ v > 0, 0 ≤ f 0 v) (hg_nn : ∀ u ≥ 0, ∀ v > 0, 0 ≤ g u v)
    {u₀ v₀ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hv₀_cont : ContinuousOn v₀ (closure Ω)) (hv₀_pos : ∀ x ∈ closure Ω, 0 < v₀ x)
    (hv₀_w1q : MemDomainW1p Ω (ENNReal.ofReal q) v₀)
    {u₁ v₁ u₂ v₂ : EuclideanSpace ℝ (Fin n) → ℝ → ℝ} {T : ℝ}
    (hsol₁ : IsChemotaxisClassicalSol Ω d₁ d₂ α Φ f g u₀ v₀ u₁ v₁ T)
    (hsol₂ : IsChemotaxisClassicalSol Ω d₁ d₂ α Φ f g u₀ v₀ u₂ v₂ T) :
    ∀ x ∈ closure Ω, ∀ t ∈ Ico 0 T, u₁ x t = u₂ x t ∧ v₁ x t = v₂ x t := by
  have hΩb := hΩ.isSmoothBoundedDomain
  have hΩ_ne : Ω.Nonempty := (TauCeti.PDE.isSmoothConnectedDomain_iff.mp hΩ).2.nonempty
  have hq1 : 1 ≤ q := by
    have h2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hT : 0 < T := hsol₁.1
  intro x_goal hx_goal t_goal ht_goal
  let T₁ : ℝ := (t_goal + T) / 2
  have hT₁_pos : 0 < T₁ := by dsimp [T₁]; linarith [ht_goal.1]
  have hT₁_lt : T₁ < T := by dsimp [T₁]; linarith [ht_goal.2]
  have ht_le_T₁ : t_goal ≤ T₁ := by dsimp [T₁]; linarith [ht_goal.2]
  have hIcc_Ico : Icc 0 T₁ ⊆ Ico 0 T := fun s hs ↦ ⟨hs.1, hs.2.trans_lt hT₁_lt⟩
  have hIoc_Ioo : Ioc 0 T₁ ⊆ Ioo 0 T := fun s hs ↦ ⟨hs.1, hs.2.trans_lt hT₁_lt⟩
  obtain ⟨η₁, hη₁_pos, hη₁_le⟩ :=
    chemotaxis_chemical_lower_bound hn hΩb hΩ_ne hd₂ hg_nn hv₀_cont hv₀_pos hsol₁
  obtain ⟨η₂, hη₂_pos, hη₂_le⟩ :=
    chemotaxis_chemical_lower_bound hn hΩb hΩ_ne hd₂ hg_nn hv₀_cont hv₀_pos hsol₂
  let η : ℝ := min η₁ η₂
  have hη : 0 < η := lt_min hη₁_pos hη₂_pos
  have hKcpt : IsCompact (closure Ω ×ˢ Icc 0 T₁) := hΩb.isCompact_closure.prod isCompact_Icc
  obtain ⟨Mu₁, hMu₁⟩ := hKcpt.exists_bound_of_continuousOn
    (hsol₁.2.2.2.2.2.1.mono (prod_mono Subset.rfl hIcc_Ico))
  obtain ⟨Mu₂, hMu₂⟩ := hKcpt.exists_bound_of_continuousOn
    (hsol₂.2.2.2.2.2.1.mono (prod_mono Subset.rfl hIcc_Ico))
  obtain ⟨Mv₁, hMv₁⟩ := hKcpt.exists_bound_of_continuousOn
    (hsol₁.2.2.2.2.2.2.1.mono (prod_mono Subset.rfl hIcc_Ico))
  obtain ⟨Mv₂, hMv₂⟩ := hKcpt.exists_bound_of_continuousOn
    (hsol₂.2.2.2.2.2.2.1.mono (prod_mono Subset.rfl hIcc_Ico))
  let B_u : ℝ := max 1 (max Mu₁ Mu₂ + 1)
  let B_v : ℝ := max (η + 1) (max Mv₁ Mv₂ + 1)
  have hBu : 0 < B_u := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hBv : η < B_v := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  obtain ⟨K, hK_pos, hPhi3, hF_cd, hG_cd, hPhi_eq, hFG_eq, -, -, hK_Phi3, hK_FG⟩ :=
    exists_clamped_chemotaxis_bounds hΦ hf hg hf_nn hg_nn hBu hη hBv
  obtain ⟨hG_bd0, -, -⟩ := c2_lip_and_second_diff hG_cd hK_pos.le
    fun k hk p ↦ (hK_FG k hk p).2
  -- Box membership of `(u₁, v₁)` and `(u₂, v₂)` on `closure Ω × [0, T₁]`.
  have hbox₁ : ∀ x ∈ closure Ω, ∀ s ∈ Icc 0 T₁,
      u₁ x s ∈ Icc 0 B_u ∧ v₁ x s ∈ Ioo (η / 2) B_v := fun x hx s hs ↦ by
    have hu_le : |u₁ x s| ≤ Mu₁ := by simpa [Real.norm_eq_abs] using hMu₁ (x, s) ⟨hx, hs⟩
    have hv_le : |v₁ x s| ≤ Mv₁ := by simpa [Real.norm_eq_abs] using hMv₁ (x, s) ⟨hx, hs⟩
    have hu_nn : 0 ≤ u₁ x s := hsol₁.2.2.2.1 x hx s (hIcc_Ico hs)
    have hv_lo : η ≤ v₁ x s := (min_le_left _ _).trans (hη₁_le s (hIcc_Ico hs) x hx)
    refine ⟨⟨hu_nn, ?_⟩, ⟨by linarith, ?_⟩⟩
    · exact ((le_abs_self _).trans hu_le).trans
        ((by linarith [le_max_left Mu₁ Mu₂] : Mu₁ ≤ max Mu₁ Mu₂ + 1).trans (le_max_right 1 _))
    · exact ((le_abs_self _).trans hv_le).trans_lt
        (lt_of_lt_of_le (by linarith [le_max_left Mv₁ Mv₂] : Mv₁ < max Mv₁ Mv₂ + 1)
          (le_max_right _ _))
  have hbox₂ : ∀ x ∈ closure Ω, ∀ s ∈ Icc 0 T₁,
      u₂ x s ∈ Icc 0 B_u ∧ v₂ x s ∈ Ioo (η / 2) B_v := fun x hx s hs ↦ by
    have hu_le : |u₂ x s| ≤ Mu₂ := by simpa [Real.norm_eq_abs] using hMu₂ (x, s) ⟨hx, hs⟩
    have hv_le : |v₂ x s| ≤ Mv₂ := by simpa [Real.norm_eq_abs] using hMv₂ (x, s) ⟨hx, hs⟩
    have hu_nn : 0 ≤ u₂ x s := hsol₂.2.2.2.1 x hx s (hIcc_Ico hs)
    have hv_lo : η ≤ v₂ x s := (min_le_right _ _).trans (hη₂_le s (hIcc_Ico hs) x hx)
    refine ⟨⟨hu_nn, ?_⟩, ⟨by linarith, ?_⟩⟩
    · exact ((le_abs_self _).trans hu_le).trans
        ((by linarith [le_max_right Mu₁ Mu₂] : Mu₂ ≤ max Mu₁ Mu₂ + 1).trans (le_max_right 1 _))
    · exact ((le_abs_self _).trans hv_le).trans_lt
        (lt_of_lt_of_le (by linarith [le_max_right Mv₁ Mv₂] : Mv₂ < max Mv₁ Mv₂ + 1)
          (le_max_right _ _))
  -- Both `(u₁, v₁)` and `(u₂, v₂)` satisfy the clamped PDE on `Ω × (0, T₁]`.
  have hpde_clamp : ∀ {u v : EuclideanSpace ℝ (Fin n) → ℝ → ℝ},
      IsChemotaxisClassicalSol Ω d₁ d₂ α Φ f g u₀ v₀ u v T →
      (∀ x ∈ closure Ω, ∀ s ∈ Icc 0 T₁, u x s ∈ Icc 0 B_u ∧ v x s ∈ Ioo (η / 2) B_v) →
      ∀ x ∈ Ω, ∀ s ∈ Ioc 0 T₁,
        HasDerivAt (u x) (d₁ * Δ (fun y ↦ u y s) x -
          TauCeti.PDE.divVec (fun y ↦ (u y s * clampPhi Φ η B_v (v y s)) •
            gradient (fun z ↦ v z s) y) x + clampF f B_u η B_v (u x s) (v x s)) s ∧
        HasDerivAt (v x) (d₂ * Δ (fun y ↦ v y s) x - α * v x s +
          clampG g B_u η B_v (u x s) (v x s)) s := by
    intro u v hsol hbox x hx s hs
    have hs_oo := hIoc_Ioo hs
    have hs_cc : s ∈ Icc 0 T₁ := ⟨hs.1.le, hs.2⟩
    have hxcl := subset_closure hx
    obtain ⟨hu_in, hv_in⟩ := hbox x hxcl s hs_cc
    have hv_cont_at : ContinuousAt (fun y ↦ v y s) x :=
      (hsol.2.2.2.2.2.2.2.1 s hs_oo x hxcl).2.continuousAt
    have hev_v : ∀ᶠ y in 𝓝 x, v y s ∈ Icc (η / 2) B_v :=
      Filter.mem_of_superset (hv_cont_at.preimage_mem_nhds (isOpen_Ioo.mem_nhds hv_in))
        fun y hy ↦ Ioo_subset_Icc_self hy
    have hdiv_eq : TauCeti.PDE.divVec (fun y ↦ (u y s * clampPhi Φ η B_v (v y s)) •
          gradient (fun z ↦ v z s) y) x =
        TauCeti.PDE.divVec (fun y ↦ (u y s * Φ (v y s)) •
          gradient (fun z ↦ v z s) y) x := by
      refine divVec_congr_nhds ?_
      filter_upwards [hev_v] with y hy
      rw [hPhi_eq _ hy]
    obtain ⟨hf_eq, hg_eq⟩ := hFG_eq _ hu_in _ (Ioo_subset_Icc_self hv_in)
    rw [hdiv_eq, hf_eq, hg_eq]
    exact ⟨hsol.2.2.2.2.2.2.2.2.2.2.2.2.1 x hx s hs_oo,
           hsol.2.2.2.2.2.2.2.2.2.2.2.2.2.1 x hx s hs_oo⟩
  -- Uniform `L^q` bound on `∇v₁` and `∇v₂` over `(0, T₁]`.
  obtain ⟨lam₁_g, C_init, C_forc, hlam_g, hCinit_pos, hCforc_pos, hDuh_v_lq⟩ :=
    lq_grad_duhamel_scalar_forcing_bound hn hΩ hq
  let C_vol : ℝ := max 1 ((volume Ω).toReal ^ (1 / q))
  have hCvol_pos : 0 < C_vol := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let M_gr : ℝ := C_init * (domainW1pENorm Ω (ENNReal.ofReal q) v₀).toReal +
    C_forc * (C_vol * K) * (d₂⁻¹ * duhamelKernelIntegral (1 / 2) lam₁_g)
  have hMgr_nn : 0 ≤ M_gr := add_nonneg (mul_nonneg hCinit_pos.le ENNReal.toReal_nonneg)
    (mul_nonneg (mul_nonneg hCforc_pos.le (mul_nonneg hCvol_pos.le hK_pos.le))
      (mul_nonneg (inv_nonneg.mpr hd₂.le)
        (duhamelKernelIntegral_pos (by norm_num) hlam_g).le))
  have hv_grad_lq : ∀ {u v : EuclideanSpace ℝ (Fin n) → ℝ → ℝ},
      IsChemotaxisClassicalSol Ω d₁ d₂ α Φ f g u₀ v₀ u v T →
      (∀ x ∈ closure Ω, ∀ s ∈ Icc 0 T₁, u x s ∈ Icc 0 B_u ∧ v x s ∈ Ioo (η / 2) B_v) →
      ∀ t ∈ Ioc 0 T₁,
        ‖continuousOnClosureVecToLp Ω (ENNReal.ofReal q)
          (gradient (fun y ↦ v y t))‖ ≤ M_gr := by
    intro u v hsol hbox t ht
    have ht_oo := hIoc_Ioo ht
    let G_fn : EuclideanSpace ℝ (Fin n) → ℝ → ℝ := fun x s ↦ clampG g B_u η B_v (u x s) (v x s)
    have hsub_co : Ioo 0 t ⊆ Ico 0 T := fun s hs ↦ ⟨hs.1.le, hs.2.trans ht_oo.2⟩
    have hG_c : ContinuousOn (Function.uncurry G_fn) (closure Ω ×ˢ Ioo 0 t) :=
      hG_cd.continuous.comp_continuousOn
        ((hsol.2.2.2.2.2.1.mono (prod_mono Subset.rfl hsub_co)).prodMk
          (hsol.2.2.2.2.2.2.1.mono (prod_mono Subset.rfl hsub_co)))
    have hraw := hDuh_v_lq hd₂ hα_nn ht.1 (mul_nonneg hCvol_pos.le hK_pos.le)
      hv₀_cont hv₀_w1q
      (hsol.2.2.2.2.2.2.1.mono (prod_mono Subset.rfl
        fun s hs ↦ ⟨hs.1, hs.2.trans_lt ht_oo.2⟩))
      hsol.2.2.1
      (fun s hs x hx ↦ (hsol.2.2.2.2.2.2.2.1 s ⟨hs.1, hs.2.trans ht_oo.2⟩ x hx).2)
      (fun x hx ↦ (hsol.2.2.2.2.2.2.2.1 t ht_oo x hx).2.of_le one_le_two)
      (hsol.2.2.2.2.2.2.2.2.2.1.comp (continuousOn_id.prodMk continuousOn_const)
        fun x hx ↦ ⟨hx, ht_oo⟩)
      (hsol.2.2.2.2.2.2.2.2.2.2.2.1.mono (prod_mono Subset.rfl
        fun s hs ↦ ⟨hs.1, hs.2.trans ht_oo.2⟩))
      (fun x hx s hs ν hν ↦
        (hsol.2.2.2.2.2.2.2.2.2.2.2.2.2.2 x hx s ⟨hs.1, hs.2.trans ht_oo.2⟩ ν hν).2)
      hG_c
      (fun x hx s hs ↦ (hpde_clamp hsol hbox x hx s ⟨hs.1, hs.2.le.trans ht.2⟩).2)
      (fun s hs ↦ norm_continuousOnClosureToLp_le_sup hΩb hq1 hK_pos.le
        (hG_c.comp (continuousOn_id.prodMk continuousOn_const) fun x hx ↦ ⟨hx, hs⟩)
        fun x _ ↦ hG_bd0 (_, _))
    have hm := mul_le_mul_of_nonneg_left
      (min_le_right (t + d₂ ^ (-(1 / 2 : ℝ)) * (2 * t ^ (1 / 2 : ℝ)))
        (d₂⁻¹ * duhamelKernelIntegral (1 / 2) lam₁_g))
      (mul_nonneg hCforc_pos.le (mul_nonneg hCvol_pos.le hK_pos.le))
    dsimp only [M_gr]; linarith
  -- Connected-continuation argument via `chemotaxis_uniqueness_extend_step`.
  let S_eq : Set ℝ :=
    {τ ∈ Icc 0 T₁ | ∀ x ∈ closure Ω, ∀ s ∈ Icc 0 τ, u₁ x s = u₂ x s ∧ v₁ x s = v₂ x s}
  have h0_mem : (0 : ℝ) ∈ S_eq := ⟨left_mem_Icc.mpr hT₁_pos.le, fun x hx s hs ↦ by
    have hs0 : s = 0 := le_antisymm hs.2 hs.1
    rw [hs0, hsol₁.2.1 x hx, hsol₂.2.1 x hx, hsol₁.2.2.1 x hx, hsol₂.2.2.1 x hx]
    exact ⟨rfl, rfl⟩⟩
  have hS_bdd : BddAbove S_eq := ⟨T₁, fun _ h ↦ h.1.2⟩
  let t_star : ℝ := sSup S_eq
  have ht_star_Icc : t_star ∈ Icc 0 T₁ :=
    ⟨le_csSup hS_bdd h0_mem, csSup_le ⟨0, h0_mem⟩ fun _ h ↦ h.1.2⟩
  have ht_star_mem : t_star ∈ S_eq := by
    refine ⟨ht_star_Icc, fun x hx s hs ↦ ?_⟩
    rcases hs.2.eq_or_lt with hs_eq | hs_lt
    · rw [hs_eq]
      rcases ht_star_Icc.1.eq_or_lt with hts0 | hts_pos
      · rw [← hts0]; exact h0_mem.2 x hx 0 (left_mem_Icc.mpr le_rfl)
      · have hne_bot : (𝓝[<] t_star).NeBot := nhdsLT_neBot t_star
        have hIoo_nhds : Icc 0 T₁ ∈ 𝓝[<] t_star :=
          Filter.mem_of_superset (Ioo_mem_nhdsLT hts_pos)
            fun r hr ↦ ⟨hr.1.le, hr.2.le.trans ht_star_Icc.2⟩
        have hu1_t : Tendsto (u₁ x) (𝓝[<] t_star) (𝓝 (u₁ x t_star)) :=
          (hsol₁.2.2.2.2.2.1.comp (continuousOn_const.prodMk continuousOn_id)
            (fun r (hr : r ∈ Icc 0 T₁) ↦ ⟨hx, hIcc_Ico hr⟩)
              t_star ht_star_Icc).mono_of_mem_nhdsWithin hIoo_nhds
        have hu2_t : Tendsto (u₂ x) (𝓝[<] t_star) (𝓝 (u₂ x t_star)) :=
          (hsol₂.2.2.2.2.2.1.comp (continuousOn_const.prodMk continuousOn_id)
            (fun r (hr : r ∈ Icc 0 T₁) ↦ ⟨hx, hIcc_Ico hr⟩)
              t_star ht_star_Icc).mono_of_mem_nhdsWithin hIoo_nhds
        have hv1_t : Tendsto (v₁ x) (𝓝[<] t_star) (𝓝 (v₁ x t_star)) :=
          (hsol₁.2.2.2.2.2.2.1.comp (continuousOn_const.prodMk continuousOn_id)
            (fun r (hr : r ∈ Icc 0 T₁) ↦ ⟨hx, hIcc_Ico hr⟩)
              t_star ht_star_Icc).mono_of_mem_nhdsWithin hIoo_nhds
        have hv2_t : Tendsto (v₂ x) (𝓝[<] t_star) (𝓝 (v₂ x t_star)) :=
          (hsol₂.2.2.2.2.2.2.1.comp (continuousOn_const.prodMk continuousOn_id)
            (fun r (hr : r ∈ Icc 0 T₁) ↦ ⟨hx, hIcc_Ico hr⟩)
              t_star ht_star_Icc).mono_of_mem_nhdsWithin hIoo_nhds
        have hev_eq : ∀ᶠ r in 𝓝[<] t_star, u₁ x r = u₂ x r ∧ v₁ x r = v₂ x r := by
          filter_upwards [Ioo_mem_nhdsLT hts_pos] with r hr
          obtain ⟨τ, hτS, hrτ⟩ := (lt_csSup_iff hS_bdd ⟨0, h0_mem⟩).mp hr.2
          exact hτS.2 x hx r ⟨hr.1.le, hrτ.le⟩
        exact ⟨tendsto_nhds_unique (hu1_t.congr' (hev_eq.mono fun _ h ↦ h.1)) hu2_t,
               tendsto_nhds_unique (hv1_t.congr' (hev_eq.mono fun _ h ↦ h.2)) hv2_t⟩
    · obtain ⟨τ, hτS, hsτ⟩ := (lt_csSup_iff hS_bdd ⟨0, h0_mem⟩).mp hs_lt
      exact hτS.2 x hx s ⟨hs.1, hsτ.le⟩
  have ht_star_eq : t_star = T₁ := by
    by_contra hne
    obtain ⟨τ, hτ_pos, hτ_T₁, hτ_eq⟩ := chemotaxis_uniqueness_extend_step hn hΩ hd₁ hd₂
      hα_nn hq hBu hK_pos hMgr_nn hPhi3 hF_cd hG_cd hK_Phi3 hK_FG hIcc_Ico hIoc_Ioo
      hsol₁ hsol₂ hbox₂ (hpde_clamp hsol₁ hbox₁) (hpde_clamp hsol₂ hbox₂)
      (hv_grad_lq hsol₁ hbox₁) (hv_grad_lq hsol₂ hbox₂) ht_star_Icc ht_star_mem.2
      (lt_of_le_of_ne ht_star_Icc.2 hne)
    have hle_csup : t_star + τ ≤ t_star :=
      le_csSup hS_bdd ⟨⟨by linarith [ht_star_Icc.1], hτ_T₁⟩, hτ_eq⟩
    linarith
  rw [ht_star_eq] at ht_star_mem
  exact ht_star_mem.2 x_goal hx_goal t_goal ⟨ht_goal.1, ht_le_T₁⟩

end DifferenceAndUniqueness

end PaperLib.Analysis.PDE

end
