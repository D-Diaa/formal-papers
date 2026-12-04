/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Variational.SzulkinFunctional

/-!
# Clarke–Lebourg Descent Deformation for Szulkin Functionals

Compact-set Clarke–Lebourg descent deformation lemma (`TauCeti.exists_clarke_descent_deformation`)
for `TauCeti.SzulkinFunctional`, constructing a continuous bounded vector field vanishing on a
closed sublevel set and boundary set while decreasing `F.action` along line segments in `F.domPhi`.

## Main declarations

* `TauCeti.exists_clarke_descent_deformation`.
-/

@[expose] public section

noncomputable section

open Filter Set Topology Metric
open scoped ENNReal NNReal

namespace TauCeti

/-! ### Compact-set Clarke–Lebourg descent deformation -/

section DescentDeformation

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

private lemma continuous_sum_finset' {α β M : Type*} [TopologicalSpace α] [AddCommMonoid M]
    [TopologicalSpace M] [ContinuousAdd M] (s : Finset β) {f : β → α → M}
    (hf : ∀ b ∈ s, Continuous (f b)) : Continuous fun a ↦ ∑ b ∈ s, f b a := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert b s hbs ih =>
    simp_rw [Finset.sum_insert hbs]
    exact (hf b (Finset.mem_insert_self b s)).add
      (ih fun c hc ↦ hf c (Finset.mem_insert_of_mem hc))

/-- Convexity inequality for `F.psi` on a finite convex combination supported on `x` and `ξ k`. -/
private lemma psi_convex_comb_le (F : SzulkinFunctional X) {m : ℕ} {x : X} {ξ : Fin m → X}
    {a : Fin m → ℝ} (hx : x ∈ F.domPsi) (hξ : ∀ k, ξ k ∈ F.domPsi)
    (ha_nonneg : ∀ k, 0 ≤ a k) (ha_sum : ∑ k, a k ≤ 1) :
    F.psi ((1 - ∑ k, a k) • x + ∑ k, a k • ξ k) ≤
      (((1 - ∑ k, a k) * (F.psi x).toReal +
        ∑ k, a k * (F.psi (ξ k)).toReal : ℝ) : EReal) := by
  let S_epi : Set (X × ℝ) := {p : X × ℝ | F.psi p.1 ≤ p.2}
  let p : Option (Fin m) → X × ℝ := fun o ↦ match o with
    | none => (x, (F.psi x).toReal)
    | some k => (ξ k, (F.psi (ξ k)).toReal)
  let w : Option (Fin m) → ℝ := fun o ↦ match o with
    | none => 1 - ∑ k, a k
    | some k => a k
  have hp_mem : ∀ o ∈ (Finset.univ : Finset (Option (Fin m))), p o ∈ S_epi := fun o _ ↦ by
    cases o with
    | none => simp only [S_epi, mem_ofPred_eq, p]; exact (F.psi_eq_coe_toReal hx).le
    | some k => simp only [S_epi, mem_ofPred_eq, p]; exact (F.psi_eq_coe_toReal (hξ k)).le
  have hw_nonneg : ∀ o ∈ (Finset.univ : Finset (Option (Fin m))), 0 ≤ w o := fun o _ ↦ by
    cases o with
    | none => simp only [w]; linarith
    | some k => exact ha_nonneg k
  have hw_sum : ∑ o : Option (Fin m), w o = 1 := by
    rw [Fintype.sum_option]; simp [w]
  have hmem := F.convex_epigraph_psi.sum_mem hw_nonneg hw_sum hp_mem
  have hfst : (∑ o : Option (Fin m), w o • p o).1 =
      (1 - ∑ k, a k) • x + ∑ k, a k • ξ k := by
    rw [Fintype.sum_option]
    simp [w, p, Prod.fst_sum]
  have hsnd : (∑ o : Option (Fin m), w o • p o).2 =
      (1 - ∑ k, a k) * (F.psi x).toReal + ∑ k, a k * (F.psi (ξ k)).toReal := by
    rw [Fintype.sum_option]
    simp [w, p, smul_eq_mul, Prod.snd_sum]
  change F.psi (∑ o : Option (Fin m), w o • p o).1 ≤
    ((∑ o : Option (Fin m), w o • p o).2 : EReal) at hmem
  rwa [hfst, hsnd] at hmem

/-- **Compact-set Clarke–Lebourg descent deformation**: given compact `S ⊆ C ⊆ F.domAction`, a
closed set `C_low ⊆ C` disjoint from `S`, a closed set `B` disjoint from `S`, and strict local
descent directions `ξ_x ≠ x` for every `x ∈ S` with slope `< -μ` (`μ > 0`), there exist
`δ > 0` and a continuous bounded vector field `w : X → X` (`‖w x‖ ≤ 1` everywhere,
vanishing on `C_low ∪ B`) such that for every `s ∈ (0, δ]`, `y ↦ y + s • w y` keeps `C` inside
`F.domPhi` with `F.action (y + s • w y) ≤ F.action y` on `C` and
`F.action (y + s • w y) ≤ F.action y - s * μ` on `S`. -/
theorem exists_clarke_descent_deformation (F : SzulkinFunctional X)
    {C S C_low B : Set X} (hC_dom : C ⊆ F.domAction)
    (hS_ne : S.Nonempty) (hS_comp : IsCompact S) (hS_sub : S ⊆ C)
    (hLow_cl : IsClosed C_low) (hLow_disj : Disjoint S C_low)
    (hB_cl : IsClosed B) (hB_disj : Disjoint S B) {μ : ℝ} (hμ : 0 < μ)
    (hdesc : ∀ x ∈ S, ∃ ξ : X, ξ ≠ x ∧ ξ ∈ F.domPsi ∧
      (clarkeDirDeriv F.phiFun x (ξ - x) : EReal) + F.psi ξ <
        F.psi x + ((-μ * ‖ξ - x‖ : ℝ) : EReal)) :
    ∃ δ > (0 : ℝ), ∃ w : X → X, Continuous w ∧ (∀ y : X, ‖w y‖ ≤ 1) ∧
      (∀ y ∈ C_low ∪ B, w y = 0) ∧
      ∀ s ∈ Ioc (0 : ℝ) δ, ∀ y ∈ C,
        (∀ τ ∈ Icc (0 : ℝ) 1, y + (τ * s) • w y ∈ F.domPhi) ∧
        F.action (y + s • w y) ≤ F.action y ∧
        (y ∈ S → F.action (y + s • w y) ≤ F.action y + ((-s * μ : ℝ) : EReal)) := by
  classical
  have hloc (x : X) : ∃ (r : ℝ) (ξ : X), x ∈ S →
      0 < r ∧ r ≤ ‖ξ - x‖ / 2 ∧
      Metric.closedBall x r ⊆ F.domPhi ∧
      Disjoint (Metric.closedBall x r) C_low ∧
      Disjoint (Metric.closedBall x r) B ∧
      ξ ≠ x ∧ ξ ∈ F.domPsi ∧
      ∀ u ∈ Metric.closedBall x r, ∀ z ∈ Metric.closedBall x r,
        (((F.psi ξ).toReal + clarkeDirDeriv F.phiFun z (ξ - u) +
          μ * ‖ξ - u‖ : ℝ) : EReal) < F.psi u := by
    by_cases hxS : x ∈ S
    · obtain ⟨ξ, hξ_ne, hξ_psi, hlt⟩ := hdesc x hxS
      have hx_dom : x ∈ F.domAction := hC_dom (hS_sub hxS)
      rw [F.psi_eq_coe_toReal hξ_psi, F.psi_eq_coe_toReal hx_dom.1, ← EReal.coe_add,
        ← EReal.coe_add, EReal.coe_lt_coe_iff] at hlt
      let d₀ : ℝ := (F.psi x).toReal - μ * ‖ξ - x‖ -
        ((F.psi ξ).toReal + clarkeDirDeriv F.phiFun x (ξ - x))
      have hd₀ : 0 < d₀ := by dsimp [d₀]; linarith
      let M₁ : ℝ := (F.psi x).toReal - d₀ / 4
      let M₂ : ℝ := clarkeDirDeriv F.phiFun x (ξ - x) + d₀ / 4
      have hM₁_lt : (M₁ : EReal) < F.psi x := by
        rw [F.psi_eq_coe_toReal hx_dom.1, EReal.coe_lt_coe_iff]; dsimp [M₁]; linarith
      have hpsi_nhds : ∀ᶠ u in 𝓝 x, (M₁ : EReal) < F.psi u :=
        F.lowerSemicontinuous_psi x M₁ hM₁_lt
      have hcd_nhds : ∀ᶠ p : X × X in 𝓝 (x, ξ - x),
          clarkeDirDeriv F.phiFun p.1 p.2 < M₂ :=
        eventually_clarkeDirDeriv_lt F.isOpen_domPhi F.locallyLipschitzOn_phiFun hx_dom.2
          (by dsimp [M₂]; linarith)
      have hpair_cont : ContinuousAt (fun q : X × X ↦ (q.1, ξ - q.2)) (x, x) := by fun_prop
      have hcd_pair : ∀ᶠ q : X × X in 𝓝 (x, x),
          clarkeDirDeriv F.phiFun q.1 (ξ - q.2) < M₂ :=
        hpair_cont.tendsto.eventually hcd_nhds
      rw [nhds_prod_eq] at hcd_pair
      obtain ⟨p₁, hp₁, p₂, hp₂, hp₁₂⟩ := Filter.eventually_prod_iff.mp hcd_pair
      have hnorm_nhds : ∀ᶠ u in 𝓝 x, μ * ‖ξ - u‖ < μ * ‖ξ - x‖ + d₀ / 4 := by
        have hc : ContinuousAt (fun u ↦ μ * ‖ξ - u‖) x := by fun_prop
        exact hc.tendsto.eventually (gt_mem_nhds (by linarith))
      have hdom_nhds : ∀ᶠ u in 𝓝 x, u ∈ F.domPhi := F.isOpen_domPhi.mem_nhds hx_dom.2
      have hlow_nhds : ∀ᶠ u in 𝓝 x, u ∈ C_lowᶜ :=
        hLow_cl.isOpen_compl.mem_nhds (disjoint_left.mp hLow_disj hxS)
      have hB_nhds : ∀ᶠ u in 𝓝 x, u ∈ Bᶜ :=
        hB_cl.isOpen_compl.mem_nhds (disjoint_left.mp hB_disj hxS)
      have hall : ∀ᶠ u in 𝓝 x, (M₁ : EReal) < F.psi u ∧ p₁ u ∧ p₂ u ∧
          μ * ‖ξ - u‖ < μ * ‖ξ - x‖ + d₀ / 4 ∧
          u ∈ F.domPhi ∧ u ∈ C_lowᶜ ∧ u ∈ Bᶜ :=
        hpsi_nhds.and (hp₁.and (hp₂.and (hnorm_nhds.and
          (hdom_nhds.and (hlow_nhds.and hB_nhds)))))
      obtain ⟨r₀, hr₀, hball⟩ := Metric.mem_nhds_iff.mp hall
      let r : ℝ := min (r₀ / 2) (‖ξ - x‖ / 2)
      have hr : 0 < r :=
        lt_min (half_pos hr₀) (half_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hξ_ne)))
      have hsub_ball : Metric.closedBall x r ⊆ Metric.ball x r₀ :=
        Metric.closedBall_subset_ball (lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr₀))
      refine ⟨r, ξ, fun _ ↦ ⟨hr, min_le_right _ _,
        fun u hu ↦ (hball (hsub_ball hu)).2.2.2.2.1,
        disjoint_left.mpr fun u hu huLow ↦ (hball (hsub_ball hu)).2.2.2.2.2.1 huLow,
        disjoint_left.mpr fun u hu huB ↦ (hball (hsub_ball hu)).2.2.2.2.2.2 huB,
        hξ_ne, hξ_psi, fun u hu z hz ↦ ?_⟩⟩
      have hu' := hball (hsub_ball hu)
      have hz' := hball (hsub_ball hz)
      have hcd_zu : clarkeDirDeriv F.phiFun z (ξ - u) < M₂ := hp₁₂ hz'.2.1 hu'.2.2.1
      have hnorm_u : μ * ‖ξ - u‖ < μ * ‖ξ - x‖ + d₀ / 4 := hu'.2.2.2.1
      have hlt_M₁ :
          (F.psi ξ).toReal + clarkeDirDeriv F.phiFun z (ξ - u) + μ * ‖ξ - u‖ < M₁ := by
        dsimp [M₁, M₂, d₀] at hcd_zu hnorm_u ⊢; linarith
      exact (EReal.coe_lt_coe_iff.mpr hlt_M₁).trans hu'.1
    · exact ⟨1, x, fun h ↦ (hxS h).elim⟩
  choose r_fn ξ_fn hloc_spec using hloc
  obtain ⟨T_set, hTS_set, hT_fin, hT_cov_set⟩ := hS_comp.elim_finite_subcover_image
    (c := fun x ↦ Metric.ball x (r_fn x / 2))
    (fun _ _ ↦ Metric.isOpen_ball)
    fun x hx ↦ mem_biUnion hx (Metric.mem_ball_self (half_pos (hloc_spec x hx).1))
  let T : Finset X := hT_fin.toFinset
  have hTS : (T : Set X) ⊆ S := by simpa [T] using hTS_set
  have hT_cov : S ⊆ ⋃ x ∈ T, Metric.ball x (r_fn x / 2) := by simpa [T] using hT_cov_set
  have hT_ne : T.Nonempty := by
    by_contra hTe
    rw [Finset.not_nonempty_iff_eq_empty.mp hTe] at hT_cov
    obtain ⟨x, hx⟩ := hS_ne
    simpa using hT_cov hx
  let m : ℕ := T.card
  have hm_pos : 0 < m := hT_ne.card_pos
  let e := T.equivFin
  let yk : Fin m → X := fun i ↦ (e.symm i : X)
  have hyk_S : ∀ i : Fin m, yk i ∈ S := fun i ↦ hTS (e.symm i).2
  let rk : Fin m → ℝ := fun i ↦ r_fn (yk i)
  let ξk : Fin m → X := fun i ↦ ξ_fn (yk i)
  let ψk : Fin m → X → ℝ := fun i y ↦ max 0 (rk i / 2 - dist y (yk i))
  have hψk_cont : ∀ i : Fin m, Continuous (ψk i) := fun i ↦ by fun_prop
  have hψk_nonneg : ∀ i y, 0 ≤ ψk i y := fun i _ ↦ le_max_left _ _
  have hψk_pos_iff : ∀ i y, 0 < ψk i y ↔ y ∈ Metric.ball (yk i) (rk i / 2) := fun i y ↦ by
    simp only [ψk, lt_max_iff, lt_self_iff_false, false_or, sub_pos, Metric.mem_ball]
  let sumPsi : X → ℝ := fun y ↦ ∑ i : Fin m, ψk i y
  have hsumPsi_cont : Continuous sumPsi :=
    continuous_sum_finset' Finset.univ fun i _ ↦ hψk_cont i
  have hsumPsi_nonneg : ∀ y, 0 ≤ sumPsi y :=
    fun y ↦ Finset.sum_nonneg fun i _ ↦ hψk_nonneg i y
  have hsumPsi_pos_S : ∀ y ∈ S, 0 < sumPsi y := fun y hy ↦ by
    obtain ⟨x, hxT, hxy⟩ := mem_iUnion₂.mp (hT_cov hy)
    let i : Fin m := e ⟨x, hxT⟩
    have hy_ball : y ∈ Metric.ball (yk i) (rk i / 2) := by
      simpa [yk, rk, i] using hxy
    have hpos : 0 < ψk i y := (hψk_pos_iff i y).mpr hy_ball
    exact lt_of_lt_of_le hpos
      (Finset.single_le_sum (fun j _ ↦ hψk_nonneg j y) (Finset.mem_univ i))
  obtain ⟨y₀, hy₀_S, hy₀_min⟩ := hS_comp.exists_isMinOn hS_ne hsumPsi_cont.continuousOn
  let c₀ : ℝ := sumPsi y₀
  have hc₀ : 0 < c₀ := hsumPsi_pos_S y₀ hy₀_S
  let g : Fin m → X → ℝ := fun i y ↦ ψk i y / max c₀ (sumPsi y)
  have hg_cont : ∀ i : Fin m, Continuous (g i) := fun i ↦
    (hψk_cont i).div (continuous_const.max hsumPsi_cont) fun y ↦
      (lt_of_lt_of_le hc₀ (le_max_left _ _)).ne'
  have hg_nonneg : ∀ i y, 0 ≤ g i y := fun i y ↦
    div_nonneg (hψk_nonneg i y) (le_trans hc₀.le (le_max_left _ _))
  have hg_sum_le : ∀ y, ∑ i : Fin m, g i y ≤ 1 := fun y ↦ by
    have hdenom : 0 < max c₀ (sumPsi y) := lt_of_lt_of_le hc₀ (le_max_left _ _)
    simp_rw [g, div_eq_mul_inv]
    rw [← Finset.sum_mul, ← div_eq_mul_inv, div_le_one hdenom]
    exact le_max_right _ _
  have hg_sum_S : ∀ y ∈ S, ∑ i : Fin m, g i y = 1 := fun y hy ↦ by
    have hc₀_le : c₀ ≤ sumPsi y := hy₀_min hy
    have hdenom : 0 < sumPsi y := hsumPsi_pos_S y hy
    simp_rw [g, div_eq_mul_inv]
    rw [← Finset.sum_mul, ← div_eq_mul_inv, max_eq_right hc₀_le, div_self hdenom.ne']
  let v : Fin m → X → X :=
    fun i y ↦ (max (‖ξk i - yk i‖ / 2) ‖ξk i - y‖)⁻¹ • (ξk i - y)
  have hv_cont : ∀ i : Fin m, Continuous (v i) := fun i ↦ by
    have hden_pos : ∀ y : X, max (‖ξk i - yk i‖ / 2) ‖ξk i - y‖ ≠ 0 := fun y ↦
      (lt_of_lt_of_le (half_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (hloc_spec (yk i)
        (hyk_S i)).2.2.2.2.2.1))) (le_max_left _ _)).ne'
    exact ((continuous_const.max (continuous_const.sub continuous_id).norm).inv₀
      hden_pos).smul (continuous_const.sub continuous_id)
  have hv_norm : ∀ i y, ‖v i y‖ ≤ 1 := fun i y ↦ by
    rw [norm_smul, Real.norm_eq_abs, abs_inv]
    have hpos : 0 < max (‖ξk i - yk i‖ / 2) ‖ξk i - y‖ :=
      lt_of_lt_of_le (half_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (hloc_spec (yk i)
        (hyk_S i)).2.2.2.2.2.1))) (le_max_left _ _)
    rw [abs_of_pos hpos, inv_mul_le_one₀ hpos]
    exact le_max_right _ _
  have hv_eq : ∀ i y, y ∈ Metric.ball (yk i) (rk i / 2) →
      v i y = ‖ξk i - y‖⁻¹ • (ξk i - y) := fun i y hy ↦ by
    have hr_le : rk i ≤ ‖ξk i - yk i‖ / 2 := (hloc_spec (yk i) (hyk_S i)).2.1
    have hdist : ‖y - yk i‖ < rk i / 2 := by simpa [dist_eq_norm] using hy
    have hhalf : ‖ξk i - yk i‖ / 2 ≤ ‖ξk i - y‖ := by
      have htri : ‖ξk i - yk i‖ ≤ ‖ξk i - y‖ + ‖y - yk i‖ := by
        simpa [sub_add_sub_cancel] using norm_add_le (ξk i - y) (y - yk i)
      linarith [norm_nonneg (ξk i - yk i)]
    simp [v, max_eq_right hhalf]
  let w : X → X := fun y ↦ ∑ i : Fin m, g i y • v i y
  have hw_cont : Continuous w :=
    continuous_sum_finset' Finset.univ fun i _ ↦ (hg_cont i).smul (hv_cont i)
  have hw_norm : ∀ y : X, ‖w y‖ ≤ 1 := fun y ↦ by
    calc ‖w y‖ ≤ ∑ i : Fin m, ‖g i y • v i y‖ := norm_sum_le _ _
      _ = ∑ i : Fin m, g i y * ‖v i y‖ := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hg_nonneg i y)]
      _ ≤ ∑ i : Fin m, g i y :=
        Finset.sum_le_sum fun i _ ↦ mul_le_of_le_one_right (hg_nonneg i y) (hv_norm i y)
      _ ≤ 1 := hg_sum_le y
  have hw_vanish : ∀ y ∈ C_low ∪ B, w y = 0 := fun y hy ↦ by
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hnot : y ∉ Metric.ball (yk i) (rk i / 2) := fun hball ↦ by
      have hcb : y ∈ Metric.closedBall (yk i) (rk i) :=
        Metric.ball_subset_closedBall (Metric.ball_subset_ball
          (half_le_self (hloc_spec (yk i) (hyk_S i)).1.le) hball)
      rcases hy with hyLow | hyB
      · exact disjoint_left.mp (hloc_spec (yk i) (hyk_S i)).2.2.2.1 hcb hyLow
      · exact disjoint_left.mp (hloc_spec (yk i) (hyk_S i)).2.2.2.2.1 hcb hyB
    have hψ0 : ψk i y = 0 := by
      by_contra hne
      exact hnot ((hψk_pos_iff i y).mp (lt_of_le_of_ne (hψk_nonneg i y) (Ne.symm hne)))
    simp [g, hψ0]
  obtain ⟨i₀, -, hi₀_min⟩ := Finset.univ.exists_min_image (fun i : Fin m ↦ rk i / 2)
    ⟨⟨0, hm_pos⟩, Finset.mem_univ _⟩
  let δ : ℝ := rk i₀ / 2
  have hδ : 0 < δ := half_pos (hloc_spec (yk i₀) (hyk_S i₀)).1
  have hδ_le : ∀ i : Fin m, δ ≤ rk i / 2 := fun i ↦ hi₀_min i (Finset.mem_univ i)
  refine ⟨δ, hδ, w, hw_cont, hw_norm, hw_vanish, fun s hs y hyC ↦ ?_⟩
  have hy_dom : y ∈ F.domAction := hC_dom hyC
  have hs_pos : 0 < s := hs.1
  have hs_le : s ≤ δ := hs.2
  have hmem_ball_of_g_pos : ∀ i : Fin m, 0 < g i y →
      y ∈ Metric.ball (yk i) (rk i / 2) := fun i hi ↦ by
    refine (hψk_pos_iff i y).mp ?_
    by_contra hle
    have hψ0 : ψk i y = 0 := le_antisymm (not_lt.mp hle) (hψk_nonneg i y)
    simp [g, hψ0] at hi
  have hmove_closedBall : ∀ i : Fin m, 0 < g i y → ∀ τ ∈ Icc (0 : ℝ) 1,
      y + (τ * s) • w y ∈ Metric.closedBall (yk i) (rk i) := fun i hi τ hτ ↦ by
    have hdist_y : dist y (yk i) < rk i / 2 := Metric.mem_ball.mp (hmem_ball_of_g_pos i hi)
    have hτs_nonneg : 0 ≤ τ * s := mul_nonneg hτ.1 hs_pos.le
    have hτs_le : τ * s ≤ rk i / 2 := by
      calc τ * s ≤ 1 * s := mul_le_mul_of_nonneg_right hτ.2 hs_pos.le
        _ = s := one_mul s
        _ ≤ δ := hs_le
        _ ≤ rk i / 2 := hδ_le i
    rw [Metric.mem_closedBall]
    calc dist (y + (τ * s) • w y) (yk i)
        ≤ dist (y + (τ * s) • w y) y + dist y (yk i) := dist_triangle _ _ _
      _ = ‖(τ * s) • w y‖ + dist y (yk i) := by rw [dist_eq_norm, add_sub_cancel_left]
      _ = (τ * s) * ‖w y‖ + dist y (yk i) := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hτs_nonneg]
      _ ≤ (τ * s) * 1 + dist y (yk i) := by gcongr; exact hw_norm y
      _ ≤ rk i / 2 + rk i / 2 := by linarith
      _ = rk i := add_halves _
  have hseg_dom : ∀ τ ∈ Icc (0 : ℝ) 1, y + (τ * s) • w y ∈ F.domPhi := fun τ hτ ↦ by
    by_cases hsum0 : sumPsi y = 0
    · have hw0 : w y = 0 := Finset.sum_eq_zero fun i _ ↦ by
        have hψ0 : ψk i y = 0 := le_antisymm
          ((Finset.single_le_sum (fun j _ ↦ hψk_nonneg j y) (Finset.mem_univ i)).trans
            hsum0.le)
          (hψk_nonneg i y)
        simp [g, hψ0]
      simpa [hw0] using hy_dom.2
    · have hsum_pos : 0 < sumPsi y := lt_of_le_of_ne (hsumPsi_nonneg y) (Ne.symm hsum0)
      have hex_pos : ∃ i : Fin m, 0 < ψk i y := by
        by_contra hnone
        push Not at hnone
        have hle0 : sumPsi y ≤ 0 := Finset.sum_nonpos fun i _ ↦ hnone i
        linarith
      obtain ⟨i, hi_pos⟩ := hex_pos
      have hgi_pos : 0 < g i y := div_pos hi_pos (lt_of_lt_of_le hc₀ (le_max_left _ _))
      exact (hloc_spec (yk i) (hyk_S i)).2.2.1 (hmove_closedBall i hgi_pos τ hτ)
  let α : Fin m → ℝ := fun i ↦ if 0 < g i y then g i y * ‖ξk i - y‖⁻¹ else 0
  have hα_nonneg : ∀ i, 0 ≤ α i := fun i ↦ by
    dsimp [α]; split_ifs with hi
    · exact mul_nonneg (hg_nonneg i y) (inv_nonneg.mpr (norm_nonneg _))
    · exact le_rfl
  have hsα_le_g : ∀ i, s * α i ≤ g i y := fun i ↦ by
    dsimp [α]; split_ifs with hi
    · have hy_ball := hmem_ball_of_g_pos i hi
      have hdist : ‖y - yk i‖ < rk i / 2 := by simpa [dist_eq_norm] using hy_ball
      have hr_le : rk i ≤ ‖ξk i - yk i‖ / 2 := (hloc_spec (yk i) (hyk_S i)).2.1
      have htri : ‖ξk i - yk i‖ ≤ ‖ξk i - y‖ + ‖y - yk i‖ := by
        simpa [sub_add_sub_cancel] using norm_add_le (ξk i - y) (y - yk i)
      have hr_lt_norm : rk i < ‖ξk i - y‖ := by
        have hr_pos : 0 < rk i := (hloc_spec (yk i) (hyk_S i)).1
        linarith
      have hs_lt_norm : s < ‖ξk i - y‖ := by
        have : rk i ≥ 2 * δ := by linarith [hδ_le i]
        linarith
      have hfrac_le : s * ‖ξk i - y‖⁻¹ ≤ 1 :=
        mul_inv_le_one_of_le₀ hs_lt_norm.le (norm_nonneg _)
      calc s * (g i y * ‖ξk i - y‖⁻¹) = g i y * (s * ‖ξk i - y‖⁻¹) := by ring
        _ ≤ g i y * 1 := mul_le_mul_of_nonneg_left hfrac_le (hg_nonneg i y)
        _ = g i y := mul_one _
    · simpa using hg_nonneg i y
  have hsα_sum_le : ∑ i : Fin m, s * α i ≤ 1 :=
    (Finset.sum_le_sum fun i _ ↦ hsα_le_g i).trans (hg_sum_le y)
  have hsw_eq : s • w y = ∑ i : Fin m, (s * α i) • (ξk i - y) := by
    simp only [w, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hi : 0 < g i y
    · rw [hv_eq i y (hmem_ball_of_g_pos i hi), smul_smul, smul_smul]
      simp [α, hi, mul_assoc]
    · have hg0 : g i y = 0 := le_antisymm (not_lt.mp hi) (hg_nonneg i y)
      simp [α, hg0]
  let y' : X := y + s • w y
  have hy'_eq : y' = (1 - ∑ i : Fin m, s * α i) • y + ∑ i : Fin m, (s * α i) • ξk i := by
    simp only [y', hsw_eq, sub_smul, one_smul, smul_sub, Finset.sum_sub_distrib,
      ← Finset.sum_smul]
    abel
  have hy'_domPhi : y' ∈ F.domPhi := by
    simpa [y'] using hseg_dom 1 (right_mem_Icc.mpr zero_le_one)
  have hpsi_y' : F.psi y' ≤
      (((1 - ∑ i : Fin m, s * α i) * (F.psi y).toReal +
        ∑ i : Fin m, (s * α i) * (F.psi (ξk i)).toReal : ℝ) : EReal) := by
    rw [hy'_eq]
    exact psi_convex_comb_le F hy_dom.1 (fun i ↦ (hloc_spec (yk i) (hyk_S i)).2.2.2.2.2.2.1)
      (fun i ↦ mul_nonneg hs_pos.le (hα_nonneg i)) hsα_sum_le
  have hy'_domPsi : y' ∈ F.domPsi := lt_of_le_of_lt hpsi_y' (EReal.coe_lt_top _)
  have hy'_dom : y' ∈ F.domAction := ⟨hy'_domPsi, hy'_domPhi⟩
  have hpsi_diff : (F.psi y').toReal - (F.psi y).toReal ≤
      ∑ i : Fin m, (s * α i) * ((F.psi (ξk i)).toReal - (F.psi y).toReal) := by
    rw [F.psi_eq_coe_toReal hy'_domPsi, EReal.coe_le_coe_iff] at hpsi_y'
    calc (F.psi y').toReal - (F.psi y).toReal
        ≤ (1 - ∑ i : Fin m, s * α i) * (F.psi y).toReal +
            ∑ i : Fin m, (s * α i) * (F.psi (ξk i)).toReal - (F.psi y).toReal := by linarith
      _ = ∑ i : Fin m, (s * α i) * ((F.psi (ξk i)).toReal - (F.psi y).toReal) := by
        simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]; ring
  have hcl_sum : ∀ z ∈ F.domPhi, ∀ (t : Finset (Fin m)),
      clarkeDirDeriv F.phiFun z (∑ i ∈ t, (s * α i) • (ξk i - y)) ≤
        ∑ i ∈ t, (s * α i) * clarkeDirDeriv F.phiFun z (ξk i - y) := by
    intro z hz t
    induction t using Finset.induction_on with
    | empty => simp [clarkeDirDeriv_zero_right]
    | insert i t hit ih =>
      rw [Finset.sum_insert hit, Finset.sum_insert hit]
      have hadd := clarkeDirDeriv_add_le F.isOpen_domPhi F.locallyLipschitzOn_phiFun hz
        ((s * α i) • (ξk i - y)) (∑ j ∈ t, (s * α j) • (ξk j - y))
      have hsmul := clarkeDirDeriv_smul_nonneg F.isOpen_domPhi F.locallyLipschitzOn_phiFun hz
        (ξk i - y) (mul_nonneg hs_pos.le (hα_nonneg i))
      linarith
  have hterm_le :
      ∀ z : X, (∀ i : Fin m, 0 < g i y → z ∈ Metric.closedBall (yk i) (rk i)) →
      ∀ i : Fin m, (s * α i) * ((F.psi (ξk i)).toReal - (F.psi y).toReal +
        clarkeDirDeriv F.phiFun z (ξk i - y)) ≤ -(s * μ * g i y) := by
    intro z hz_cb i
    by_cases hi : 0 < g i y
    · have hy_cb : y ∈ Metric.closedBall (yk i) (rk i) :=
        Metric.ball_subset_closedBall (Metric.ball_subset_ball
          (half_le_self (hloc_spec (yk i) (hyk_S i)).1.le) (hmem_ball_of_g_pos i hi))
      have hloc_i := (hloc_spec (yk i) (hyk_S i)).2.2.2.2.2.2.2 y hy_cb z (hz_cb i hi)
      rw [F.psi_eq_coe_toReal hy_dom.1, EReal.coe_lt_coe_iff] at hloc_i
      have hnorm_pos : 0 < ‖ξk i - y‖ := by
        have hy_ball := hmem_ball_of_g_pos i hi
        have hdist : ‖y - yk i‖ < rk i / 2 := by simpa [dist_eq_norm] using hy_ball
        have hr_le : rk i ≤ ‖ξk i - yk i‖ / 2 := (hloc_spec (yk i) (hyk_S i)).2.1
        have hr_pos : 0 < rk i := (hloc_spec (yk i) (hyk_S i)).1
        have htri : ‖ξk i - yk i‖ ≤ ‖ξk i - y‖ + ‖y - yk i‖ := by
          simpa [sub_add_sub_cancel] using norm_add_le (ξk i - y) (y - yk i)
        linarith
      have hsα_eq : s * α i = s * g i y * ‖ξk i - y‖⁻¹ := by simp [α, hi, mul_assoc]
      have hle_rhs : (F.psi (ξk i)).toReal - (F.psi y).toReal +
          clarkeDirDeriv F.phiFun z (ξk i - y) ≤ -(μ * ‖ξk i - y‖) := by linarith
      have hmul := mul_le_mul_of_nonneg_left hle_rhs
        (mul_nonneg hs_pos.le (hα_nonneg i))
      calc (s * α i) * ((F.psi (ξk i)).toReal - (F.psi y).toReal +
          clarkeDirDeriv F.phiFun z (ξk i - y))
          ≤ (s * α i) * (-(μ * ‖ξk i - y‖)) := hmul
        _ = (s * g i y * ‖ξk i - y‖⁻¹) * (-(μ * ‖ξk i - y‖)) := by rw [hsα_eq]
        _ = -(s * μ * g i y) := by field_simp [hnorm_pos.ne']
    · have hg0 : g i y = 0 := le_antisymm (not_lt.mp hi) (hg_nonneg i y)
      simp [α, hg0]
  have hact_diff_of_ne : w y ≠ 0 →
      (F.action y').toReal - (F.action y).toReal ≤ -(s * μ * ∑ i : Fin m, g i y) :=
    fun hw0 ↦ by
    have hseg_sub : segment ℝ y y' ⊆ F.domPhi := by
      rw [segment_eq_image']
      rintro _ ⟨τ, hτ, rfl⟩
      simpa [y', mul_smul] using hseg_dom τ hτ
    have hne_yy' : y ≠ y' := fun heq ↦ hw0 (by
      have hzero : s • w y = 0 := by simpa [y'] using congrArg (· - y) heq.symm
      exact (smul_eq_zero.mp hzero).resolve_left hs_pos.ne')
    obtain ⟨τ, hτ, hle_mvt⟩ := lebourg_mvt_le F.isOpen_domPhi F.locallyLipschitzOn_phiFun
      hseg_sub hne_yy'
    let z : X := y + τ • (y' - y)
    have hz_eq : z = y + (τ * s) • w y := by simp [z, y', mul_smul]
    have hz_dom : z ∈ F.domPhi := by rw [hz_eq]; exact hseg_dom τ ⟨hτ.1.le, hτ.2.le⟩
    have hphi_diff : F.phiFun y' - F.phiFun y ≤
        ∑ i : Fin m, (s * α i) * clarkeDirDeriv F.phiFun z (ξk i - y) := by
      calc F.phiFun y' - F.phiFun y ≤ clarkeDirDeriv F.phiFun z (y' - y) := hle_mvt
        _ = clarkeDirDeriv F.phiFun z (∑ i : Fin m, (s * α i) • (ξk i - y)) := by
          simp [y', hsw_eq]
        _ ≤ ∑ i : Fin m, (s * α i) * clarkeDirDeriv F.phiFun z (ξk i - y) :=
          hcl_sum z hz_dom _
    have hz_cb :
        ∀ i : Fin m, 0 < g i y → z ∈ Metric.closedBall (yk i) (rk i) := fun i hi ↦ by
      rw [hz_eq]; exact hmove_closedBall i hi τ ⟨hτ.1.le, hτ.2.le⟩
    rw [F.action_toReal_eq hy'_dom, F.action_toReal_eq hy_dom]
    calc (F.psi y').toReal + F.phiFun y' - ((F.psi y).toReal + F.phiFun y)
        = ((F.psi y').toReal - (F.psi y).toReal) + (F.phiFun y' - F.phiFun y) := by ring
      _ ≤ ∑ i : Fin m, (s * α i) * ((F.psi (ξk i)).toReal - (F.psi y).toReal) +
            ∑ i : Fin m, (s * α i) * clarkeDirDeriv F.phiFun z (ξk i - y) :=
          add_le_add hpsi_diff hphi_diff
      _ = ∑ i : Fin m, (s * α i) * ((F.psi (ξk i)).toReal - (F.psi y).toReal +
            clarkeDirDeriv F.phiFun z (ξk i - y)) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ by ring
      _ ≤ ∑ i : Fin m, -(s * μ * g i y) := Finset.sum_le_sum fun i _ ↦ hterm_le z hz_cb i
      _ = -(s * μ * ∑ i : Fin m, g i y) := by
          rw [Finset.sum_neg_distrib, ← Finset.mul_sum]
  have hw_ne_of_S : y ∈ S → w y ≠ 0 := fun hyS hw0 ↦ by
    have hy'_y : y' = y := by simp [y', hw0]
    have hsum0 : ∑ i : Fin m, (s * α i) • (ξk i - y) = 0 := by rw [← hsw_eq, hw0, smul_zero]
    have hphi0 : 0 ≤ ∑ i : Fin m, (s * α i) * clarkeDirDeriv F.phiFun y (ξk i - y) := by
      have hcl0 := hcl_sum y hy_dom.2 Finset.univ
      rwa [hsum0, clarkeDirDeriv_zero_right] at hcl0
    have hpsi0 : 0 ≤ ∑ i : Fin m, (s * α i) * ((F.psi (ξk i)).toReal - (F.psi y).toReal) := by
      simpa [hy'_y] using hpsi_diff
    have hy_cb : ∀ i : Fin m, 0 < g i y → y ∈ Metric.closedBall (yk i) (rk i) := fun i hi ↦
      Metric.ball_subset_closedBall (Metric.ball_subset_ball
        (half_le_self (hloc_spec (yk i) (hyk_S i)).1.le) (hmem_ball_of_g_pos i hi))
    have hle_neg : 0 ≤ -(s * μ * ∑ i : Fin m, g i y) := by
      calc (0 : ℝ) ≤ ∑ i : Fin m, (s * α i) * ((F.psi (ξk i)).toReal - (F.psi y).toReal) +
            ∑ i : Fin m, (s * α i) * clarkeDirDeriv F.phiFun y (ξk i - y) :=
          add_nonneg hpsi0 hphi0
        _ = ∑ i : Fin m, (s * α i) * ((F.psi (ξk i)).toReal - (F.psi y).toReal +
              clarkeDirDeriv F.phiFun y (ξk i - y)) := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun i _ ↦ by ring
        _ ≤ ∑ i : Fin m, -(s * μ * g i y) := Finset.sum_le_sum fun i _ ↦ hterm_le y hy_cb i
        _ = -(s * μ * ∑ i : Fin m, g i y) := by
            rw [Finset.sum_neg_distrib, ← Finset.mul_sum]
    rw [hg_sum_S y hyS, mul_one] at hle_neg
    linarith [mul_pos hs_pos hμ]
  refine ⟨hseg_dom, ?_, ?_⟩
  · by_cases hw0 : w y = 0
    · simp [hw0]
    · have hdiff := hact_diff_of_ne hw0
      have hg_sum_nonneg : 0 ≤ ∑ i : Fin m, g i y := Finset.sum_nonneg fun i _ ↦ hg_nonneg i y
      have hsmu_nonneg : 0 ≤ s * μ * ∑ i : Fin m, g i y :=
        mul_nonneg (mul_nonneg hs_pos.le hμ.le) hg_sum_nonneg
      rw [← F.coe_action_toReal hy'_dom, ← F.coe_action_toReal hy_dom, EReal.coe_le_coe_iff]
      linarith
  · intro hyS
    have hdiff := hact_diff_of_ne (hw_ne_of_S hyS)
    rw [hg_sum_S y hyS, mul_one] at hdiff
    rw [← F.coe_action_toReal hy'_dom, ← F.coe_action_toReal hy_dom, ← EReal.coe_add,
      EReal.coe_le_coe_iff]
    linarith

end DescentDeformation

end TauCeti
