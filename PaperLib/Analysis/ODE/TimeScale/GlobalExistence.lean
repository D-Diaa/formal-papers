module

public import PaperLib.Analysis.ODE.TimeScale.DynamicEquations
public import PaperLib.Analysis.ODE.TimeScale.Models

import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Global Existence, Entire Spectral Dependence, and Sharpness for Time-Scale Dynamic Equations

Global existence, uniqueness, entire dependence on the spectral parameter `λ ∈ ℂ`, and
right-endpoint sharpness for second-order linear dynamic initial value problems
`-y^{ΔΔ}(t) + g(t) = λ * y(σ(t))` (`t ∈ 𝕋.kappaTop2`) on compact `TimeScale`s:

1. **Finite graininess-threshold decomposition**:
   finitely many points of `𝕋₁ = 𝕋.kappa hne` with graininess `≥ δ` partition `𝕋₁` into clopen
   compact sub-time-scales `J_k` on which every point has graininess `< δ`.
2. **Global assembly and entire spectral dependence**
   (`TimeScale.secondOrderIVPSol`, `TimeScale.isSecondOrderDynamicSol_secondOrderIVPSol`,
   `TimeScale.secondOrderIVPSol_at_base`, `TimeScale.vectorDeltaDeriv_secondOrderIVPSol_at_base`,
   `TimeScale.eq_secondOrderIVPSol_of_isSecondOrderDynamicSol`,
   `TimeScale.differentiable_secondOrderIVPSol`,
   `TimeScale.differentiable_vectorDeltaDeriv_secondOrderIVPSol`):
   propagating `(y, v)` across the finitely many large jumps from `a ∈ 𝕋.kappaTop`, proving
   existence on closed disks `closedBall 0 R`, identifying solutions across radii via uniqueness,
   and establishing entireness of `λ ↦ secondOrderIVPSol ... lam t` and
   `λ ↦ 𝕋.vectorDeltaDeriv (secondOrderIVPSol ... lam) t`.
3. **Sharpness of the forward-jump closure condition `σ(𝕋.kappaTop2) ⊆ 𝕋.kappaTop`**
   (`TimeScale.rightScatteredEndpointExample`,
   `TimeScale.not_exists_isSecondOrderDynamicSol_rightScatteredEndpointExample`):
   on `𝕋 = [0, 1] ∪ {2}`, `σ(1) = 2 ∉ 𝕋.kappaTop = [0, 1]`, and the homogeneous IVP
   `-y^{ΔΔ}(t) = y(σ(t))` with `y(0) = 0`, `y^Δ(0) = 1` admits no solution.

## Main declarations

* `TimeScale.secondOrderIVPSol`, `TimeScale.isSecondOrderDynamicSol_secondOrderIVPSol`,
  `TimeScale.secondOrderIVPSol_at_base`, `TimeScale.vectorDeltaDeriv_secondOrderIVPSol_at_base`,
  `TimeScale.eq_secondOrderIVPSol_of_isSecondOrderDynamicSol`,
  `TimeScale.differentiable_secondOrderIVPSol`,
  `TimeScale.differentiable_vectorDeltaDeriv_secondOrderIVPSol`.
* `TimeScale.rightScatteredEndpointExample`,
  `TimeScale.not_exists_isSecondOrderDynamicSol_rightScatteredEndpointExample`.
-/

public section

namespace TimeScale

section GlobalExistence

open scoped Topology

private theorem eq_of_isSecondOrderDynamicSol_integral {𝕋 : TimeScale}
    (hK : IsCompact (𝕋 : Set ℝ)) (hne : 𝕋.kappaTop.Nonempty)
    (hclosure : ∀ t ∈ 𝕋.kappaTop2, 𝕋.sigma t ∈ 𝕋.kappaTop) {g : ℝ → ℂ}
    (hg_cont : ContinuousOn g 𝕋.kappaTop2) (lam : ℂ) {a : ℝ} (ha : a ∈ 𝕋.kappaTop)
    {y v : ℝ → ℂ} (hy_cont : ContinuousOn y (𝕋 : Set ℝ)) (hv_cont : ContinuousOn v 𝕋.kappaTop)
    (hy_eq : ∀ t ∈ 𝕋, y t = y a + 𝕋.deltaAntideriv v a t)
    (hv_eq : ∀ t ∈ 𝕋.kappaTop,
      v t = v a + (𝕋.kappa hne).deltaAntideriv (fun s ↦ g s - lam * y (𝕋.sigma s)) a t) :
    𝕋.IsSecondOrderDynamicSol g lam y ∧ (∀ t ∈ 𝕋.kappaTop, 𝕋.vectorDeltaDeriv y t = v t) := by
  let 𝕋₁ : TimeScale := 𝕋.kappa hne
  have hK1 : IsCompact (𝕋₁ : Set ℝ) := by rw [coe_kappa]; exact isCompact_kappaTop hK
  have haT : a ∈ 𝕋 := 𝕋.kappaTop_subset_carrier ha
  have ha1 : a ∈ 𝕋₁ := mem_kappa.mpr ha
  have hv_bdd : ∃ C, ∀ u ∈ 𝕋.kappaTop, ‖v u‖ ≤ C :=
    (isCompact_kappaTop hK).exists_bound_of_continuousOn hv_cont
  have hv_cw : ∀ u ∈ 𝕋.kappaTop, 𝕋.sigma u = u → ContinuousWithinAt v 𝕋.kappaTop u :=
    fun u hu _ ↦ hv_cont u hu
  have hy_diff : ∀ t ∈ 𝕋.kappaTop,
      𝕋.VectorDeltaDifferentiableAt y t ∧ 𝕋.vectorDeltaDeriv y t = v t := by
    intro t ht
    have hd_ant := hasVectorDeltaDerivAt_deltaAntideriv hK hv_bdd hv_cw haT ht
    have hd_congr : 𝕋.HasVectorDeltaDerivAt y (v t) t := by
      have hd_add := (hasVectorDeltaDerivAt_const ht (y a)).add hd_ant
      rw [zero_add] at hd_add
      exact hd_add.congr_on fun s hs ↦ (hy_eq s hs).symm
    exact ⟨hd_congr.vectorDeltaDifferentiableAt, hd_congr.vectorDeltaDeriv_eq⟩
  have hdiff1 : ∀ t ∈ 𝕋.kappaTop, 𝕋.VectorDeltaDifferentiableAt y t :=
    fun t ht ↦ (hy_diff t ht).1
  have hdv : ∀ t ∈ 𝕋.kappaTop, 𝕋.vectorDeltaDeriv y t = v t := fun t ht ↦ (hy_diff t ht).2
  refine ⟨?_, hdv⟩
  rw [isSecondOrderDynamicSol_def]
  by_cases hne2 : 𝕋.kappaTop2.Nonempty
  · have hg_bdd : ∃ Cg, ∀ u ∈ 𝕋₁.kappaTop, ‖g u‖ ≤ Cg := by
      rcases (isCompact_kappaTop2 hK).exists_bound_of_continuousOn hg_cont with ⟨Cg, hCg⟩
      refine ⟨Cg, fun u hu ↦ hCg u ?_⟩
      rwa [kappaTop2_eq_kappa_kappaTop hne]
    rcases hK.exists_bound_of_continuousOn hy_cont with ⟨Cy, hCy⟩
    let h2 : ℝ → ℂ := fun s ↦ g s - lam * y (𝕋.sigma s)
    have hh2_bdd : ∃ C2, ∀ u ∈ 𝕋₁.kappaTop, ‖h2 u‖ ≤ C2 := by
      rcases hg_bdd with ⟨Cg, hCg⟩
      refine ⟨Cg + ‖lam‖ * Cy, fun u hu ↦ ?_⟩
      have huT : u ∈ 𝕋 := 𝕋.kappaTop_subset_carrier (mem_kappa.mp (𝕋₁.kappaTop_subset_carrier hu))
      calc ‖g u - lam * y (𝕋.sigma u)‖ ≤ ‖g u‖ + ‖lam‖ * ‖y (𝕋.sigma u)‖ := by
            rw [← norm_mul lam]; exact norm_sub_le _ _
        _ ≤ Cg + ‖lam‖ * Cy := add_le_add (hCg u hu) (mul_le_mul_of_nonneg_left
            (hCy _ (𝕋.sigma_mem huT)) (norm_nonneg lam))
    have hh2_cw : ∀ u ∈ 𝕋₁.kappaTop,
        𝕋₁.sigma u = u → ContinuousWithinAt h2 𝕋₁.kappaTop u := by
      intro u hu hfw1
      have hu2 : u ∈ 𝕋.kappaTop2 := by rwa [kappaTop2_eq_kappa_kappaTop hne]
      have hfwT_mem : 𝕋.sigma u ∈ 𝕋.kappaTop := hclosure u hu2
      have hfw_eq : 𝕋₁.sigma u = 𝕋.sigma u := sigma_kappa_eq hfwT_mem
      have hfwT : 𝕋.sigma u = u := hfw_eq.symm.trans hfw1
      have hg_cw : ContinuousWithinAt g 𝕋₁.kappaTop u := by
        simpa [kappaTop2_eq_kappa_kappaTop hne] using hg_cont u hu2
      have h1sub : 𝕋₁.kappaTop ⊆ (𝕋 : Set ℝ) :=
        fun r hr ↦ 𝕋.kappaTop_subset_carrier (mem_kappa.mp (𝕋₁.kappaTop_subset_carrier hr))
      have hfw_cw : ContinuousWithinAt 𝕋.sigma 𝕋₁.kappaTop u :=
        (continuousWithinAt_sigma (h1sub hu) hfwT).mono h1sub
      have hy_cw : ContinuousWithinAt (fun r ↦ y (𝕋.sigma r)) 𝕋₁.kappaTop u :=
        (hy_cont _ (𝕋.sigma_mem (h1sub hu))).comp hfw_cw (fun r hr ↦ 𝕋.sigma_mem (h1sub hr))
      exact hg_cw.sub (continuousWithinAt_const.mul hy_cw)
    have hdiff2 : ∀ t ∈ 𝕋.kappaTop2, 𝕋₁.VectorDeltaDifferentiableAt (𝕋.vectorDeltaDeriv y) t ∧
        𝕋₁.vectorDeltaDeriv (𝕋.vectorDeltaDeriv y) t = g t - lam * y (𝕋.sigma t) := by
      intro t ht2
      have ht1 : t ∈ 𝕋₁.kappaTop := by rwa [← kappaTop2_eq_kappa_kappaTop hne]
      have hd_ant := hasVectorDeltaDerivAt_deltaAntideriv hK1 hh2_bdd hh2_cw ha1 ht1
      have hd_congr : 𝕋₁.HasVectorDeltaDerivAt (𝕋.vectorDeltaDeriv y) (h2 t) t := by
        have hd_add := (hasVectorDeltaDerivAt_const ht1 (v a)).add hd_ant
        rw [zero_add] at hd_add
        refine hd_add.congr_on fun s hs1 ↦ ?_
        have hsK : s ∈ 𝕋.kappaTop := mem_kappa.mp hs1
        rw [hdv s hsK, hv_eq s hsK]
      exact ⟨hd_congr.vectorDeltaDifferentiableAt, hd_congr.vectorDeltaDeriv_eq⟩
    refine ⟨hdiff1, fun _ t ht2 ↦ (hdiff2 t ht2).1, fun t ht2 ↦ ?_⟩
    have hdd2 := vectorDeltaDeriv2_eq_kappa_vectorDeltaDeriv hne y t
    change 𝕋.vectorDeltaDeriv2 y t = 𝕋₁.vectorDeltaDeriv (𝕋.vectorDeltaDeriv y) t at hdd2
    rw [hdd2, (hdiff2 t ht2).2]; ring
  · exact ⟨hdiff1, fun _ t ht2 ↦ False.elim (hne2 ⟨t, ht2⟩),
      fun t ht2 ↦ False.elim (hne2 ⟨t, ht2⟩)⟩

private theorem sum_mu_le_of_finset {𝕋 : TimeScale} (hK : IsCompact (𝕋 : Set ℝ))
    (S : Finset ℝ) (hS : ∀ u ∈ S, u ∈ 𝕋) :
    (∑ u ∈ S, 𝕋.mu u) ≤ 𝕋.maxPoint - 𝕋.minPoint := by
  classical
  let L : List ℝ := S.sort (· ≤ ·)
  have hL_perm : L.Perm S.toList := Finset.sort_perm_toList S _
  have hsum_L : (L.map 𝕋.mu).sum = ∑ u ∈ S, 𝕋.mu u := by
    rw [← Finset.sum_map_toList S 𝕋.mu]; exact (hL_perm.map 𝕋.mu).sum_eq
  rw [← hsum_L]
  have hL_pw : L.Pairwise (· < ·) := (Finset.sortedLT_sort S).pairwise
  have hL_mem : ∀ u ∈ L, u ∈ 𝕋 := fun u hu ↦ hS u ((Finset.mem_sort _).mp hu)
  have hlist : ∀ (l : List ℝ), l.Pairwise (· < ·) → (∀ u ∈ l, u ∈ 𝕋) →
      ∀ a b : ℝ, (∀ u ∈ l, a ≤ u ∧ 𝕋.sigma u ≤ b) → a ≤ b →
      (l.map 𝕋.mu).sum ≤ b - a := by
    intro l
    induction l with
    | nil => intro _ _ a b _ hab; simp; linarith
    | cons u rest ih =>
      intro hpw hmem a b hbd hab
      rw [List.pairwise_cons] at hpw
      have hau : a ≤ u := (hbd u List.mem_cons_self).1
      have hfw_b : 𝕋.sigma u ≤ b := (hbd u List.mem_cons_self).2
      have hrest := ih hpw.2 (fun v hv ↦ hmem v (List.mem_cons_of_mem u hv)) (𝕋.sigma u) b
        (fun v hv ↦ ⟨sigma_le_of_mem_of_lt (hmem v (List.mem_cons_of_mem u hv)) (hpw.1 v hv),
          (hbd v (List.mem_cons_of_mem u hv)).2⟩)
        hfw_b
      rw [List.map_cons, List.sum_cons, mu_def]
      linarith
  exact hlist L hL_pw hL_mem 𝕋.minPoint 𝕋.maxPoint
    (fun u hu ↦ ⟨minPoint_le_of_mem hK (hL_mem u hu),
      le_maxPoint_of_mem hK (𝕋.sigma_mem (hL_mem u hu))⟩)
    (minPoint_le_maxPoint hK)

private theorem finite_large_mu {𝕋 : TimeScale} (hK : IsCompact (𝕋 : Set ℝ)) {δ : ℝ}
    (hδ : 0 < δ) : {u ∈ (𝕋 : Set ℝ) | δ ≤ 𝕋.mu u}.Finite := by
  by_contra hinf
  have hinf' : {u ∈ (𝕋 : Set ℝ) | δ ≤ 𝕋.mu u}.Infinite := hinf
  obtain ⟨n, hn⟩ := exists_nat_gt ((𝕋.maxPoint - 𝕋.minPoint) / δ)
  obtain ⟨S, hS_sub, hS_card⟩ := hinf'.exists_subset_card_eq n
  have hsum_le := sum_mu_le_of_finset hK S (fun u hu ↦ (hS_sub hu).1)
  have hsum_ge : (n : ℝ) * δ ≤ ∑ u ∈ S, 𝕋.mu u := by
    calc (n : ℝ) * δ = ∑ _ ∈ S, δ := by simp [hS_card]
      _ ≤ ∑ u ∈ S, 𝕋.mu u := Finset.sum_le_sum fun u hu ↦ (hS_sub hu).2
  have hcontr : 𝕋.maxPoint - 𝕋.minPoint < (n : ℝ) * δ := (div_lt_iff₀ hδ).mp hn
  linarith

private theorem continuousOn_piecewise_clopen {𝕋 : TimeScale} {A : Set ℝ} {f g : ℝ → ℂ}
    (hA_closed : IsClosed ((𝕋 : Set ℝ) ∩ A)) (hAc_closed : IsClosed ((𝕋 : Set ℝ) ∩ Aᶜ))
    (hf : ContinuousOn f ((𝕋 : Set ℝ) ∩ A)) (hg : ContinuousOn g ((𝕋 : Set ℝ) ∩ Aᶜ)) :
    ContinuousOn (fun t ↦ by classical exact if t ∈ A then f t else g t) (𝕋 : Set ℝ) := by
  classical
  intro t ht
  rw [continuousWithinAt_iff_continuousAt_domRestrict _ ht]
  let S : Set (↥(𝕋 : Set ℝ)) := Subtype.val ⁻¹' A
  have hS_closed : IsClosed S := by
    have hpre : (Subtype.val : ↥(𝕋 : Set ℝ) → ℝ) ⁻¹' ((𝕋 : Set ℝ) ∩ A) = S := by
      ext x; simp [S, x.2]
    rw [← hpre]; exact hA_closed.preimage continuous_subtype_val
  have hSc_closed : IsClosed Sᶜ := by
    have hpre : (Subtype.val : ↥(𝕋 : Set ℝ) → ℝ) ⁻¹' ((𝕋 : Set ℝ) ∩ Aᶜ) = Sᶜ := by
      ext x; simp [S, x.2]
    rw [← hpre]; exact hAc_closed.preimage continuous_subtype_val
  have hS_open : IsOpen S := by simpa using hSc_closed.isOpen_compl
  have hSc_open : IsOpen Sᶜ := hS_closed.isOpen_compl
  by_cases htA : t ∈ A
  · have hmem : (⟨t, ht⟩ : ↥(𝕋 : Set ℝ)) ∈ S := htA
    have hc : ContinuousWithinAt f ((𝕋 : Set ℝ) ∩ A) t := hf t ⟨ht, htA⟩
    rw [Metric.continuousWithinAt_iff] at hc
    rw [Metric.continuousAt_iff]; intro ε hε
    obtain ⟨δ, hδ, hBall⟩ := hc ε hε
    obtain ⟨r, hr, hrS⟩ := Metric.isOpen_iff.mp hS_open ⟨t, ht⟩ hmem
    refine ⟨min δ r, lt_min hδ hr, fun {x} hx ↦ ?_⟩
    have hxS : x ∈ S := hrS (lt_of_lt_of_le hx (min_le_right _ _))
    have hx_dist : dist x.1 t < δ := lt_of_lt_of_le hx (min_le_left _ _)
    have hfx := hBall ⟨x.2, hxS⟩ hx_dist
    simpa [show x.1 ∈ A from hxS, htA] using hfx
  · have hmem : (⟨t, ht⟩ : ↥(𝕋 : Set ℝ)) ∈ Sᶜ := htA
    have hc : ContinuousWithinAt g ((𝕋 : Set ℝ) ∩ Aᶜ) t := hg t ⟨ht, htA⟩
    rw [Metric.continuousWithinAt_iff] at hc
    rw [Metric.continuousAt_iff]; intro ε hε
    obtain ⟨δ, hδ, hBall⟩ := hc ε hε
    obtain ⟨r, hr, hrS⟩ := Metric.isOpen_iff.mp hSc_open ⟨t, ht⟩ hmem
    refine ⟨min δ r, lt_min hδ hr, fun {x} hx ↦ ?_⟩
    have hxS : x ∈ Sᶜ := hrS (lt_of_lt_of_le hx (min_le_right _ _))
    have hx_dist : dist x.1 t < δ := lt_of_lt_of_le hx (min_le_left _ _)
    have hgx := hBall ⟨x.2, hxS⟩ hx_dist
    simpa [show x.1 ∉ A from hxS, htA] using hgx

private theorem deltaAntideriv_split_jump {𝕋 : TimeScale} (hK : IsCompact (𝕋 : Set ℝ))
    {h : ℝ → ℂ} (hbdd : ∃ C, ∀ s ∈ 𝕋.kappaTop, ‖h s‖ ≤ C)
    (hcont : ∀ s ∈ 𝕋.kappaTop, 𝕋.sigma s = s → ContinuousWithinAt h 𝕋.kappaTop s)
    {u : ℝ} (hu : u ∈ 𝕋.kappaTop) {a b : ℝ} (ha : a ∈ 𝕋) (hb : b ∈ 𝕋) :
    𝕋.deltaAntideriv h a b =
      𝕋.deltaAntideriv h a u + ((𝕋.sigma u - u : ℝ) : ℂ) * h u +
        𝕋.deltaAntideriv h (𝕋.sigma u) b := by
  have huT : u ∈ 𝕋 := 𝕋.kappaTop_subset_carrier hu
  have hu'T : 𝕋.sigma u ∈ 𝕋 := 𝕋.sigma_mem huT
  have h2 := deltaAntideriv_sigma_sub hK hbdd hcont ha huT
  have h3 := deltaAntideriv_sub_deltaAntideriv hK hbdd hcont ha hu'T hb
  rw [mu_def, Complex.real_smul] at h2
  linear_combination h2 + h3

private theorem deltaAntideriv_subTimeScale_eq {𝕋₁ J : TimeScale}
    (hJ_sub : (J : Set ℝ) ⊆ (𝕋₁ : Set ℝ)) (hK₁ : IsCompact (𝕋₁ : Set ℝ))
    (hKJ : IsCompact (J : Set ℝ))
    (hJ_cl : ∀ s ∈ J, ∀ t ∈ J, s < t → ∀ x ∈ 𝕋₁, s ≤ x → x ≤ t → x ∈ J)
    (h : ℝ → ℂ) {a b : ℝ} (ha : a ∈ J) (hb : b ∈ J) :
    J.deltaAntideriv h a b = 𝕋₁.deltaAntideriv h a b := by
  simp only [deltaAntideriv_def]
  apply intervalIntegral.integral_congr_ae
  filter_upwards [MeasureTheory.Measure.ae_ne MeasureTheory.volume J.maxPoint] with x hx_ne hx_mem
  have hx_ge : J.minPoint ≤ x :=
    (le_min (minPoint_le_of_mem hKJ ha) (minPoint_le_of_mem hKJ hb)).trans hx_mem.1.le
  have hx_max : x < J.maxPoint := lt_of_le_of_ne
    (hx_mem.2.trans (max_le (le_maxPoint_of_mem hKJ ha) (le_maxPoint_of_mem hKJ hb))) hx_ne
  let uJ : ℝ := J.floorPoint x
  let uT : ℝ := 𝕋₁.floorPoint x
  have huJ_mem : uJ ∈ J := floorPoint_mem hKJ x
  have huJ_le : uJ ≤ x := floorPoint_le_of_ge_minPoint hKJ hx_ge
  have huT_mem : uT ∈ 𝕋₁ := floorPoint_mem hK₁ x
  have huT_le : uT ≤ x := floorPoint_le_of_ge_minPoint hK₁
    ((minPoint_le_of_mem hK₁ (hJ_sub (minPoint_mem hKJ))).trans hx_ge)
  have huJ_le_uT : uJ ≤ uT := le_floorPoint_of_mem (hJ_sub huJ_mem) huJ_le
  have huT_in_J : uT ∈ J := hJ_cl uJ huJ_mem J.maxPoint (maxPoint_mem hKJ)
    (huJ_le.trans_lt hx_max) uT huT_mem huJ_le_uT (huT_le.trans hx_max.le)
  have huT_le_uJ : uT ≤ uJ := le_floorPoint_of_mem huT_in_J huT_le
  have heq : uJ = uT := le_antisymm huJ_le_uT huT_le_uJ
  dsimp [uJ, uT] at heq
  rw [heq]

private theorem exists_sol_on_T1_closedBall {𝕋 : TimeScale} (hK : IsCompact (𝕋 : Set ℝ))
    (hne : 𝕋.kappaTop.Nonempty) {g : ℝ → ℂ} (hg_cont : ContinuousOn g 𝕋.kappaTop2)
    {R : ℝ} (hR : 0 < R) :
    let 𝕋₁ : TimeScale := 𝕋.kappa hne
    let δ : ℝ := (2 * max 1 R * Real.exp 1)⁻¹
    ∀ (N : ℕ) (α β a₀ : ℝ) (hα : α ∈ 𝕋₁) (_hβ : β ∈ 𝕋₁) (hαβ : α ≤ β)
      (_ha₀_mem : a₀ ∈ 𝕋₁.restrictIcc' hα hαβ) (η ζ : ℂ → ℂ),
      ContinuousOn η (Metric.closedBall 0 R) → ContinuousOn ζ (Metric.closedBall 0 R) →
      DifferentiableOn ℂ η (Metric.ball 0 R) → DifferentiableOn ℂ ζ (Metric.ball 0 R) →
      ∀ hfin : {u ∈ (𝕋₁.restrictIcc' hα hαβ : Set ℝ) | u < β ∧ δ ≤ 𝕋₁.mu u}.Finite,
      hfin.toFinset.card ≤ N →
      ∃ y v : ℂ → ℝ → ℂ,
        (∀ lam ∈ Metric.closedBall (0 : ℂ) R,
          ContinuousOn (y lam) (𝕋₁.restrictIcc' hα hαβ : Set ℝ)) ∧
        (∀ lam ∈ Metric.closedBall (0 : ℂ) R,
          ContinuousOn (v lam) (𝕋₁.restrictIcc' hα hαβ : Set ℝ)) ∧
        (∀ t ∈ 𝕋₁.restrictIcc' hα hαβ,
          ContinuousOn (fun lam ↦ y lam t) (Metric.closedBall 0 R)) ∧
        (∀ t ∈ 𝕋₁.restrictIcc' hα hαβ,
          ContinuousOn (fun lam ↦ v lam t) (Metric.closedBall 0 R)) ∧
        (∀ t ∈ 𝕋₁.restrictIcc' hα hαβ,
          DifferentiableOn ℂ (fun lam ↦ y lam t) (Metric.ball 0 R)) ∧
        (∀ t ∈ 𝕋₁.restrictIcc' hα hαβ,
          DifferentiableOn ℂ (fun lam ↦ v lam t) (Metric.ball 0 R)) ∧
        (∀ lam ∈ Metric.closedBall (0 : ℂ) R, ∀ t ∈ 𝕋₁.restrictIcc' hα hαβ,
          y lam t = η lam + (𝕋₁.restrictIcc' hα hαβ).deltaAntideriv (v lam) a₀ t ∧
          v lam t = ζ lam + (𝕋₁.restrictIcc' hα hαβ).deltaAntideriv
            (fun s ↦ g s - lam * y lam ((𝕋₁.restrictIcc' hα hαβ).sigma s)) a₀ t) := by
  classical
  intro 𝕋₁ δ N
  have hK₁ : IsCompact (𝕋₁ : Set ℝ) := by rw [coe_kappa]; exact isCompact_kappaTop hK
  have hδ : 0 < δ := by positivity
  have hg_bdd : ∃ Cg, ∀ u ∈ 𝕋₁.kappaTop, ‖g u‖ ≤ Cg := by
    rcases (isCompact_kappaTop2 hK).exists_bound_of_continuousOn hg_cont with ⟨Cg, hCg⟩
    exact ⟨Cg, fun u hu ↦ hCg u (by rwa [kappaTop2_eq_kappa_kappaTop hne])⟩
  have hg_cw : ∀ u ∈ 𝕋₁.kappaTop, 𝕋₁.sigma u = u → ContinuousWithinAt g 𝕋₁.kappaTop u := by
    intro u hu _
    simpa [kappaTop2_eq_kappa_kappaTop hne] using
      hg_cont u (by rwa [kappaTop2_eq_kappa_kappaTop hne])
  have hJ_prop : ∀ {α β : ℝ} (hα : α ∈ 𝕋₁) (hβ : β ∈ 𝕋₁) (hαβ : α ≤ β),
      (∀ s ∈ 𝕋₁.restrictIcc' hα hαβ, ∀ t ∈ 𝕋₁.restrictIcc' hα hαβ, s < t →
        ∀ x ∈ 𝕋₁, s ≤ x → x ≤ t → x ∈ 𝕋₁.restrictIcc' hα hαβ) ∧
      (∀ u ∈ 𝕋₁.restrictIcc' hα hαβ, u < β → (𝕋₁.restrictIcc' hα hαβ).sigma u = 𝕋₁.sigma u) ∧
      ((𝕋₁.restrictIcc' hα hαβ).kappaTop ⊆ 𝕋₁.kappaTop) := by
    intro α β hα hβ hαβ
    let J := 𝕋₁.restrictIcc' hα hαβ
    refine ⟨fun s hs t ht _ x hx hsx hxt ↦ by
        rw [mem_restrictIcc'] at hs ht ⊢
        exact ⟨hx, hs.2.1.trans hsx, hxt.trans ht.2.2⟩,
      fun u hu huβ ↦ by
        rw [mem_restrictIcc'] at hu
        exact sigma_restrictIcc_eq hα hβ hαβ hu.1 hu.2.1 huβ,
      fun u hu ↦ ?_⟩
    have huJ := mem_restrictIcc'.mp (J.kappaTop_subset_carrier hu)
    rcases huJ.2.2.eq_or_lt with hu_eq_β | huβ
    · subst hu_eq_β
      by_contra hu_n1
      have hmax1 : IsGreatest (𝕋₁ : Set ℝ) u ∧ ¬ 𝕋₁.IsLeftDense u := by
        by_contra hbad; exact hu_n1 (mem_kappaTop_iff_not_isGreatest.mpr ⟨huJ.1, hbad⟩)
      exact (mem_kappaTop_iff_not_isGreatest.mp hu).2
        ⟨⟨J.kappaTop_subset_carrier hu, fun s hs ↦ (mem_restrictIcc'.mp hs).2.2⟩,
        fun hldJ ↦ hmax1.2 (isLeftDense_iff_forall_exists.mpr ⟨huJ.1, fun ε hε ↦ by
          obtain ⟨r, hrJ, hrlt, hru⟩ := (isLeftDense_iff_forall_exists.mp hldJ).2 ε hε
          exact ⟨r, (mem_restrictIcc'.mp hrJ).1, hrlt, hru⟩⟩)⟩
    · exact mem_kappaTop_of_lt_mem huJ.1 hβ huβ
  induction N with
  | zero =>
    intro α β a₀ hα hβ hαβ ha₀_mem η ζ hηc hζc hηd hζd hfin hcard
    let J := 𝕋₁.restrictIcc' hα hαβ
    have hKJ : IsCompact (J : Set ℝ) := 𝕋₁.isCompact_restrictIcc hα hαβ
    have hcard0 : hfin.toFinset = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
    have hgrain_J : ∀ u ∈ J, J.mu u < δ := fun u hu ↦ by
      rcases (mem_restrictIcc'.mp hu).2.2.eq_or_lt with hu_eq_β | huβ
      · subst hu_eq_β
        have hfwJ : J.sigma u = u :=
          sigma_eq_self_of_forall_le fun s hs ↦ (mem_restrictIcc'.mp hs).2.2
        rw [mu_def, hfwJ, sub_self]; exact hδ
      · by_contra! hle
        rw [mu_def, (hJ_prop hα hβ hαβ).2.1 u hu huβ, ← mu_def] at hle
        have hmem : u ∈ hfin.toFinset := hfin.mem_toFinset.mpr ⟨hu, huβ, hle⟩
        rw [hcard0] at hmem; exact (Finset.notMem_empty u) hmem
    have hg_J_bdd : ∃ Cg, ∀ u ∈ J.kappaTop, ‖g u‖ ≤ Cg := by
      rcases hg_bdd with ⟨Cg, hCg⟩; exact ⟨Cg, fun u hu ↦ hCg u ((hJ_prop hα hβ hαβ).2.2 hu)⟩
    have hg_J_cw : ∀ u ∈ J.kappaTop, J.sigma u = u → ContinuousWithinAt g J.kappaTop u := by
      intro u hu hfwJ
      have hu1 := (hJ_prop hα hβ hαβ).2.2 hu
      rcases (mem_restrictIcc'.mp (J.kappaTop_subset_carrier hu)).2.2.eq_or_lt with hu_eq_β | huβ
      · subst hu_eq_β
        have h2 : u ∈ 𝕋.kappaTop2 := by rwa [kappaTop2_eq_kappa_kappaTop hne]
        exact (hg_cont u h2).mono (fun s hs ↦ by
          rw [kappaTop2_eq_kappa_kappaTop hne]; exact (hJ_prop hα hβ hαβ).2.2 hs)
      · have hfw1 := ((hJ_prop hα hβ hαβ).2.1 u (J.kappaTop_subset_carrier hu) huβ).symm.trans hfwJ
        exact (hg_cw u hu1 hfw1).mono (hJ_prop hα hβ hαβ).2.2
    obtain ⟨y, v, hyc, hvc, hylc, hvlc, hyld, hvld, hyeq, hveq⟩ :=
      exists_pieceSol J hKJ ha₀_mem hR hg_J_bdd hg_J_cw hgrain_J hηc hζc hηd hζd
    exact ⟨y, v, hyc, hvc, hylc, hvlc, hyld, hvld, fun lam hlam t ht ↦ ⟨hyeq lam hlam t ht,
      hveq lam hlam t ht⟩⟩
  | succ N ih =>
    intro α β a₀ hα hβ hαβ ha₀_mem η ζ hηc hζc hηd hζd hfin hcard
    let J := 𝕋₁.restrictIcc' hα hαβ
    have hKJ : IsCompact (J : Set ℝ) := 𝕋₁.isCompact_restrictIcc hα hαβ
    by_cases hzero : hfin.toFinset.card = 0
    · exact ih α β a₀ hα hβ hαβ ha₀_mem η ζ hηc hζc hηd hζd hfin (by omega)
    · have hne_S : hfin.toFinset.Nonempty := Finset.card_pos.mp (Nat.pos_of_ne_zero hzero)
      let u : ℝ := hfin.toFinset.min' hne_S
      have hu_mem_fin : u ∈ hfin.toFinset := Finset.min'_mem _ hne_S
      have hu_spec := hfin.mem_toFinset.mp hu_mem_fin
      have huJ : u ∈ J := hu_spec.1
      have huJ' := mem_restrictIcc'.mp huJ
      have hu_lt_β : u < β := hu_spec.2.1
      have hu_grain : δ ≤ 𝕋₁.mu u := hu_spec.2.2
      have hu_lt_fw : u < 𝕋₁.sigma u := mu_pos_iff.mp (hδ.trans_le hu_grain)
      let u' : ℝ := 𝕋₁.sigma u
      have hu'1 : u' ∈ 𝕋₁ := 𝕋₁.sigma_mem huJ'.1
      have hu'_le_β : u' ≤ β := sigma_le_of_mem_of_lt hβ hu_lt_β
      have hfw_u : J.sigma u = u' := (hJ_prop hα hβ hαβ).2.1 u huJ hu_lt_β
      have hu_in_kJ : u ∈ J.kappaTop :=
        mem_kappaTop_of_lt_mem huJ (mem_restrictIcc'.mpr ⟨hβ, hαβ, le_rfl⟩) hu_lt_β
      have hle_u : α ≤ u := huJ'.2.1
      have hpart : ∀ s ∈ J, s ≤ u ∨ u' ≤ s := fun s hs ↦ by
        rcases le_or_gt s u with h1 | h1
        · exact Or.inl h1
        · exact Or.inr (sigma_le_of_mem_of_lt (mem_restrictIcc'.mp hs).1 h1)
      let JL := 𝕋₁.restrictIcc' hα hle_u
      let JR := 𝕋₁.restrictIcc' hu'1 hu'_le_β
      have hJL_sub : (JL : Set ℝ) ⊆ (J : Set ℝ) := fun s hs ↦
        mem_restrictIcc'.mpr ⟨(mem_restrictIcc'.mp hs).1, (mem_restrictIcc'.mp hs).2.1,
          (mem_restrictIcc'.mp hs).2.2.trans hu_lt_β.le⟩
      have hJR_sub : (JR : Set ℝ) ⊆ (J : Set ℝ) := fun s hs ↦
        mem_restrictIcc'.mpr ⟨(mem_restrictIcc'.mp hs).1,
          hle_u.trans (hu_lt_fw.le.trans (mem_restrictIcc'.mp hs).2.1),
          (mem_restrictIcc'.mp hs).2.2⟩
      have hJL_fin : {s ∈ (JL : Set ℝ) | s < u ∧ δ ≤ 𝕋₁.mu s}.Finite :=
        hfin.subset fun s ⟨hsL, hsu, hgr⟩ ↦ ⟨hJL_sub hsL, hsu.trans hu_lt_β, hgr⟩
      have hJR_fin : {s ∈ (JR : Set ℝ) | s < β ∧ δ ≤ 𝕋₁.mu s}.Finite :=
        hfin.subset fun s ⟨hsR, hsβ, hgr⟩ ↦ ⟨hJR_sub hsR, hsβ, hgr⟩
      have hu_not_JL : u ∉ hJL_fin.toFinset := fun hu_in ↦
        (lt_irrefl u) (hJL_fin.mem_toFinset.mp hu_in).2.1
      have hu_not_JR : u ∉ hJR_fin.toFinset := fun hu_in ↦ by
        have := (mem_restrictIcc'.mp (hJR_fin.mem_toFinset.mp hu_in).1).2.1; linarith
      have hJL_card : hJL_fin.toFinset.card ≤ N := by
        have hss : insert u hJL_fin.toFinset ⊆ hfin.toFinset := fun s hs ↦ by
          rcases Finset.mem_insert.mp hs with rfl | hsL
          · exact hu_mem_fin
          · have hspec := hJL_fin.mem_toFinset.mp hsL
            exact hfin.mem_toFinset.mpr ⟨hJL_sub hspec.1, hspec.2.1.trans hu_lt_β, hspec.2.2⟩
        have hle := Finset.card_le_card hss
        rw [Finset.card_insert_of_notMem hu_not_JL] at hle; omega
      have hJR_card : hJR_fin.toFinset.card ≤ N := by
        have hss : insert u hJR_fin.toFinset ⊆ hfin.toFinset := fun s hs ↦ by
          rcases Finset.mem_insert.mp hs with rfl | hsR
          · exact hu_mem_fin
          · have hspec := hJR_fin.mem_toFinset.mp hsR
            exact hfin.mem_toFinset.mpr ⟨hJR_sub hspec.1, hspec.2.1, hspec.2.2⟩
        have hle := Finset.card_le_card hss
        rw [Finset.card_insert_of_notMem hu_not_JR] at hle; omega
      have h_cl_L : IsClosed ((J : Set ℝ) ∩ Set.Iic u) := hKJ.isClosed.inter isClosed_Iic
      have h_cl_R : IsClosed ((J : Set ℝ) ∩ (Set.Iic u)ᶜ) := by
        have heq : (J : Set ℝ) ∩ (Set.Iic u)ᶜ = (J : Set ℝ) ∩ Set.Ici u' := by
          ext s; simp only [Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_Iic, Set.mem_Ici,
            not_le]
          exact ⟨fun ⟨hsJ, hsu⟩ ↦ ⟨hsJ, sigma_le_of_mem_of_lt (mem_restrictIcc'.mp hsJ).1 hsu⟩,
            fun ⟨hsJ, hu's⟩ ↦ ⟨hsJ, hu_lt_fw.trans_le hu's⟩⟩
        rw [heq]; exact hKJ.isClosed.inter isClosed_Ici
      have hJR_eq_c : (J : Set ℝ) ∩ (Set.Iic u)ᶜ = (JR : Set ℝ) := by
        ext s; simp only [Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_Iic, not_le, JR,
          coe_restrictIcc, Set.mem_Icc, J, SetLike.mem_coe]
        exact ⟨fun ⟨⟨hs1, _, hsβ⟩, hsu⟩ ↦ ⟨hs1, sigma_le_of_mem_of_lt hs1 hsu, hsβ⟩,
          fun ⟨hs1, hu's, hsβ⟩ ↦ ⟨⟨hs1, hle_u.trans (hu_lt_fw.le.trans hu's), hsβ⟩,
            hu_lt_fw.trans_le hu's⟩⟩
      have hJL_eq_i : (J : Set ℝ) ∩ Set.Iic u = (JL : Set ℝ) := by
        ext s; simp only [Set.mem_inter_iff, Set.mem_Iic, JL, coe_restrictIcc, Set.mem_Icc, J,
          SetLike.mem_coe]
        exact ⟨fun ⟨⟨hs1, hαs, _⟩, hsu⟩ ↦ ⟨hs1, hαs, hsu⟩,
          fun ⟨hs1, hαs, hsu⟩ ↦ ⟨⟨hs1, hαs, hsu.trans hu_lt_β.le⟩, hsu⟩⟩
      let h_gap_c : ℂ := ((u' - u : ℝ) : ℂ)
      have h_piece_bc : ∀ (yL vL yR vR : ℝ → ℂ),
          ContinuousOn yL (JL : Set ℝ) → ContinuousOn yR (JR : Set ℝ) →
          ContinuousOn vL (JL : Set ℝ) → ContinuousOn vR (JR : Set ℝ) →
          ∀ lam : ℂ,
          let y := fun t ↦ if t ≤ u then yL t else yR t
          let v := fun t ↦ if t ≤ u then vL t else vR t
          (∃ C, ∀ s ∈ J.kappaTop, ‖v s‖ ≤ C) ∧
          (∀ s ∈ J.kappaTop, J.sigma s = s → ContinuousWithinAt v J.kappaTop s) ∧
          (∃ C, ∀ s ∈ J.kappaTop, ‖g s - lam * y (J.sigma s)‖ ≤ C) ∧
          (∀ s ∈ J.kappaTop, J.sigma s = s →
            ContinuousWithinAt (fun r ↦ g r - lam * y (J.sigma r)) J.kappaTop s) := by
        intro yL vL yR vR hyL hyR hvL hvR lam y v
        have hyc : ContinuousOn y (J : Set ℝ) :=
          continuousOn_piecewise_clopen h_cl_L h_cl_R
            (by rw [hJL_eq_i]; exact hyL) (by rw [hJR_eq_c]; exact hyR)
        have hvc : ContinuousOn v (J : Set ℝ) :=
          continuousOn_piecewise_clopen h_cl_L h_cl_R
            (by rw [hJL_eq_i]; exact hvL) (by rw [hJR_eq_c]; exact hvR)
        rcases hKJ.exists_bound_of_continuousOn hvc with ⟨Cv, hCv⟩
        rcases hKJ.exists_bound_of_continuousOn hyc with ⟨Cy, hCy⟩
        rcases hg_bdd with ⟨Cg, hCg⟩
        refine ⟨⟨Cv, fun s hs ↦ hCv s (J.kappaTop_subset_carrier hs)⟩,
          fun s hs _ ↦ (hvc s (J.kappaTop_subset_carrier hs)).mono J.kappaTop_subset_carrier,
          ⟨Cg + ‖lam‖ * Cy, fun s hs ↦ ?_⟩, fun s hs hfwJ ↦ ?_⟩
        · calc ‖g s - lam * y (J.sigma s)‖ ≤ ‖g s‖ + ‖lam‖ * ‖y (J.sigma s)‖ := by
                  rw [← norm_mul lam]; exact norm_sub_le _ _
            _ ≤ Cg + ‖lam‖ * Cy := add_le_add (hCg s ((hJ_prop hα hβ hαβ).2.2 hs))
                  (mul_le_mul_of_nonneg_left (hCy _ (J.sigma_mem (J.kappaTop_subset_carrier hs)))
                    (norm_nonneg lam))
        · have hsJ := J.kappaTop_subset_carrier hs
          have hgc : ContinuousWithinAt g J.kappaTop s := by
            rcases (mem_restrictIcc'.mp hsJ).2.2.eq_or_lt with hs_eq_β | hsβ
            · subst hs_eq_β
              exact (hg_cont s (by
                rw [kappaTop2_eq_kappa_kappaTop hne]; exact (hJ_prop hα hβ hαβ).2.2 hs)).mono
                (fun r hr ↦ by
                  rw [kappaTop2_eq_kappa_kappaTop hne]; exact (hJ_prop hα hβ hαβ).2.2 hr)
            · have hfw1 := ((hJ_prop hα hβ hαβ).2.1 s hsJ hsβ).symm.trans hfwJ
              exact (hg_cw s ((hJ_prop hα hβ hαβ).2.2 hs) hfw1).mono (hJ_prop hα hβ hαβ).2.2
          have hy_fw : ContinuousWithinAt (fun r ↦ y (J.sigma r)) J.kappaTop s :=
            (hyc _ (J.sigma_mem hsJ)).comp
              ((continuousWithinAt_sigma hsJ hfwJ).mono J.kappaTop_subset_carrier)
              (fun r hr ↦ J.sigma_mem (J.kappaTop_subset_carrier hr))
          exact hgc.sub (continuousWithinAt_const.mul hy_fw)
      have h_sub_L : ∀ (w : ℝ → ℂ) {c d : ℝ}, c ∈ JL → d ∈ JL →
          JL.deltaAntideriv w c d = J.deltaAntideriv w c d := fun w {c d} hc hd ↦
        deltaAntideriv_subTimeScale_eq hJL_sub hKJ (𝕋₁.isCompact_restrictIcc hα hle_u)
          (fun s hs t ht _ x hx hsx hxt ↦ mem_restrictIcc'.mpr
            ⟨(mem_restrictIcc'.mp hx).1, (mem_restrictIcc'.mp hs).2.1.trans hsx,
              hxt.trans (mem_restrictIcc'.mp ht).2.2⟩) w hc hd
      have h_sub_R : ∀ (w : ℝ → ℂ) {c d : ℝ}, c ∈ JR → d ∈ JR →
          JR.deltaAntideriv w c d = J.deltaAntideriv w c d := fun w {c d} hc hd ↦
        deltaAntideriv_subTimeScale_eq hJR_sub hKJ (𝕋₁.isCompact_restrictIcc hu'1 hu'_le_β)
          (fun s hs t ht _ x hx hsx hxt ↦ mem_restrictIcc'.mpr
            ⟨(mem_restrictIcc'.mp hx).1, (mem_restrictIcc'.mp hs).2.1.trans hsx,
              hxt.trans (mem_restrictIcc'.mp ht).2.2⟩) w hc hd
      have h_L_fw : ∀ {s : ℝ}, s ∈ JL → s < u → JL.sigma s = J.sigma s :=
        fun {s} hs hsu ↦ (sigma_restrictIcc_eq hα huJ'.1 hle_u
          (mem_restrictIcc'.mp hs).1 (mem_restrictIcc'.mp hs).2.1 hsu).trans
          ((hJ_prop hα hβ hαβ).2.1 s (hJL_sub hs) (hsu.trans hu_lt_β)).symm
      have h_R_fw : ∀ {s : ℝ}, s ∈ JR → s < β → JR.sigma s = J.sigma s :=
        fun {s} hs hsβ ↦ (sigma_restrictIcc_eq hu'1 hβ hu'_le_β
          (mem_restrictIcc'.mp hs).1 (mem_restrictIcc'.mp hs).2.1 hsβ).trans
          ((hJ_prop hα hβ hαβ).2.1 s (hJR_sub hs) hsβ).symm
      have h_congr_L_fn : ∀ (yL vL yR vR : ℝ → ℂ) (lam : ℂ) {c d : ℝ},
          c ∈ JL → d ∈ JL →
          let y := fun t ↦ if t ≤ u then yL t else yR t
          let v := fun t ↦ if t ≤ u then vL t else vR t
          JL.deltaAntideriv vL c d = J.deltaAntideriv v c d ∧
          JL.deltaAntideriv (fun s ↦ g s - lam * yL (JL.sigma s)) c d =
            J.deltaAntideriv (fun s ↦ g s - lam * y (J.sigma s)) c d := by
        intro yL vL yR vR lam c d hc hd y v
        have hKJL := 𝕋₁.isCompact_restrictIcc hα hle_u
        refine ⟨?_, ?_⟩
        · rw [← h_sub_L _ hc hd]; simp only [deltaAntideriv_def]
          congr 1; ext x
          exact (ite_eq_left_iff.mpr fun h ↦
            False.elim (h (mem_restrictIcc'.mp (floorPoint_mem hKJL x)).2.2)).symm
        · rw [← h_sub_L _ hc hd]; simp only [deltaAntideriv_def]
          apply intervalIntegral.integral_congr_ae
          filter_upwards [MeasureTheory.Measure.ae_ne MeasureTheory.volume JL.maxPoint]
            with x hx_ne hx_mem
          have hx_ge : JL.minPoint ≤ x :=
            (le_min (minPoint_le_of_mem hKJL hc) (minPoint_le_of_mem hKJL hd)).trans hx_mem.1.le
          have hx_max : x < JL.maxPoint := lt_of_le_of_ne
            (hx_mem.2.trans
              (max_le (le_maxPoint_of_mem hKJL hc) (le_maxPoint_of_mem hKJL hd))) hx_ne
          have hfl_L := floorPoint_mem hKJL x
          have hfl_lt : JL.floorPoint x < u := by
            rw [← maxPoint_restrictIcc hα huJ'.1 hle_u]
            exact (floorPoint_le_of_ge_minPoint hKJL hx_ge).trans_lt hx_max
          rw [← h_L_fw hfl_L hfl_lt]
          exact congrArg (fun z ↦ g (JL.floorPoint x) - lam * z)
            (ite_eq_left_iff.mpr fun h ↦
              False.elim (h (mem_restrictIcc'.mp (JL.sigma_mem hfl_L)).2.2)).symm
      have h_congr_R_fn : ∀ (yL vL yR vR : ℝ → ℂ) (lam : ℂ) {c d : ℝ},
          c ∈ JR → d ∈ JR →
          let y := fun t ↦ if t ≤ u then yL t else yR t
          let v := fun t ↦ if t ≤ u then vL t else vR t
          JR.deltaAntideriv vR c d = J.deltaAntideriv v c d ∧
          JR.deltaAntideriv (fun s ↦ g s - lam * yR (JR.sigma s)) c d =
            J.deltaAntideriv (fun s ↦ g s - lam * y (J.sigma s)) c d := by
        intro yL vL yR vR lam c d hc hd y v
        have hKJR := 𝕋₁.isCompact_restrictIcc hu'1 hu'_le_β
        refine ⟨?_, ?_⟩
        · rw [← h_sub_R _ hc hd]; simp only [deltaAntideriv_def]
          congr 1; ext x
          exact (ite_eq_right_iff.mpr fun h ↦ False.elim
            (hu_lt_fw.not_ge ((mem_restrictIcc'.mp (floorPoint_mem hKJR x)).2.1.trans h))).symm
        · rw [← h_sub_R _ hc hd]; simp only [deltaAntideriv_def]
          apply intervalIntegral.integral_congr_ae
          filter_upwards [MeasureTheory.Measure.ae_ne MeasureTheory.volume JR.maxPoint]
            with x hx_ne hx_mem
          have hx_ge : JR.minPoint ≤ x :=
            (le_min (minPoint_le_of_mem hKJR hc) (minPoint_le_of_mem hKJR hd)).trans hx_mem.1.le
          have hx_max : x < JR.maxPoint := lt_of_le_of_ne
            (hx_mem.2.trans
              (max_le (le_maxPoint_of_mem hKJR hc) (le_maxPoint_of_mem hKJR hd))) hx_ne
          have hfl_R := floorPoint_mem hKJR x
          have hfl_lt : JR.floorPoint x < β := by
            rw [← maxPoint_restrictIcc hu'1 hβ hu'_le_β]
            exact (floorPoint_le_of_ge_minPoint hKJR hx_ge).trans_lt hx_max
          rw [← h_R_fw hfl_R hfl_lt]
          exact congrArg (fun z ↦ g (JR.floorPoint x) - lam * z)
            (ite_eq_right_iff.mpr fun h ↦
              False.elim (hu_lt_fw.not_ge
                ((mem_restrictIcc'.mp (JR.sigma_mem hfl_R)).2.1.trans h))).symm
      have ha₀' := mem_restrictIcc'.mp ha₀_mem
      rcases hpart a₀ ha₀_mem with haL | haR
      · have ha₀L : a₀ ∈ JL := mem_restrictIcc'.mpr ⟨ha₀'.1, ha₀'.2.1, haL⟩
        obtain ⟨yL, vL, hyLc, hvLc, hyLlc, hvLlc, hyLld, hvLld, hL_eq⟩ :=
          ih α u a₀ hα huJ'.1 hle_u ha₀L η ζ hηc hζc hηd hζd hJL_fin hJL_card
        have huL : u ∈ JL := mem_restrictIcc'.mpr ⟨huJ'.1, hle_u, le_rfl⟩
        let ηR : ℂ → ℂ := fun lam ↦ yL lam u + h_gap_c * vL lam u
        let ζR : ℂ → ℂ := fun lam ↦ vL lam u + h_gap_c * (g u - lam * ηR lam)
        have hηRc : ContinuousOn ηR (Metric.closedBall 0 R) :=
          (hyLlc u huL).add (continuousOn_const.mul (hvLlc u huL))
        have hζRc : ContinuousOn ζR (Metric.closedBall 0 R) :=
          (hvLlc u huL).add (continuousOn_const.mul
            (continuousOn_const.sub (continuousOn_id.mul hηRc)))
        have hηRd : DifferentiableOn ℂ ηR (Metric.ball 0 R) :=
          (hyLld u huL).add ((differentiable_const _).differentiableOn.mul (hvLld u huL))
        have hζRd : DifferentiableOn ℂ ζR (Metric.ball 0 R) :=
          (hvLld u huL).add ((differentiable_const _).differentiableOn.mul
            ((differentiable_const _).differentiableOn.sub
              (differentiable_id.differentiableOn.mul hηRd)))
        have hu'R : u' ∈ JR := mem_restrictIcc'.mpr ⟨hu'1, le_rfl, hu'_le_β⟩
        obtain ⟨yR, vR, hyRc, hvRc, hyRlc, hvRlc, hyRld, hvRld, hR_eq⟩ :=
          ih u' β u' hu'1 hβ hu'_le_β hu'R ηR ζR hηRc hζRc hηRd hζRd hJR_fin hJR_card
        let y : ℂ → ℝ → ℂ := fun lam t ↦ if t ≤ u then yL lam t else yR lam t
        let v : ℂ → ℝ → ℂ := fun lam t ↦ if t ≤ u then vL lam t else vR lam t
        refine ⟨y, v,
          fun lam hlam ↦ continuousOn_piecewise_clopen h_cl_L h_cl_R
            (by rw [hJL_eq_i]; exact hyLc lam hlam) (by rw [hJR_eq_c]; exact hyRc lam hlam),
          fun lam hlam ↦ continuousOn_piecewise_clopen h_cl_L h_cl_R
            (by rw [hJL_eq_i]; exact hvLc lam hlam) (by rw [hJR_eq_c]; exact hvRc lam hlam),
          fun t ht ↦ by
            have ht' := mem_restrictIcc'.mp ht; dsimp [y]; split_ifs with htu
            · exact hyLlc t (mem_restrictIcc'.mpr ⟨ht'.1, ht'.2.1, htu⟩)
            · exact hyRlc t (mem_restrictIcc'.mpr
                ⟨ht'.1, sigma_le_of_mem_of_lt ht'.1 (lt_of_not_ge htu), ht'.2.2⟩),
          fun t ht ↦ by
            have ht' := mem_restrictIcc'.mp ht; dsimp [v]; split_ifs with htu
            · exact hvLlc t (mem_restrictIcc'.mpr ⟨ht'.1, ht'.2.1, htu⟩)
            · exact hvRlc t (mem_restrictIcc'.mpr
                ⟨ht'.1, sigma_le_of_mem_of_lt ht'.1 (lt_of_not_ge htu), ht'.2.2⟩),
          fun t ht ↦ by
            have ht' := mem_restrictIcc'.mp ht; dsimp [y]; split_ifs with htu
            · exact hyLld t (mem_restrictIcc'.mpr ⟨ht'.1, ht'.2.1, htu⟩)
            · exact hyRld t (mem_restrictIcc'.mpr
                ⟨ht'.1, sigma_le_of_mem_of_lt ht'.1 (lt_of_not_ge htu), ht'.2.2⟩),
          fun t ht ↦ by
            have ht' := mem_restrictIcc'.mp ht; dsimp [v]; split_ifs with htu
            · exact hvLld t (mem_restrictIcc'.mpr ⟨ht'.1, ht'.2.1, htu⟩)
            · exact hvRld t (mem_restrictIcc'.mpr
                ⟨ht'.1, sigma_le_of_mem_of_lt ht'.1 (lt_of_not_ge htu), ht'.2.2⟩),
          fun lam hlam t ht ↦ ?_⟩
        obtain ⟨hbv, hcwv, hbw, hcww⟩ := h_piece_bc (yL lam) (vL lam) (yR lam) (vR lam)
          (hyLc lam hlam) (hyRc lam hlam) (hvLc lam hlam) (hvRc lam hlam) lam
        have hyu' : y lam u' = ηR lam := by
          dsimp [y]; rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hu_lt_fw.not_ge h)]
          have := (hR_eq lam hlam u' hu'R).1; rwa [deltaAntideriv_self, add_zero] at this
        have ht' := mem_restrictIcc'.mp ht
        rcases hpart t ht with htL | htR
        · have htJL : t ∈ JL := mem_restrictIcc'.mpr ⟨ht'.1, ht'.2.1, htL⟩
          have hcL := h_congr_L_fn (yL lam) (vL lam) (yR lam) (vR lam) lam ha₀L htJL
          have hLy := (hL_eq lam hlam t htJL).1; rw [hcL.1] at hLy
          have hLv := (hL_eq lam hlam t htJL).2; rw [hcL.2] at hLv
          exact ⟨by dsimp [y]; rwa [ite_eq_left_iff.mpr fun h ↦ False.elim (h htL)],
            by dsimp [v]; rwa [ite_eq_left_iff.mpr fun h ↦ False.elim (h htL)]⟩
        · have htJR : t ∈ JR := mem_restrictIcc'.mpr ⟨ht'.1, htR, ht'.2.2⟩
          have hcL := h_congr_L_fn (yL lam) (vL lam) (yR lam) (vR lam) lam ha₀L huL
          have hcR := h_congr_R_fn (yL lam) (vL lam) (yR lam) (vR lam) lam hu'R htJR
          have hLy := (hL_eq lam hlam u huL).1; rw [hcL.1] at hLy
          have hLv := (hL_eq lam hlam u huL).2; rw [hcL.2] at hLv
          have hRy := (hR_eq lam hlam t htJR).1; rw [hcR.1] at hRy
          have hRv := (hR_eq lam hlam t htJR).2; rw [hcR.2] at hRv
          have hsplit_v := deltaAntideriv_split_jump hKJ hbv hcwv hu_in_kJ
            (hJL_sub ha₀L) (hJR_sub htJR)
          have hsplit_w := deltaAntideriv_split_jump hKJ hbw hcww hu_in_kJ
            (hJL_sub ha₀L) (hJR_sub htJR)
          rw [hfw_u] at hsplit_v hsplit_w
          have hy_t : y lam t = yR lam t := by
            dsimp [y]
            rw [ite_eq_right_iff.mpr fun h ↦ False.elim ((hu_lt_fw.trans_le htR).not_ge h)]
          have hv_t : v lam t = vR lam t := by
            dsimp [v]
            rw [ite_eq_right_iff.mpr fun h ↦ False.elim ((hu_lt_fw.trans_le htR).not_ge h)]
          have hyu'_eq : y lam (J.sigma u) = ηR lam := by rw [hfw_u, hyu']
          refine ⟨?_, ?_⟩
          · rw [hy_t, hRy]; dsimp [ηR]; rw [hLy]
            have hsv : J.deltaAntideriv (fun t ↦ if t ≤ u then vL lam t else vR lam t) a₀ t =
                J.deltaAntideriv (v lam) a₀ t := rfl
            have hsu : (if u ≤ u then vL lam u else vR lam u) = vL lam u :=
              ite_eq_left_iff.mpr fun h ↦ False.elim (h le_rfl)
            rw [hsu] at hsplit_v
            rw [← hsv, hsplit_v]; dsimp [h_gap_c]; ring
          · rw [hv_t, hRv]; dsimp [ζR]; rw [hLv]
            have hsw : J.deltaAntideriv (fun s ↦ g s - lam *
                  (fun t ↦ if t ≤ u then yL lam t else yR lam t) (J.sigma s)) a₀ t =
                J.deltaAntideriv (fun s ↦ g s - lam * y lam (J.sigma s)) a₀ t := rfl
            have hyu'' : (fun t ↦ if t ≤ u then yL lam t else yR lam t) u' = ηR lam := by
              have h1 := hyu'_eq; rw [hfw_u] at h1; exact h1
            rw [hyu''] at hsplit_w
            rw [← hsw, hsplit_w]; dsimp [h_gap_c]; ring
      · have ha₀R : a₀ ∈ JR := mem_restrictIcc'.mpr ⟨ha₀'.1, haR, ha₀'.2.2⟩
        obtain ⟨yR, vR, hyRc, hvRc, hyRlc, hvRlc, hyRld, hvRld, hR_eq⟩ :=
          ih u' β a₀ hu'1 hβ hu'_le_β ha₀R η ζ hηc hζc hηd hζd hJR_fin hJR_card
        have hu'R : u' ∈ JR := mem_restrictIcc'.mpr ⟨hu'1, le_rfl, hu'_le_β⟩
        let ζL : ℂ → ℂ := fun lam ↦ vR lam u' - h_gap_c * (g u - lam * yR lam u')
        let ηL : ℂ → ℂ := fun lam ↦ yR lam u' - h_gap_c * ζL lam
        have hζLc : ContinuousOn ζL (Metric.closedBall 0 R) :=
          (hvRlc u' hu'R).sub (continuousOn_const.mul
            (continuousOn_const.sub (continuousOn_id.mul (hyRlc u' hu'R))))
        have hηLc : ContinuousOn ηL (Metric.closedBall 0 R) :=
          (hyRlc u' hu'R).sub (continuousOn_const.mul hζLc)
        have hζLd : DifferentiableOn ℂ ζL (Metric.ball 0 R) :=
          (hvRld u' hu'R).sub ((differentiable_const _).differentiableOn.mul
            ((differentiable_const _).differentiableOn.sub
              (differentiable_id.differentiableOn.mul (hyRld u' hu'R))))
        have hηLd : DifferentiableOn ℂ ηL (Metric.ball 0 R) :=
          (hyRld u' hu'R).sub ((differentiable_const _).differentiableOn.mul hζLd)
        have huL : u ∈ JL := mem_restrictIcc'.mpr ⟨huJ'.1, hle_u, le_rfl⟩
        obtain ⟨yL, vL, hyLc, hvLc, hyLlc, hvLlc, hyLld, hvLld, hL_eq⟩ :=
          ih α u u hα huJ'.1 hle_u huL ηL ζL hηLc hζLc hηLd hζLd hJL_fin hJL_card
        let y : ℂ → ℝ → ℂ := fun lam t ↦ if t ≤ u then yL lam t else yR lam t
        let v : ℂ → ℝ → ℂ := fun lam t ↦ if t ≤ u then vL lam t else vR lam t
        refine ⟨y, v,
          fun lam hlam ↦ continuousOn_piecewise_clopen h_cl_L h_cl_R
            (by rw [hJL_eq_i]; exact hyLc lam hlam) (by rw [hJR_eq_c]; exact hyRc lam hlam),
          fun lam hlam ↦ continuousOn_piecewise_clopen h_cl_L h_cl_R
            (by rw [hJL_eq_i]; exact hvLc lam hlam) (by rw [hJR_eq_c]; exact hvRc lam hlam),
          fun t ht ↦ by
            have ht' := mem_restrictIcc'.mp ht; dsimp [y]; split_ifs with htu
            · exact hyLlc t (mem_restrictIcc'.mpr ⟨ht'.1, ht'.2.1, htu⟩)
            · exact hyRlc t (mem_restrictIcc'.mpr
                ⟨ht'.1, sigma_le_of_mem_of_lt ht'.1 (lt_of_not_ge htu), ht'.2.2⟩),
          fun t ht ↦ by
            have ht' := mem_restrictIcc'.mp ht; dsimp [v]; split_ifs with htu
            · exact hvLlc t (mem_restrictIcc'.mpr ⟨ht'.1, ht'.2.1, htu⟩)
            · exact hvRlc t (mem_restrictIcc'.mpr
                ⟨ht'.1, sigma_le_of_mem_of_lt ht'.1 (lt_of_not_ge htu), ht'.2.2⟩),
          fun t ht ↦ by
            have ht' := mem_restrictIcc'.mp ht; dsimp [y]; split_ifs with htu
            · exact hyLld t (mem_restrictIcc'.mpr ⟨ht'.1, ht'.2.1, htu⟩)
            · exact hyRld t (mem_restrictIcc'.mpr
                ⟨ht'.1, sigma_le_of_mem_of_lt ht'.1 (lt_of_not_ge htu), ht'.2.2⟩),
          fun t ht ↦ by
            have ht' := mem_restrictIcc'.mp ht; dsimp [v]; split_ifs with htu
            · exact hvLld t (mem_restrictIcc'.mpr ⟨ht'.1, ht'.2.1, htu⟩)
            · exact hvRld t (mem_restrictIcc'.mpr
                ⟨ht'.1, sigma_le_of_mem_of_lt ht'.1 (lt_of_not_ge htu), ht'.2.2⟩),
          fun lam hlam t ht ↦ ?_⟩
        obtain ⟨hbv, hcwv, hbw, hcww⟩ := h_piece_bc (yL lam) (vL lam) (yR lam) (vR lam)
          (hyLc lam hlam) (hyRc lam hlam) (hvLc lam hlam) (hvRc lam hlam) lam
        have hvu : v lam u = ζL lam := by
          dsimp [v]; rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h le_rfl)]
          have := (hL_eq lam hlam u huL).2; rwa [deltaAntideriv_self, add_zero] at this
        have ht' := mem_restrictIcc'.mp ht
        rcases hpart t ht with htL | htR
        · have htJL : t ∈ JL := mem_restrictIcc'.mpr ⟨ht'.1, ht'.2.1, htL⟩
          have hcR := h_congr_R_fn (yL lam) (vL lam) (yR lam) (vR lam) lam ha₀R hu'R
          have hcL := h_congr_L_fn (yL lam) (vL lam) (yR lam) (vR lam) lam huL htJL
          have hRy := (hR_eq lam hlam u' hu'R).1; rw [hcR.1] at hRy
          have hRv := (hR_eq lam hlam u' hu'R).2; rw [hcR.2] at hRv
          have hLy := (hL_eq lam hlam t htJL).1; rw [hcL.1] at hLy
          have hLv := (hL_eq lam hlam t htJL).2; rw [hcL.2] at hLv
          have hyu'_eq : y lam (J.sigma u) = yR lam u' := by
            rw [hfw_u]; dsimp [y]; rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hu_lt_fw.not_ge h)]
          have hy_t : y lam t = yL lam t := by
            dsimp [y]; rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h htL)]
          have hv_t : v lam t = vL lam t := by
            dsimp [v]; rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h htL)]
          refine ⟨?_, ?_⟩
          · rw [hy_t, hLy]; dsimp [ηL]; rw [hRy]
            have hsp := deltaAntideriv_sigma_sub hKJ hbv hcwv (hJR_sub ha₀R) (hJL_sub huL)
            rw [mu_def, hfw_u, Complex.real_smul] at hsp
            have hst := deltaAntideriv_sub_deltaAntideriv hKJ hbv hcwv
              (hJR_sub ha₀R) (hJL_sub huL) (hJL_sub htJL)
            have hvu' : (if u ≤ u then vL lam u else vR lam u) = ζL lam := hvu
            have hsv : J.deltaAntideriv (fun t ↦ if t ≤ u then vL lam t else vR lam t) a₀ t =
                J.deltaAntideriv (v lam) a₀ t := rfl
            rw [hvu'] at hsp
            rw [← hsv]; dsimp [h_gap_c] at hsp ⊢; linear_combination hsp - hst
          · rw [hv_t, hLv]; dsimp [ζL]; rw [hRv]
            have hsp := deltaAntideriv_sigma_sub hKJ hbw hcww (hJR_sub ha₀R) (hJL_sub huL)
            rw [mu_def, hfw_u, Complex.real_smul] at hsp
            have hst := deltaAntideriv_sub_deltaAntideriv hKJ hbw hcww
              (hJR_sub ha₀R) (hJL_sub huL) (hJL_sub htJL)
            have hsw : J.deltaAntideriv (fun s ↦ g s - lam *
                  (fun t ↦ if t ≤ u then yL lam t else yR lam t) (J.sigma s)) a₀ t =
                J.deltaAntideriv (fun s ↦ g s - lam * y lam (J.sigma s)) a₀ t := rfl
            have hyu'' : (fun t ↦ if t ≤ u then yL lam t else yR lam t) u' = yR lam u' := by
              have h1 := hyu'_eq; rw [hfw_u] at h1; exact h1
            rw [hyu''] at hsp
            rw [← hsw]; dsimp [h_gap_c] at hsp ⊢; linear_combination hsp - hst
        · have htJR : t ∈ JR := mem_restrictIcc'.mpr ⟨ht'.1, htR, ht'.2.2⟩
          have hcR := h_congr_R_fn (yL lam) (vL lam) (yR lam) (vR lam) lam ha₀R htJR
          have hRy := (hR_eq lam hlam t htJR).1; rw [hcR.1] at hRy
          have hRv := (hR_eq lam hlam t htJR).2; rw [hcR.2] at hRv
          exact ⟨by dsimp [y]; rwa [ite_eq_right_iff.mpr fun h ↦
              False.elim ((hu_lt_fw.trans_le htR).not_ge h)],
            by dsimp [v]; rwa [ite_eq_right_iff.mpr fun h ↦
              False.elim ((hu_lt_fw.trans_le htR).not_ge h)]⟩

private theorem exists_sol_on_closedBall (𝕋 : TimeScale) (hK : IsCompact (𝕋 : Set ℝ))
    (hne : 𝕋.kappaTop.Nonempty) (hclosure : ∀ t ∈ 𝕋.kappaTop2, 𝕋.sigma t ∈ 𝕋.kappaTop)
    {a : ℝ} (ha : a ∈ 𝕋.kappaTop) {g : ℝ → ℂ} (hg_cont : ContinuousOn g 𝕋.kappaTop2)
    (y₀ v₀ : ℂ) {R : ℝ} (hR : 0 < R) :
    ∃ y v : ℂ → ℝ → ℂ,
      (∀ lam ∈ Metric.closedBall (0 : ℂ) R, ContinuousOn (y lam) (𝕋 : Set ℝ)) ∧
      (∀ lam ∈ Metric.closedBall (0 : ℂ) R, ContinuousOn (v lam) 𝕋.kappaTop) ∧
      (∀ t ∈ 𝕋, ContinuousOn (fun lam ↦ y lam t) (Metric.closedBall 0 R)) ∧
      (∀ t ∈ 𝕋.kappaTop, ContinuousOn (fun lam ↦ v lam t) (Metric.closedBall 0 R)) ∧
      (∀ t ∈ 𝕋, DifferentiableOn ℂ (fun lam ↦ y lam t) (Metric.ball 0 R)) ∧
      (∀ t ∈ 𝕋.kappaTop, DifferentiableOn ℂ (fun lam ↦ v lam t) (Metric.ball 0 R)) ∧
      (∀ lam ∈ Metric.closedBall (0 : ℂ) R,
        y lam a = y₀ ∧ v lam a = v₀ ∧ 𝕋.IsSecondOrderDynamicSol g lam (y lam) ∧
        (∀ t ∈ 𝕋.kappaTop, 𝕋.vectorDeltaDeriv (y lam) t = v lam t)) := by
  classical
  let 𝕋₁ : TimeScale := 𝕋.kappa hne
  have hK₁ : IsCompact (𝕋₁ : Set ℝ) := by rw [coe_kappa]; exact isCompact_kappaTop hK
  let α : ℝ := 𝕋₁.minPoint
  let β : ℝ := 𝕋₁.maxPoint
  have hα : α ∈ 𝕋₁ := minPoint_mem hK₁
  have hβ : β ∈ 𝕋₁ := maxPoint_mem hK₁
  have hαβ : α ≤ β := minPoint_le_maxPoint hK₁
  let J := 𝕋₁.restrictIcc' hα hαβ
  have hJ_eq : (J : Set ℝ) = (𝕋₁ : Set ℝ) := by
    ext t; simp only [J, coe_restrictIcc, Set.mem_inter_iff, Set.mem_Icc]
    exact ⟨fun h ↦ h.1, fun ht ↦ ⟨ht, minPoint_le_of_mem hK₁ ht, le_maxPoint_of_mem hK₁ ht⟩⟩
  have ha₁ : a ∈ 𝕋₁ := mem_kappa.mpr ha
  have haJ : a ∈ J :=
    mem_restrictIcc'.mpr ⟨ha₁, minPoint_le_of_mem hK₁ ha₁, le_maxPoint_of_mem hK₁ ha₁⟩
  let δ : ℝ := (2 * max 1 R * Real.exp 1)⁻¹
  have hδ : 0 < δ := by positivity
  have hfin : {u ∈ (J : Set ℝ) | u < β ∧ δ ≤ 𝕋₁.mu u}.Finite :=
    (finite_large_mu hK₁ hδ).subset fun u hu ↦ ⟨(mem_restrictIcc'.mp hu.1).1, hu.2.2⟩
  obtain ⟨y₁, v₁, hy₁c, hv₁c, hy₁lc, hv₁lc, hy₁ld, hv₁ld, h_int⟩ :=
    exists_sol_on_T1_closedBall hK hne hg_cont hR
      hfin.toFinset.card α β a hα hβ hαβ haJ (fun _ ↦ y₀) (fun _ ↦ v₀)
      continuousOn_const continuousOn_const
      (differentiable_const _).differentiableOn (differentiable_const _).differentiableOn
      hfin le_rfl
  have hJ_eq_T1 : J = 𝕋₁ := SetLike.coe_injective hJ_eq
  let m₁ : ℝ := 𝕋.maxPoint
  have hm₁ : m₁ ∈ 𝕋 := maxPoint_mem hK
  let β_gap : ℂ := ((m₁ - β : ℝ) : ℂ)
  let y : ℂ → ℝ → ℂ := fun lam t ↦
    if t ∈ 𝕋₁ then y₁ lam t else y₁ lam β + β_gap * v₁ lam β
  have hm_case : (𝕋 : Set ℝ) = (𝕋₁ : Set ℝ) ∨
      ((𝕋 : Set ℝ) = insert m₁ (𝕋₁ : Set ℝ) ∧ m₁ ∉ 𝕋₁ ∧ β = 𝕋.rho m₁ ∧ ∀ s ∈ 𝕋₁, s ≤ β) := by
    by_cases hmK : m₁ ∈ 𝕋.kappaTop
    · left; ext t; rw [coe_kappa]; refine ⟨fun ht ↦ ?_, fun ht ↦ 𝕋.kappaTop_subset_carrier ht⟩
      rcases (le_maxPoint_of_mem hK ht).eq_or_lt with rfl | hlt
      · exact hmK
      · exact mem_kappaTop_of_lt_mem ht hm₁ hlt
    · right
      have hm1_n : m₁ ∉ 𝕋₁ := fun h ↦ hmK (mem_kappa.mp h)
      have hT_eq : (𝕋 : Set ℝ) = insert m₁ (𝕋₁ : Set ℝ) := by
        ext t; rw [coe_kappa]; constructor
        · intro ht; rcases (le_maxPoint_of_mem hK ht).eq_or_lt with rfl | hlt
          · exact Set.mem_insert _ _
          · exact Set.mem_insert_of_mem _ (mem_kappaTop_of_lt_mem ht hm₁ hlt)
        · rintro (rfl | ht)
          · exact hm₁
          · exact 𝕋.kappaTop_subset_carrier ht
      have hmaxT : IsGreatest (𝕋 : Set ℝ) m₁ ∧ ¬ 𝕋.IsLeftDense m₁ := by
        by_contra hbad; exact hmK (mem_kappaTop_iff_not_isGreatest.mpr ⟨hm₁, hbad⟩)
      have hlow : ∃ s ∈ 𝕋, s < m₁ :=
        ⟨a, 𝕋.kappaTop_subset_carrier ha, lt_of_le_of_ne
          (le_maxPoint_of_mem hK (𝕋.kappaTop_subset_carrier ha)) (fun heq ↦ hmK (heq ▸ ha))⟩
      have hbm : 𝕋.rho m₁ < m₁ :=
        lt_of_le_of_ne (𝕋.rho_le m₁) (fun heq ↦ hmaxT.2 (isLeftDense_iff.mpr ⟨hm₁, hlow, heq⟩))
      have hbm_in : 𝕋.rho m₁ ∈ 𝕋₁ :=
        mem_kappa.mpr (mem_kappaTop_of_lt_mem (𝕋.rho_mem hm₁) hm₁ hbm)
      have hβ_eq : β = 𝕋.rho m₁ := by
        apply le_antisymm
        · have hβ_lt : β < m₁ :=
            lt_of_le_of_ne (le_maxPoint_of_mem hK (𝕋.kappaTop_subset_carrier (mem_kappa.mp hβ)))
              (fun heq ↦ hmK (heq ▸ mem_kappa.mp hβ))
          exact le_rho_of_mem_of_lt (𝕋.kappaTop_subset_carrier (mem_kappa.mp hβ)) hβ_lt
        · exact le_maxPoint_of_mem hK₁ hbm_in
      exact ⟨hT_eq, hm1_n, hβ_eq, fun s hs ↦ le_maxPoint_of_mem hK₁ hs⟩
  have h_cont_y : ∀ lam ∈ Metric.closedBall 0 R, ContinuousOn (y lam) (𝕋 : Set ℝ) := by
    intro lam hlam
    rcases hm_case with hEq | ⟨hT_eq, hm1_n, _, _⟩
    · have hc : ContinuousOn (y₁ lam) (𝕋 : Set ℝ) := by
        rw [hEq, ← hJ_eq]; exact hy₁c lam hlam
      exact hc.congr fun t ht ↦ by
        dsimp [y]
        exact ite_eq_left_iff.mpr fun h ↦
          False.elim (h (by rw [← SetLike.mem_coe, ← hEq]; exact ht))
    · have hcl1 : IsClosed ((𝕋 : Set ℝ) ∩ (𝕋₁ : Set ℝ)) := hK.isClosed.inter 𝕋₁.isClosed
      have hcl2 : IsClosed ((𝕋 : Set ℝ) ∩ (𝕋₁ : Set ℝ)ᶜ) := by
        have hsing : (𝕋 : Set ℝ) ∩ (𝕋₁ : Set ℝ)ᶜ = {m₁} := by
          ext s; rw [hT_eq]
          simp only [Set.mem_inter_iff, Set.mem_insert_iff, SetLike.mem_coe, Set.mem_compl_iff,
            Set.mem_singleton_iff]
          exact ⟨fun ⟨h1, h2⟩ ↦ h1.resolve_right h2, fun h ↦ ⟨Or.inl h, h ▸ hm1_n⟩⟩
        rw [hsing]; exact isClosed_singleton
      have hc1 : ContinuousOn (y₁ lam) ((𝕋 : Set ℝ) ∩ (𝕋₁ : Set ℝ)) := by
        rw [Set.inter_eq_right.mpr (by rw [coe_kappa]; exact 𝕋.kappaTop_subset_carrier), ← hJ_eq]
        exact hy₁c lam hlam
      exact continuousOn_piecewise_clopen hcl1 hcl2 hc1 continuousOn_const
  have hmemJ : ∀ {s : ℝ}, s ∈ 𝕋₁ → s ∈ J := fun hs ↦ by rwa [← SetLike.mem_coe, hJ_eq]
  refine ⟨y, v₁, h_cont_y, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro lam hlam; rw [← coe_kappa 𝕋 hne, ← hJ_eq]; exact hv₁c lam hlam
  · intro t ht; dsimp [y]; split_ifs with ht1
    · exact hy₁lc t (hmemJ ht1)
    · exact (hy₁lc β (hmemJ hβ)).add (continuousOn_const.mul (hv₁lc β (hmemJ hβ)))
  · intro t ht; exact hv₁lc t (hmemJ (mem_kappa.mpr ht))
  · intro t ht; dsimp [y]; split_ifs with ht1
    · exact hy₁ld t (hmemJ ht1)
    · exact (hy₁ld β (hmemJ hβ)).add ((differentiable_const _).differentiableOn.mul
        (hv₁ld β (hmemJ hβ)))
  · intro t ht; exact hv₁ld t (hmemJ (mem_kappa.mpr ht))
  · intro lam hlam
    have hya : y lam a = y₀ := by
      dsimp [y]; rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h ha₁)]
      have := (h_int lam hlam a haJ).1
      rwa [deltaAntideriv_self, add_zero] at this
    have hva : v₁ lam a = v₀ := by
      have := (h_int lam hlam a haJ).2
      rwa [deltaAntideriv_self, add_zero] at this
    have hy_cont_T : ContinuousOn (y lam) (𝕋 : Set ℝ) := h_cont_y lam hlam
    have hv_cont_T1 : ContinuousOn (v₁ lam) 𝕋.kappaTop := by
      rw [← coe_kappa 𝕋 hne, ← hJ_eq]; exact hv₁c lam hlam
    have hv_bdd : ∃ C, ∀ u ∈ 𝕋.kappaTop, ‖v₁ lam u‖ ≤ C :=
      (isCompact_kappaTop hK).exists_bound_of_continuousOn hv_cont_T1
    have hv_cw : ∀ u ∈ 𝕋.kappaTop, 𝕋.sigma u = u → ContinuousWithinAt (v₁ lam) 𝕋.kappaTop u :=
      fun u hu _ ↦ hv_cont_T1 u hu
    have h_floor_eq_T1 : ∀ {c d x : ℝ}, c ∈ 𝕋₁ → d ∈ 𝕋₁ → x ∈ Set.uIoc c d → x ≠ 𝕋.maxPoint →
        𝕋.floorPoint x = 𝕋₁.floorPoint x := by
      intro c d x hc hd hx_mem hx_ne
      have hx_ge : 𝕋₁.minPoint ≤ x :=
        (le_min (minPoint_le_of_mem hK₁ hc) (minPoint_le_of_mem hK₁ hd)).trans hx_mem.1.le
      have hx_max : x < 𝕋.maxPoint := lt_of_le_of_ne
        (hx_mem.2.trans (max_le
          (le_maxPoint_of_mem hK (𝕋.kappaTop_subset_carrier (mem_kappa.mp hc)))
          (le_maxPoint_of_mem hK (𝕋.kappaTop_subset_carrier (mem_kappa.mp hd))))) hx_ne
      have hu1 := floorPoint_mem hK₁ x
      have hu1_le := floorPoint_le_of_ge_minPoint hK₁ hx_ge
      have huT := floorPoint_mem hK x
      have huT_le := floorPoint_le_of_ge_minPoint hK
        ((minPoint_le_of_mem hK
          (𝕋.kappaTop_subset_carrier (mem_kappa.mp (minPoint_mem hK₁)))).trans hx_ge)
      have h1 := le_floorPoint_of_mem (𝕋.kappaTop_subset_carrier (mem_kappa.mp hu1)) hu1_le
      have huT_in : 𝕋.floorPoint x ∈ 𝕋₁ :=
        mem_kappa.mpr (mem_kappaTop_of_lt_mem huT hm₁ (huT_le.trans_lt hx_max))
      have h2 := le_floorPoint_of_mem huT_in huT_le
      exact le_antisymm h2 h1
    have hy_eq : ∀ t ∈ 𝕋, y lam t = y lam a + 𝕋.deltaAntideriv (v₁ lam) a t := by
      intro t ht
      by_cases ht1 : t ∈ 𝕋₁
      · have hy_J := (h_int lam hlam t (by rwa [← SetLike.mem_coe, hJ_eq])).1
        have h_eq_da : J.deltaAntideriv (v₁ lam) a t = 𝕋.deltaAntideriv (v₁ lam) a t := by
          rw [hJ_eq_T1]; simp only [deltaAntideriv_def]
          apply intervalIntegral.integral_congr_ae
          filter_upwards [MeasureTheory.Measure.ae_ne MeasureTheory.volume 𝕋.maxPoint]
            with x hx_ne hx_mem
          rw [h_floor_eq_T1 ha₁ ht1 hx_mem hx_ne]
        have hyt : y lam t = y₁ lam t := by
          dsimp [y]; rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h ht1)]
        rw [hyt, hya, hy_J, h_eq_da]
      · rcases hm_case with hEq | ⟨hT_eq, hm1_n, hβ_eq, _⟩
        · exact False.elim (ht1 (by rw [← SetLike.mem_coe, ← hEq]; exact ht))
        · have ht_eq : t = m₁ := by
            have ht' : t ∈ (𝕋 : Set ℝ) := ht
            rw [hT_eq] at ht'
            rcases ht' with rfl | ht_in
            · rfl
            · exact False.elim (ht1 ht_in)
          subst ht_eq
          have hβ_K : β ∈ 𝕋.kappaTop := mem_kappa.mp hβ
          have hfw_β : 𝕋.sigma β = m₁ := by
            have hlow : ∃ s ∈ 𝕋, s < m₁ :=
              ⟨a, 𝕋.kappaTop_subset_carrier ha, lt_of_le_of_ne
                (le_maxPoint_of_mem hK (𝕋.kappaTop_subset_carrier ha))
                (fun heq ↦ hm1_n (mem_kappa.mpr (heq ▸ ha)))⟩
            have hmaxT : IsGreatest (𝕋 : Set ℝ) m₁ ∧ ¬ 𝕋.IsLeftDense m₁ := by
              by_contra hbad
              exact hm1_n (mem_kappa.mpr (mem_kappaTop_iff_not_isGreatest.mpr ⟨hm₁, hbad⟩))
            have hls : 𝕋.IsLeftScattered m₁ := ⟨hm₁, lt_of_le_of_ne (𝕋.rho_le m₁)
              (fun heq ↦ hmaxT.2 (isLeftDense_iff.mpr ⟨hm₁, hlow, heq⟩))⟩
            rw [hβ_eq]; exact hls.sigma_rho
          have hjump := deltaAntideriv_sigma_sub hK hv_bdd hv_cw (𝕋.kappaTop_subset_carrier ha)
            (𝕋.kappaTop_subset_carrier hβ_K)
          rw [hfw_β, mu_def, hfw_β, Complex.real_smul] at hjump
          have hyβ : y lam β = y lam a + 𝕋.deltaAntideriv (v₁ lam) a β := by
            have hy_J := (h_int lam hlam β (by rwa [← SetLike.mem_coe, hJ_eq])).1
            have h_eq_da : J.deltaAntideriv (v₁ lam) a β = 𝕋.deltaAntideriv (v₁ lam) a β := by
              rw [hJ_eq_T1]; simp only [deltaAntideriv_def]
              apply intervalIntegral.integral_congr_ae
              filter_upwards [MeasureTheory.Measure.ae_ne MeasureTheory.volume 𝕋.maxPoint]
                with x hx_ne hx_mem
              rw [h_floor_eq_T1 ha₁ hβ hx_mem hx_ne]
            have hyβ0 : y lam β = y₁ lam β := by
              dsimp [y]; rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h hβ)]
            rw [hyβ0, hya, hy_J, h_eq_da]
          have hyβ' : y lam β = y₁ lam β := by
            dsimp [y]; rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h hβ)]
          have hym₁ : y lam m₁ = y₁ lam β + β_gap * v₁ lam β := by
            dsimp [y]; rw [ite_eq_right_iff.mpr fun h ↦ False.elim (ht1 h)]
          rw [hym₁, ← hyβ', hyβ]
          dsimp [β_gap]
          linear_combination -hjump
    have hv_eq : ∀ t ∈ 𝕋.kappaTop, v₁ lam t = v₁ lam a +
        𝕋₁.deltaAntideriv (fun s ↦ g s - lam * y lam (𝕋.sigma s)) a t := by
      intro t ht
      have ht1 : t ∈ 𝕋₁ := mem_kappa.mpr ht
      have hv_J := (h_int lam hlam t (by rwa [← SetLike.mem_coe, hJ_eq])).2
      have h_congr : J.deltaAntideriv (fun s ↦ g s - lam * y₁ lam (J.sigma s)) a t =
          𝕋₁.deltaAntideriv (fun s ↦ g s - lam * y lam (𝕋.sigma s)) a t := by
        rw [hJ_eq_T1]
        simp only [deltaAntideriv_def]
        apply intervalIntegral.integral_congr_ae
        filter_upwards [MeasureTheory.Measure.ae_ne MeasureTheory.volume 𝕋₁.maxPoint]
          with x hx_ne hx_mem
        have hx_ge : 𝕋₁.minPoint ≤ x :=
          (le_min (minPoint_le_of_mem hK₁ ha₁) (minPoint_le_of_mem hK₁ ht1)).trans hx_mem.1.le
        have hx_max : x < 𝕋₁.maxPoint := lt_of_le_of_ne
          (hx_mem.2.trans (max_le (le_maxPoint_of_mem hK₁ ha₁) (le_maxPoint_of_mem hK₁ ht1)))
          hx_ne
        have hfl := floorPoint_mem_kappaTop_of_lt_maxPoint hK₁ hx_ge hx_max
        have hfl2 : 𝕋₁.floorPoint x ∈ 𝕋.kappaTop2 := by
          rwa [kappaTop2_eq_kappa_kappaTop hne]
        have hfw_mem : 𝕋.sigma (𝕋₁.floorPoint x) ∈ 𝕋.kappaTop := hclosure _ hfl2
        have hfw_eq : 𝕋₁.sigma (𝕋₁.floorPoint x) = 𝕋.sigma (𝕋₁.floorPoint x) :=
          sigma_kappa_eq hfw_mem
        rw [hfw_eq]
        dsimp [y]; rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h (mem_kappa.mpr hfw_mem))]
      rw [hva, hv_J, h_congr]
    obtain ⟨hsol, hdv⟩ := eq_of_isSecondOrderDynamicSol_integral hK hne hclosure hg_cont lam ha
      hy_cont_T hv_cont_T1 hy_eq hv_eq
    exact ⟨hya, hva, hsol, hdv⟩

/-- Unique solution `y(·, λ) : ℝ → ℂ` of the second-order linear dynamic initial value problem
`-y^{ΔΔ}(t) + g(t) = λ * y(σ(t))` (`t ∈ 𝕋.kappaTop2`) with initial conditions `y(a) = y₀` and
`y^Δ(a) = v₀` at `a ∈ 𝕋.kappaTop` on a compact time scale `𝕋` satisfying
`σ(𝕋.kappaTop2) ⊆ 𝕋.kappaTop`. -/
noncomputable def secondOrderIVPSol (𝕋 : TimeScale) (hK : IsCompact (𝕋 : Set ℝ))
    (hclosure : ∀ t ∈ 𝕋.kappaTop2, 𝕋.sigma t ∈ 𝕋.kappaTop)
    {a : ℝ} (ha : a ∈ 𝕋.kappaTop) {g : ℝ → ℂ} (hg_cont : ContinuousOn g 𝕋.kappaTop2)
    (y₀ v₀ : ℂ) (lam : ℂ) : ℝ → ℂ := by
  classical
  exact (exists_sol_on_closedBall 𝕋 hK ⟨a, ha⟩ hclosure ha hg_cont y₀ v₀
    (lt_of_lt_of_le zero_lt_one (le_max_left (1 : ℝ) (‖lam‖ + 1)))).choose lam

private theorem exists_global_sol_of_spec (𝕋 : TimeScale) (hK : IsCompact (𝕋 : Set ℝ))
    (hclosure : ∀ t ∈ 𝕋.kappaTop2, 𝕋.sigma t ∈ 𝕋.kappaTop)
    {a : ℝ} (ha : a ∈ 𝕋.kappaTop) {g : ℝ → ℂ} (hg_cont : ContinuousOn g 𝕋.kappaTop2)
    (y₀ v₀ : ℂ) (lam : ℂ) :
    let y := 𝕋.secondOrderIVPSol hK hclosure ha hg_cont y₀ v₀ lam
    y a = y₀ ∧ 𝕋.vectorDeltaDeriv y a = v₀ ∧ 𝕋.IsSecondOrderDynamicSol g lam y := by
  classical
  let R : ℝ := max 1 (‖lam‖ + 1)
  have hR : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hlam : lam ∈ Metric.closedBall (0 : ℂ) R := by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact le_trans (by linarith) (le_max_right 1 (‖lam‖ + 1))
  have hex := exists_sol_on_closedBall 𝕋 hK ⟨a, ha⟩ hclosure ha hg_cont y₀ v₀ hR
  obtain ⟨_, _, _, _, _, _, hspec⟩ := hex.choose_spec.choose_spec
  obtain ⟨hya, hva, hsol, hdv⟩ := hspec lam hlam
  exact ⟨hya, (hdv a ha).trans hva, hsol⟩

/-- `𝕋.secondOrderIVPSol hK hclosure ha hg_cont y₀ v₀ lam` solves the second-order linear dynamic
equation `-y^{ΔΔ}(t) + g(t) = λ * y(σ(t))` on `𝕋`. -/
theorem isSecondOrderDynamicSol_secondOrderIVPSol (𝕋 : TimeScale) (hK : IsCompact (𝕋 : Set ℝ))
    (hclosure : ∀ t ∈ 𝕋.kappaTop2, 𝕋.sigma t ∈ 𝕋.kappaTop)
    {a : ℝ} (ha : a ∈ 𝕋.kappaTop) {g : ℝ → ℂ} (hg_cont : ContinuousOn g 𝕋.kappaTop2)
    (y₀ v₀ lam : ℂ) :
    𝕋.IsSecondOrderDynamicSol g lam (𝕋.secondOrderIVPSol hK hclosure ha hg_cont y₀ v₀ lam) :=
  (exists_global_sol_of_spec 𝕋 hK hclosure ha hg_cont y₀ v₀ lam).2.2

/-- Initial value `secondOrderIVPSol ... lam a = y₀`. -/
@[simp]
theorem secondOrderIVPSol_at_base (𝕋 : TimeScale) (hK : IsCompact (𝕋 : Set ℝ))
    (hclosure : ∀ t ∈ 𝕋.kappaTop2, 𝕋.sigma t ∈ 𝕋.kappaTop)
    {a : ℝ} (ha : a ∈ 𝕋.kappaTop) {g : ℝ → ℂ} (hg_cont : ContinuousOn g 𝕋.kappaTop2)
    (y₀ v₀ lam : ℂ) :
    𝕋.secondOrderIVPSol hK hclosure ha hg_cont y₀ v₀ lam a = y₀ :=
  (exists_global_sol_of_spec 𝕋 hK hclosure ha hg_cont y₀ v₀ lam).1

/-- Initial `Δ`-derivative `𝕋.vectorDeltaDeriv (secondOrderIVPSol ... lam) a = v₀`. -/
@[simp]
theorem vectorDeltaDeriv_secondOrderIVPSol_at_base (𝕋 : TimeScale) (hK : IsCompact (𝕋 : Set ℝ))
    (hclosure : ∀ t ∈ 𝕋.kappaTop2, 𝕋.sigma t ∈ 𝕋.kappaTop)
    {a : ℝ} (ha : a ∈ 𝕋.kappaTop) {g : ℝ → ℂ} (hg_cont : ContinuousOn g 𝕋.kappaTop2)
    (y₀ v₀ lam : ℂ) :
    𝕋.vectorDeltaDeriv (𝕋.secondOrderIVPSol hK hclosure ha hg_cont y₀ v₀ lam) a = v₀ :=
  (exists_global_sol_of_spec 𝕋 hK hclosure ha hg_cont y₀ v₀ lam).2.1

/-- Any solution `y` of `-y^{ΔΔ}(t) + g(t) = λ * y(σ(t))` with `y a = y₀` and
`𝕋.vectorDeltaDeriv y a = v₀` agrees with `secondOrderIVPSol ... lam` on all of `𝕋` (and their
`Δ`-derivatives agree on all of `𝕋.kappaTop`). -/
theorem eq_secondOrderIVPSol_of_isSecondOrderDynamicSol (𝕋 : TimeScale)
    (hK : IsCompact (𝕋 : Set ℝ)) (hclosure : ∀ t ∈ 𝕋.kappaTop2, 𝕋.sigma t ∈ 𝕋.kappaTop)
    {a : ℝ} (ha : a ∈ 𝕋.kappaTop) {g : ℝ → ℂ} (hg_cont : ContinuousOn g 𝕋.kappaTop2)
    {y₀ v₀ lam : ℂ} {y : ℝ → ℂ} (hy : 𝕋.IsSecondOrderDynamicSol g lam y)
    (hya : y a = y₀) (hy'a : 𝕋.vectorDeltaDeriv y a = v₀) :
    (∀ t ∈ 𝕋, y t = 𝕋.secondOrderIVPSol hK hclosure ha hg_cont y₀ v₀ lam t) ∧
      (∀ t ∈ 𝕋.kappaTop, 𝕋.vectorDeltaDeriv y t =
        𝕋.vectorDeltaDeriv (𝕋.secondOrderIVPSol hK hclosure ha hg_cont y₀ v₀ lam) t) :=
  eq_on_of_isSecondOrderDynamicSol_eq_ivp hK ha hy
    (isSecondOrderDynamicSol_secondOrderIVPSol 𝕋 hK hclosure ha hg_cont y₀ v₀ lam)
    (hya.trans (secondOrderIVPSol_at_base 𝕋 hK hclosure ha hg_cont y₀ v₀ lam).symm)
    (hy'a.trans
      (vectorDeltaDeriv_secondOrderIVPSol_at_base 𝕋 hK hclosure ha hg_cont y₀ v₀ lam).symm)

/-- For every fixed `t ∈ 𝕋`, the solution map `λ ↦ secondOrderIVPSol ... λ t` is entire on `ℂ`. -/
theorem differentiable_secondOrderIVPSol (𝕋 : TimeScale) (hK : IsCompact (𝕋 : Set ℝ))
    (hclosure : ∀ t ∈ 𝕋.kappaTop2, 𝕋.sigma t ∈ 𝕋.kappaTop)
    {a : ℝ} (ha : a ∈ 𝕋.kappaTop) {g : ℝ → ℂ} (hg_cont : ContinuousOn g 𝕋.kappaTop2)
    (y₀ v₀ : ℂ) {t : ℝ} (ht : t ∈ 𝕋) :
    Differentiable ℂ (fun lam ↦ 𝕋.secondOrderIVPSol hK hclosure ha hg_cont y₀ v₀ lam t) := by
  intro lam₀
  let R : ℝ := ‖lam₀‖ + 2
  have hR : 0 < R := by positivity
  obtain ⟨yR, _, _, _, _, _, hyRd, _, hspec⟩ :=
    exists_sol_on_closedBall 𝕋 hK ⟨a, ha⟩ hclosure ha hg_cont y₀ v₀ hR
  have hball : Metric.ball (0 : ℂ) R ∈ 𝓝 lam₀ :=
    Metric.isOpen_ball.mem_nhds (by rw [Metric.mem_ball, dist_zero_right]; dsimp [R]; linarith)
  have hev : (fun lam ↦ 𝕋.secondOrderIVPSol hK hclosure ha hg_cont y₀ v₀ lam t) =ᶠ[𝓝 lam₀]
      fun lam ↦ yR lam t := by
    filter_upwards [hball] with lam hlam
    obtain ⟨hya, hva, hsol, hdv⟩ := hspec lam (Metric.ball_subset_closedBall hlam)
    exact ((eq_secondOrderIVPSol_of_isSecondOrderDynamicSol 𝕋 hK hclosure ha hg_cont hsol hya
      ((hdv a ha).trans hva)).1 t ht).symm
  exact ((hyRd t ht).differentiableAt hball).congr_of_eventuallyEq hev

/-- For every fixed `t ∈ 𝕋.kappaTop`, the `Δ`-derivative map
`λ ↦ 𝕋.vectorDeltaDeriv (secondOrderIVPSol ... λ) t` is entire on `ℂ`. -/
theorem differentiable_vectorDeltaDeriv_secondOrderIVPSol (𝕋 : TimeScale)
    (hK : IsCompact (𝕋 : Set ℝ)) (hclosure : ∀ t ∈ 𝕋.kappaTop2, 𝕋.sigma t ∈ 𝕋.kappaTop)
    {a : ℝ} (ha : a ∈ 𝕋.kappaTop) {g : ℝ → ℂ} (hg_cont : ContinuousOn g 𝕋.kappaTop2)
    (y₀ v₀ : ℂ) {t : ℝ} (ht : t ∈ 𝕋.kappaTop) :
    Differentiable ℂ
      (fun lam ↦ 𝕋.vectorDeltaDeriv (𝕋.secondOrderIVPSol hK hclosure ha hg_cont y₀ v₀ lam) t) := by
  intro lam₀
  let R : ℝ := ‖lam₀‖ + 2
  have hR : 0 < R := by positivity
  obtain ⟨_, vR, _, _, _, _, _, hvRd, hspec⟩ :=
    exists_sol_on_closedBall 𝕋 hK ⟨a, ha⟩ hclosure ha hg_cont y₀ v₀ hR
  have hball : Metric.ball (0 : ℂ) R ∈ 𝓝 lam₀ :=
    Metric.isOpen_ball.mem_nhds (by rw [Metric.mem_ball, dist_zero_right]; dsimp [R]; linarith)
  have hev :
      (fun lam ↦ 𝕋.vectorDeltaDeriv (𝕋.secondOrderIVPSol hK hclosure ha hg_cont y₀ v₀ lam) t) =ᶠ[
          𝓝 lam₀] fun lam ↦ vR lam t := by
    filter_upwards [hball] with lam hlam
    obtain ⟨hya, hva, hsol, hdv⟩ := hspec lam (Metric.ball_subset_closedBall hlam)
    have huniq := (eq_secondOrderIVPSol_of_isSecondOrderDynamicSol 𝕋 hK hclosure ha hg_cont hsol hya
      ((hdv a ha).trans hva)).2 t ht
    rw [← huniq, hdv t ht]
  exact ((hvRd t ht).differentiableAt hball).congr_of_eventuallyEq hev

/-- Benchmark compact time scale `𝕋 = [0, 1] ∪ {2}` illustrating the sharpness of the
forward-jump closure hypothesis `σ(𝕋.kappaTop2) ⊆ 𝕋.kappaTop`: here `𝕋.kappaTop = [0, 1]`,
`𝕋.kappaTop2 = [0, 1]`, and `σ(1) = 2 ∉ 𝕋.kappaTop`. -/
def rightScatteredEndpointExample : TimeScale where
  carrier := Set.Icc (0 : ℝ) 1 ∪ {2}
  nonempty' := ⟨0, Or.inl ⟨le_rfl, zero_le_one⟩⟩
  isClosed' := _root_.isClosed_Icc.union isClosed_singleton

/-- Coercion of `rightScatteredEndpointExample` to `Set ℝ`. -/
@[simp, grind =]
theorem coe_rightScatteredEndpointExample :
    ((rightScatteredEndpointExample : TimeScale) : Set ℝ) = Set.Icc (0 : ℝ) 1 ∪ {2} := by rfl

/-- Membership in `rightScatteredEndpointExample`. -/
@[simp, grind =]
theorem mem_rightScatteredEndpointExample {t : ℝ} :
    t ∈ rightScatteredEndpointExample ↔ t ∈ Set.Icc (0 : ℝ) 1 ∨ t = 2 := by rfl

/-- `rightScatteredEndpointExample` is compact. -/
theorem isCompact_rightScatteredEndpointExample :
    IsCompact (rightScatteredEndpointExample : Set ℝ) :=
  CompactIccSpace.isCompact_Icc.union isCompact_singleton

/-- `rightScatteredEndpointExample.kappaTop = [0, 1]`. -/
@[simp]
theorem kappaTop_rightScatteredEndpointExample :
    rightScatteredEndpointExample.kappaTop = Set.Icc (0 : ℝ) 1 := by
  have hmax : IsGreatest (rightScatteredEndpointExample : Set ℝ) 2 := by
    refine ⟨Or.inr rfl, ?_⟩
    rintro t (ht | rfl)
    · linarith [ht.2]
    · rfl
  have hnld : ¬ rightScatteredEndpointExample.IsLeftDense 2 := by
    rw [isLeftDense_iff_forall_exists]
    rintro ⟨_, h⟩
    obtain ⟨s, hs, _, hs2⟩ := h (1 / 2) (by norm_num)
    rcases hs with hs1 | rfl
    · linarith [hs1.2]
    · linarith
  rw [kappaTop_eq_sdiff_singleton_of_not_isLeftDense hmax hnld]
  ext t; simp only [Set.mem_sdiff, SetLike.mem_coe, mem_rightScatteredEndpointExample,
    Set.mem_singleton_iff]
  constructor
  · rintro ⟨ht | rfl, hne⟩
    · exact ht
    · exact False.elim (hne rfl)
  · intro ht; exact ⟨Or.inl ht, by linarith [ht.2]⟩

/-- `rightScatteredEndpointExample.kappaTop2 = [0, 1]`. -/
theorem kappaTop2_rightScatteredEndpointExample :
    rightScatteredEndpointExample.kappaTop2 = Set.Icc (0 : ℝ) 1 := by
  have hne : rightScatteredEndpointExample.kappaTop.Nonempty := ⟨0, by simp⟩
  rw [kappaTop2_eq_kappa_kappaTop hne]
  have hmax : IsGreatest ((rightScatteredEndpointExample.kappa hne : TimeScale) : Set ℝ) 1 := by
    rw [coe_kappa, kappaTop_rightScatteredEndpointExample]
    exact ⟨⟨zero_le_one, le_rfl⟩, fun _ ht ↦ ht.2⟩
  have hld : (rightScatteredEndpointExample.kappa hne).IsLeftDense 1 := by
    rw [isLeftDense_iff_forall_exists]
    refine ⟨mem_kappa.mpr (by simp), fun ε hε ↦ ?_⟩
    let u := max (0 : ℝ) (1 - ε / 2)
    refine ⟨u, ?_, ?_, ?_⟩
    · rw [mem_kappa, kappaTop_rightScatteredEndpointExample]
      exact ⟨le_max_left _ _, max_le zero_le_one (by linarith)⟩
    · exact lt_of_lt_of_le (by linarith) (le_max_right _ _)
    · exact max_lt zero_lt_one (by linarith)
  rw [kappaTop_eq_self_of_isLeftDense_max hmax hld, coe_kappa,
    kappaTop_rightScatteredEndpointExample]

/-- Forward jump at `1` on `rightScatteredEndpointExample` is `2 ∉ kappaTop`. -/
@[simp]
theorem sigma_rightScatteredEndpointExample_one :
    rightScatteredEndpointExample.sigma 1 = 2 := by
  have hne : ∃ s ∈ rightScatteredEndpointExample, (1 : ℝ) < s :=
    ⟨2, Or.inr rfl, one_lt_two⟩
  rw [sigma_eq_sInf_of_exists hne]
  apply IsLeast.csInf_eq
  refine ⟨⟨Or.inr rfl, one_lt_two⟩, fun s ⟨hs, h1s⟩ ↦ ?_⟩
  rcases hs with hs1 | rfl
  · linarith [hs1.2]
  · rfl

/-- Sharpness of `σ(𝕋.kappaTop2) ⊆ 𝕋.kappaTop`: on `rightScatteredEndpointExample = [0, 1] ∪ {2}`,
the homogeneous IVP `-y^{ΔΔ}(t) = y(σ(t))` with `y(0) = 0`, `y^Δ(0) = 1` admits no solution. -/
theorem not_exists_isSecondOrderDynamicSol_rightScatteredEndpointExample :
    ¬ ∃ y : ℝ → ℂ,
      rightScatteredEndpointExample.IsSecondOrderDynamicSol 0 1 y ∧
      y 0 = 0 ∧ rightScatteredEndpointExample.vectorDeltaDeriv y 0 = 1 := by
  rintro ⟨y, hy, hy0, hy'0⟩
  let 𝕋 := rightScatteredEndpointExample
  rw [isSecondOrderDynamicSol_def] at hy
  have h01_sub : Set.Ico (0 : ℝ) 1 ⊆ 𝕋.kappaTop := by
    rw [kappaTop_rightScatteredEndpointExample]; exact Set.Ico_subset_Icc_self
  have hfw_Ico : ∀ t ∈ Set.Ico (0 : ℝ) 1, 𝕋.sigma t = t := fun t ht ↦ by
    have hrd : 𝕋.IsRightDense t := by
      rw [isRightDense_iff_forall_exists]
      refine ⟨Or.inl ⟨ht.1, ht.2.le⟩, fun ε hε ↦ ?_⟩
      refine ⟨min ((t + 1) / 2) (t + ε / 2), Or.inl ⟨?_, ?_⟩, ?_, ?_⟩
      · exact le_min (by linarith [ht.1]) (by linarith [ht.1])
      · exact (min_le_left _ _).trans (by linarith [ht.2])
      · exact lt_min (by linarith [ht.2]) (by linarith)
      · exact (min_le_right _ _).trans_lt (by linarith)
    exact hrd.sigma_eq
  have h_diff_sin : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun x : ℝ ↦ (Real.sin x : ℂ)) (Real.cos t : ℂ) (Set.Icc 0 1) t :=
    fun t _ ↦ (Real.hasDerivAt_sin t).ofReal_comp.hasDerivWithinAt
  have h_diff_cos : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun x : ℝ ↦ (Real.cos x : ℂ)) (-Real.sin t : ℂ) (Set.Icc 0 1) t :=
    fun t _ ↦ by simpa using (Real.hasDerivAt_cos t).ofReal_comp.hasDerivWithinAt
  have hne : 𝕋.kappaTop.Nonempty := by
    refine ⟨0, ?_⟩
    rw [kappaTop_rightScatteredEndpointExample]; exact ⟨le_rfl, zero_le_one⟩
  let 𝕋₁ := 𝕋.kappa hne
  have hT₁_eq : 𝕋₁ = TimeScale.icc (0 : ℝ) 1 zero_le_one := by
    apply SetLike.coe_injective
    rw [coe_kappa, kappaTop_rightScatteredEndpointExample, coe_icc]
  have hy_cont : ContinuousOn y (Set.Icc (0 : ℝ) 1) := by
    have hc :=
      continuousOn_of_vectorDeltaDifferentiable isCompact_rightScatteredEndpointExample hy.1
    exact hc.mono fun x hx ↦ Or.inl hx
  have hdv_cont : ContinuousOn (𝕋.vectorDeltaDeriv y) (Set.Icc (0 : ℝ) 1) := by
    have hK₁ : IsCompact (𝕋₁ : Set ℝ) := by
      rw [hT₁_eq, coe_icc]; exact CompactIccSpace.isCompact_Icc
    have hc := continuousOn_of_vectorDeltaDifferentiable hK₁ fun t ht2 ↦
      hy.2.1 hne t (by rwa [kappaTop2_eq_kappa_kappaTop hne])
    rwa [coe_kappa, kappaTop_rightScatteredEndpointExample] at hc
  have hy_sin_diff : ∀ t ∈ Set.Ico (0 : ℝ) 1,
      HasDerivWithinAt y (𝕋.vectorDeltaDeriv y t) (Set.Icc 0 1) t := fun t ht ↦ by
    have hd := (hy.1 t (h01_sub ht)).hasVectorDeltaDerivAt
    rw [hasVectorDeltaDerivAt_iff_hasDerivWithinAt (h01_sub ht) (hfw_Ico t ht)] at hd
    have hlt32 : t < (3 : ℝ) / 2 := by linarith [ht.2]
    exact hd.mono_of_mem_nhdsWithin (by
      rw [mem_nhdsWithin_iff_exists_mem_nhds_inter]
      exact ⟨Set.Iio (3 / 2), isOpen_Iio.mem_nhds hlt32, fun x ⟨_, hx2⟩ ↦ Or.inl hx2⟩)
  have hdv_diff : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivWithinAt (𝕋.vectorDeltaDeriv y) (𝕋₁.vectorDeltaDeriv (𝕋.vectorDeltaDeriv y) t)
        (Set.Icc 0 1) t := fun t ht ↦ by
    have ht2 : t ∈ 𝕋.kappaTop2 := by rwa [kappaTop2_rightScatteredEndpointExample]
    have hd1 : 𝕋₁.HasVectorDeltaDerivAt (𝕋.vectorDeltaDeriv y)
        (𝕋₁.vectorDeltaDeriv (𝕋.vectorDeltaDeriv y) t) t := (hy.2.1 hne t ht2).hasVectorDeltaDerivAt
    rw [hT₁_eq] at hd1 ⊢; exact (hasVectorDeltaDerivAt_icc_iff zero_lt_one ht).mp hd1
  have hw_deriv : ∀ t ∈ Set.Ico (0 : ℝ) 1,
      HasDerivWithinAt (fun x ↦ y x - (Real.sin x : ℂ))
        (𝕋.vectorDeltaDeriv y t - (Real.cos t : ℂ)) (Set.Icc 0 1) t := fun t ht ↦
    (hy_sin_diff t ht).sub (h_diff_sin t ⟨ht.1, ht.2.le⟩)
  have hdw_deriv : ∀ t ∈ Set.Ico (0 : ℝ) 1,
      HasDerivWithinAt (fun x ↦ 𝕋.vectorDeltaDeriv y x - (Real.cos x : ℂ))
        (-(y t - (Real.sin t : ℂ))) (Set.Icc 0 1) t := fun t ht ↦ by
    have heq := hy.2.2 t (by
      rw [kappaTop2_rightScatteredEndpointExample]; exact ⟨ht.1, ht.2.le⟩)
    simp only [Pi.zero_apply, add_zero] at heq
    have hdd : 𝕋₁.vectorDeltaDeriv (𝕋.vectorDeltaDeriv y) t = -y t := by
      have hdv := vectorDeltaDeriv2_eq_kappa_vectorDeltaDeriv hne y t
      change 𝕋.vectorDeltaDeriv2 y t = 𝕋₁.vectorDeltaDeriv (𝕋.vectorDeltaDeriv y) t at hdv
      rw [← hdv, hfw_Ico t ht] at *; exact eq_of_sub_eq_zero (by linear_combination -heq)
    have hd := (hdv_diff t ⟨ht.1, ht.2.le⟩).sub (h_diff_cos t ⟨ht.1, ht.2.le⟩)
    rw [hdd] at hd; convert hd using 1; ring
  have henergy : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      y t = (Real.sin t : ℂ) ∧ 𝕋.vectorDeltaDeriv y t = (Real.cos t : ℂ) := by
    let w₁ : ℝ → ℂ := fun t ↦ y t - (Real.sin t : ℂ)
    let w₂ : ℝ → ℂ := fun t ↦ 𝕋.vectorDeltaDeriv y t - (Real.cos t : ℂ)
    let E : ℝ → ℝ := fun t ↦ Complex.normSq (w₁ t) + Complex.normSq (w₂ t)
    have hE_cont : ContinuousOn E (Set.Icc 0 1) := by
      have hw₁c : ContinuousOn w₁ (Set.Icc 0 1) :=
        hy_cont.sub (Complex.continuous_ofReal.comp_continuousOn Real.continuous_sin.continuousOn)
      have hw₂c : ContinuousOn w₂ (Set.Icc 0 1) :=
        hdv_cont.sub (Complex.continuous_ofReal.comp_continuousOn Real.continuous_cos.continuousOn)
      exact (Complex.continuous_normSq.comp_continuousOn hw₁c).add
        (Complex.continuous_normSq.comp_continuousOn hw₂c)
    have hE_deriv : ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt E 0 t := fun t ht ↦ by
      have hw₁d : HasDerivAt w₁ (w₂ t) t :=
        (hw_deriv t ⟨ht.1.le, ht.2⟩).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
      have hw₂d : HasDerivAt w₂ (-w₁ t) t :=
        (hdw_deriv t ⟨ht.1.le, ht.2⟩).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
      have hc : ∀ (f : ℝ → ℂ) (f' : ℂ), HasDerivAt f f' t →
          HasDerivAt (fun x ↦ Complex.normSq (f x))
            (2 * ((f t).re * f'.re + (f t).im * f'.im)) t := fun f f' hf ↦ by
        have hre : HasDerivAt (fun x ↦ (f x).re) f'.re t :=
          Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hf
        have him : HasDerivAt (fun x ↦ (f x).im) f'.im t :=
          Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hf
        have hsq := (hre.mul hre).add (him.mul him)
        convert hsq using 1
        · funext x; simp [Complex.normSq_apply]
        · ring
      convert (hc w₁ (w₂ t) hw₁d).add (hc w₂ (-w₁ t) hw₂d) using 1
      simp only [Complex.neg_re, Complex.neg_im]; ring
    have hE_const : ∀ t ∈ Set.Icc (0 : ℝ) 1, E t = E 0 := fun t ht ↦ by
      rcases ht.1.eq_or_lt with rfl | h0t
      · rfl
      · have hconst_open : ∀ x ∈ Set.Ioo (0 : ℝ) t, E x = E (t / 2) := fun x hx ↦
          isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
            (fun z hz ↦
              (hE_deriv z ⟨hz.1, hz.2.trans_le ht.2⟩).differentiableAt.differentiableWithinAt)
            (fun z hz ↦ (hE_deriv z ⟨hz.1, hz.2.trans_le ht.2⟩).deriv)
            hx ⟨by linarith, by linarith⟩
        have hlim0 : Filter.Tendsto E (𝓝[Set.Ioo 0 t] 0) (𝓝 (E (t / 2))) :=
          tendsto_const_nhds.congr' (by
            filter_upwards [self_mem_nhdsWithin] with x hx
            exact (hconst_open x hx).symm)
        have hc0 : Filter.Tendsto E (𝓝[Set.Ioo 0 t] 0) (𝓝 (E 0)) :=
          (hE_cont 0 ⟨le_rfl, zero_le_one⟩).mono_left
            (nhdsWithin_mono 0 (Set.Ioo_subset_Icc_self.trans (Set.Icc_subset_Icc le_rfl ht.2)))
        have hlimt : Filter.Tendsto E (𝓝[Set.Ioo 0 t] t) (𝓝 (E (t / 2))) :=
          tendsto_const_nhds.congr' (by
            filter_upwards [self_mem_nhdsWithin] with x hx
            exact (hconst_open x hx).symm)
        have hct : Filter.Tendsto E (𝓝[Set.Ioo 0 t] t) (𝓝 (E t)) :=
          (hE_cont t ht).mono_left
            (nhdsWithin_mono t (Set.Ioo_subset_Icc_self.trans (Set.Icc_subset_Icc le_rfl ht.2)))
        have hne0 : (𝓝[Set.Ioo 0 t] 0).NeBot := by
          rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioo h0t.ne]; exact ⟨le_rfl, h0t.le⟩
        have hnet : (𝓝[Set.Ioo 0 t] t).NeBot := by
          rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioo h0t.ne]; exact ⟨h0t.le, le_rfl⟩
        exact (tendsto_nhds_unique hct hlimt).trans (tendsto_nhds_unique hlim0 hc0)
    have hE0 : E 0 = 0 := by
      have hy'0' : 𝕋.vectorDeltaDeriv y 0 = 1 := hy'0
      simp [E, w₁, w₂, hy0, hy'0']
    intro t ht
    have hEt : Complex.normSq (w₁ t) + Complex.normSq (w₂ t) = 0 := by
      simpa [E, hE0] using hE_const t ht
    have h1 : Complex.normSq (w₁ t) = 0 :=
      le_antisymm (by linarith [Complex.normSq_nonneg (w₂ t)]) (Complex.normSq_nonneg _)
    have h2 : Complex.normSq (w₂ t) = 0 :=
      le_antisymm (by linarith [Complex.normSq_nonneg (w₁ t)]) (Complex.normSq_nonneg _)
    exact ⟨sub_eq_zero.mp (Complex.normSq_eq_zero.mp h1),
      sub_eq_zero.mp (Complex.normSq_eq_zero.mp h2)⟩
  obtain ⟨hy1, hy'1⟩ := henergy 1 ⟨zero_le_one, le_rfl⟩
  have h1_K : (1 : ℝ) ∈ 𝕋.kappaTop := by
    rw [kappaTop_rightScatteredEndpointExample]; exact ⟨zero_le_one, le_rfl⟩
  have h1_K2 : (1 : ℝ) ∈ 𝕋.kappaTop2 := by
    rw [kappaTop2_rightScatteredEndpointExample]; exact ⟨zero_le_one, le_rfl⟩
  have hjump := (hy.1 1 h1_K).hasVectorDeltaDerivAt.sigma_eq
  rw [sigma_rightScatteredEndpointExample_one, mu_def, sigma_rightScatteredEndpointExample_one,
    (hy.1 1 h1_K).hasVectorDeltaDerivAt.vectorDeltaDeriv_eq.symm, hy1, hy'1, Complex.real_smul,
    show ((2 - 1 : ℝ) : ℂ) = 1 by norm_num, one_mul] at hjump
  have hy2 : y 2 = (Real.sin 1 : ℂ) + (Real.cos 1 : ℂ) := hjump
  have heq1 := hy.2.2 1 h1_K2
  simp only [Pi.zero_apply, add_zero, sigma_rightScatteredEndpointExample_one, hy2] at heq1
  have hdd1 : 𝕋.vectorDeltaDeriv2 y 1 = -(Real.sin 1 : ℂ) := by
    have hdv := vectorDeltaDeriv2_eq_kappa_vectorDeltaDeriv hne y 1
    change 𝕋.vectorDeltaDeriv2 y 1 = 𝕋₁.vectorDeltaDeriv (𝕋.vectorDeltaDeriv y) 1 at hdv
    have h_deriv_1 : 𝕋₁.vectorDeltaDeriv (𝕋.vectorDeltaDeriv y) 1 = (-Real.sin 1 : ℂ) := by
      have hd_y := hdv_diff 1 ⟨zero_le_one, le_rfl⟩
      have hd_sin : HasDerivWithinAt (fun x : ℝ ↦ (Real.cos x : ℂ)) (-Real.sin 1 : ℂ)
          (Set.Icc 0 1) 1 := h_diff_cos 1 ⟨zero_le_one, le_rfl⟩
      have h_eq_cos : (𝕋.vectorDeltaDeriv y) =ᶠ[𝓝[Set.Icc 0 1] 1]
          fun x ↦ (Real.cos x : ℂ) := by
        rw [Filter.EventuallyEq, Filter.eventually_iff_exists_mem]
        exact ⟨Set.Icc 0 1, self_mem_nhdsWithin, fun x hx ↦ (henergy x hx).2⟩
      have hd_eq := hd_y.congr_of_eventuallyEq h_eq_cos.symm
        (henergy 1 ⟨zero_le_one, le_rfl⟩).2.symm
      have hud : UniqueDiffWithinAt ℝ (Set.Icc (0 : ℝ) 1) 1 :=
        uniqueDiffOn_Icc zero_lt_one 1 ⟨zero_le_one, le_rfl⟩
      exact (hd_eq.derivWithin hud).symm.trans (hd_sin.derivWithin hud)
    exact hdv.trans h_deriv_1
  rw [hdd1] at heq1
  have hcos_zero : Real.cos 1 = 0 := by
    have hre := congrArg Complex.re heq1
    simp only [Complex.ofReal_re, neg_neg, one_mul, Complex.add_re] at hre
    linarith
  have hcos_pos : 0 < Real.cos 1 :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_gt_three]⟩
  linarith

end GlobalExistence

end TimeScale
