module

public import PaperLib.Analysis.CompressibleNavierStokes.BreschDesjardins

import PaperLib.Analysis.PDE.CompressibleNavierStokes.HigherBounds
import PaperLib.Analysis.CompressibleNavierStokes.SlabPropagation
import PaperLib.Analysis.CompressibleNavierStokes.SlabTools
import PaperLib.Analysis.CompressibleNavierStokes.SmoothSlab
import PaperLib.Analysis.CompressibleNavierStokes.VolumeBounds
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Global Smooth Regularity Proof for Unit-Viscosity 1D Compressible Navier–Stokes

This module proves `CompressibleNavierStokes.kangVasseur_lagrangian_globalRegularity_one_proof`,
establishing `LagrangianNSGlobalRegularityAt γ α 1` for all `γ > 1` and `0 < α ≤ γ`.

Combining the uniform-in-horizon local-Cauchy bounds (`uniform_local_cauchy_bounds`) with the
uniform-step local smooth well-posedness theorem (`exists_smooth_slab_solution`) and smooth slab
gluing (`glue_smooth_slab_solutions`), we extend smooth slab solutions inductively to arbitrary
integer horizons `[0, n + 1]` while preserving exact agreement on every earlier slab `[0, n]`.
Diagonal gluing yields a global smooth positive solution `(v, u)` on `closedUpperHalfPlane`
satisfying all regularity, PDE, half-line $L^2$, and all-order Sobolev requirements of
`IsGlobalSmoothLagrangianNSSolution`.

## Main declarations

- `CompressibleNavierStokes.kangVasseur_lagrangian_globalRegularity_one_proof`: unconditional
  proof under standard Lean axioms of global smooth positive regularity
  `LagrangianNSGlobalRegularityAt γ α 1` for all `γ > 1` and `0 < α ≤ γ`.
-/

public section

noncomputable section

namespace CompressibleNavierStokes

open Set Filter Topology MeasureTheory
open scoped ContDiff ENNReal

section KangVasseurGlobalProof

/-- Helper: converts an $L^2(\mathbb{R})$ integral bound `∫ f^2 ≤ K` into an `eLpNorm` bound
`eLpNorm f 2 volume ≤ ENNReal.ofReal (Real.sqrt K)`. -/
private theorem eLpNorm_two_le_ofReal_sqrt_of_integral_sq_le {f : ℝ → ℝ} {K : ℝ}
    (hf : MemLp f 2 volume) (hint : (∫ x : ℝ, f x ^ 2) ≤ K) :
    eLpNorm f 2 volume ≤ ENNReal.ofReal (Real.sqrt K) := by
  have h2ne0 : (2 : ℝ≥0∞) ≠ 0 := by norm_num
  have h2neTop : (2 : ℝ≥0∞) ≠ ⊤ := by norm_num
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal h2ne0 h2neTop hf.aestronglyMeasurable]
  simp only [ENNReal.toReal_ofNat]
  have hfn : (fun x ↦ ‖f x‖ₑ ^ (2 : ℝ)) = fun x ↦ ENNReal.ofReal (f x ^ 2) := by
    ext x
    rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by norm_num),
      Real.rpow_two, sq_abs]
  rw [hfn, ← ofReal_integral_eq_lintegral_ofReal hf.integrable_sq
    (ae_of_all _ fun _ ↦ sq_nonneg _)]
  have hnn : 0 ≤ ∫ x : ℝ, f x ^ 2 := integral_nonneg fun _ ↦ sq_nonneg _
  rw [ENNReal.ofReal_rpow_of_nonneg hnn (by norm_num), ← Real.sqrt_eq_rpow]
  exact ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt hint)

/-- Helper: half-line `eLpNorm` bounds for `f - a_minus` on `(-∞, 0]` and `f - a_plus` on `[0, ∞)`
from an $L^2(\mathbb{R})$ bound against `transitionProfile a_minus a_plus`. -/
private theorem eLpNorm_halfLine_le_of_sub_transitionProfile {a_minus a_plus K : ℝ}
    {f : ℝ → ℝ}
    (hf : MemLp (fun x ↦ f x - transitionProfile a_minus a_plus x) 2 volume)
    (hint : (∫ x : ℝ, (f x - transitionProfile a_minus a_plus x) ^ 2) ≤ K) :
    let Cl := (eLpNorm (fun x ↦ transitionProfile a_minus a_plus x - a_minus) 2
      (volume.restrict (Iic 0))).toReal
    let Cr := (eLpNorm (fun x ↦ transitionProfile a_minus a_plus x - a_plus) 2
      (volume.restrict (Ici 0))).toReal
    eLpNorm (fun x ↦ f x - a_minus) 2 (volume.restrict (Iic 0)) ≤
      ENNReal.ofReal (Real.sqrt K + Cl) ∧
    eLpNorm (fun x ↦ f x - a_plus) 2 (volume.restrict (Ici 0)) ≤
      ENNReal.ofReal (Real.sqrt K + Cr) := by
  intro Cl Cr
  have ht := matchesHalfLineLp_two_transitionProfile a_minus a_plus
  have hf_norm : eLpNorm (fun x ↦ f x - transitionProfile a_minus a_plus x) 2 volume ≤
      ENNReal.ofReal (Real.sqrt K) :=
    eLpNorm_two_le_ofReal_sqrt_of_integral_sq_le hf hint
  constructor
  · have heq : (fun x ↦ f x - a_minus) =
        (fun x ↦ f x - transitionProfile a_minus a_plus x) +
        (fun x ↦ transitionProfile a_minus a_plus x - a_minus) := by
      ext x; simp only [Pi.add_apply]; ring
    rw [heq]
    have htri := eLpNorm_add_le (f := fun x ↦ f x - transitionProfile a_minus a_plus x)
      (g := fun x ↦ transitionProfile a_minus a_plus x - a_minus)
      (μ := volume.restrict (Iic 0)) one_le_two
    have h1 : eLpNorm (fun x ↦ f x - transitionProfile a_minus a_plus x) 2
        (volume.restrict (Iic 0)) ≤ ENNReal.ofReal (Real.sqrt K) :=
      (eLpNorm_mono_measure _ Measure.restrict_le_self).trans hf_norm
    have h2 : eLpNorm (fun x ↦ transitionProfile a_minus a_plus x - a_minus) 2
        (volume.restrict (Iic 0)) = ENNReal.ofReal Cl :=
      (ENNReal.ofReal_toReal ht.memLp_left.eLpNorm_ne_top).symm
    refine htri.trans ?_
    rw [h2, ENNReal.ofReal_add (Real.sqrt_nonneg _) ENNReal.toReal_nonneg]
    exact add_le_add_left h1 _
  · have heq : (fun x ↦ f x - a_plus) =
        (fun x ↦ f x - transitionProfile a_minus a_plus x) +
        (fun x ↦ transitionProfile a_minus a_plus x - a_plus) := by
      ext x; simp only [Pi.add_apply]; ring
    rw [heq]
    have htri := eLpNorm_add_le (f := fun x ↦ f x - transitionProfile a_minus a_plus x)
      (g := fun x ↦ transitionProfile a_minus a_plus x - a_plus)
      (μ := volume.restrict (Ici 0)) one_le_two
    have h1 : eLpNorm (fun x ↦ f x - transitionProfile a_minus a_plus x) 2
        (volume.restrict (Ici 0)) ≤ ENNReal.ofReal (Real.sqrt K) :=
      (eLpNorm_mono_measure _ Measure.restrict_le_self).trans hf_norm
    have h2 : eLpNorm (fun x ↦ transitionProfile a_minus a_plus x - a_plus) 2
        (volume.restrict (Ici 0)) = ENNReal.ofReal Cr :=
      (ENNReal.ofReal_toReal ht.memLp_right.eLpNorm_ne_top).symm
    refine htri.trans ?_
    rw [h2, ENNReal.ofReal_add (Real.sqrt_nonneg _) ENNReal.toReal_nonneg]
    exact add_le_add_left h1 _

/-- Helper: extracts all-order pointwise bounds on `(v₀, u₀)` from admissible initial data. -/
private theorem init_all_order_bounds {v_minus u_minus v_plus u_plus : ℝ} {v₀ u₀ : ℝ → ℝ}
    (hinit : IsAdmissibleLagrangianNSInitialData v_minus u_minus v_plus u_plus v₀ u₀) :
    ∃ c₀ > 0, ∃ C₀ > 0, ∃ M_v0 ≥ 0, ∃ M_u0 ≥ 0,
      c₀ ≤ C₀ ∧
      (∀ x, c₀ ≤ v₀ x ∧ v₀ x ≤ C₀) ∧
      (∀ i ≤ 2, ∀ x, |iteratedDeriv i v₀ x| ≤ M_v0) ∧
      (∀ i ≤ 3, ∀ x, |iteratedDeriv i u₀ x| ≤ M_u0) ∧
      (∀ k : ℕ, ∃ M ≥ 0, ∀ x, |iteratedDeriv k v₀ x| ≤ M ∧ |iteratedDeriv k u₀ x| ≤ M) := by
  have ⟨hderiv_bd, ⟨Mu0, hMu0_nn, hu0_bd⟩⟩ := exists_bounds_of_admissible_init hinit
  rcases hinit with ⟨_, _, _, _, ⟨c₀, hc₀, C₀, hC₀, hv₀_bd⟩, _, _, _⟩
  have hcC : c₀ ≤ C₀ := (hv₀_bd 0).1.trans (hv₀_bd 0).2
  have hall : ∀ k : ℕ, ∃ M ≥ 0, ∀ x,
      |iteratedDeriv k v₀ x| ≤ M ∧ |iteratedDeriv k u₀ x| ≤ M := fun k ↦ by
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · refine ⟨max C₀ Mu0, le_trans hC₀.le (le_max_left _ _), fun x ↦ ?_⟩
      simp only [iteratedDeriv_zero]
      rw [abs_of_pos (hc₀.trans_le (hv₀_bd x).1)]
      exact ⟨(hv₀_bd x).2.trans (le_max_left _ _), (hu0_bd x).trans (le_max_right _ _)⟩
    · exact hderiv_bd k hk
  choose M_k hMk_nn hMk_bd using hall
  let M_sup : ℝ := ∑ i ∈ Finset.range 4, M_k i
  have hMsup_nn : 0 ≤ M_sup := Finset.sum_nonneg fun i _ ↦ hMk_nn i
  refine ⟨c₀, hc₀, C₀, hC₀, M_sup, hMsup_nn, M_sup, hMsup_nn, hcC, hv₀_bd,
    fun i hi x ↦ (hMk_bd i x).1.trans
      (Finset.single_le_sum (f := M_k) (fun j _ ↦ hMk_nn j) (Finset.mem_range.2 (by omega))),
    fun i hi x ↦ (hMk_bd i x).2.trans
      (Finset.single_le_sum (f := M_k) (fun j _ ↦ hMk_nn j) (Finset.mem_range.2 (by omega))),
    fun k ↦ ⟨M_k k, hMk_nn k, hMk_bd k⟩⟩

/-- Core slab-extension step: given `0 < T_a ≤ T_target` and a smooth slab solution `(v_a, u_a)`
on `[0, T_a]` matching admissible initial data `(v₀, u₀)` at `t = 0`, extends `(v_a, u_a)` to a
smooth slab solution `(v, u)` on `[0, T_target]` agreeing identically with `(v_a, u_a)` for all
`p.1 ≤ T_a`. -/
private theorem extend_smooth_slab_to_target
    {γ α v_minus u_minus v_plus u_plus T_target : ℝ}
    (hγ : 1 < γ) (hα : 0 < α) (hαγ : α ≤ γ) (hT : 0 < T_target)
    {v₀ u₀ : ℝ → ℝ}
    (hinit : IsAdmissibleLagrangianNSInitialData v_minus u_minus v_plus u_plus v₀ u₀)
    {T_a : ℝ} (hTa_pos : 0 < T_a) (hTa_le : T_a ≤ T_target)
    {v_a u_a : ℝ × ℝ → ℝ}
    (hsol_a : IsSmoothSlabSolution γ α 0 T_a v_a u_a)
    (hv_a0 : ∀ x, v_a (0, x) = v₀ x) (hu_a0 : ∀ x, u_a (0, x) = u₀ x) :
    ∃ v u : ℝ × ℝ → ℝ,
      IsSmoothSlabSolution γ α 0 T_target v u ∧
      (∀ p : ℝ × ℝ, p.1 ≤ T_a → v p = v_a p ∧ u p = u_a p) := by
  have hγ_pos : 0 < γ := zero_lt_one.trans hγ
  obtain ⟨c_T, hcT_pos, C_T, _, M_v, hMv_nn, M_u, hMu_nn, hcC_T, hunif⟩ :=
    PaperLib.CompressibleNavierStokes.uniform_local_cauchy_bounds hγ hα hαγ hT hinit
  obtain ⟨δ, hδ_pos, _, hloc⟩ :=
    exists_smooth_slab_solution hγ_pos hα hcT_pos hcC_T hMv_nn hMu_nn
  have hstep : ∀ (m : ℕ) {t_a : ℝ} {va ua : ℝ × ℝ → ℝ},
      0 < t_a → t_a ≤ T_target → T_target - t_a ≤ (m : ℝ) * δ →
      IsSmoothSlabSolution γ α 0 t_a va ua →
      (∀ x, va (0, x) = v₀ x) → (∀ x, ua (0, x) = u₀ x) →
      ∃ v u : ℝ × ℝ → ℝ,
        IsSmoothSlabSolution γ α 0 T_target v u ∧
        (∀ p : ℝ × ℝ, p.1 ≤ t_a → v p = va p ∧ u p = ua p) := by
    intro m
    induction m with
    | zero =>
      intro t_a va ua _ hle hgap hsol _ _
      simp only [Nat.cast_zero, zero_mul] at hgap
      have heq : t_a = T_target := le_antisymm hle (by linarith)
      subst heq
      exact ⟨va, ua, hsol, fun _ _ ↦ ⟨rfl, rfl⟩⟩
    | succ m ih =>
      intro t_a va ua hta_pos hta_le hgap hsol hva0 hua0
      by_cases hdone : T_target ≤ t_a
      · have heq : t_a = T_target := le_antisymm hta_le hdone
        subst heq
        exact ⟨va, ua, hsol, fun _ _ ↦ ⟨rfl, rfl⟩⟩
      · have hta_lt : t_a < T_target := lt_of_not_ge hdone
        let t_b : ℝ := min (t_a + δ) T_target
        have htb_gt : t_a < t_b := lt_min (by linarith) hta_lt
        have htb_pos : 0 < t_b := hta_pos.trans htb_gt
        have htb_le : t_b ≤ T_target := min_le_right _ _
        have htb_step : t_b - t_a ≤ δ := by linarith [min_le_left (t_a + δ) T_target]
        have htb_gap : T_target - t_b ≤ (m : ℝ) * δ := by
          by_cases hmin : t_a + δ ≤ T_target
          · have htb_eq : t_b = t_a + δ := min_eq_left hmin
            rw [htb_eq]; push_cast at hgap; linarith
          · have htb_eq : t_b = T_target := min_eq_right (le_of_not_ge hmin)
            rw [htb_eq, sub_self]; positivity
        have hmem_ta : t_a ∈ Icc 0 t_a := right_mem_Icc.2 hta_pos.le
        have hbd := hunif hta_pos hta_le hsol hva0 hua0 t_a hmem_ta
        have hv_sl : ContDiff ℝ ∞ (fun x ↦ va (t_a, x)) :=
          contDiff_snd_slice_slab hsol.1 hmem_ta
        have hu_sl : ContDiff ℝ ∞ (fun x ↦ ua (t_a, x)) :=
          contDiff_snd_slice_slab hsol.2.1 hmem_ta
        have hall_ta : ∀ k : ℕ, ∃ M ≥ 0, ∀ x,
            |iteratedDeriv k (fun y ↦ va (t_a, y)) x| ≤ M ∧
            |iteratedDeriv k (fun y ↦ ua (t_a, y)) x| ≤ M := fun k ↦ by
          obtain ⟨M, hM_nn, hM_bd⟩ := hsol.2.2.2.1 k
          exact ⟨M, hM_nn, hM_bd t_a hmem_ta⟩
        obtain ⟨vs, us, hsol_s, hvs_eq, hus_eq, _⟩ :=
          hloc t_a (fun x ↦ va (t_a, x)) (fun x ↦ ua (t_a, x))
            hv_sl hu_sl hbd.1 hbd.2.1 hbd.2.2 hall_ta htb_gt htb_step
        let vb : ℝ × ℝ → ℝ := fun p ↦ if p.1 ≤ t_a then va p else vs p
        let ub : ℝ × ℝ → ℝ := fun p ↦ if p.1 ≤ t_a then ua p else us p
        have hsol_b : IsSmoothSlabSolution γ α 0 t_b vb ub :=
          glue_smooth_slab_solutions hta_pos htb_gt hsol hsol_s
            (fun x ↦ (hvs_eq x).symm) (fun x ↦ (hus_eq x).symm)
        have hvb0 : ∀ x, vb (0, x) = v₀ x := fun x ↦ by
          simp only [vb, hta_pos.le, ↓reduceIte, hva0 x]
        have hub0 : ∀ x, ub (0, x) = u₀ x := fun x ↦ by
          simp only [ub, hta_pos.le, ↓reduceIte, hua0 x]
        obtain ⟨v, u, hsol_f, hagree⟩ := ih htb_pos htb_le htb_gap hsol_b hvb0 hub0
        refine ⟨v, u, hsol_f, fun p hp ↦ ?_⟩
        have h1 := hagree p (hp.trans htb_gt.le)
        simpa only [vb, ub, hp, ↓reduceIte] using h1
  let m : ℕ := ⌈(T_target - T_a) / δ⌉₊
  have hgap : T_target - T_a ≤ (m : ℝ) * δ := by
    have hceil : (T_target - T_a) / δ ≤ (m : ℝ) := Nat.le_ceil _
    rwa [div_le_iff₀ hδ_pos] at hceil
  exact hstep m hTa_pos hTa_le hgap hsol_a hv_a0 hu_a0

/-- Constructs a smooth slab solution on `[0, 1]` matching admissible initial data `(v₀, u₀)` at
`t = 0`. -/
private theorem exists_smooth_slab_on_unit
    {γ α v_minus u_minus v_plus u_plus : ℝ}
    (hγ : 1 < γ) (hα : 0 < α) (hαγ : α ≤ γ)
    {v₀ u₀ : ℝ → ℝ}
    (hinit : IsAdmissibleLagrangianNSInitialData v_minus u_minus v_plus u_plus v₀ u₀) :
    ∃ v u : ℝ × ℝ → ℝ,
      IsSmoothSlabSolution γ α 0 1 v u ∧
      (∀ x, v (0, x) = v₀ x) ∧
      (∀ x, u (0, x) = u₀ x) := by
  have hγ_pos : 0 < γ := zero_lt_one.trans hγ
  obtain ⟨c₀, hc₀, C₀, _, M_v0, hMv0_nn, M_u0, hMu0_nn, hcC₀, hv₀_bd, hv₀_M, hu₀_M, hall₀⟩ :=
    init_all_order_bounds hinit
  obtain ⟨δ, hδ_pos, _, hloc⟩ :=
    exists_smooth_slab_solution hγ_pos hα hc₀ hcC₀ hMv0_nn hMu0_nn
  let T_a : ℝ := min δ 1
  have hTa_pos : 0 < T_a := lt_min hδ_pos zero_lt_one
  have hTa_le1 : T_a ≤ 1 := min_le_right δ 1
  have hTa_leδ : T_a - 0 ≤ δ := by simpa only [sub_zero] using min_le_left δ 1
  obtain ⟨v_a, u_a, hsol_a, hv_a0, hu_a0, _⟩ :=
    hloc 0 v₀ u₀ hinit.2.2.1 hinit.2.2.2.1 hv₀_bd hv₀_M hu₀_M hall₀ hTa_pos hTa_leδ
  obtain ⟨v, u, hsol, hagree⟩ := extend_smooth_slab_to_target hγ hα hαγ zero_lt_one hinit
    hTa_pos hTa_le1 hsol_a hv_a0 hu_a0
  refine ⟨v, u, hsol, fun x ↦ ?_, fun x ↦ ?_⟩
  · rw [(hagree (0, x) hTa_pos.le).1, hv_a0 x]
  · rw [(hagree (0, x) hTa_pos.le).2, hu_a0 x]

/-- Bundled smooth slab solution on `[0, n + 1]` matching `(v₀, u₀)` at `t = 0`. -/
private abbrev UnitHorizonSlab (γ α : ℝ) (v₀ u₀ : ℝ → ℝ) (n : ℕ) :=
  { p : (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ) //
    IsSmoothSlabSolution γ α 0 ((n : ℝ) + 1) p.1 p.2 ∧
    (∀ x, p.1 (0, x) = v₀ x) ∧
    (∀ x, p.2 (0, x) = u₀ x) }

/-- **Main proof of `kangVasseur_lagrangian_globalRegularity_one`**: for all `γ > 1` and
`0 < α ≤ γ`, every admissible initial data pair `(v₀, u₀)` admits a global smooth positive
solution `(v, u)` of the unit-viscosity 1D Lagrangian compressible Navier–Stokes system on
`closedUpperHalfPlane`. -/
theorem kangVasseur_lagrangian_globalRegularity_one_proof {γ α : ℝ}
    (hγ : 1 < γ) (hα : 0 < α) (hαγ : α ≤ γ) :
    LagrangianNSGlobalRegularityAt γ α 1 := by
  have hγ_pos : 0 < γ := zero_lt_one.trans hγ
  intro v_minus u_minus v_plus u_plus v₀ u₀ hinit
  have hbase_ex := exists_smooth_slab_on_unit hγ hα hαγ hinit
  have hstep_ex : ∀ (n : ℕ) (s : UnitHorizonSlab γ α v₀ u₀ n),
      ∃ s' : UnitHorizonSlab γ α v₀ u₀ (n + 1),
        ∀ p : ℝ × ℝ, p.1 ≤ (n : ℝ) + 1 →
          s'.1.1 p = s.1.1 p ∧ s'.1.2 p = s.1.2 p := by
    intro n s
    have hTn_pos : 0 < (n : ℝ) + 1 := by positivity
    have hTn1_pos : 0 < ((n + 1 : ℕ) : ℝ) + 1 := by positivity
    have hTn_le : (n : ℝ) + 1 ≤ ((n + 1 : ℕ) : ℝ) + 1 := by push_cast; linarith
    obtain ⟨v', u', hsol', hagree⟩ := extend_smooth_slab_to_target hγ hα hαγ hTn1_pos hinit
      hTn_pos hTn_le s.2.1 s.2.2.1 s.2.2.2
    refine ⟨⟨(v', u'), hsol', fun x ↦ ?_, fun x ↦ ?_⟩, hagree⟩
    · dsimp only; rw [(hagree (0, x) hTn_pos.le).1, s.2.2.1 x]
    · dsimp only; rw [(hagree (0, x) hTn_pos.le).2, s.2.2.2 x]
  let seq : (n : ℕ) → UnitHorizonSlab γ α v₀ u₀ n := fun n ↦
    Nat.rec
      (⟨(Classical.choose hbase_ex, Classical.choose (Classical.choose_spec hbase_ex)), by
        have h := Classical.choose_spec (Classical.choose_spec hbase_ex)
        simpa only [Nat.cast_zero, zero_add] using h⟩)
      (fun k sk ↦ Classical.choose (hstep_ex k sk))
      n
  have hseq_succ : ∀ (k : ℕ) (p : ℝ × ℝ), p.1 ≤ (k : ℝ) + 1 →
      (seq (k + 1)).1.1 p = (seq k).1.1 p ∧ (seq (k + 1)).1.2 p = (seq k).1.2 p :=
    fun k p hp ↦ Classical.choose_spec (hstep_ex k (seq k)) p hp
  have hseq_add : ∀ (n d : ℕ) (p : ℝ × ℝ), p.1 ≤ (n : ℝ) + 1 →
      (seq (n + d)).1.1 p = (seq n).1.1 p ∧ (seq (n + d)).1.2 p = (seq n).1.2 p := by
    intro n d
    induction d with
    | zero => intro p _; exact ⟨rfl, rfl⟩
    | succ d ih =>
      intro p hp
      have hp_nd : p.1 ≤ ((n + d : ℕ) : ℝ) + 1 := by
        have hle : (n : ℝ) ≤ ((n + d : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_right n d
        linarith
      have h1 := hseq_succ (n + d) p hp_nd
      have h2 := ih p hp
      exact ⟨h1.1.trans h2.1, h1.2.trans h2.2⟩
  have hseq_mono : ∀ {n m : ℕ}, n ≤ m → ∀ p : ℝ × ℝ, p.1 ≤ (n : ℝ) + 1 →
      (seq m).1.1 p = (seq n).1.1 p ∧ (seq m).1.2 p = (seq n).1.2 p := by
    intro n m hnm p hp
    have h := hseq_add n (m - n) p hp
    rwa [Nat.add_sub_of_le hnm] at h
  let v : ℝ × ℝ → ℝ := fun p ↦ (seq ⌈p.1⌉₊).1.1 p
  let u : ℝ × ℝ → ℝ := fun p ↦ (seq ⌈p.1⌉₊).1.2 p
  have hglobal_eq : ∀ (N : ℕ) (p : ℝ × ℝ), p.1 ≤ (N : ℝ) + 1 →
      v p = (seq N).1.1 p ∧ u p = (seq N).1.2 p := by
    intro N p hp
    have hp_ceil : p.1 ≤ (⌈p.1⌉₊ : ℝ) + 1 := by linarith [Nat.le_ceil p.1]
    have h1 := hseq_mono (le_max_left ⌈p.1⌉₊ N) p hp_ceil
    have h2 := hseq_mono (le_max_right ⌈p.1⌉₊ N) p hp
    exact ⟨h1.1.symm.trans h2.1, h1.2.symm.trans h2.2⟩
  have hslice_eq : ∀ (N : ℕ) {t : ℝ}, t ≤ (N : ℝ) + 1 →
      (fun y ↦ v (t, y)) = (fun y ↦ (seq N).1.1 (t, y)) ∧
      (fun y ↦ u (t, y)) = (fun y ↦ (seq N).1.2 (t, y)) := by
    intro N t ht
    exact ⟨funext fun y ↦ (hglobal_eq N (t, y) ht).1,
      funext fun y ↦ (hglobal_eq N (t, y) ht).2⟩
  have hcd_closed : ContDiffOn ℝ ∞ v closedUpperHalfPlane ∧
      ContDiffOn ℝ ∞ u closedUpperHalfPlane := by
    have hbuild : ∀ (isV : Bool),
        ContDiffOn ℝ ∞ (if isV then v else u) closedUpperHalfPlane := by
      intro isV p hp
      let N : ℕ := ⌈p.1⌉₊ + 1
      have hp_lt : p.1 < (N : ℝ) + 1 := by
        dsimp only [N]; push_cast; linarith [Nat.le_ceil p.1]
      let U : Set (ℝ × ℝ) := {q : ℝ × ℝ | q.1 < (N : ℝ) + 1}
      have hU_open : IsOpen U := isOpen_lt continuous_fst continuous_const
      have hp_U : p ∈ U := hp_lt
      have hsub : closedUpperHalfPlane ∩ U ⊆ Icc 0 ((N : ℝ) + 1) ×ˢ (univ : Set ℝ) := by
        intro q ⟨hqC, hqU⟩
        exact ⟨⟨hqC, le_of_lt hqU⟩, mem_univ _⟩
      have hmem_nhds : closedUpperHalfPlane ∩ U ∈ 𝓝[closedUpperHalfPlane] p :=
        inter_mem_nhdsWithin closedUpperHalfPlane (hU_open.mem_nhds hp_U)
      have hcd_N : ContDiffOn ℝ ∞ (if isV then (seq N).1.1 else (seq N).1.2)
          (Icc 0 ((N : ℝ) + 1) ×ˢ univ) := by
        cases isV
        · exact (seq N).2.1.2.1
        · exact (seq N).2.1.1
      have hcw_N : ContDiffWithinAt ℝ ∞ (if isV then (seq N).1.1 else (seq N).1.2)
          (closedUpperHalfPlane ∩ U) p :=
        (hcd_N.mono hsub) p ⟨hp, hp_U⟩
      have hcw_c : ContDiffWithinAt ℝ ∞ (if isV then (seq N).1.1 else (seq N).1.2)
          closedUpperHalfPlane p :=
        hcw_N.mono_of_mem_nhdsWithin hmem_nhds
      refine hcw_c.congr_of_eventuallyEq ?_ ?_
      · filter_upwards [hmem_nhds] with q ⟨_, hqU⟩
        cases isV
        · exact (hglobal_eq N q (le_of_lt hqU)).2
        · exact (hglobal_eq N q (le_of_lt hqU)).1
      · cases isV
        · exact (hglobal_eq N p (le_of_lt hp_lt)).2
        · exact (hglobal_eq N p (le_of_lt hp_lt)).1
    exact ⟨hbuild true, hbuild false⟩
  have hslab_adm : ∀ (N : ℕ),
      SlabAdmissible v_minus u_minus v_plus u_plus 0 ((N : ℝ) + 1) (seq N).1.1 (seq N).1.2 := by
    intro N
    rcases hinit with ⟨hv_m, hv_p, _, _, _, hv₀_hl, hu₀_hl, hd₀_lp⟩
    have hTN_pos : 0 < (N : ℝ) + 1 := by positivity
    exact propagate_slab_admissibility hγ_pos hα hv_m hv_p hTN_pos (seq N).2.1
      (by simpa only [show (fun x ↦ (seq N).1.1 (0, x)) = v₀ from funext (seq N).2.2.1]
        using hv₀_hl)
      (by simpa only [show (fun x ↦ (seq N).1.2 (0, x)) = u₀ from funext (seq N).2.2.2]
        using hu₀_hl)
      (fun k hk ↦ by
        rw [show (fun x ↦ (seq N).1.1 (0, x)) = v₀ from funext (seq N).2.2.1,
          show (fun x ↦ (seq N).1.2 (0, x)) = u₀ from funext (seq N).2.2.2]
        exact ⟨(hd₀_lp k hk).1, (hd₀_lp k hk).2.2.1⟩)
  refine ⟨v, u, hcd_closed.1, hcd_closed.2, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- SatisfiesLagrangianNavierStokes γ α 1 v u
    refine ⟨hcd_closed.1.mono upperHalfPlane_subset_closedUpperHalfPlane,
      hcd_closed.2.mono upperHalfPlane_subset_closedUpperHalfPlane, ?_, ?_, ?_⟩
    · intro p hp
      let N : ℕ := ⌈p.1⌉₊
      have hp_le : p.1 ≤ (N : ℝ) + 1 := by dsimp only [N]; linarith [Nat.le_ceil p.1]
      have hp_mem : p.1 ∈ Icc 0 ((N : ℝ) + 1) := ⟨hp.le, hp_le⟩
      rcases (seq N).2.1.2.2.1 with ⟨c_s, hc_s, _, _, hbd⟩
      rw [(hglobal_eq N p hp_le).1]
      exact hc_s.trans_le (hbd p.1 hp_mem p.2).1
    · intro p hp
      let N : ℕ := ⌈p.1⌉₊ + 1
      have hp_lt : p.1 < (N : ℝ) + 1 := by dsimp only [N]; push_cast; linarith [Nat.le_ceil p.1]
      have hp_mem : p.1 ∈ Icc 0 ((N : ℝ) + 1) := ⟨hp.le, hp_lt.le⟩
      have hnhds : Icc 0 ((N : ℝ) + 1) ∈ 𝓝 p.1 := Icc_mem_nhds hp hp_lt
      have hev : (fun t ↦ v (t, p.2)) =ᶠ[𝓝 p.1] fun t ↦ (seq N).1.1 (t, p.2) := by
        filter_upwards [hnhds] with t ht
        exact (hglobal_eq N (t, p.2) ht.2).1
      rw [hev.deriv_eq, ← derivWithin_of_mem_nhds hnhds, (hslice_eq N hp_lt.le).2]
      linarith [(seq N).2.1.2.2.2.2.1 p.1 hp_mem p.2]
    · intro p hp
      let N : ℕ := ⌈p.1⌉₊ + 1
      have hp_lt : p.1 < (N : ℝ) + 1 := by dsimp only [N]; push_cast; linarith [Nat.le_ceil p.1]
      have hp_mem : p.1 ∈ Icc 0 ((N : ℝ) + 1) := ⟨hp.le, hp_lt.le⟩
      have hnhds : Icc 0 ((N : ℝ) + 1) ∈ 𝓝 p.1 := Icc_mem_nhds hp hp_lt
      have hev : (fun t ↦ u (t, p.2)) =ᶠ[𝓝 p.1] fun t ↦ (seq N).1.2 (t, p.2) := by
        filter_upwards [hnhds] with t ht
        exact (hglobal_eq N (t, p.2) ht.2).2
      have hu_sl := (hslice_eq N hp_lt.le).2
      have hp_eq : (fun x ↦ polytropicPressure γ (v (p.1, x))) =
          fun x ↦ polytropicPressure γ ((seq N).1.1 (p.1, x)) := by
        ext x; rw [(hglobal_eq N (p.1, x) hp_lt.le).1]
      have hvisc_eq : (fun x ↦ (polytropicViscosity γ α (v (p.1, x)) / v (p.1, x)) *
            deriv (fun z ↦ u (p.1, z)) x) =
          fun x ↦ (polytropicViscosity γ α ((seq N).1.1 (p.1, x)) / (seq N).1.1 (p.1, x)) *
            deriv (fun z ↦ (seq N).1.2 (p.1, z)) x := by
        ext x; rw [(hglobal_eq N (p.1, x) hp_lt.le).1, hu_sl]
      rw [hev.deriv_eq, ← derivWithin_of_mem_nhds hnhds, hp_eq, hvisc_eq, one_mul]
      exact (seq N).2.1.2.2.2.2.2 p.1 hp_mem p.2
  · -- Initial trace v(0, x) = v₀ x
    intro x
    rw [(hglobal_eq 0 (0, x) (by norm_num)).1, (seq 0).2.2.1 x]
  · -- Initial trace u(0, x) = u₀ x
    intro x
    rw [(hglobal_eq 0 (0, x) (by norm_num)).2, (seq 0).2.2.2 x]
  · -- Uniform compact-slab positivity and amplitude bounds
    intro T _
    let N : ℕ := ⌈T⌉₊
    have hT_le : T ≤ (N : ℝ) + 1 := by dsimp only [N]; linarith [Nat.le_ceil T]
    rcases (seq N).2.1.2.2.1 with ⟨c_s, hc_s, C_s, hC_s, hbd⟩
    obtain ⟨M₀, _, hM₀_bd⟩ := (seq N).2.1.2.2.2.1 0
    refine ⟨c_s, hc_s, max C_s M₀, lt_of_lt_of_le hC_s (le_max_left _ _), fun t ht x ↦ ?_⟩
    have ht_N : t ∈ Icc 0 ((N : ℝ) + 1) := ⟨ht.1, ht.2.trans hT_le⟩
    rw [(hglobal_eq N (t, x) ht_N.2).1, (hglobal_eq N (t, x) ht_N.2).2]
    have hm := hM₀_bd t ht_N x
    simp only [iteratedDeriv_zero] at hm
    exact ⟨(hbd t ht_N x).1, (hbd t ht_N x).2.trans (le_max_left _ _),
      hm.2.trans (le_max_right _ _)⟩
  · -- Uniform compact-slab half-line L² bounds
    intro T _
    let N : ℕ := ⌈T⌉₊
    have hT_le : T ≤ (N : ℝ) + 1 := by dsimp only [N]; linarith [Nat.le_ceil T]
    obtain ⟨K₀, _, hK₀_bd⟩ := (hslab_adm N).1
    let Cvl := (eLpNorm (fun x ↦ transitionProfile v_minus v_plus x - v_minus) 2
      (volume.restrict (Iic 0))).toReal
    let Cvr := (eLpNorm (fun x ↦ transitionProfile v_minus v_plus x - v_plus) 2
      (volume.restrict (Ici 0))).toReal
    let Cul := (eLpNorm (fun x ↦ transitionProfile u_minus u_plus x - u_minus) 2
      (volume.restrict (Iic 0))).toReal
    let Cur := (eLpNorm (fun x ↦ transitionProfile u_minus u_plus x - u_plus) 2
      (volume.restrict (Ici 0))).toReal
    let M_T : ℝ := Real.sqrt K₀ + max (max Cvl Cvr) (max Cul Cur) + 1
    have hMT_pos : 0 < M_T := by
      dsimp only [M_T]
      have h1 : 0 ≤ max (max Cvl Cvr) (max Cul Cur) :=
        le_trans (le_trans ENNReal.toReal_nonneg (le_max_left _ _)) (le_max_left _ _)
      linarith [Real.sqrt_nonneg K₀]
    refine ⟨M_T, hMT_pos, fun t ht ↦ ?_⟩
    have ht_N : t ∈ Icc 0 ((N : ℝ) + 1) := ⟨ht.1, ht.2.trans hT_le⟩
    have hK := hK₀_bd t ht_N
    have hv_int : (∫ x : ℝ, ((seq N).1.1 (t, x) - transitionProfile v_minus v_plus x) ^ 2) ≤ K₀ :=
      (integral_mono hK.2.2.1.integrable_sq
        (hK.2.2.1.integrable_sq.add hK.2.2.2.1.integrable_sq)
        (fun x ↦ le_add_of_nonneg_right (sq_nonneg _))).trans hK.2.2.2.2
    have hu_int : (∫ x : ℝ, ((seq N).1.2 (t, x) - transitionProfile u_minus u_plus x) ^ 2) ≤ K₀ :=
      (integral_mono hK.2.2.2.1.integrable_sq
        (hK.2.2.1.integrable_sq.add hK.2.2.2.1.integrable_sq)
        (fun x ↦ le_add_of_nonneg_left (sq_nonneg _))).trans hK.2.2.2.2
    have hv_hl := eLpNorm_halfLine_le_of_sub_transitionProfile hK.2.2.1 hv_int
    have hu_hl := eLpNorm_halfLine_le_of_sub_transitionProfile hK.2.2.2.1 hu_int
    have hv_pt : ∀ x : ℝ, v (t, x) = (seq N).1.1 (t, x) :=
      fun x ↦ (hglobal_eq N (t, x) ht_N.2).1
    have hu_pt : ∀ x : ℝ, u (t, x) = (seq N).1.2 (t, x) :=
      fun x ↦ (hglobal_eq N (t, x) ht_N.2).2
    simp only [hv_pt, hu_pt]
    have hCvl : Cvl ≤ max (max Cvl Cvr) (max Cul Cur) :=
      le_trans (le_max_left Cvl Cvr) (le_max_left (max Cvl Cvr) (max Cul Cur))
    have hCvr : Cvr ≤ max (max Cvl Cvr) (max Cul Cur) :=
      le_trans (le_max_right Cvl Cvr) (le_max_left (max Cvl Cvr) (max Cul Cur))
    have hCul : Cul ≤ max (max Cvl Cvr) (max Cul Cur) :=
      le_trans (le_max_left Cul Cur) (le_max_right (max Cvl Cvr) (max Cul Cur))
    have hCur : Cur ≤ max (max Cvl Cvr) (max Cul Cur) :=
      le_trans (le_max_right Cul Cur) (le_max_right (max Cvl Cvr) (max Cul Cur))
    refine ⟨hK.1,
      hv_hl.1.trans (ENNReal.ofReal_le_ofReal (by
        dsimp only [M_T]; change Real.sqrt K₀ + Cvl ≤ _; linarith)),
      hv_hl.2.trans (ENNReal.ofReal_le_ofReal (by
        dsimp only [M_T]; change Real.sqrt K₀ + Cvr ≤ _; linarith)),
      hK.2.1,
      hu_hl.1.trans (ENNReal.ofReal_le_ofReal (by
        dsimp only [M_T]; change Real.sqrt K₀ + Cul ≤ _; linarith)),
      hu_hl.2.trans (ENNReal.ofReal_le_ofReal (by
        dsimp only [M_T]; change Real.sqrt K₀ + Cur ≤ _; linarith))⟩
  · -- Uniform compact-slab all-order L² and L∞ derivative bounds
    intro T _ k hk
    let N : ℕ := ⌈T⌉₊
    have hT_le : T ≤ (N : ℝ) + 1 := by dsimp only [N]; linarith [Nat.le_ceil T]
    obtain ⟨K, _, hK_bd⟩ := (hslab_adm N).2 k hk
    obtain ⟨M, hM_nn, hM_bd⟩ := (seq N).2.1.2.2.2.1 k
    let M_Tk : ℝ := max (Real.sqrt K) M + 1
    have hMTk_pos : 0 < M_Tk := by
      dsimp only [M_Tk]; linarith [le_trans hM_nn (le_max_right (Real.sqrt K) M)]
    refine ⟨M_Tk, hMTk_pos, fun t ht ↦ ?_⟩
    have ht_N : t ∈ Icc 0 ((N : ℝ) + 1) := ⟨ht.1, ht.2.trans hT_le⟩
    have hsl := hslice_eq N ht_N.2
    have hKt := hK_bd t ht_N
    have hv_int : (∫ x : ℝ, iteratedDeriv k (fun y ↦ (seq N).1.1 (t, y)) x ^ 2) ≤ K :=
      (integral_mono hKt.1.integrable_sq (hKt.1.integrable_sq.add hKt.2.1.integrable_sq)
        (fun x ↦ le_add_of_nonneg_right (sq_nonneg _))).trans hKt.2.2
    have hu_int : (∫ x : ℝ, iteratedDeriv k (fun y ↦ (seq N).1.2 (t, y)) x ^ 2) ≤ K :=
      (integral_mono hKt.2.1.integrable_sq (hKt.1.integrable_sq.add hKt.2.1.integrable_sq)
        (fun x ↦ le_add_of_nonneg_left (sq_nonneg _))).trans hKt.2.2
    have hv_norm := eLpNorm_two_le_ofReal_sqrt_of_integral_sq_le hKt.1 hv_int
    have hu_norm := eLpNorm_two_le_ofReal_sqrt_of_integral_sq_le hKt.2.1 hu_int
    have hsqrt_le : Real.sqrt K ≤ M_Tk := by
      dsimp only [M_Tk]; linarith [le_max_left (Real.sqrt K) M]
    have hM_le : M ≤ M_Tk := by
      dsimp only [M_Tk]; linarith [le_max_right (Real.sqrt K) M]
    rw [hsl.1, hsl.2]
    exact ⟨hKt.1, hv_norm.trans (ENNReal.ofReal_le_ofReal hsqrt_le),
      fun x ↦ (hM_bd t ht_N x).1.trans hM_le,
      hKt.2.1, hu_norm.trans (ENNReal.ofReal_le_ofReal hsqrt_le),
      fun x ↦ (hM_bd t ht_N x).2.trans hM_le⟩

end KangVasseurGlobalProof

end CompressibleNavierStokes

end
