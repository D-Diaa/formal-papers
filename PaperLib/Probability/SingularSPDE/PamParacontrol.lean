module

public import PaperLib.Probability.SingularSPDE.PamSchauder

/-!
# Paracontrolled Duhamel–Paraproduct Commutator Bounds and Continuity

Exact algebraic identities, zero-loss $\mathcal{C}^{2\alpha}$ commutator bounds, and
$\mathcal{C}^{2\alpha}$ time-continuity on $(0, T]$ for the paracontrolled commutator
$I(u \prec \xi)(t) - u(t) \prec (1 - \Delta)^{-1}\xi$.
-/

@[expose] public section

open Filter MeasureTheory Topology UnitAddTorus
open scoped ContDiff

namespace ProbabilityTheory

/-! ### Section 1: Exact Algebraic Duhamel–Paraproduct Commutator Identities -/

section DuhamelParaproductAlgebra

/-- Every constant Besov distribution admits a periodic Duhamel integral on $[0, t]$. -/
theorem hasTorusDuhamelIntegral_const {χ ϱ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hLP : IsDyadicLPPartition 2 χ ϱ) {β t : ℝ} (ht : 0 ≤ t)
    {u : TorusDistribution 2} (hu : MemTorusBesovHolder χ ϱ β u) :
    HasTorusDuhamelIntegral (fun _ : ℝ ↦ u) t :=
  hasTorusDuhamelIntegral_of_cont_weighted hLP (γ := 0) zero_lt_one ht
    (torusBesovNorm_nonneg χ ϱ β u) (isContOnTorusBesov_const (Set.Ioc 0 t) hu)
    (fun _ _ ↦ by simp)

/-- **Constant-state Duhamel–paraproduct identity**: for $u \in \mathcal{C}^\alpha$,
$X := (1 - \Delta)^{-1}\xi \in \mathcal{C}^\alpha$, and $t \ge 0$,
$$I(u \prec \xi)(t) = u \prec X - e^{t\Delta}(u \prec X) + I(u \prec X)(t) +
  I(\Delta(u \prec X) - u \prec \Delta X)(t).$$ -/
theorem torusDuhamelIntegral_const_paraproduct_eq {χ ϱ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hLP : IsDyadicLPPartition 2 χ ϱ) {α t : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (ht : 0 ≤ t)
    {u ξ : TorusDistribution 2}
    (hu : MemTorusBesovHolder χ ϱ α u)
    (hX : MemTorusBesovHolder χ ϱ α (torusBesselInv ξ)) :
    let X := torusBesselInv ξ
    HasTorusDuhamelIntegral (fun _ : ℝ ↦ torusParaproduct χ ϱ u ξ) t ∧
    HasTorusDuhamelIntegral (fun _ : ℝ ↦ torusParaproduct χ ϱ u X) t ∧
    HasTorusDuhamelIntegral
      (fun _ : ℝ ↦ torusLaplacian (torusParaproduct χ ϱ u X) -
        torusParaproduct χ ϱ u (torusLaplacian X)) t ∧
    torusDuhamelIntegral (fun _ : ℝ ↦ torusParaproduct χ ϱ u ξ) t =
      torusParaproduct χ ϱ u X - torusHeatSemigroup t (torusParaproduct χ ϱ u X) +
        torusDuhamelIntegral (fun _ : ℝ ↦ torusParaproduct χ ϱ u X) t +
        torusDuhamelIntegral
          (fun _ : ℝ ↦ torusLaplacian (torusParaproduct χ ϱ u X) -
            torusParaproduct χ ϱ u (torusLaplacian X)) t := by
  intro X
  obtain ⟨_, _, hLap⟩ := exists_memTorusBesovHolder_laplacian_const
  obtain ⟨_, _, hPara⟩ := exists_paraproduct_pos_const hLP hα0 α
  obtain ⟨_, _, hComm⟩ := exists_laplacian_paraproduct_comm_const hLP hα1
  have hX_lo : MemTorusBesovHolder χ ϱ (α - 2) X := hX.mono (by linarith)
  have hLapX : MemTorusBesovHolder χ ϱ (α - 2) (torusLaplacian X) := (hLap hLP α hX).1
  have huX : MemTorusBesovHolder χ ϱ α (torusParaproduct χ ϱ u X) := (hPara hu hX).1
  have hcomm_mem : MemTorusBesovHolder χ ϱ (2 * α - 2)
      (torusLaplacian (torusParaproduct χ ϱ u X) -
        torusParaproduct χ ϱ u (torusLaplacian X)) := (hComm hu hX).1
  have hhas_uX : HasTorusDuhamelIntegral (fun _ : ℝ ↦ torusParaproduct χ ϱ u X) t :=
    hasTorusDuhamelIntegral_const hLP ht huX
  have hhas_comm : HasTorusDuhamelIntegral
      (fun _ : ℝ ↦ torusLaplacian (torusParaproduct χ ϱ u X) -
        torusParaproduct χ ϱ u (torusLaplacian X)) t :=
    hasTorusDuhamelIntegral_const hLP ht hcomm_mem
  have hlap_id := torusDuhamelIntegral_const_laplacian (torusParaproduct χ ϱ u X) ht
  have hsplit : torusParaproduct χ ϱ u ξ =
      (torusParaproduct χ ϱ u X +
        (torusLaplacian (torusParaproduct χ ϱ u X) -
          torusParaproduct χ ϱ u (torusLaplacian X))) -
        torusLaplacian (torusParaproduct χ ϱ u X) := by
    have hξ_eq : ξ = X - torusLaplacian X := (torusBesselInv_sub_torusLaplacian ξ).symm
    conv_lhs => rw [hξ_eq]
    rw [torusParaproduct_sub_right hLP hu hX_lo hLapX]
    abel
  have hhas_sum := hasTorusDuhamelIntegral_add hhas_uX hhas_comm
  have hhas_ξ : HasTorusDuhamelIntegral (fun _ : ℝ ↦ torusParaproduct χ ϱ u ξ) t := by
    simp_rw [hsplit]
    exact hasTorusDuhamelIntegral_sub hhas_sum hlap_id.1
  refine ⟨hhas_ξ, hhas_uX, hhas_comm, ?_⟩
  simp_rw [hsplit]
  rw [torusDuhamelIntegral_sub hhas_sum hlap_id.1,
    torusDuhamelIntegral_add hhas_uX hhas_comm, hlap_id.2]
  abel

/-- **Exact Duhamel–paraproduct commutator splitting** at time $t \ge 0$:
$$I(u \prec \xi)(t) - u(t) \prec X = I((u - u(t)) \prec \xi)(t) - e^{t\Delta}(u(t) \prec X) +
  I(u(t) \prec X)(t) + I(\Delta(u(t) \prec X) - u(t) \prec \Delta X)(t).$$ -/
theorem torusDuhamelIntegral_paraproduct_comm_eq {χ ϱ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hLP : IsDyadicLPPartition 2 χ ϱ) {α t : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (ht : 0 ≤ t)
    {ξ : TorusDistribution 2}
    (hξ : MemTorusBesovHolder χ ϱ (α - 2) ξ)
    (hX : MemTorusBesovHolder χ ϱ α (torusBesselInv ξ))
    {u : ℝ → TorusDistribution 2}
    (hu_s : ∀ s ∈ Set.Ioc 0 t, MemTorusBesovHolder χ ϱ α (u s))
    (hu_t : MemTorusBesovHolder χ ϱ α (u t))
    (hhas_u : HasTorusDuhamelIntegral (fun s ↦ torusParaproduct χ ϱ (u s) ξ) t) :
    let X := torusBesselInv ξ
    HasTorusDuhamelIntegral (fun s ↦ torusParaproduct χ ϱ (u s - u t) ξ) t ∧
    torusDuhamelIntegral (fun s ↦ torusParaproduct χ ϱ (u s) ξ) t -
        torusParaproduct χ ϱ (u t) X =
      torusDuhamelIntegral (fun s ↦ torusParaproduct χ ϱ (u s - u t) ξ) t -
        torusHeatSemigroup t (torusParaproduct χ ϱ (u t) X) +
        torusDuhamelIntegral (fun _ : ℝ ↦ torusParaproduct χ ϱ (u t) X) t +
        torusDuhamelIntegral
          (fun _ : ℝ ↦ torusLaplacian (torusParaproduct χ ϱ (u t) X) -
            torusParaproduct χ ϱ (u t) (torusLaplacian X)) t := by
  intro X
  have hconst := torusDuhamelIntegral_const_paraproduct_eq hLP hα0 hα1 ht hu_t hX
  have heq : Set.EqOn
      (fun s ↦ torusParaproduct χ ϱ (u s) ξ - torusParaproduct χ ϱ (u t) ξ)
      (fun s ↦ torusParaproduct χ ϱ (u s - u t) ξ) (Set.Ioc 0 t) := fun s hs ↦
    (torusParaproduct_sub_left hLP (hu_s s hs) hu_t hξ).symm
  have hsub_has := hasTorusDuhamelIntegral_sub hhas_u hconst.1
  have hdiff_has := hasTorusDuhamelIntegral_congr heq hsub_has
  refine ⟨hdiff_has, ?_⟩
  have hdiff_eq : torusDuhamelIntegral (fun s ↦ torusParaproduct χ ϱ (u s - u t) ξ) t =
      torusDuhamelIntegral (fun s ↦ torusParaproduct χ ϱ (u s) ξ) t -
        torusDuhamelIntegral (fun _ : ℝ ↦ torusParaproduct χ ϱ (u t) ξ) t := by
    rw [← torusDuhamelIntegral_congr heq hsub_has,
      torusDuhamelIntegral_sub hhas_u hconst.1]
  rw [hdiff_eq, hconst.2.2.2]
  abel

end DuhamelParaproductAlgebra

/-! ### Section 2: Zero-Loss $\mathcal{C}^{2\alpha}$ Commutator Bounds -/

section CommutatorBounds

/-- **Zero-loss $\mathcal{C}^{2\alpha}$ bound for time-difference paraproducts**:
if $\|w(s)\|_{L^\infty} \le H (t - s)^{\alpha / 2}$ on $(0, t]$, then
$\|I(w \prec \xi)(t)\|_{\mathcal{C}^{2\alpha}} \le C (t^{1 + \alpha/2} + 1) H
\|\xi\|_{\mathcal{C}^{\alpha - 2}}$. -/
theorem exists_duhamel_time_diff_paraproduct_const {χ ϱ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hLP : IsDyadicLPPartition 2 χ ϱ) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ {t H : ℝ}, 0 ≤ t → 0 ≤ H →
      ∀ {ξ : TorusDistribution 2}, MemTorusBesovHolder χ ϱ (α - 2) ξ →
      ∀ {w : ℝ → TorusDistribution 2},
        (∀ s ∈ Set.Ioc 0 t, MemTorusBesovHolder χ ϱ α (w s)) →
        (∀ s ∈ Set.Ioc 0 t, ∀ y : UnitAddTorus (Fin 2),
          ‖torusContinuousRep χ ϱ (w s) y‖ ≤ H * (t - s) ^ (α / 2)) →
        HasTorusDuhamelIntegral (fun s ↦ torusParaproduct χ ϱ (w s) ξ) t →
          MemTorusBesovHolder χ ϱ (2 * α)
            (torusDuhamelIntegral (fun s ↦ torusParaproduct χ ϱ (w s) ξ) t) ∧
          torusBesovNorm χ ϱ (2 * α)
            (torusDuhamelIntegral (fun s ↦ torusParaproduct χ ϱ (w s) ξ) t) ≤
            C * (t ^ (1 + α / 2) + 1) * H * torusBesovNorm χ ϱ (α - 2) ξ := by
  obtain ⟨C_h, hC_h, hHeat⟩ := exists_heat_block_decay_const
  obtain ⟨C_r, hC_r, hRep⟩ := exists_paraproduct_rep_bound_const hLP (α - 2)
  obtain ⟨C_e, hC_e, hExp⟩ :=
    exists_integral_sub_rpow_mul_exp_neg_const (p := α / 2) (by linarith)
  let C_lo : ℝ := C_h * C_r * (2 : ℝ) ^ (α + 2)
  let C_hi : ℝ := C_h * C_r * C_e * (Real.pi ^ 2 / 2) ^ (-(α / 2 + 1))
  let C : ℝ := C_lo + C_hi
  have hC : 0 < C := by positivity
  refine ⟨C, hC, fun {t H} ht hH {ξ} hξ {w} hw hw_rep hhas ↦ ?_⟩
  have hξ0 : 0 ≤ torusBesovNorm χ ϱ (α - 2) ξ := torusBesovNorm_nonneg _ _ _ _
  have hpt : ∀ j : ℤ, -1 ≤ j → ∀ x : UnitAddTorus (Fin 2),
      ‖torusLPBlock χ ϱ j
          (torusDuhamelIntegral (fun s ↦ torusParaproduct χ ϱ (w s) ξ) t) x‖ ≤
        (C * (t ^ (1 + α / 2) + 1) * H * torusBesovNorm χ ϱ (α - 2) ξ) *
          (2 : ℝ) ^ (-(j : ℝ) * (2 * α)) := by
    intro j hj x
    rw [torusLPBlock_torusDuhamelIntegral_eq_integral hhas j x]
    have hint_blk := integrableOn_torusLPBlock_heat (χ := χ) (ϱ := ϱ) hhas j x
    rcases eq_or_lt_of_le hj with rfl | hj_gt
    · -- Low block `j = -1`
      have hpow_int : IntegrableOn (fun s : ℝ ↦ (t - s) ^ (α / 2)) (Set.Ioc 0 t) volume ∧
          ∫ s in Set.Ioc 0 t, (t - s) ^ (α / 2) = t ^ (1 + α / 2) / (1 + α / 2) := by
        have hr1 : IntegrableOn (fun s : ℝ ↦ s ^ (-(-α / 2))) (Set.Ioc 0 t) volume ∧
            ∫ s in Set.Ioc 0 t, s ^ (-(-α / 2)) = t ^ (1 - (-α / 2)) / (1 - (-α / 2)) :=
          integrableOn_rpow_Ioc (by linarith) ht
        have hint' : IntervalIntegrable (fun s : ℝ ↦ (t - s) ^ (α / 2)) volume 0 t := by
          have h1 := ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht).mpr hr1.1).comp_sub_left t
          simpa only [sub_self, sub_zero, neg_neg, show -(-α / 2) = α / 2 by ring] using h1.symm
        refine ⟨(intervalIntegrable_iff_integrableOn_Ioc_of_le ht).mp hint', ?_⟩
        rw [← intervalIntegral.integral_of_le ht,
          intervalIntegral.integral_comp_sub_left (f := fun r : ℝ ↦ r ^ (α / 2)) t,
          sub_self, sub_zero, intervalIntegral.integral_of_le ht]
        simpa only [show -(-α / 2) = α / 2 by ring, show 1 - -α / 2 = 1 + α / 2 by ring]
          using hr1.2
      have hdom : ∀ s ∈ Set.Ioc 0 t,
          ‖torusLPBlock χ ϱ (-1)
              (torusHeatSemigroup (t - s) (torusParaproduct χ ϱ (w s) ξ)) x‖ ≤
            (C_h * C_r * H * torusBesovNorm χ ϱ (α - 2) ξ * (2 : ℝ) ^ (α - 2)) *
              (t - s) ^ (α / 2) := fun s hs ↦ by
        have h1 := (hHeat hLP (sub_nonneg.mpr hs.2) (torusParaproduct χ ϱ (w s) ξ) x).1
        have hp := hRep hα0 (hw s hs) hξ (hw_rep s hs)
        have hsup := (torusLPBlockSupNorm_le_iff _ _ _ _).mpr (hp.1.norm_torusLPBlock_le le_rfl)
        simp only [Int.cast_neg, Int.cast_one, neg_neg, one_mul] at hsup
        calc ‖torusLPBlock χ ϱ (-1)
                (torusHeatSemigroup (t - s) (torusParaproduct χ ϱ (w s) ξ)) x‖
            ≤ C_h * torusLPBlockSupNorm χ ϱ (-1) (torusParaproduct χ ϱ (w s) ξ) := h1
          _ ≤ C_h * (torusBesovNorm χ ϱ (α - 2) (torusParaproduct χ ϱ (w s) ξ) *
                (2 : ℝ) ^ (α - 2)) := mul_le_mul_of_nonneg_left hsup hC_h.le
          _ ≤ C_h * ((C_r * (H * (t - s) ^ (α / 2)) * torusBesovNorm χ ϱ (α - 2) ξ) *
                (2 : ℝ) ^ (α - 2)) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right hp.2 (by positivity)) hC_h.le
          _ = _ := by ring
      have hdiv_le : t ^ (1 + α / 2) / (1 + α / 2) ≤ t ^ (1 + α / 2) :=
        div_le_self (Real.rpow_nonneg ht _) (by linarith)
      have h2_le :
          (2 : ℝ) ^ (α - 2) ≤ (2 : ℝ) ^ (α + 2) * (2 : ℝ) ^ (-((-1 : ℤ) : ℝ) * (2 * α)) := by
        simp only [Int.cast_neg, Int.cast_one, neg_neg, one_mul]
        rw [← Real.rpow_add two_pos]
        exact Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
      have hClo_le : C_lo * t ^ (1 + α / 2) ≤ C * (t ^ (1 + α / 2) + 1) := by
        have h1 : C_lo ≤ C := by dsimp only [C]; linarith [(by positivity : 0 ≤ C_hi)]
        have h2 : t ^ (1 + α / 2) ≤ t ^ (1 + α / 2) + 1 := by linarith
        exact mul_le_mul h1 h2 (Real.rpow_nonneg ht _) hC.le
      calc ‖∫ s in Set.Ioc 0 t,
              torusLPBlock χ ϱ (-1)
                (torusHeatSemigroup (t - s) (torusParaproduct χ ϱ (w s) ξ)) x‖
          ≤ ∫ s in Set.Ioc 0 t,
              ‖torusLPBlock χ ϱ (-1)
                (torusHeatSemigroup (t - s) (torusParaproduct χ ϱ (w s) ξ)) x‖ :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ s in Set.Ioc 0 t,
              (C_h * C_r * H * torusBesovNorm χ ϱ (α - 2) ξ * (2 : ℝ) ^ (α - 2)) *
                (t - s) ^ (α / 2) :=
            setIntegral_mono_on hint_blk.norm (hpow_int.1.const_mul _) measurableSet_Ioc hdom
        _ = (C_h * C_r * H * torusBesovNorm χ ϱ (α - 2) ξ * (2 : ℝ) ^ (α - 2)) *
              (t ^ (1 + α / 2) / (1 + α / 2)) := by
            rw [integral_const_mul, hpow_int.2]
        _ ≤ (C_h * C_r * H * torusBesovNorm χ ϱ (α - 2) ξ * (2 : ℝ) ^ (α - 2)) *
              t ^ (1 + α / 2) :=
            mul_le_mul_of_nonneg_left hdiv_le (by positivity)
        _ ≤ (C_h * C_r * H * torusBesovNorm χ ϱ (α - 2) ξ *
              ((2 : ℝ) ^ (α + 2) * (2 : ℝ) ^ (-((-1 : ℤ) : ℝ) * (2 * α)))) *
              t ^ (1 + α / 2) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left h2_le (by positivity)) (Real.rpow_nonneg ht _)
        _ = (C_lo * t ^ (1 + α / 2)) * H * torusBesovNorm χ ϱ (α - 2) ξ *
              (2 : ℝ) ^ (-((-1 : ℤ) : ℝ) * (2 * α)) := by dsimp only [C_lo]; ring
        _ ≤ (C * (t ^ (1 + α / 2) + 1) * H * torusBesovNorm χ ϱ (α - 2) ξ) *
              (2 : ℝ) ^ (-((-1 : ℤ) : ℝ) * (2 * α)) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hClo_le hH) hξ0
    · -- High blocks `j ≥ 0`
      have hj0 : 0 ≤ j := by omega
      let a : ℝ := (Real.pi ^ 2 / 2) * (2 : ℝ) ^ (2 * j)
      have ha : 0 < a := by positivity
      have hcont_pe : ContinuousOn
          (fun s : ℝ ↦ (t - s) ^ (α / 2) * Real.exp (-(a * (t - s)))) (Set.Icc 0 t) :=
        ((continuous_const.sub continuous_id).rpow_const
            fun _ ↦ Or.inr (by linarith)).continuousOn.mul
          (Real.continuous_exp.comp
            (continuous_const.mul (continuous_const.sub continuous_id)).neg).continuousOn
      have hint_pe : IntegrableOn
          (fun s : ℝ ↦ (t - s) ^ (α / 2) * Real.exp (-(a * (t - s)))) (Set.Ioc 0 t) volume :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le ht).mp
          (hcont_pe.intervalIntegrable_of_Icc ht)
      have hdom : ∀ s ∈ Set.Ioc 0 t,
          ‖torusLPBlock χ ϱ j
              (torusHeatSemigroup (t - s) (torusParaproduct χ ϱ (w s) ξ)) x‖ ≤
            (C_h * C_r * H * torusBesovNorm χ ϱ (α - 2) ξ * (2 : ℝ) ^ (-(j : ℝ) * (α - 2))) *
              ((t - s) ^ (α / 2) * Real.exp (-(a * (t - s)))) := fun s hs ↦ by
        have h1 := (hHeat hLP (sub_nonneg.mpr hs.2) (torusParaproduct χ ϱ (w s) ξ) x).2 hj0
        have harg : -(Real.pi ^ 2 / 2) * (2 : ℝ) ^ (2 * j) * (t - s) = -(a * (t - s)) := by
          dsimp only [a]; ring
        rw [harg] at h1
        have hp := hRep hα0 (hw s hs) hξ (hw_rep s hs)
        have hsup := (torusLPBlockSupNorm_le_iff _ _ _ _).mpr (hp.1.norm_torusLPBlock_le hj)
        calc ‖torusLPBlock χ ϱ j
                (torusHeatSemigroup (t - s) (torusParaproduct χ ϱ (w s) ξ)) x‖
            ≤ C_h * Real.exp (-(a * (t - s))) *
                torusLPBlockSupNorm χ ϱ j (torusParaproduct χ ϱ (w s) ξ) := h1
          _ ≤ C_h * Real.exp (-(a * (t - s))) *
                (torusBesovNorm χ ϱ (α - 2) (torusParaproduct χ ϱ (w s) ξ) *
                  (2 : ℝ) ^ (-(j : ℝ) * (α - 2))) :=
              mul_le_mul_of_nonneg_left hsup (by positivity)
          _ ≤ C_h * Real.exp (-(a * (t - s))) *
                ((C_r * (H * (t - s) ^ (α / 2)) * torusBesovNorm χ ϱ (α - 2) ξ) *
                  (2 : ℝ) ^ (-(j : ℝ) * (α - 2))) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right hp.2 (by positivity)) (by positivity)
          _ = _ := by ring
      have ha_pow : (2 : ℝ) ^ (-(j : ℝ) * (α - 2)) * a ^ (-(α / 2 + 1)) =
          (Real.pi ^ 2 / 2) ^ (-(α / 2 + 1)) * (2 : ℝ) ^ (-(j : ℝ) * (2 * α)) := by
        dsimp only [a]
        rw [show (2 : ℝ) ^ (2 * j) = (2 : ℝ) ^ (2 * (j : ℝ)) by
          rw [← Real.rpow_intCast]; push_cast; rfl]
        rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul two_pos.le,
          mul_left_comm, ← Real.rpow_add two_pos]
        congr 2; ring
      have hChi_le : C_hi ≤ C * (t ^ (1 + α / 2) + 1) := by
        have h1 : C_hi ≤ C := by dsimp only [C]; linarith [(by positivity : 0 ≤ C_lo)]
        have h2 : (1 : ℝ) ≤ t ^ (1 + α / 2) + 1 := by
          linarith [Real.rpow_nonneg ht (1 + α / 2)]
        simpa only [mul_one] using mul_le_mul h1 h2 zero_le_one hC.le
      calc ‖∫ s in Set.Ioc 0 t,
              torusLPBlock χ ϱ j
                (torusHeatSemigroup (t - s) (torusParaproduct χ ϱ (w s) ξ)) x‖
          ≤ ∫ s in Set.Ioc 0 t,
              ‖torusLPBlock χ ϱ j
                (torusHeatSemigroup (t - s) (torusParaproduct χ ϱ (w s) ξ)) x‖ :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ s in Set.Ioc 0 t,
              (C_h * C_r * H * torusBesovNorm χ ϱ (α - 2) ξ * (2 : ℝ) ^ (-(j : ℝ) * (α - 2))) *
                ((t - s) ^ (α / 2) * Real.exp (-(a * (t - s)))) :=
            setIntegral_mono_on hint_blk.norm (hint_pe.const_mul _) measurableSet_Ioc hdom
        _ = (C_h * C_r * H * torusBesovNorm χ ϱ (α - 2) ξ * (2 : ℝ) ^ (-(j : ℝ) * (α - 2))) *
              ∫ s in Set.Ioc 0 t, (t - s) ^ (α / 2) * Real.exp (-(a * (t - s))) :=
            integral_const_mul _ _
        _ ≤ (C_h * C_r * H * torusBesovNorm χ ϱ (α - 2) ξ * (2 : ℝ) ^ (-(j : ℝ) * (α - 2))) *
              (C_e * a ^ (-(α / 2 + 1))) :=
            mul_le_mul_of_nonneg_left (hExp ha ht) (by positivity)
        _ = (C_h * C_r * C_e * H * torusBesovNorm χ ϱ (α - 2) ξ) *
              ((2 : ℝ) ^ (-(j : ℝ) * (α - 2)) * a ^ (-(α / 2 + 1))) := by ring
        _ = C_hi * H * torusBesovNorm χ ϱ (α - 2) ξ * (2 : ℝ) ^ (-(j : ℝ) * (2 * α)) := by
            rw [ha_pow]; dsimp only [C_hi]; ring
        _ ≤ (C * (t ^ (1 + α / 2) + 1) * H * torusBesovNorm χ ϱ (α - 2) ξ) *
              (2 : ℝ) ^ (-(j : ℝ) * (2 * α)) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hChi_le hH) hξ0
  refine ⟨⟨C * (t ^ (1 + α / 2) + 1) * H * torusBesovNorm χ ϱ (α - 2) ξ,
    by positivity, hpt⟩, torusBesovNorm_le_of_bound hpt⟩

/-- **Unified weighted $\mathcal{C}^{2\alpha}$ Duhamel–paraproduct commutator bound**:
for $0 < t \le T$ and $u$ bounded by $M$ in $\mathcal{C}^\alpha$ with
$\|u(s) - u(t)\|_{L^\infty} \le H (t - s)^{\alpha / 2}$,
$$t^{\alpha/2} \|I(u \prec \xi)(t) - u(t) \prec X\|_{\mathcal{C}^{2\alpha}} \le
  C\bigl(\|u(0)\|_{\mathcal{C}^\alpha}\|X\|_{\mathcal{C}^\alpha} +
    t^{\alpha/2}((M + H)\|X\|_{\mathcal{C}^\alpha} + H\|\xi\|_{\mathcal{C}^{\alpha - 2}})\bigr).$$
When $u(0) = 0$, the entire bound carries a small factor $t^{\alpha / 2}$. -/
theorem exists_duhamel_paraproduct_comm_const {χ ϱ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hLP : IsDyadicLPPartition 2 χ ϱ) {α T : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hT : 0 < T) :
    ∃ C : ℝ, 0 < C ∧ ∀ {t M H : ℝ}, 0 < t → t ≤ T → 0 ≤ M → 0 ≤ H →
      ∀ {ξ : TorusDistribution 2},
        MemTorusBesovHolder χ ϱ (α - 2) ξ →
        MemTorusBesovHolder χ ϱ α (torusBesselInv ξ) →
      ∀ {u : ℝ → TorusDistribution 2},
        (∀ s ∈ Set.Icc 0 t, MemTorusBesovHolder χ ϱ α (u s) ∧
          torusBesovNorm χ ϱ α (u s) ≤ M) →
        (∀ s ∈ Set.Icc 0 t, ∀ y : UnitAddTorus (Fin 2),
          ‖torusContinuousRep χ ϱ (u s - u t) y‖ ≤ H * (t - s) ^ (α / 2)) →
        HasTorusDuhamelIntegral (fun s ↦ torusParaproduct χ ϱ (u s) ξ) t →
          MemTorusBesovHolder χ ϱ (2 * α)
            (torusDuhamelIntegral (fun s ↦ torusParaproduct χ ϱ (u s) ξ) t -
              torusParaproduct χ ϱ (u t) (torusBesselInv ξ)) ∧
          t ^ (α / 2) * torusBesovNorm χ ϱ (2 * α)
            (torusDuhamelIntegral (fun s ↦ torusParaproduct χ ϱ (u s) ξ) t -
              torusParaproduct χ ϱ (u t) (torusBesselInv ξ)) ≤
            C * (torusBesovNorm χ ϱ α (u 0) * torusBesovNorm χ ϱ α (torusBesselInv ξ) +
              t ^ (α / 2) * ((M + H) * torusBesovNorm χ ϱ α (torusBesselInv ξ) +
                H * torusBesovNorm χ ϱ (α - 2) ξ)) := by
  obtain ⟨C_td, hC_td, hTD⟩ := exists_duhamel_time_diff_paraproduct_const hLP hα0 hα1
  obtain ⟨C_sm, hC_sm, hSm⟩ := exists_heat_smoothing_const (γ := α) (T := T) hα0.le hT
  obtain ⟨C_p, hC_p, hPara⟩ := exists_paraproduct_pos_const hLP hα0 α
  obtain ⟨C_r, hC_r, hRep⟩ := exists_paraproduct_rep_bound_const hLP α
  obtain ⟨C_g2, hC_g2, hG2⟩ := exists_duhamel_schauder_gain2_const
  obtain ⟨C_lc, hC_lc, hLC⟩ := exists_laplacian_paraproduct_comm_const hLP hα1
  let K₁ : ℝ := C_sm * C_p
  let K₂ : ℝ := C_sm * C_r + C_g2 * (T + 1) * ((2 : ℝ) ^ (2 - α) * C_p + C_lc)
  let K₃ : ℝ := C_td * (T ^ (1 + α / 2) + 1)
  let C : ℝ := K₁ + K₂ + K₃
  have hC : 0 < C := by positivity
  refine ⟨C, hC, fun {t M H} ht htT hM hH {ξ} hξ hX {u} hu hu_lip hhas ↦ ?_⟩
  let X := torusBesselInv ξ
  have hu0_mem : MemTorusBesovHolder χ ϱ α (u 0) := (hu 0 ⟨le_rfl, ht.le⟩).1
  have hut_mem : MemTorusBesovHolder χ ϱ α (u t) := (hu t ⟨ht.le, le_rfl⟩).1
  have hconst := torusDuhamelIntegral_const_paraproduct_eq hLP hα0 hα1 ht.le hut_mem hX
  have hcomm := torusDuhamelIntegral_paraproduct_comm_eq hLP hα0 hα1 ht.le hξ hX
    (fun s hs ↦ (hu s ⟨hs.1.le, hs.2⟩).1) hut_mem hhas
  -- Term 1: `I((u - u(t)) ≺ ξ)(t)` in `C^(2α)`
  have hT1 := hTD ht.le hH hξ (fun s hs ↦ ((hu s ⟨hs.1.le, hs.2⟩).1).sub hut_mem)
    (fun s hs y ↦ hu_lip s ⟨hs.1.le, hs.2⟩ y) hcomm.1
  -- Term 2: `e^{tΔ}(u(t) ≺ X) = e^{tΔ}(u(0) ≺ X) + e^{tΔ}((u(t) - u(0)) ≺ X)`
  have hT2_split : torusHeatSemigroup t (torusParaproduct χ ϱ (u t) X) =
      torusHeatSemigroup t (torusParaproduct χ ϱ (u 0) X) +
        torusHeatSemigroup t (torusParaproduct χ ϱ (u t - u 0) X) := by
    have heq : torusParaproduct χ ϱ (u t) X =
        torusParaproduct χ ϱ (u 0) X + torusParaproduct χ ϱ (u t - u 0) X := by
      rw [torusParaproduct_sub_left hLP hut_mem hu0_mem hX]; abel
    rw [heq, torusHeatSemigroup_add_dist]
  have hp0 := hPara hu0_mem hX
  have hT2a := hSm hLP α ht htT hp0.1
  rw [show α + α = 2 * α by ring] at hT2a
  have hrep_t0 : ∀ y : UnitAddTorus (Fin 2),
      ‖torusContinuousRep χ ϱ (u t - u 0) y‖ ≤ H * t ^ (α / 2) := fun y ↦ by
    have hneg : u t - u 0 = -(u 0 - u t) := by abel
    have h0 := hu_lip 0 ⟨le_rfl, ht.le⟩ y
    rw [sub_zero] at h0
    have heq_rep : torusContinuousRep χ ϱ (u t - u 0) y =
        -torusContinuousRep χ ϱ (u 0 - u t) y := by
      have hsum := torusContinuousRep_add hα0 (hut_mem.sub hu0_mem) (hu0_mem.sub hut_mem) y
      rw [show (u t - u 0) + (u 0 - u t) = 0 by abel, torusContinuousRep_zero] at hsum
      exact eq_neg_of_add_eq_zero_left hsum.symm
    rw [heq_rep, norm_neg]
    exact h0
  have hp_diff := hRep hα0 (hut_mem.sub hu0_mem) hX hrep_t0
  have hT2b := hSm hLP α ht htT hp_diff.1
  rw [show α + α = 2 * α by ring] at hT2b
  -- Term 3: `I(u(t) ≺ X)(t)` in `C^(2α)` via `C^α ↪ C^(2α - 2)` and gain-2 Schauder
  have hpt_uX := hPara hut_mem hX
  have huX_lo : MemTorusBesovHolder χ ϱ (2 * α - 2) (torusParaproduct χ ϱ (u t) X) :=
    hpt_uX.1.mono (by linarith)
  have huX_lo_bd : torusBesovNorm χ ϱ (2 * α - 2) (torusParaproduct χ ϱ (u t) X) ≤
      (2 : ℝ) ^ (2 - α) * C_p * M * torusBesovNorm χ ϱ α X := by
    have hm := torusBesovNorm_le_of_le (by linarith : 2 * α - 2 ≤ α) hpt_uX.1
    rw [show α - (2 * α - 2) = 2 - α by ring] at hm
    have hb1 : torusBesovNorm χ ϱ α (torusParaproduct χ ϱ (u t) X) ≤
        C_p * M * torusBesovNorm χ ϱ α X :=
      hpt_uX.2.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hu t ⟨ht.le, le_rfl⟩).2 hC_p.le)
        (torusBesovNorm_nonneg _ _ _ _))
    exact hm.trans ((mul_le_mul_of_nonneg_left hb1 (by positivity)).trans_eq (by ring))
  have hT3 := hG2 hLP (2 * α - 2) ht.le
    (mul_nonneg (mul_nonneg (mul_nonneg (by positivity) hC_p.le) hM)
      (torusBesovNorm_nonneg _ _ _ _))
    hconst.2.1 (fun _ _ ↦ ⟨huX_lo, huX_lo_bd⟩)
  rw [show (2 * α - 2) + 2 = 2 * α by ring] at hT3
  -- Term 4: `I(Δ(u(t) ≺ X) - u(t) ≺ Δ X)(t)` in `C^(2α)`
  have hlc := hLC hut_mem hX
  have hlc_bd : torusBesovNorm χ ϱ (2 * α - 2)
      (torusLaplacian (torusParaproduct χ ϱ (u t) X) -
        torusParaproduct χ ϱ (u t) (torusLaplacian X)) ≤
      C_lc * M * torusBesovNorm χ ϱ α X :=
    hlc.2.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hu t ⟨ht.le, le_rfl⟩).2 hC_lc.le)
      (torusBesovNorm_nonneg _ _ _ _))
  have hT4 := hG2 hLP (2 * α - 2) ht.le
    (mul_nonneg (mul_nonneg hC_lc.le hM) (torusBesovNorm_nonneg _ _ _ _))
    hconst.2.2.1 (fun _ _ ↦ ⟨hlc.1, hlc_bd⟩)
  rw [show (2 * α - 2) + 2 = 2 * α by ring] at hT4
  -- Combine all 5 terms
  have hmem_all : MemTorusBesovHolder χ ϱ (2 * α)
      (torusDuhamelIntegral (fun s ↦ torusParaproduct χ ϱ (u s) ξ) t -
        torusParaproduct χ ϱ (u t) X) := by
    rw [hcomm.2, hT2_split]
    exact ((hT1.1.sub (hT2a.1.add hT2b.1)).add hT3.1).add hT4.1
  refine ⟨hmem_all, ?_⟩
  rw [hcomm.2, hT2_split]
  have htri1 := torusBesovNorm_add_le (2 * α) ((hT1.1.sub (hT2a.1.add hT2b.1)).add hT3.1) hT4.1
  have htri2 := torusBesovNorm_add_le (2 * α) (hT1.1.sub (hT2a.1.add hT2b.1)) hT3.1
  have htri3 := torusBesovNorm_sub_le (2 * α) hT1.1 (hT2a.1.add hT2b.1)
  have htri4 := torusBesovNorm_add_le (2 * α) hT2a.1 hT2b.1
  have hsum_norm : torusBesovNorm χ ϱ (2 * α)
      (torusDuhamelIntegral (fun s ↦ torusParaproduct χ ϱ (u s - u t) ξ) t -
        (torusHeatSemigroup t (torusParaproduct χ ϱ (u 0) X) +
          torusHeatSemigroup t (torusParaproduct χ ϱ (u t - u 0) X)) +
        torusDuhamelIntegral (fun _ ↦ torusParaproduct χ ϱ (u t) X) t +
        torusDuhamelIntegral
          (fun _ ↦ torusLaplacian (torusParaproduct χ ϱ (u t) X) -
            torusParaproduct χ ϱ (u t) (torusLaplacian X)) t) ≤
      torusBesovNorm χ ϱ (2 * α)
        (torusDuhamelIntegral (fun s ↦ torusParaproduct χ ϱ (u s - u t) ξ) t) +
      torusBesovNorm χ ϱ (2 * α) (torusHeatSemigroup t (torusParaproduct χ ϱ (u 0) X)) +
      torusBesovNorm χ ϱ (2 * α) (torusHeatSemigroup t (torusParaproduct χ ϱ (u t - u 0) X)) +
      torusBesovNorm χ ϱ (2 * α) (torusDuhamelIntegral (fun _ ↦ torusParaproduct χ ϱ (u t) X) t) +
      torusBesovNorm χ ϱ (2 * α)
        (torusDuhamelIntegral
          (fun _ ↦ torusLaplacian (torusParaproduct χ ϱ (u t) X) -
            torusParaproduct χ ϱ (u t) (torusLaplacian X)) t) := by linarith
  have ht_pow0 : 0 ≤ t ^ (α / 2) := Real.rpow_nonneg ht.le _
  have hX0 : 0 ≤ torusBesovNorm χ ϱ α X := torusBesovNorm_nonneg _ _ _ _
  have hξ0 : 0 ≤ torusBesovNorm χ ϱ (α - 2) ξ := torusBesovNorm_nonneg _ _ _ _
  have hu0_0 : 0 ≤ torusBesovNorm χ ϱ α (u 0) := torusBesovNorm_nonneg _ _ _ _
  have hmul_cancel : t ^ (α / 2) * t ^ (-(α / 2)) = 1 := by
    rw [← Real.rpow_add ht, add_neg_cancel, Real.rpow_zero]
  -- Bound each of the 5 weighted terms
  have hb1 : t ^ (α / 2) * torusBesovNorm χ ϱ (2 * α)
      (torusDuhamelIntegral (fun s ↦ torusParaproduct χ ϱ (u s - u t) ξ) t) ≤
      K₃ * (t ^ (α / 2) * (H * torusBesovNorm χ ϱ (α - 2) ξ)) := by
    have ht_le : t ^ (1 + α / 2) + 1 ≤ T ^ (1 + α / 2) + 1 := by
      linarith [Real.rpow_le_rpow ht.le htT (by positivity : (0 : ℝ) ≤ 1 + α / 2)]
    have h1 := mul_le_mul_of_nonneg_left hT1.2 ht_pow0
    have h2 : C_td * (t ^ (1 + α / 2) + 1) ≤ K₃ :=
      mul_le_mul_of_nonneg_left ht_le hC_td.le
    calc t ^ (α / 2) * torusBesovNorm χ ϱ (2 * α) _
        ≤ t ^ (α / 2) * (C_td * (t ^ (1 + α / 2) + 1) * H * torusBesovNorm χ ϱ (α - 2) ξ) := h1
      _ = (C_td * (t ^ (1 + α / 2) + 1)) * (t ^ (α / 2) * (H * torusBesovNorm χ ϱ (α - 2) ξ)) := by
          ring
      _ ≤ K₃ * (t ^ (α / 2) * (H * torusBesovNorm χ ϱ (α - 2) ξ)) :=
          mul_le_mul_of_nonneg_right h2 (by positivity)
  have hb2a : t ^ (α / 2) * torusBesovNorm χ ϱ (2 * α)
      (torusHeatSemigroup t (torusParaproduct χ ϱ (u 0) X)) ≤
      K₁ * (torusBesovNorm χ ϱ α (u 0) * torusBesovNorm χ ϱ α X) := by
    calc t ^ (α / 2) * torusBesovNorm χ ϱ (2 * α) _
        ≤ t ^ (α / 2) * (C_sm * t ^ (-(α / 2)) *
            torusBesovNorm χ ϱ α (torusParaproduct χ ϱ (u 0) X)) :=
          mul_le_mul_of_nonneg_left hT2a.2 ht_pow0
      _ = C_sm * (t ^ (α / 2) * t ^ (-(α / 2))) *
            torusBesovNorm χ ϱ α (torusParaproduct χ ϱ (u 0) X) := by ring
      _ = C_sm * torusBesovNorm χ ϱ α (torusParaproduct χ ϱ (u 0) X) := by
          rw [hmul_cancel, mul_one]
      _ ≤ C_sm * (C_p * torusBesovNorm χ ϱ α (u 0) * torusBesovNorm χ ϱ α X) :=
          mul_le_mul_of_nonneg_left hp0.2 hC_sm.le
      _ = K₁ * (torusBesovNorm χ ϱ α (u 0) * torusBesovNorm χ ϱ α X) := by
          dsimp only [K₁]; ring
  have hb2b : t ^ (α / 2) * torusBesovNorm χ ϱ (2 * α)
      (torusHeatSemigroup t (torusParaproduct χ ϱ (u t - u 0) X)) ≤
      (C_sm * C_r) * (t ^ (α / 2) * (H * torusBesovNorm χ ϱ α X)) := by
    calc t ^ (α / 2) * torusBesovNorm χ ϱ (2 * α) _
        ≤ t ^ (α / 2) * (C_sm * t ^ (-(α / 2)) *
            torusBesovNorm χ ϱ α (torusParaproduct χ ϱ (u t - u 0) X)) :=
          mul_le_mul_of_nonneg_left hT2b.2 ht_pow0
      _ = C_sm * (t ^ (α / 2) * t ^ (-(α / 2))) *
            torusBesovNorm χ ϱ α (torusParaproduct χ ϱ (u t - u 0) X) := by ring
      _ = C_sm * torusBesovNorm χ ϱ α (torusParaproduct χ ϱ (u t - u 0) X) := by
          rw [hmul_cancel, mul_one]
      _ ≤ C_sm * (C_r * (H * t ^ (α / 2)) * torusBesovNorm χ ϱ α X) :=
          mul_le_mul_of_nonneg_left hp_diff.2 hC_sm.le
      _ = (C_sm * C_r) * (t ^ (α / 2) * (H * torusBesovNorm χ ϱ α X)) := by ring
  have hb3 : t ^ (α / 2) * torusBesovNorm χ ϱ (2 * α)
      (torusDuhamelIntegral (fun _ ↦ torusParaproduct χ ϱ (u t) X) t) ≤
      (C_g2 * (T + 1) * ((2 : ℝ) ^ (2 - α) * C_p)) *
        (t ^ (α / 2) * (M * torusBesovNorm χ ϱ α X)) := by
    have ht1 : t + 1 ≤ T + 1 := by linarith
    have h1 := mul_le_mul_of_nonneg_left hT3.2 ht_pow0
    calc t ^ (α / 2) * torusBesovNorm χ ϱ (2 * α) _
        ≤ t ^ (α / 2) * (C_g2 * (t + 1) *
            ((2 : ℝ) ^ (2 - α) * C_p * M * torusBesovNorm χ ϱ α X)) := h1
      _ ≤ t ^ (α / 2) * (C_g2 * (T + 1) *
            ((2 : ℝ) ^ (2 - α) * C_p * M * torusBesovNorm χ ϱ α X)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left ht1 hC_g2.le) (by positivity)) ht_pow0
      _ = _ := by ring
  have hb4 : t ^ (α / 2) * torusBesovNorm χ ϱ (2 * α)
      (torusDuhamelIntegral
        (fun _ ↦ torusLaplacian (torusParaproduct χ ϱ (u t) X) -
          torusParaproduct χ ϱ (u t) (torusLaplacian X)) t) ≤
      (C_g2 * (T + 1) * C_lc) * (t ^ (α / 2) * (M * torusBesovNorm χ ϱ α X)) := by
    have ht1 : t + 1 ≤ T + 1 := by linarith
    have h1 := mul_le_mul_of_nonneg_left hT4.2 ht_pow0
    calc t ^ (α / 2) * torusBesovNorm χ ϱ (2 * α) _
        ≤ t ^ (α / 2) * (C_g2 * (t + 1) * (C_lc * M * torusBesovNorm χ ϱ α X)) := h1
      _ ≤ t ^ (α / 2) * (C_g2 * (T + 1) * (C_lc * M * torusBesovNorm χ ϱ α X)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left ht1 hC_g2.le) (by positivity)) ht_pow0
      _ = _ := by ring
  have htot := mul_le_mul_of_nonneg_left hsum_norm ht_pow0
  have hK1 : K₁ * (torusBesovNorm χ ϱ α (u 0) * torusBesovNorm χ ϱ α X) ≤
      C * (torusBesovNorm χ ϱ α (u 0) * torusBesovNorm χ ϱ α X) :=
    mul_le_mul_of_nonneg_right (by dsimp only [C]; linarith [(by positivity : 0 ≤ K₂ + K₃)])
      (mul_nonneg hu0_0 hX0)
  have hK2 : (C_sm * C_r) * (t ^ (α / 2) * (H * torusBesovNorm χ ϱ α X)) +
      (C_g2 * (T + 1) * ((2 : ℝ) ^ (2 - α) * C_p)) *
        (t ^ (α / 2) * (M * torusBesovNorm χ ϱ α X)) +
      (C_g2 * (T + 1) * C_lc) * (t ^ (α / 2) * (M * torusBesovNorm χ ϱ α X)) ≤
      C * (t ^ (α / 2) * ((M + H) * torusBesovNorm χ ϱ α X)) := by
    have ha1 : C_sm * C_r ≤ K₂ := by
      dsimp only [K₂]; linarith [(by positivity :
        0 ≤ C_g2 * (T + 1) * ((2 : ℝ) ^ (2 - α) * C_p + C_lc))]
    have ha2 : C_g2 * (T + 1) * ((2 : ℝ) ^ (2 - α) * C_p) + C_g2 * (T + 1) * C_lc ≤ K₂ := by
      dsimp only [K₂]; linarith [(by positivity : 0 ≤ C_sm * C_r)]
    have hK2C : K₂ ≤ C := by
      dsimp only [C]; linarith [(by positivity : 0 ≤ K₁), (by positivity : 0 ≤ K₃)]
    have hnnH : 0 ≤ t ^ (α / 2) * (H * torusBesovNorm χ ϱ α X) := by positivity
    have hnnM : 0 ≤ t ^ (α / 2) * (M * torusBesovNorm χ ϱ α X) := by positivity
    have h1 := mul_le_mul_of_nonneg_right (ha1.trans hK2C) hnnH
    have h2 := mul_le_mul_of_nonneg_right (ha2.trans hK2C) hnnM
    linarith
  have hK3 : K₃ * (t ^ (α / 2) * (H * torusBesovNorm χ ϱ (α - 2) ξ)) ≤
      C * (t ^ (α / 2) * (H * torusBesovNorm χ ϱ (α - 2) ξ)) :=
    mul_le_mul_of_nonneg_right (by dsimp only [C]; linarith [(by positivity : 0 ≤ K₁ + K₂)])
      (by positivity)
  linarith

end CommutatorBounds

/-! ### Section 3: $\mathcal{C}^{2\alpha}$ Continuity of the Duhamel–Paraproduct Commutator -/

section CommutatorContinuity

/-- **$\mathcal{C}^{2\alpha}$ continuity of the Duhamel–paraproduct commutator on $(0, T]$**:
if $u$ is $\mathcal{C}^\alpha$-continuous and bounded on $(0, T]$, and locally
$\mathcal{C}^\gamma_t L^\infty$ with $\gamma > \alpha / 2$ on every compact subinterval
$[\varepsilon_0, T] \subset (0, T]$, then $t \mapsto I(u \prec \xi)(t) - u(t) \prec X$ is
continuous in $\mathcal{C}^{2\alpha}$ on $(0, T]$. -/
theorem isContOnTorusBesov_duhamel_paraproduct_comm_Ioc {χ ϱ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hLP : IsDyadicLPPartition 2 χ ϱ) {α T M : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hT : 0 < T) (hM : 0 ≤ M)
    {ξ : TorusDistribution 2}
    (hξ : MemTorusBesovHolder χ ϱ (α - 2) ξ)
    (hX : MemTorusBesovHolder χ ϱ α (torusBesselInv ξ))
    {u : ℝ → TorusDistribution 2}
    (hu_cont : IsContOnTorusBesov χ ϱ α (Set.Ioc 0 T) u)
    (hu_bd : ∀ s ∈ Set.Ioc 0 T, torusBesovNorm χ ϱ α (u s) ≤ M)
    (hloc_lip : ∀ ε₀ : ℝ, 0 < ε₀ → ε₀ < T →
      ∃ γ K : ℝ, α / 2 < γ ∧ 0 ≤ K ∧
        ∀ s ∈ Set.Icc ε₀ T, ∀ t ∈ Set.Icc ε₀ T, ∀ y : UnitAddTorus (Fin 2),
          ‖torusContinuousRep χ ϱ (u s - u t) y‖ ≤ K * |s - t| ^ γ) :
    IsContOnTorusBesov χ ϱ (2 * α) (Set.Ioc 0 T)
      (fun t ↦ torusDuhamelIntegral (fun s ↦ torusParaproduct χ ϱ (u s) ξ) t -
        torusParaproduct χ ϱ (u t) (torusBesselInv ξ)) := by
  let X := torusBesselInv ξ
  let w : ℝ → TorusDistribution 2 := fun s ↦ torusParaproduct χ ϱ (u s) ξ
  let F : ℝ → TorusDistribution 2 := fun t ↦ torusDuhamelIntegral w t - torusParaproduct χ ϱ (u t) X
  obtain ⟨C_pα, hC_pα, hParaα⟩ := exists_paraproduct_pos_const hLP hα0 α
  obtain ⟨C_pξ, hC_pξ, hParaξ⟩ := exists_paraproduct_pos_const hLP hα0 (α - 2)
  obtain ⟨C_td, hC_td, hTD⟩ := exists_duhamel_time_diff_paraproduct_const hLP hα0 hα1
  obtain ⟨C_g2, hC_g2, hG2⟩ := exists_duhamel_schauder_gain2_const
  obtain ⟨C_lc, hC_lc, hLC⟩ := exists_laplacian_paraproduct_comm_const hLP hα1
  obtain ⟨C_sm, hC_sm, hSm⟩ := exists_heat_smoothing_const (γ := α + 2) (T := T) (by linarith) hT
  have hξ0 : 0 ≤ torusBesovNorm χ ϱ (α - 2) ξ := torusBesovNorm_nonneg _ _ _ _
  have hX0 : 0 ≤ torusBesovNorm χ ϱ α X := torusBesovNorm_nonneg _ _ _ _
  -- Continuity and uniform bound of `w(s) = u(s) ≺ ξ` in `C^(α - 2)` on `(0, T]`
  have hw_cont : IsContOnTorusBesov χ ϱ (α - 2) (Set.Ioc 0 T) w := by
    refine ⟨fun s hs ↦ (hParaξ (hu_cont.1 s hs) hξ).1, fun s₀ hs₀ ↦ ?_⟩
    refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ torusBesovNorm_nonneg _ _ _ _)
      (Filter.eventually_of_mem self_mem_nhdsWithin fun s hs ↦ ?_)
      (by simpa only [mul_zero] using
        ((hu_cont.2 s₀ hs₀).const_mul (C_pξ * torusBesovNorm χ ϱ (α - 2) ξ)))
    dsimp only [w]
    rw [← torusParaproduct_sub_left hLP (hu_cont.1 s hs) (hu_cont.1 s₀ hs₀) hξ]
    exact (hParaξ ((hu_cont.1 s hs).sub (hu_cont.1 s₀ hs₀)) hξ).2.trans_eq (by ring)
  let M_w : ℝ := C_pξ * M * torusBesovNorm χ ϱ (α - 2) ξ
  have hM_w : 0 ≤ M_w := by positivity
  have hw_bd : ∀ s ∈ Set.Ioc 0 T, torusBesovNorm χ ϱ (α - 2) (w s) ≤ M_w * s ^ (-(0 : ℝ)) := by
    intro s hs
    simp only [neg_zero, Real.rpow_zero, mul_one]
    exact (hParaξ (hu_cont.1 s hs) hξ).2.trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hu_bd s hs) hC_pξ.le) hξ0)
  have hhas : ∀ t ∈ Set.Ioc 0 T, HasTorusDuhamelIntegral w t := fun t ht ↦
    hasTorusDuhamelIntegral_of_cont_weighted hLP (γ := 0) zero_lt_one ht.1.le hM_w
      (hw_cont.mono_set (Set.Ioc_subset_Ioc_right ht.2))
      (fun s hs ↦ hw_bd s ⟨hs.1, hs.2.trans ht.2⟩)
  have hI_cont : IsContOnTorusBesov χ ϱ (α - 2) (Set.Ioc 0 T) (torusDuhamelIntegral w) := by
    have h := isContOnTorusBesov_duhamel_Ioc_weighted hLP (γ := 0) (δ := 0)
      le_rfl zero_lt_one le_rfl two_pos hT hM_w hw_cont hw_bd
    simpa only [add_zero] using h
  -- Exact `η`-splitting of `F(t)` for any `t ∈ (0, T]` and `0 < η < t`
  have hsplit_F : ∀ {t η : ℝ}, t ∈ Set.Ioc 0 T → 0 < η → η < t →
      HasTorusDuhamelIntegral (fun s ↦ torusParaproduct χ ϱ (u ((t - η) + s) - u t) ξ) η ∧
      F t =
        torusHeatSemigroup η (torusDuhamelIntegral w (t - η) - torusParaproduct χ ϱ (u t) X) +
        torusDuhamelIntegral (fun _ : ℝ ↦ torusParaproduct χ ϱ (u t) X) η +
        torusDuhamelIntegral
          (fun _ : ℝ ↦ torusLaplacian (torusParaproduct χ ϱ (u t) X) -
            torusParaproduct χ ϱ (u t) (torusLaplacian X)) η +
        torusDuhamelIntegral (fun s ↦ torusParaproduct χ ϱ (u ((t - η) + s) - u t) ξ) η := by
    intro t η ht hη hηt
    have htη : t - η ∈ Set.Ioc 0 T := ⟨by linarith, by linarith [ht.2]⟩
    have hsh : HasTorusDuhamelIntegral (fun s ↦ w ((t - η) + s)) η :=
      hasTorusDuhamelIntegral_shift hLP (γ := 0) le_rfl zero_lt_one htη.1.le hη.le hM_w
        (hw_cont.mono_set (Set.Ioc_subset_Ioc_right (by linarith [ht.2])))
        (fun s hs ↦ hw_bd s ⟨hs.1, by linarith [hs.2, ht.2]⟩)
    have hcat := torusDuhamelIntegral_add_time htη.1.le hη.le
      (by simpa only [sub_add_cancel] using hhas t ht) (hhas (t - η) htη) hsh
    rw [sub_add_cancel] at hcat
    have hcomm_sh := torusDuhamelIntegral_paraproduct_comm_eq hLP hα0 hα1 hη.le hξ hX
      (u := fun s ↦ u ((t - η) + s))
      (fun s hs ↦ hu_cont.1 ((t - η) + s) ⟨by linarith [htη.1, hs.1], by linarith [hs.2, ht.2]⟩)
      (by simpa only [sub_add_cancel] using hu_cont.1 t ht) hsh
    simp only [sub_add_cancel] at hcomm_sh
    refine ⟨hcomm_sh.1, ?_⟩
    dsimp only [F]
    rw [hcat, torusHeatSemigroup_sub]
    have hsub_eq : torusDuhamelIntegral (fun s ↦ w ((t - η) + s)) η -
        torusParaproduct χ ϱ (u t) X =
        torusDuhamelIntegral (fun s ↦ torusParaproduct χ ϱ (u ((t - η) + s) - u t) ξ) η -
        torusHeatSemigroup η (torusParaproduct χ ϱ (u t) X) +
        torusDuhamelIntegral (fun _ : ℝ ↦ torusParaproduct χ ϱ (u t) X) η +
        torusDuhamelIntegral
          (fun _ : ℝ ↦ torusLaplacian (torusParaproduct χ ϱ (u t) X) -
            torusParaproduct χ ϱ (u t) (torusLaplacian X)) η := hcomm_sh.2
    calc torusHeatSemigroup η (torusDuhamelIntegral w (t - η)) +
            torusDuhamelIntegral (fun s ↦ w ((t - η) + s)) η - torusParaproduct χ ϱ (u t) X
        = torusHeatSemigroup η (torusDuhamelIntegral w (t - η)) +
            (torusDuhamelIntegral (fun s ↦ w ((t - η) + s)) η - torusParaproduct χ ϱ (u t) X) := by
          abel
      _ = _ := by rw [hsub_eq]; abel
  -- Membership `F(t) ∈ C^(2α)` at every `t ∈ (0, T]`
  have hmem : ∀ t ∈ Set.Ioc 0 T, MemTorusBesovHolder χ ϱ (2 * α) (F t) := by
    intro t ht
    obtain ⟨γ, K, hγα, hK, hlip⟩ := hloc_lip (t / 2) (half_pos ht.1) (by linarith [ht.1, ht.2])
    let η : ℝ := t / 2
    have hη : 0 < η := half_pos ht.1
    have hηt : η < t := half_lt_self ht.1
    have hηT : η ≤ T := by dsimp only [η]; linarith [ht.2]
    have hsp := hsplit_F ht hη hηt
    rw [hsp.2]
    have hconst := torusDuhamelIntegral_const_paraproduct_eq hLP hα0 hα1 hη.le (hu_cont.1 t ht) hX
    have h1 := (hSm hLP (α - 2) hη hηT
      ((hI_cont.1 (t - η) ⟨by linarith, by linarith [ht.2]⟩).sub
        ((hParaα (hu_cont.1 t ht) hX).1.mono (by linarith)))).1
    rw [show (α - 2) + (α + 2) = 2 * α by ring] at h1
    have h2 := (hG2 hLP (2 * α - 2) hη.le (torusBesovNorm_nonneg _ _ _ _) hconst.2.1
      (fun _ _ ↦ ⟨(hParaα (hu_cont.1 t ht) hX).1.mono (by linarith), le_rfl⟩)).1
    rw [show (2 * α - 2) + 2 = 2 * α by ring] at h2
    have h3 := (hG2 hLP (2 * α - 2) hη.le (torusBesovNorm_nonneg _ _ _ _) hconst.2.2.1
      (fun _ _ ↦ ⟨(hLC (hu_cont.1 t ht) hX).1, le_rfl⟩)).1
    rw [show (2 * α - 2) + 2 = 2 * α by ring] at h3
    have h4 := (hTD hη.le (mul_nonneg hK (Real.rpow_nonneg hη.le _)) hξ
      (fun s hs ↦ (hu_cont.1 ((t - η) + s) ⟨by linarith [hs.1], by linarith [hs.2, ht.2]⟩).sub
        (hu_cont.1 t ht))
      (fun s hs y ↦ by
        have hs1 : (t - η) + s ∈ Set.Icc (t / 2) T :=
          ⟨by dsimp only [η]; linarith [hs.1], by linarith [hs.2, ht.2]⟩
        have hs2 : t ∈ Set.Icc (t / 2) T := ⟨by linarith [ht.1], ht.2⟩
        have hb := hlip _ hs1 _ hs2 y
        have habs : |(t - η) + s - t| = η - s := by
          rw [show (t - η) + s - t = -(η - s) by ring, abs_neg, abs_of_nonneg (sub_nonneg.mpr hs.2)]
        rw [habs] at hb
        have hpow : (η - s) ^ γ ≤ η ^ (γ - α / 2) * (η - s) ^ (α / 2) := by
          have hsub0 : 0 ≤ η - s := sub_nonneg.mpr hs.2
          have hsub_le : η - s ≤ η := by linarith [hs.1]
          rcases eq_or_lt_of_le hsub0 with h0 | hpos
          · rw [← h0, Real.zero_rpow (by linarith), Real.zero_rpow (by linarith), mul_zero]
          · conv_lhs => rw [show γ = (γ - α / 2) + α / 2 by ring]
            rw [Real.rpow_add hpos]
            exact mul_le_mul_of_nonneg_right
              (Real.rpow_le_rpow hpos.le hsub_le (by linarith)) (Real.rpow_nonneg hpos.le _)
        exact hb.trans ((mul_le_mul_of_nonneg_left hpow hK).trans_eq (by ring)))
      hsp.1).1
    exact ((h1.add h2).add h3).add h4
  -- Continuity of `F` at every `t₀ ∈ (0, T]`
  refine ⟨hmem, fun t₀ ht₀ ↦ ?_⟩
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨γ, K, hγα, hK, hlip⟩ :=
    hloc_lip (t₀ / 4) (by linarith [ht₀.1]) (by linarith [ht₀.1, ht₀.2])
  have hγ_diff : 0 < γ - α / 2 := sub_pos.mpr hγα
  -- Choose `η ∈ (0, t₀ / 4]` small enough that the tail term `B_η` has `C^(2α)` norm `< ε / 3`
  let K_tail : ℝ := C_td * (T ^ (1 + α / 2) + 1) * K * torusBesovNorm χ ϱ (α - 2) ξ + 1
  have hK_tail : 0 < K_tail := by positivity
  let η : ℝ := min (t₀ / 4) ((ε / (4 * K_tail)) ^ ((γ - α / 2)⁻¹))
  have hη : 0 < η := lt_min (by linarith [ht₀.1]) (Real.rpow_pos_of_pos (by positivity) _)
  have hη_q : η ≤ t₀ / 4 := min_le_left _ _
  have hη_pow : η ^ (γ - α / 2) ≤ ε / (4 * K_tail) := by
    have h1 := Real.rpow_le_rpow hη.le (min_le_right _ _) hγ_diff.le
    rwa [← Real.rpow_mul (by positivity), inv_mul_cancel₀ hγ_diff.ne', Real.rpow_one] at h1
  have hηT : η ≤ T := by linarith [ht₀.2]
  have ht0η_mem : t₀ - η ∈ Set.Ioc 0 T := ⟨by linarith [ht₀.1], by linarith [ht₀.2]⟩
  -- Uniform bound `< ε / 3` on `B_η(t)` for all `t ∈ [t₀ / 2, T]`
  have hB_bd : ∀ t ∈ Set.Ioc 0 T, t₀ / 2 ≤ t →
      ∀ hhas_b : HasTorusDuhamelIntegral
        (fun s ↦ torusParaproduct χ ϱ (u ((t - η) + s) - u t) ξ) η,
      MemTorusBesovHolder χ ϱ (2 * α)
        (torusDuhamelIntegral (fun s ↦ torusParaproduct χ ϱ (u ((t - η) + s) - u t) ξ) η) ∧
      torusBesovNorm χ ϱ (2 * α)
        (torusDuhamelIntegral (fun s ↦ torusParaproduct χ ϱ (u ((t - η) + s) - u t) ξ) η) ≤
        ε / 4 := fun t ht ht_lo hhas_b ↦ by
    have htd := hTD hη.le (mul_nonneg hK (Real.rpow_nonneg hη.le _)) hξ
      (fun s hs ↦
        (hu_cont.1 ((t - η) + s) ⟨by linarith [ht₀.1, hs.1], by linarith [hs.2, ht.2]⟩).sub
        (hu_cont.1 t ht))
      (fun s hs y ↦ by
        have hs1 : (t - η) + s ∈ Set.Icc (t₀ / 4) T :=
          ⟨by linarith [ht₀.1, hs.1], by linarith [hs.2, ht.2]⟩
        have hs2 : t ∈ Set.Icc (t₀ / 4) T := ⟨by linarith [ht₀.1], ht.2⟩
        have hb := hlip _ hs1 _ hs2 y
        have habs : |(t - η) + s - t| = η - s := by
          rw [show (t - η) + s - t = -(η - s) by ring, abs_neg, abs_of_nonneg (sub_nonneg.mpr hs.2)]
        rw [habs] at hb
        have hpow : (η - s) ^ γ ≤ η ^ (γ - α / 2) * (η - s) ^ (α / 2) := by
          have hsub0 : 0 ≤ η - s := sub_nonneg.mpr hs.2
          have hsub_le : η - s ≤ η := by linarith [hs.1]
          rcases eq_or_lt_of_le hsub0 with h0 | hpos
          · rw [← h0, Real.zero_rpow (by linarith), Real.zero_rpow (by linarith), mul_zero]
          · conv_lhs => rw [show γ = (γ - α / 2) + α / 2 by ring]
            rw [Real.rpow_add hpos]
            exact mul_le_mul_of_nonneg_right
              (Real.rpow_le_rpow hpos.le hsub_le hγ_diff.le) (Real.rpow_nonneg hpos.le _)
        exact hb.trans ((mul_le_mul_of_nonneg_left hpow hK).trans_eq (by ring)))
      hhas_b
    refine ⟨htd.1, ?_⟩
    have hη_t : η ^ (1 + α / 2) + 1 ≤ T ^ (1 + α / 2) + 1 := by
      linarith [Real.rpow_le_rpow hη.le hηT (by positivity : (0 : ℝ) ≤ 1 + α / 2)]
    have hK_le : C_td * (η ^ (1 + α / 2) + 1) * K * torusBesovNorm χ ϱ (α - 2) ξ ≤ K_tail := by
      have h1 : C_td * (η ^ (1 + α / 2) + 1) ≤ C_td * (T ^ (1 + α / 2) + 1) :=
        mul_le_mul_of_nonneg_left hη_t hC_td.le
      have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 hK) hξ0
      dsimp only [K_tail]; linarith
    calc torusBesovNorm χ ϱ (2 * α) _
        ≤ C_td * (η ^ (1 + α / 2) + 1) * (K * η ^ (γ - α / 2)) *
            torusBesovNorm χ ϱ (α - 2) ξ := htd.2
      _ = (C_td * (η ^ (1 + α / 2) + 1) * K * torusBesovNorm χ ϱ (α - 2) ξ) *
            η ^ (γ - α / 2) := by ring
      _ ≤ K_tail * (ε / (4 * K_tail)) :=
          mul_le_mul hK_le hη_pow (Real.rpow_nonneg hη.le _) hK_tail.le
      _ = ε / 4 := by field_simp [hK_tail.ne']
  -- Now pick `δ` so the smooth part `G_η(t) - G_η(t₀)` has `C^(2α)` norm `< ε / 2`
  let C_smη : ℝ := C_sm * η ^ (-((α + 2) / 2))
  have hC_smη : 0 < C_smη := by positivity
  let K_u : ℝ := (C_smη * (2 : ℝ) ^ 2 * C_pα +
      C_g2 * (η + 1) * ((2 : ℝ) ^ (2 - α) * C_pα + C_lc)) * torusBesovNorm χ ϱ α X + 1
  have hK_u : 0 < K_u := by positivity
  obtain ⟨δ₁, hδ₁, hI_ball⟩ := (Metric.tendsto_nhdsWithin_nhds.mp
    (hI_cont.2 (t₀ - η) ht0η_mem)) (ε / (4 * C_smη)) (by positivity)
  obtain ⟨δ₂, hδ₂, hu_ball⟩ := (Metric.tendsto_nhdsWithin_nhds.mp
    (hu_cont.2 t₀ ht₀)) (ε / (4 * K_u)) (by positivity)
  refine ⟨min (t₀ / 4) (min δ₁ δ₂), lt_min (by linarith [ht₀.1]) (lt_min hδ₁ hδ₂),
    fun t ht hdt ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (torusBesovNorm_nonneg _ _ _ _)]
  rw [Real.dist_eq] at hdt
  have hdt_q : |t - t₀| < t₀ / 4 := lt_of_lt_of_le hdt (min_le_left _ _)
  have hdt_1 : |t - t₀| < δ₁ := lt_of_lt_of_le hdt ((min_le_right _ _).trans (min_le_left _ _))
  have hdt_2 : |t - t₀| < δ₂ := lt_of_lt_of_le hdt ((min_le_right _ _).trans (min_le_right _ _))
  have ht_lo : t₀ / 2 ≤ t := by rw [abs_lt] at hdt_q; linarith [ht₀.1]
  have hη_lt_t : η < t := by linarith [ht₀.1]
  have hη_lt_t0 : η < t₀ := by linarith [ht₀.1]
  have htη_mem : t - η ∈ Set.Ioc 0 T := ⟨by linarith, by linarith [ht.2]⟩
  have hsp_t := hsplit_F ht hη hη_lt_t
  have hsp_0 := hsplit_F ht₀ hη hη_lt_t0
  have hBt := hB_bd t ht ht_lo hsp_t.1
  have hB0 := hB_bd t₀ ht₀ (by linarith [ht₀.1]) hsp_0.1
  -- Rewrite `F(t) - F(t₀)` into 5 bounded pieces
  have hdu_mem : MemTorusBesovHolder χ ϱ α (u t - u t₀) := (hu_cont.1 t ht).sub (hu_cont.1 t₀ ht₀)
  have hconst_t := torusDuhamelIntegral_const_paraproduct_eq hLP hα0 hα1 hη.le (hu_cont.1 t ht) hX
  have hconst_0 := torusDuhamelIntegral_const_paraproduct_eq hLP hα0 hα1 hη.le (hu_cont.1 t₀ ht₀) hX
  have hconst_d := torusDuhamelIntegral_const_paraproduct_eq hLP hα0 hα1 hη.le hdu_mem hX
  have hpara_sub : torusParaproduct χ ϱ (u t) X - torusParaproduct χ ϱ (u t₀) X =
      torusParaproduct χ ϱ (u t - u t₀) X :=
    (torusParaproduct_sub_left hLP (hu_cont.1 t ht) (hu_cont.1 t₀ ht₀) hX).symm
  have hcomm_sub :
      (torusLaplacian (torusParaproduct χ ϱ (u t) X) -
        torusParaproduct χ ϱ (u t) (torusLaplacian X)) -
      (torusLaplacian (torusParaproduct χ ϱ (u t₀) X) -
        torusParaproduct χ ϱ (u t₀) (torusLaplacian X)) =
      torusLaplacian (torusParaproduct χ ϱ (u t - u t₀) X) -
        torusParaproduct χ ϱ (u t - u t₀) (torusLaplacian X) := by
    obtain ⟨_, _, hLap⟩ := exists_memTorusBesovHolder_laplacian_const
    rw [← hpara_sub, torusLaplacian_sub,
      torusParaproduct_sub_left hLP (hu_cont.1 t ht) (hu_cont.1 t₀ ht₀) (hLap hLP α hX).1]
    abel
  have hF_diff : F t - F t₀ =
      torusHeatSemigroup η (torusDuhamelIntegral w (t - η) - torusDuhamelIntegral w (t₀ - η)) -
      torusHeatSemigroup η (torusParaproduct χ ϱ (u t - u t₀) X) +
      torusDuhamelIntegral (fun _ : ℝ ↦ torusParaproduct χ ϱ (u t - u t₀) X) η +
      torusDuhamelIntegral
        (fun _ : ℝ ↦ torusLaplacian (torusParaproduct χ ϱ (u t - u t₀) X) -
          torusParaproduct χ ϱ (u t - u t₀) (torusLaplacian X)) η +
      (torusDuhamelIntegral (fun s ↦ torusParaproduct χ ϱ (u ((t - η) + s) - u t) ξ) η -
        torusDuhamelIntegral (fun s ↦ torusParaproduct χ ϱ (u ((t₀ - η) + s) - u t₀) ξ) η) := by
    rw [hsp_t.2, hsp_0.2]
    have hD1 : torusDuhamelIntegral (fun _ ↦ torusParaproduct χ ϱ (u t) X) η -
        torusDuhamelIntegral (fun _ ↦ torusParaproduct χ ϱ (u t₀) X) η =
        torusDuhamelIntegral (fun _ ↦ torusParaproduct χ ϱ (u t - u t₀) X) η := by
      rw [← torusDuhamelIntegral_sub hconst_t.2.1 hconst_0.2.1]
      congr 1; funext _; exact hpara_sub
    have hD2 : torusDuhamelIntegral
          (fun _ ↦ torusLaplacian (torusParaproduct χ ϱ (u t) X) -
            torusParaproduct χ ϱ (u t) (torusLaplacian X)) η -
        torusDuhamelIntegral
          (fun _ ↦ torusLaplacian (torusParaproduct χ ϱ (u t₀) X) -
            torusParaproduct χ ϱ (u t₀) (torusLaplacian X)) η =
        torusDuhamelIntegral
          (fun _ ↦ torusLaplacian (torusParaproduct χ ϱ (u t - u t₀) X) -
            torusParaproduct χ ϱ (u t - u t₀) (torusLaplacian X)) η := by
      rw [← torusDuhamelIntegral_sub hconst_t.2.2.1 hconst_0.2.2.1]
      congr 1; funext _; exact hcomm_sub
    have hH1 :
        torusHeatSemigroup η (torusDuhamelIntegral w (t - η) - torusParaproduct χ ϱ (u t) X) -
        torusHeatSemigroup η (torusDuhamelIntegral w (t₀ - η) - torusParaproduct χ ϱ (u t₀) X) =
        torusHeatSemigroup η (torusDuhamelIntegral w (t - η) - torusDuhamelIntegral w (t₀ - η)) -
        torusHeatSemigroup η (torusParaproduct χ ϱ (u t - u t₀) X) := by
      rw [torusHeatSemigroup_sub, torusHeatSemigroup_sub, torusHeatSemigroup_sub, ← hpara_sub,
        torusHeatSemigroup_sub]
      abel
    calc _ = (torusHeatSemigroup η (torusDuhamelIntegral w (t - η) - torusParaproduct χ ϱ (u t) X) -
                torusHeatSemigroup η
                  (torusDuhamelIntegral w (t₀ - η) - torusParaproduct χ ϱ (u t₀) X)) +
              (torusDuhamelIntegral (fun _ ↦ torusParaproduct χ ϱ (u t) X) η -
                torusDuhamelIntegral (fun _ ↦ torusParaproduct χ ϱ (u t₀) X) η) +
              (torusDuhamelIntegral
                  (fun _ ↦ torusLaplacian (torusParaproduct χ ϱ (u t) X) -
                    torusParaproduct χ ϱ (u t) (torusLaplacian X)) η -
                torusDuhamelIntegral
                  (fun _ ↦ torusLaplacian (torusParaproduct χ ϱ (u t₀) X) -
                    torusParaproduct χ ϱ (u t₀) (torusLaplacian X)) η) +
              (torusDuhamelIntegral (fun s ↦ torusParaproduct χ ϱ (u ((t - η) + s) - u t) ξ) η -
                torusDuhamelIntegral
                  (fun s ↦ torusParaproduct χ ϱ (u ((t₀ - η) + s) - u t₀) ξ) η) := by abel
      _ = _ := by rw [hH1, hD1, hD2]
  -- Bound the 4 non-tail pieces
  have hP1 := hSm hLP (α - 2) hη hηT
    ((hI_cont.1 (t - η) htη_mem).sub (hI_cont.1 (t₀ - η) ht0η_mem))
  rw [show (α - 2) + (α + 2) = 2 * α by ring] at hP1
  have hP1_lt : torusBesovNorm χ ϱ (2 * α)
      (torusHeatSemigroup η (torusDuhamelIntegral w (t - η) - torusDuhamelIntegral w (t₀ - η))) <
      ε / 4 := by
    have hd : dist (t - η) (t₀ - η) < δ₁ := by
      rw [Real.dist_eq, show (t - η) - (t₀ - η) = t - t₀ by ring]; exact hdt_1
    have hlt := hI_ball htη_mem hd
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (torusBesovNorm_nonneg _ _ _ _)] at hlt
    calc torusBesovNorm χ ϱ (2 * α) _
        ≤ C_smη * torusBesovNorm χ ϱ (α - 2)
            (torusDuhamelIntegral w (t - η) - torusDuhamelIntegral w (t₀ - η)) := hP1.2
      _ < C_smη * (ε / (4 * C_smη)) := mul_lt_mul_of_pos_left hlt hC_smη
      _ = ε / 4 := by field_simp [hC_smη.ne']
  have hdu_lt : torusBesovNorm χ ϱ α (u t - u t₀) < ε / (4 * K_u) := by
    have hlt := hu_ball ht (by rwa [Real.dist_eq])
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (torusBesovNorm_nonneg _ _ _ _)] at hlt
  have hduX := hParaα hdu_mem hX
  have hP2 := hSm hLP (α - 2) hη hηT (hduX.1.mono (by linarith))
  rw [show (α - 2) + (α + 2) = 2 * α by ring] at hP2
  have hP2_bd : torusBesovNorm χ ϱ (2 * α)
      (torusHeatSemigroup η (torusParaproduct χ ϱ (u t - u t₀) X)) ≤
      (C_smη * (2 : ℝ) ^ 2 * C_pα * torusBesovNorm χ ϱ α X) *
        torusBesovNorm χ ϱ α (u t - u t₀) := by
    have hm := torusBesovNorm_le_of_le (by linarith : α - 2 ≤ α) hduX.1
    rw [show α - (α - 2) = (2 : ℝ) by ring, Real.rpow_two] at hm
    calc torusBesovNorm χ ϱ (2 * α) _
        ≤ C_smη * torusBesovNorm χ ϱ (α - 2) (torusParaproduct χ ϱ (u t - u t₀) X) := hP2.2
      _ ≤ C_smη * ((2 : ℝ) ^ 2 * torusBesovNorm χ ϱ α (torusParaproduct χ ϱ (u t - u t₀) X)) :=
          mul_le_mul_of_nonneg_left hm hC_smη.le
      _ ≤ C_smη * ((2 : ℝ) ^ 2 * (C_pα * torusBesovNorm χ ϱ α (u t - u t₀) *
            torusBesovNorm χ ϱ α X)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hduX.2 (by positivity)) hC_smη.le
      _ = _ := by ring
  have hduX_lo : torusBesovNorm χ ϱ (2 * α - 2) (torusParaproduct χ ϱ (u t - u t₀) X) ≤
      (2 : ℝ) ^ (2 - α) * C_pα * torusBesovNorm χ ϱ α (u t - u t₀) * torusBesovNorm χ ϱ α X := by
    have hm := torusBesovNorm_le_of_le (by linarith : 2 * α - 2 ≤ α) hduX.1
    rw [show α - (2 * α - 2) = 2 - α by ring] at hm
    exact hm.trans ((mul_le_mul_of_nonneg_left hduX.2 (by positivity)).trans_eq (by ring))
  have hP3 := hG2 hLP (2 * α - 2) hη.le
    (mul_nonneg (mul_nonneg (mul_nonneg (by positivity) hC_pα.le)
      (torusBesovNorm_nonneg _ _ _ _)) hX0)
    hconst_d.2.1 (fun _ _ ↦ ⟨hduX.1.mono (by linarith), hduX_lo⟩)
  rw [show (2 * α - 2) + 2 = 2 * α by ring] at hP3
  have hlc_d := hLC hdu_mem hX
  have hP4 := hG2 hLP (2 * α - 2) hη.le
    (mul_nonneg (mul_nonneg hC_lc.le (torusBesovNorm_nonneg _ _ _ _)) hX0)
    hconst_d.2.2.1 (fun _ _ ↦ ⟨hlc_d.1, hlc_d.2⟩)
  rw [show (2 * α - 2) + 2 = 2 * α by ring] at hP4
  have hP234_lt :
      torusBesovNorm χ ϱ (2 * α) (torusHeatSemigroup η (torusParaproduct χ ϱ (u t - u t₀) X)) +
      torusBesovNorm χ ϱ (2 * α)
        (torusDuhamelIntegral (fun _ ↦ torusParaproduct χ ϱ (u t - u t₀) X) η) +
      torusBesovNorm χ ϱ (2 * α)
        (torusDuhamelIntegral
          (fun _ ↦ torusLaplacian (torusParaproduct χ ϱ (u t - u t₀) X) -
            torusParaproduct χ ϱ (u t - u t₀) (torusLaplacian X)) η) < ε / 4 := by
    have hsum_le :
        torusBesovNorm χ ϱ (2 * α) (torusHeatSemigroup η (torusParaproduct χ ϱ (u t - u t₀) X)) +
        torusBesovNorm χ ϱ (2 * α)
          (torusDuhamelIntegral (fun _ ↦ torusParaproduct χ ϱ (u t - u t₀) X) η) +
        torusBesovNorm χ ϱ (2 * α)
          (torusDuhamelIntegral
            (fun _ ↦ torusLaplacian (torusParaproduct χ ϱ (u t - u t₀) X) -
              torusParaproduct χ ϱ (u t - u t₀) (torusLaplacian X)) η) ≤
        K_u * torusBesovNorm χ ϱ α (u t - u t₀) := by
      have h1 : (C_smη * (2 : ℝ) ^ 2 * C_pα +
          C_g2 * (η + 1) * ((2 : ℝ) ^ (2 - α) * C_pα + C_lc)) * torusBesovNorm χ ϱ α X ≤ K_u := by
        dsimp only [K_u]; linarith
      have h2 := mul_le_mul_of_nonneg_right h1 (torusBesovNorm_nonneg χ ϱ α (u t - u t₀))
      linarith [hP2_bd, hP3.2, hP4.2]
    calc _ ≤ K_u * torusBesovNorm χ ϱ α (u t - u t₀) := hsum_le
      _ < K_u * (ε / (4 * K_u)) := mul_lt_mul_of_pos_left hdu_lt hK_u
      _ = ε / 4 := by field_simp [hK_u.ne']
  rw [show torusDuhamelIntegral w t - torusParaproduct χ ϱ (u t) X -
      (torusDuhamelIntegral w t₀ - torusParaproduct χ ϱ (u t₀) X) = F t - F t₀ from rfl, hF_diff]
  have htri1 := torusBesovNorm_add_le (2 * α)
    (((hP1.1.sub hP2.1).add hP3.1).add hP4.1) (hBt.1.sub hB0.1)
  have htri2 := torusBesovNorm_add_le (2 * α) ((hP1.1.sub hP2.1).add hP3.1) hP4.1
  have htri3 := torusBesovNorm_add_le (2 * α) (hP1.1.sub hP2.1) hP3.1
  have htri4 := torusBesovNorm_sub_le (2 * α) hP1.1 hP2.1
  have htri5 := torusBesovNorm_sub_le (2 * α) hBt.1 hB0.1
  linarith [hP1_lt, hP234_lt, hBt.2, hB0.2]

end CommutatorContinuity

end ProbabilityTheory
