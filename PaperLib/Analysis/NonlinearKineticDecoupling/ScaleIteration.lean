module

public import PaperLib.Analysis.NonlinearKineticDecoupling.ScaleHierarchy

/-!
# Bourgain–Demeter Multiscale Ball-Inflation Iteration

This file proves the one-step ball-inflation recursion (`multilinearAvg_step_le`), the terminal
scale bound (`multilinearAvg_terminal_le`), the unrolled multiscale iteration
(`multilinearAvg_unroll_le`), and the global multilinear decoupling theorem
(`global_multilinear_decoupling_of_scale`) at the critical exponent `p_c(d) = 2 (d + 2) / d`.

## Main declarations

* `MeasureTheory.multilinearAvg`, `MeasureTheory.multilinearLpc`: weighted `L²_#` and `L^{p_c}_#`
  multilinear averages on an `N²`-cube at scale `k ≤ s`.
* `MeasureTheory.weighted_lpc_rescale_capSum`, `MeasureTheory.weighted_l2_orth_capSum`,
  `MeasureTheory.tile_lpc_avg_le_big_cube`: parabolic rescaling, linear-scale `L²` orthogonality,
  and tile-averaging ingredients.
* `MeasureTheory.scaleStepConst`, `MeasureTheory.multilinearAvg_step_le`: one-step ball-inflation
  recursion.
* `MeasureTheory.scaleTermConst`, `MeasureTheory.multilinearAvg_terminal_le`: terminal scale bound
  at `k = s`.
* `MeasureTheory.multilinearIterConst`, `MeasureTheory.multilinearAvg_unroll_le`: unrolled
  multiscale ball-inflation bound.
* `MeasureTheory.intDivModEquiv`, `MeasureTheory.intTileEquiv`,
  `MeasureTheory.global_multilinear_decoupling_of_scale`: integer lattice-tiling bijections and
  global multilinear decoupling bound.
-/

open scoped BigOperators ENNReal NNReal
open MeasureTheory Set Filter

namespace MeasureTheory

@[expose] public section

/-! ### Multilinear averages, one-step ball inflation recursion, and terminal bound -/

section IterationStep

/-- Weighted `L²_#` multilinear average `A_k(Q)` at scale `k ≤ s` on `Q = euclidCube c_Q (N²)`,
normalized to homogeneity `1` in `f`. -/
noncomputable def multilinearAvg {d : ℕ} (K s m : ℕ) (E : ℝ)
    (f : (Fin d → Fin (topScale K s m)) → EuclideanSpace ℝ (Fin (d + 1)) → ℂ)
    (Ω : Fin (d + 1) → Fin d → Fin K) (c_Q : EuclideanSpace ℝ (Fin (d + 1)))
    (k : ℕ) : ℝ≥0∞ :=
  (ENNReal.ofReal ((((topScale K s m : ℝ) ^ 2) ^ (d + 1))⁻¹) *
    ∑ u : Fin (d + 1) → Fin (tileCount K s m k),
      ENNReal.ofReal ((scaleL K k : ℝ) ^ (d + 1)) *
        (∏ j : Fin (d + 1), ∑ τ ∈ descCaps K k (Ω j),
          ENNReal.ofReal (((scaleL K k : ℝ) ^ (d + 1))⁻¹) *
            ∫⁻ y, ‖capSum K s m k f τ y‖ₑ ^ (2 : ℝ) *
              pbdWeight E (c_Q + (scaleL K k : ℝ) • toEuclidNat u) (scaleL K k : ℝ) y) ^
          (ballInflationR d / (d : ℝ))) ^ (1 / paraboloidCritReal d)

/-- Weighted `L^{p_c}_#` multilinear right-hand side `B_N(Q)` on `Q = euclidCube c_Q (N²)`,
normalized to homogeneity `1` in `f`. -/
noncomputable def multilinearLpc {d : ℕ} (K s m : ℕ) (E : ℝ)
    (f : (Fin d → Fin (topScale K s m)) → EuclideanSpace ℝ (Fin (d + 1)) → ℂ)
    (Ω : Fin (d + 1) → Fin d → Fin K) (c_Q : EuclideanSpace ℝ (Fin (d + 1))) : ℝ≥0∞ :=
  (∏ j : Fin (d + 1),
    (∑ θ ∈ topSubCaps K s m 0 (fun i ↦ Fin.cast (scaleL_zero K).symm (Ω j i)),
      (ENNReal.ofReal ((((topScale K s m : ℝ) ^ 2) ^ (d + 1))⁻¹) *
        ∫⁻ y, ‖f θ y‖ₑ ^ paraboloidCritReal d *
          pbdWeight E c_Q ((topScale K s m : ℝ) ^ 2) y) ^
        (2 / paraboloidCritReal d)) ^ (1 / (2 : ℝ))) ^ (1 / ((d + 1 : ℕ) : ℝ))

/-- Expansion of `multilinearAvg K s m E f Ω c_Q k` raised to the critical exponent
`paraboloidCritReal d`. -/
lemma multilinearAvg_rpow_pc {d K s m : ℕ} (hd : 1 ≤ d) (E : ℝ)
    (f : (Fin d → Fin (topScale K s m)) → EuclideanSpace ℝ (Fin (d + 1)) → ℂ)
    (Ω : Fin (d + 1) → Fin d → Fin K) (c_Q : EuclideanSpace ℝ (Fin (d + 1))) (k : ℕ) :
    multilinearAvg K s m E f Ω c_Q k ^ paraboloidCritReal d =
      ENNReal.ofReal ((((topScale K s m : ℝ) ^ 2) ^ (d + 1))⁻¹) *
        ∑ u : Fin (d + 1) → Fin (tileCount K s m k),
          ENNReal.ofReal ((scaleL K k : ℝ) ^ (d + 1)) *
            (∏ j : Fin (d + 1), ∑ τ ∈ descCaps K k (Ω j),
              ENNReal.ofReal (((scaleL K k : ℝ) ^ (d + 1))⁻¹) *
                ∫⁻ y, ‖capSum K s m k f τ y‖ₑ ^ (2 : ℝ) *
                  pbdWeight E (c_Q + (scaleL K k : ℝ) • toEuclidNat u) (scaleL K k : ℝ) y) ^
              (ballInflationR d / (d : ℝ)) := by
  have hpc0 : paraboloidCritReal d ≠ 0 := (paraboloidCritReal_pos hd).ne'
  rw [multilinearAvg, ← ENNReal.rpow_mul, one_div_mul_cancel hpc0, ENNReal.rpow_one]

/-- Expansion of `multilinearLpc K s m E f Ω c_Q` raised to the critical exponent
`paraboloidCritReal d`. -/
lemma multilinearLpc_rpow_pc {d K s m : ℕ} (hd : 1 ≤ d) (E : ℝ)
    (f : (Fin d → Fin (topScale K s m)) → EuclideanSpace ℝ (Fin (d + 1)) → ℂ)
    (Ω : Fin (d + 1) → Fin d → Fin K) (c_Q : EuclideanSpace ℝ (Fin (d + 1))) :
    multilinearLpc K s m E f Ω c_Q ^ paraboloidCritReal d =
      ∏ j : Fin (d + 1),
        (∑ θ ∈ topSubCaps K s m 0 (fun i ↦ Fin.cast (scaleL_zero K).symm (Ω j i)),
          (ENNReal.ofReal ((((topScale K s m : ℝ) ^ 2) ^ (d + 1))⁻¹) *
            ∫⁻ y, ‖f θ y‖ₑ ^ paraboloidCritReal d *
              pbdWeight E c_Q ((topScale K s m : ℝ) ^ 2) y) ^
            (2 / paraboloidCritReal d)) ^ (ballInflationR d / (d : ℝ)) := by
  have hpc0 : 0 < paraboloidCritReal d := paraboloidCritReal_pos hd
  rw [multilinearLpc, ← ENNReal.rpow_mul, ← ENNReal.prod_rpow_of_nonneg (by positivity)]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [← ENNReal.rpow_mul, ballInflationR_div_eq hd]
  congr 1
  have hd1 : ((d + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.succ_ne_zero d)
  field_simp [hd1]

/-- Weighted `L^{p_c}` parabolic rescaling for a single scale-`k` cap `capSum K s m k f τ`
on a cube of side `N²`. -/
lemma weighted_lpc_rescale_capSum {d K s m k : ℕ} (hd : 1 ≤ d) (hK : 1 ≤ K) (hm : 1 ≤ m)
    (hk : k ≤ s) {E : ℝ} (hE : ((d + 1 : ℕ) : ℝ) < E) {D : ℝ≥0∞}
    (hdec : HasLpDecoupling Finset.univ
      (fun j : Fin d → Fin (remScale K s m k) ↦
        fourierSupportedIn (paraboloidCap d (remScale K s m k) j))
      2 (paraboloidCritENNReal d) D volume)
    {f : (Fin d → Fin (topScale K s m)) → EuclideanSpace ℝ (Fin (d + 1)) → ℂ}
    (hf : ∀ θ, f θ ∈ fourierSupportedIn (paraboloidCap d (topScale K s m) θ))
    (c_Q : EuclideanSpace ℝ (Fin (d + 1))) (τ : Fin d → Fin (scaleL K k)) :
    (ENNReal.ofReal ((((topScale K s m : ℝ) ^ 2) ^ (d + 1))⁻¹) *
      ∫⁻ y, ‖capSum K s m k f τ y‖ₑ ^ paraboloidCritReal d *
        pbdWeight E c_Q ((topScale K s m : ℝ) ^ 2) y) ^ (2 / paraboloidCritReal d) ≤
      (rescaleWeightConst d E * D) ^ (2 : ℝ) *
        ∑ θ ∈ topSubCaps K s m k τ,
          (ENNReal.ofReal ((((topScale K s m : ℝ) ^ 2) ^ (d + 1))⁻¹) *
            ∫⁻ y, ‖f θ y‖ₑ ^ paraboloidCritReal d *
              pbdWeight E c_Q ((topScale K s m : ℝ) ^ 2) y) ^ (2 / paraboloidCritReal d) := by
  have hLpos : (0 : ℝ) < scaleL K k := Nat.cast_pos.2 (scaleL_pos hK k)
  have hNpos : (0 : ℝ) < topScale K s m := Nat.cast_pos.2 (topScale_pos hK s hm)
  have hRpos : 0 < (topScale K s m : ℝ) ^ 2 := pow_pos hNpos 2
  have hσ0 : 0 < (scaleL K k : ℝ)⁻¹ := inv_pos.2 hLpos
  have hσ1 : (scaleL K k : ℝ)⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (by exact_mod_cast scaleL_pos hK k)
  have hE0 : 0 ≤ E := (Nat.cast_pos.2 (Nat.succ_pos d)).le.trans hE.le
  set pc : ℝ := paraboloidCritReal d
  set pcE : ℝ≥0∞ := paraboloidCritENNReal d
  have hpc0 : 0 < pc := paraboloidCritReal_pos hd
  have hpc_toReal : pcE.toReal = pc := paraboloidCritENNReal_toReal hd
  have hNR : (topScale K s m : ℝ) = (scaleL K k : ℝ) * (remScale K s m k : ℝ) := by
    exact_mod_cast (scaleL_mul_remScale hk).symm
  have hR_cond : (remScale K s m k : ℝ) ^ 2 ≤
      ((scaleL K k : ℝ)⁻¹) ^ 2 * (topScale K s m : ℝ) ^ 2 := by
    rw [hNR, mul_pow, inv_pow, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero 2 hLpos.ne'), one_mul]
  let e : (Fin d → Fin (topScale K s m)) → (Fin d → Fin (remScale K s m k)) :=
    fun θ i ↦ ⟨(θ i : ℕ) % remScale K s m k, Nat.mod_lt _ (remScale_pos hK s hm k)⟩
  have he_inj : Set.InjOn e (topSubCaps K s m k τ : Set (Fin d → Fin (topScale K s m))) := by
    intro θ₁ hθ₁ θ₂ hθ₂ heq
    have hd1 := topSubCaps_div_eq hθ₁
    have hd2 := topSubCaps_div_eq hθ₂
    ext i
    have hmod : (θ₁ i : ℕ) % remScale K s m k = (θ₂ i : ℕ) % remScale K s m k := by
      have hi := congrFun heq i
      simpa [e, Fin.ext_iff] using hi
    have h1 := Nat.div_add_mod (θ₁ i : ℕ) (remScale K s m k)
    have h2 := Nat.div_add_mod (θ₂ i : ℕ) (remScale K s m k)
    rw [← h1, ← h2, hd1 i, hd2 i, hmod]
  have hresc := weightedParabolicRescaling (remScale_pos hK s hm k) (topSubCaps K s m k τ)
    (abs_gridCapCenter_le_one (scaleL_pos hK k) τ) hσ0 hσ1 e he_inj
    (fun θ hθ ξ hξ ↦ paraboloidFreqMap_topSubCaps hK hm hk hθ hξ)
    hE hR_cond (two_le_paraboloidCritENNReal hd) (paraboloidCritENNReal_ne_top d) hdec c_Q
  have hmem : ∀ θ ∈ topSubCaps K s m k τ,
      MemLp (f θ) pcE (polyMeasure E c_Q ((topScale K s m : ℝ) ^ 2)) := fun θ _ ↦
    memLp_polyMeasure_of_memLp_volume hE0 c_Q hRpos
      (memLp_of_fourierSupportedIn_bounded (isBounded_paraboloidCap (topScale_pos hK s hm) θ)
        (hf θ) (one_le_two.trans (two_le_paraboloidCritENNReal hd)))
  have hdec_f := hresc f hmem (fun θ _ ↦ hf θ)
  have hmeas_sum : AEStronglyMeasurable (capSum K s m k f τ) volume :=
    Finset.aestronglyMeasurable_sum _ fun θ _ ↦ (hf θ).1.aestronglyMeasurable
  rw [(capSum_eq_sum K s m k f τ).symm,
    eLpNorm_polyMeasure c_Q hRpos (paraboloidCritENNReal_ne_zero hd)
      (paraboloidCritENNReal_ne_top d) hmeas_sum,
    finsetLpMixedNorm_of_ne_zero_of_ne_top _ two_ne_zero ENNReal.ofNat_ne_top,
    show (2 : ℝ≥0∞).toReal = 2 by simp, hpc_toReal] at hdec_f
  have hsq := ENNReal.rpow_le_rpow hdec_f (by norm_num : (0 : ℝ) ≤ 2)
  rw [← ENNReal.rpow_mul, one_div_mul_eq_div, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
    ← ENNReal.rpow_mul, one_div_mul_cancel (two_ne_zero' ℝ), ENNReal.rpow_one] at hsq
  have hrhs_eq : ∑ θ ∈ topSubCaps K s m k τ,
        eLpNorm (f θ) pcE (polyMeasure E c_Q ((topScale K s m : ℝ) ^ 2)) ^ (2 : ℝ) =
      ∑ θ ∈ topSubCaps K s m k τ,
        (∫⁻ y, ‖f θ y‖ₑ ^ pc * pbdWeight E c_Q ((topScale K s m : ℝ) ^ 2) y) ^
          (2 / pc) := by
    refine Finset.sum_congr rfl fun θ _ ↦ ?_
    rw [eLpNorm_polyMeasure c_Q hRpos (paraboloidCritENNReal_ne_zero hd)
      (paraboloidCritENNReal_ne_top d) (hf θ).1.aestronglyMeasurable, hpc_toReal,
      ← ENNReal.rpow_mul, one_div_mul_eq_div]
  rw [hrhs_eq] at hsq
  set Qinv : ℝ≥0∞ := ENNReal.ofReal ((((topScale K s m : ℝ) ^ 2) ^ (d + 1))⁻¹)
  have hmul := mul_le_mul_right hsq (Qinv ^ (2 / pc))
  rw [← ENNReal.mul_rpow_of_nonneg _ _ (by positivity)] at hmul
  refine hmul.trans_eq ?_
  rw [mul_left_comm, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun θ _ ↦ (ENNReal.mul_rpow_of_nonneg _ _ (by positivity)).symm

/-- Linear-scale weighted `L²` orthogonality splitting `capSum K s m k f τ` into
`nextSubCaps K k τ` at scale `L_{k+1}`. -/
lemma weighted_l2_orth_capSum {d K s m k : ℕ} (hK : 1 ≤ K) (hm : 1 ≤ m) (hk : k < s)
    {E : ℝ} (hE : ((d + 1 : ℕ) : ℝ) < E)
    {f : (Fin d → Fin (topScale K s m)) → EuclideanSpace ℝ (Fin (d + 1)) → ℂ}
    (hf : ∀ θ, f θ ∈ fourierSupportedIn (paraboloidCap d (topScale K s m) θ))
    (c : EuclideanSpace ℝ (Fin (d + 1))) (τ : Fin d → Fin (scaleL K k)) :
    ∫⁻ y, ‖capSum K s m k f τ y‖ₑ ^ (2 : ℝ) *
        pbdWeight E c (scaleL K (k + 1) : ℝ) y ≤
      localOrthConst d E ^ (2 : ℝ) *
        ∑ τ' ∈ nextSubCaps K k τ,
          ∫⁻ y, ‖capSum K s m (k + 1) f τ' y‖ₑ ^ (2 : ℝ) *
            pbdWeight E c (scaleL K (k + 1) : ℝ) y := by
  have hE0 : 0 ≤ E := (Nat.cast_pos.2 (Nat.succ_pos d)).le.trans hE.le
  have hL1 : 1 ≤ scaleL K (k + 1) := scaleL_pos hK (k + 1)
  have hL1pos : (0 : ℝ) < scaleL K (k + 1) := Nat.cast_pos.2 hL1
  have horth := localWeightedOrthogonality hL1 hE le_rfl (nextSubCaps K k τ)
    (fun τ' _ ↦ isBounded_paraboloidCap hL1 τ')
    (fun τ' _ ξ hξ i ↦ (mem_paraboloidCap_iff.1 hξ).1 i) c
  have hmem : ∀ τ' ∈ nextSubCaps K k τ,
      MemLp (capSum K s m (k + 1) f τ') 2 (polyMeasure E c (scaleL K (k + 1) : ℝ)) :=
    fun τ' _ ↦ memLp_polyMeasure_of_memLp_volume hE0 c hL1pos
      (memLp_of_fourierSupportedIn_bounded (isBounded_paraboloidCap hL1 τ')
        (capSum_mem_fourierSupportedIn hK hm (Nat.succ_le_of_lt hk) hf τ') one_le_two)
  have hdec := horth (capSum K s m (k + 1) f) hmem
    (fun τ' _ ↦ capSum_mem_fourierSupportedIn hK hm (Nat.succ_le_of_lt hk) hf τ')
  rw [← capSum_eq_sum_nextSubCaps hK hm hk f τ] at hdec
  have hmeas_lhs : AEStronglyMeasurable (capSum K s m k f τ) volume :=
    (capSum_mem_fourierSupportedIn hK hm hk.le hf τ).1.aestronglyMeasurable
  rw [eLpNorm_polyMeasure c hL1pos two_ne_zero ENNReal.ofNat_ne_top hmeas_lhs,
    finsetLpMixedNorm_of_ne_zero_of_ne_top _ two_ne_zero ENNReal.ofNat_ne_top,
    show (2 : ℝ≥0∞).toReal = 2 by simp] at hdec
  have hsq := ENNReal.rpow_le_rpow hdec (by norm_num : (0 : ℝ) ≤ 2)
  rw [← ENNReal.rpow_mul, one_div_mul_cancel (two_ne_zero' ℝ), ENNReal.rpow_one,
    ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul,
    one_div_mul_cancel (two_ne_zero' ℝ), ENNReal.rpow_one] at hsq
  refine hsq.trans_eq ?_
  congr 1
  refine Finset.sum_congr rfl fun τ' _ ↦ ?_
  have hmeas_r : AEStronglyMeasurable (capSum K s m (k + 1) f τ') volume :=
    (capSum_mem_fourierSupportedIn hK hm (Nat.succ_le_of_lt hk) hf τ').1.aestronglyMeasurable
  rw [eLpNorm_polyMeasure c hL1pos two_ne_zero ENNReal.ofNat_ne_top hmeas_r,
    show (2 : ℝ≥0∞).toReal = 2 by simp, ← ENNReal.rpow_mul,
    one_div_mul_cancel (two_ne_zero' ℝ), ENNReal.rpow_one]

/-- Tile-averaging bound for weighted `L^{p_c}_#` multilinear expressions via generalized Hölder,
discrete Minkowski (`p_c ≥ 2`), and `sum_polyWeight_tile_le`. -/
lemma tile_lpc_avg_le_big_cube {d : ℕ} (hd : 1 ≤ d) {L_tile T_tile : ℕ}
    (hL : 1 ≤ L_tile) (hT : 1 ≤ T_tile) {E : ℝ} (hE : ((d + 1 : ℕ) : ℝ) < E)
    {α : Type*} (s : Fin (d + 1) → Finset α)
    (g : α → EuclideanSpace ℝ (Fin (d + 1)) → ℂ)
    (hg : ∀ j, ∀ τ ∈ s j, AEStronglyMeasurable (g τ) volume)
    (c_Q : EuclideanSpace ℝ (Fin (d + 1))) :
    ENNReal.ofReal ((((L_tile * T_tile : ℕ) : ℝ) ^ (d + 1))⁻¹) *
      ∑ v : Fin (d + 1) → Fin T_tile,
        ENNReal.ofReal ((L_tile : ℝ) ^ (d + 1)) *
          (∏ j : Fin (d + 1), ∑ τ ∈ s j,
            (ENNReal.ofReal (((L_tile : ℝ) ^ (d + 1))⁻¹) *
              ∫⁻ y, ‖g τ y‖ₑ ^ paraboloidCritReal d *
                pbdWeight E (c_Q + (L_tile : ℝ) • toEuclidNat v) (L_tile : ℝ) y) ^
              (2 / paraboloidCritReal d)) ^ (ballInflationR d / (d : ℝ)) ≤
      tileWeightConst (d + 1) E *
        ∏ j : Fin (d + 1),
          (∑ τ ∈ s j,
            (ENNReal.ofReal ((((L_tile * T_tile : ℕ) : ℝ) ^ (d + 1))⁻¹) *
              ∫⁻ y, ‖g τ y‖ₑ ^ paraboloidCritReal d *
                pbdWeight E c_Q ((L_tile * T_tile : ℕ) : ℝ) y) ^
              (2 / paraboloidCritReal d)) ^ (ballInflationR d / (d : ℝ)) := by
  have hd1_pos : (0 : ℝ) < ((d + 1 : ℕ) : ℝ) := Nat.cast_pos.2 (Nat.succ_pos d)
  have hLpos : (0 : ℝ) < L_tile := Nat.cast_pos.2 hL
  set pc : ℝ := paraboloidCritReal d
  have hpc2 : 2 < pc := paraboloidCritReal_gt_two hd
  have hpc0 : 0 < pc := zero_lt_two.trans hpc2
  have hrd : ballInflationR d / (d : ℝ) = pc / (2 * ((d + 1 : ℕ) : ℝ)) :=
    ballInflationR_div_eq hd
  set Bvol : ℝ≥0∞ := ENNReal.ofReal ((L_tile : ℝ) ^ (d + 1))
  set Binv : ℝ≥0∞ := ENNReal.ofReal (((L_tile : ℝ) ^ (d + 1))⁻¹)
  set Qinv : ℝ≥0∞ := ENNReal.ofReal ((((L_tile * T_tile : ℕ) : ℝ) ^ (d + 1))⁻¹)
  have hBcan : Bvol * Binv = 1 := by
    rw [← ENNReal.ofReal_mul (pow_pos hLpos (d + 1)).le,
      mul_inv_cancel₀ (pow_ne_zero (d + 1) hLpos.ne'), ENNReal.ofReal_one]
  let I : (Fin (d + 1) → Fin T_tile) → α → ℝ≥0∞ := fun v τ ↦
    ∫⁻ y, ‖g τ y‖ₑ ^ pc *
      pbdWeight E (c_Q + (L_tile : ℝ) • toEuclidNat v) (L_tile : ℝ) y
  let J : α → ℝ≥0∞ := fun τ ↦
    ∫⁻ y, ‖g τ y‖ₑ ^ pc * pbdWeight E c_Q ((L_tile * T_tile : ℕ) : ℝ) y
  have hterm_cancel : ∀ v : Fin (d + 1) → Fin T_tile,
      Bvol * (∏ j : Fin (d + 1), ∑ τ ∈ s j, (Binv * I v τ) ^ (2 / pc)) ^
          (ballInflationR d / (d : ℝ)) =
        (∏ j : Fin (d + 1), (∑ τ ∈ s j, I v τ ^ (2 / pc)) ^ (pc / 2)) ^
          (1 / ((d + 1 : ℕ) : ℝ)) := by
    intro v
    have hpull_j : ∀ j : Fin (d + 1),
        ∑ τ ∈ s j, (Binv * I v τ) ^ (2 / pc) =
          Binv ^ (2 / pc) * ∑ τ ∈ s j, I v τ ^ (2 / pc) := fun j ↦ by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun τ _ ↦ ENNReal.mul_rpow_of_nonneg _ _ (by positivity)
    simp_rw [hpull_j]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ENNReal.mul_rpow_of_nonneg _ _ (by rw [hrd]; positivity),
      ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
    have hexp : (2 / pc) * (((d + 1 : ℕ) : ℝ) * (ballInflationR d / (d : ℝ))) = 1 := by
      rw [hrd]; field_simp [hpc0.ne', hd1_pos.ne']
    rw [hexp, ENNReal.rpow_one, ← mul_assoc, hBcan, one_mul, hrd,
      ← ENNReal.prod_rpow_of_nonneg (by positivity),
      ← ENNReal.prod_rpow_of_nonneg (by positivity)]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [← ENNReal.rpow_mul]
    congr 1; field_simp [hd1_pos.ne']
  have htile_sum : ∀ j, ∀ τ ∈ s j,
      ∑ v : Fin (d + 1) → Fin T_tile, I v τ ≤ tileWeightConst (d + 1) E * J τ := by
    intro j τ hτ
    have hsum_eq : ∑ v : Fin (d + 1) → Fin T_tile, I v τ =
        ∫⁻ y, ‖g τ y‖ₑ ^ pc *
          ∑ v : Fin (d + 1) → Fin T_tile,
            pbdWeight E (c_Q + (L_tile : ℝ) • toEuclidNat v) (L_tile : ℝ) y := by
      have hfin : ∀ t : Finset (Fin (d + 1) → Fin T_tile),
          ∑ v ∈ t, I v τ = ∫⁻ y, ∑ v ∈ t,
            ‖g τ y‖ₑ ^ pc * pbdWeight E (c_Q + (L_tile : ℝ) • toEuclidNat v) (L_tile : ℝ) y := by
        intro t
        classical
        induction t using Finset.induction with
        | empty => simp
        | insert a t ha ih =>
          rw [Finset.sum_insert ha, ih]
          simp only [Finset.sum_insert ha]
          exact (lintegral_add_left' (((hg j τ hτ).eNorm.pow_const pc).mul
            (measurable_polyWeight E _ hLpos).aemeasurable) _).symm
      rw [hfin Finset.univ]
      refine lintegral_congr fun y ↦ ?_
      rw [Finset.mul_sum]
    rw [hsum_eq, ← lintegral_const_mul' _ _ (tileWeightConst_ne_top hE)]
    refine lintegral_mono fun y ↦ ?_
    have htw := sum_polyWeight_tile_le (Nat.succ_pos d) hT hE.le c_Q hLpos y
    have hrad : ((T_tile : ℝ) * (L_tile : ℝ)) = ((L_tile * T_tile : ℕ) : ℝ) := by
      push_cast; ring
    rw [hrad] at htw
    calc ‖g τ y‖ₑ ^ pc * ∑ v : Fin (d + 1) → Fin T_tile,
            pbdWeight E (c_Q + (L_tile : ℝ) • toEuclidNat v) (L_tile : ℝ) y
        ≤ ‖g τ y‖ₑ ^ pc *
            (tileWeightConst (d + 1) E * pbdWeight E c_Q ((L_tile * T_tile : ℕ) : ℝ) y) :=
          mul_le_mul_right htw _
      _ = tileWeightConst (d + 1) E *
            (‖g τ y‖ₑ ^ pc * pbdWeight E c_Q ((L_tile * T_tile : ℕ) : ℝ) y) := by ring
  have hmink_j : ∀ j : Fin (d + 1),
      (∑ v : Fin (d + 1) → Fin T_tile,
        (∑ τ ∈ s j, I v τ ^ (2 / pc)) ^ (pc / 2)) ^ (1 / ((d + 1 : ℕ) : ℝ)) ≤
      tileWeightConst (d + 1) E ^ (1 / ((d + 1 : ℕ) : ℝ)) *
        (∑ τ ∈ s j, J τ ^ (2 / pc)) ^ (ballInflationR d / (d : ℝ)) := by
    intro j
    have hsw := finset_rpow_sum_swap_le (Finset.univ : Finset (Fin (d + 1) → Fin T_tile)) (s j)
      hpc2.le I
    have hpow := ENNReal.rpow_le_rpow hsw (by positivity : (0 : ℝ) ≤ pc / ((d + 1 : ℕ) : ℝ))
    rw [← ENNReal.rpow_mul, ← ENNReal.rpow_mul] at hpow
    have he1 : (1 / pc) * (pc / ((d + 1 : ℕ) : ℝ)) = 1 / ((d + 1 : ℕ) : ℝ) := by
      field_simp [hpc0.ne', hd1_pos.ne']
    have he2 : (1 / (2 : ℝ)) * (pc / ((d + 1 : ℕ) : ℝ)) = ballInflationR d / (d : ℝ) := by
      rw [hrd]; field_simp [hd1_pos.ne']
    rw [he1, he2] at hpow
    refine hpow.trans ?_
    calc (∑ τ ∈ s j, (∑ v : Fin (d + 1) → Fin T_tile, I v τ) ^ (2 / pc)) ^
            (ballInflationR d / (d : ℝ))
        ≤ (∑ τ ∈ s j, (tileWeightConst (d + 1) E * J τ) ^ (2 / pc)) ^
            (ballInflationR d / (d : ℝ)) := by
          refine ENNReal.rpow_le_rpow (Finset.sum_le_sum fun τ hτ ↦ ?_)
            (by rw [hrd]; positivity)
          exact ENNReal.rpow_le_rpow (htile_sum j τ hτ) (by positivity)
      _ = tileWeightConst (d + 1) E ^ (1 / ((d + 1 : ℕ) : ℝ)) *
            (∑ τ ∈ s j, J τ ^ (2 / pc)) ^ (ballInflationR d / (d : ℝ)) := by
          have hpull : ∑ τ ∈ s j, (tileWeightConst (d + 1) E * J τ) ^ (2 / pc) =
              tileWeightConst (d + 1) E ^ (2 / pc) * ∑ τ ∈ s j, J τ ^ (2 / pc) := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun τ _ ↦ ENNReal.mul_rpow_of_nonneg _ _ (by positivity)
          rw [hpull, ENNReal.mul_rpow_of_nonneg _ _ (by rw [hrd]; positivity), ← ENNReal.rpow_mul]
          congr 2; rw [hrd]; field_simp [hpc0.ne', hd1_pos.ne']
  have hQpull : Qinv * ∏ j : Fin (d + 1),
        (∑ τ ∈ s j, J τ ^ (2 / pc)) ^ (ballInflationR d / (d : ℝ)) =
      ∏ j : Fin (d + 1),
        (∑ τ ∈ s j, (Qinv * J τ) ^ (2 / pc)) ^ (ballInflationR d / (d : ℝ)) := by
    have hQeq : Qinv = ∏ _j : Fin (d + 1), Qinv ^ (1 / ((d + 1 : ℕ) : ℝ)) := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← ENNReal.rpow_natCast,
        ← ENNReal.rpow_mul, one_div_mul_cancel hd1_pos.ne', ENNReal.rpow_one]
    conv_lhs => rw [hQeq]
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    have h1 : Qinv ^ (1 / ((d + 1 : ℕ) : ℝ)) =
        (Qinv ^ (2 / pc)) ^ (ballInflationR d / (d : ℝ)) := by
      rw [← ENNReal.rpow_mul]; congr 1; rw [hrd]; field_simp [hpc0.ne', hd1_pos.ne']
    rw [h1, ← ENNReal.mul_rpow_of_nonneg _ _ (by rw [hrd]; positivity), Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun τ _ ↦ (ENNReal.mul_rpow_of_nonneg _ _ (by positivity)).symm
  have hlhs_rew : ∑ v : Fin (d + 1) → Fin T_tile,
      Bvol * (∏ j : Fin (d + 1), ∑ τ ∈ s j, (Binv * I v τ) ^ (2 / pc)) ^
        (ballInflationR d / (d : ℝ)) =
      ∑ v : Fin (d + 1) → Fin T_tile,
        (∏ j : Fin (d + 1), (∑ τ ∈ s j, I v τ ^ (2 / pc)) ^ (pc / 2)) ^
          (1 / ((d + 1 : ℕ) : ℝ)) := Finset.sum_congr rfl fun v _ ↦ hterm_cancel v
  change Qinv * ∑ v : Fin (d + 1) → Fin T_tile,
      Bvol * (∏ j : Fin (d + 1), ∑ τ ∈ s j, (Binv * I v τ) ^ (2 / pc)) ^
        (ballInflationR d / (d : ℝ)) ≤ _
  rw [hlhs_rew]
  calc Qinv * ∑ v : Fin (d + 1) → Fin T_tile,
        (∏ j : Fin (d + 1), (∑ τ ∈ s j, I v τ ^ (2 / pc)) ^ (pc / 2)) ^
          (1 / ((d + 1 : ℕ) : ℝ))
      ≤ Qinv * ∏ j : Fin (d + 1),
          (∑ v : Fin (d + 1) → Fin T_tile,
            (∑ τ ∈ s j, I v τ ^ (2 / pc)) ^ (pc / 2)) ^ (1 / ((d + 1 : ℕ) : ℝ)) :=
        mul_le_mul_right (finset_sum_prod_rpow_le Finset.univ d _) _
    _ ≤ Qinv * ∏ j : Fin (d + 1),
          (tileWeightConst (d + 1) E ^ (1 / ((d + 1 : ℕ) : ℝ)) *
            (∑ τ ∈ s j, J τ ^ (2 / pc)) ^ (ballInflationR d / (d : ℝ))) :=
        mul_le_mul_right (Finset.prod_le_prod fun j _ ↦ hmink_j j) _
    _ = tileWeightConst (d + 1) E * (Qinv * ∏ j : Fin (d + 1),
          (∑ τ ∈ s j, J τ ^ (2 / pc)) ^ (ballInflationR d / (d : ℝ))) := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
          ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, one_div_mul_cancel hd1_pos.ne',
          ENNReal.rpow_one, mul_left_comm]
    _ = tileWeightConst (d + 1) E * ∏ j : Fin (d + 1),
          (∑ τ ∈ s j, (Qinv * J τ) ^ (2 / pc)) ^ (ballInflationR d / (d : ℝ)) := by
        rw [hQpull]

/-- Constant for one ball-inflation step (`multilinearAvg_step_le`), independent of `K, s, m, k`. -/
noncomputable def scaleStepConst (d : ℕ) (E ν ε₁ : ℝ) : ℝ≥0∞ :=
  ballInflationL2Const d E (ballInflationR d) ν ε₁ ^ (1 / paraboloidCritReal d) *
    localOrthConst d E ^ (1 / (2 : ℝ)) *
    tileWeightConst (d + 1) E ^ (1 / (2 * paraboloidCritReal d)) *
    rescaleWeightConst d E ^ (1 / (2 : ℝ))

/-- Finiteness of `scaleStepConst d E ν ε₁` for `1 ≤ d` and `d + 1 < E`. -/
lemma scaleStepConst_ne_top {d : ℕ} (hd : 1 ≤ d) {E ν ε₁ : ℝ}
    (hE : ((d + 1 : ℕ) : ℝ) < E) :
    scaleStepConst d E ν ε₁ ≠ ∞ := by
  have hpc0 : 0 < paraboloidCritReal d := paraboloidCritReal_pos hd
  exact ENNReal.mul_ne_top
    (ENNReal.mul_ne_top
      (ENNReal.mul_ne_top
        (ENNReal.rpow_ne_top_of_nonneg (one_div_nonneg.2 hpc0.le)
          (ballInflationL2Const_ne_top hd hE (one_lt_ballInflationR d).le))
        (ENNReal.rpow_ne_top_of_nonneg (by norm_num) (localOrthConst_ne_top hE)))
      (ENNReal.rpow_ne_top_of_nonneg (by positivity) (tileWeightConst_ne_top hE)))
    (ENNReal.rpow_ne_top_of_nonneg (by norm_num) (rescaleWeightConst_ne_top hE))

/-- **One-step ball-inflation recursion**: for `k < s`, bounds `A_k(Q)` in terms of
`A_{k+1}(Q)^{1/2} * B_N(Q)^{1/2}` with factor `C_step * L_k^{ε₁ / p_c} * D(N / L_k)^{1/2}`. -/
theorem multilinearAvg_step_le {d K s m k : ℕ} (hd : 1 ≤ d) (hK : 1 ≤ K) (hm : 1 ≤ m)
    (hk : k < s) {E ν ε₁ : ℝ} (hE : ((d + 1 : ℕ) : ℝ) < E) (hν : 0 < ν)
    (hε₁ : 0 < ε₁)
    (Ω : Fin (d + 1) → Fin d → Fin K)
    (hΩ_trans : ∀ u : Fin (d + 1) → Fin d → ℝ,
      (∀ j i, ((Ω j i : ℕ) : ℝ) / (K : ℝ) ≤ u j i ∧
        u j i ≤ (((Ω j i : ℕ) + 1 : ℕ) : ℝ) / (K : ℝ)) →
      ν ≤ |Matrix.det (fun i j : Fin d ↦ u j.succ i - u 0 i)|)
    {D_k : ℝ≥0∞}
    (hdec_k : HasLpDecoupling Finset.univ
      (fun j : Fin d → Fin (remScale K s m k) ↦
        fourierSupportedIn (paraboloidCap d (remScale K s m k) j))
      2 (paraboloidCritENNReal d) D_k volume)
    {f : (Fin d → Fin (topScale K s m)) → EuclideanSpace ℝ (Fin (d + 1)) → ℂ}
    (hf : ∀ θ, f θ ∈ fourierSupportedIn (paraboloidCap d (topScale K s m) θ))
    (c_Q : EuclideanSpace ℝ (Fin (d + 1))) :
    multilinearAvg K s m E f Ω c_Q k ≤
      scaleStepConst d E ν ε₁ *
        ENNReal.ofReal ((scaleL K k : ℝ) ^ (ε₁ / paraboloidCritReal d)) *
        D_k ^ (1 / (2 : ℝ)) *
        multilinearAvg K s m E f Ω c_Q (k + 1) ^ (1 / (2 : ℝ)) *
        multilinearLpc K s m E f Ω c_Q ^ (1 / (2 : ℝ)) := by
  have hd1_pos : (0 : ℝ) < ((d + 1 : ℕ) : ℝ) := Nat.cast_pos.2 (Nat.succ_pos d)
  set pc : ℝ := paraboloidCritReal d
  set r : ℝ := ballInflationR d
  have hpc0 : 0 < pc := paraboloidCritReal_pos hd
  have hr1 : 1 ≤ r := (one_lt_ballInflationR d).le
  have hrd : r / (d : ℝ) = pc / (2 * ((d + 1 : ℕ) : ℝ)) := ballInflationR_div_eq hd
  let L : ℕ := scaleL K k
  let L1 : ℕ := scaleL K (k + 1)
  let T : ℕ := tileCount K s m k
  let T1 : ℕ := tileCount K s m (k + 1)
  let N : ℕ := topScale K s m
  have hLpos : (0 : ℝ) < L := Nat.cast_pos.2 (scaleL_pos hK k)
  have hL1pos : (0 : ℝ) < L1 := Nat.cast_pos.2 (scaleL_pos hK (k + 1))
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.2 (topScale_pos hK s hm)
  set ρ : ℝ := (L : ℝ)⁻¹
  have hρ0 : 0 < ρ := inv_pos.2 hLpos
  have hρ1 : ρ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast scaleL_pos hK k)
  have hρ_inv : ρ⁻¹ = (L : ℝ) := inv_inv _
  have hρ2_inv : (ρ ^ 2)⁻¹ = (L1 : ℝ) := by
    simp only [ρ, inv_pow, inv_inv, L1, L]; exact_mod_cast scaleL_sq K k
  have hρ2 : ρ ^ 2 = (L1 : ℝ)⁻¹ := by rw [← inv_inv (ρ ^ 2), hρ2_inv]
  set Qinv : ℝ≥0∞ := ENNReal.ofReal ((((N : ℝ) ^ 2) ^ (d + 1))⁻¹)
  set L1vol : ℝ≥0∞ := ENNReal.ofReal ((L1 : ℝ) ^ (d + 1))
  set L1inv : ℝ≥0∞ := ENNReal.ofReal (((L1 : ℝ) ^ (d + 1))⁻¹)
  have hL1can : L1vol * L1inv = 1 := by
    rw [← ENNReal.ofReal_mul (pow_pos hL1pos (d + 1)).le,
      mul_inv_cancel₀ (pow_ne_zero (d + 1) hL1pos.ne'), ENNReal.ofReal_one]
  -- Step 1: Split `∑ u` into `∑ v, ∑ w` via `tileSplitEquiv`, apply ball inflation
  let cv : (Fin (d + 1) → Fin T1) → EuclideanSpace ℝ (Fin (d + 1)) :=
    fun v ↦ c_Q + (L1 : ℝ) • toEuclidNat v
  let l2_term : (Fin (d + 1) → Fin T1) → ℝ≥0∞ := fun v ↦
    (∏ j : Fin (d + 1), ∑ τ ∈ descCaps K k (Ω j),
      L1inv * ∫⁻ y, ‖capSum K s m k f τ y‖ₑ ^ (2 : ℝ) *
        pbdWeight E (cv v) (L1 : ℝ) y) ^ (r / (d : ℝ))
  let lpc_term : (Fin (d + 1) → Fin T1) → ℝ≥0∞ := fun v ↦
    (∏ j : Fin (d + 1), ∑ τ ∈ descCaps K k (Ω j),
      (L1inv * ∫⁻ y, ‖capSum K s m k f τ y‖ₑ ^ pc * pbdWeight E (cv v) (L1 : ℝ) y) ^
        (2 / pc)) ^ (r / (d : ℝ))
  have hbi_v : ∀ v : Fin (d + 1) → Fin T1,
      ∑ w : Fin (d + 1) → Fin L,
        ENNReal.ofReal ((L : ℝ) ^ (d + 1)) *
          (∏ j : Fin (d + 1), ∑ τ ∈ descCaps K k (Ω j),
            ENNReal.ofReal (((L : ℝ) ^ (d + 1))⁻¹) *
              ∫⁻ y, ‖capSum K s m k f τ y‖ₑ ^ (2 : ℝ) *
                pbdWeight E (cv v + (L : ℝ) • toEuclidNat w) (L : ℝ) y) ^ (r / (d : ℝ)) ≤
      ballInflationL2Const d E r ν ε₁ * ENNReal.ofReal ((L : ℝ) ^ ε₁) *
        (L1vol * (l2_term v ^ (1 / (2 : ℝ)) * lpc_term v ^ (1 / (2 : ℝ)))) := by
    intro v
    have hsub_w : ∀ w ∈ (Finset.univ : Finset (Fin (d + 1) → Fin L)),
        euclidCube (cv v + (L : ℝ) • toEuclidNat w) ρ⁻¹ ⊆
          euclidCube (cv v) ((ρ ^ 2)⁻¹) := by
      intro w _ x hx i
      rw [hρ_inv] at hx
      rw [hρ2_inv]
      have hxi := hx i
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, toEuclidNat_apply] at hxi
      have hw_nn : (0 : ℝ) ≤ ((w i : ℕ) : ℝ) := Nat.cast_nonneg _
      have hw_le : (((w i : ℕ) + 1 : ℕ) : ℝ) ≤ (L : ℝ) := by exact_mod_cast (w i).isLt
      have hLsq : (L : ℝ) * (L : ℝ) = (L1 : ℝ) := by exact_mod_cast (scaleL_succ K k).symm
      push_cast at hw_le
      exact ⟨by nlinarith, by nlinarith⟩
    have hdisj_w : Set.PairwiseDisjoint
        ((Finset.univ : Finset (Fin (d + 1) → Fin L)) : Set (Fin (d + 1) → Fin L))
        (fun w ↦ euclidCube (cv v + (L : ℝ) • toEuclidNat w) ρ⁻¹) := by
      intro w₁ _ w₂ _ hne
      dsimp only [Function.onFun]
      rw [hρ_inv, Set.disjoint_left]
      intro x hx₁ hx₂
      have hex : ∃ i : Fin (d + 1), w₁ i ≠ w₂ i := by
        by_contra hall; push Not at hall; exact hne (funext hall)
      obtain ⟨i, hi⟩ := hex
      have h1 := hx₁ i; have h2 := hx₂ i
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, toEuclidNat_apply] at h1 h2
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hi) with hlt | hgt
      · have hle : ((w₁ i : ℕ) : ℝ) + 1 ≤ ((w₂ i : ℕ) : ℝ) := by exact_mod_cast hlt
        nlinarith
      · have hle : ((w₂ i : ℕ) : ℝ) + 1 ≤ ((w₁ i : ℕ) : ℝ) := by exact_mod_cast hgt
        nlinarith
    have hbi := ballInflation_weightedL2 hd hE hr1 hν hε₁ hρ0 hρ1
      (fun j ↦ descCaps K k (Ω j)) gridCapCenter
      (fun j τ _ i ↦ abs_gridCapCenter_le_one (scaleL_pos hK k) τ i)
      (fun τ hτ ↦ hΩ_trans (fun j ↦ gridCapCenter (τ j))
        fun j i ↦ gridCapCenter_mem_omega_of_mem_descCaps hK (hτ j) i)
      (fun τ ↦ paraboloidCap d L τ)
      (fun _ τ _ ξ hξ i ↦ by
        have hi := (mem_paraboloidCap_iff.1 hξ).1 i
        rw [abs_le, gridCapCenter_apply]
        have hhi : (((τ i : ℕ) + 1 : ℕ) : ℝ) / (L : ℝ) =
            ((τ i : ℕ) : ℝ) / (L : ℝ) + ρ := by
          simp only [ρ]; push_cast; field_simp [hLpos.ne']
        exact ⟨by linarith, by linarith⟩)
      (fun _ τ _ ξ hξ ↦ (mem_paraboloidCap_iff.1 hξ).2)
      (capSum K s m k f)
      (fun _ τ _ ↦ capSum_mem_fourierSupportedIn hK hm hk.le hf τ)
      (cv v) Finset.univ (fun w ↦ cv v + (L : ℝ) • toEuclidNat w) hsub_w hdisj_w
    simp only [hρ_inv, hρ2, inv_pow, inv_inv] at hbi
    have hcancel_lhs : L1vol * (L1inv * ∑ w : Fin (d + 1) → Fin L,
        ENNReal.ofReal ((L : ℝ) ^ (d + 1)) *
          (∏ j : Fin (d + 1), ∑ τ ∈ descCaps K k (Ω j),
            ENNReal.ofReal (((L : ℝ) ^ (d + 1))⁻¹) *
              ∫⁻ y, ‖capSum K s m k f τ y‖ₑ ^ (2 : ℝ) *
                pbdWeight E (cv v + (L : ℝ) • toEuclidNat w) (L : ℝ) y) ^ (r / (d : ℝ))) =
        ∑ w : Fin (d + 1) → Fin L,
          ENNReal.ofReal ((L : ℝ) ^ (d + 1)) *
            (∏ j : Fin (d + 1), ∑ τ ∈ descCaps K k (Ω j),
              ENNReal.ofReal (((L : ℝ) ^ (d + 1))⁻¹) *
                ∫⁻ y, ‖capSum K s m k f τ y‖ₑ ^ (2 : ℝ) *
                  pbdWeight E (cv v + (L : ℝ) • toEuclidNat w) (L : ℝ) y) ^
              (r / (d : ℝ)) := by
      rw [← mul_assoc, hL1can, one_mul]
    rw [show ENNReal.ofReal (((L : ℝ) ^ (d + 1))⁻¹) =
          ENNReal.ofReal ((L : ℝ)⁻¹ ^ (d + 1)) by rw [inv_pow]] at hcancel_lhs ⊢
    -- Bound the `2r`-moment via `lintegral_rpow_2r_le_l2_mul_lpc` + Cauchy–Schwarz in `τ`
    let I2r : (Fin d → Fin L) → ℝ≥0∞ := fun τ ↦
      L1inv * ∫⁻ z, ‖capSum K s m k f τ z‖ₑ ^ (2 * r) * pbdWeight E (cv v) (L1 : ℝ) z
    let I2 : (Fin d → Fin L) → ℝ≥0∞ := fun τ ↦
      L1inv * ∫⁻ y, ‖capSum K s m k f τ y‖ₑ ^ (2 : ℝ) *
        pbdWeight E (cv v) (L1 : ℝ) y
    let Ipc : (Fin d → Fin L) → ℝ≥0∞ := fun τ ↦
      L1inv * ∫⁻ y, ‖capSum K s m k f τ y‖ₑ ^ pc * pbdWeight E (cv v) (L1 : ℝ) y
    have hholder_j : ∀ j : Fin (d + 1),
        ∑ τ ∈ descCaps K k (Ω j), I2r τ ^ (1 / r) ≤
          (∑ τ ∈ descCaps K k (Ω j), I2 τ) ^ (1 / (2 : ℝ)) *
            (∑ τ ∈ descCaps K k (Ω j), Ipc τ ^ (2 / pc)) ^ (1 / (2 : ℝ)) := by
      intro j
      have hcap : ∀ τ ∈ descCaps K k (Ω j),
          I2r τ ^ (1 / r) ≤ I2 τ ^ (1 / (2 : ℝ)) * Ipc τ ^ (1 / pc) := by
        intro τ _
        have hmeas := (capSum_mem_fourierSupportedIn hK hm hk.le hf τ).1.aestronglyMeasurable
        let μv : Measure (EuclideanSpace ℝ (Fin (d + 1))) :=
          L1inv • polyMeasure E (cv v) (L1 : ℝ)
        have hhold := lintegral_rpow_2r_le_l2_mul_lpc hd μv
          ((hmeas.mono_ac (Measure.smul_absolutelyContinuous.trans
            (withDensity_absolutelyContinuous volume _))).eNorm)
        have hrew_int : ∀ q : ℝ,
            ∫⁻ z, ‖capSum K s m k f τ z‖ₑ ^ q ∂μv =
              L1inv * ∫⁻ z, ‖capSum K s m k f τ z‖ₑ ^ q *
                pbdWeight E (cv v) (L1 : ℝ) z := by
          intro q
          simp only [μv, polyMeasure_def, lintegral_smul_measure]
          rw [lintegral_withDensity_eq_lintegral_mul₀
            (measurable_polyWeight E (cv v) hL1pos).aemeasurable (hmeas.eNorm.pow_const q)]
          congr 1; exact lintegral_congr fun z ↦ mul_comm _ _
        simpa only [I2r, I2, Ipc, hrew_int] using hhold
      refine (Finset.sum_le_sum hcap).trans ?_
      refine (ENNReal.inner_le_Lp_mul_Lq _ _ _ Real.HolderConjugate.two_two).trans_eq ?_
      congr 2
      · refine Finset.sum_congr rfl fun τ _ ↦ ?_
        rw [← ENNReal.rpow_mul, one_div_mul_cancel (two_ne_zero' ℝ), ENNReal.rpow_one]
      · refine Finset.sum_congr rfl fun τ _ ↦ ?_
        rw [← ENNReal.rpow_mul, one_div_mul_eq_div]
    have hprod_hold :
        (∏ j : Fin (d + 1), ∑ τ ∈ descCaps K k (Ω j), I2r τ ^ (1 / r)) ^
          (r / (d : ℝ)) ≤
        l2_term v ^ (1 / (2 : ℝ)) * lpc_term v ^ (1 / (2 : ℝ)) := by
      have hrd_nn : 0 ≤ r / (d : ℝ) := by rw [hrd]; positivity
      calc _ ≤ (∏ j : Fin (d + 1),
              ((∑ τ ∈ descCaps K k (Ω j), I2 τ) ^ (1 / (2 : ℝ)) *
                (∑ τ ∈ descCaps K k (Ω j), Ipc τ ^ (2 / pc)) ^ (1 / (2 : ℝ)))) ^
              (r / (d : ℝ)) :=
            ENNReal.rpow_le_rpow (Finset.prod_le_prod fun j _ ↦ hholder_j j) hrd_nn
        _ = l2_term v ^ (1 / (2 : ℝ)) * lpc_term v ^ (1 / (2 : ℝ)) := by
            rw [Finset.prod_mul_distrib, ENNReal.mul_rpow_of_nonneg _ _ hrd_nn,
              ENNReal.prod_rpow_of_nonneg (by norm_num),
              ENNReal.prod_rpow_of_nonneg (by norm_num),
              ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
            simp only [l2_term, lpc_term, I2, Ipc, ← ENNReal.rpow_mul]
            rw [mul_comm (1 / (2 : ℝ)) (r / (d : ℝ))]
    rw [← hcancel_lhs]
    have hbi' : L1inv * ∑ w : Fin (d + 1) → Fin L,
        ENNReal.ofReal ((L : ℝ) ^ (d + 1)) *
          (∏ j : Fin (d + 1), ∑ τ ∈ descCaps K k (Ω j),
            ENNReal.ofReal ((L : ℝ)⁻¹ ^ (d + 1)) *
              ∫⁻ y, ‖capSum K s m k f τ y‖ₑ ^ (2 : ℝ) *
                pbdWeight E (cv v + (L : ℝ) • toEuclidNat w) (L : ℝ) y) ^ (r / (d : ℝ)) ≤
        ballInflationL2Const d E r ν ε₁ * ENNReal.ofReal ((L : ℝ) ^ ε₁) *
          (l2_term v ^ (1 / (2 : ℝ)) * lpc_term v ^ (1 / (2 : ℝ))) :=
      hbi.trans (mul_le_mul_right hprod_hold _)
    calc L1vol * (L1inv * ∑ w : Fin (d + 1) → Fin L, _)
        ≤ L1vol * (ballInflationL2Const d E r ν ε₁ * ENNReal.ofReal ((L : ℝ) ^ ε₁) *
            (l2_term v ^ (1 / (2 : ℝ)) * lpc_term v ^ (1 / (2 : ℝ)))) :=
          mul_le_mul_right hbi' L1vol
      _ = ballInflationL2Const d E r ν ε₁ * ENNReal.ofReal ((L : ℝ) ^ ε₁) *
            (L1vol * (l2_term v ^ (1 / (2 : ℝ)) * lpc_term v ^ (1 / (2 : ℝ)))) := by
          rw [mul_left_comm]
  -- Step 2: Sum over `v` and apply Cauchy–Schwarz in `v`
  have hsum_split :
      multilinearAvg K s m E f Ω c_Q k ^ pc ≤
        ballInflationL2Const d E r ν ε₁ * ENNReal.ofReal ((L : ℝ) ^ ε₁) *
          ((Qinv * ∑ v : Fin (d + 1) → Fin T1, L1vol * l2_term v) ^ (1 / (2 : ℝ)) *
            (Qinv * ∑ v : Fin (d + 1) → Fin T1, L1vol * lpc_term v) ^ (1 / (2 : ℝ))) := by
    rw [multilinearAvg_rpow_pc hd]
    have heq_sum : ∑ u : Fin (d + 1) → Fin T,
        ENNReal.ofReal ((L : ℝ) ^ (d + 1)) *
          (∏ j : Fin (d + 1), ∑ τ ∈ descCaps K k (Ω j),
            ENNReal.ofReal (((L : ℝ) ^ (d + 1))⁻¹) *
              ∫⁻ y, ‖capSum K s m k f τ y‖ₑ ^ (2 : ℝ) *
                pbdWeight E (c_Q + (L : ℝ) • toEuclidNat u) (L : ℝ) y) ^ (r / (d : ℝ)) =
      ∑ v : Fin (d + 1) → Fin T1, ∑ w : Fin (d + 1) → Fin L,
        ENNReal.ofReal ((L : ℝ) ^ (d + 1)) *
          (∏ j : Fin (d + 1), ∑ τ ∈ descCaps K k (Ω j),
            ENNReal.ofReal (((L : ℝ) ^ (d + 1))⁻¹) *
              ∫⁻ y, ‖capSum K s m k f τ y‖ₑ ^ (2 : ℝ) *
                pbdWeight E (cv v + (L : ℝ) • toEuclidNat w) (L : ℝ) y) ^
            (r / (d : ℝ)) := by
      rw [← Fintype.sum_prod_type']
      refine (Fintype.sum_equiv (tileSplitEquiv hk.le) _ _ fun p ↦ ?_).symm
      rw [tileSplitEquiv_center hk.le c_Q p.1 p.2]
    rw [heq_sum]
    have hcs_v : ∑ v : Fin (d + 1) → Fin T1,
        L1vol * (l2_term v ^ (1 / (2 : ℝ)) * lpc_term v ^ (1 / (2 : ℝ))) ≤
      (∑ v : Fin (d + 1) → Fin T1, L1vol * l2_term v) ^ (1 / (2 : ℝ)) *
        (∑ v : Fin (d + 1) → Fin T1, L1vol * lpc_term v) ^ (1 / (2 : ℝ)) := by
      have hrew : ∀ v, L1vol * (l2_term v ^ (1 / (2 : ℝ)) * lpc_term v ^ (1 / (2 : ℝ))) =
          (L1vol ^ (1 / (2 : ℝ)) * l2_term v ^ (1 / (2 : ℝ))) *
            (L1vol ^ (1 / (2 : ℝ)) * lpc_term v ^ (1 / (2 : ℝ))) := fun v ↦ by
        have hsq : L1vol ^ (1 / (2 : ℝ)) * L1vol ^ (1 / (2 : ℝ)) = L1vol := by
          rw [← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num),
            show (1 / (2 : ℝ)) + 1 / 2 = 1 by norm_num, ENNReal.rpow_one]
        calc L1vol * (l2_term v ^ (1 / (2 : ℝ)) * lpc_term v ^ (1 / (2 : ℝ)))
            = (L1vol ^ (1 / (2 : ℝ)) * L1vol ^ (1 / (2 : ℝ))) *
                (l2_term v ^ (1 / (2 : ℝ)) * lpc_term v ^ (1 / (2 : ℝ))) := by rw [hsq]
          _ = _ := by ring
      simp_rw [hrew]
      refine (ENNReal.inner_le_Lp_mul_Lq _ _ _ Real.HolderConjugate.two_two).trans_eq ?_
      congr 2 <;> refine Finset.sum_congr rfl fun v _ ↦ by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul,
          ← ENNReal.rpow_mul, one_div_mul_cancel (two_ne_zero' ℝ), ENNReal.rpow_one,
          ENNReal.rpow_one]
    have hQsplit : Qinv = Qinv ^ (1 / (2 : ℝ)) * Qinv ^ (1 / (2 : ℝ)) := by
      rw [← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num),
        show (1 / (2 : ℝ)) + 1 / 2 = 1 by norm_num, ENNReal.rpow_one]
    calc Qinv * ∑ v, ∑ w, _
        ≤ Qinv * ∑ v, ballInflationL2Const d E r ν ε₁ * ENNReal.ofReal ((L : ℝ) ^ ε₁) *
            (L1vol * (l2_term v ^ (1 / (2 : ℝ)) * lpc_term v ^ (1 / (2 : ℝ)))) :=
          mul_le_mul_right (Finset.sum_le_sum fun v _ ↦ hbi_v v) _
      _ = ballInflationL2Const d E r ν ε₁ * ENNReal.ofReal ((L : ℝ) ^ ε₁) *
            (Qinv * ∑ v, L1vol *
              (l2_term v ^ (1 / (2 : ℝ)) * lpc_term v ^ (1 / (2 : ℝ)))) := by
          rw [← Finset.mul_sum]; ring
      _ ≤ ballInflationL2Const d E r ν ε₁ * ENNReal.ofReal ((L : ℝ) ^ ε₁) *
            (Qinv * ((∑ v, L1vol * l2_term v) ^ (1 / (2 : ℝ)) *
              (∑ v, L1vol * lpc_term v) ^ (1 / (2 : ℝ)))) :=
          mul_le_mul_right (mul_le_mul_right hcs_v _) _
      _ = ballInflationL2Const d E r ν ε₁ * ENNReal.ofReal ((L : ℝ) ^ ε₁) *
            ((Qinv * ∑ v, L1vol * l2_term v) ^ (1 / (2 : ℝ)) *
              (Qinv * ∑ v, L1vol * lpc_term v) ^ (1 / (2 : ℝ))) := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
            ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
          conv_lhs => rw [hQsplit]
          ring
  -- Step 3: Bound the `L²` factor via `weighted_l2_orth_capSum` → `A_{k+1}(Q)^{pc}`
  have hl2_bound : Qinv * ∑ v : Fin (d + 1) → Fin T1, L1vol * l2_term v ≤
      localOrthConst d E ^ pc * multilinearAvg K s m E f Ω c_Q (k + 1) ^ pc := by
    rw [multilinearAvg_rpow_pc hd, mul_left_comm]
    refine mul_le_mul_right ?_ _
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun v _ ↦ ?_
    rw [mul_left_comm]
    refine mul_le_mul_right ?_ _
    have hj_orth : ∀ j : Fin (d + 1),
        ∑ τ ∈ descCaps K k (Ω j),
          L1inv * ∫⁻ y, ‖capSum K s m k f τ y‖ₑ ^ (2 : ℝ) *
            pbdWeight E (cv v) (L1 : ℝ) y ≤
        localOrthConst d E ^ (2 : ℝ) *
          ∑ τ' ∈ descCaps K (k + 1) (Ω j),
            L1inv * ∫⁻ y, ‖capSum K s m (k + 1) f τ' y‖ₑ ^ (2 : ℝ) *
              pbdWeight E (cv v) (L1 : ℝ) y := by
      intro j
      rw [← biUnion_descCaps_nextSubCaps hK (Ω j),
        Finset.sum_biUnion (fun τ₁ _ τ₂ _ hne ↦ nextSubCaps_disjoint hne), Finset.mul_sum]
      refine Finset.sum_le_sum fun τ _ ↦ ?_
      rw [← Finset.mul_sum, mul_left_comm]
      exact mul_le_mul_right (weighted_l2_orth_capSum hK hm hk hE hf (cv v) τ) _
    have hrd_nn : 0 ≤ r / (d : ℝ) := by rw [hrd]; positivity
    calc l2_term v
        ≤ (∏ j : Fin (d + 1),
            (localOrthConst d E ^ (2 : ℝ) *
              ∑ τ' ∈ descCaps K (k + 1) (Ω j),
                L1inv * ∫⁻ y, ‖capSum K s m (k + 1) f τ' y‖ₑ ^ (2 : ℝ) *
                  pbdWeight E (cv v) (L1 : ℝ) y)) ^ (r / (d : ℝ)) :=
          ENNReal.rpow_le_rpow (Finset.prod_le_prod fun j _ ↦ hj_orth j) hrd_nn
      _ = localOrthConst d E ^ pc *
            (∏ j : Fin (d + 1), ∑ τ' ∈ descCaps K (k + 1) (Ω j),
              L1inv * ∫⁻ y, ‖capSum K s m (k + 1) f τ' y‖ₑ ^ (2 : ℝ) *
                pbdWeight E (cv v) (L1 : ℝ) y) ^ (r / (d : ℝ)) := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
            ENNReal.mul_rpow_of_nonneg _ _ hrd_nn, ← ENNReal.rpow_natCast,
            ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
          congr 2; rw [hrd]; field_simp [hd1_pos.ne']
  -- Step 4: Bound `L^{pc}` factor via `tile_lpc_avg_le_big_cube` + `weighted_lpc_rescale_capSum`
  have hlpc_bound : Qinv * ∑ v : Fin (d + 1) → Fin T1, L1vol * lpc_term v ≤
      tileWeightConst (d + 1) E * (rescaleWeightConst d E * D_k) ^ pc *
        multilinearLpc K s m E f Ω c_Q ^ pc := by
    have hLT_eq : ((L1 * T1 : ℕ) : ℝ) = (N : ℝ) ^ 2 := by
      exact_mod_cast scaleL_mul_tileCount (Nat.succ_le_of_lt hk)
    have htile := tile_lpc_avg_le_big_cube hd (scaleL_pos hK (k + 1))
      (tileCount_pos hK s hm (k + 1)) hE (fun j ↦ descCaps K k (Ω j)) (capSum K s m k f)
      (fun _ τ _ ↦ (capSum_mem_fourierSupportedIn hK hm hk.le hf τ).1.aestronglyMeasurable) c_Q
    dsimp only [L1, T1, N] at hLT_eq
    rw [hLT_eq] at htile
    refine htile.trans ?_
    rw [multilinearLpc_rpow_pc hd, mul_assoc]
    refine mul_le_mul_right ?_ _
    let Jcap : (Fin d → Fin L) → ℝ≥0∞ := fun τ ↦
      Qinv * ∫⁻ y, ‖capSum K s m k f τ y‖ₑ ^ pc * pbdWeight E c_Q ((N : ℝ) ^ 2) y
    let Jtop : (Fin d → Fin N) → ℝ≥0∞ := fun θ ↦
      Qinv * ∫⁻ y, ‖f θ y‖ₑ ^ pc * pbdWeight E c_Q ((N : ℝ) ^ 2) y
    have hresc_j : ∀ j : Fin (d + 1),
        (∑ τ ∈ descCaps K k (Ω j), Jcap τ ^ (2 / pc)) ^ (r / (d : ℝ)) ≤
        (rescaleWeightConst d E * D_k) ^ (pc / ((d + 1 : ℕ) : ℝ)) *
          (∑ θ ∈ topSubCaps K s m 0 (fun i ↦ Fin.cast (scaleL_zero K).symm (Ω j i)),
            Jtop θ ^ (2 / pc)) ^ (r / (d : ℝ)) := by
      intro j
      have hsum_le : ∑ τ ∈ descCaps K k (Ω j), Jcap τ ^ (2 / pc) ≤
          (rescaleWeightConst d E * D_k) ^ (2 : ℝ) *
            ∑ θ ∈ topSubCaps K s m 0 (fun i ↦ Fin.cast (scaleL_zero K).symm (Ω j i)),
              Jtop θ ^ (2 / pc) := by
        rw [← biUnion_descCaps_topSubCaps hK hm hk.le (Ω j),
          Finset.sum_biUnion (fun τ₁ _ τ₂ _ hne ↦ topSubCaps_disjoint hne), Finset.mul_sum]
        exact Finset.sum_le_sum fun τ _ ↦
          weighted_lpc_rescale_capSum hd hK hm hk.le hE hdec_k hf c_Q τ
      refine (ENNReal.rpow_le_rpow hsum_le (by rw [hrd]; positivity)).trans_eq ?_
      rw [ENNReal.mul_rpow_of_nonneg _ _ (by rw [hrd]; positivity), ← ENNReal.rpow_mul]
      congr 2; rw [hrd]; field_simp [hd1_pos.ne']
    calc ∏ j : Fin (d + 1), _
        ≤ ∏ j : Fin (d + 1),
            ((rescaleWeightConst d E * D_k) ^ (pc / ((d + 1 : ℕ) : ℝ)) * _) :=
          Finset.prod_le_prod fun j _ ↦ hresc_j j
      _ = (rescaleWeightConst d E * D_k) ^ pc * ∏ j : Fin (d + 1), _ := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
            ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, div_mul_cancel₀ _ hd1_pos.ne']
  -- Step 5: Combine Steps 2–4 and raise to `1 / pc`
  have hcomb : multilinearAvg K s m E f Ω c_Q k ^ pc ≤
      (scaleStepConst d E ν ε₁ * ENNReal.ofReal ((L : ℝ) ^ (ε₁ / pc)) *
        D_k ^ (1 / (2 : ℝ)) * multilinearAvg K s m E f Ω c_Q (k + 1) ^ (1 / (2 : ℝ)) *
        multilinearLpc K s m E f Ω c_Q ^ (1 / (2 : ℝ))) ^ pc := by
    refine hsum_split.trans ?_
    refine (mul_le_mul_right (mul_le_mul' (ENNReal.rpow_le_rpow hl2_bound (by norm_num))
      (ENNReal.rpow_le_rpow hlpc_bound (by norm_num))) _).trans_eq ?_
    simp only [scaleStepConst]
    rw [ENNReal.mul_rpow_of_nonneg _ _ hpc0.le, ENNReal.mul_rpow_of_nonneg _ _ hpc0.le,
      ENNReal.mul_rpow_of_nonneg _ _ hpc0.le, ENNReal.mul_rpow_of_nonneg _ _ hpc0.le,
      ENNReal.mul_rpow_of_nonneg _ _ hpc0.le, ENNReal.mul_rpow_of_nonneg _ _ hpc0.le,
      ENNReal.mul_rpow_of_nonneg _ _ hpc0.le,
      ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
      ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ENNReal.mul_rpow_of_nonneg _ _ hpc0.le,
      ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
      ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos hLpos _), ← Real.rpow_mul hLpos.le,
      div_mul_cancel₀ _ hpc0.ne']
    simp only [← ENNReal.rpow_mul]
    have h0 : (1 / paraboloidCritReal d) * pc = 1 := one_div_mul_cancel hpc0.ne'
    have h1 : (1 / (2 * pc)) * pc = 1 / 2 := by field_simp [hpc0.ne']
    have h2 : pc * (1 / (2 : ℝ)) = 1 / 2 * pc := by ring
    rw [h0, ENNReal.rpow_one, h1, h2]
    dsimp only [r]
    ring
  have hfin := ENNReal.rpow_le_rpow hcomb (one_div_nonneg.2 hpc0.le)
  rwa [← ENNReal.rpow_mul, ← ENNReal.rpow_mul, mul_one_div_cancel hpc0.ne',
    ENNReal.rpow_one, ENNReal.rpow_one] at hfin

/-- Constant for the terminal step (`k = s`) of the multiscale iteration. -/
noncomputable def scaleTermConst (d : ℕ) (E : ℝ) : ℝ≥0∞ :=
  weightL2ToLpcConst d E ^ (1 / (2 : ℝ)) *
    tileWeightConst (d + 1) E ^ (1 / paraboloidCritReal d) *
    rescaleWeightConst d E

/-- Finiteness of `scaleTermConst d E` for `1 ≤ d` and `d + 1 < E`. -/
lemma scaleTermConst_ne_top {d : ℕ} (hd : 1 ≤ d) {E : ℝ} (hE : ((d + 1 : ℕ) : ℝ) < E) :
    scaleTermConst d E ≠ ∞ :=
  ENNReal.mul_ne_top
    (ENNReal.mul_ne_top
      (ENNReal.rpow_ne_top_of_nonneg (by norm_num) (weightL2ToLpcConst_ne_top hd hE))
      (ENNReal.rpow_ne_top_of_nonneg (one_div_nonneg.2 (paraboloidCritReal_pos hd).le)
        (tileWeightConst_ne_top hE)))
    (rescaleWeightConst_ne_top hE)

/-- **Terminal scale bound (`k = s`)**: bounds `A_s(Q)` directly by `C_term * D(m) * B_N(Q)`
via `L²_# ≤ C * L^{p_c}_#`, `tile_lpc_avg_le_big_cube`, and `weightedParabolicRescaling`. -/
theorem multilinearAvg_terminal_le {d K s m : ℕ} (hd : 1 ≤ d) (hK : 1 ≤ K) (hm : 1 ≤ m)
    {E : ℝ} (hE : ((d + 1 : ℕ) : ℝ) < E) (Ω : Fin (d + 1) → Fin d → Fin K)
    {D_s : ℝ≥0∞}
    (hdec_s : HasLpDecoupling Finset.univ
      (fun j : Fin d → Fin m ↦ fourierSupportedIn (paraboloidCap d m j))
      2 (paraboloidCritENNReal d) D_s volume)
    {f : (Fin d → Fin (topScale K s m)) → EuclideanSpace ℝ (Fin (d + 1)) → ℂ}
    (hf : ∀ θ, f θ ∈ fourierSupportedIn (paraboloidCap d (topScale K s m) θ))
    (c_Q : EuclideanSpace ℝ (Fin (d + 1))) :
    multilinearAvg K s m E f Ω c_Q s ≤
      scaleTermConst d E * D_s * multilinearLpc K s m E f Ω c_Q := by
  have hd1_pos : (0 : ℝ) < ((d + 1 : ℕ) : ℝ) := Nat.cast_pos.2 (Nat.succ_pos d)
  set pc : ℝ := paraboloidCritReal d
  set r : ℝ := ballInflationR d
  have hpc0 : 0 < pc := paraboloidCritReal_pos hd
  have hrd : r / (d : ℝ) = pc / (2 * ((d + 1 : ℕ) : ℝ)) := ballInflationR_div_eq hd
  have hrd_nn : 0 ≤ r / (d : ℝ) := by rw [hrd]; positivity
  let Ls : ℕ := scaleL K s
  let Ts : ℕ := tileCount K s m s
  let N : ℕ := topScale K s m
  have hLs_pos : (0 : ℝ) < Ls := Nat.cast_pos.2 (scaleL_pos hK s)
  have hLT_eq : ((scaleL K s * tileCount K s m s : ℕ) : ℝ) = (topScale K s m : ℝ) ^ 2 := by
    exact_mod_cast scaleL_mul_tileCount (le_refl s)
  set Qinv : ℝ≥0∞ := ENNReal.ofReal ((((N : ℝ) ^ 2) ^ (d + 1))⁻¹)
  have hdec_rem : HasLpDecoupling Finset.univ
      (fun j : Fin d → Fin (remScale K s m s) ↦
        fourierSupportedIn (paraboloidCap d (remScale K s m s) j))
      2 (paraboloidCritENNReal d) D_s volume := by
    rw [remScale_self]; exact hdec_s
  have hcomb : multilinearAvg K s m E f Ω c_Q s ^ pc ≤
      (scaleTermConst d E * D_s * multilinearLpc K s m E f Ω c_Q) ^ pc := by
    rw [multilinearAvg_rpow_pc hd]
    have hstep1 : Qinv * ∑ u : Fin (d + 1) → Fin Ts,
        ENNReal.ofReal ((Ls : ℝ) ^ (d + 1)) *
          (∏ j : Fin (d + 1), ∑ τ ∈ descCaps K s (Ω j),
            ENNReal.ofReal (((Ls : ℝ) ^ (d + 1))⁻¹) *
              ∫⁻ y, ‖capSum K s m s f τ y‖ₑ ^ (2 : ℝ) *
                pbdWeight E (c_Q + (Ls : ℝ) • toEuclidNat u) (Ls : ℝ) y) ^
            (r / (d : ℝ)) ≤
        weightL2ToLpcConst d E ^ (pc / 2) *
          (Qinv * ∑ u : Fin (d + 1) → Fin Ts,
            ENNReal.ofReal ((Ls : ℝ) ^ (d + 1)) *
              (∏ j : Fin (d + 1), ∑ τ ∈ descCaps K s (Ω j),
                (ENNReal.ofReal (((Ls : ℝ) ^ (d + 1))⁻¹) *
                  ∫⁻ y, ‖capSum K s m s f τ y‖ₑ ^ pc *
                    pbdWeight E (c_Q + (Ls : ℝ) • toEuclidNat u) (Ls : ℝ) y) ^ (2 / pc)) ^
                (r / (d : ℝ))) := by
      rw [mul_left_comm]
      refine mul_le_mul_right ?_ _
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun u _ ↦ ?_
      rw [mul_left_comm]
      refine mul_le_mul_right ?_ _
      have hu_j : ∀ j : Fin (d + 1),
          ∑ τ ∈ descCaps K s (Ω j),
            ENNReal.ofReal (((Ls : ℝ) ^ (d + 1))⁻¹) *
              ∫⁻ y, ‖capSum K s m s f τ y‖ₑ ^ (2 : ℝ) *
                pbdWeight E (c_Q + (Ls : ℝ) • toEuclidNat u) (Ls : ℝ) y ≤
          weightL2ToLpcConst d E *
            ∑ τ ∈ descCaps K s (Ω j),
              (ENNReal.ofReal (((Ls : ℝ) ^ (d + 1))⁻¹) *
                ∫⁻ y, ‖capSum K s m s f τ y‖ₑ ^ pc *
                  pbdWeight E (c_Q + (Ls : ℝ) • toEuclidNat u) (Ls : ℝ) y) ^ (2 / pc) := by
        intro j
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun τ _ ↦ lintegral_sq_polyWeight_le_lpc hd hE hLs_pos _
          (capSum_mem_fourierSupportedIn hK hm le_rfl hf τ).1.aestronglyMeasurable
      calc _ ≤ (∏ j : Fin (d + 1), (weightL2ToLpcConst d E * _)) ^ (r / (d : ℝ)) :=
            ENNReal.rpow_le_rpow (Finset.prod_le_prod fun j _ ↦ hu_j j) hrd_nn
        _ = weightL2ToLpcConst d E ^ (pc / 2) * _ := by
            rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
              ENNReal.mul_rpow_of_nonneg _ _ hrd_nn, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
            congr 2; rw [hrd]; field_simp [hd1_pos.ne']
    have htile := tile_lpc_avg_le_big_cube hd (scaleL_pos hK s) (tileCount_pos hK s hm s) hE
      (fun j ↦ descCaps K s (Ω j)) (capSum K s m s f)
      (fun _ τ _ ↦ (capSum_mem_fourierSupportedIn hK hm le_rfl hf τ).1.aestronglyMeasurable) c_Q
    rw [hLT_eq] at htile
    let Jcap : (Fin d → Fin Ls) → ℝ≥0∞ := fun τ ↦
      Qinv * ∫⁻ y, ‖capSum K s m s f τ y‖ₑ ^ pc * pbdWeight E c_Q ((N : ℝ) ^ 2) y
    let Jtop : (Fin d → Fin N) → ℝ≥0∞ := fun θ ↦
      Qinv * ∫⁻ y, ‖f θ y‖ₑ ^ pc * pbdWeight E c_Q ((N : ℝ) ^ 2) y
    have hresc_j : ∀ j : Fin (d + 1),
        (∑ τ ∈ descCaps K s (Ω j), Jcap τ ^ (2 / pc)) ^ (r / (d : ℝ)) ≤
        (rescaleWeightConst d E * D_s) ^ (pc / ((d + 1 : ℕ) : ℝ)) *
          (∑ θ ∈ topSubCaps K s m 0 (fun i ↦ Fin.cast (scaleL_zero K).symm (Ω j i)),
            Jtop θ ^ (2 / pc)) ^ (r / (d : ℝ)) := by
      intro j
      have hsum_le : ∑ τ ∈ descCaps K s (Ω j), Jcap τ ^ (2 / pc) ≤
          (rescaleWeightConst d E * D_s) ^ (2 : ℝ) *
            ∑ θ ∈ topSubCaps K s m 0 (fun i ↦ Fin.cast (scaleL_zero K).symm (Ω j i)),
              Jtop θ ^ (2 / pc) := by
        rw [← biUnion_descCaps_topSubCaps hK hm le_rfl (Ω j),
          Finset.sum_biUnion (fun τ₁ _ τ₂ _ hne ↦ topSubCaps_disjoint hne), Finset.mul_sum]
        exact Finset.sum_le_sum fun τ _ ↦
          weighted_lpc_rescale_capSum hd hK hm le_rfl hE hdec_rem hf c_Q τ
      refine (ENNReal.rpow_le_rpow hsum_le hrd_nn).trans_eq ?_
      rw [ENNReal.mul_rpow_of_nonneg _ _ hrd_nn, ← ENNReal.rpow_mul]
      congr 2; rw [hrd]; field_simp [hd1_pos.ne']
    refine hstep1.trans ((mul_le_mul_right htile _).trans ?_)
    calc weightL2ToLpcConst d E ^ (pc / 2) * (tileWeightConst (d + 1) E * ∏ j : Fin (d + 1), _)
        ≤ weightL2ToLpcConst d E ^ (pc / 2) * (tileWeightConst (d + 1) E *
            ∏ j : Fin (d + 1),
              ((rescaleWeightConst d E * D_s) ^ (pc / ((d + 1 : ℕ) : ℝ)) * _)) :=
          mul_le_mul_right (mul_le_mul_right (Finset.prod_le_prod fun j _ ↦ hresc_j j) _) _
      _ = (scaleTermConst d E * D_s * multilinearLpc K s m E f Ω c_Q) ^ pc := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
            ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, div_mul_cancel₀ _ hd1_pos.ne',
            ← multilinearLpc_rpow_pc hd]
          simp only [scaleTermConst]
          rw [ENNReal.mul_rpow_of_nonneg _ _ hpc0.le, ENNReal.mul_rpow_of_nonneg _ _ hpc0.le,
            ENNReal.mul_rpow_of_nonneg _ _ hpc0.le, ENNReal.mul_rpow_of_nonneg _ _ hpc0.le,
            ENNReal.mul_rpow_of_nonneg _ _ hpc0.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
            one_div_mul_cancel hpc0.ne', ENNReal.rpow_one, one_div_mul_eq_div]
          ring
  have hfin := ENNReal.rpow_le_rpow hcomb (one_div_nonneg.2 hpc0.le)
  rwa [← ENNReal.rpow_mul, ← ENNReal.rpow_mul, mul_one_div_cancel hpc0.ne',
    ENNReal.rpow_one, ENNReal.rpow_one] at hfin

end IterationStep


/-! ### Unrolling the multiscale iteration and global multilinear decoupling -/

section UnrollAndGlobal

/-- Unrolled multiscale iteration constant, completely independent of `K, s, m, N`. -/
noncomputable def multilinearIterConst (d : ℕ) (E ν ε₁ : ℝ) : ℝ≥0∞ :=
  max 1 (scaleStepConst d E ν ε₁) ^ (2 : ℝ) *
    max 1 (scaleTermConst d E) *
    (ENNReal.ofReal ((1 + ((d + 1 : ℕ) : ℝ)) ^ E) * latticeSumConst (d + 1) E) ^
      (1 / paraboloidCritReal d)

/-- Finiteness of `multilinearIterConst d E ν ε₁` for `1 ≤ d` and `d + 1 < E`. -/
lemma multilinearIterConst_ne_top {d : ℕ} (hd : 1 ≤ d) {E ν ε₁ : ℝ}
    (hE : ((d + 1 : ℕ) : ℝ) < E) :
    multilinearIterConst d E ν ε₁ ≠ ∞ := by
  have hpc0 : 0 < paraboloidCritReal d := paraboloidCritReal_pos hd
  refine ENNReal.mul_ne_top (ENNReal.mul_ne_top ?_ ?_) ?_
  · exact ENNReal.rpow_ne_top_of_nonneg (by norm_num)
      (max_ne_top ENNReal.one_ne_top (scaleStepConst_ne_top hd hE))
  · exact max_ne_top ENNReal.one_ne_top (scaleTermConst_ne_top hd hE)
  · exact ENNReal.rpow_ne_top_of_nonneg (one_div_nonneg.2 hpc0.le)
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (latticeSumConst_ne_top hE))

/-- Auxiliary backward induction unrolling `j` ball-inflation steps from `s - j` to `s`. -/
lemma multilinearAvg_unroll_aux {d K s m : ℕ} (hd : 1 ≤ d) (hK : 1 ≤ K) (hm : 1 ≤ m)
    {E ν ε₁ : ℝ} (hE : ((d + 1 : ℕ) : ℝ) < E) (hν : 0 < ν) (hε₁ : 0 < ε₁)
    (Ω : Fin (d + 1) → Fin d → Fin K)
    (hΩ_trans : ∀ u : Fin (d + 1) → Fin d → ℝ,
      (∀ j i, ((Ω j i : ℕ) : ℝ) / (K : ℝ) ≤ u j i ∧
        u j i ≤ (((Ω j i : ℕ) + 1 : ℕ) : ℝ) / (K : ℝ)) →
      ν ≤ |Matrix.det (fun i j : Fin d ↦ u j.succ i - u 0 i)|)
    (D : ℕ → ℝ≥0∞)
    (hdec : ∀ k ≤ s, HasLpDecoupling Finset.univ
      (fun j : Fin d → Fin (remScale K s m k) ↦
        fourierSupportedIn (paraboloidCap d (remScale K s m k) j))
      2 (paraboloidCritENNReal d) (D (remScale K s m k)) volume)
    {f : (Fin d → Fin (topScale K s m)) → EuclideanSpace ℝ (Fin (d + 1)) → ℂ}
    (hf : ∀ θ, f θ ∈ fourierSupportedIn (paraboloidCap d (topScale K s m) θ))
    (c_Q : EuclideanSpace ℝ (Fin (d + 1))) :
    ∀ j : ℕ, j ≤ s →
      multilinearAvg K s m E f Ω c_Q (s - j) ≤
        max 1 (scaleStepConst d E ν ε₁) ^ (2 - 2 / (2 : ℝ) ^ j) *
          max 1 (scaleTermConst d E) ^ (1 / (2 : ℝ) ^ j) *
          ENNReal.ofReal
            ((K : ℝ) ^ ((j : ℝ) * (2 : ℝ) ^ (s - j) * ε₁ / paraboloidCritReal d)) *
          (∏ i : Fin j, D (remScale K s m (s - j + i.1)) ^ (1 / (2 : ℝ) ^ (i.1 + 1))) *
          D m ^ (1 / (2 : ℝ) ^ j) *
          multilinearLpc K s m E f Ω c_Q := by
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.2 hK
  set pc : ℝ := paraboloidCritReal d
  have hpc0 : 0 < pc := paraboloidCritReal_pos hd
  set Cs : ℝ≥0∞ := max 1 (scaleStepConst d E ν ε₁)
  set Ct : ℝ≥0∞ := max 1 (scaleTermConst d E)
  intro j
  induction j with
  | zero =>
    intro _
    simp only [Nat.sub_zero, pow_zero, div_one, sub_self, ENNReal.rpow_zero, ENNReal.rpow_one,
      one_mul, Nat.cast_zero, zero_mul, zero_div, Real.rpow_zero, ENNReal.ofReal_one,
      Finset.univ_eq_empty, Finset.prod_empty, mul_one]
    have hdec_s : HasLpDecoupling Finset.univ
        (fun j : Fin d → Fin m ↦ fourierSupportedIn (paraboloidCap d m j))
        2 (paraboloidCritENNReal d) (D m) volume := by
      have h0 := hdec s le_rfl
      rw [remScale_self] at h0
      exact h0
    exact (multilinearAvg_terminal_le hd hK hm hE Ω hdec_s hf c_Q).trans
      (mul_le_mul_left (mul_le_mul_left (le_max_right 1 _) _) _)
  | succ j ih =>
    intro hj1
    have hj : j ≤ s := (Nat.le_succ j).trans hj1
    set k : ℕ := s - (j + 1)
    have hk_lt : k < s := by omega
    have hk_succ : k + 1 = s - j := by omega
    have hstep := multilinearAvg_step_le hd hK hm hk_lt hE hν hε₁ Ω hΩ_trans
      (hdec k hk_lt.le) hf c_Q
    have hih := ih hj
    rw [← hk_succ] at hih
    have h2j_pos : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
    have hstep_cs : scaleStepConst d E ν ε₁ ≤ Cs := le_max_right 1 _
    have hK_step : ENNReal.ofReal ((scaleL K k : ℝ) ^ (ε₁ / pc)) =
        ENNReal.ofReal ((K : ℝ) ^ ((2 : ℝ) ^ k * ε₁ / pc)) := by
      congr 1
      simp only [scaleL_eq, Nat.cast_pow, ← Real.rpow_natCast (K : ℝ) (2 ^ k),
        ← Real.rpow_mul hKpos.le, Nat.cast_pow, Nat.cast_ofNat]
      congr 1; ring
    have hcomb_K :
        ENNReal.ofReal ((K : ℝ) ^ ((2 : ℝ) ^ k * ε₁ / pc)) *
          ENNReal.ofReal ((K : ℝ) ^ ((j : ℝ) * (2 : ℝ) ^ (k + 1) * ε₁ / pc)) ^
            (1 / (2 : ℝ)) =
        ENNReal.ofReal ((K : ℝ) ^ (((j + 1 : ℕ) : ℝ) * (2 : ℝ) ^ k * ε₁ / pc)) := by
      rw [ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos hKpos _), ← Real.rpow_mul hKpos.le,
        ← ENNReal.ofReal_mul (Real.rpow_pos_of_pos hKpos _).le, ← Real.rpow_add hKpos]
      congr 2
      push_cast
      rw [pow_succ]
      ring
    have hcomb_Cs : Cs * (Cs ^ (2 - 2 / (2 : ℝ) ^ j)) ^ (1 / (2 : ℝ)) =
        Cs ^ (2 - 2 / (2 : ℝ) ^ (j + 1)) := by
      have hnonneg : 0 ≤ 2 - 2 / (2 : ℝ) ^ j := by
        rw [sub_nonneg, div_le_iff₀ h2j_pos]
        have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num)
        linarith
      calc Cs * (Cs ^ (2 - 2 / (2 : ℝ) ^ j)) ^ (1 / (2 : ℝ))
          = Cs ^ (1 : ℝ) * Cs ^ ((2 - 2 / (2 : ℝ) ^ j) * (1 / (2 : ℝ))) := by
            rw [ENNReal.rpow_one, ← ENNReal.rpow_mul]
        _ = Cs ^ (1 + (2 - 2 / (2 : ℝ) ^ j) * (1 / (2 : ℝ))) :=
            (ENNReal.rpow_add_of_nonneg _ _ zero_le_one (by positivity)).symm
        _ = Cs ^ (2 - 2 / (2 : ℝ) ^ (j + 1)) := by
            congr 1; rw [pow_succ]; field_simp [h2j_pos.ne']; ring
    have hcomb_Ct :
        (Ct ^ (1 / (2 : ℝ) ^ j)) ^ (1 / (2 : ℝ)) = Ct ^ (1 / (2 : ℝ) ^ (j + 1)) := by
      rw [← ENNReal.rpow_mul]; congr 1; rw [pow_succ]; ring
    have hcomb_Dm :
        (D m ^ (1 / (2 : ℝ) ^ j)) ^ (1 / (2 : ℝ)) = D m ^ (1 / (2 : ℝ) ^ (j + 1)) := by
      rw [← ENNReal.rpow_mul]; congr 1; rw [pow_succ]; ring
    have hcomb_prod :
        D (remScale K s m k) ^ (1 / (2 : ℝ)) *
          (∏ i : Fin j, D (remScale K s m (k + 1 + i.1)) ^ (1 / (2 : ℝ) ^ (i.1 + 1))) ^
            (1 / (2 : ℝ)) =
        ∏ i : Fin (j + 1), D (remScale K s m (k + i.1)) ^ (1 / (2 : ℝ) ^ (i.1 + 1)) := by
      rw [Fin.prod_univ_succ]
      simp only [Fin.val_zero, add_zero, zero_add, pow_one, Fin.val_succ]
      congr 1
      rw [← ENNReal.prod_rpow_of_nonneg (by norm_num)]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [← ENNReal.rpow_mul]
      have hidx : k + 1 + i.1 = k + (i.1 + 1) := by omega
      rw [hidx]
      congr 1
      rw [pow_succ]; ring
    have hB_eq : multilinearLpc K s m E f Ω c_Q ^ (1 / (2 : ℝ)) *
        multilinearLpc K s m E f Ω c_Q ^ (1 / (2 : ℝ)) = multilinearLpc K s m E f Ω c_Q := by
      rw [← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num),
        show (1 / (2 : ℝ)) + 1 / 2 = 1 by norm_num, ENNReal.rpow_one]
    calc multilinearAvg K s m E f Ω c_Q k
        ≤ Cs * ENNReal.ofReal ((K : ℝ) ^ ((2 : ℝ) ^ k * ε₁ / pc)) *
            D (remScale K s m k) ^ (1 / (2 : ℝ)) *
            multilinearAvg K s m E f Ω c_Q (k + 1) ^ (1 / (2 : ℝ)) *
            multilinearLpc K s m E f Ω c_Q ^ (1 / (2 : ℝ)) := by
          rw [← hK_step]
          exact hstep.trans (mul_le_mul_left (mul_le_mul_left (mul_le_mul_left
            (mul_le_mul_left hstep_cs _) _) _) _)
      _ ≤ Cs * ENNReal.ofReal ((K : ℝ) ^ ((2 : ℝ) ^ k * ε₁ / pc)) *
            D (remScale K s m k) ^ (1 / (2 : ℝ)) *
            (Cs ^ (2 - 2 / (2 : ℝ) ^ j) * Ct ^ (1 / (2 : ℝ) ^ j) *
              ENNReal.ofReal ((K : ℝ) ^ ((j : ℝ) * (2 : ℝ) ^ (k + 1) * ε₁ / pc)) *
              (∏ i : Fin j, D (remScale K s m (k + 1 + i.1)) ^ (1 / (2 : ℝ) ^ (i.1 + 1))) *
              D m ^ (1 / (2 : ℝ) ^ j) * multilinearLpc K s m E f Ω c_Q) ^ (1 / (2 : ℝ)) *
            multilinearLpc K s m E f Ω c_Q ^ (1 / (2 : ℝ)) := by
          refine mul_le_mul_left (mul_le_mul_right (ENNReal.rpow_le_rpow ?_ (by norm_num)) _) _
          simpa only [← hk_succ] using hih
      _ = Cs ^ (2 - 2 / (2 : ℝ) ^ (j + 1)) * Ct ^ (1 / (2 : ℝ) ^ (j + 1)) *
            ENNReal.ofReal ((K : ℝ) ^ (((j + 1 : ℕ) : ℝ) * (2 : ℝ) ^ k * ε₁ / pc)) *
            (∏ i : Fin (j + 1), D (remScale K s m (k + i.1)) ^ (1 / (2 : ℝ) ^ (i.1 + 1))) *
            D m ^ (1 / (2 : ℝ) ^ (j + 1)) * multilinearLpc K s m E f Ω c_Q := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
            ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
            ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
            ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
            ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
          conv_rhs =>
            rw [← hcomb_Cs, ← hcomb_Ct, ← hcomb_K, ← hcomb_prod, ← hcomb_Dm, ← hB_eq]
          ring

/-- **Unrolled multiscale ball-inflation bound** on a single `N²`-cube `Q`. -/
theorem multilinearAvg_unroll_le {d K s m : ℕ} (hd : 1 ≤ d) (hK : 1 ≤ K) (hm : 1 ≤ m)
    {E ν ε₁ : ℝ} (hE : ((d + 1 : ℕ) : ℝ) < E) (hν : 0 < ν) (hε₁ : 0 < ε₁)
    (Ω : Fin (d + 1) → Fin d → Fin K)
    (hΩ_trans : ∀ u : Fin (d + 1) → Fin d → ℝ,
      (∀ j i, ((Ω j i : ℕ) : ℝ) / (K : ℝ) ≤ u j i ∧
        u j i ≤ (((Ω j i : ℕ) + 1 : ℕ) : ℝ) / (K : ℝ)) →
      ν ≤ |Matrix.det (fun i j : Fin d ↦ u j.succ i - u 0 i)|)
    (D : ℕ → ℝ≥0∞)
    (hdec : ∀ k ≤ s, HasLpDecoupling Finset.univ
      (fun j : Fin d → Fin (remScale K s m k) ↦
        fourierSupportedIn (paraboloidCap d (remScale K s m k) j))
      2 (paraboloidCritENNReal d) (D (remScale K s m k)) volume)
    {f : (Fin d → Fin (topScale K s m)) → EuclideanSpace ℝ (Fin (d + 1)) → ℂ}
    (hf : ∀ θ, f θ ∈ fourierSupportedIn (paraboloidCap d (topScale K s m) θ))
    (c_Q : EuclideanSpace ℝ (Fin (d + 1))) :
    multilinearAvg K s m E f Ω c_Q 0 ≤
      max 1 (scaleStepConst d E ν ε₁) ^ (2 : ℝ) *
        max 1 (scaleTermConst d E) *
        ENNReal.ofReal ((K : ℝ) ^ ((s : ℝ) * ε₁ / paraboloidCritReal d)) *
        (∏ k : Fin s, D (remScale K s m k.1) ^ (1 / (2 : ℝ) ^ (k.1 + 1))) *
        D m ^ (1 / (2 : ℝ) ^ s) *
        multilinearLpc K s m E f Ω c_Q := by
  have haux := multilinearAvg_unroll_aux hd hK hm hE hν hε₁ Ω hΩ_trans D hdec hf c_Q s le_rfl
  simp only [Nat.sub_self, pow_zero, mul_one, zero_add] at haux
  refine haux.trans ?_
  have h2s_pos : (0 : ℝ) < (2 : ℝ) ^ s := by positivity
  have h2s_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ s := one_le_pow₀ (by norm_num)
  have hcs_le : max 1 (scaleStepConst d E ν ε₁) ^ (2 - 2 / (2 : ℝ) ^ s) ≤
      max 1 (scaleStepConst d E ν ε₁) ^ (2 : ℝ) :=
    ENNReal.rpow_le_rpow_of_exponent_le (le_max_left 1 _)
      (by linarith [div_pos zero_lt_two h2s_pos])
  have hct_le :
      max 1 (scaleTermConst d E) ^ (1 / (2 : ℝ) ^ s) ≤ max 1 (scaleTermConst d E) := by
    calc max 1 (scaleTermConst d E) ^ (1 / (2 : ℝ) ^ s)
        ≤ max 1 (scaleTermConst d E) ^ (1 : ℝ) :=
          ENNReal.rpow_le_rpow_of_exponent_le (le_max_left 1 _) ((div_le_one h2s_pos).2 h2s_ge1)
      _ = max 1 (scaleTermConst d E) := ENNReal.rpow_one _
  gcongr

/-- Integer Euclidean-division bijection `(ℤ × Fin T) ≃ ℤ` for `1 ≤ T`. -/
def intDivModEquiv (T : ℕ) (hT : 1 ≤ T) : (ℤ × Fin T) ≃ ℤ where
  toFun p := p.1 * (T : ℤ) + (p.2 : ℤ)
  invFun z := (z / (T : ℤ), ⟨(z % (T : ℤ)).toNat, by
    have hT0 : (0 : ℤ) < (T : ℤ) := by exact_mod_cast hT
    have hmod_nn : 0 ≤ z % (T : ℤ) := Int.emod_nonneg z hT0.ne'
    have hmod_lt : z % (T : ℤ) < (T : ℤ) := Int.emod_lt_of_pos z hT0
    omega⟩)
  left_inv p := by
    have hT0 : (0 : ℤ) < (T : ℤ) := by exact_mod_cast hT
    have hp2_nn : (0 : ℤ) ≤ (p.2 : ℤ) := Int.natCast_nonneg _
    have hp2_lt : (p.2 : ℤ) < (T : ℤ) := by exact_mod_cast p.2.isLt
    ext
    · dsimp only
      rw [Int.mul_add_ediv_right _ _ hT0.ne', Int.ediv_eq_zero_of_lt hp2_nn hp2_lt, add_zero]
    · dsimp only
      rw [Int.mul_add_emod_self_right, Int.emod_eq_of_lt hp2_nn hp2_lt]
      simp
  right_inv z := by
    have hT0 : (0 : ℤ) < (T : ℤ) := by exact_mod_cast hT
    have hmod_nn : 0 ≤ z % (T : ℤ) := Int.emod_nonneg z hT0.ne'
    dsimp only
    rw [Int.toNat_of_nonneg hmod_nn, mul_comm]
    exact Int.mul_ediv_add_emod z (T : ℤ)

/-- Evaluation formula for `intDivModEquiv`. -/
lemma intDivModEquiv_apply (T : ℕ) (hT : 1 ≤ T) (p : ℤ × Fin T) :
    intDivModEquiv T hT p = p.1 * (T : ℤ) + (p.2 : ℤ) := rfl

/-- Coordinatewise integer tiling bijection splitting `ℤ^{d+1}` into outer `T`-blocks and inner
`Fin T` offsets. -/
def intTileEquiv (d T : ℕ) (hT : 1 ≤ T) :
    ((Fin (d + 1) → ℤ) × (Fin (d + 1) → Fin T)) ≃ (Fin (d + 1) → ℤ) where
  toFun p i := intDivModEquiv T hT (p.1 i, p.2 i)
  invFun u :=
    (fun i ↦ ((intDivModEquiv T hT).symm (u i)).1,
     fun i ↦ ((intDivModEquiv T hT).symm (u i)).2)
  left_inv p := by
    ext i <;> simp
  right_inv u := by
    ext i; simp

/-- Coordinatewise evaluation formula for `intTileEquiv`. -/
@[simp] lemma intTileEquiv_apply (d T : ℕ) (hT : 1 ≤ T)
    (q : Fin (d + 1) → ℤ) (v : Fin (d + 1) → Fin T) (i : Fin (d + 1)) :
    intTileEquiv d T hT (q, v) i = q i * (T : ℤ) + (v i : ℤ) := rfl

/-- Affine lattice-center compatibility for `intTileEquiv` at tile scale `K` and coarse cube
scale `(topScale K s m) ^ 2`. -/
lemma intTileEquiv_center {d K s m : ℕ} (hK : 1 ≤ K) (hm : 1 ≤ m)
    (q : Fin (d + 1) → ℤ) (v : Fin (d + 1) → Fin (tileCount K s m 0)) :
    ((topScale K s m : ℝ) ^ 2) • toEuclidInt q + (K : ℝ) • toEuclidNat v =
      (K : ℝ) • toEuclidInt
        (intTileEquiv d (tileCount K s m 0) (tileCount_pos hK s hm 0) (q, v)) := by
  have hKT : (K : ℝ) * (tileCount K s m 0 : ℝ) = (topScale K s m : ℝ) ^ 2 := by
    have h := scaleL_mul_tileCount (K := K) (s := s) (m := m) (Nat.zero_le s)
    rw [scaleL_zero] at h
    exact_mod_cast h
  ext i
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, toEuclidInt_apply, toEuclidNat_apply,
    intTileEquiv_apply, Int.cast_add, Int.cast_mul, Int.cast_natCast]
  rw [← hKT]
  ring

/-- **Global multilinear decoupling from multiscale ball-inflation iteration**:
bounds the global `K`-cube weighted `L²` multilinear expression for any `ν`-transverse tuple
`Ω : Fin (d + 1) → Fin d → Fin K` by `multilinearIterConst d E ν ε₁ * K^{s ε₁ / p_c}`
times the geometric product of lower-scale decoupling constants `D(N / K^{2^k})^{2^{-(k+1)}} *
D(m)^{2^{-s}}` times `finsetLpMixedNorm Finset.univ 2 (paraboloidCritENNReal d) f volume`. -/
theorem global_multilinear_decoupling_of_scale {d K s m : ℕ} (hd : 1 ≤ d) (hK : 1 ≤ K)
    (hm : 1 ≤ m) {E ν ε₁ : ℝ} (hE : ((d + 1 : ℕ) : ℝ) < E) (hν : 0 < ν)
    (hε₁ : 0 < ε₁) (Ω : Fin (d + 1) → Fin d → Fin K)
    (hΩ_trans : ∀ u : Fin (d + 1) → Fin d → ℝ,
      (∀ j i, ((Ω j i : ℕ) : ℝ) / (K : ℝ) ≤ u j i ∧
        u j i ≤ (((Ω j i : ℕ) + 1 : ℕ) : ℝ) / (K : ℝ)) →
      ν ≤ |Matrix.det (fun i j : Fin d ↦ u j.succ i - u 0 i)|)
    (D : ℕ → ℝ≥0∞)
    (hdec : ∀ k ≤ s, HasLpDecoupling Finset.univ
      (fun j : Fin d → Fin (remScale K s m k) ↦
        fourierSupportedIn (paraboloidCap d (remScale K s m k) j))
      2 (paraboloidCritENNReal d) (D (remScale K s m k)) volume)
    {f : (Fin d → Fin (topScale K s m)) → EuclideanSpace ℝ (Fin (d + 1)) → ℂ}
    (hf : ∀ θ, f θ ∈ fourierSupportedIn (paraboloidCap d (topScale K s m) θ)) :
    (∑' u : Fin (d + 1) → ℤ,
      ENNReal.ofReal ((K : ℝ) ^ (d + 1)) *
        (∏ j : Fin (d + 1),
          ENNReal.ofReal (((K : ℝ) ^ (d + 1))⁻¹) *
            ∫⁻ y,
              ‖capSum K s m 0 f (fun i ↦ Fin.cast (scaleL_zero K).symm (Ω j i)) y‖ₑ ^
                (2 : ℝ) * pbdWeight E ((K : ℝ) • toEuclidInt u) (K : ℝ) y) ^
          (ballInflationR d / (d : ℝ))) ^ (1 / paraboloidCritReal d) ≤
      multilinearIterConst d E ν ε₁ *
        ENNReal.ofReal ((K : ℝ) ^ ((s : ℝ) * ε₁ / paraboloidCritReal d)) *
        (∏ k : Fin s, D (remScale K s m k.1) ^ (1 / (2 : ℝ) ^ (k.1 + 1))) *
        D m ^ (1 / (2 : ℝ) ^ s) *
        finsetLpMixedNorm Finset.univ 2 (paraboloidCritENNReal d) f volume := by
  have hd1_pos : (0 : ℝ) < ((d + 1 : ℕ) : ℝ) := Nat.cast_pos.2 (Nat.succ_pos d)
  have hE0 : 0 ≤ E := hd1_pos.le.trans hE.le
  set pc : ℝ := paraboloidCritReal d
  set r : ℝ := ballInflationR d
  have hpc2 : 2 < pc := paraboloidCritReal_gt_two hd
  have hpc0 : 0 < pc := zero_lt_two.trans hpc2
  have hrd : r / (d : ℝ) = pc / (2 * ((d + 1 : ℕ) : ℝ)) := ballInflationR_div_eq hd
  let N : ℕ := topScale K s m
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.2 (topScale_pos hK s hm)
  have hRpos : 0 < (N : ℝ) ^ 2 := pow_pos hNpos 2
  set Qvol : ℝ≥0∞ := ENNReal.ofReal (((N : ℝ) ^ 2) ^ (d + 1))
  set Qinv : ℝ≥0∞ := ENNReal.ofReal ((((N : ℝ) ^ 2) ^ (d + 1))⁻¹)
  have hQcan : Qvol * Qinv = 1 := by
    rw [← ENNReal.ofReal_mul (pow_pos hRpos (d + 1)).le,
      mul_inv_cancel₀ (pow_ne_zero (d + 1) hRpos.ne'), ENNReal.ofReal_one]
  let Cpre : ℝ≥0∞ :=
    max 1 (scaleStepConst d E ν ε₁) ^ (2 : ℝ) *
      max 1 (scaleTermConst d E) *
      ENNReal.ofReal ((K : ℝ) ^ ((s : ℝ) * ε₁ / pc)) *
      (∏ k : Fin s, D (remScale K s m k.1) ^ (1 / (2 : ℝ) ^ (k.1 + 1))) *
      D m ^ (1 / (2 : ℝ) ^ s)
  let cq : (Fin (d + 1) → ℤ) → EuclideanSpace ℝ (Fin (d + 1)) :=
    fun q ↦ ((N : ℝ) ^ 2) • toEuclidInt q
  -- Step 1: Identify LHS `tsum` over `u ∈ ℤ^{d+1}` with `∑' q, Qvol * A_0(Q_q)^{pc}`
  have hlhs_eq :
      ∑' u : Fin (d + 1) → ℤ,
        ENNReal.ofReal ((K : ℝ) ^ (d + 1)) *
          (∏ j : Fin (d + 1),
            ENNReal.ofReal (((K : ℝ) ^ (d + 1))⁻¹) *
              ∫⁻ y,
                ‖capSum K s m 0 f (fun i ↦ Fin.cast (scaleL_zero K).symm (Ω j i)) y‖ₑ ^
                  (2 : ℝ) * pbdWeight E ((K : ℝ) • toEuclidInt u) (K : ℝ) y) ^
            (r / (d : ℝ)) =
      ∑' q : Fin (d + 1) → ℤ, Qvol * multilinearAvg K s m E f Ω (cq q) 0 ^ pc := by
    rw [← Equiv.tsum_eq (intTileEquiv d (tileCount K s m 0) (tileCount_pos hK s hm 0)),
      tsum_prod']
    refine tsum_congr fun q ↦ ?_
    rw [multilinearAvg_rpow_pc hd, ← mul_assoc, hQcan, one_mul, tsum_fintype]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    simp only [scaleL_zero, descCaps_zero, Finset.sum_singleton]
    rw [intTileEquiv_center hK hm q v]
  -- Step 2: Apply `multilinearAvg_unroll_le` on each `Q_q`
  have hstep_unroll :
      (∑' q : Fin (d + 1) → ℤ,
          Qvol * multilinearAvg K s m E f Ω (cq q) 0 ^ pc) ^ (1 / pc) ≤
      Cpre * (∑' q : Fin (d + 1) → ℤ,
        Qvol * multilinearLpc K s m E f Ω (cq q) ^ pc) ^ (1 / pc) := by
    have hpt : ∀ q : Fin (d + 1) → ℤ,
        Qvol * multilinearAvg K s m E f Ω (cq q) 0 ^ pc ≤
          Cpre ^ pc * (Qvol * multilinearLpc K s m E f Ω (cq q) ^ pc) := by
      intro q
      have hu : multilinearAvg K s m E f Ω (cq q) 0 ≤
          Cpre * multilinearLpc K s m E f Ω (cq q) :=
        multilinearAvg_unroll_le hd hK hm hE hν hε₁ Ω hΩ_trans D hdec hf (cq q)
      have hpow : multilinearAvg K s m E f Ω (cq q) 0 ^ pc ≤
          Cpre ^ pc * multilinearLpc K s m E f Ω (cq q) ^ pc := by
        rw [← ENNReal.mul_rpow_of_nonneg _ _ hpc0.le]
        exact ENNReal.rpow_le_rpow hu hpc0.le
      calc Qvol * multilinearAvg K s m E f Ω (cq q) 0 ^ pc
          ≤ Qvol * (Cpre ^ pc * multilinearLpc K s m E f Ω (cq q) ^ pc) :=
            mul_le_mul_right hpow Qvol
        _ = Cpre ^ pc * (Qvol * multilinearLpc K s m E f Ω (cq q) ^ pc) := by
            rw [mul_left_comm]
    calc (∑' q, Qvol * multilinearAvg K s m E f Ω (cq q) 0 ^ pc) ^ (1 / pc)
        ≤ (∑' q, Cpre ^ pc * (Qvol * multilinearLpc K s m E f Ω (cq q) ^ pc)) ^ (1 / pc) :=
          ENNReal.rpow_le_rpow (tsum_le_tsum hpt) (one_div_nonneg.2 hpc0.le)
      _ = Cpre * (∑' q, Qvol * multilinearLpc K s m E f Ω (cq q) ^ pc) ^ (1 / pc) := by
          rw [ENNReal.tsum_mul_left, ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.2 hpc0.le),
            ← ENNReal.rpow_mul, mul_one_div_cancel hpc0.ne', ENNReal.rpow_one]
  -- Step 3: Sum `Qvol * multilinearLpc ^ pc` over `q` via Hölder + Minkowski + weight sum
  let s0 : Fin (d + 1) → Finset (Fin d → Fin N) :=
    fun j ↦ topSubCaps K s m 0 (fun i ↦ Fin.cast (scaleL_zero K).symm (Ω j i))
  let Iq : (Fin (d + 1) → ℤ) → (Fin d → Fin N) → ℝ≥0∞ := fun q θ ↦
    ∫⁻ y, ‖f θ y‖ₑ ^ pc * pbdWeight E (cq q) ((N : ℝ) ^ 2) y
  have hQcancel : ∀ q : Fin (d + 1) → ℤ,
      Qvol * multilinearLpc K s m E f Ω (cq q) ^ pc =
        (∏ j : Fin (d + 1), (∑ θ ∈ s0 j, Iq q θ ^ (2 / pc)) ^ (pc / 2)) ^
          (1 / ((d + 1 : ℕ) : ℝ)) := by
    intro q
    rw [multilinearLpc_rpow_pc hd]
    have hpull_j : ∀ j : Fin (d + 1),
        (∑ θ ∈ s0 j, (Qinv * Iq q θ) ^ (2 / pc)) ^ (r / (d : ℝ)) =
          Qinv ^ (1 / ((d + 1 : ℕ) : ℝ)) *
            (∑ θ ∈ s0 j, Iq q θ ^ (2 / pc)) ^ (r / (d : ℝ)) := by
      intro j
      have h1 : ∑ θ ∈ s0 j, (Qinv * Iq q θ) ^ (2 / pc) =
          Qinv ^ (2 / pc) * ∑ θ ∈ s0 j, Iq q θ ^ (2 / pc) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun θ _ ↦ ENNReal.mul_rpow_of_nonneg _ _ (by positivity)
      rw [h1, ENNReal.mul_rpow_of_nonneg _ _ (by rw [hrd]; positivity), ← ENNReal.rpow_mul]
      congr 2; rw [hrd]; field_simp [hpc0.ne', hd1_pos.ne']
    change Qvol * ∏ j : Fin (d + 1),
        (∑ θ ∈ s0 j, (Qinv * Iq q θ) ^ (2 / pc)) ^ (r / (d : ℝ)) = _
    simp_rw [hpull_j]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, one_div_mul_cancel hd1_pos.ne',
      ENNReal.rpow_one, ← mul_assoc, hQcan, one_mul,
      ← ENNReal.prod_rpow_of_nonneg (by positivity)]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [← ENNReal.rpow_mul, hrd]
    congr 1; field_simp [hd1_pos.ne']
  set Wlat : ℝ≥0∞ :=
    ENNReal.ofReal ((1 + ((d + 1 : ℕ) : ℝ)) ^ E) * latticeSumConst (d + 1) E
  have htsum_I : ∀ θ : Fin d → Fin N,
      (∑' q : Fin (d + 1) → ℤ, Iq q θ) ≤ Wlat * ∫⁻ y, ‖f θ y‖ₑ ^ pc := by
    intro θ
    have hmeas_q : ∀ q : Fin (d + 1) → ℤ,
        AEMeasurable (fun y ↦ ‖f θ y‖ₑ ^ pc *
          pbdWeight E (cq q) ((N : ℝ) ^ 2) y) volume :=
      fun q ↦ ((hf θ).1.aestronglyMeasurable.eNorm.pow_const pc).mul
        (measurable_polyWeight E _ hRpos).aemeasurable
    rw [← lintegral_tsum hmeas_q, ← lintegral_const_mul' _ _
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (latticeSumConst_ne_top hE))]
    refine lintegral_mono fun y ↦ ?_
    rw [ENNReal.tsum_mul_left, mul_comm Wlat]
    refine mul_le_mul_right ?_ _
    simpa only [zero_add] using tsum_polyWeight_shift_le hE0 (0 : EuclideanSpace ℝ (Fin (d + 1)))
      hRpos y
  have hglob_j : ∀ j : Fin (d + 1),
      (∑' q : Fin (d + 1) → ℤ,
          (∑ θ ∈ s0 j, Iq q θ ^ (2 / pc)) ^ (pc / 2)) ^ (1 / pc) ≤
        Wlat ^ (1 / pc) * finsetLpMixedNorm Finset.univ 2 (paraboloidCritENNReal d) f volume := by
    intro j
    refine (tsum_finset_rpow_swap_le (s0 j) hpc2.le Iq).trans ?_
    calc (∑ θ ∈ s0 j, (∑' q : Fin (d + 1) → ℤ, Iq q θ) ^ (2 / pc)) ^ (1 / (2 : ℝ))
        ≤ (∑ θ ∈ s0 j, (Wlat * ∫⁻ y, ‖f θ y‖ₑ ^ pc) ^ (2 / pc)) ^
            (1 / (2 : ℝ)) := by
          refine ENNReal.rpow_le_rpow (Finset.sum_le_sum fun θ _ ↦ ?_) (by norm_num)
          exact ENNReal.rpow_le_rpow (htsum_I θ) (by positivity)
      _ = Wlat ^ (1 / pc) *
            (∑ θ ∈ s0 j, (∫⁻ y, ‖f θ y‖ₑ ^ pc) ^ (2 / pc)) ^ (1 / (2 : ℝ)) := by
          have hpull : ∑ θ ∈ s0 j, (Wlat * ∫⁻ y, ‖f θ y‖ₑ ^ pc) ^ (2 / pc) =
              Wlat ^ (2 / pc) * ∑ θ ∈ s0 j, (∫⁻ y, ‖f θ y‖ₑ ^ pc) ^ (2 / pc) := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun θ _ ↦ ENNReal.mul_rpow_of_nonneg _ _ (by positivity)
          rw [hpull, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul]
          congr 2; field_simp [hpc0.ne']
      _ ≤ Wlat ^ (1 / pc) *
            finsetLpMixedNorm Finset.univ 2 (paraboloidCritENNReal d) f volume := by
          refine mul_le_mul_right ?_ _
          rw [finsetLpMixedNorm_of_ne_zero_of_ne_top _ two_ne_zero ENNReal.ofNat_ne_top,
            show (2 : ℝ≥0∞).toReal = 2 by simp]
          refine ENNReal.rpow_le_rpow ?_ (by norm_num)
          refine (Finset.sum_le_univ_sum_of_nonneg (fun _ ↦ zero_le)).trans_eq ?_
          refine Finset.sum_congr rfl fun θ _ ↦ ?_
          rw [eLpNorm_eq_eLpNorm' (paraboloidCritENNReal_ne_zero hd)
            (paraboloidCritENNReal_ne_top d) (hf θ).1.aestronglyMeasurable, eLpNorm',
            paraboloidCritENNReal_toReal hd, ← ENNReal.rpow_mul, one_div_mul_eq_div]
  have hrhs_tsum :
      (∑' q : Fin (d + 1) → ℤ, Qvol * multilinearLpc K s m E f Ω (cq q) ^ pc) ^ (1 / pc) ≤
      Wlat ^ (1 / pc) * finsetLpMixedNorm Finset.univ 2 (paraboloidCritENNReal d) f volume := by
    simp_rw [hQcancel]
    have hhold := tsum_prod_rpow_le d
      (fun j q ↦ (∑ θ ∈ s0 j, Iq q θ ^ (2 / pc)) ^ (pc / 2))
    calc (∑' q, (∏ j : Fin (d + 1), (∑ θ ∈ s0 j, Iq q θ ^ (2 / pc)) ^ (pc / 2)) ^
            (1 / ((d + 1 : ℕ) : ℝ))) ^ (1 / pc)
        ≤ (∏ j : Fin (d + 1), (∑' q, (∑ θ ∈ s0 j, Iq q θ ^ (2 / pc)) ^ (pc / 2)) ^
            (1 / ((d + 1 : ℕ) : ℝ))) ^ (1 / pc) :=
          ENNReal.rpow_le_rpow hhold (one_div_nonneg.2 hpc0.le)
      _ = ∏ j : Fin (d + 1),
            ((∑' q, (∑ θ ∈ s0 j, Iq q θ ^ (2 / pc)) ^ (pc / 2)) ^ (1 / pc)) ^
              (1 / ((d + 1 : ℕ) : ℝ)) := by
          rw [← ENNReal.prod_rpow_of_nonneg (one_div_nonneg.2 hpc0.le)]
          refine Finset.prod_congr rfl fun j _ ↦ ?_
          rw [← ENNReal.rpow_mul, ← ENNReal.rpow_mul, mul_comm]
      _ ≤ ∏ _j : Fin (d + 1),
            (Wlat ^ (1 / pc) *
              finsetLpMixedNorm Finset.univ 2 (paraboloidCritENNReal d) f volume) ^
              (1 / ((d + 1 : ℕ) : ℝ)) :=
          Finset.prod_le_prod fun j _ ↦ ENNReal.rpow_le_rpow (hglob_j j) (by positivity)
      _ = Wlat ^ (1 / pc) *
            finsetLpMixedNorm Finset.univ 2 (paraboloidCritENNReal d) f volume := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← ENNReal.rpow_natCast,
            ← ENNReal.rpow_mul, one_div_mul_cancel hd1_pos.ne', ENNReal.rpow_one]
  rw [hlhs_eq]
  refine hstep_unroll.trans ((mul_le_mul_right hrhs_tsum Cpre).trans_eq ?_)
  simp only [Cpre, multilinearIterConst, Wlat]
  ring

end UnrollAndGlobal

end

end MeasureTheory
