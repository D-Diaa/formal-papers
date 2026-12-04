module

public import PaperLib.Analysis.QuantitativeRectifiability.CoronaPacking

/-!
# Azzam–Schul Quantitative $\mathrm{UR} \implies (\mathrm{BP})^2\mathrm{LG}$ Assembly

This module completes the pure-proof under standard Lean axioms of
`MeasureTheory.azzamSchul_ur_to_bp2lg` by combining:

1. Coordinatewise McShane–Whitney Lipschitz extension from a ball $B_{\mathbb{R}^n}(0, r_0)$ to
   all of $\mathbb{R}^n$ with constant $\sqrt{n + 1} \cdot M$.
2. Scale-invariant affine renormalization and `MeasureTheory.periodicCutoff` producing a globally
   $1$-Lipschitz map $g_{\mathrm{cut}} : \mathbb{R}^n \to \mathbb{R}^{n+1}$ supported in
   $(1/8, 7/8)^n$ that agrees up to a positive affine similarity $T(y) = a y + b$ (with
   $a r_0 = K_{\mathrm{cut}}^{-1}$ independent of $r_0$) with $g_0$ on $[1/4, 3/4]^n$.
3. Pigeonhole over the $32^n$ inner generation-6 dyadic cells partitioning $[1/4, 3/4)^n$.
4. Extraction of a quantitative BPLG patch-tree piece $\Omega_s$ on the winning generation-6 cell
   via `MeasureTheory.exists_bplg_piece_on_innerGen6Cell`, followed by affine pullback $T^{-1}$
   and parameter monotonicity (`MeasureTheory.HasBPLGWith.mono`).
-/

open scoped MeasureTheory NNReal ENNReal
open MeasureTheory Set Metric
open PaperLib.Analysis.QuantitativeRectifiability

@[expose] public section

namespace MeasureTheory

section AssemblyHelpers

private lemma exists_lipschitzWith_extension_euclidean {n : ℕ} {M : ℝ≥0}
    {s : Set (EuclideanSpace ℝ (Fin n))}
    {g₀ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1))}
    (hg₀ : LipschitzOnWith M g₀ s) :
    ∃ g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1)),
      LipschitzWith (Real.toNNReal (Real.sqrt ((n : ℝ) + 1) * (M : ℝ))) g ∧ Set.EqOn g₀ g s := by
  have hcoord : ∀ i : Fin (n + 1), LipschitzOnWith M (fun u ↦ g₀ u i) s := by
    intro i
    rw [lipschitzOnWith_iff_dist_le_mul]
    intro u hu v hv
    calc dist (g₀ u i) (g₀ v i)
        = ‖(g₀ u - g₀ v) i‖ := by rw [Real.dist_eq, PiLp.sub_apply, Real.norm_eq_abs]
      _ ≤ ‖g₀ u - g₀ v‖ := PiLp.norm_apply_le (g₀ u - g₀ v) i
      _ = dist (g₀ u) (g₀ v) := (dist_eq_norm _ _).symm
      _ ≤ (M : ℝ) * dist u v := hg₀.dist_le_mul u hu v hv
  have hex : ∀ i : Fin (n + 1),
      ∃ gi : EuclideanSpace ℝ (Fin n) → ℝ,
        LipschitzWith M gi ∧ Set.EqOn (fun u ↦ g₀ u i) gi s :=
    fun i ↦ (hcoord i).extend_real
  let g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1)) :=
    fun u ↦ WithLp.toLp 2 fun i ↦ Classical.choose (hex i) u
  refine ⟨g, ?_, ?_⟩
  · refine LipschitzWith.of_dist_le_mul fun u v ↦ ?_
    rw [Real.coe_toNNReal _ (by positivity), dist_eq_norm, EuclideanSpace.norm_eq]
    have hsum : ∑ i : Fin (n + 1), ‖(g u - g v) i‖ ^ 2 ≤
        ((n + 1 : ℕ) : ℝ) * ((M : ℝ) * dist u v) ^ 2 := by
      calc ∑ i : Fin (n + 1), ‖(g u - g v) i‖ ^ 2
          ≤ ∑ _i : Fin (n + 1), ((M : ℝ) * dist u v) ^ 2 := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            have hi : ‖(g u - g v) i‖ ≤ (M : ℝ) * dist u v := by
              have hli := (Classical.choose_spec (hex i)).1.dist_le_mul u v
              simpa only [g, PiLp.sub_apply, Real.norm_eq_abs, ← Real.dist_eq] using hli
            exact pow_le_pow_left₀ (norm_nonneg _) hi 2
        _ = ((n + 1 : ℕ) : ℝ) * ((M : ℝ) * dist u v) ^ 2 := by simp
    calc Real.sqrt (∑ i : Fin (n + 1), ‖(g u - g v) i‖ ^ 2)
        ≤ Real.sqrt (((n + 1 : ℕ) : ℝ) * ((M : ℝ) * dist u v) ^ 2) := Real.sqrt_le_sqrt hsum
      _ = Real.sqrt ((n + 1 : ℕ) : ℝ) * ((M : ℝ) * dist u v) := by
          rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
      _ = Real.sqrt ((n : ℝ) + 1) * (M : ℝ) * dist u v := by push_cast; ring
  · intro u hu
    ext i
    exact (Classical.choose_spec (hex i)).2 hu

private noncomputable def innerGen6Cells (n : ℕ) : Finset (DyadicCell n) :=
  (Fintype.piFinset fun _ : Fin n ↦ Finset.Ico (16 : ℤ) 48).image fun k ↦ ⟨6, k⟩

private lemma innerGen6Cells_nonempty (n : ℕ) : (innerGen6Cells n).Nonempty := by
  refine ⟨⟨6, fun _ ↦ 16⟩, Finset.mem_image.mpr ⟨fun _ ↦ 16, ?_, rfl⟩⟩
  exact Fintype.mem_piFinset.mpr fun _ ↦ Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩

private lemma innerGen6Cells_card_le (n : ℕ) : (innerGen6Cells n).card ≤ 32 ^ n := by
  calc (innerGen6Cells n).card
      ≤ (Fintype.piFinset fun _ : Fin n ↦ Finset.Ico (16 : ℤ) 48).card := Finset.card_image_le
    _ = ∏ _m : Fin n, (Finset.Ico (16 : ℤ) 48).card := Fintype.card_piFinset _
    _ = 32 ^ n := by
        have h32 : (Finset.Ico (16 : ℤ) 48).card = 32 := by rw [Int.card_Ico]; norm_num
        simp only [h32, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

private lemma mem_innerGen6Cells_isInnerGen6Cell {n : ℕ} {Q : DyadicCell n}
    (hQ : Q ∈ innerGen6Cells n) : isInnerGen6Cell Q := by
  rcases Finset.mem_image.mp hQ with ⟨k, hk, rfl⟩
  have hk' := Fintype.mem_piFinset.mp hk
  exact ⟨rfl, fun m ↦ Finset.mem_Ico.mp (hk' m)⟩

private lemma exists_mem_innerGen6Cells_cube {n : ℕ} {u : Fin n → ℝ}
    (hu : ∀ m : Fin n, u m ∈ Set.Ico (1 / 4 : ℝ) (3 / 4)) :
    ∃ Q ∈ innerGen6Cells n, u ∈ Q.cube := by
  let k : Fin n → ℤ := fun m ↦ ⌊u m * 64⌋
  have hk_mem : k ∈ Fintype.piFinset fun _ : Fin n ↦ Finset.Ico (16 : ℤ) 48 := by
    refine Fintype.mem_piFinset.mpr fun m ↦ Finset.mem_Ico.mpr ?_
    have hm := hu m
    refine ⟨Int.le_floor.mpr ?_, Int.floor_lt.mpr ?_⟩
    · push_cast; linarith [hm.1]
    · push_cast; linarith [hm.2]
  refine ⟨⟨6, k⟩, Finset.mem_image.mpr ⟨k, hk_mem, rfl⟩, ?_⟩
  rw [DyadicCell.cube_def, mem_dyadicCube_iff]
  intro m
  have h6 : dyadicScale 6 = (1 / 64 : ℝ) := by
    have h := dyadicScale_mul_two_pow 6
    linarith
  rw [h6]
  have hfl : ((k m : ℤ) : ℝ) ≤ u m * 64 := Int.floor_le _
  have hlt : u m * 64 < ((k m : ℤ) : ℝ) + 1 := Int.lt_floor_add_one _
  constructor <;> linarith

end AssemblyHelpers

section MainTheorem

/-- Pure-proof under standard Lean axioms of the Azzam–Schul quantitative $\mathrm{UR} \implies
(\mathrm{BP})^2\mathrm{LG}$
theorem in all positive codimension-one dimensions $n \ge 1$. -/
theorem azzamSchul_ur_to_bp2lg_proof {n : ℕ} (hn : 1 ≤ n) {C θ : ℝ} (hC : 0 < C) (hθ : 0 < θ)
    {M : ℝ≥0} (hM : 0 < (M : ℝ)) :
    ∃ (ε' : ℝ) (M' : ℝ≥0), 0 < ε' ∧ 0 < (M' : ℝ) ∧
      ∀ ⦃E : Set (EuclideanSpace ℝ (Fin (n + 1)))⦄,
        IsUniformlyRectifiableSetWith n C θ M E → HasIteratedBPLGWith n 2 C ε' M' E := by
  let L₀_real : ℝ := 4 * Real.sqrt ((n : ℝ) + 1) * (M : ℝ)
  have hL₀_pos : 0 < L₀_real := by positivity
  let L₀ : ℝ≥0 := Real.toNNReal L₀_real
  have hL₀_coe : (L₀ : ℝ) = L₀_real := Real.coe_toNNReal L₀_real hL₀_pos.le
  have hL₀_nn_pos : 0 < (L₀ : ℝ) := hL₀_coe.symm ▸ hL₀_pos
  let K_cut : ℝ := cutoffLipFactor n (L₀ : ℝ)
  have hK_cut_pos : 0 < K_cut := cutoffLipFactor_pos n hL₀_nn_pos
  let δ₁ : ℝ := θ * K_cut⁻¹ ^ n / (32 : ℝ) ^ n
  have hδ₁_pos : 0 < δ₁ := by positivity
  let C_Ω : ℝ := coronaBPLGConst n C δ₁
  let ε_Ω : ℝ := coronaBPLGEps n C δ₁
  let frac : ℝ := coronaPieceFrac n C δ₁ * K_cut ^ n
  have hε_Ω_pos : 0 < ε_Ω := coronaBPLGEps_pos n C δ₁
  have hfrac_pos : 0 < frac := mul_pos (coronaPieceFrac_pos n C hδ₁_pos) (pow_pos hK_cut_pos n)
  let ε' : ℝ := min ε_Ω frac
  have hε'_pos : 0 < ε' := lt_min hε_Ω_pos hfrac_pos
  let M' : ℝ≥0 := Real.toNNReal (max 1 C_Ω)
  have hM'_coe : (M' : ℝ) = max 1 C_Ω :=
    Real.coe_toNNReal _ (le_trans zero_le_one (le_max_left 1 C_Ω))
  have hM'_pos : 0 < (M' : ℝ) := by
    rw [hM'_coe]
    exact lt_of_lt_of_le zero_lt_one (le_max_left 1 C_Ω)
  have h1_le_M' : (1 : ℝ≥0) ≤ M' := by
    exact_mod_cast (show (1 : ℝ) ≤ (M' : ℝ) by rw [hM'_coe]; exact le_max_left 1 C_Ω)
  have hC_Ω_le_M' : C_Ω ≤ (M' : ℝ) := by
    rw [hM'_coe]
    exact le_max_right 1 C_Ω
  refine ⟨ε', M', hε'_pos, hM'_pos, fun E hE ↦ ?_⟩
  rw [hasIteratedBPLGWith_add_two_iff]
  refine ⟨hE.isADRegularSetWith, hε'_pos, hM'_pos, fun x₀ hx₀ r₀ hr₀ hr₀_diam ↦ ?_⟩
  obtain ⟨g₀, hg₀_lip, hg₀_meas⟩ := hE.exists_lipschitz_piece hx₀ hr₀ hr₀_diam
  obtain ⟨g_ext, hg_ext_lip, hg_ext_eq⟩ := exists_lipschitzWith_extension_euclidean hg₀_lip
  let cHalf : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun _ ↦ (1 / 2 : ℝ)
  let f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1)) :=
    fun u ↦ r₀⁻¹ • (g_ext ((4 * r₀) • (u - cHalf)) - g_ext 0)
  have hf0 : f cHalf = 0 := by simp [f]
  have hf_lip : LipschitzWith L₀ f := by
    refine LipschitzWith.of_dist_le_mul fun u v ↦ ?_
    rw [hL₀_coe, dist_eq_norm]
    have hsub : f u - f v =
        r₀⁻¹ • (g_ext ((4 * r₀) • (u - cHalf)) - g_ext ((4 * r₀) • (v - cHalf))) := by
      simp only [f, ← smul_sub, sub_sub_sub_cancel_right]
    rw [hsub, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr₀.le)]
    have hg_le := hg_ext_lip.dist_le_mul ((4 * r₀) • (u - cHalf)) ((4 * r₀) • (v - cHalf))
    rw [Real.coe_toNNReal _ (by positivity), dist_eq_norm, dist_eq_norm] at hg_le
    have harg : ‖(4 * r₀) • (u - cHalf) - (4 * r₀) • (v - cHalf)‖ = (4 * r₀) * dist u v := by
      rw [← smul_sub, sub_sub_sub_cancel_right, norm_smul,
        Real.norm_of_nonneg (by positivity), dist_eq_norm]
    rw [harg] at hg_le
    calc r₀⁻¹ * ‖g_ext ((4 * r₀) • (u - cHalf)) - g_ext ((4 * r₀) • (v - cHalf))‖
        ≤ r₀⁻¹ * (Real.sqrt ((n : ℝ) + 1) * (M : ℝ) * ((4 * r₀) * dist u v)) :=
          mul_le_mul_of_nonneg_left hg_le (inv_nonneg.mpr hr₀.le)
      _ = L₀_real * dist u v := by
          simp only [L₀_real]
          field_simp [hr₀.ne']
  let g_cut : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1)) :=
    periodicCutoff hn (L₀ : ℝ) f
  have hg_cut_lip : LipschitzWith 1 g_cut := periodicCutoff_lipschitzWith hn hL₀_nn_pos hf_lip hf0
  have hg_cut_supp : ∀ u : EuclideanSpace ℝ (Fin n),
      (∃ m, u m ∉ Set.Ioo (1 / 8 : ℝ) (7 / 8)) → g_cut u = 0 :=
    fun _ hu ↦ periodicCutoff_eq_zero_outside hn (L₀ : ℝ) f hu
  let a : ℝ := (K_cut * r₀)⁻¹
  have ha_pos : 0 < a := by positivity
  have har₀ : a * r₀ = K_cut⁻¹ := by
    simp only [a]
    field_simp [hr₀.ne', hK_cut_pos.ne']
  let b : EuclideanSpace ℝ (Fin (n + 1)) := -(a • g_ext 0)
  let T : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)) := fun y ↦ a • y + b
  let E_s : Set (EuclideanSpace ℝ (Fin (n + 1))) := T '' E
  have hE_s : IsADRegularSetWith n C E_s := hE.isADRegularSetWith.affineSim_image ha_pos b
  let innerBox : Set (Fin n → ℝ) := {u | ∀ m : Fin n, u m ∈ Set.Ico (1 / 4 : ℝ) (3 / 4)}
  have hT_sub : T '' (E ∩ Metric.ball x₀ r₀ ∩ g₀ '' Metric.ball 0 r₀) ⊆
      E_s ∩ Metric.ball (T x₀) (a * r₀) ∩ g_cut '' (WithLp.toLp 2 '' innerBox) := by
    rintro _ ⟨y, ⟨⟨hyE, hyB⟩, ⟨v, hvB, rfl⟩⟩, rfl⟩
    refine ⟨⟨⟨g₀ v, hyE, rfl⟩, ?_⟩, ?_⟩
    · rw [← image_ball_affineSim ha_pos b x₀ r₀]
      exact ⟨g₀ v, hyB, rfl⟩
    · let u : EuclideanSpace ℝ (Fin n) := cHalf + (4 * r₀)⁻¹ • v
      let uFun : Fin n → ℝ := fun m ↦ u m
      have hu_toLp : WithLp.toLp 2 uFun = u := by ext m; rfl
      have huFun_box : uFun ∈ innerBox := by
        intro m
        have hv_norm : ‖v‖ < r₀ := by simpa [Metric.mem_ball, dist_eq_norm] using hvB
        have hvm : |v m| < r₀ :=
          lt_of_le_of_lt (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v m) hv_norm
        have hbd : -(r₀) < v m ∧ v m < r₀ := abs_lt.mp hvm
        have h4r₀ : 0 < 4 * r₀ := by positivity
        have hscaled1 : -(1 / 4 : ℝ) < (4 * r₀)⁻¹ * v m := by
          have := mul_lt_mul_of_pos_left hbd.1 (inv_pos.mpr h4r₀)
          have hmul : (4 * r₀)⁻¹ * (-r₀) = -(1 / 4 : ℝ) := by field_simp [hr₀.ne']
          linarith
        have hscaled2 : (4 * r₀)⁻¹ * v m < (1 / 4 : ℝ) := by
          have := mul_lt_mul_of_pos_left hbd.2 (inv_pos.mpr h4r₀)
          have hmul : (4 * r₀)⁻¹ * r₀ = (1 / 4 : ℝ) := by field_simp [hr₀.ne']
          linarith
        have hum : uFun m = 1 / 2 + (4 * r₀)⁻¹ * v m := by simp [uFun, u, cHalf]
        rw [hum]
        constructor <;> linarith
      refine ⟨u, ⟨uFun, huFun_box, hu_toLp⟩, ?_⟩
      have hu_inner : ∀ m : Fin n, u m ∈ Set.Icc (1 / 4 : ℝ) (3 / 4) :=
        fun m ↦ Set.Ico_subset_Icc_self (huFun_box m)
      have hcut_eq : g_cut u = K_cut⁻¹ • f u :=
        periodicCutoff_eq_on_inner hn (L₀ : ℝ) f hu_inner
      have harg : (4 * r₀) • (u - cHalf) = v := by
        simp only [u, add_sub_cancel_left, smul_smul,
          mul_inv_cancel₀ (by positivity : (4 * r₀ : ℝ) ≠ 0), one_smul]
      have hg_eq : g_ext v = g₀ v := (hg_ext_eq hvB).symm
      have hscalar : K_cut⁻¹ * r₀⁻¹ = a := by
        simp only [a, mul_inv_rev, mul_comm]
      rw [hcut_eq]
      dsimp only [f]
      rw [harg, hg_eq, smul_smul, hscalar, smul_sub, sub_eq_add_neg]
  have hbox_meas : ENNReal.ofReal (θ * K_cut⁻¹ ^ n) ≤
      μH[n] (E_s ∩ Metric.ball (T x₀) (a * r₀) ∩ g_cut '' (WithLp.toLp 2 '' innerBox)) := by
    have h1 : ENNReal.ofReal (θ * K_cut⁻¹ ^ n) =
        ENNReal.ofReal (a ^ n) * ENNReal.ofReal (θ * r₀ ^ n) := by
      rw [← ENNReal.ofReal_mul (pow_nonneg ha_pos.le n)]
      congr 1
      rw [← har₀, mul_pow]
      ring
    rw [h1]
    calc ENNReal.ofReal (a ^ n) * ENNReal.ofReal (θ * r₀ ^ n)
        ≤ ENNReal.ofReal (a ^ n) * μH[n] (E ∩ Metric.ball x₀ r₀ ∩ g₀ '' Metric.ball 0 r₀) :=
          mul_le_mul_right hg₀_meas _
      _ = μH[n] (T '' (E ∩ Metric.ball x₀ r₀ ∩ g₀ '' Metric.ball 0 r₀)) :=
          (hausdorffMeasure_image_affineSim ha_pos b _).symm
      _ ≤ μH[n] (E_s ∩ Metric.ball (T x₀) (a * r₀) ∩ g_cut '' (WithLp.toLp 2 '' innerBox)) :=
          measure_mono hT_sub
  let A_of (Q : DyadicCell n) : Set (Fin n → ℝ) :=
    Q.cube ∩ {u | g_cut (WithLp.toLp 2 u) ∈ Metric.ball (T x₀) (a * r₀)}
  have hcov : E_s ∩ Metric.ball (T x₀) (a * r₀) ∩ g_cut '' (WithLp.toLp 2 '' innerBox) ⊆
      ⋃ Q ∈ innerGen6Cells n, E_s ∩ g_cut '' (WithLp.toLp 2 '' A_of Q) := by
    rintro y ⟨⟨hyE, hyB⟩, _, ⟨u, huBox, rfl⟩, rfl⟩
    obtain ⟨Q, hQ_mem, huQ⟩ := exists_mem_innerGen6Cells_cube huBox
    exact Set.mem_biUnion hQ_mem ⟨hyE, _, ⟨u, ⟨huQ, hyB⟩, rfl⟩, rfl⟩
  have hsum_le : ENNReal.ofReal (θ * K_cut⁻¹ ^ n) ≤
      ∑ Q ∈ innerGen6Cells n, μH[n] (E_s ∩ g_cut '' (WithLp.toLp 2 '' A_of Q)) :=
    hbox_meas.trans ((measure_mono hcov).trans (measure_biUnion_finset_le _ _))
  obtain ⟨Q₀, hQ₀_mem, hQ₀_max⟩ := Finset.exists_max_image (innerGen6Cells n)
    (fun Q ↦ μH[n] (E_s ∩ g_cut '' (WithLp.toLp 2 '' A_of Q))) (innerGen6Cells_nonempty n)
  have h32_pos : (0 : ℝ) < (32 : ℝ) ^ n := by positivity
  have hsum_max :
      ∑ Q ∈ innerGen6Cells n, μH[n] (E_s ∩ g_cut '' (WithLp.toLp 2 '' A_of Q)) ≤
        ENNReal.ofReal ((32 : ℝ) ^ n) * μH[n] (E_s ∩ g_cut '' (WithLp.toLp 2 '' A_of Q₀)) := by
    calc ∑ Q ∈ innerGen6Cells n, μH[n] (E_s ∩ g_cut '' (WithLp.toLp 2 '' A_of Q))
        ≤ ∑ _Q ∈ innerGen6Cells n, μH[n] (E_s ∩ g_cut '' (WithLp.toLp 2 '' A_of Q₀)) :=
          Finset.sum_le_sum fun Q hQ ↦ hQ₀_max Q hQ
      _ = ((innerGen6Cells n).card : ℝ≥0∞) *
            μH[n] (E_s ∩ g_cut '' (WithLp.toLp 2 '' A_of Q₀)) := by simp
      _ ≤ ENNReal.ofReal ((32 : ℝ) ^ n) *
            μH[n] (E_s ∩ g_cut '' (WithLp.toLp 2 '' A_of Q₀)) := by
          refine mul_le_mul_left ?_ _
          have hcard : ((innerGen6Cells n).card : ℝ) ≤ (32 : ℝ) ^ n := by
            exact_mod_cast innerGen6Cells_card_le n
          rw [← ENNReal.ofReal_natCast]
          exact ENNReal.ofReal_le_ofReal hcard
  have hQ₀_meas : ENNReal.ofReal δ₁ ≤ μH[n] (E_s ∩ g_cut '' (WithLp.toLp 2 '' A_of Q₀)) := by
    have hmul : ENNReal.ofReal ((32 : ℝ) ^ n) * ENNReal.ofReal δ₁ ≤
        ENNReal.ofReal ((32 : ℝ) ^ n) * μH[n] (E_s ∩ g_cut '' (WithLp.toLp 2 '' A_of Q₀)) := by
      have hprod : ENNReal.ofReal ((32 : ℝ) ^ n) * ENNReal.ofReal δ₁ =
          ENNReal.ofReal (θ * K_cut⁻¹ ^ n) := by
        rw [← ENNReal.ofReal_mul h32_pos.le]
        congr 1
        simp only [δ₁]
        exact mul_div_cancel₀ _ h32_pos.ne'
      rw [hprod]
      exact hsum_le.trans hsum_max
    exact (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr h32_pos).ne'
      ENNReal.ofReal_ne_top).mp hmul
  obtain ⟨Ω_s, hΩ_s_bplg, hΩ_s_meas⟩ := exists_bplg_piece_on_innerGen6Cell hn hC hδ₁_pos hE_s
    hg_cut_lip hg_cut_supp (mem_innerGen6Cells_isInnerGen6Cell hQ₀_mem) Set.inter_subset_left
    hQ₀_meas
  have hA₀_ball : E_s ∩ g_cut '' (WithLp.toLp 2 '' A_of Q₀) ∩ Ω_s ⊆
      E_s ∩ Metric.ball (T x₀) (a * r₀) ∩ Ω_s := by
    rintro y ⟨⟨hyE, _, ⟨u, huA, rfl⟩, rfl⟩, hyΩ⟩
    exact ⟨⟨hyE, huA.2⟩, hyΩ⟩
  let T_inv : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)) :=
    fun y ↦ a⁻¹ • y + (-(a⁻¹ • b))
  have hTinv_T : ∀ y, T_inv (T y) = y := by
    intro y
    simp only [T_inv, T, smul_add, smul_smul, inv_mul_cancel₀ ha_pos.ne', one_smul,
      add_neg_cancel_right]
  let Ω : Set (EuclideanSpace ℝ (Fin (n + 1))) := T_inv '' Ω_s
  have hTinv_sub : T_inv '' (E_s ∩ Metric.ball (T x₀) (a * r₀) ∩ Ω_s) ⊆
      E ∩ Metric.ball x₀ r₀ ∩ Ω := by
    rintro _ ⟨z, ⟨⟨⟨y, hyE, rfl⟩, hzB⟩, hzΩ⟩, rfl⟩
    rw [hTinv_T]
    refine ⟨⟨hyE, ?_⟩, ⟨T y, hzΩ, hTinv_T y⟩⟩
    rw [← image_ball_affineSim ha_pos b x₀ r₀] at hzB
    rcases hzB with ⟨y', hy'B, hy'eq⟩
    have hy_eq : y' = y := by
      have := congrArg T_inv hy'eq
      exact (hTinv_T y').symm.trans (this.trans (hTinv_T y))
    exact hy_eq ▸ hy'B
  have hΩ_bplg_raw : HasBPLGWith n C_Ω ε_Ω 1 Ω :=
    hΩ_s_bplg.affineSim_image (inv_pos.mpr ha_pos) (-(a⁻¹ • b))
  have hΩ_bplg : HasBPLGWith n (M' : ℝ) ε' M' Ω :=
    hΩ_bplg_raw.mono hC_Ω_le_M' hε'_pos (min_le_left _ _) h1_le_M'
  have hΩ_meas : ENNReal.ofReal (ε' * r₀ ^ n) ≤ μH[n] (E ∩ Metric.ball x₀ r₀ ∩ Ω) := by
    have hε_le : ENNReal.ofReal (ε' * r₀ ^ n) ≤
        ENNReal.ofReal (a⁻¹ ^ n) * ENNReal.ofReal (coronaPieceFrac n C δ₁) := by
      rw [← ENNReal.ofReal_mul (pow_nonneg (inv_nonneg.mpr ha_pos.le) n)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hainv : a⁻¹ = K_cut * r₀ := by simp only [a, inv_inv]
      rw [hainv, mul_pow]
      have hε'le : ε' ≤ frac := min_le_right _ _
      calc ε' * r₀ ^ n ≤ frac * r₀ ^ n :=
            mul_le_mul_of_nonneg_right hε'le (pow_nonneg hr₀.le n)
        _ = K_cut ^ n * r₀ ^ n * coronaPieceFrac n C δ₁ := by simp only [frac]; ring
    calc ENNReal.ofReal (ε' * r₀ ^ n)
        ≤ ENNReal.ofReal (a⁻¹ ^ n) * ENNReal.ofReal (coronaPieceFrac n C δ₁) := hε_le
      _ ≤ ENNReal.ofReal (a⁻¹ ^ n) * μH[n] (E_s ∩ Metric.ball (T x₀) (a * r₀) ∩ Ω_s) :=
          mul_le_mul_right (hΩ_s_meas.trans (measure_mono hA₀_ball)) _
      _ = μH[n] (T_inv '' (E_s ∩ Metric.ball (T x₀) (a * r₀) ∩ Ω_s)) :=
          (hausdorffMeasure_image_affineSim (inv_pos.mpr ha_pos) (-(a⁻¹ • b)) _).symm
      _ ≤ μH[n] (E ∩ Metric.ball x₀ r₀ ∩ Ω) := measure_mono hTinv_sub
  exact ⟨Ω, hasIteratedBPLGWith_one_iff.mpr hΩ_bplg, hΩ_meas⟩

end MainTheorem

end MeasureTheory

end
