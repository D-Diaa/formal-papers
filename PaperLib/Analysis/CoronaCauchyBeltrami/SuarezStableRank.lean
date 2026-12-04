module

public import PaperLib.Analysis.CoronaCauchyBeltrami.StableRank.Consequences
public import PaperLib.Analysis.CoronaCauchyBeltrami.SuarezPerturb
import PaperLib.Analysis.CoronaCauchyBeltrami.SuarezDepth
import TauCeti.Analysis.Complex.Conformal.Montel.Basic

/-!
# Suárez's Topological Stable Rank Theorem for $H^\infty(\mathbb{D})$

Assembles the pure-proof under standard Lean axioms of Suárez's theorem
$$\mathrm{tsr}(H^\infty_b(B(0, 1))) = 2$$
(`Complex.suarez_topStableRank_ball_proof`) from the finite-depth $\bar\partial$-data construction
(`SuarezDepth.exists_depth_dbar_data`), a Montel normal-family limit (`TauCeti.montel`), and
Piece 3 (`SuarezPerturb.exists_isInvertiblePair_of_hasPairSupLowerBound`).
-/

@[expose] public section

open Set Metric Filter MeasureTheory ComplexConjugate Ring
open TauCeti (conjWirtingerDeriv pseudoHyperbolicExpr)
open scoped Real Topology ContDiff

namespace Complex

private lemma mobius_add_mono {a b a' b' : ℝ}
    (ha : 0 ≤ a) (ha' : a' < 1) (hab : a ≤ a')
    (hb : 0 ≤ b) (hb' : b' < 1) (hbb : b ≤ b') :
    (a + b) / (1 + a * b) ≤ (a' + b') / (1 + a' * b') := by
  have hd1 : 0 < 1 + a * b := by nlinarith
  have hd2 : 0 < 1 + a' * b' := by nlinarith
  rw [div_le_div_iff₀ hd1 hd2]
  have h1 : (a' + b') * (1 + a * b) - (a + b) * (1 + a' * b') =
      (a' - a) * (1 - b * b') + (b' - b) * (1 - a * a') := by ring
  have hbb' : 0 ≤ 1 - b * b' := by nlinarith
  have haa' : 0 ≤ 1 - a * a' := by nlinarith
  nlinarith

/-! ### Uniform finite-depth lower bound and Montel limit -/

/-- Absolute pseudohyperbolic radius used in the `HasPairSupLowerBound` approximation. -/
noncomputable def suarezSupRadius : ℝ :=
  (Real.sqrt (499 / 500) + (9999 / 10000 : ℝ)) /
    (1 + Real.sqrt (499 / 500) * (9999 / 10000 : ℝ))

/-- Definitional unfolding of `Complex.suarezSupRadius`. -/
theorem suarezSupRadius_def :
    suarezSupRadius =
      (Real.sqrt (499 / 500) + (9999 / 10000 : ℝ)) /
        (1 + Real.sqrt (499 / 500) * (9999 / 10000 : ℝ)) := rfl

/-- `Complex.suarezSupRadius` lies strictly in `(0, 1)`. -/
theorem suarezSupRadius_mem_Ioo : 0 < suarezSupRadius ∧ suarezSupRadius < 1 := by
  rw [suarezSupRadius_def]
  have hs0 : 0 < Real.sqrt (499 / 500) := Real.sqrt_pos.mpr (by norm_num)
  have hs1 : Real.sqrt (499 / 500) < 1 := by
    rw [Real.sqrt_lt' zero_lt_one]; norm_num
  have hden : 0 < 1 + Real.sqrt (499 / 500) * (9999 / 10000 : ℝ) := by positivity
  refine ⟨by positivity, (div_lt_one hden).mpr ?_⟩
  nlinarith

private lemma exists_depth_approx_pair
    {f g : HInftyBanachAlg (ball (0 : ℂ) 1)} (hf1 : ‖f‖ ≤ 1) (hg1 : ‖g‖ ≤ 1)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ δ_star : ℝ, 0 < δ_star ∧
      ∀ N : ℕ, ∃ fN gN : HInftyBanachAlg (ball (0 : ℂ) 1),
        ‖fN - f‖ ≤ ε / 4 ∧ ‖gN - g‖ ≤ ε / 4 ∧ ‖fN‖ ≤ 2 ∧ ‖gN‖ ≤ 2 ∧
        ∀ z : ball (0 : ℂ) 1, ‖z.1‖ < 1 - (1 / 2 : ℝ) ^ N →
          ∃ w : ball (0 : ℂ) 1,
            pseudoHyperbolicExpr z.1 w.1 ≤ suarezSupRadius ∧
            δ_star ≤ ‖fN.1 w‖ + ‖gN.1 w‖ := by
  classical
  let c₁ : ℝ := suarezCellLower ε
  have hc₁ : 0 < c₁ := suarezCellLower_pos hε0
  let M₀ : ℝ := suarezDbarSolBound c₁
  have hM₀ : 0 < M₀ := suarezDbarSolBound_pos hc₁
  let α : ℝ := ε / (4 * (1 + 2 * M₀))
  have hα : 0 < α := by dsimp only [α]; positivity
  let β : ℝ := min (α / 4) (1 / 4)
  have hβ0 : 0 < β := lt_min (by linarith) (by norm_num)
  have hβ1 : β ≤ 1 / 4 := min_le_right _ _
  have hβ_le_α4 : β ≤ α / 4 := min_le_left _ _
  let δ₁ : ℝ := β ^ mPack
  have hδ₁ : 0 < δ₁ := pow_pos hβ0 mPack
  let δ_star : ℝ :=
    min c₁ (min (1 / (2 * M₀)) (min (α / 4) (min (δ₁ / (2 * α * M₀)) (δ₁ / 2))))
  have hδ_star : 0 < δ_star :=
    lt_min hc₁ (lt_min (by positivity)
      (lt_min (by linarith) (lt_min (by positivity) (by linarith))))
  refine ⟨δ_star, hδ_star, fun N ↦ ?_⟩
  obtain ⟨g₁, Z_map, v, hg₁_dist, hg₁_norm, hg₁_lo, hZ_mem, hχ_cd, hχ_range,
      hv_cd, hv_eq, hv_bd⟩ := exists_depth_dbar_data hf1 hg1 hβ0 hβ1 hε0 hε1 N
  let B := contourBoundaryCells f β N
  let U := contourInsideCells f β N
  let A := B.image fun p ↦ dyadicCellCenter p.1 p.2
  let Z_act := A.biUnion Z_map
  let r_star := moatZeroRadius c₁
  have hr_pos : 0 < r_star := moatZeroRadius_pos c₁
  have hr_le : r_star ≤ 1 / 20000 := moatZeroRadius_le c₁
  let χ : ℂ → ℝ := fun z ↦ contourCutoff U z * ∏ b ∈ Z_act, zeroDiscCutoff b r_star z
  let F_fn : ℂ → ℂ := fun z ↦
    bcfZeroExtend f.1 z + (α : ℂ) * ((χ z : ℂ) - bcfZeroExtend g₁.1 z * v z)
  have hF_diff : DifferentiableOn ℂ F_fn (ball (0 : ℂ) 1) := by
    intro z hz
    have hf_d : DifferentiableAt ℂ (bcfZeroExtend f.1) z :=
      f.2.differentiableAt (isOpen_ball.mem_nhds hz)
    have hg_d : DifferentiableAt ℂ (bcfZeroExtend g₁.1) z :=
      g₁.2.differentiableAt (isOpen_ball.mem_nhds hz)
    have hχ_d : DifferentiableAt ℝ (fun w ↦ (χ w : ℂ)) z :=
      Complex.ofRealCLM.differentiableAt.comp z ((hχ_cd.differentiable (by norm_num)) z)
    have hv_d : DifferentiableAt ℝ v z :=
      (hv_cd.differentiableOn (by norm_num)).differentiableAt (isOpen_ball.mem_nhds hz)
    have hprod_d : DifferentiableAt ℝ (fun w ↦ bcfZeroExtend g₁.1 w * v w) z :=
      (hg_d.restrictScalars ℝ).mul hv_d
    have hsub_d : DifferentiableAt ℝ ((fun w ↦ (χ w : ℂ)) - fun w ↦ bcfZeroExtend g₁.1 w * v w) z :=
      hχ_d.sub hprod_d
    have hFeq : F_fn = bcfZeroExtend f.1 +
        (α : ℂ) • ((fun w ↦ (χ w : ℂ)) - fun w ↦ bcfZeroExtend g₁.1 w * v w) := by
      ext w; simp [F_fn, Pi.add_apply, Pi.smul_apply, Pi.sub_apply]
    have hF_rd : DifferentiableAt ℝ F_fn z := by
      rw [hFeq]; exact (hf_d.restrictScalars ℝ).add (hsub_d.const_smul (α : ℂ))
    refine (TauCeti.differentiableAt_iff_conjWirtingerDeriv_apply_one_eq_zero hF_rd).mpr ?_
      |>.differentiableWithinAt
    have hmul_cw := congrArg (fun L : ℂ →L⋆[ℂ] ℂ ↦ L 1)
      (TauCeti.conjWirtingerDeriv_fun_mul (hg_d.restrictScalars ℝ) hv_d)
    simp only [add_apply, smul_apply, smul_eq_mul, hg_d.conjWirtingerDeriv_eq_zero, zero_apply,
      mul_zero, add_zero, bcfZeroExtend_of_mem g₁.1 hz] at hmul_cw
    have hsub_cw := congrArg (fun L : ℂ →L⋆[ℂ] ℂ ↦ L 1)
      (TauCeti.conjWirtingerDeriv_sub hχ_d hprod_d)
    simp only [sub_apply] at hsub_cw
    have hsmul_cw := congrArg (fun L : ℂ →L⋆[ℂ] ℂ ↦ L 1)
      (TauCeti.conjWirtingerDeriv_const_smul
        (g := (fun w ↦ (χ w : ℂ)) - fun w ↦ bcfZeroExtend g₁.1 w * v w) (x := z) (α : ℂ))
    simp only [smul_apply, smul_eq_mul] at hsmul_cw
    have hadd_cw := congrArg (fun L : ℂ →L⋆[ℂ] ℂ ↦ L 1)
      (TauCeti.conjWirtingerDeriv_add (hf_d.restrictScalars ℝ) (hsub_d.const_smul (α : ℂ)))
    simp only [hf_d.conjWirtingerDeriv_eq_zero, zero_add] at hadd_cw
    rw [hFeq, hadd_cw, hsmul_cw, hsub_cw, hmul_cw, hv_eq z hz, sub_self, mul_zero]
  have hF_sub_bd : ∀ z ∈ ball (0 : ℂ) 1, ‖F_fn z - bcfZeroExtend f.1 z‖ ≤ ε / 4 := by
    intro z hz
    have h1 : F_fn z - bcfZeroExtend f.1 z = (α : ℂ) * ((χ z : ℂ) - g₁.1 ⟨z, hz⟩ * v z) := by
      dsimp only [F_fn]; rw [bcfZeroExtend_of_mem g₁.1 hz]; ring
    rw [h1, norm_mul, Complex.norm_of_nonneg hα.le]
    have hχ_norm : ‖(χ z : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_real, Real.norm_of_nonneg (hχ_range z).1]; exact (hχ_range z).2
    have hg_pt : ‖g₁.1 ⟨z, hz⟩‖ ≤ 2 :=
      (BoundedContinuousFunction.norm_coe_le_norm g₁.1 ⟨z, hz⟩).trans hg₁_norm
    have hgv : ‖g₁.1 ⟨z, hz⟩ * v z‖ ≤ 2 * M₀ := by
      rw [norm_mul]; exact mul_le_mul hg_pt (hv_bd z hz) (norm_nonneg _) (by norm_num)
    have hsub : ‖(χ z : ℂ) - g₁.1 ⟨z, hz⟩ * v z‖ ≤ 1 + 2 * M₀ :=
      (norm_sub_le _ _).trans (add_le_add hχ_norm hgv)
    calc α * ‖(χ z : ℂ) - g₁.1 ⟨z, hz⟩ * v z‖
        ≤ α * (1 + 2 * M₀) := mul_le_mul_of_nonneg_left hsub hα.le
      _ = ε / 4 := by dsimp only [α]; field_simp [(by positivity : (1 + 2 * M₀) ≠ 0)]
  have hF_bd : ∀ z ∈ ball (0 : ℂ) 1, ‖F_fn z‖ ≤ 2 := fun z hz ↦ by
    have h1 := norm_sub_norm_le (F_fn z) (bcfZeroExtend f.1 z)
    have h2 : ‖bcfZeroExtend f.1 z‖ ≤ 1 := (norm_bcfZeroExtend_le_norm f z).trans hf1
    linarith [hF_sub_bd z hz]
  have hF_hol : IsBoundedHolomorphicOn (ball (0 : ℂ) 1) F_fn := ⟨hF_diff, 2, by norm_num, hF_bd⟩
  let fN : HInftyBanachAlg (ball (0 : ℂ) 1) := toHInftyBanachAlg hF_hol
  have hfN_sub : ‖fN - f‖ ≤ ε / 4 := by
    change ‖(fN - f).1‖ ≤ ε / 4
    rw [BoundedContinuousFunction.norm_le (by linarith)]
    intro z
    change ‖F_fn z.1 - f.1 z‖ ≤ ε / 4
    simpa [bcfZeroExtend_of_mem f.1 z.2] using hF_sub_bd z.1 z.2
  have hfN_norm : ‖fN‖ ≤ 2 := by
    change ‖fN.1‖ ≤ 2
    rw [BoundedContinuousFunction.norm_le (by norm_num)]
    intro z; exact hF_bd z.1 z.2
  -- Any point in a boundary bump support or zero disc lies within `9999/10000` of a center `a ∈ A`.
  have hnear_center : ∀ {u : ℂ} (hu : u ∈ ball (0 : ℂ) 1),
      ((∃ p ∈ B, u ∈ tsupport (cellBump p.1 p.2)) ∨
        (∃ b ∈ Z_act, pseudoHyperbolicExpr u b ≤ r_star)) →
      ∃ w : ball (0 : ℂ) 1,
        pseudoHyperbolicExpr u w.1 ≤ 9999 / 10000 ∧ c₁ ≤ ‖g₁.1 w‖ := by
    rintro u hu (⟨p, hpB, hpu⟩ | ⟨b, hbZ, hub⟩)
    · have hpv : p.2 < 2 ^ p.1 :=
        (mem_dyadicCellsUpTo_iff.mp (mem_contourBoundaryCells_iff.mp hpB).1).2
      refine ⟨⟨dyadicCellCenter p.1 p.2, dyadicCellCenter_mem_ball p.1 p.2⟩,
        (pseudoHyperbolicExpr_le_of_mem_tsupport_cellBump hpv hpu
          (dyadicCellCenter_mem_dyadicCellTop hpv)).2.trans (by norm_num), hg₁_lo p hpB⟩
    · obtain ⟨a, haA, hba⟩ := Finset.mem_biUnion.mp hbZ
      obtain ⟨p, hpB, rfl⟩ := Finset.mem_image.mp haA
      have hbm := hZ_mem _ (Finset.mem_image.mpr ⟨p, hpB, rfl⟩) b hba
      have htri := pseudoHyperbolicExpr_triangle_weak (mem_ball_zero_iff.mp hu)
        (mem_ball_zero_iff.mp hbm.1)
        (mem_ball_zero_iff.mp (dyadicCellCenter_mem_ball p.1 p.2))
      refine ⟨⟨dyadicCellCenter p.1 p.2, dyadicCellCenter_mem_ball p.1 p.2⟩,
        by linarith [hbm.2], hg₁_lo p hpB⟩
  have hU_valid : ∀ p ∈ U, p.1 ≤ N ∧ p.2 < 2 ^ p.1 := fun p hp ↦
    ⟨(mem_contourInsideCells_iff.mp hp).1, (mem_contourInsideCells_iff.mp hp).2.1⟩
  have hB_rim : ∀ p ∈ U, p.1 = N → p ∈ B := fun p hp hN ↦ mem_contourBoundaryCells_of_rim hp hN
  have hB_adj : ∀ p q : ℕ × ℕ, p.1 ≤ N → p.2 < 2 ^ p.1 → q.1 ≤ N → q.2 < 2 ^ q.1 →
      dyadicCellAdj p q → p ∈ U → q ∉ U → p ∈ B ∧ q ∈ B := by
    intro p q hp1 hp2 hq1 hq2 hadj hpU hqU
    have hpt := (mem_contourInsideCells_iff.mp hpU).2.2
    have hqf : cellInside f β q.1 q.2 ≠ true := fun ht ↦
      hqU (mem_contourInsideCells_iff.mpr ⟨hq1, hq2, ht⟩)
    have hne : cellInside f β p.1 p.2 ≠ cellInside f β q.1 q.2 := by rw [hpt]; exact hqf.symm
    have hadj' : dyadicCellsAdjacent p q := hadj
    exact ⟨mem_contourBoundaryCells_of_adjacent_ne (mem_dyadicCellsUpTo_iff.mpr ⟨hp1, hp2⟩)
        (mem_dyadicCellsUpTo_iff.mpr ⟨hq1, hq2⟩) hadj' hne,
      mem_contourBoundaryCells_of_adjacent_ne (mem_dyadicCellsUpTo_iff.mpr ⟨hq1, hq2⟩)
        (mem_dyadicCellsUpTo_iff.mpr ⟨hp1, hp2⟩) (dyadicCellsAdjacent_symm hadj') hne.symm⟩
  have h9999_le : (9999 / 10000 : ℝ) ≤ suarezSupRadius := by
    rw [suarezSupRadius_def]
    have hs0 : 0 < Real.sqrt (499 / 500) := Real.sqrt_pos.mpr (by norm_num)
    have hden : 0 < 1 + Real.sqrt (499 / 500) * (9999 / 10000 : ℝ) := by positivity
    rw [le_div_iff₀ hden]; nlinarith
  have hsqrt_le : Real.sqrt (499 / 500) ≤ suarezSupRadius := by
    rw [suarezSupRadius_def]
    have hs0 : 0 < Real.sqrt (499 / 500) := Real.sqrt_pos.mpr (by norm_num)
    have hs1 : Real.sqrt (499 / 500) < 1 := by rw [Real.sqrt_lt' zero_lt_one]; norm_num
    have hden : 0 < 1 + Real.sqrt (499 / 500) * (9999 / 10000 : ℝ) := by positivity
    rw [le_div_iff₀ hden]; nlinarith
  refine ⟨fN, g₁, hfN_sub, hg₁_dist.le, hfN_norm, hg₁_norm, fun z hz_rad ↦ ?_⟩
  let n : ℕ := dyadicRadGen z.1
  let k : ℕ := dyadicAngIdx n z.1
  have hz_top : z.1 ∈ dyadicCellTop n k := ⟨z.2, rfl, rfl⟩
  have hk_lt : k < 2 ^ n := (dyadicAngIdx_bounds n z.1).1
  have hn_lt : n < N := by
    have h1 := (dyadicRadGen_bounds (mem_ball_zero_iff.mp z.2)).2
    have h2 : (1 / 2 : ℝ) ^ N < (1 / 2 : ℝ) ^ n := by linarith
    by_contra hge; push Not at hge
    have hle : (1 / 2 : ℝ) ^ n ≤ (1 / 2 : ℝ) ^ N :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hge
    linarith
  by_cases hhit : (∃ p ∈ B, z.1 ∈ tsupport (cellBump p.1 p.2)) ∨
      (∃ b ∈ Z_act, pseudoHyperbolicExpr z.1 b ≤ r_star)
  · obtain ⟨w, hw_ph, hw_ge⟩ := hnear_center z.2 hhit
    exact ⟨w, hw_ph.trans h9999_le,
      (min_le_left _ _).trans (hw_ge.trans (le_add_of_nonneg_left (norm_nonneg _)))⟩
  · push Not at hhit
    by_cases hnkU : (n, k) ∈ U
    · -- Inside `U` off collar and zero discs: `χ z.1 = 1` and `‖f z‖ < β ≤ α / 4`.
      have hcut1 : contourCutoff U z.1 = 1 :=
        contourCutoff_eq_one_of_mem_dyadicCellTop hU_valid hB_rim hB_adj hz_top hnkU hhit.1
      have hprod1 : ∏ b ∈ Z_act, zeroDiscCutoff b r_star z.1 = 1 :=
        Finset.prod_eq_one fun b hb ↦
          zeroDiscCutoff_eq_one_of_notMem_or_le hr_pos (Or.inr (hhit.2 b hb).le)
      have hχ1 : χ z.1 = 1 := by dsimp only [χ]; rw [hcut1, hprod1, mul_one]
      have hf_lt : ‖f.1 z‖ < β :=
        norm_lt_of_mem_contourInsideCells hβ0 (hβ1.trans (by norm_num)) hnkU hz_top
      refine ⟨z, by rw [TauCeti.pseudoHyperbolicExpr_self]; exact suarezSupRadius_mem_Ioo.1.le, ?_⟩
      by_cases hg_big : 1 / (2 * M₀) ≤ ‖g₁.1 z‖
      · exact ((min_le_right _ _).trans (min_le_left _ _)).trans
          (hg_big.trans (le_add_of_nonneg_left (norm_nonneg _)))
      · push Not at hg_big
        have hgv_lt : ‖g₁.1 z * v z.1‖ < 1 / 2 := by
          rw [norm_mul]
          calc ‖g₁.1 z‖ * ‖v z.1‖
              ≤ ‖g₁.1 z‖ * M₀ := mul_le_mul_of_nonneg_left (hv_bd z.1 z.2) (norm_nonneg _)
            _ < (1 / (2 * M₀)) * M₀ := mul_lt_mul_of_pos_right hg_big hM₀
            _ = 1 / 2 := by field_simp [hM₀.ne']
        have h1mgv : 1 / 2 ≤ ‖(1 : ℂ) - g₁.1 z * v z.1‖ := by
          have := norm_sub_norm_le (1 : ℂ) (g₁.1 z * v z.1)
          rw [norm_one] at this; linarith
        have hfN_eq : fN.1 z = f.1 z + (α : ℂ) * (1 - g₁.1 z * v z.1) := by
          change F_fn z.1 = _
          dsimp only [F_fn]
          rw [bcfZeroExtend_of_mem f.1 z.2, bcfZeroExtend_of_mem g₁.1 z.2, hχ1,
            Complex.ofReal_one]
        have hfN_ge : α / 4 ≤ ‖fN.1 z‖ := by
          have htri := norm_sub_norm_le ((α : ℂ) * (1 - g₁.1 z * v z.1)) (-f.1 z)
          rw [sub_neg_eq_add, add_comm, ← hfN_eq, norm_neg, norm_mul,
            Complex.norm_of_nonneg hα.le] at htri
          nlinarith
        have hδ_le : δ_star ≤ α / 4 :=
          (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
        exact hδ_le.trans (hfN_ge.trans (le_add_of_nonneg_right (norm_nonneg _)))
    · -- Outside `U` (`n < N`): pick `z' ∈ dyadicCellTop n k` with `δ₁ ≤ ‖f z'‖`.
      obtain ⟨z', hz'_top, hz'_ge⟩ :=
        exists_norm_ge_pow_of_not_mem_contourInsideCells hβ0 (hβ1.trans (by norm_num))
          hn_lt.le hk_lt hnkU
      have hzz'_ph : pseudoHyperbolicExpr z.1 z' ≤ Real.sqrt (499 / 500) :=
        pseudoHyperbolicExpr_le_of_same_dyadicCellTop hz_top hz'_top
      by_cases hhit' : (∃ p ∈ B, z' ∈ tsupport (cellBump p.1 p.2)) ∨
          (∃ b ∈ Z_act, pseudoHyperbolicExpr z' b ≤ r_star)
      · obtain ⟨w, hw_ph, hw_ge⟩ := hnear_center hz'_top.1 hhit'
        have htri := pseudoHyperbolicExpr_triangle_strong (mem_ball_zero_iff.mp z.2)
          (mem_ball_zero_iff.mp w.2) (mem_ball_zero_iff.mp hz'_top.1)
        have hmono := mobius_add_mono
          (TauCeti.pseudoHyperbolicExpr_nonneg z.1 z')
          (by rw [Real.sqrt_lt' zero_lt_one]; norm_num) hzz'_ph
          (TauCeti.pseudoHyperbolicExpr_nonneg z' w.1) (by norm_num) hw_ph
        exact ⟨w, htri.trans hmono,
          (min_le_left _ _).trans (hw_ge.trans (le_add_of_nonneg_left (norm_nonneg _)))⟩
      · push Not at hhit'
        let z'b : ball (0 : ℂ) 1 := ⟨z', hz'_top.1⟩
        have hcut0 : contourCutoff U z' = 0 :=
          contourCutoff_eq_zero_of_mem_dyadicCellTop hU_valid hB_rim hB_adj hn_lt hz'_top hnkU
            hhit'.1
        have hχ0 : χ z' = 0 := by dsimp only [χ]; rw [hcut0, zero_mul]
        refine ⟨z'b, hzz'_ph.trans hsqrt_le, ?_⟩
        by_cases hg_big : δ₁ / (2 * α * M₀) ≤ ‖g₁.1 z'b‖
        · have hδ_le : δ_star ≤ δ₁ / (2 * α * M₀) :=
            (min_le_right _ _).trans ((min_le_right _ _).trans
              ((min_le_right _ _).trans (min_le_left _ _)))
          exact hδ_le.trans (hg_big.trans (le_add_of_nonneg_left (norm_nonneg _)))
        · push Not at hg_big
          have hgv_lt : ‖(α : ℂ) * (g₁.1 z'b * v z')‖ < δ₁ / 2 := by
            rw [norm_mul, Complex.norm_of_nonneg hα.le, norm_mul]
            calc α * (‖g₁.1 z'b‖ * ‖v z'‖)
                ≤ α * (‖g₁.1 z'b‖ * M₀) :=
                  mul_le_mul_of_nonneg_left
                    (mul_le_mul_of_nonneg_left (hv_bd z' hz'_top.1) (norm_nonneg _)) hα.le
              _ < α * ((δ₁ / (2 * α * M₀)) * M₀) :=
                  mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_right hg_big hM₀) hα
              _ = δ₁ / 2 := by field_simp [hα.ne', hM₀.ne']
          have hfN_eq : fN.1 z'b = f.1 z'b - (α : ℂ) * (g₁.1 z'b * v z') := by
            change F_fn z' = _
            dsimp only [F_fn]
            rw [bcfZeroExtend_of_mem f.1 hz'_top.1,
              bcfZeroExtend_of_mem g₁.1 hz'_top.1, hχ0, Complex.ofReal_zero]
            ring
          have hfN_ge : δ₁ / 2 ≤ ‖fN.1 z'b‖ := by
            have := norm_sub_norm_le (f.1 z'b) ((α : ℂ) * (g₁.1 z'b * v z'))
            rw [← hfN_eq] at this; linarith
          have hδ_le : δ_star ≤ δ₁ / 2 :=
            (min_le_right _ _).trans ((min_le_right _ _).trans
              ((min_le_right _ _).trans (min_le_right _ _)))
          exact hδ_le.trans (hfN_ge.trans (le_add_of_nonneg_right (norm_nonneg _)))

/-- Montel limit: every pair `(f, g)` in the unit ball of `HInftyBanachAlg (ball 0 1)` can be
approximated within `ε / 2` by a pair `(f₁, g₁)` satisfying `HasPairSupLowerBound`. -/
theorem exists_hasPairSupLowerBound_approx
    {f g : HInftyBanachAlg (ball (0 : ℂ) 1)} (hf1 : ‖f‖ ≤ 1) (hg1 : ‖g‖ ≤ 1)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ (f₁ g₁ : HInftyBanachAlg (ball (0 : ℂ) 1)) (δ_star : ℝ),
      ‖f₁ - f‖ < ε / 2 ∧ ‖g₁ - g‖ < ε / 2 ∧
      HasPairSupLowerBound f₁ g₁ suarezSupRadius δ_star := by
  classical
  obtain ⟨δ_star, hδ_star, hdepth⟩ := exists_depth_approx_pair hf1 hg1 hε0 hε1
  choose fSeq gSeq hf_sub hg_sub hf_norm hg_norm hlow using hdepth
  let F : ℕ → ℂ → ℂ × ℂ := fun N z ↦
    (bcfZeroExtend (fSeq N).1 z, bcfZeroExtend (gSeq N).1 z)
  have hF_diff : ∀ N : ℕ, DifferentiableOn ℂ (F N) (ball (0 : ℂ) 1) := fun N ↦
    (fSeq N).2.prodMk (gSeq N).2
  have hF_bd : TauCeti.IsLocallyBoundedOn F (ball (0 : ℂ) 1) :=
    TauCeti.isLocallyBoundedOn_of_forall_norm_le (C := 2) fun N z _ ↦ by
      rw [Prod.norm_def]
      exact max_le ((norm_bcfZeroExtend_le_norm (fSeq N) z).trans (hf_norm N))
        ((norm_bcfZeroExtend_le_norm (gSeq N) z).trans (hg_norm N))
  obtain ⟨φ, H, hφ, hH_diff, hconv⟩ := TauCeti.montel isOpen_ball hF_diff hF_bd
  have hH1_diff : DifferentiableOn ℂ (fun z ↦ (H z).1) (ball (0 : ℂ) 1) :=
    (ContinuousLinearMap.fst ℂ ℂ ℂ).differentiable.comp_differentiableOn hH_diff
  have hH2_diff : DifferentiableOn ℂ (fun z ↦ (H z).2) (ball (0 : ℂ) 1) :=
    (ContinuousLinearMap.snd ℂ ℂ ℂ).differentiable.comp_differentiableOn hH_diff
  have hpt : ∀ z ∈ ball (0 : ℂ) 1,
      Tendsto (fun k ↦ F (φ k) z) atTop (𝓝 (H z)) := fun z hz ↦ hconv.tendsto_at hz
  have hH1_bd : ∀ z ∈ ball (0 : ℂ) 1, ‖(H z).1‖ ≤ 2 := fun z hz ↦
    le_of_tendsto ((continuous_fst.tendsto (H z)).comp (hpt z hz)).norm
      (Eventually.of_forall fun k ↦
        (norm_bcfZeroExtend_le_norm (fSeq (φ k)) z).trans (hf_norm (φ k)))
  have hH2_bd : ∀ z ∈ ball (0 : ℂ) 1, ‖(H z).2‖ ≤ 2 := fun z hz ↦
    le_of_tendsto ((continuous_snd.tendsto (H z)).comp (hpt z hz)).norm
      (Eventually.of_forall fun k ↦
        (norm_bcfZeroExtend_le_norm (gSeq (φ k)) z).trans (hg_norm (φ k)))
  let f₁ : HInftyBanachAlg (ball (0 : ℂ) 1) :=
    toHInftyBanachAlg ⟨hH1_diff, 2, by norm_num, hH1_bd⟩
  let g₁ : HInftyBanachAlg (ball (0 : ℂ) 1) :=
    toHInftyBanachAlg ⟨hH2_diff, 2, by norm_num, hH2_bd⟩
  have hf₁_sub : ‖f₁ - f‖ ≤ ε / 4 := by
    change ‖(f₁ - f).1‖ ≤ ε / 4
    rw [BoundedContinuousFunction.norm_le (by linarith)]
    intro z
    change ‖(H z.1).1 - f.1 z‖ ≤ ε / 4
    have ht : Tendsto (fun k ↦ ‖(fSeq (φ k)).1 z - f.1 z‖) atTop (𝓝 ‖(H z.1).1 - f.1 z‖) := by
      have h1 := ((continuous_fst.tendsto (H z.1)).comp (hpt z.1 z.2)).sub_const (f.1 z)
      simpa [F, bcfZeroExtend_of_mem _ z.2] using h1.norm
    refine le_of_tendsto ht (Eventually.of_forall fun k ↦ ?_)
    exact (BoundedContinuousFunction.norm_coe_le_norm (fSeq (φ k) - f).1 z).trans (hf_sub (φ k))
  have hg₁_sub : ‖g₁ - g‖ ≤ ε / 4 := by
    change ‖(g₁ - g).1‖ ≤ ε / 4
    rw [BoundedContinuousFunction.norm_le (by linarith)]
    intro z
    change ‖(H z.1).2 - g.1 z‖ ≤ ε / 4
    have ht : Tendsto (fun k ↦ ‖(gSeq (φ k)).1 z - g.1 z‖) atTop (𝓝 ‖(H z.1).2 - g.1 z‖) := by
      have h1 := ((continuous_snd.tendsto (H z.1)).comp (hpt z.1 z.2)).sub_const (g.1 z)
      simpa [F, bcfZeroExtend_of_mem _ z.2] using h1.norm
    refine le_of_tendsto ht (Eventually.of_forall fun k ↦ ?_)
    exact (BoundedContinuousFunction.norm_coe_le_norm (gSeq (φ k) - g).1 z).trans (hg_sub (φ k))
  refine ⟨f₁, g₁, δ_star, by linarith, by linarith,
    suarezSupRadius_mem_Ioo.1, suarezSupRadius_mem_Ioo.2, hδ_star, fun z ↦ ?_⟩
  let K : Set ℂ := {w ∈ ball (0 : ℂ) 1 | pseudoHyperbolicExpr z.1 w ≤ suarezSupRadius}
  have hK_sub : K ⊆ ball (0 : ℂ) 1 := fun _ hw ↦ hw.1
  have hz_lt : ‖z.1‖ < 1 := mem_ball_zero_iff.mp z.2
  have hR_Ioo := suarezSupRadius_mem_Ioo
  let rK : ℝ := 1 - ((1 - suarezSupRadius) / (2 * (1 + suarezSupRadius))) * (1 - ‖z.1‖)
  have hrK_lt : rK < 1 := by
    dsimp only [rK]
    have h1 : 0 < (1 - suarezSupRadius) / (2 * (1 + suarezSupRadius)) :=
      div_pos (by linarith) (by linarith)
    have h2 : 0 < 1 - ‖z.1‖ := sub_pos.mpr hz_lt
    nlinarith
  have hK_eq : K = closedBall (0 : ℂ) rK ∩
      (fun w : ℂ ↦ ‖z.1 - w‖ / ‖1 - conj w * z.1‖) ⁻¹' Iic suarezSupRadius := by
    ext w
    simp only [K, Set.mem_ofPred_eq, mem_inter_iff, mem_closedBall_zero_iff, mem_preimage,
      mem_Iic, TauCeti.pseudoHyperbolicExpr_eq_norm_div_norm]
    refine ⟨fun ⟨hw1, hph⟩ ↦ ⟨?_, hph⟩, fun ⟨hwr, hph⟩ ↦
      ⟨mem_ball_zero_iff.mpr (hwr.trans_lt hrK_lt), hph⟩⟩
    have hbd := norm_and_dist_bounds_of_pseudoHyperbolicExpr_le hz_lt (mem_ball_zero_iff.mp hw1)
      hR_Ioo.1.le hR_Ioo.2 (by rwa [TauCeti.pseudoHyperbolicExpr_eq_norm_div_norm])
    dsimp only [rK]; linarith [hbd.1]
  have hK_cpt : IsCompact K := by
    rw [hK_eq]
    have hcl : IsClosed (closedBall (0 : ℂ) rK ∩
        (fun w : ℂ ↦ ‖z.1 - w‖ / ‖1 - conj w * z.1‖) ⁻¹' Iic suarezSupRadius) := by
      refine ((continuous_const.sub continuous_id).norm.continuousOn.div
        (continuous_const.sub
          ((continuous_conj.comp continuous_id).mul continuous_const)).norm.continuousOn
        fun w hw ↦ ?_).preimage_isClosed_of_isClosed isClosed_closedBall isClosed_Iic
      change ‖1 - conj w * z.1‖ ≠ 0
      exact (TauCeti.norm_one_sub_conj_mul_pos_of_norm_le_one_of_norm_lt_one hz_lt.le
        ((mem_closedBall_zero_iff.mp hw).trans_lt hrK_lt)).ne'
    exact (isCompact_closedBall (0 : ℂ) rK).of_isClosed_subset hcl Set.inter_subset_left
  obtain ⟨K₀, hK₀⟩ := exists_pow_lt_of_lt_one (sub_pos.mpr hz_lt) (by norm_num : (1 / 2 : ℝ) < 1)
  have hrad_ge : ∀ k ≥ K₀, ‖z.1‖ < 1 - (1 / 2 : ℝ) ^ (φ k) := fun k hk ↦ by
    have hle : (1 / 2 : ℝ) ^ (φ k) ≤ (1 / 2 : ℝ) ^ K₀ :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (hk.trans (hφ.id_le k))
    linarith
  have hw_ex : ∀ k : ℕ, ∃ w : ℂ, w ∈ K ∧
      (K₀ ≤ k → ∃ hw : w ∈ ball (0 : ℂ) 1,
        δ_star ≤ ‖(fSeq (φ k)).1 ⟨w, hw⟩‖ + ‖(gSeq (φ k)).1 ⟨w, hw⟩‖) := fun k ↦ by
    by_cases hk : K₀ ≤ k
    · obtain ⟨w, hw_ph, hw_ge⟩ := hlow (φ k) z (hrad_ge k hk)
      exact ⟨w.1, ⟨w.2, hw_ph⟩, fun _ ↦ ⟨w.2, hw_ge⟩⟩
    · exact ⟨z.1, ⟨z.2, by rw [TauCeti.pseudoHyperbolicExpr_self]; exact hR_Ioo.1.le⟩,
        fun h ↦ (hk h).elim⟩
  choose wSeq hwK hwGe using hw_ex
  obtain ⟨w₀, hw₀K, ψ, hψ, hw_lim⟩ := hK_cpt.tendsto_subseq hwK
  have hunif : TendstoUniformlyOn (fun k ↦ F (φ k)) H atTop K :=
    (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hK_cpt).mp (hconv.mono hK_sub)
  have hcomp_lim : Tendsto (fun j ↦ F (φ (ψ j)) (wSeq (ψ j))) atTop (𝓝 (H w₀)) := by
    rw [Metric.tendsto_atTop]
    intro η hη
    have hH_cont : ContinuousAt H w₀ := hH_diff.continuousOn.continuousAt
      (isOpen_ball.mem_nhds (hK_sub hw₀K))
    obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp
      ((Metric.tendstoUniformlyOn_iff.mp hunif) (η / 2) (half_pos hη))
    obtain ⟨N₂, hN₂⟩ :=
      (Metric.tendsto_atTop.mp (hH_cont.tendsto.comp hw_lim)) (η / 2) (half_pos hη)
    refine ⟨max N₁ N₂, fun j hj ↦ ?_⟩
    have hj1 : N₁ ≤ ψ j := (le_max_left N₁ N₂).trans (hj.trans (hψ.id_le j))
    have hj2 : N₂ ≤ j := (le_max_right N₁ N₂).trans hj
    have h1 : dist (H (wSeq (ψ j))) (F (φ (ψ j)) (wSeq (ψ j))) < η / 2 :=
      hN₁ (ψ j) hj1 (wSeq (ψ j)) (hwK (ψ j))
    have h2 : dist (H (wSeq (ψ j))) (H w₀) < η / 2 := hN₂ j hj2
    calc dist (F (φ (ψ j)) (wSeq (ψ j))) (H w₀)
        ≤ dist (F (φ (ψ j)) (wSeq (ψ j))) (H (wSeq (ψ j))) + dist (H (wSeq (ψ j))) (H w₀) :=
          dist_triangle _ _ _
      _ = dist (H (wSeq (ψ j))) (F (φ (ψ j)) (wSeq (ψ j))) + dist (H (wSeq (ψ j))) (H w₀) := by
          rw [dist_comm]
      _ < η / 2 + η / 2 := add_lt_add h1 h2
      _ = η := add_halves η
  have hsum_lim : Tendsto (fun j ↦ ‖(F (φ (ψ j)) (wSeq (ψ j))).1‖ +
      ‖(F (φ (ψ j)) (wSeq (ψ j))).2‖) atTop (𝓝 (‖(H w₀).1‖ + ‖(H w₀).2‖)) :=
    ((continuous_fst.norm.add continuous_snd.norm).tendsto (H w₀)).comp hcomp_lim
  have hge_lim : δ_star ≤ ‖(H w₀).1‖ + ‖(H w₀).2‖ := by
    refine ge_of_tendsto hsum_lim ?_
    filter_upwards [Filter.eventually_ge_atTop K₀] with j hj
    obtain ⟨hw, hge⟩ := hwGe (ψ j) (hj.trans (hψ.id_le j))
    simpa [F, bcfZeroExtend_of_mem _ hw] using hge
  exact ⟨⟨w₀, hK_sub hw₀K⟩, hw₀K.2, hge_lim⟩

/-! ### Suárez's Topological Stable Rank Theorem -/

/-- Quantitative norm approximation of any pair `(f, g) ∈ H^\infty_b(B(0, 1))^2` by an invertible
pair in `H^\infty_b(B(0, 1))`. -/
theorem exists_isInvertiblePair_norm_sub_lt_suarez
    (f g : HInftyBanachAlg (ball (0 : ℂ) 1)) {ε : ℝ} (hε : 0 < ε) :
    ∃ f' g' : HInftyBanachAlg (ball (0 : ℂ) 1),
      IsInvertiblePair f' g' ∧ ‖f' - f‖ < ε ∧ ‖g' - g‖ < ε := by
  let M : ℝ := max (max ‖f‖ ‖g‖) 1
  have hM_ge1 : 1 ≤ M := le_max_right _ _
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one hM_ge1
  let f₀ : HInftyBanachAlg (ball (0 : ℂ) 1) := ((M⁻¹ : ℝ) : ℂ) • f
  let g₀ : HInftyBanachAlg (ball (0 : ℂ) 1) := ((M⁻¹ : ℝ) : ℂ) • g
  have hf₀_norm : ‖f₀‖ ≤ 1 := by
    dsimp only [f₀]
    rw [norm_smul, Complex.norm_of_nonneg (inv_nonneg.mpr hM_pos.le)]
    exact (mul_le_mul_of_nonneg_left ((le_max_left ‖f‖ ‖g‖).trans (le_max_left _ 1))
      (inv_nonneg.mpr hM_pos.le)).trans_eq (inv_mul_cancel₀ hM_pos.ne')
  have hg₀_norm : ‖g₀‖ ≤ 1 := by
    dsimp only [g₀]
    rw [norm_smul, Complex.norm_of_nonneg (inv_nonneg.mpr hM_pos.le)]
    exact (mul_le_mul_of_nonneg_left ((le_max_right ‖f‖ ‖g‖).trans (le_max_left _ 1))
      (inv_nonneg.mpr hM_pos.le)).trans_eq (inv_mul_cancel₀ hM_pos.ne')
  let η : ℝ := min (ε / M) 1
  have hη0 : 0 < η := lt_min (div_pos hε hM_pos) zero_lt_one
  have hη1 : η ≤ 1 := min_le_right _ _
  obtain ⟨f₁, g₁, δ_star, hf₁_sub, hg₁_sub, hsup⟩ :=
    exists_hasPairSupLowerBound_approx hf₀_norm hg₀_norm hη0 hη1
  obtain ⟨f₂, g₂, hinv₂, hf₂_sub, hg₂_sub⟩ :=
    exists_isInvertiblePair_of_hasPairSupLowerBound hsup (half_pos hη0)
  have hf₂₀ : ‖f₂ - f₀‖ < η := by
    have htri := norm_add_le (f₂ - f₁) (f₁ - f₀)
    rw [sub_add_sub_cancel] at htri; linarith
  have hg₂₀ : ‖g₂ - g₀‖ < η := by
    have htri := norm_add_le (g₂ - g₁) (g₁ - g₀)
    rw [sub_add_sub_cancel] at htri; linarith
  let f' : HInftyBanachAlg (ball (0 : ℂ) 1) := (M : ℂ) • f₂
  let g' : HInftyBanachAlg (ball (0 : ℂ) 1) := (M : ℂ) • g₂
  have hinv' : IsInvertiblePair f' g' := by
    rw [Ring.isInvertiblePair_iff] at hinv₂ ⊢
    obtain ⟨u, v, huv⟩ := hinv₂
    refine ⟨((M⁻¹ : ℝ) : ℂ) • u, ((M⁻¹ : ℝ) : ℂ) • v, ?_⟩
    dsimp only [f', g']
    rw [smul_mul_smul_comm, smul_mul_smul_comm, ← Complex.ofReal_mul,
      mul_inv_cancel₀ hM_pos.ne', Complex.ofReal_one, one_smul, one_smul]
    exact huv
  have hf_eq : f' - f = (M : ℂ) • (f₂ - f₀) := by
    dsimp only [f', f₀]
    rw [smul_sub, smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hM_pos.ne',
      Complex.ofReal_one, one_smul]
  have hg_eq : g' - g = (M : ℂ) • (g₂ - g₀) := by
    dsimp only [g', g₀]
    rw [smul_sub, smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hM_pos.ne',
      Complex.ofReal_one, one_smul]
  refine ⟨f', g', hinv', ?_, ?_⟩
  · rw [hf_eq, norm_smul, Complex.norm_of_nonneg hM_pos.le]
    calc M * ‖f₂ - f₀‖ < M * η := mul_lt_mul_of_pos_left hf₂₀ hM_pos
      _ ≤ M * (ε / M) := mul_le_mul_of_nonneg_left (min_le_left _ _) hM_pos.le
      _ = ε := mul_div_cancel₀ ε hM_pos.ne'
  · rw [hg_eq, norm_smul, Complex.norm_of_nonneg hM_pos.le]
    calc M * ‖g₂ - g₀‖ < M * η := mul_lt_mul_of_pos_left hg₂₀ hM_pos
      _ ≤ M * (ε / M) := mul_le_mul_of_nonneg_left (min_le_left _ _) hM_pos.le
      _ = ε := mul_div_cancel₀ ε hM_pos.ne'

/-- Norm-density of invertible pairs in $H^\infty_b(B(0, 1)) \times H^\infty_b(B(0, 1))$. -/
theorem dense_isInvertiblePair_suarez :
    Dense {p : HInftyBanachAlg (ball (0 : ℂ) 1) × HInftyBanachAlg (ball (0 : ℂ) 1) |
      IsInvertiblePair p.1 p.2} := by
  rw [Metric.dense_iff]
  rintro ⟨f, g⟩ r hr
  obtain ⟨f', g', hinv, hf', hg'⟩ := exists_isInvertiblePair_norm_sub_lt_suarez f g hr
  refine ⟨(f', g'), ?_, hinv⟩
  rw [Metric.mem_ball, Prod.dist_eq, dist_eq_norm, dist_eq_norm]
  exact max_lt hf' hg'

/-- **Suárez's Topological Stable Rank Theorem (pure-proof under standard Lean axioms)**:
$\mathrm{tsr}(H^\infty_b(B(0, 1))) = 2$. -/
theorem suarez_topStableRank_ball_proof :
    HasTopStableRankTwo (HInftyBanachAlg (ball (0 : ℂ) 1)) :=
  Ring.hasTopStableRankTwo_iff.mpr
    ⟨not_dense_isUnit_hInftyBanachAlg_ball, dense_isInvertiblePair_suarez⟩

end Complex
