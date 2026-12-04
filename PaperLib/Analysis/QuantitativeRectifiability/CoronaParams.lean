/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.QuantitativeRectifiability.CoronaStep

/-!
# Layered Corona Decomposition, Constant Selection, and Flat/Bad Packing Bounds

This module builds the layered Corona decomposition for an `(n, C)`-ADR set `E ⊆ ℝ^{n+1}`
satisfying the off-set vector Riesz gradient square-function bound:

1. Acyclic 12-step selection of universal parameters (`CoronaParams`, `exists_coronaParams`)
   depending only on `(n, C)`.
2. Single-cube `FlatTree` construction (`buildCoronaFlatTree`), stopping-cube slab inheritance
   and classification (`Stop_ws`, `Stop_nf`, `Stop_2`), the Sawtooth `Stop_2` measure bound,
   and the Theorem 3 non-flat escape remainder bound (`≤ (1 / 8) * μ(Q)`).
3. Recursive layered decomposition `coronaLayer`, global cube uniqueness, tree-node disjointness,
   `IsCoronaLayerStep` on the interior root cube containing `0`, and uniform packing bounds for
   the scale-truncated bad measure `SB(N)` and flat measure `SF(N)`.
-/

open MeasureTheory Filter Topology Set Metric
open PaperLib.MeasureTheory (wideShellSet_mono
  slabJumpLowerBound slabJumpLowerBound_pos slabJumpUpperBound slabJumpUpperBound_nonneg
  slabHalfWidthBound slabHalfWidthBound_pos
  slab_constancy_and_monotonicity_of_wideShellEnergy
  slab_nonflat_drop_of_wideShellEnergy escape_to_flat_of_wideShellEnergy)
open scoped NNReal ENNReal RealInnerProductSpace

namespace MeasureTheory

@[expose] public section

variable {n : ℕ}

section CoronaParameters

/-- Universal constants for the David–Semmes / NTV layered Corona decomposition, depending only
on `(n, C)`. -/
structure CoronaParams (n : ℕ) (C : ℝ) where
  /-- Lower bound on the blow-up slab jump vector norm. -/
  L₀ : ℝ
  /-- Raw upper bound on the blow-up slab jump vector norm. -/
  U₀Raw : ℝ
  /-- Truncated upper bound `U₀Raw + 1` for the scale jump potential. -/
  U₀ : ℝ
  /-- Relative drop fraction `1 / 2880` for Theorem 2 non-flat stopping cubes. -/
  cDrop : ℝ
  /-- Absolute scale-jump drop threshold `(1 / 2) * cDrop * L₀`. -/
  c₀ : ℝ
  /-- First sawtooth `Stop_2` measure constant. -/
  C₁St : ℝ
  /-- Second sawtooth `Stop_2` Carleson energy constant. -/
  C₂St : ℝ
  /-- Maximum normal angle tolerance inside a flat Corona tree. -/
  α : ℝ
  /-- Sawtooth Carleson shell depth parameter. -/
  MShell : ℕ
  /-- Slab thickness constant for local flat-good cubes. -/
  εSlab : ℝ
  /-- Bilateral flatness threshold `εSlab / 20` defining flat-good cubes. -/
  ε₂ : ℝ
  /-- Tighter bilateral flatness threshold used in Theorem 3 escape. -/
  εFlat : ℝ
  /-- Escape remainder Hausdorff density constant. -/
  κ : ℝ
  /-- Maximum scale depth for Theorem 3 non-flat escape. -/
  KEsc : ℕ
  /-- Scale gap separating Theorem 2 drop balls from monotonicity steps. -/
  m₀ : ℕ
  /-- Measure ratio constant between a `Stop_nf` cube and its drop ball. -/
  CRatio : ℝ
  /-- Combined bounded-overlap packing factor for `Stop_nf` cubes. -/
  KOv : ℝ
  /-- Vector oscillation stopping threshold along a flat Corona tree. -/
  δV : ℝ
  /-- Local constancy error tolerance for Theorem 1 and Theorem 2. -/
  δErr : ℝ
  /-- Monotonicity upward error tolerance for Theorem 4. -/
  δMono : ℝ
  /-- Inner separation parameter for the scale jump potential. -/
  ρ₁ : ℝ
  /-- Finer separation parameter used in Theorem 1 and Theorem 2. -/
  ρ₂ : ℝ
  /-- Unified wide-shell outer scale parameter. -/
  LBig : ℕ
  /-- Unified wide-shell inner depth parameter. -/
  MBig : ℕ
  /-- Unified diameter-ratio requirement for compactness transfer. -/
  RMaxBig : ℝ
  /-- Unified wide-shell energy threshold separating good and bad cubes. -/
  ηSmall : ℝ
  /-- Initial dyadic scale of the layered Corona decomposition. -/
  kInit : ℕ
  hL₀_eq : L₀ = slabJumpLowerBound n ((4 : ℝ) ^ n * ((5 : ℝ) ^ (n + 1) * (2 : ℝ) ^ n * C))
  hU₀_raw_eq : U₀Raw =
    slabJumpUpperBound n ((4 : ℝ) ^ n * ((5 : ℝ) ^ (n + 1) * (2 : ℝ) ^ n * C)) 20 50 1
  hU₀_eq : U₀ = U₀Raw + 1
  hc_drop_eq : cDrop = 1 / 2880
  hc₀_eq : c₀ = (1 / 2 : ℝ) * cDrop * L₀
  hL₀_pos : 0 < L₀
  hU₀_raw_nn : 0 ≤ U₀Raw
  hU₀_ge : 1 ≤ U₀
  hc₀_pos : 0 < c₀
  hC₁_st_pos : 0 < C₁St
  hC₂_st_pos : 0 < C₂St
  hα_pos : 0 < α
  hα_sqrt : 1004 * α * Real.sqrt (2 * (n : ℝ)) ≤ 1 / 4
  hα_31100 : 31100 * α ≤ 1
  hα_C₁ : C₁St * α ^ 2 ≤ 1 / 32
  hM_shell : tenScale MShell ≤ α
  hε_slab_pos : 0 < εSlab
  hε_slab_α : 2000 * εSlab ≤ α
  hε_slab_bound : εSlab ≤ min (1 / 100)
    (slabHalfWidthBound n ((4 : ℝ) ^ n * ((5 : ℝ) ^ (n + 1) * (2 : ℝ) ^ n * C)) 20 50 1 / 10)
  hε₂_eq : ε₂ = εSlab / 20
  hε₂_pos : 0 < ε₂
  hε_flat_pos : 0 < εFlat
  hε_flat_slab : εFlat ≤ εSlab / 24
  hε_flat_ε₂ : εFlat ≤ ε₂ / 120
  hκ_eq : κ = (1 / 8 : ℝ) * C⁻¹ * (1 / 3 : ℝ) ^ n
  hK_esc_ge : 1 ≤ KEsc
  hm₀_ge : KEsc + 1 ≤ m₀
  hm₀_scale : 20 * tenScale m₀ ≤ ε₂
  hC_ratio_eq : CRatio = C ^ 2 * (12 / ε₂) ^ n
  hK_ov_eq : KOv = (2 / c₀) * CRatio * (2 * (m₀ : ℝ) * (33 : ℝ) ^ (n + 1))
  hK_ov_pos : 0 < KOv
  hδ_V_pos : 0 < δV
  hδ_V_α : 8 * δV / L₀ ≤ α / 8
  hδ_V_ov : KOv * (2 * δV) ≤ 1 / 200
  hδ_V_c₀ : 8 * δV ≤ c₀ / 8
  hδ_V_le : δV ≤ 1 / 8
  hδ_err_pos : 0 < δErr
  hδ_err_V : 2 * δErr ≤ δV / 2
  hδ_err_C₁ : C₁St * (δErr / δV) ^ 2 ≤ 1 / 32
  hδ_err_α : 2 * δErr + 8 * δErr / L₀ ≤ α / 8
  hδ_err_L₀ : 2 * δErr ≤ L₀
  hδ_err_ov : KOv * (5 * δErr) ≤ 1 / 200
  hδ_err_c₀ : 10 * δErr ≤ c₀ / 8
  hδ_err_one : 3 * δErr ≤ 1
  hδ_mono_pos : 0 < δMono
  hδ_mono_ov : KOv * δMono ≤ 1 / 100
  hδ_mono_c₀ : 2 * δMono ≤ c₀ / 8
  hρ₁_pos : 0 < ρ₁
  hρ₁_le : ρ₁ ≤ 1 / 2
  hρ₂_pos : 0 < ρ₂
  hρ₂_α : ρ₂ ≤ α
  hρ₂_100 : ρ₂ ≤ 1 / 100
  hρ₂_ρ₁ : ρ₂ ≤ ρ₁ * (19 / 20 : ℝ) * tenScale m₀
  hR_max_pos : 0 < RMaxBig
  hη_pos : 0 < ηSmall
  hk_init_ge : 1 ≤ kInit
  hk_init_diam : RMaxBig * ((20 / 19 : ℝ) * tenScale kInit) ≤ 2
  hk_init_20 : 20 * tenScale kInit ≤ 1 / 2
  hstop2 :
    ∀ {E K : Set (EuclideanSpace ℝ (Fin (n + 1)))}
      {H : NetHierarchy K} {k₀ : ℕ} {x₀ ν₀ : EuclideanSpace ℝ (Fin (n + 1))},
      IsADRegularSetWith n C E → K = E ∩ Metric.closedBall 0 4 →
      ENNReal.ofReal 2 ≤ Metric.ediam E →
      ∀ (T : FlatTree (E := E) H k₀ x₀ ν₀ ε₂ α), ‖x₀‖ ≤ 3 →
      (∀ k q, T.mem k q →
        ∃ ν_q : EuclideanSpace ℝ (Fin (n + 1)), ‖ν_q‖ = 1 ∧ ‖ν_q - ν₀‖ ≤ α ∧
          (∀ y ∈ E ∩ Metric.closedBall q (81 * tenScale k),
            |⟪y - q, ν_q⟫| ≤ 10 * εSlab * tenScale k) ∧
          (∀ w ∈ Metric.closedBall q (79 * tenScale k),
            (10 * εSlab + α) * tenScale k ≤ ⟪w - q, ν_q⟫ →
            ‖rieszDiff n (μH[n].restrict E) w (q + (50 * tenScale k) • ν_q)‖ ≤ δErr) ∧
          (∀ w ∈ Metric.closedBall q (79 * tenScale k),
            ⟪w - q, ν_q⟫ ≤ -((10 * εSlab + α) * tenScale k) →
            ‖rieszDiff n (μH[n].restrict E) w (q + (-(50 * tenScale k)) • ν_q)‖ ≤ δErr) ∧
          ‖rieszDiff n (μH[n].restrict E) (q + (50 * tenScale k) • ν₀)
            (x₀ + (50 * tenScale k₀) • ν₀)‖ ≤ δV ∧
          ‖rieszDiff n (μH[n].restrict E) (q + (-(50 * tenScale k)) • ν₀)
            (x₀ + (-(50 * tenScale k₀)) • ν₀)‖ ≤ δV) →
      ∀ (S_bad : ℕ → EuclideanSpace ℝ (Fin (n + 1)) → Prop),
      (∀ k q, S_bad k q → T.IsStop k q) →
      (∀ k q, S_bad k q →
        ∃ ν_q : EuclideanSpace ℝ (Fin (n + 1)), ‖ν_q‖ = 1 ∧ ‖ν_q - ν₀‖ ≤ α ∧
          (∀ w ∈ Metric.closedBall q (79 * tenScale k),
            (10 * εSlab + α) * tenScale k ≤ ⟪w - q, ν_q⟫ →
            ‖rieszDiff n (μH[n].restrict E) w (q + (50 * tenScale k) • ν_q)‖ ≤ δErr) ∧
          (∀ w ∈ Metric.closedBall q (79 * tenScale k),
            ⟪w - q, ν_q⟫ ≤ -((10 * εSlab + α) * tenScale k) →
            ‖rieszDiff n (μH[n].restrict E) w (q + (-(50 * tenScale k)) • ν_q)‖ ≤ δErr) ∧
          (δV < ‖rieszDiff n (μH[n].restrict E) (q + (50 * tenScale k) • ν₀)
              (x₀ + (50 * tenScale k₀) • ν₀)‖ ∨
            δV < ‖rieszDiff n (μH[n].restrict E) (q + (-(50 * tenScale k)) • ν₀)
              (x₀ + (-(50 * tenScale k₀)) • ν₀)‖)) →
      (∫⁻ w in treeCarlesonSet H E T.mem MShell,
        ENNReal.ofReal (Metric.infDist w E *
          ‖rieszFieldGrad n (μH[n].restrict E) w‖ ^ 2) ∂volume < ⊤) →
      μH[n] (⋃ (k : ℕ) (q : EuclideanSpace ℝ (Fin (n + 1))) (_ : S_bad k q), H.cube k q) ≤
        ENNReal.ofReal (C₁St * (α ^ 2 + (δErr / δV) ^ 2)) * μH[n] (H.cube k₀ x₀) +
        ENNReal.ofReal (C₂St / δV ^ 2) *
          ∫⁻ w in treeCarlesonSet H E T.mem MShell,
            ENNReal.ofReal (Metric.infDist w E *
              ‖rieszFieldGrad n (μH[n].restrict E) w‖ ^ 2) ∂volume
  hthm1 :
    ∀ ⦃E : Set (EuclideanSpace ℝ (Fin (n + 1)))⦄, IsADRegularSetWith n C E →
      ∀ ⦃x₀ : EuclideanSpace ℝ (Fin (n + 1))⦄, x₀ ∈ E →
      ∀ ⦃r : ℝ⦄, 0 < r → ENNReal.ofReal (RMaxBig * r) ≤ Metric.ediam E →
      (∫⁻ z in wideShellSet E x₀ r LBig MBig,
        ENNReal.ofReal (Metric.infDist z E *
          ‖rieszFieldGrad n (μH[n].restrict E) z‖ ^ 2) ∂volume < ⊤) →
      wideShellEnergy n E x₀ r LBig MBig ≤ ηSmall →
      ∀ ⦃ν : EuclideanSpace ℝ (Fin (n + 1))⦄, ‖ν‖ = 1 →
        (∀ y ∈ E ∩ Metric.closedBall x₀ (81 * r), |⟪y - x₀, ν⟫| ≤ 10 * εSlab * r) →
        let μ := μH[n].restrict E
        let z_pos : EuclideanSpace ℝ (Fin (n + 1)) := x₀ + (50 * r) • ν
        let z_neg : EuclideanSpace ℝ (Fin (n + 1)) := x₀ + (-(50 * r)) • ν
        let w : EuclideanSpace ℝ (Fin (n + 1)) := rieszDiff n μ z_pos z_neg
        (∀ x ∈ Metric.closedBall x₀ (79 * r),
          (10 * εSlab + ρ₂) * r ≤ ⟪x - x₀, ν⟫ → ‖rieszDiff n μ x z_pos‖ ≤ δErr) ∧
        (∀ x ∈ Metric.closedBall x₀ (79 * r),
          ⟪x - x₀, ν⟫ ≤ -((10 * εSlab + ρ₂) * r) → ‖rieszDiff n μ x z_neg‖ ≤ δErr) ∧
        L₀ - δErr ≤ ⟪w, ν⟫ ∧
        ‖w‖ ≤ U₀Raw + δErr ∧
        ‖‖w‖⁻¹ • w - ν‖ ≤ (4 / 5) * εSlab + δErr ∧
        (∀ p₁ ∈ Metric.closedBall x₀ (19 * r), ρ₂ * r ≤ Metric.infDist p₁ E →
          ∀ p₂ ∈ Metric.closedBall x₀ (19 * r), ρ₂ * r ≤ Metric.infDist p₂ E →
            ‖rieszDiff n μ p₁ p₂‖ ≤ ‖w‖ + δErr)
  hthm2 :
    ∀ ⦃E : Set (EuclideanSpace ℝ (Fin (n + 1)))⦄, IsADRegularSetWith n C E →
      ∀ ⦃x₀ : EuclideanSpace ℝ (Fin (n + 1))⦄, x₀ ∈ E →
      ∀ ⦃r : ℝ⦄, 0 < r →
      ENNReal.ofReal (RMaxBig * ((20 / 19 : ℝ) * r)) ≤ Metric.ediam E →
      (∫⁻ z in wideShellSet E x₀ r LBig MBig,
        ENNReal.ofReal (Metric.infDist z E *
          ‖rieszFieldGrad n (μH[n].restrict E) z‖ ^ 2) ∂volume < ⊤) →
      wideShellEnergy n E x₀ r LBig MBig ≤ ηSmall →
      ∀ ⦃ν : EuclideanSpace ℝ (Fin (n + 1))⦄, ‖ν‖ = 1 →
        (∀ y ∈ E ∩ Metric.closedBall x₀ (81 * ((20 / 19 : ℝ) * r)),
          |⟪y - x₀, ν⟫| ≤ 10 * εSlab * ((20 / 19 : ℝ) * r)) →
        ¬ IsBilateralFlatWith E x₀ (10 * r) ε₂ →
        let s := (20 / 19 : ℝ) * r
        ∃ x_bad ∈ E ∩ Metric.closedBall x₀ (13 * s),
          ∀ p₁ ∈ Metric.closedBall x_bad ((ε₂ / 3) * s), ρ₂ * s ≤ Metric.infDist p₁ E →
          ∀ p₂ ∈ Metric.closedBall x_bad ((ε₂ / 3) * s), ρ₂ * s ≤ Metric.infDist p₂ E →
            ‖rieszDiff n (μH[n].restrict E) p₁ p₂‖ ≤
              (1 - cDrop) *
                ‖rieszDiff n (μH[n].restrict E) (x₀ + (50 * s) • ν) (x₀ + (-(50 * s)) • ν)‖ +
                δErr
  hescape :
    ∀ ⦃E : Set (EuclideanSpace ℝ (Fin (n + 1)))⦄, IsADRegularSetWith n C E →
      ∀ ⦃x₀ : EuclideanSpace ℝ (Fin (n + 1))⦄, x₀ ∈ E →
      ∀ ⦃r : ℝ⦄, 0 < r → ENNReal.ofReal (RMaxBig * r) ≤ Metric.ediam E →
      (∫⁻ z in wideShellSet E x₀ r LBig MBig,
        ENNReal.ofReal (Metric.infDist z E *
          ‖rieszFieldGrad n (μH[n].restrict E) z‖ ^ 2) ∂volume < ⊤) →
      wideShellEnergy n E x₀ r LBig MBig ≤ ηSmall →
      (μH[n].restrict E)
        {z ∈ E ∩ Metric.closedBall x₀ (2 * r) |
          ∀ m ∈ Finset.Icc 1 KEsc,
            ¬ IsBilateralFlatWith E z (12 * tenScale m * r) εFlat} ≤
        ENNReal.ofReal (κ * r ^ n)
  hmono :
    ∀ ⦃E : Set (EuclideanSpace ℝ (Fin (n + 1)))⦄, IsADRegularSetWith n C E →
      ∀ ⦃x₀ : EuclideanSpace ℝ (Fin (n + 1))⦄, x₀ ∈ E →
      ∀ ⦃r : ℝ⦄, 0 < r → ENNReal.ofReal (RMaxBig * r) ≤ Metric.ediam E →
      (∫⁻ z in wideShellSet E x₀ r LBig MBig,
        ENNReal.ofReal (Metric.infDist z E *
          ‖rieszFieldGrad n (μH[n].restrict E) z‖ ^ 2) ∂volume < ⊤) →
      wideShellEnergy n E x₀ r LBig MBig ≤ ηSmall →
      ∀ ⦃z : EuclideanSpace ℝ (Fin (n + 1))⦄, z ∈ E ∩ Metric.closedBall x₀ (2 * r) →
      ∀ m ∈ Finset.Icc 1 m₀,
      ∀ ⦃p₁ p₂ : EuclideanSpace ℝ (Fin (n + 1))⦄,
        p₁ ∈ Metric.closedBall z (2 * tenScale m * r) →
        ρ₁ * tenScale m * r ≤ Metric.infDist p₁ E →
        p₂ ∈ Metric.closedBall z (2 * tenScale m * r) →
        ρ₁ * tenScale m * r ≤ Metric.infDist p₂ E →
        ∃ x₁ ∈ Metric.closedBall z (2 * r), ρ₁ * r ≤ Metric.infDist x₁ E ∧
        ∃ x₂ ∈ Metric.closedBall z (2 * r), ρ₁ * r ≤ Metric.infDist x₂ E ∧
          ‖rieszDiff n (μH[n].restrict E) p₁ p₂‖ ≤
            ‖rieszDiff n (μH[n].restrict E) x₁ x₂‖ + δMono

@[simp] lemma CoronaParams.c_drop_val {C : ℝ} (P : CoronaParams n C) :
    P.cDrop = 1 / 2880 := P.hc_drop_eq

/-- Acyclic 12-step existence of universal Corona parameters for any `n ≥ 1` and `C > 0`. -/
theorem exists_coronaParams (hn : 1 ≤ n) {C : ℝ} (hC : 0 < C) :
    Nonempty (CoronaParams n C) := by
  set C_adr : ℝ := (4 : ℝ) ^ n * ((5 : ℝ) ^ (n + 1) * (2 : ℝ) ^ n * C)
  have hC_adr : 0 < C_adr := by dsimp only [C_adr]; positivity
  set L₀ : ℝ := slabJumpLowerBound n C_adr
  have hL₀_pos : 0 < L₀ := slabJumpLowerBound_pos hC_adr
  set U₀_raw : ℝ := slabJumpUpperBound n C_adr 20 50 1
  have hU₀_raw_nn : 0 ≤ U₀_raw :=
    slabJumpUpperBound_nonneg hC_adr (by norm_num) (by norm_num) zero_le_one
  set U₀ : ℝ := U₀_raw + 1
  set c_drop : ℝ := 1 / 2880
  set c₀ : ℝ := (1 / 2 : ℝ) * c_drop * L₀
  have hc₀_pos : 0 < c₀ := by dsimp only [c₀, c_drop]; positivity
  obtain ⟨C₁_st, C₂_st, hC₁_st_pos, hC₂_st_pos, hstop2_raw⟩ :=
    PaperLib.MeasureTheory.flatTree_stop2_measure_le n hn hC
  set α : ℝ := min (1 / 31100 : ℝ)
    (min (1 / (4016 * Real.sqrt (2 * (n : ℝ)) + 1)) (1 / (Real.sqrt (32 * C₁_st) + 1)))
  have hα_pos : 0 < α := lt_min (by norm_num) (lt_min (by positivity) (by positivity))
  have hα_31100 : 31100 * α ≤ 1 := by
    have h1 : α ≤ 1 / 31100 := min_le_left _ _
    linarith
  have hα_sqrt : 1004 * α * Real.sqrt (2 * (n : ℝ)) ≤ 1 / 4 := by
    have h1 : α ≤ 1 / (4016 * Real.sqrt (2 * (n : ℝ)) + 1) :=
      (min_le_right _ _).trans (min_le_left _ _)
    have hden : 0 < 4016 * Real.sqrt (2 * (n : ℝ)) + 1 := by positivity
    have h2 : α * (4016 * Real.sqrt (2 * (n : ℝ)) + 1) ≤ 1 := (le_div_iff₀ hden).mp h1
    nlinarith
  have hα_C₁ : C₁_st * α ^ 2 ≤ 1 / 32 := by
    have h1 : α ≤ 1 / (Real.sqrt (32 * C₁_st) + 1) :=
      (min_le_right _ _).trans (min_le_right _ _)
    have hsq : Real.sqrt (32 * C₁_st) < Real.sqrt (32 * C₁_st) + 1 := by linarith
    have hpos_rt : 0 < Real.sqrt (32 * C₁_st) := Real.sqrt_pos.mpr (by positivity)
    have h2 : α ≤ 1 / Real.sqrt (32 * C₁_st) :=
      h1.trans (one_div_le_one_div_of_le hpos_rt hsq.le)
    have h3 : α ^ 2 ≤ (1 / Real.sqrt (32 * C₁_st)) ^ 2 := pow_le_pow_left₀ hα_pos.le h2 2
    rw [div_pow, one_pow, Real.sq_sqrt (by positivity)] at h3
    have h4 : C₁_st * α ^ 2 ≤ C₁_st * (1 / (32 * C₁_st)) :=
      mul_le_mul_of_nonneg_left h3 hC₁_st_pos.le
    calc C₁_st * α ^ 2 ≤ C₁_st * (1 / (32 * C₁_st)) := h4
      _ = 1 / 32 := by field_simp [hC₁_st_pos.ne']
  obtain ⟨M_shell, hM_shell⟩ := exists_dyadicScale_le hα_pos
  set ε_slab : ℝ := min (α / 2000) (min (1 / 100) (slabHalfWidthBound n C_adr 20 50 1 / 10))
  have hε_slab_pos : 0 < ε_slab :=
    lt_min (by positivity)
      (lt_min (by norm_num)
        (div_pos (slabHalfWidthBound_pos hC_adr (by norm_num) (by norm_num) one_pos)
          (by norm_num)))
  have hε_slab_α : 2000 * ε_slab ≤ α := by
    linarith [min_le_left (α / 2000)
      (min (1 / 100) (slabHalfWidthBound n C_adr 20 50 1 / 10))]
  have hε_slab_bound : ε_slab ≤ min (1 / 100) (slabHalfWidthBound n C_adr 20 50 1 / 10) :=
    min_le_right _ _
  have hε_slab_100 : ε_slab ≤ 1 / 100 := hε_slab_bound.trans (min_le_left _ _)
  set ε₂ : ℝ := ε_slab / 20
  have hε₂_pos : 0 < ε₂ := by positivity
  have hε₂_le : ε₂ ≤ 1 := by dsimp only [ε₂]; linarith
  set ε_flat : ℝ := min (ε_slab / 24) (ε₂ / 120)
  have hε_flat_pos : 0 < ε_flat := lt_min (by positivity) (by positivity)
  have hε_flat_le : ε_flat ≤ 1 := (min_le_left _ _).trans (by linarith)
  set κ : ℝ := (1 / 8 : ℝ) * C⁻¹ * (1 / 3 : ℝ) ^ n
  have hκ_pos : 0 < κ := by positivity
  obtain ⟨K_esc, L₃, M₃, R_max₃, η₃, hK_esc_ge, hR₃_pos, hη₃_pos, hesc_raw⟩ :=
    escape_to_flat_of_wideShellEnergy hn hC hε_flat_pos hε_flat_le hκ_pos 1
  obtain ⟨m₁, hm₁⟩ := exists_dyadicScale_le (show 0 < ε₂ / 20 by positivity)
  set m₀ : ℕ := max (K_esc + 1) m₁
  have hm₀_ge : K_esc + 1 ≤ m₀ := le_max_left _ _
  have hm₀_scale : 20 * tenScale m₀ ≤ ε₂ := by
    have h1 : tenScale m₀ ≤ tenScale m₁ := dyadicScale_antitone (le_max_right _ _)
    linarith
  have hm₀_pos : 0 < (m₀ : ℝ) := Nat.cast_pos.mpr (by omega)
  set C_ratio : ℝ := C ^ 2 * (12 / ε₂) ^ n
  have hC_ratio_pos : 0 < C_ratio := by positivity
  set K_ov : ℝ := (2 / c₀) * C_ratio * (2 * (m₀ : ℝ) * (33 : ℝ) ^ (n + 1))
  have hK_ov_pos : 0 < K_ov := by positivity
  set δ_V : ℝ := min (α * L₀ / 64) (min (1 / (400 * K_ov)) (min (c₀ / 64) (1 / 8 : ℝ)))
  have hδ_V_pos : 0 < δ_V :=
    lt_min (by positivity) (lt_min (by positivity) (lt_min (by positivity) (by norm_num)))
  have hδ_V_α : 8 * δ_V / L₀ ≤ α / 8 := by
    have h1 : δ_V ≤ α * L₀ / 64 := min_le_left _ _
    rw [div_le_iff₀ hL₀_pos]; linarith
  have hδ_V_ov : K_ov * (2 * δ_V) ≤ 1 / 200 := by
    have h1 : δ_V ≤ 1 / (400 * K_ov) := (min_le_right _ _).trans (min_le_left _ _)
    have h2 : K_ov * (2 * δ_V) ≤ K_ov * (2 * (1 / (400 * K_ov))) :=
      mul_le_mul_of_nonneg_left (by linarith) hK_ov_pos.le
    calc K_ov * (2 * δ_V) ≤ K_ov * (2 * (1 / (400 * K_ov))) := h2
      _ = 1 / 200 := by field_simp [hK_ov_pos.ne']; ring
  have hδ_V_c₀ : 8 * δ_V ≤ c₀ / 8 := by
    have h1 : δ_V ≤ c₀ / 64 := ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_left _ _)
    linarith
  have hδ_V_le : δ_V ≤ 1 / 8 :=
    ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)
  set δ_err : ℝ := min (δ_V / 4)
    (min (δ_V / (Real.sqrt (32 * C₁_st) + 1))
      (min (α / (16 * (1 + 4 / L₀)))
        (min (L₀ / 2) (min (1 / (1000 * K_ov)) (min (c₀ / 80) (1 / 3 : ℝ))))))
  have hδ_err_pos : 0 < δ_err := lt_min (by positivity) (lt_min (by positivity)
    (lt_min (by positivity) (lt_min (by positivity) (lt_min (by positivity)
      (lt_min (by positivity) (by norm_num))))))
  have hδ_err_V : 2 * δ_err ≤ δ_V / 2 := by
    have h1 : δ_err ≤ δ_V / 4 := min_le_left _ _
    linarith
  have hδ_err_C₁ : C₁_st * (δ_err / δ_V) ^ 2 ≤ 1 / 32 := by
    have h1 : δ_err ≤ δ_V / (Real.sqrt (32 * C₁_st) + 1) :=
      (min_le_right _ _).trans (min_le_left _ _)
    have hpos_rt : 0 < Real.sqrt (32 * C₁_st) := Real.sqrt_pos.mpr (by positivity)
    have h2 : δ_err / δ_V ≤ 1 / Real.sqrt (32 * C₁_st) := by
      rw [div_le_iff₀ hδ_V_pos]
      calc δ_err ≤ δ_V / (Real.sqrt (32 * C₁_st) + 1) := h1
        _ ≤ δ_V / Real.sqrt (32 * C₁_st) :=
            div_le_div_of_nonneg_left hδ_V_pos.le hpos_rt (by linarith)
        _ = 1 / Real.sqrt (32 * C₁_st) * δ_V := by ring
    have h3 : (δ_err / δ_V) ^ 2 ≤ 1 / (32 * C₁_st) := by
      calc (δ_err / δ_V) ^ 2 ≤ (1 / Real.sqrt (32 * C₁_st)) ^ 2 :=
            pow_le_pow_left₀ (by positivity) h2 2
        _ = 1 / (32 * C₁_st) := by rw [div_pow, one_pow, Real.sq_sqrt (by positivity)]
    calc C₁_st * (δ_err / δ_V) ^ 2 ≤ C₁_st * (1 / (32 * C₁_st)) :=
          mul_le_mul_of_nonneg_left h3 hC₁_st_pos.le
      _ = 1 / 32 := by field_simp [hC₁_st_pos.ne']
  have hδ_err_α : 2 * δ_err + 8 * δ_err / L₀ ≤ α / 8 := by
    have h1 : δ_err ≤ α / (16 * (1 + 4 / L₀)) :=
      ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_left _ _)
    have hfac : 0 < 1 + 4 / L₀ := by positivity
    have h2 : δ_err * (16 * (1 + 4 / L₀)) ≤ α := (le_div_iff₀ (by positivity)).mp h1
    have heq : 2 * δ_err + 8 * δ_err / L₀ = δ_err * (16 * (1 + 4 / L₀)) / 8 := by ring
    linarith
  have hδ_err_L₀ : 2 * δ_err ≤ L₀ := by
    have h1 : δ_err ≤ L₀ / 2 :=
      (((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)).trans
        (min_le_left _ _)
    linarith
  have hδ_err_ov : K_ov * (5 * δ_err) ≤ 1 / 200 := by
    have h1 : δ_err ≤ 1 / (1000 * K_ov) :=
      ((((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)).trans
        (min_le_right _ _)).trans (min_le_left _ _)
    calc K_ov * (5 * δ_err) ≤ K_ov * (5 * (1 / (1000 * K_ov))) :=
          mul_le_mul_of_nonneg_left (by linarith) hK_ov_pos.le
      _ = 1 / 200 := by field_simp [hK_ov_pos.ne']; ring
  have hδ_err_c₀ : 10 * δ_err ≤ c₀ / 8 := by
    have h1 : δ_err ≤ c₀ / 80 :=
      (((((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)).trans
        (min_le_right _ _)).trans (min_le_right _ _)).trans (min_le_left _ _)
    linarith
  have hδ_err_one : 3 * δ_err ≤ 1 := by
    have h1 : δ_err ≤ 1 / 3 :=
      (((((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)).trans
        (min_le_right _ _)).trans (min_le_right _ _)).trans (min_le_right _ _)
    linarith
  set δ_mono : ℝ := min (1 / (100 * K_ov)) (c₀ / 16)
  have hδ_mono_pos : 0 < δ_mono := lt_min (by positivity) (by positivity)
  have hδ_mono_ov : K_ov * δ_mono ≤ 1 / 100 := by
    have h1 : δ_mono ≤ 1 / (100 * K_ov) := min_le_left _ _
    calc K_ov * δ_mono ≤ K_ov * (1 / (100 * K_ov)) :=
          mul_le_mul_of_nonneg_left h1 hK_ov_pos.le
      _ = 1 / 100 := by field_simp [hK_ov_pos.ne']
  have hδ_mono_c₀ : 2 * δ_mono ≤ c₀ / 8 := by linarith [min_le_right (1 / (100 * K_ov)) (c₀ / 16)]
  obtain ⟨ρ₁, L₄, M₄, R_max₄, η₄, hρ₁_pos, hρ₁_le, hR₄_pos, hη₄_pos, hmono_raw⟩ :=
    universal_scaleJump_mono_of_wideShellEnergy hn hC hδ_mono_pos m₀
  set ρ₂ : ℝ := min (ρ₁ * (19 / 20 : ℝ) * tenScale m₀) (min α (1 / 100 : ℝ))
  have hρ₂_pos : 0 < ρ₂ :=
    lt_min (by have := tenScale_pos m₀; positivity) (lt_min hα_pos (by norm_num))
  obtain ⟨L₁, M₁, R_max₁, η₁, hR₁_pos, hη₁_pos, hthm1_raw⟩ :=
    slab_constancy_and_monotonicity_of_wideShellEnergy hn hC hε_slab_pos hε_slab_bound
      hδ_err_pos hρ₂_pos
  obtain ⟨L₂, M₂, R_max₂, η₂, hR₂_pos, hη₂_pos, hthm2_raw⟩ :=
    slab_nonflat_drop_of_wideShellEnergy hn hC hε_slab_pos hε_slab_bound
      hε₂_pos hε₂_le hδ_err_pos hρ₂_pos
  set L_big : ℕ := max (max L₁ L₂) (max L₃ L₄) + 1
  set M_big : ℕ := max (max M₁ M₂) (max M₃ M₄)
  set R_max_big : ℝ := max (max R_max₁ R_max₂) (max R_max₃ R_max₄)
  set η_small : ℝ := min (min η₁ η₂) (min η₃ η₄)
  have hR_max_pos : 0 < R_max_big :=
    lt_of_lt_of_le hR₁_pos ((le_max_left _ _).trans (le_max_left _ _))
  have hη_pos : 0 < η_small := lt_min (lt_min hη₁_pos hη₂_pos) (lt_min hη₃_pos hη₄_pos)
  obtain ⟨k_a, hk_a⟩ := exists_dyadicScale_le
    (show 0 < min (19 / (10 * R_max_big)) (1 / 40 : ℝ) by positivity)
  set k_init : ℕ := max 1 k_a
  have hk_init_le : tenScale k_init ≤ min (19 / (10 * R_max_big)) (1 / 40 : ℝ) :=
    (dyadicScale_antitone (le_max_right _ _)).trans hk_a
  have hk_init_diam : R_max_big * ((20 / 19 : ℝ) * tenScale k_init) ≤ 2 := by
    have h1 : tenScale k_init ≤ 19 / (10 * R_max_big) := hk_init_le.trans (min_le_left _ _)
    calc R_max_big * ((20 / 19 : ℝ) * tenScale k_init)
        ≤ R_max_big * ((20 / 19 : ℝ) * (19 / (10 * R_max_big))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 (by norm_num)) hR_max_pos.le
      _ = 2 := by field_simp [hR_max_pos.ne']; ring
  have hk_init_20 : 20 * tenScale k_init ≤ 1 / 2 := by
    linarith [hk_init_le.trans (min_le_right _ _)]
  have hc_drop_match : (1 / 2 : ℝ) * min 1 ((ε₂ / 3) / (24 * ε_slab)) = c_drop := by
    have hrat : (ε₂ / 3) / (24 * ε_slab) = 1 / 1440 := by
      dsimp only [ε₂]; field_simp [hε_slab_pos.ne']; ring
    rw [hrat, min_eq_right (by norm_num)]; norm_num [c_drop]
  refine ⟨⟨L₀, U₀_raw, U₀, c_drop, c₀, C₁_st, C₂_st, α, M_shell, ε_slab, ε₂, ε_flat, κ, K_esc, m₀,
    C_ratio, K_ov, δ_V, δ_err, δ_mono, ρ₁, ρ₂, L_big, M_big, R_max_big, η_small, k_init,
    rfl, rfl, rfl, rfl, rfl, hL₀_pos, hU₀_raw_nn, by linarith, hc₀_pos, hC₁_st_pos, hC₂_st_pos,
    hα_pos, hα_sqrt, hα_31100, hα_C₁, hM_shell, hε_slab_pos, hε_slab_α, hε_slab_bound, rfl,
    hε₂_pos, hε_flat_pos, min_le_left _ _, min_le_right _ _, rfl, hK_esc_ge, hm₀_ge, hm₀_scale,
    rfl, rfl, hK_ov_pos, hδ_V_pos, hδ_V_α, hδ_V_ov, hδ_V_c₀, hδ_V_le, hδ_err_pos, hδ_err_V,
    hδ_err_C₁, hδ_err_α, hδ_err_L₀, hδ_err_ov, hδ_err_c₀, hδ_err_one, hδ_mono_pos, hδ_mono_ov,
    hδ_mono_c₀, hρ₁_pos, hρ₁_le, hρ₂_pos, (min_le_right _ _).trans (min_le_left _ _),
    (min_le_right _ _).trans (min_le_right _ _), min_le_left _ _, hR_max_pos, hη_pos,
    le_max_left _ _, hk_init_diam, hk_init_20, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro E K H k₀ x₀ ν₀ hE hK hdiam T hx₀ hmem S_bad hS_stop hS_osc hfin
    have hK_cl : IsClosed K := hK ▸ hE.isClosed.inter Metric.isClosed_closedBall
    have hKE : K ⊆ E := fun y hy ↦ (hK ▸ hy).1
    have hsc_le1 : tenScale k₀ ≤ 1 := by
      simpa [dyadicScale_zero] using dyadicScale_antitone (Nat.zero_le k₀)
    have hK_ball : E ∩ Metric.ball x₀ ((1 / 3 : ℝ) * tenScale k₀) ⊆ K := by
      intro z ⟨hzE, hzB⟩
      rw [hK]
      refine ⟨hzE, Metric.mem_closedBall.mpr ?_⟩
      rw [dist_zero_right]
      have hd : dist z x₀ < (1 / 3 : ℝ) * tenScale k₀ := Metric.mem_ball.mp hzB
      have htri : ‖z‖ ≤ ‖x₀‖ + dist z x₀ := by
        simpa [dist_eq_norm, norm_sub_rev] using norm_le_norm_add_norm_sub' z x₀
      linarith
    have hdiam₀ : ENNReal.ofReal (2 * tenScale k₀) ≤ Metric.ediam E :=
      (ENNReal.ofReal_le_ofReal (by linarith)).trans hdiam
    let θ : PaperLib.MeasureTheory.SawtoothThresholds n :=
      ⟨ε₂, α, ε_slab, δ_err, δ_V, M_shell, hε₂_pos.le, by dsimp only [ε₂]; linarith, hα_pos,
        hα_sqrt, hα_31100, hε_slab_pos.le, hε_slab_α, hδ_err_pos.le, hδ_V_pos, hδ_err_V, hM_shell⟩
    exact hstop2_raw (θ := θ) hE hK_cl hKE hK_ball hdiam₀ T hmem S_bad ⟨hS_stop, hS_osc⟩ hfin
  · intro E hE x₀ hx₀ r hr hdiam hfin hen ν hν hslab
    have hL₁ : L₁ ≤ L_big := Nat.le_succ_of_le ((le_max_left _ _).trans (le_max_left _ _))
    have hM₁ : M₁ ≤ M_big := (le_max_left _ _).trans (le_max_left _ _)
    have hR₁ : ENNReal.ofReal (R_max₁ * r) ≤ Metric.ediam E :=
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
        ((le_max_left _ _).trans (le_max_left _ _)) hr.le)).trans hdiam
    have hen₁ : wideShellEnergy n E x₀ r L₁ M₁ ≤ η₁ :=
      (wideShellEnergy_mono_of_lt_top hr hL₁ hM₁ hfin).trans
        (hen.trans ((min_le_left _ _).trans (min_le_left _ _)))
    exact hthm1_raw hE hx₀ hr hR₁ hen₁ hν hslab
  · intro E hE x₀ hx₀ r hr hdiam hfin hen ν hν hslab hnf
    set s := (20 / 19 : ℝ) * r
    have hs : 0 < s := by positivity
    have hL₂ : L₂ + 1 ≤ L_big := Nat.add_le_add_right ((le_max_right _ _).trans (le_max_left _ _)) 1
    have hM₂ : M₂ ≤ M_big := (le_max_right _ _).trans (le_max_left _ _)
    have hR₂ : ENNReal.ofReal (R_max₂ * s) ≤ Metric.ediam E :=
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
        ((le_max_right _ _).trans (le_max_left _ _)) hs.le)).trans hdiam
    have hfin₂ : ∫⁻ z in wideShellSet E x₀ r (L₂ + 1) M₂,
        ENNReal.ofReal (Metric.infDist z E *
          ‖rieszFieldGrad n (μH[n].restrict E) z‖ ^ 2) ∂volume < ⊤ :=
      (lintegral_mono_set (wideShellSet_mono hr hL₂ hM₂)).trans_lt hfin
    have hen₂ : wideShellEnergy n E x₀ s L₂ M₂ ≤ η₂ :=
      (wideShellEnergy_scale2019_le hr L₂ M₂ hfin₂).trans
        ((wideShellEnergy_mono_of_lt_top hr hL₂ hM₂ hfin).trans
          (hen.trans ((min_le_left _ _).trans (min_le_right _ _))))
    have hnf' : ¬ IsBilateralFlatWith E x₀ ((19 / 2) * s) ε₂ := by
      have heq : (19 / 2 : ℝ) * s = 10 * r := by dsimp only [s]; ring
      rwa [heq]
    have hres := hthm2_raw hE hx₀ hs hR₂ hen₂ hν hslab hnf'
    simpa only [hc_drop_match] using hres
  · intro E hE x₀ hx₀ r hr hdiam hfin hen
    have hL₃ : L₃ ≤ L_big := Nat.le_succ_of_le ((le_max_left _ _).trans (le_max_right _ _))
    have hM₃ : M₃ ≤ M_big := (le_max_left _ _).trans (le_max_right _ _)
    have hR₃ : ENNReal.ofReal (R_max₃ * r) ≤ Metric.ediam E :=
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
        ((le_max_left _ _).trans (le_max_right _ _)) hr.le)).trans hdiam
    have hen₃ : wideShellEnergy n E x₀ r L₃ M₃ ≤ η₃ :=
      (wideShellEnergy_mono_of_lt_top hr hL₃ hM₃ hfin).trans
        (hen.trans ((min_le_right _ _).trans (min_le_left _ _)))
    exact hesc_raw hE hx₀ hr hR₃ hen₃
  · intro E hE x₀ hx₀ r hr hdiam hfin hen
    have hL₄ : L₄ ≤ L_big := Nat.le_succ_of_le ((le_max_right _ _).trans (le_max_right _ _))
    have hM₄ : M₄ ≤ M_big := (le_max_right _ _).trans (le_max_right _ _)
    have hR₄ : ENNReal.ofReal (R_max₄ * r) ≤ Metric.ediam E :=
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
        ((le_max_right _ _).trans (le_max_right _ _)) hr.le)).trans hdiam
    have hen₄ : wideShellEnergy n E x₀ r L₄ M₄ ≤ η₄ :=
      (wideShellEnergy_mono_of_lt_top hr hL₄ hM₄ hfin).trans
        (hen.trans ((min_le_right _ _).trans (min_le_right _ _)))
    exact hmono_raw hE hx₀ hr hR₄ hen₄

end CoronaParameters

section FlatTreeAndClassification

variable {C C_Riesz : ℝ} (P : CoronaParams n C)

/-- Bad cube predicate: either near the cutoff boundary `∂B(0, R₀)` or large wide-shell energy. -/
def CoronaParams.IsBad (E : Set (EuclideanSpace ℝ (Fin (n + 1)))) (R₀ : ℝ)
    (k : ℕ) (q : EuclideanSpace ℝ (Fin (n + 1))) : Prop :=
  R₀ - 20 * tenScale k ≤ ‖q‖ ∨
    P.ηSmall < wideShellEnergy n E q (tenScale k) P.LBig P.MBig

/-- Flat-good cube predicate: interior, small wide-shell energy, bilateral flat, and local slab. -/
def CoronaParams.IsFlatGood (E : Set (EuclideanSpace ℝ (Fin (n + 1)))) (R₀ : ℝ)
    (k : ℕ) (q : EuclideanSpace ℝ (Fin (n + 1))) : Prop :=
  ¬ P.IsBad E R₀ k q ∧
    IsBilateralFlatWith E q (10 * tenScale k) P.ε₂ ∧
    HasSlabAt E q (tenScale k) P.εSlab

/-- Non-flat good-energy cube predicate: interior, small wide-shell energy, not flat-good. -/
def CoronaParams.IsNonFlat (E : Set (EuclideanSpace ℝ (Fin (n + 1)))) (R₀ : ℝ)
    (k : ℕ) (q : EuclideanSpace ℝ (Fin (n + 1))) : Prop :=
  ¬ P.IsBad E R₀ k q ∧ ¬ P.IsFlatGood E R₀ k q

lemma CoronaParams.isBad_iff (E : Set (EuclideanSpace ℝ (Fin (n + 1)))) (R₀ : ℝ)
    (k : ℕ) (q : EuclideanSpace ℝ (Fin (n + 1))) :
    P.IsBad E R₀ k q ↔
      R₀ - 20 * tenScale k ≤ ‖q‖ ∨
        P.ηSmall < wideShellEnergy n E q (tenScale k) P.LBig P.MBig :=
  Iff.rfl

lemma CoronaParams.not_isBad_iff (E : Set (EuclideanSpace ℝ (Fin (n + 1)))) (R₀ : ℝ)
    (k : ℕ) (q : EuclideanSpace ℝ (Fin (n + 1))) :
    ¬ P.IsBad E R₀ k q ↔
      ‖q‖ < R₀ - 20 * tenScale k ∧
        wideShellEnergy n E q (tenScale k) P.LBig P.MBig ≤ P.ηSmall := by
  rw [P.isBad_iff, not_or, not_le, not_lt]

/-- Chosen unit slab normal for a cube `(k, q)` (valid whenever `HasSlabAt E q r_k P.εSlab`). -/
noncomputable def CoronaParams.chosenNormal (E : Set (EuclideanSpace ℝ (Fin (n + 1))))
    (k : ℕ) (q : EuclideanSpace ℝ (Fin (n + 1))) : EuclideanSpace ℝ (Fin (n + 1)) :=
  @dite _ (HasSlabAt E q (tenScale k) P.εSlab) (Classical.propDecidable _)
    (fun h ↦ h.choose) (fun _ ↦ EuclideanSpace.single 0 1)

lemma CoronaParams.chosenNormal_spec {E : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    {k : ℕ} {q : EuclideanSpace ℝ (Fin (n + 1))} (h : HasSlabAt E q (tenScale k) P.εSlab) :
    ‖P.chosenNormal E k q‖ = 1 ∧
      ∀ y ∈ E ∩ Metric.closedBall q (81 * tenScale k),
        |⟪y - q, P.chosenNormal E k q⟫| ≤ 10 * P.εSlab * tenScale k := by
  simp only [CoronaParams.chosenNormal, h, ↓reduceDIte]
  exact h.choose_spec

lemma CoronaParams.ediam_ge_of_scale {E : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    (hdiam : ENNReal.ofReal 2 ≤ Metric.ediam E) {k : ℕ} (hk : P.kInit ≤ k) :
    ENNReal.ofReal (P.RMaxBig * ((20 / 19 : ℝ) * tenScale k)) ≤ Metric.ediam E ∧
      ENNReal.ofReal (P.RMaxBig * tenScale k) ≤ Metric.ediam E := by
  have hsc : tenScale k ≤ tenScale P.kInit := dyadicScale_antitone hk
  have h20 : P.RMaxBig * ((20 / 19 : ℝ) * tenScale k) ≤ 2 := by
    have h1 := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hsc (by norm_num : (0 : ℝ) ≤ 20 / 19)) P.hR_max_pos.le
    exact h1.trans P.hk_init_diam
  have h1 : P.RMaxBig * tenScale k ≤ 2 := by
    have := tenScale_pos k; have := P.hR_max_pos; nlinarith
  exact ⟨(ENNReal.ofReal_le_ofReal h20).trans hdiam, (ENNReal.ofReal_le_ofReal h1).trans hdiam⟩

lemma CoronaParams.hsnap :
    (8 / 5 : ℝ) * P.εSlab + 2 * P.δErr + 8 * (P.δV + P.δErr) / P.L₀ ≤ P.α / 2 := by
  have h1 : (8 / 5 : ℝ) * P.εSlab ≤ P.α / 4 := by linarith [P.hε_slab_α, P.hε_slab_pos]
  have h2 : 8 * (P.δV + P.δErr) / P.L₀ = 8 * P.δV / P.L₀ + 8 * P.δErr / P.L₀ := by ring
  linarith [P.hδ_V_α, P.hδ_err_α]

/-- Construct the Corona `FlatTree` rooted at a flat-good cube `(k₀, x₀)`. -/
noncomputable def CoronaParams.buildFlatTree (hn : 1 ≤ n) (hC_Riesz : 0 < C_Riesz)
    {K E : Set (EuclideanSpace ℝ (Fin (n + 1)))} (H : NetHierarchy K)
    (hKE : K ⊆ E) (hE : IsADRegularSetWith n C E)
    (hdiam : ENNReal.ofReal 2 ≤ Metric.ediam E)
    (hRiesz : ∀ ⦃f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ⦄,
      MemLp f 2 (μH[n].restrict E) →
      ∫⁻ x in Eᶜ,
          ENNReal.ofReal (Metric.infDist x E *
            ‖fderiv ℝ (vectorRieszLayerPotential n E f) x‖ ^ 2) ∂volume ≤
        ENNReal.ofReal C_Riesz * ∫⁻ y in E, ENNReal.ofReal (f y ^ 2) ∂μH[n])
    {R₀ : ℝ} {k₀ : ℕ} {x₀ : EuclideanSpace ℝ (Fin (n + 1))}
    (hk₀ : P.kInit ≤ k₀) (hx₀ : x₀ ∈ H.net k₀) (hfg : P.IsFlatGood E R₀ k₀ x₀) :
    FlatTree (E := E) H k₀ x₀ (P.chosenNormal E k₀ x₀) P.ε₂ P.α where
  mem := CoronaTreeMem H E k₀ x₀ (P.chosenNormal E k₀ x₀) P.LBig P.MBig P.ηSmall P.ε₂ P.δV
  hν₀ := (P.chosenNormal_spec hfg.2.2).1
  root_net := hx₀
  root_mem := by
    refine ⟨le_rfl, hx₀, H.ancUp_self k₀ x₀, fun j hj1 hj2 ↦ ?_⟩
    have hj : j = k₀ := le_antisymm hj2 hj1
    rw [hj, H.ancUp_self]
    have hws : wideShellEnergy n E x₀ (tenScale k₀) P.LBig P.MBig ≤ P.ηSmall :=
      ((P.not_isBad_iff E R₀ k₀ x₀).mp hfg.1).2
    refine ⟨le_rfl, hx₀, H.ancUp_self k₀ x₀, hws, hfg.2.1, ?_, ?_⟩ <;>
      · rw [rieszDiff_self, norm_zero]; exact P.hδ_V_pos.le
  scale_ge := fun _ _ hm ↦ hm.1
  net_mem := fun _ _ hm ↦ hm.2.1
  ancestor_root := fun _ _ hm ↦ hm.2.2.1
  ancestor_closed := fun k x j hm hj1 hj2 ↦ by
    refine ⟨hj1, H.ancUp_mem_net hj2 hm.2.1, ?_, fun i hi1 hi2 ↦ ?_⟩
    · rw [H.ancUp_trans hj1 hj2 x]; exact hm.2.2.1
    · rw [H.ancUp_trans hi2 hj2 x]; exact hm.2.2.2 i hi1 (hi2.trans hj2)
  flat_and_angle := fun k q hm ↦ by
    have hν₀ := P.chosenNormal_spec hfg.2.2
    have hthm1_cb : ∀ (k' : ℕ) (q' : EuclideanSpace ℝ (Fin (n + 1))),
        k₀ ≤ k' → q' ∈ H.net k' →
        wideShellEnergy n E q' (tenScale k') P.LBig P.MBig ≤ P.ηSmall →
        ∀ ν : EuclideanSpace ℝ (Fin (n + 1)), ‖ν‖ = 1 →
          (∀ y ∈ E ∩ Metric.closedBall q' (81 * tenScale k'),
            |⟪y - q', ν⟫| ≤ 10 * P.εSlab * tenScale k') →
          let μ := μH[n].restrict E
          let r := tenScale k'
          let w := rieszDiff n μ (q' + (50 * r) • ν) (q' + (-(50 * r)) • ν)
          (∀ z ∈ Metric.closedBall q' (79 * r), (10 * P.εSlab + P.ρ₂) * r ≤ ⟪z - q', ν⟫ →
            ‖rieszDiff n μ z (q' + (50 * r) • ν)‖ ≤ P.δErr) ∧
          (∀ z ∈ Metric.closedBall q' (79 * r), ⟪z - q', ν⟫ ≤ -((10 * P.εSlab + P.ρ₂) * r) →
            ‖rieszDiff n μ z (q' + (-(50 * r)) • ν)‖ ≤ P.δErr) ∧
          P.L₀ - P.δErr ≤ ⟪w, ν⟫ ∧ ‖‖w‖⁻¹ • w - ν‖ ≤ (4 / 5 : ℝ) * P.εSlab + P.δErr := by
      intro k' q' hk' hq' hen' ν hν hsl
      have hq'E : q' ∈ E := hKE (H.subset k' hq')
      have hfin := lintegral_wideShellSet_lt_top_of_rieszBound hn hC_Riesz hE hRiesz hq'E
        (tenScale_pos k') P.LBig P.MBig
      have hdm := (P.ediam_ge_of_scale hdiam (hk₀.trans hk')).2
      obtain ⟨h1, h2, h3, _, h5, _⟩ := P.hthm1 hE hq'E (tenScale_pos k') hdm hfin hen' hν hsl
      exact ⟨h1, h2, h3, h5⟩
    obtain ⟨ν_q, hν_q, hν_ang, hν_slab⟩ := coronaTreeMem_slab_and_angle hn hE hKE hν₀.1
      P.hε₂_pos.le (by linarith [P.hε₂_eq]) P.hα_pos (by linarith [P.hα_31100]) P.hε_slab_α
      P.hρ₂_α P.hL₀_pos P.hδ_err_pos.le P.hδ_err_L₀ P.hsnap hν₀.2 hthm1_cb k q hm
    have hq_good := hm.2.2.2 k hm.1 le_rfl
    rw [H.ancUp_self] at hq_good
    obtain ⟨p, ν, hν, hν_q_close, hflat_p⟩ := flat_normal_close_of_slab (tenScale_pos k)
      P.hε₂_pos.le (by linarith [P.hε₂_eq]) (P.hε_slab_bound.trans (min_le_left _ _) |>.trans
        (by norm_num)) hν_q hν_slab hq_good.2.2.2.2.1
    refine ⟨p, ν, hν, hflat_p, Or.inl ?_⟩
    have htri : ‖ν - P.chosenNormal E k₀ x₀‖ ≤ ‖ν - ν_q‖ + ‖ν_q - P.chosenNormal E k₀ x₀‖ := by
      simpa [sub_add_sub_cancel] using norm_add_le (ν - ν_q) (ν_q - P.chosenNormal E k₀ x₀)
    linarith [P.hε_slab_α, P.hε_slab_pos]

/-- Every tree node of `P.buildFlatTree` satisfies the normal-alignment and slab properties. -/
lemma CoronaParams.buildFlatTree_node_slab (hn : 1 ≤ n) (hC_Riesz : 0 < C_Riesz)
    {K E : Set (EuclideanSpace ℝ (Fin (n + 1)))} (H : NetHierarchy K)
    (hKE : K ⊆ E) (hE : IsADRegularSetWith n C E)
    (hdiam : ENNReal.ofReal 2 ≤ Metric.ediam E)
    (hRiesz : ∀ ⦃f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ⦄,
      MemLp f 2 (μH[n].restrict E) →
      ∫⁻ x in Eᶜ,
          ENNReal.ofReal (Metric.infDist x E *
            ‖fderiv ℝ (vectorRieszLayerPotential n E f) x‖ ^ 2) ∂volume ≤
        ENNReal.ofReal C_Riesz * ∫⁻ y in E, ENNReal.ofReal (f y ^ 2) ∂μH[n])
    {R₀ : ℝ} {k₀ : ℕ} {x₀ : EuclideanSpace ℝ (Fin (n + 1))}
    (hk₀ : P.kInit ≤ k₀) (hx₀ : x₀ ∈ H.net k₀) (hfg : P.IsFlatGood E R₀ k₀ x₀) :
    let T := P.buildFlatTree hn hC_Riesz H hKE hE hdiam hRiesz hk₀ hx₀ hfg
    ∀ k q, T.mem k q →
      ∃ ν_q : EuclideanSpace ℝ (Fin (n + 1)),
        ‖ν_q‖ = 1 ∧ ‖ν_q - P.chosenNormal E k₀ x₀‖ ≤ P.α / 2 ∧
        (∀ y ∈ E ∩ Metric.closedBall q (81 * tenScale k),
          |⟪y - q, ν_q⟫| ≤ 10 * P.εSlab * tenScale k) := by
  intro T k q hm
  have hν₀ := P.chosenNormal_spec hfg.2.2
  have hthm1_cb : ∀ (k' : ℕ) (q' : EuclideanSpace ℝ (Fin (n + 1))),
      k₀ ≤ k' → q' ∈ H.net k' →
      wideShellEnergy n E q' (tenScale k') P.LBig P.MBig ≤ P.ηSmall →
      ∀ ν : EuclideanSpace ℝ (Fin (n + 1)), ‖ν‖ = 1 →
        (∀ y ∈ E ∩ Metric.closedBall q' (81 * tenScale k'),
          |⟪y - q', ν⟫| ≤ 10 * P.εSlab * tenScale k') →
        let μ := μH[n].restrict E
        let r := tenScale k'
        let w := rieszDiff n μ (q' + (50 * r) • ν) (q' + (-(50 * r)) • ν)
        (∀ z ∈ Metric.closedBall q' (79 * r), (10 * P.εSlab + P.ρ₂) * r ≤ ⟪z - q', ν⟫ →
          ‖rieszDiff n μ z (q' + (50 * r) • ν)‖ ≤ P.δErr) ∧
        (∀ z ∈ Metric.closedBall q' (79 * r), ⟪z - q', ν⟫ ≤ -((10 * P.εSlab + P.ρ₂) * r) →
          ‖rieszDiff n μ z (q' + (-(50 * r)) • ν)‖ ≤ P.δErr) ∧
        P.L₀ - P.δErr ≤ ⟪w, ν⟫ ∧ ‖‖w‖⁻¹ • w - ν‖ ≤ (4 / 5 : ℝ) * P.εSlab + P.δErr := by
    intro k' q' hk' hq' hen' ν hν hsl
    have hq'E : q' ∈ E := hKE (H.subset k' hq')
    have hfin := lintegral_wideShellSet_lt_top_of_rieszBound hn hC_Riesz hE hRiesz hq'E
      (tenScale_pos k') P.LBig P.MBig
    have hdm := (P.ediam_ge_of_scale hdiam (hk₀.trans hk')).2
    obtain ⟨h1, h2, h3, _, h5, _⟩ := P.hthm1 hE hq'E (tenScale_pos k') hdm hfin hen' hν hsl
    exact ⟨h1, h2, h3, h5⟩
  exact coronaTreeMem_slab_and_angle hn hE hKE hν₀.1 P.hε₂_pos.le (by linarith [P.hε₂_eq])
    P.hα_pos (by linarith [P.hα_31100]) P.hε_slab_α P.hρ₂_α P.hL₀_pos P.hδ_err_pos.le
    P.hδ_err_L₀ P.hsnap hν₀.2 hthm1_cb k q hm

/-- Every stopping cube `(k, q)` of `P.buildFlatTree` stays interior to `ball 0 R₀`, inherits a
slab normal `ν_q` with `‖ν_q - ν₀‖ ≤ α` at BOTH `r_k` and `(20 / 19) * r_k`, and has its
`15 * r_k` ball contained in `ball 0 R₀`. -/
lemma CoronaParams.buildFlatTree_stop_prop (hn : 1 ≤ n) (hC_Riesz : 0 < C_Riesz)
    {K E : Set (EuclideanSpace ℝ (Fin (n + 1)))} (H : NetHierarchy K)
    (hKE : K ⊆ E) (hE : IsADRegularSetWith n C E)
    (hdiam : ENNReal.ofReal 2 ≤ Metric.ediam E)
    (hRiesz : ∀ ⦃f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ⦄,
      MemLp f 2 (μH[n].restrict E) →
      ∫⁻ x in Eᶜ,
          ENNReal.ofReal (Metric.infDist x E *
            ‖fderiv ℝ (vectorRieszLayerPotential n E f) x‖ ^ 2) ∂volume ≤
        ENNReal.ofReal C_Riesz * ∫⁻ y in E, ENNReal.ofReal (f y ^ 2) ∂μH[n])
    {R₀ : ℝ} {k₀ : ℕ} {x₀ : EuclideanSpace ℝ (Fin (n + 1))}
    (hk₀ : P.kInit ≤ k₀) (hx₀ : x₀ ∈ H.net k₀) (hfg : P.IsFlatGood E R₀ k₀ x₀) :
    let T := P.buildFlatTree hn hC_Riesz H hKE hE hdiam hRiesz hk₀ hx₀ hfg
    ∀ k q, T.IsStop k q →
      ‖q‖ < R₀ - 20 * tenScale k ∧
      Metric.closedBall q (15 * tenScale k) ⊆ Metric.ball 0 R₀ ∧
      H.cube k q ⊆ Metric.ball 0 R₀ ∧
      ∃ ν_q : EuclideanSpace ℝ (Fin (n + 1)),
        ‖ν_q‖ = 1 ∧ ‖ν_q - P.chosenNormal E k₀ x₀‖ ≤ P.α ∧
        (∀ y ∈ E ∩ Metric.closedBall q (81 * ((20 / 19 : ℝ) * tenScale k)),
          |⟪y - q, ν_q⟫| ≤ 10 * P.εSlab * tenScale k) ∧
        (∀ y ∈ E ∩ Metric.closedBall q (81 * tenScale k),
          |⟪y - q, ν_q⟫| ≤ 10 * P.εSlab * tenScale k) := by
  intro T k q hst
  have hnb := hfg.1
  dsimp only [CoronaParams.IsBad] at hnb
  push Not at hnb
  have hanc_root : H.ancUp k₀ k q = x₀ := by
    rw [← H.ancUp_trans (Nat.le_sub_one_of_lt hst.1) (Nat.sub_le k 1) q]
    exact T.ancestor_root (k - 1) (H.ancUp (k - 1) k q) hst.2.2.2
  have hint := interior_descendant_prop H hst.1 hst.2.1 hanc_root hnb.1
  set kp := k - 1
  have hk_eq : k = kp + 1 := (Nat.sub_add_cancel (Nat.one_le_of_lt hst.1)).symm
  set p := H.ancUp kp k q
  have hp_mem : T.mem kp p := hst.2.2.2
  obtain ⟨ν_p, hν_p, hν_p_ang, hν_p_slab⟩ :=
    P.buildFlatTree_node_slab hn hC_Riesz H hKE hE hdiam hRiesz hk₀ hx₀ hfg kp p hp_mem
  have hp_good := hp_mem.2.2.2 kp hp_mem.1 le_rfl
  rw [H.ancUp_self] at hp_good
  have hp_eq : p = H.parent kp q := by
    dsimp only [p]; change H.ancestor kp (k - kp) q = H.parent kp q
    rw [show k - kp = 1 by omega, H.ancestor_one]
  have h10r : tenScale kp = 10 * tenScale k := by
    rw [hk_eq, tenScale_succ]; ring
  have hdist_qp : dist q p < 10 * tenScale k := by
    rw [← h10r, hp_eq]; exact H.parent_dist_lt kp q (hk_eq ▸ hst.2.1)
  have hflat_p : IsBilateralFlatWith E p (10 * (10 * tenScale k)) P.ε₂ := by
    rw [← h10r]; exact hp_good.2.2.2.2.1
  have hslab_p' : ∀ y ∈ E ∩ Metric.closedBall p (81 * (10 * tenScale k)),
      |⟪y - p, ν_p⟫| ≤ 10 * P.εSlab * (10 * tenScale k) := by
    rw [← h10r]; exact hν_p_slab
  obtain ⟨ν_q, hν_q, hν_q_p, hslab_s, hslab_r⟩ :=
    slab_child_of_parent_flat (tenScale_pos k) (hKE (H.subset k hst.2.1)) hdist_qp
      P.hε₂_pos.le (by linarith [P.hε₂_eq])
      ((P.hε_slab_bound.trans (min_le_left _ _)).trans (by norm_num)) hν_p hslab_p' hflat_p
  refine ⟨hint.1, hint.2.1, hint.2.2, ν_q, hν_q, ?_, hslab_s, hslab_r⟩
  have htri : ‖ν_q - P.chosenNormal E k₀ x₀‖ ≤
      ‖ν_q - ν_p‖ + ‖ν_p - P.chosenNormal E k₀ x₀‖ := by
    simpa [sub_add_sub_cancel] using norm_add_le (ν_q - ν_p) (ν_p - P.chosenNormal E k₀ x₀)
  linarith [P.hε_slab_α, P.hε_slab_pos]

/-- Sawtooth measure bound for the `FlatGood` (`Stop_2`) stopping cubes of `P.buildFlatTree`. -/
lemma CoronaParams.measure_stop2_le (hn : 1 ≤ n) (hC_Riesz : 0 < C_Riesz)
    {K E : Set (EuclideanSpace ℝ (Fin (n + 1)))} (H : NetHierarchy K)
    (hK : K = E ∩ Metric.closedBall 0 4) (hE : IsADRegularSetWith n C E)
    (h0E : (0 : EuclideanSpace ℝ (Fin (n + 1))) ∈ E)
    (hdiam : ENNReal.ofReal 2 ≤ Metric.ediam E)
    (hRiesz : ∀ ⦃f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ⦄,
      MemLp f 2 (μH[n].restrict E) →
      ∫⁻ x in Eᶜ,
          ENNReal.ofReal (Metric.infDist x E *
            ‖fderiv ℝ (vectorRieszLayerPotential n E f) x‖ ^ 2) ∂volume ≤
        ENNReal.ofReal C_Riesz * ∫⁻ y in E, ENNReal.ofReal (f y ^ 2) ∂μH[n])
    {R₀ : ℝ} {k₀ : ℕ} {x₀ : EuclideanSpace ℝ (Fin (n + 1))}
    (hk₀ : P.kInit ≤ k₀) (hx₀ : x₀ ∈ H.net k₀) (hx₀3 : ‖x₀‖ ≤ 3)
    (hfg : P.IsFlatGood E R₀ k₀ x₀) :
    let T := P.buildFlatTree hn hC_Riesz H (by rw [hK]; exact inter_subset_left) hE hdiam hRiesz
      hk₀ hx₀ hfg
    μH[n] (⋃ (k : ℕ) (q : EuclideanSpace ℝ (Fin (n + 1)))
        (_ : T.IsStop k q ∧ P.IsFlatGood E R₀ k q), H.cube k q) ≤
      ENNReal.ofReal (1 / 16 : ℝ) * μH[n] (H.cube k₀ x₀) +
      ENNReal.ofReal (P.C₂St / P.δV ^ 2) *
        ∫⁻ w in treeCarlesonSet H E T.mem P.MShell,
          ENNReal.ofReal (Metric.infDist w E *
            ‖rieszFieldGrad n (μH[n].restrict E) w‖ ^ 2) ∂volume := by
  have hKE : K ⊆ E := by rw [hK]; exact inter_subset_left
  intro T
  have hmem_hyp : ∀ k q, T.mem k q →
      ∃ ν_q : EuclideanSpace ℝ (Fin (n + 1)), ‖ν_q‖ = 1 ∧
        ‖ν_q - P.chosenNormal E k₀ x₀‖ ≤ P.α ∧
        (∀ y ∈ E ∩ Metric.closedBall q (81 * tenScale k),
          |⟪y - q, ν_q⟫| ≤ 10 * P.εSlab * tenScale k) ∧
        (∀ w ∈ Metric.closedBall q (79 * tenScale k),
          (10 * P.εSlab + P.α) * tenScale k ≤ ⟪w - q, ν_q⟫ →
          ‖rieszDiff n (μH[n].restrict E) w (q + (50 * tenScale k) • ν_q)‖ ≤ P.δErr) ∧
        (∀ w ∈ Metric.closedBall q (79 * tenScale k),
          ⟪w - q, ν_q⟫ ≤ -((10 * P.εSlab + P.α) * tenScale k) →
          ‖rieszDiff n (μH[n].restrict E) w (q + (-(50 * tenScale k)) • ν_q)‖ ≤ P.δErr) ∧
        ‖rieszDiff n (μH[n].restrict E) (q + (50 * tenScale k) • P.chosenNormal E k₀ x₀)
          (x₀ + (50 * tenScale k₀) • P.chosenNormal E k₀ x₀)‖ ≤ P.δV ∧
        ‖rieszDiff n (μH[n].restrict E) (q + (-(50 * tenScale k)) • P.chosenNormal E k₀ x₀)
          (x₀ + (-(50 * tenScale k₀)) • P.chosenNormal E k₀ x₀)‖ ≤ P.δV := by
    intro k q hm
    obtain ⟨ν_q, hν_q, hν_ang, hν_slab⟩ :=
      P.buildFlatTree_node_slab hn hC_Riesz H hKE hE hdiam hRiesz hk₀ hx₀ hfg k q hm
    have hqg := hm.2.2.2 k hm.1 le_rfl; rw [H.ancUp_self] at hqg
    have hqE : q ∈ E := hKE (H.subset k hm.2.1)
    have hfin := lintegral_wideShellSet_lt_top_of_rieszBound hn hC_Riesz hE hRiesz hqE
      (tenScale_pos k) P.LBig P.MBig
    obtain ⟨hc1, hc2, _, _, _, _⟩ := P.hthm1 hE hqE (tenScale_pos k)
      (P.ediam_ge_of_scale hdiam (hk₀.trans hm.1)).2 hfin hqg.2.2.2.1 hν_q hν_slab
    refine ⟨ν_q, hν_q, by linarith [P.hα_pos], hν_slab, fun w hw hip ↦ hc1 w hw ?_,
      fun w hw hip ↦ hc2 w hw ?_, hqg.2.2.2.2.2.1, hqg.2.2.2.2.2.2⟩
    · nlinarith [P.hρ₂_α, tenScale_pos k]
    · nlinarith [P.hρ₂_α, tenScale_pos k]
  have hbad_hyp : ∀ k q, T.IsStop k q ∧ P.IsFlatGood E R₀ k q →
      ∃ ν_q : EuclideanSpace ℝ (Fin (n + 1)), ‖ν_q‖ = 1 ∧
        ‖ν_q - P.chosenNormal E k₀ x₀‖ ≤ P.α ∧
        (∀ w ∈ Metric.closedBall q (79 * tenScale k),
          (10 * P.εSlab + P.α) * tenScale k ≤ ⟪w - q, ν_q⟫ →
          ‖rieszDiff n (μH[n].restrict E) w (q + (50 * tenScale k) • ν_q)‖ ≤ P.δErr) ∧
        (∀ w ∈ Metric.closedBall q (79 * tenScale k),
          ⟪w - q, ν_q⟫ ≤ -((10 * P.εSlab + P.α) * tenScale k) →
          ‖rieszDiff n (μH[n].restrict E) w (q + (-(50 * tenScale k)) • ν_q)‖ ≤ P.δErr) ∧
        (P.δV < ‖rieszDiff n (μH[n].restrict E)
            (q + (50 * tenScale k) • P.chosenNormal E k₀ x₀)
            (x₀ + (50 * tenScale k₀) • P.chosenNormal E k₀ x₀)‖ ∨
          P.δV < ‖rieszDiff n (μH[n].restrict E)
            (q + (-(50 * tenScale k)) • P.chosenNormal E k₀ x₀)
            (x₀ + (-(50 * tenScale k₀)) • P.chosenNormal E k₀ x₀)‖) := by
    intro k q ⟨hst, hfg_q⟩
    obtain ⟨_, _, _, ν_q, hν_q, hν_ang, _, hν_slab⟩ :=
      P.buildFlatTree_stop_prop hn hC_Riesz H hKE hE hdiam hRiesz hk₀ hx₀ hfg k q hst
    have hnb_q := hfg_q.1; dsimp only [CoronaParams.IsBad] at hnb_q; push Not at hnb_q
    have hqE : q ∈ E := hKE (H.subset k hst.2.1)
    have hfin := lintegral_wideShellSet_lt_top_of_rieszBound hn hC_Riesz hE hRiesz hqE
      (tenScale_pos k) P.LBig P.MBig
    obtain ⟨hc1, hc2, _, _, _, _⟩ := P.hthm1 hE hqE (tenScale_pos k)
      (P.ediam_ge_of_scale hdiam (hk₀.trans hst.1.le)).2 hfin hnb_q.2 hν_q hν_slab
    refine ⟨ν_q, hν_q, hν_ang, fun w hw hip ↦ hc1 w hw (by nlinarith [P.hρ₂_α, tenScale_pos k]),
      fun w hw hip ↦ hc2 w hw (by nlinarith [P.hρ₂_α, tenScale_pos k]), ?_⟩
    by_contra hnot
    push Not at hnot
    apply hst.2.2.1
    have hanc_root : H.ancUp k₀ k q = x₀ := by
      rw [← H.ancUp_trans (Nat.le_sub_one_of_lt hst.1) (Nat.sub_le k 1) q]
      exact T.ancestor_root (k - 1) (H.ancUp (k - 1) k q) hst.2.2.2
    refine ⟨hst.1.le, hst.2.1, hanc_root, fun j hj1 hj2 ↦ ?_⟩
    rcases eq_or_lt_of_le hj2 with rfl | hjlt
    · rw [H.ancUp_self]
      exact ⟨hst.1.le, hst.2.1, hanc_root, hnb_q.2, hfg_q.2.1, hnot.1, hnot.2⟩
    · have hj_le : j ≤ k - 1 := Nat.le_sub_one_of_lt hjlt
      rw [← H.ancUp_trans hj_le (Nat.sub_le k 1) q]
      exact hst.2.2.2.2.2.2 j hj1 hj_le
  have hfin_car : ∫⁻ w in treeCarlesonSet H E T.mem P.MShell,
      ENNReal.ofReal (Metric.infDist w E *
        ‖rieszFieldGrad n (μH[n].restrict E) w‖ ^ 2) ∂volume < ⊤ := by
    have hsub : treeCarlesonSet H E T.mem P.MShell ⊆ Metric.ball 0 26 ∩ Eᶜ := by
      intro w hw
      refine ⟨?_, treeCarlesonSet_subset_compl H E T.mem P.MShell hw⟩
      obtain ⟨k, q, _, hm, hsh⟩ := (mem_treeCarlesonSet_iff H E T.mem P.MShell).mp hw
      have hq4 : ‖q‖ ≤ 4 := by
        have hqK : q ∈ E ∩ Metric.closedBall 0 4 := hK ▸ H.subset k hm.2.1
        simpa [Metric.mem_closedBall, dist_zero_right] using hqK.2
      have hsc : tenScale k ≤ 1 := by
        simpa [dyadicScale_zero] using dyadicScale_antitone (Nat.zero_le k)
      have hdw : dist w q < 20 * tenScale k := Metric.mem_ball.mp hsh.1
      have htw : ‖w‖ ≤ ‖q‖ + dist w q := by
        simpa [dist_eq_norm, norm_sub_rev] using norm_le_norm_add_norm_sub' w q
      rw [Metric.mem_ball, dist_zero_right]; linarith
    have hcar := carleson_rieszFieldGrad_of_rieszBound hn hC_Riesz hE hRiesz h0E
      (by norm_num : (0 : ℝ) < 26)
    exact (lintegral_mono_set hsub).trans_lt
      (hcar.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top))
  have hres := P.hstop2 hE hK hdiam T hx₀3 hmem_hyp
    (fun k q ↦ T.IsStop k q ∧ P.IsFlatGood E R₀ k q) (fun _ _ h ↦ h.1) hbad_hyp hfin_car
  have hcoeff : P.C₁St * (P.α ^ 2 + (P.δErr / P.δV) ^ 2) ≤ 1 / 16 := by
    linarith [P.hα_C₁, P.hδ_err_C₁]
  exact hres.trans (add_le_add_left
    (mul_le_mul_left (ENNReal.ofReal_le_ofReal hcoeff) _) _)

/-- Theorem 3 escape remainder bound at a non-flat good-energy cube `(k, q)`: the union of
still-non-flat cubes in `escapeFinset` has `μH[n]`-measure at most
`(1 / 8) * μH[n] (H.cube k q)`. -/
lemma CoronaParams.measure_escape_nonFlat_le (hn : 1 ≤ n) (hC_Riesz : 0 < C_Riesz)
    {K E : Set (EuclideanSpace ℝ (Fin (n + 1)))} (H : NetHierarchy K)
    (hK : K = E ∩ Metric.closedBall 0 4) (hE : IsADRegularSetWith n C E)
    (hdiam : ENNReal.ofReal 2 ≤ Metric.ediam E)
    (hRiesz : ∀ ⦃f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ⦄,
      MemLp f 2 (μH[n].restrict E) →
      ∫⁻ x in Eᶜ,
          ENNReal.ofReal (Metric.infDist x E *
            ‖fderiv ℝ (vectorRieszLayerPotential n E f) x‖ ^ 2) ∂volume ≤
        ENNReal.ofReal C_Riesz * ∫⁻ y in E, ENNReal.ofReal (f y ^ 2) ∂μH[n])
    {R₀ : ℝ} {k : ℕ} {q : EuclideanSpace ℝ (Fin (n + 1))}
    (hk : P.kInit ≤ k) (hq : q ∈ H.net k) (hq3 : ‖q‖ ≤ 3) (hnf : P.IsNonFlat E R₀ k q) :
    let StopCond := fun k' y ↦ P.IsFlatGood E R₀ k' y ∨ P.IsBad E R₀ k' y
    let F := escapeFinset H StopCond (P.KEsc + 1) k q
    μH[n] (⋃ p ∈ F.filter (fun p ↦
        @Decidable.decide (P.IsNonFlat E R₀ p.1 p.2) (Classical.propDecidable _)),
        H.cube p.1 p.2) ≤
      ENNReal.ofReal (1 / 8 : ℝ) * μH[n] (H.cube k q) := by
  intro StopCond F
  have hKE : K ⊆ E := by rw [hK]; exact inter_subset_left
  have hKcl : IsClosed K := by rw [hK]; exact hE.isClosed.inter Metric.isClosed_closedBall
  have hnb := hnf.1; dsimp only [CoronaParams.IsBad] at hnb; push Not at hnb
  have hspec := escapeFinset_spec H StopCond (P.KEsc + 1) k q hq
  have hsub_bad : (⋃ p ∈ F.filter (fun p ↦
        @Decidable.decide (P.IsNonFlat E R₀ p.1 p.2) (Classical.propDecidable _)),
        H.cube p.1 p.2) ⊆
      {z ∈ E ∩ Metric.closedBall q (2 * tenScale k) |
        ∀ m ∈ Finset.Icc 1 P.KEsc,
          ¬ IsBilateralFlatWith E z (12 * tenScale m * tenScale k) P.εFlat} := by
    intro z hz
    rw [mem_iUnion₂] at hz
    obtain ⟨p, hp_fil, hz_p⟩ := hz
    rw [Finset.mem_filter] at hp_fil
    have hp_nf : P.IsNonFlat E R₀ p.1 p.2 := by simpa using hp_fil.2
    have hp_ns : ¬ StopCond p.1 p.2 := fun hs ↦ by
      rcases hs with hfg | hbd
      · exact hp_nf.2 hfg
      · exact hp_nf.1 hbd
    obtain ⟨h1, _, h3, h4, h5, _, h7, h8⟩ := hspec.1 p hp_fil.1
    have hp_dep : p.1 = k + (P.KEsc + 1) := h8 hp_ns
    have hzK : z ∈ K := H.cube_subset_K hKcl k q (h5 hz_p)
    refine ⟨⟨hKE hzK, Metric.mem_closedBall.mpr
      (le_of_lt (Metric.mem_ball.mp (H.cube_subset_ball k q (h5 hz_p))))⟩, fun m hm hfl ↦ ?_⟩
    rw [Finset.mem_Icc] at hm
    set j := k + m + 1
    have hj_le : j ≤ p.1 := by omega
    set a := H.ancUp j p.1 p.2
    have ha_ns : ¬ StopCond j a := by
      rcases eq_or_lt_of_le hj_le with heq | hlt
      · have hjeq : j = p.1 := heq
        have ha_eq : a = p.2 := by dsimp only [a]; rw [hjeq, H.ancUp_self]
        rwa [hjeq, ha_eq]
      · exact h7 j (by omega) hlt
    have ha_net : a ∈ H.net j := H.ancUp_mem_net hj_le h3
    have haE : a ∈ E := hKE (H.subset j ha_net)
    have hz_a : z ∈ H.cube j a := H.cube_subset_ancUp hj_le h3 hz_p
    have hdist_az : dist a z ≤ (10 / 9 : ℝ) * tenScale j := by
      rw [dist_comm]; exact Metric.mem_closedBall.mp (H.cube_subset_closedBall j a hz_a)
    have hs_eq : tenScale (k + m) = 10 * tenScale j := by
      dsimp only [j]; rw [tenScale_succ]; ring
    have hfl' : IsBilateralFlatWith E z (12 * tenScale (k + m)) P.εFlat := by
      rwa [dyadicScale_add, mul_comm (tenScale k), ← mul_assoc]
    have hε₂_le : P.ε₂ ≤ 1 := by
      have := P.hε_slab_bound.trans (min_le_left _ _); linarith [P.hε₂_eq]
    obtain ⟨hfl_a, hsl_a⟩ := flatAndSlab_of_ancestor_flat haE (tenScale_pos j) hs_eq hε₂_le
      P.hε_flat_slab P.hε_flat_ε₂ hdist_az hfl'
    have hnb_a : ¬ P.IsBad E R₀ j a := fun hb ↦ ha_ns (Or.inr hb)
    exact ha_ns (Or.inl ⟨hnb_a, hfl_a, hsl_a⟩)
  have hqE : q ∈ E := hKE (H.subset k hq)
  have hfin := lintegral_wideShellSet_lt_top_of_rieszBound hn hC_Riesz hE hRiesz hqE
    (tenScale_pos k) P.LBig P.MBig
  have hesc := P.hescape hE hqE (tenScale_pos k) (P.ediam_ge_of_scale hdiam hk).2 hfin hnb.2
  have hsub_E : (⋃ p ∈ F.filter (fun p ↦
        @Decidable.decide (P.IsNonFlat E R₀ p.1 p.2) (Classical.propDecidable _)),
        H.cube p.1 p.2) ⊆ E := by
    intro z hz
    rw [mem_iUnion₂] at hz
    obtain ⟨p, hp, hzp⟩ := hz
    exact hKE (H.cube_subset_K hKcl p.1 p.2 hzp)
  have hmeas_eq : μH[n] (⋃ p ∈ F.filter (fun p ↦
        @Decidable.decide (P.IsNonFlat E R₀ p.1 p.2) (Classical.propDecidable _)),
        H.cube p.1 p.2) =
      (μH[n].restrict E) (⋃ p ∈ F.filter (fun p ↦
        @Decidable.decide (P.IsNonFlat E R₀ p.1 p.2) (Classical.propDecidable _)),
        H.cube p.1 p.2) := by
    have hmeas : MeasurableSet (⋃ p ∈ F.filter (fun p ↦
        @Decidable.decide (P.IsNonFlat E R₀ p.1 p.2) (Classical.propDecidable _)),
        H.cube p.1 p.2) :=
      Finset.measurableSet_biUnion _ fun p _ ↦ H.measurableSet_cube p.1 p.2
    rw [Measure.restrict_apply hmeas, inter_eq_left.mpr hsub_E]
  have hlow := cube_measure_lower hE hK hdiam k hq hq3
  have hC : 0 < C := hE.pos_constant
  have hκ_mul : ENNReal.ofReal (P.κ * tenScale k ^ n) =
      ENNReal.ofReal (1 / 8 : ℝ) * ENNReal.ofReal (C⁻¹ * ((1 / 3 : ℝ) * tenScale k) ^ n) := by
    rw [← ENNReal.ofReal_mul (by norm_num), P.hκ_eq, mul_pow]
    congr 1; ring
  calc μH[n] (⋃ p ∈ F.filter (fun p ↦
        @Decidable.decide (P.IsNonFlat E R₀ p.1 p.2) (Classical.propDecidable _)),
        H.cube p.1 p.2)
      = (μH[n].restrict E) _ := hmeas_eq
    _ ≤ (μH[n].restrict E) {z ∈ E ∩ Metric.closedBall q (2 * tenScale k) |
          ∀ m ∈ Finset.Icc 1 P.KEsc,
            ¬ IsBilateralFlatWith E z (12 * tenScale m * tenScale k) P.εFlat} :=
        measure_mono hsub_bad
    _ ≤ ENNReal.ofReal (P.κ * tenScale k ^ n) := hesc
    _ = ENNReal.ofReal (1 / 8 : ℝ) *
          ENNReal.ofReal (C⁻¹ * ((1 / 3 : ℝ) * tenScale k) ^ n) := hκ_mul
    _ ≤ ENNReal.ofReal (1 / 8 : ℝ) * μH[n] (H.cube k q) := mul_le_mul_right hlow _

end FlatTreeAndClassification

end
end MeasureTheory
