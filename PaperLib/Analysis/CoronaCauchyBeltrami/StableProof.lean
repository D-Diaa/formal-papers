module

public import PaperLib.Analysis.CoronaCauchyBeltrami.CoronaDual
public import PaperLib.Analysis.CoronaCauchyBeltrami.NeumannLimit
public import PaperLib.Analysis.CoronaCauchyBeltrami.TreilReduction
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.RemovableSingularity

/-!
# Proof of Treil's Stable-Rank Theorem

This module completes the pure-proof under standard Lean axioms of `Complex.treil_stableRank_ball`
by combining:

1. `CarlesonContour.exists_carlesonContourData` (simply connected component collars `U_j`,
   holomorphic logarithms `d.L` of `B₁`, smooth cutoff `d.chiA`, and Carleson measure bound on
   the transition collar `K_{A2}`),
2. `NeumannLimit.exists_holomorphic_collar_potential` (exterior holomorphic potential `Φ` on
   `VOpen d` matching `d.L + I * c j` on `A2 j` with uniform `δ`-only bounds),
3. `CoronaDual.unitAddCircle_integral_mul_pow_eq_dbar_ball`,
   `DiskCarleson.lintegral_norm_le_carleson_h1`, `CoronaDual.exists_linfty_rep_of_poly_bound`, and
   `CoronaDual.exists_holomorphic_correction_of_annulus` (dual $\bar\partial$-correction of the
   smooth quotient `Q = (Ψ₀ - P) / B₂`),
4. The maximum modulus principle on concentric disks `ball 0 r` (`r ↑ 1⁻`) to produce the
   uniformly bounded invertible interpolant `G = exp ∘ W ∈ HInftyBanachAlg (ball 0 1)`,
5. `TreilReduction.treilStableRankTheorem_of_finiteBlaschke` to deduce the full canonical theorem.
-/

noncomputable section

open Complex MeasureTheory Metric Set Filter Topology TauCeti
open scoped NNReal ENNReal Real

namespace Complex

open PaperLib.Analysis.CoronaCauchyBeltrami (conjCollarBound conjCollarBound_pos)

local notation "conj" => starRingEnd ℂ

/-! ### Section 1: Smooth Collar Glue `Ψ₀` and `dbar Ψ₀` Bounds -/

private lemma dbar_congr_of_eventuallyEq {f g : ℂ → ℂ} {z : ℂ} (h : f =ᶠ[𝓝 z] g) :
    dbar f z = dbar g z := by
  simp only [dbar_def]
  rw [h.fderiv_eq]

/-- Construct the smooth glued logarithm `Ψ₀` on `ball 0 1` from `CarlesonContour` and
`exists_holomorphic_collar_potential`. -/
private lemma exists_smooth_glue {δ₀ C_χ : ℝ} (hδ₀0 : 0 < δ₀) (hδ₀1 : δ₀ ≤ 1)
    {u₁ u₂ : Circle} {A₁ : Multiset ℂ} {A₂ : Finset ℂ}
    (hA₁ : ∀ a ∈ A₁, ‖a‖ < 1) (hA₂ : ∀ a ∈ A₂, ‖a‖ < 1)
    (hcor : ∀ z ∈ ball (0 : ℂ) 1,
      δ₀ ≤ ‖blaschkeProduct u₁ A₁ z‖ + ‖blaschkeProduct u₂ A₂.val z‖)
    (d : CarlesonContour δ₀ u₁ u₂ A₁ A₂)
    (hCχ_bd : ∀ z ∈ ball (0 : ℂ) 1,
      ‖fderiv ℝ d.chiA z‖ ≤ C_χ * (2 : ℝ) ^ (contourSubdiv δ₀ + 8) / (1 - ‖z‖)) :
    ∃ Ψ₀ : ℂ → ℂ,
      ContDiffOn ℝ (⊤ : ℕ∞) Ψ₀ (ball (0 : ℂ) 1) ∧
      (∀ a ∈ A₂, (∃ U : Set ℂ, IsOpen U ∧ a ∈ U ∧ DifferentiableOn ℂ Ψ₀ U) ∧
        Complex.exp (Ψ₀ a) = blaschkeProduct u₁ A₁ a) ∧
      DifferentiableOn ℂ Ψ₀ (ball (0 : ℂ) 1 \ closedBall (0 : ℂ) ((d.r₀ + 1) / 2)) ∧
      (∀ z ∈ ball (0 : ℂ) 1 \ closedBall (0 : ℂ) ((d.r₀ + 1) / 2),
        -Real.log (4 / δ₀) ≤ (Ψ₀ z).re ∧ (Ψ₀ z).re ≤ potentialBound δ₀) ∧
      (∀ z ∈ ball (0 : ℂ) 1,
        z ∉ (⋃ j : Fin d.cc.N, ⋃ w ∈ d.cc.A2 j, dyadicSquare w.1 w.2) → dbar Ψ₀ z = 0) ∧
      (∀ z ∈ ball (0 : ℂ) 1,
        z ∈ (⋃ j : Fin d.cc.N, ⋃ w ∈ d.cc.A2 j, dyadicSquare w.1 w.2) →
          ‖dbar Ψ₀ z‖ ≤
            (C_χ * (2 : ℝ) ^ (contourSubdiv δ₀ + 8) *
              (potentialBound δ₀ + conjCollarBound δ₀ + Real.pi)) / (1 - ‖z‖)) := by
  classical
  obtain ⟨Φ, c, hΦ_diff, hΦ_re, hΦ_col⟩ :=
    exists_holomorphic_collar_potential hδ₀0 hδ₀1 hA₁ hA₂ hcor d
  let U : Fin d.cc.N → Set ℂ := fun j ↦ gridThickening d.cc.M₀ (d.cc.fillCells j)
  let K : Fin d.cc.N → Set ℂ := fun j ↦ ⋃ w ∈ d.cc.cFill j, dyadicSquare w.1 w.2
  let K_all : Set ℂ := ⋃ j : Fin d.cc.N, K j
  let K_A2 : Set ℂ := ⋃ j : Fin d.cc.N, ⋃ w ∈ d.cc.A2 j, dyadicSquare w.1 w.2
  let W_int : Set ℂ :=
    ⋃ j : Fin d.cc.N, ⋃ w ∈ subdiv8 (d.cc.T j), dyadicDilateQuarter w.1 w.2
  let m : Fin d.cc.N → ℤ := fun j ↦ round (c j / (2 * Real.pi))
  let L_shift : Fin d.cc.N → ℂ → ℂ :=
    fun j z ↦ d.L z + ((2 * Real.pi * (m j : ℝ) : ℝ) : ℂ) * I
  let chi_j : Fin d.cc.N → ℂ → ℝ := fun j z ↦ if z ∈ U j then d.chiA z else 0
  let Ψ₀ : ℂ → ℂ := fun z ↦
    (∑ j : Fin d.cc.N, (chi_j j z : ℂ) * L_shift j z) + ((1 - d.chiA z : ℝ) : ℂ) * Φ z
  have hU_open : ∀ j, IsOpen (U j) := fun j ↦ isOpen_gridThickening d.cc.M₀ (d.cc.fillCells j)
  have hK_closed : ∀ j, IsClosed (K j) := fun j ↦
    ((d.cc.cFill j).isCompact_biUnion fun w _ ↦ isCompact_dyadicSquare w.1 w.2).isClosed
  have hK_all_closed : IsClosed K_all := isClosed_iUnion_of_finite hK_closed
  have hW_open : IsOpen W_int :=
    isOpen_iUnion fun j ↦ isOpen_biUnion fun w _ ↦ isOpen_dyadicDilateQuarter w.1 w.2
  have hL_shift_diff : ∀ j, DifferentiableOn ℂ (L_shift j) (U j) := fun j ↦
    (d.hL_diff j).add (differentiableOn_const _)
  have hL_shift_exp : ∀ j, ∀ z ∈ U j, Complex.exp (L_shift j z) = blaschkeProduct u₁ A₁ z := by
    intro j z hz
    dsimp only [L_shift]
    rw [Complex.exp_add, d.hL_exp j z hz]
    have h1 : ((2 * Real.pi * (m j : ℝ) : ℝ) : ℂ) * I = (m j : ℂ) * (2 * Real.pi * I) := by
      push_cast; ring
    rw [h1, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  -- `chi_j j` vanishes identically on the open set `(K j)ᶜ`.
  have hchi_j_zero_compl : ∀ j, ∀ z ∈ (K j)ᶜ, chi_j j z = 0 := by
    intro j z hz
    dsimp only [chi_j]
    split_ifs with hU
    · refine d.chiA_eq_zero_of_not_mem_C_fill fun hmem ↦ ?_
      rcases Set.mem_iUnion.mp hmem with ⟨k, hzk⟩
      have hzk_U : z ∈ U k := d.cc.hU_sup k hzk
      have hkj : k = j := by
        by_contra hne
        exact Set.disjoint_left.mp (d.cc.hU_disj k j hne) hzk_U hU
      exact hz (hkj ▸ hzk)
    · rfl
  -- Each summand `(chi_j j · : ℂ) * L_shift j` is `C^∞` on all of `ℂ`.
  have hterm_cd : ∀ j, ContDiff ℝ (⊤ : ℕ∞) (fun z ↦ (chi_j j z : ℂ) * L_shift j z) := by
    intro j
    rw [contDiff_iff_contDiffAt]
    intro z
    by_cases hzU : z ∈ U j
    · have hL_cd : ContDiffAt ℝ (⊤ : ℕ∞) (L_shift j) z :=
        (((hL_shift_diff j).contDiffOn (hU_open j)).restrict_scalars ℝ).contDiffAt
          ((hU_open j).mem_nhds hzU)
      have hchi_cd : ContDiffAt ℝ (⊤ : ℕ∞) (fun u ↦ (d.chiA u : ℂ)) z :=
        (Complex.ofRealCLM.contDiff.comp d.contDiff_chiA).contDiffAt
      have hev : (fun u ↦ (chi_j j u : ℂ) * L_shift j u) =ᶠ[𝓝 z]
          fun u ↦ (d.chiA u : ℂ) * L_shift j u := by
        filter_upwards [(hU_open j).mem_nhds hzU] with u hu
        simp only [chi_j, hu, ↓reduceIte]
      exact (hchi_cd.mul hL_cd).congr_of_eventuallyEq hev
    · have hzK : z ∈ (K j)ᶜ := fun h ↦ hzU (d.cc.hU_sup j h)
      have hev : (fun u ↦ (chi_j j u : ℂ) * L_shift j u) =ᶠ[𝓝 z] fun _ ↦ (0 : ℂ) := by
        filter_upwards [(hK_closed j).isOpen_compl.mem_nhds hzK] with u hu
        rw [hchi_j_zero_compl j u hu, Complex.ofReal_zero, zero_mul]
      exact contDiffAt_const.congr_of_eventuallyEq hev
  have hsum_cd : ContDiff ℝ (⊤ : ℕ∞) (fun z ↦ ∑ j : Fin d.cc.N, (chi_j j z : ℂ) * L_shift j z) :=
    ContDiff.sum fun j _ ↦ hterm_cd j
  -- Every `z ∈ W_int` lies in `U j` for some `j` and has `d.chiA z = 1`.
  have hW_mem_U_chi : ∀ z ∈ W_int, ∃ j : Fin d.cc.N, z ∈ U j ∧ d.chiA z = 1 := by
    intro z hz
    rcases Set.mem_iUnion.mp hz with ⟨j, hzj⟩
    rcases Set.mem_iUnion₂.mp hzj with ⟨w₀, hw₀, hzdil⟩
    have hsub := d.cc.hT_dilate_sub j w₀ hw₀ hzdil
    rcases Set.mem_iUnion₂.mp hsub with ⟨w, hw, hzw⟩
    have hwC : w ∈ d.cc.cFill j := by
      rw [d.cc.hC_eq j]; exact Finset.mem_union_left _ hw
    exact ⟨j, d.cc.hU_sup j (Set.mem_biUnion hwC hzw), d.chiA_eq_one_of_mem_T_or_A1 j hw hzw⟩
  -- `ball 0 1 ⊆ VOpen d ∪ W_int`.
  have hball_cov : ball (0 : ℂ) 1 ⊆ VOpen d ∪ W_int := by
    intro z hz
    by_cases hzV : z ∈ VOpen d
    · exact Or.inl hzV
    · refine Or.inr ?_
      have hzΩ : z ∈ ⋃ q ∈ d.cc.sOmega, dyadicSquare q.1 q.2 := by
        by_contra hnot; exact hzV ⟨hz, hnot⟩
      rcases Set.mem_iUnion₂.mp hzΩ with ⟨q, hq, hzq⟩
      rw [d.cc.hS_Ω_biUnion] at hq
      rcases Finset.mem_biUnion.mp hq with ⟨j, _, hqT⟩
      rw [← biUnion_subdiv8Square_eq q] at hzq
      rcases Set.mem_iUnion₂.mp hzq with ⟨w, hwq, hzw⟩
      have hwT : w ∈ subdiv8 (d.cc.T j) := Finset.mem_biUnion.mpr ⟨q, hqT, hwq⟩
      exact Set.mem_iUnion.mpr
        ⟨j, Set.mem_biUnion hwT (dyadicSquare_subset_dilateQuarter w.1 w.2 hzw)⟩
  -- On `W_int ∩ U j`, `Ψ₀ = L_shift j`.
  have hΨ₀_eq_L_on_W : ∀ j, ∀ u ∈ W_int ∩ U j, Ψ₀ u = L_shift j u := by
    intro j u ⟨huW, huU⟩
    obtain ⟨_, _, hchi1⟩ := hW_mem_U_chi u huW
    dsimp only [Ψ₀]
    rw [hchi1, sub_self, Complex.ofReal_zero, zero_mul, add_zero]
    rw [Finset.sum_eq_single j]
    · simp only [chi_j, huU, ↓reduceIte, hchi1, Complex.ofReal_one, one_mul]
    · intro k _ hkj
      have huk : u ∉ U k := fun h ↦ Set.disjoint_left.mp (d.cc.hU_disj k j hkj) h huU
      simp only [chi_j, huk, ↓reduceIte, Complex.ofReal_zero, zero_mul]
    · intro hj; exact (hj (Finset.mem_univ j)).elim
  -- On `VOpen d ∩ U j`, `Ψ₀ = Φ + chiA * (L_shift j - Φ)`.
  have hΨ₀_eq_collar : ∀ j, ∀ u ∈ VOpen d ∩ U j,
      Ψ₀ u = Φ u + (d.chiA u : ℂ) * (L_shift j u - Φ u) := by
    intro j u ⟨_, huU⟩
    dsimp only [Ψ₀]
    rw [Finset.sum_eq_single j]
    · simp only [chi_j, huU, ↓reduceIte, Complex.ofReal_sub, Complex.ofReal_one]
      ring
    · intro k _ hkj
      have huk : u ∉ U k := fun h ↦ Set.disjoint_left.mp (d.cc.hU_disj k j hkj) h huU
      simp only [chi_j, huk, ↓reduceIte, Complex.ofReal_zero, zero_mul]
    · intro hj; exact (hj (Finset.mem_univ j)).elim
  -- Outside `K_all`, `Ψ₀ = Φ`.
  have hΨ₀_eq_Φ_out : ∀ u ∈ K_allᶜ, Ψ₀ u = Φ u := by
    intro u hu
    have hchi0 : d.chiA u = 0 := d.chiA_eq_zero_of_not_mem_C_fill fun hmem ↦ hu hmem
    have hsum0 : (∑ j : Fin d.cc.N, (chi_j j u : ℂ) * L_shift j u) = 0 := by
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have huj : u ∈ (K j)ᶜ := fun h ↦ hu (Set.mem_iUnion.mpr ⟨j, h⟩)
      rw [hchi_j_zero_compl j u huj, Complex.ofReal_zero, zero_mul]
    dsimp only [Ψ₀]
    rw [hsum0, hchi0, sub_zero, Complex.ofReal_one, one_mul, zero_add]
  -- Outer annulus `ball 0 1 \ closedBall 0 ((d.r₀ + 1) / 2)` is inside `VOpen d ∩ K_allᶜ`.
  have hAout_sub_V : ball (0 : ℂ) 1 \ closedBall (0 : ℂ) ((d.r₀ + 1) / 2) ⊆ VOpen d := by
    intro z ⟨hz1, hz2⟩
    have hgt : (d.r₀ + 1) / 2 < ‖z‖ := not_le.mp (by simpa [mem_closedBall_zero_iff] using hz2)
    exact outerAnnulus_subset_VOpen d (by linarith [d.hr₀_lt]) (mem_ball_zero_iff.mp hz1)
  have hAout_sub_compl : ball (0 : ℂ) 1 \ closedBall (0 : ℂ) ((d.r₀ + 1) / 2) ⊆ K_allᶜ := by
    intro z ⟨_, hz2⟩ hmem
    rcases Set.mem_iUnion.mp hmem with ⟨j, hzj⟩
    exact hz2 (d.cc.hU_rad j (d.cc.hU_sup j hzj))
  refine ⟨Ψ₀, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- `ContDiffOn ℝ ⊤ Ψ₀ (ball 0 1)`
    intro z hz
    rcases hball_cov hz with hzV | hzW
    · have hΦ_cd : ContDiffAt ℝ (⊤ : ℕ∞) Φ z :=
        ((hΦ_diff.contDiffOn (isOpen_VOpen d)).restrict_scalars ℝ).contDiffAt
          ((isOpen_VOpen d).mem_nhds hzV)
      have h1 : ContDiffAt ℝ (⊤ : ℕ∞) (fun u ↦ ((1 - d.chiA u : ℝ) : ℂ)) z :=
        (Complex.ofRealCLM.contDiff.comp (contDiff_const.sub d.contDiff_chiA)).contDiffAt
      exact (hsum_cd.contDiffAt.add (h1.mul hΦ_cd)).contDiffWithinAt
    · obtain ⟨j, hzU, _⟩ := hW_mem_U_chi z hzW
      have hev : Ψ₀ =ᶠ[𝓝 z] L_shift j := by
        filter_upwards [(hW_open.inter (hU_open j)).mem_nhds ⟨hzW, hzU⟩] with u hu
        exact hΨ₀_eq_L_on_W j u hu
      have hL_cd : ContDiffAt ℝ (⊤ : ℕ∞) (L_shift j) z :=
        (((hL_shift_diff j).contDiffOn (hU_open j)).restrict_scalars ℝ).contDiffAt
          ((hU_open j).mem_nhds hzU)
      exact (hL_cd.congr_of_eventuallyEq hev).contDiffWithinAt
  · -- Local holomorphicity and `exp (Ψ₀ a) = B₁ a` at every `a ∈ A₂`
    intro a ha
    obtain ⟨q, hqΩ, haq⟩ := d.hA₂_sub_Ω a ha
    rw [d.cc.hS_Ω_biUnion] at hqΩ
    rcases Finset.mem_biUnion.mp hqΩ with ⟨j, _, hqT⟩
    have haU : a ∈ U j := d.cc.hK_Ω_sub_U j (Set.mem_biUnion hqT haq)
    have haW : a ∈ W_int := by
      rw [← biUnion_subdiv8Square_eq q] at haq
      rcases Set.mem_iUnion₂.mp haq with ⟨w, hwq, haw⟩
      exact Set.mem_iUnion.mpr ⟨j, Set.mem_biUnion (Finset.mem_biUnion.mpr ⟨q, hqT, hwq⟩)
        (dyadicSquare_subset_dilateQuarter w.1 w.2 haw)⟩
    refine ⟨⟨W_int ∩ U j, hW_open.inter (hU_open j), ⟨haW, haU⟩, ?_⟩, ?_⟩
    · exact ((hL_shift_diff j).mono Set.inter_subset_right).congr fun u hu ↦ hΨ₀_eq_L_on_W j u hu
    · rw [hΨ₀_eq_L_on_W j a ⟨haW, haU⟩, hL_shift_exp j a haU]
  · -- `DifferentiableOn ℂ Ψ₀` on outer annulus
    exact (hΦ_diff.mono hAout_sub_V).congr fun z hz ↦ hΨ₀_eq_Φ_out z (hAout_sub_compl hz)
  · -- Real-part bounds on outer annulus
    intro z hz
    rw [hΨ₀_eq_Φ_out z (hAout_sub_compl hz)]
    exact hΦ_re z (hAout_sub_V hz)
  · -- `dbar Ψ₀ z = 0` for `z ∉ K_A2`
    intro z hz hz_not
    rcases hball_cov hz with hzV | hzW
    · by_cases hUex : ∃ j : Fin d.cc.N, z ∈ U j
      · rcases hUex with ⟨j, hzU⟩
        have hev : Ψ₀ =ᶠ[𝓝 z] fun u ↦ Φ u + (d.chiA u : ℂ) * (L_shift j u - Φ u) := by
          filter_upwards [((isOpen_VOpen d).inter (hU_open j)).mem_nhds ⟨hzV, hzU⟩] with u hu
          exact hΨ₀_eq_collar j u hu
        rw [dbar_congr_of_eventuallyEq hev]
        have hΦd : DifferentiableAt ℂ Φ z :=
          hΦ_diff.differentiableAt ((isOpen_VOpen d).mem_nhds hzV)
        have hLd : DifferentiableAt ℂ (L_shift j) z :=
          (hL_shift_diff j).differentiableAt ((hU_open j).mem_nhds hzU)
        have hchid : DifferentiableAt ℝ d.chiA z :=
          (d.contDiff_chiA.differentiable (by simp)).differentiableAt
        have hsubd : DifferentiableAt ℂ (fun u ↦ L_shift j u - Φ u) z := hLd.sub hΦd
        have hmuld : DifferentiableAt ℝ (fun u ↦ (d.chiA u : ℂ) * (L_shift j u - Φ u)) z :=
          (Complex.ofRealCLM.differentiableAt.comp z hchid).mul (hsubd.restrictScalars ℝ)
        rw [dbar_add (hΦd.restrictScalars ℝ) hmuld, dbar_of_differentiableAt hΦd, zero_add,
          dbar_ofReal_mul hchid hsubd]
        have hfd0 : fderiv ℝ d.chiA z = 0 := by
          by_contra hne
          obtain ⟨j', w, hw, hzw⟩ := d.fderiv_chiA_supp hne
          exact hz_not (Set.mem_iUnion.mpr ⟨j', Set.mem_biUnion hw hzw⟩)
        simp [hfd0]
      · push Not at hUex
        have hzK : z ∈ K_allᶜ := fun hmem ↦ by
          rcases Set.mem_iUnion.mp hmem with ⟨j, hzj⟩
          exact hUex j (d.cc.hU_sup j hzj)
        have hev : Ψ₀ =ᶠ[𝓝 z] Φ := by
          filter_upwards [hK_all_closed.isOpen_compl.mem_nhds hzK] with u hu
          exact hΨ₀_eq_Φ_out u hu
        rw [dbar_congr_of_eventuallyEq hev]
        exact dbar_of_differentiableAt (hΦ_diff.differentiableAt ((isOpen_VOpen d).mem_nhds hzV))
    · obtain ⟨j, hzU, _⟩ := hW_mem_U_chi z hzW
      have hev : Ψ₀ =ᶠ[𝓝 z] L_shift j := by
        filter_upwards [(hW_open.inter (hU_open j)).mem_nhds ⟨hzW, hzU⟩] with u hu
        exact hΨ₀_eq_L_on_W j u hu
      rw [dbar_congr_of_eventuallyEq hev]
      exact dbar_of_differentiableAt ((hL_shift_diff j).differentiableAt ((hU_open j).mem_nhds hzU))
  · -- Pointwise `‖dbar Ψ₀ z‖` bound on `K_A2`
    intro z hz hzA2
    rcases Set.mem_iUnion.mp hzA2 with ⟨j, hzj⟩
    rcases Set.mem_iUnion₂.mp hzj with ⟨w, hw, hzw⟩
    have hzV : z ∈ VOpen d := dyadicSquare_subset_VOpen_of_A2 d j hw hzw
    have hzU : z ∈ U j := d.cc.hU_sup j (Set.mem_biUnion (d.cc.hA2_sub j hw) hzw)
    have hev : Ψ₀ =ᶠ[𝓝 z] fun u ↦ Φ u + (d.chiA u : ℂ) * (L_shift j u - Φ u) := by
      filter_upwards [((isOpen_VOpen d).inter (hU_open j)).mem_nhds ⟨hzV, hzU⟩] with u hu
      exact hΨ₀_eq_collar j u hu
    rw [dbar_congr_of_eventuallyEq hev]
    have hΦd : DifferentiableAt ℂ Φ z := hΦ_diff.differentiableAt ((isOpen_VOpen d).mem_nhds hzV)
    have hLd : DifferentiableAt ℂ (L_shift j) z :=
      (hL_shift_diff j).differentiableAt ((hU_open j).mem_nhds hzU)
    have hchid : DifferentiableAt ℝ d.chiA z :=
      (d.contDiff_chiA.differentiable (by simp)).differentiableAt
    have hmuld : DifferentiableAt ℝ (fun u ↦ (d.chiA u : ℂ) * (L_shift j u - Φ u)) z :=
      (Complex.ofRealCLM.differentiableAt.comp z hchid).mul ((hLd.sub hΦd).restrictScalars ℝ)
    rw [dbar_add (hΦd.restrictScalars ℝ) hmuld, dbar_of_differentiableAt hΦd, zero_add]
    have hcol := hΦ_col j w hw z hzw
    have hre_bd : |(L_shift j z - Φ z).re| ≤ potentialBound δ₀ := by
      have hre : (L_shift j z - Φ z).re = -((Φ z).re - (d.L z).re) := by
        simp [L_shift]
      rw [hre, abs_neg]; exact hcol.1
    have him_bd : |(L_shift j z - Φ z).im| ≤ conjCollarBound δ₀ + Real.pi := by
      have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
      have him : (L_shift j z - Φ z).im =
          -((Φ z).im - (d.L z).im - c j) - (2 * Real.pi) * (c j / (2 * Real.pi) - (m j : ℝ)) := by
        simp only [L_shift, Complex.sub_im, Complex.add_im, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero]
        field_simp [h2pi.ne']
        ring
      have hround : |c j / (2 * Real.pi) - (m j : ℝ)| ≤ 1 / 2 := abs_sub_round _
      calc |(L_shift j z - Φ z).im|
          ≤ |-((Φ z).im - (d.L z).im - c j)| +
              |(2 * Real.pi) * (c j / (2 * Real.pi) - (m j : ℝ))| := by
            rw [him]; exact abs_sub _ _
        _ = |(Φ z).im - (d.L z).im - c j| +
              (2 * Real.pi) * |c j / (2 * Real.pi) - (m j : ℝ)| := by
            rw [abs_neg, abs_mul, abs_of_pos h2pi]
        _ ≤ conjCollarBound δ₀ + (2 * Real.pi) * (1 / 2) :=
            add_le_add hcol.2 (mul_le_mul_of_nonneg_left hround h2pi.le)
        _ = conjCollarBound δ₀ + Real.pi := by ring
    have hjmp : ‖L_shift j z - Φ z‖ ≤ potentialBound δ₀ + conjCollarBound δ₀ + Real.pi := by
      calc ‖L_shift j z - Φ z‖
          ≤ |(L_shift j z - Φ z).re| + |(L_shift j z - Φ z).im| :=
            Complex.norm_le_abs_re_add_abs_im _
        _ ≤ potentialBound δ₀ + (conjCollarBound δ₀ + Real.pi) := add_le_add hre_bd him_bd
        _ = potentialBound δ₀ + conjCollarBound δ₀ + Real.pi := by ring
    have hM_nn : 0 ≤ potentialBound δ₀ + conjCollarBound δ₀ + Real.pi := by
      have h1 := (potentialBound_pos hδ₀0 hδ₀1).le
      have h2 := (conjCollarBound_pos hδ₀0 hδ₀1).le
      linarith [Real.pi_pos]
    calc ‖dbar (fun u ↦ (d.chiA u : ℂ) * (L_shift j u - Φ u)) z‖
        ≤ ‖fderiv ℝ d.chiA z‖ * ‖L_shift j z - Φ z‖ :=
          norm_dbar_ofReal_mul_le hchid (hLd.sub hΦd)
      _ ≤ (C_χ * (2 : ℝ) ^ (contourSubdiv δ₀ + 8) / (1 - ‖z‖)) *
            (potentialBound δ₀ + conjCollarBound δ₀ + Real.pi) :=
          mul_le_mul (hCχ_bd z hz) hjmp (norm_nonneg _)
            (by have := norm_nonneg (fderiv ℝ d.chiA z); linarith [hCχ_bd z hz])
      _ = (C_χ * (2 : ℝ) ^ (contourSubdiv δ₀ + 8) *
            (potentialBound δ₀ + conjCollarBound δ₀ + Real.pi)) / (1 - ‖z‖) := by ring

/-! ### Section 2: Lagrange Interpolant `P` and Smooth Quotient `Q = (Ψ₀ - P) / B₂` -/

/-- Holomorphic Lagrange interpolant `P` matching `Ψ₀` on `A₂` and smooth quotient
`Q = (Ψ₀ - P) / B₂` on `ball 0 1`. -/
private lemma exists_smooth_quotient {u₂ : Circle} {A₂ : Finset ℂ}
    (hA₂ : ∀ a ∈ A₂, ‖a‖ < 1) {r_out K_grad η : ℝ} (hη : 0 < η)
    {K_A2 : Set ℂ} {Ψ₀ : ℂ → ℂ}
    (hΨ₀_cd : ContDiffOn ℝ (⊤ : ℕ∞) Ψ₀ (ball (0 : ℂ) 1))
    (hΨ₀_A₂ : ∀ a ∈ A₂, ∃ U : Set ℂ, IsOpen U ∧ a ∈ U ∧ DifferentiableOn ℂ Ψ₀ U)
    (hΨ₀_out : DifferentiableOn ℂ Ψ₀ (ball (0 : ℂ) 1 \ closedBall (0 : ℂ) r_out))
    (hA₂_in : ∀ a ∈ A₂, ‖a‖ ≤ r_out)
    (hB₂_KA2 : ∀ z ∈ K_A2, η ≤ ‖blaschkeProduct u₂ A₂.val z‖)
    (hdbar_out : ∀ z ∈ ball (0 : ℂ) 1, z ∉ K_A2 → dbar Ψ₀ z = 0)
    (hdbar_in : ∀ z ∈ ball (0 : ℂ) 1, z ∈ K_A2 → ‖dbar Ψ₀ z‖ ≤ K_grad / (1 - ‖z‖)) :
    ∃ P Q : ℂ → ℂ,
      DifferentiableOn ℂ P (ball (0 : ℂ) 1) ∧
      (∀ a ∈ A₂, P a = Ψ₀ a) ∧
      ContDiffOn ℝ (⊤ : ℕ∞) Q (ball (0 : ℂ) 1) ∧
      (∀ z ∈ ball (0 : ℂ) 1, blaschkeProduct u₂ A₂.val z * Q z = Ψ₀ z - P z) ∧
      DifferentiableOn ℂ Q (ball (0 : ℂ) 1 \ closedBall (0 : ℂ) r_out) ∧
      (∀ z ∈ ball (0 : ℂ) 1, z ∉ K_A2 → dbar Q z = 0) ∧
      (∀ z ∈ ball (0 : ℂ) 1, z ∈ K_A2 → ‖dbar Q z‖ ≤ (K_grad / η) / (1 - ‖z‖)) := by
  classical
  let B₂ : ℂ → ℂ := blaschkeProduct u₂ A₂.val
  have hA₂_ms : IsUnitDiscBlaschkeZeros A₂.val :=
    isUnitDiscBlaschkeZeros_iff.mpr fun a ha ↦ hA₂ a (Finset.mem_val.mp ha)
  have hB₂_diff : DifferentiableOn ℂ B₂ (ball (0 : ℂ) 1) :=
    differentiableOn_blaschkeProduct_ball u₂ hA₂_ms
  have hden_ne : ∀ a ∈ A₂, ∀ z ∈ ball (0 : ℂ) 1, 1 - conj a * z ≠ 0 := fun a ha z hz ↦ by
    have hlt : ‖conj a * z‖ < 1 := by
      rw [norm_mul, Complex.norm_conj]
      have h1 : ‖a‖ < 1 := hA₂ a ha
      have h2 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
      nlinarith [norm_nonneg a, norm_nonneg z]
    intro h0
    have heq : conj a * z = 1 := (sub_eq_zero.mp h0).symm
    rw [heq, norm_one] at hlt
    exact lt_irrefl 1 hlt
  -- Reduced Blaschke factor `g a z` satisfying `B₂ z = (z - a) * g a z`.
  let g : ℂ → ℂ → ℂ := fun a z ↦
    (u₂ : ℂ) * (1 - conj a * z)⁻¹ * ∏ b ∈ A₂.erase a, blaschkeFactor b z
  have hg_mul : ∀ a ∈ A₂, ∀ z : ℂ, B₂ z = (z - a) * g a z := by
    intro a ha z
    have hval : A₂.val = a ::ₘ (A₂.erase a).val := by
      have h1 := congrArg Finset.val (Finset.insert_erase ha)
      rw [Finset.insert_val_of_notMem (Finset.notMem_erase a A₂)] at h1
      exact h1.symm
    dsimp only [B₂, g]
    rw [hval, blaschkeProduct_cons, blaschkeFactor_def, blaschkeProduct_def]
    change (z - a) / (1 - conj a * z) * ((u₂ : ℂ) * ∏ b ∈ A₂.erase a, blaschkeFactor b z) = _
    rw [div_eq_mul_inv]
    ring
  have hg_diff : ∀ a ∈ A₂, DifferentiableOn ℂ (g a) (ball (0 : ℂ) 1) := by
    intro a ha
    have h1 : DifferentiableOn ℂ (fun z : ℂ ↦ (1 - conj a * z)⁻¹) (ball (0 : ℂ) 1) :=
      ((differentiableOn_const 1).sub ((differentiableOn_const _).mul differentiableOn_id)).inv
        (hden_ne a ha)
    have hprod : DifferentiableOn ℂ (fun z : ℂ ↦ ∏ b ∈ A₂.erase a, blaschkeFactor b z)
        (ball (0 : ℂ) 1) := by
      refine DifferentiableOn.fun_finsetProd fun b hb ↦ ?_
      have hbA : b ∈ A₂ := Finset.mem_of_mem_erase hb
      refine (differentiableOn_id.sub (differentiableOn_const b)).div
        ((differentiableOn_const 1).sub ((differentiableOn_const _).mul differentiableOn_id))
        (hden_ne b hbA)
    exact ((differentiableOn_const _).mul h1).mul hprod
  have hg_self_ne : ∀ a ∈ A₂, g a a ≠ 0 := by
    intro a ha
    have ha_ball : a ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr (hA₂ a ha)
    dsimp only [g]
    refine mul_ne_zero (mul_ne_zero (Circle.coe_ne_zero u₂) (inv_ne_zero (hden_ne a ha a ha_ball)))
      (Finset.prod_ne_zero_iff.mpr fun b hb ↦ ?_)
    have hba : b ≠ a := (Finset.mem_erase.mp hb).1
    have hbA : b ∈ A₂ := Finset.mem_of_mem_erase hb
    rw [blaschkeFactor_def]
    exact div_ne_zero (sub_ne_zero.mpr hba.symm) (hden_ne b hbA a ha_ball)
  have hg_other_zero : ∀ a ∈ A₂, ∀ b ∈ A₂, b ≠ a → g a b = 0 := by
    intro a ha b hb hba
    dsimp only [g]
    have hprod0 : (∏ c ∈ A₂.erase a, blaschkeFactor c b) = 0 :=
      Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hba, hb⟩) (blaschkeFactor_self b)
    rw [hprod0, mul_zero]
  -- Lagrange interpolant `P`.
  let P : ℂ → ℂ := fun z ↦ ∑ a ∈ A₂, (Ψ₀ a / g a a) * g a z
  have hP_diff : DifferentiableOn ℂ P (ball (0 : ℂ) 1) :=
    DifferentiableOn.fun_sum fun a ha ↦ (differentiableOn_const _).mul (hg_diff a ha)
  have hP_interp : ∀ b ∈ A₂, P b = Ψ₀ b := by
    intro b hb
    dsimp only [P]
    rw [Finset.sum_eq_single b]
    · exact div_mul_cancel₀ _ (hg_self_ne b hb)
    · intro a ha hab
      rw [hg_other_zero a ha b hb hab.symm, mul_zero]
    · intro hnot; exact (hnot hb).elim
  -- Smooth quotient `Q`.
  let Q : ℂ → ℂ := fun z ↦
    if z ∈ A₂ then deriv (fun w ↦ Ψ₀ w - P w) z / g z z else (Ψ₀ z - P z) / B₂ z
  have hB₂_ne_of_notMem : ∀ z ∈ ball (0 : ℂ) 1, z ∉ A₂ → B₂ z ≠ 0 := fun z hz hnot h0 ↦
    hnot (Finset.mem_val.mp ((blaschkeProduct_eq_zero_iff u₂ hA₂_ms hz).mp h0))
  have hB₂_mul_Q : ∀ z ∈ ball (0 : ℂ) 1, B₂ z * Q z = Ψ₀ z - P z := by
    intro z hz
    by_cases hzA : z ∈ A₂
    · have hB0 : B₂ z = 0 :=
        (blaschkeProduct_eq_zero_iff u₂ hA₂_ms hz).mpr (Finset.mem_val.mpr hzA)
      rw [hB0, zero_mul, hP_interp z hzA, sub_self]
    · dsimp only [Q]
      simp only [hzA, ↓reduceIte]
      exact mul_div_cancel₀ _ (hB₂_ne_of_notMem z hz hzA)
  -- Local holomorphicity of `Q` at every `a ∈ A₂`.
  have hQ_diff_at_A₂ : ∀ a ∈ A₂, DifferentiableAt ℂ Q a := by
    intro a ha
    obtain ⟨U, hU_open, haU, hΨ₀_U⟩ := hΨ₀_A₂ a ha
    let V : Set ℂ := (U ∩ ball (0 : ℂ) 1) \ ((A₂.erase a : Finset ℂ) : Set ℂ)
    have hV_open : IsOpen V :=
      (hU_open.inter isOpen_ball).sdiff (Finset.finite_toSet _).isClosed
    have haV : a ∈ V :=
      ⟨⟨haU, mem_ball_zero_iff.mpr (hA₂ a ha)⟩, by simp⟩
    have hV_sub_U : V ⊆ U := fun u hu ↦ hu.1.1
    have hV_sub_ball : V ⊆ ball (0 : ℂ) 1 := fun u hu ↦ hu.1.2
    have hdiff_sub : DifferentiableOn ℂ (fun w ↦ Ψ₀ w - P w) V :=
      (hΨ₀_U.mono hV_sub_U).sub (hP_diff.mono hV_sub_ball)
    have hdslope_diff : DifferentiableOn ℂ (dslope (fun w ↦ Ψ₀ w - P w) a) V :=
      (Complex.differentiableOn_dslope (hV_open.mem_nhds haV)).mpr hdiff_sub
    have hga_ne_V : ∀ u ∈ V, g a u ≠ 0 := by
      intro u hu
      by_cases hua : u = a
      · rw [hua]; exact hg_self_ne a ha
      · have hu_not : u ∉ A₂ :=
          fun huA ↦ hu.2 (Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hua, huA⟩))
        have hBne : B₂ u ≠ 0 := hB₂_ne_of_notMem u (hV_sub_ball hu) hu_not
        rw [hg_mul a ha u] at hBne
        exact right_ne_zero_of_mul hBne
    have hQ_eq_V : ∀ u ∈ V, Q u = dslope (fun w ↦ Ψ₀ w - P w) a u / g a u := by
      intro u hu
      by_cases hua : u = a
      · subst hua
        dsimp only [Q]
        simp only [ha, ↓reduceIte, dslope_same]
      · have hu_not : u ∉ A₂ :=
          fun huA ↦ hu.2 (Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hua, huA⟩))
        dsimp only [Q]
        simp only [hu_not, ↓reduceIte]
        rw [dslope_of_ne _ hua, slope_def_field, hP_interp a ha, sub_self, sub_zero,
          hg_mul a ha u, div_div]
    have hquot_diff : DifferentiableAt ℂ (fun u ↦ dslope (fun w ↦ Ψ₀ w - P w) a u / g a u) a :=
      (hdslope_diff.div (hg_diff a ha |>.mono hV_sub_ball) hga_ne_V).differentiableAt
        (hV_open.mem_nhds haV)
    refine hquot_diff.congr_of_eventuallyEq ?_
    filter_upwards [hV_open.mem_nhds haV] with u hu
    exact hQ_eq_V u hu
  -- Away from `A₂`, `Q = (Ψ₀ - P) / B₂` on the open set `ball 0 1 \ A₂`.
  have hU_compl_open : IsOpen (ball (0 : ℂ) 1 \ (A₂ : Set ℂ)) :=
    isOpen_ball.sdiff (Finset.finite_toSet A₂).isClosed
  have hQ_eq_off_A₂ : ∀ z ∈ ball (0 : ℂ) 1 \ (A₂ : Set ℂ),
      Q =ᶠ[𝓝 z] fun u ↦ (Ψ₀ u - P u) / B₂ u := fun z hz ↦ by
    filter_upwards [hU_compl_open.mem_nhds hz] with u hu
    have hu_not : u ∉ A₂ := by simpa using hu.2
    dsimp only [Q]
    simp only [hu_not, ↓reduceIte]
  refine ⟨P, Q, hP_diff, hP_interp, ?_, hB₂_mul_Q, ?_, ?_, ?_⟩
  · -- `ContDiffOn ℝ ⊤ Q (ball 0 1)`
    intro z hz
    by_cases hzA : z ∈ A₂
    · have hQd := hQ_diff_at_A₂ z hzA
      have hQ_ana : AnalyticAt ℂ Q z := by
        obtain ⟨U, hU_open, haU, hΨ₀_U⟩ := hΨ₀_A₂ z hzA
        let V : Set ℂ := (U ∩ ball (0 : ℂ) 1) \ ((A₂.erase z : Finset ℂ) : Set ℂ)
        have hV_open : IsOpen V :=
          (hU_open.inter isOpen_ball).sdiff (Finset.finite_toSet _).isClosed
        have haV : z ∈ V := ⟨⟨haU, hz⟩, by simp⟩
        have hV_sub_U : V ⊆ U := fun u hu ↦ hu.1.1
        have hV_sub_ball : V ⊆ ball (0 : ℂ) 1 := fun u hu ↦ hu.1.2
        have hdiff_sub : DifferentiableOn ℂ (fun w ↦ Ψ₀ w - P w) V :=
          (hΨ₀_U.mono hV_sub_U).sub (hP_diff.mono hV_sub_ball)
        have hdslope_diff : DifferentiableOn ℂ (dslope (fun w ↦ Ψ₀ w - P w) z) V :=
          (Complex.differentiableOn_dslope (hV_open.mem_nhds haV)).mpr hdiff_sub
        have hga_ne_V : ∀ u ∈ V, g z u ≠ 0 := by
          intro u hu
          by_cases huz : u = z
          · rw [huz]; exact hg_self_ne z hzA
          · have hu_not : u ∉ A₂ :=
              fun huA ↦ hu.2 (Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨huz, huA⟩))
            have hBne := hB₂_ne_of_notMem u (hV_sub_ball hu) hu_not
            rw [hg_mul z hzA u] at hBne
            exact right_ne_zero_of_mul hBne
        have hquot_diff : DifferentiableOn ℂ (fun u ↦ dslope (fun w ↦ Ψ₀ w - P w) z u / g z u) V :=
          hdslope_diff.div ((hg_diff z hzA).mono hV_sub_ball) hga_ne_V
        have hQ_diff_V : DifferentiableOn ℂ Q V := hquot_diff.congr fun u hu ↦ by
          by_cases huz : u = z
          · subst huz; dsimp only [Q]; simp only [hzA, ↓reduceIte, dslope_same]
          · have hu_not : u ∉ A₂ :=
              fun huA ↦ hu.2 (Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨huz, huA⟩))
            dsimp only [Q]; simp only [hu_not, ↓reduceIte]
            rw [dslope_of_ne _ huz, slope_def_field, hP_interp z hzA, sub_self, sub_zero,
              hg_mul z hzA u, div_div]
        exact hQ_diff_V.analyticAt (hV_open.mem_nhds haV)
      exact (hQ_ana.contDiffAt.restrict_scalars ℝ).contDiffWithinAt
    · have hzU : z ∈ ball (0 : ℂ) 1 \ (A₂ : Set ℂ) := ⟨hz, by simpa using hzA⟩
      have hΨ₀_at : ContDiffAt ℝ (⊤ : ℕ∞) Ψ₀ z := hΨ₀_cd.contDiffAt (isOpen_ball.mem_nhds hz)
      have hP_at : ContDiffAt ℝ (⊤ : ℕ∞) P z :=
        ((hP_diff.contDiffOn isOpen_ball).restrict_scalars ℝ).contDiffAt (isOpen_ball.mem_nhds hz)
      have hB₂_inv_diff : DifferentiableOn ℂ (fun u ↦ (B₂ u)⁻¹) (ball (0 : ℂ) 1 \ (A₂ : Set ℂ)) :=
        (hB₂_diff.mono Set.sdiff_subset).inv fun u hu ↦
          hB₂_ne_of_notMem u hu.1 (by simpa using hu.2)
      have hB₂_inv_at : ContDiffAt ℝ (⊤ : ℕ∞) (fun u ↦ (B₂ u)⁻¹) z :=
        ((hB₂_inv_diff.contDiffOn hU_compl_open).restrict_scalars ℝ).contDiffAt
          (hU_compl_open.mem_nhds hzU)
      have hdiv_at : ContDiffAt ℝ (⊤ : ℕ∞) (fun u ↦ (Ψ₀ u - P u) / B₂ u) z := by
        simpa only [div_eq_mul_inv] using (hΨ₀_at.sub hP_at).mul hB₂_inv_at
      exact (hdiv_at.congr_of_eventuallyEq (hQ_eq_off_A₂ z hzU)).contDiffWithinAt
  · -- `DifferentiableOn ℂ Q` on outer annulus
    intro z hz
    have hz_not : z ∉ A₂ := fun hzA ↦
      hz.2 (mem_closedBall_zero_iff.mpr (hA₂_in z hzA))
    have hzU : z ∈ ball (0 : ℂ) 1 \ (A₂ : Set ℂ) := ⟨hz.1, by simpa using hz_not⟩
    have hAout_open : IsOpen (ball (0 : ℂ) 1 \ closedBall (0 : ℂ) r_out) :=
      isOpen_ball.sdiff isClosed_closedBall
    have hdiv_diff : DifferentiableAt ℂ (fun u ↦ (Ψ₀ u - P u) / B₂ u) z :=
      ((hΨ₀_out.differentiableAt (hAout_open.mem_nhds hz)).sub
        (hP_diff.differentiableAt (isOpen_ball.mem_nhds hz.1))).div
        (hB₂_diff.differentiableAt (isOpen_ball.mem_nhds hz.1))
        (hB₂_ne_of_notMem z hz.1 hz_not)
    exact (hdiv_diff.congr_of_eventuallyEq (hQ_eq_off_A₂ z hzU)).differentiableWithinAt
  · -- `dbar Q z = 0` for `z ∉ K_A2`
    intro z hz hz_not
    by_cases hzA : z ∈ A₂
    · exact dbar_of_differentiableAt (hQ_diff_at_A₂ z hzA)
    · have hzU : z ∈ ball (0 : ℂ) 1 \ (A₂ : Set ℂ) := ⟨hz, by simpa using hzA⟩
      rw [dbar_congr_of_eventuallyEq (hQ_eq_off_A₂ z hzU)]
      have hΨ₀d : DifferentiableAt ℝ Ψ₀ z :=
        (hΨ₀_cd.contDiffAt (isOpen_ball.mem_nhds hz)).differentiableAt (by simp)
      have hPd : DifferentiableAt ℂ P z := hP_diff.differentiableAt (isOpen_ball.mem_nhds hz)
      have hB₂d : DifferentiableAt ℂ B₂ z := hB₂_diff.differentiableAt (isOpen_ball.mem_nhds hz)
      have hsubd : DifferentiableAt ℝ (fun u ↦ Ψ₀ u - P u) z :=
        hΨ₀d.sub (hPd.restrictScalars ℝ)
      rw [dbar_div_of_differentiableAt hsubd hB₂d (hB₂_ne_of_notMem z hz hzA),
        dbar_sub hΨ₀d (hPd.restrictScalars ℝ), dbar_of_differentiableAt hPd,
        hdbar_out z hz hz_not, sub_zero, zero_div]
  · -- `‖dbar Q z‖ ≤ (K_grad / η) / (1 - ‖z‖)` on `K_A2`
    intro z hz hzK
    have hB_ge : η ≤ ‖B₂ z‖ := hB₂_KA2 z hzK
    have hB_ne : B₂ z ≠ 0 := norm_pos_iff.mp (hη.trans_le hB_ge)
    have hzA : z ∉ A₂ := fun hmem ↦
      hB_ne ((blaschkeProduct_eq_zero_iff u₂ hA₂_ms hz).mpr (Finset.mem_val.mpr hmem))
    have hzU : z ∈ ball (0 : ℂ) 1 \ (A₂ : Set ℂ) := ⟨hz, by simpa using hzA⟩
    rw [dbar_congr_of_eventuallyEq (hQ_eq_off_A₂ z hzU)]
    have hΨ₀d : DifferentiableAt ℝ Ψ₀ z :=
      (hΨ₀_cd.contDiffAt (isOpen_ball.mem_nhds hz)).differentiableAt (by simp)
    have hPd : DifferentiableAt ℂ P z := hP_diff.differentiableAt (isOpen_ball.mem_nhds hz)
    have hB₂d : DifferentiableAt ℂ B₂ z := hB₂_diff.differentiableAt (isOpen_ball.mem_nhds hz)
    have hsubd : DifferentiableAt ℝ (fun u ↦ Ψ₀ u - P u) z :=
      hΨ₀d.sub (hPd.restrictScalars ℝ)
    rw [dbar_div_of_differentiableAt hsubd hB₂d hB_ne,
      dbar_sub hΨ₀d (hPd.restrictScalars ℝ), dbar_of_differentiableAt hPd, sub_zero, norm_div]
    calc ‖dbar Ψ₀ z‖ / ‖B₂ z‖
        ≤ (K_grad / (1 - ‖z‖)) / η :=
          div_le_div₀ (by have := norm_nonneg (dbar Ψ₀ z); linarith [hdbar_in z hz hzK])
            (hdbar_in z hz hzK) hη hB_ge
      _ = (K_grad / η) / (1 - ‖z‖) := div_right_comm K_grad (1 - ‖z‖) η

/-! ### Section 3: Carleson Polynomial Bound and Maximum Modulus Principle -/

/-- Carleson $L^1$-duality estimate on Laurent moments of `Q` over `sphere 0 r₀'`. -/
private lemma carleson_poly_moment_bound {r₀' C_Q : ℝ} (hr₀'0 : 0 < r₀') (hr₀'1 : r₀' < 1)
    (hCQ_nn : 0 ≤ C_Q) {K_car : ℝ≥0} {K_A2 : Set ℂ} (hKA2_meas : MeasurableSet K_A2)
    (hcar : IsDiskCarlesonWith K_car (invDistAreaMeasure K_A2))
    {Q : ℂ → ℂ} (hQ : ContDiffOn ℝ 1 Q (ball (0 : ℂ) 1))
    (hdbar_zero : ∀ z ∈ ball (0 : ℂ) 1, z ∉ K_A2 → dbar Q z = 0)
    (hdbar_bd : ∀ z ∈ ball (0 : ℂ) 1, z ∈ K_A2 → ‖dbar Q z‖ ≤ C_Q / (1 - ‖z‖))
    (p : Polynomial ℂ) :
    ‖∑ k ∈ p.support, p.coeff k * ((r₀' : ℂ) ^ (k + 1) * ∫ t : UnitAddCircle,
        Q ((r₀' : ℂ) * (AddCircle.toCircle t : ℂ)) * (AddCircle.toCircle t : ℂ) ^ (k + 1))‖ ≤
      (Real.pi⁻¹ * C_Q * (diskCarlesonConst : ℝ) * (K_car : ℝ)) *
        ∫ s : UnitAddCircle, ‖p.eval (AddCircle.toCircle s : ℂ)‖ := by
  have hdbar_cont : ContinuousOn (dbar Q) (ball (0 : ℂ) 1) := by
    have hfderiv_cont : ContinuousOn (fun z ↦ fderiv ℝ Q z) (ball (0 : ℂ) 1) :=
      (hQ.continuousOn_fderivWithin isOpen_ball.uniqueDiffOn le_rfl).congr fun z hz ↦
        (fderivWithin_of_isOpen isOpen_ball hz).symm
    have h1 : ContinuousOn (fun z ↦ fderiv ℝ Q z 1) (ball (0 : ℂ) 1) :=
      (ContinuousLinearMap.apply ℝ ℂ (1 : ℂ)).continuous.comp_continuousOn hfderiv_cont
    have hI : ContinuousOn (fun z ↦ fderiv ℝ Q z I) (ball (0 : ℂ) 1) :=
      (ContinuousLinearMap.apply ℝ ℂ (I : ℂ)).continuous.comp_continuousOn hfderiv_cont
    exact continuousOn_const.mul (h1.add (continuousOn_const.mul hI))
  have hcl_sub : closedBall (0 : ℂ) r₀' ⊆ ball (0 : ℂ) 1 := closedBall_subset_ball hr₀'1
  have hdbar_int_pow : ∀ k : ℕ, IntegrableOn (fun z : ℂ ↦ dbar Q z * z ^ k) (ball (0 : ℂ) r₀') := by
    intro k
    have hcont : ContinuousOn (fun z : ℂ ↦ dbar Q z * z ^ k) (closedBall (0 : ℂ) r₀') :=
      (hdbar_cont.mono hcl_sub).mul (continuous_id.pow k).continuousOn
    exact (hcont.integrableOn_compact (isCompact_closedBall 0 r₀')).mono_set ball_subset_closedBall
  have hsum_eq :
      (∑ k ∈ p.support, p.coeff k * ((r₀' : ℂ) ^ (k + 1) * ∫ t : UnitAddCircle,
          Q ((r₀' : ℂ) * (AddCircle.toCircle t : ℂ)) * (AddCircle.toCircle t : ℂ) ^ (k + 1))) =
        ((Real.pi : ℂ)⁻¹) * ∫ z in ball (0 : ℂ) r₀', dbar Q z * p.eval z := by
    calc (∑ k ∈ p.support, p.coeff k * ((r₀' : ℂ) ^ (k + 1) * ∫ t : UnitAddCircle,
            Q ((r₀' : ℂ) * (AddCircle.toCircle t : ℂ)) * (AddCircle.toCircle t : ℂ) ^ (k + 1)))
        = ∑ k ∈ p.support, p.coeff k *
            (((Real.pi : ℂ)⁻¹) * ∫ z in ball (0 : ℂ) r₀', dbar Q z * z ^ k) := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [unitAddCircle_integral_mul_pow_eq_dbar_ball hr₀'0 hr₀'1 hQ k]
      _ = ((Real.pi : ℂ)⁻¹) * ∑ k ∈ p.support,
            ∫ z in ball (0 : ℂ) r₀', p.coeff k * (dbar Q z * z ^ k) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [integral_const_mul]; ring
      _ = ((Real.pi : ℂ)⁻¹) *
            ∫ z in ball (0 : ℂ) r₀', ∑ k ∈ p.support, p.coeff k * (dbar Q z * z ^ k) := by
          congr 1
          exact (integral_finsetSum p.support fun k _ ↦ (hdbar_int_pow k).const_mul _).symm
      _ = ((Real.pi : ℂ)⁻¹) * ∫ z in ball (0 : ℂ) r₀', dbar Q z * p.eval z := by
          congr 1
          refine setIntegral_congr_fun measurableSet_ball fun z _ ↦ ?_
          rw [Polynomial.eval_eq_sum, Polynomial.sum_def, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ by ring
  -- Convert the `ball 0 r₀'` norm integral to `lintegral` and apply Carleson H¹ bound.
  have hp_meas : Measurable (fun z : ℂ ↦ ‖p.eval z‖ₑ) :=
    p.continuous.eNorm.measurable
  have hw_meas : Measurable (fun z : ℂ ↦ ENNReal.ofReal (1 / (1 - ‖z‖))) :=
    ENNReal.continuous_ofReal.measurable.comp
      (measurable_const.div (measurable_const.sub continuous_norm.measurable))
  have hlint_le :
      (∫⁻ z in ball (0 : ℂ) r₀', ‖dbar Q z * p.eval z‖ₑ) ≤
        ENNReal.ofReal C_Q *
          ((diskCarlesonConst : ℝ≥0∞) * (K_car : ℝ≥0∞) *
            ∫⁻ s : UnitAddCircle, ‖p.eval (AddCircle.toCircle s : ℂ)‖ₑ) := by
    have hcar_h1 := lintegral_norm_le_carleson_h1 hcar (R := 2) (by norm_num)
      p.differentiable.differentiableOn
    have hwd : (∫⁻ z in ball (0 : ℂ) 1, ‖p.eval z‖ₑ ∂(invDistAreaMeasure K_A2)) =
        ∫⁻ z in ball (0 : ℂ) 1 ∩ K_A2,
          ENNReal.ofReal (1 / (1 - ‖z‖)) * ‖p.eval z‖ₑ := by
      simp only [invDistAreaMeasure_def]
      rw [← lintegral_indicator measurableSet_ball,
        lintegral_withDensity_eq_lintegral_mul₀ hw_meas.aemeasurable
          (hp_meas.indicator measurableSet_ball).aemeasurable]
      have hrhs : (∫⁻ z in ball (0 : ℂ) 1 ∩ K_A2,
            ENNReal.ofReal (1 / (1 - ‖z‖)) * ‖p.eval z‖ₑ) =
          ∫⁻ z in K_A2, (ball (0 : ℂ) 1).indicator
            (fun u ↦ ENNReal.ofReal (1 / (1 - ‖u‖)) * ‖p.eval u‖ₑ) z := by
        rw [← Measure.restrict_restrict measurableSet_ball,
          ← lintegral_indicator measurableSet_ball]
      rw [hrhs]
      refine lintegral_congr fun z ↦ ?_
      by_cases hz : z ∈ ball (0 : ℂ) 1 <;> simp [hz]
    have hpt : ∀ z ∈ ball (0 : ℂ) r₀', ‖dbar Q z * p.eval z‖ₑ ≤
        (ball (0 : ℂ) 1 ∩ K_A2).indicator
          (fun u ↦ ENNReal.ofReal C_Q * (ENNReal.ofReal (1 / (1 - ‖u‖)) * ‖p.eval u‖ₑ)) z := by
      intro z hz
      have hz1 : z ∈ ball (0 : ℂ) 1 := ball_subset_ball hr₀'1.le hz
      by_cases hzK : z ∈ K_A2
      · have hz_in : z ∈ ball (0 : ℂ) 1 ∩ K_A2 := ⟨hz1, hzK⟩
        rw [Set.indicator_of_mem hz_in, eNorm_mul]
        have h1 : ‖dbar Q z‖ₑ ≤ ENNReal.ofReal (C_Q * (1 / (1 - ‖z‖))) := by
          rw [← ofReal_norm]
          exact ENNReal.ofReal_le_ofReal (by simpa [div_eq_mul_inv] using hdbar_bd z hz1 hzK)
        rw [ENNReal.ofReal_mul hCQ_nn] at h1
        calc ‖dbar Q z‖ₑ * ‖p.eval z‖ₑ
            ≤ (ENNReal.ofReal C_Q * ENNReal.ofReal (1 / (1 - ‖z‖))) * ‖p.eval z‖ₑ :=
              mul_le_mul_of_nonneg_right h1 zero_le
          _ = ENNReal.ofReal C_Q * (ENNReal.ofReal (1 / (1 - ‖z‖)) * ‖p.eval z‖ₑ) := mul_assoc _ _ _
      · rw [hdbar_zero z hz1 hzK, zero_mul, eNorm_zero]; exact zero_le
    calc (∫⁻ z in ball (0 : ℂ) r₀', ‖dbar Q z * p.eval z‖ₑ)
        ≤ ∫⁻ z in ball (0 : ℂ) r₀',
            (ball (0 : ℂ) 1 ∩ K_A2).indicator
              (fun u ↦ ENNReal.ofReal C_Q *
                (ENNReal.ofReal (1 / (1 - ‖u‖)) * ‖p.eval u‖ₑ)) z :=
          setLIntegral_mono_ae' measurableSet_ball (Filter.Eventually.of_forall hpt)
      _ ≤ ∫⁻ z, (ball (0 : ℂ) 1 ∩ K_A2).indicator
            (fun u ↦ ENNReal.ofReal C_Q *
              (ENNReal.ofReal (1 / (1 - ‖u‖)) * ‖p.eval u‖ₑ)) z :=
          setLIntegral_le_lintegral _ _
      _ = ∫⁻ z in ball (0 : ℂ) 1 ∩ K_A2,
            ENNReal.ofReal C_Q * (ENNReal.ofReal (1 / (1 - ‖z‖)) * ‖p.eval z‖ₑ) :=
          lintegral_indicator (measurableSet_ball.inter hKA2_meas) _
      _ = ENNReal.ofReal C_Q * ∫⁻ z in ball (0 : ℂ) 1 ∩ K_A2,
            ENNReal.ofReal (1 / (1 - ‖z‖)) * ‖p.eval z‖ₑ :=
          lintegral_const_mul _ (hw_meas.mul hp_meas)
      _ = ENNReal.ofReal C_Q * ∫⁻ z in ball (0 : ℂ) 1, ‖p.eval z‖ₑ ∂(invDistAreaMeasure K_A2) := by
          rw [hwd]
      _ ≤ ENNReal.ofReal C_Q * ((diskCarlesonConst : ℝ≥0∞) * (K_car : ℝ≥0∞) *
            ∫⁻ s : UnitAddCircle, ‖p.eval (AddCircle.toCircle s : ℂ)‖ₑ) :=
          mul_le_mul_of_nonneg_left hcar_h1 zero_le
  -- Convert back to `ℝ`.
  have hp_bdry_cont : Continuous (fun s : UnitAddCircle ↦ ‖p.eval (AddCircle.toCircle s : ℂ)‖) :=
    (p.continuous.comp (continuous_subtype_val.comp AddCircle.continuous_toCircle)).norm
  have hp_bdry_int : Integrable (fun s : UnitAddCircle ↦ ‖p.eval (AddCircle.toCircle s : ℂ)‖) :=
    hp_bdry_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hlint_bdry_eq :
      (∫⁻ s : UnitAddCircle, ‖p.eval (AddCircle.toCircle s : ℂ)‖ₑ).toReal =
        ∫ s : UnitAddCircle, ‖p.eval (AddCircle.toCircle s : ℂ)‖ := by
    rw [integral_eq_lintegral_of_nonneg_ae
      (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) hp_bdry_cont.aestronglyMeasurable]
    congr 1
    exact lintegral_congr fun s ↦ (ofReal_norm _).symm
  have hlint_bdry_lt_top : (∫⁻ s : UnitAddCircle, ‖p.eval (AddCircle.toCircle s : ℂ)‖ₑ) < ⊤ := by
    have heq : (∫⁻ s : UnitAddCircle, ‖p.eval (AddCircle.toCircle s : ℂ)‖ₑ) =
        ∫⁻ s : UnitAddCircle, ‖‖p.eval (AddCircle.toCircle s : ℂ)‖‖ₑ :=
      lintegral_congr fun s ↦ (eNorm_norm _).symm
    rw [heq]
    exact hp_bdry_int.hasFiniteIntegral
  have hprod_ne_top :
      ENNReal.ofReal C_Q * ((diskCarlesonConst : ℝ≥0∞) * (K_car : ℝ≥0∞) *
        ∫⁻ s : UnitAddCircle, ‖p.eval (AddCircle.toCircle s : ℂ)‖ₑ) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.coe_ne_top)
        hlint_bdry_lt_top.ne)
  have hdbar_p_cont : ContinuousOn (fun z : ℂ ↦ ‖dbar Q z * p.eval z‖) (closedBall (0 : ℂ) r₀') :=
    ((hdbar_cont.mono hcl_sub).mul p.continuous.continuousOn).norm
  have hint_ball_eq : (∫ z in ball (0 : ℂ) r₀', ‖dbar Q z * p.eval z‖) =
      (∫⁻ z in ball (0 : ℂ) r₀', ‖dbar Q z * p.eval z‖ₑ).toReal := by
    rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
      ((hdbar_p_cont.mono ball_subset_closedBall).aestronglyMeasurable measurableSet_ball)]
    congr 1
    exact lintegral_congr fun z ↦ ofReal_norm _
  have hreal_bd : (∫ z in ball (0 : ℂ) r₀', ‖dbar Q z * p.eval z‖) ≤
      C_Q * (diskCarlesonConst : ℝ) * (K_car : ℝ) *
        ∫ s : UnitAddCircle, ‖p.eval (AddCircle.toCircle s : ℂ)‖ := by
    rw [hint_ball_eq]
    have hto := ENNReal.toReal_mono hprod_ne_top hlint_le
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hCQ_nn,
      ENNReal.coe_toReal, ENNReal.coe_toReal, hlint_bdry_eq] at hto
    linarith
  rw [hsum_eq, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
  calc Real.pi⁻¹ * ‖∫ z in ball (0 : ℂ) r₀', dbar Q z * p.eval z‖
      ≤ Real.pi⁻¹ * ∫ z in ball (0 : ℂ) r₀', ‖dbar Q z * p.eval z‖ :=
        mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (by positivity)
    _ ≤ Real.pi⁻¹ * (C_Q * (diskCarlesonConst : ℝ) * (K_car : ℝ) *
          ∫ s : UnitAddCircle, ‖p.eval (AddCircle.toCircle s : ℂ)‖) :=
        mul_le_mul_of_nonneg_left hreal_bd (by positivity)
    _ = (Real.pi⁻¹ * C_Q * (diskCarlesonConst : ℝ) * (K_car : ℝ)) *
          ∫ s : UnitAddCircle, ‖p.eval (AddCircle.toCircle s : ℂ)‖ := by ring

/-- Maximum modulus principle on concentric disks `r ↑ 1⁻`: if `W` is holomorphic on `ball 0 1`
and `|(W w).re| ≤ M_tot + C_tail * (1 - ‖w‖ ^ 2)` on `{r₁ ≤ ‖w‖ < 1}`, then
`(Real.exp M_tot)⁻¹ ≤ ‖Complex.exp (W z)‖ ≤ Real.exp M_tot` on all of `ball 0 1`. -/
private lemma norm_exp_bounds_of_annulus_re {W : ℂ → ℂ} {r₁ M_tot C_tail : ℝ}
    (hr₁1 : r₁ < 1) (hW : DifferentiableOn ℂ W (ball (0 : ℂ) 1))
    (hre : ∀ w ∈ ball (0 : ℂ) 1, r₁ ≤ ‖w‖ → |(W w).re| ≤ M_tot + C_tail * (1 - ‖w‖ ^ 2))
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    ‖Complex.exp (W z)‖ ≤ Real.exp M_tot ∧ (Real.exp M_tot)⁻¹ ≤ ‖Complex.exp (W z)‖ := by
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  set ρ₀ : ℝ := max (max ‖z‖ r₁) 0
  have hρ₀_nn : 0 ≤ ρ₀ := le_max_right _ _
  have hρ₀_lt1 : ρ₀ < 1 := max_lt (max_lt hz1 hr₁1) zero_lt_one
  have hmax_mod : ∀ (s : ℝ), ∀ (f : ℂ → ℂ), DifferentiableOn ℂ f (ball (0 : ℂ) 1) →
      (∀ w ∈ ball (0 : ℂ) 1, r₁ ≤ ‖w‖ → ‖f w‖ ≤ Real.exp (M_tot + C_tail * (1 - ‖w‖ ^ 2))) →
      ‖f z‖ ≤ Real.exp M_tot := by
    intro _ f hf hfb
    let r : ℕ → ℝ := fun n ↦ 1 - (1 - ρ₀) / ((n : ℝ) + 2)
    have hr_step : ∀ n : ℕ, ‖f z‖ ≤ Real.exp (M_tot + C_tail * (1 - (r n) ^ 2)) := by
      intro n
      have hden : (2 : ℝ) ≤ (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      have hfrac_pos : 0 < (1 - ρ₀) / ((n : ℝ) + 2) := div_pos (by linarith) (by linarith)
      have hfrac_lt : (1 - ρ₀) / ((n : ℝ) + 2) < 1 - ρ₀ := by
        rw [div_lt_iff₀ (by linarith)]; nlinarith
      have hr_gt : ρ₀ < r n := by dsimp only [r]; linarith
      have hr_lt1 : r n < 1 := by dsimp only [r]; linarith
      have hr_pos : 0 < r n := hρ₀_nn.trans_lt hr_gt
      have hcl_sub : closedBall (0 : ℂ) (r n) ⊆ ball (0 : ℂ) 1 := closedBall_subset_ball hr_lt1
      have hdiff : DiffContOnCl ℂ f (ball (0 : ℂ) (r n)) := by
        refine ⟨hf.mono (ball_subset_ball hr_lt1.le), ?_⟩
        rw [closure_ball 0 hr_pos.ne']
        exact hf.continuousOn.mono hcl_sub
      have hfront : ∀ w ∈ frontier (ball (0 : ℂ) (r n)),
          ‖f w‖ ≤ Real.exp (M_tot + C_tail * (1 - (r n) ^ 2)) := by
        intro w hw
        rw [frontier_ball (0 : ℂ) hr_pos.ne', mem_sphere_zero_iff_norm] at hw
        have hwr₁ : r₁ ≤ ‖w‖ := by
          rw [hw]; exact ((le_max_right ‖z‖ r₁).trans (le_max_left _ _)).trans hr_gt.le
        have h := hfb w (mem_ball_zero_iff.mpr (by rw [hw]; exact hr_lt1)) hwr₁
        rwa [hw] at h
      have hz_cl : z ∈ closure (ball (0 : ℂ) (r n)) := by
        rw [closure_ball 0 hr_pos.ne', mem_closedBall_zero_iff]
        exact ((le_max_left ‖z‖ r₁).trans (le_max_left _ _)).trans hr_gt.le
      exact Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hdiff hfront hz_cl
    have hr_lim : Tendsto r atTop (𝓝 1) := by
      have h0 : Tendsto (fun n : ℕ ↦ (1 - ρ₀) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa using tendsto_const_nhds.sub h0
    have hexp_lim : Tendsto (fun n : ℕ ↦ Real.exp (M_tot + C_tail * (1 - (r n) ^ 2)))
        atTop (𝓝 (Real.exp M_tot)) := by
      have hcont : Continuous (fun x : ℝ ↦ Real.exp (M_tot + C_tail * (1 - x ^ 2))) := by
        fun_prop
      have h1 : Tendsto (fun n : ℕ ↦ Real.exp (M_tot + C_tail * (1 - (r n) ^ 2)))
          atTop (𝓝 (Real.exp (M_tot + C_tail * (1 - (1 : ℝ) ^ 2)))) :=
        (hcont.tendsto 1).comp hr_lim
      simpa using h1
    exact ge_of_tendsto' hexp_lim hr_step
  have hpos_bd : ‖Complex.exp (W z)‖ ≤ Real.exp M_tot := by
    refine hmax_mod 0 (fun w ↦ Complex.exp (W w))
      (Complex.differentiable_exp.comp_differentiableOn hW) fun w hw hwr₁ ↦ ?_
    rw [Complex.norm_exp]
    exact Real.exp_le_exp.mpr ((le_abs_self _).trans (hre w hw hwr₁))
  have hneg_bd : ‖Complex.exp (-W z)‖ ≤ Real.exp M_tot := by
    refine hmax_mod 0 (fun w ↦ Complex.exp (-W w))
      (Complex.differentiable_exp.comp_differentiableOn hW.neg) fun w hw hwr₁ ↦ ?_
    rw [Complex.norm_exp, Complex.neg_re]
    exact Real.exp_le_exp.mpr ((neg_le_abs _).trans (hre w hw hwr₁))
  refine ⟨hpos_bd, ?_⟩
  have hmul1 : ‖Complex.exp (W z)‖ * ‖Complex.exp (-W z)‖ = 1 := by
    rw [← norm_mul, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, norm_one]
  have hpos_exp : 0 < Real.exp M_tot := Real.exp_pos M_tot
  rw [inv_le_iff_one_le_mul₀ hpos_exp]
  nlinarith [norm_nonneg (Complex.exp (W z))]

/-! ### Section 4: Finite Blaschke Unit Interpolation and Main Theorem -/

/-- Core finite Blaschke invertible interpolation theorem: for every `δ > 0`, there exists a
uniform constant `C ≥ 1` depending only on `δ` such that every corona pair of finite Blaschke
products `(B₁, B₂)` with simple zeros `A₂` of `B₂` admits `G ∈ HInftyBanachAlg (ball 0 1)` with
`‖G‖ ≤ C`, `C⁻¹ ≤ ‖G z‖` on `ball 0 1`, and `G a = B₁ a` for all `a ∈ A₂`. -/
private theorem finiteBlaschke_unit_interp :
    ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, 1 ≤ C ∧
      ∀ (u₁ u₂ : Circle) (A₁ : Multiset ℂ) (A₂ : Finset ℂ),
        (∀ a ∈ A₁, ‖a‖ < 1) → ∀ (hA₂ : ∀ a ∈ A₂, ‖a‖ < 1),
        (∀ z ∈ ball (0 : ℂ) 1,
          δ ≤ ‖blaschkeProduct u₁ A₁ z‖ + ‖blaschkeProduct u₂ A₂.val z‖) →
        ∃ G : HInftyBanachAlg (ball (0 : ℂ) 1),
          ‖G‖ ≤ C ∧
          (∀ z : ball (0 : ℂ) 1, C⁻¹ ≤ ‖G.1 z‖) ∧
          ∀ (a : ℂ) (ha : a ∈ A₂),
            G.1 ⟨a, mem_ball_zero_iff.mpr (hA₂ a ha)⟩ = blaschkeProduct u₁ A₁ a := by
  intro δ hδ
  obtain ⟨C_χ, hCχ_pos, hCχ_all⟩ := CarlesonContour.exists_norm_fderiv_chiA_le
  set δ₀ : ℝ := min δ 1
  have hδ₀0 : 0 < δ₀ := lt_min hδ zero_lt_one
  have hδ₀1 : δ₀ ≤ 1 := min_le_right _ _
  have hδ₀_le : δ₀ ≤ δ := min_le_left _ _
  have hPB_pos : 0 < potentialBound δ₀ := potentialBound_pos hδ₀0 hδ₀1
  have hCB_pos : 0 < conjCollarBound δ₀ := conjCollarBound_pos hδ₀0 hδ₀1
  have hlog_pos : 0 < Real.log (4 / δ₀) := Real.log_pos (by rw [one_lt_div hδ₀0]; linarith)
  have hη_pos : 0 < contourEps1 δ₀ / 4 := div_pos (contourEps1_pos hδ₀0) (by norm_num)
  let M_jmp : ℝ := potentialBound δ₀ + conjCollarBound δ₀ + Real.pi
  let K_grad : ℝ := C_χ * (2 : ℝ) ^ (contourSubdiv δ₀ + 8) * M_jmp
  let C_Q : ℝ := K_grad / (contourEps1 δ₀ / 4)
  let M_car : ℝ := Real.pi⁻¹ * C_Q * (diskCarlesonConst : ℝ) * (contourCarlesonConst δ₀ : ℝ)
  let M_tot : ℝ := max (Real.log (4 / δ₀)) (potentialBound δ₀) + 2 * M_car
  let C : ℝ := Real.exp M_tot
  have hMjmp_nn : 0 ≤ M_jmp := by dsimp [M_jmp]; linarith [Real.pi_pos]
  have hKgrad_nn : 0 ≤ K_grad := by dsimp [K_grad]; positivity
  have hCQ_nn : 0 ≤ C_Q := div_nonneg hKgrad_nn hη_pos.le
  have hMcar_nn : 0 ≤ M_car := by dsimp [M_car]; positivity
  have hMtot_nn : 0 ≤ M_tot := by
    dsimp [M_tot]; linarith [le_max_left (Real.log (4 / δ₀)) (potentialBound δ₀)]
  refine ⟨C, Real.one_le_exp hMtot_nn, fun u₁ u₂ A₁ A₂ hA₁ hA₂ hcor ↦ ?_⟩
  have hcor' : ∀ z ∈ ball (0 : ℂ) 1,
      δ₀ ≤ ‖blaschkeProduct u₁ A₁ z‖ + ‖blaschkeProduct u₂ A₂.val z‖ :=
    fun z hz ↦ hδ₀_le.trans (hcor z hz)
  obtain ⟨d⟩ := exists_carlesonContourData hδ₀0 hδ₀1 u₁ u₂ hA₁ hA₂ hcor'
  let K_A2 : Set ℂ := ⋃ j : Fin d.cc.N, ⋃ w ∈ d.cc.A2 j, dyadicSquare w.1 w.2
  have hKA2_closed : IsClosed K_A2 :=
    isClosed_iUnion_of_finite fun j ↦
      ((d.cc.A2 j).isCompact_biUnion fun w _ ↦ isCompact_dyadicSquare w.1 w.2).isClosed
  -- Step 1: Smooth glued logarithm `Ψ₀`.
  obtain ⟨Ψ₀, hΨ₀_cd, hΨ₀_A₂, hΨ₀_out, hΨ₀_re, hΨ₀_dbar0, hΨ₀_dbar_bd⟩ :=
    exists_smooth_glue hδ₀0 hδ₀1 hA₁ hA₂ hcor' d (hCχ_all d)
  -- Step 2: Lagrange interpolant `P` and smooth quotient `Q = (Ψ₀ - P) / B₂`.
  let r_out : ℝ := (d.r₀ + 1) / 2
  have hA₂_in : ∀ a ∈ A₂, ‖a‖ ≤ r_out := fun a ha ↦ by
    obtain ⟨q, hq, haq⟩ := d.hA₂_sub_Ω a ha
    have h1 := d.cc.hS_Ω_rad q hq a haq
    dsimp [r_out]; linarith [d.hr₀_lt]
  have hB₂_KA2 : ∀ z ∈ K_A2, contourEps1 δ₀ / 4 ≤ ‖blaschkeProduct u₂ A₂.val z‖ := by
    intro z hz
    rcases Set.mem_iUnion.mp hz with ⟨j, hzj⟩
    rcases Set.mem_iUnion₂.mp hzj with ⟨w, hw, hzw⟩
    exact d.hB₂_A2 j w hw z hzw
  obtain ⟨P, Q, hP_diff, hP_interp, hQ_cd, hB₂_Q, hQ_out, hQ_dbar0, hQ_dbar_bd⟩ :=
    exists_smooth_quotient hA₂ hη_pos hΨ₀_cd (fun a ha ↦ (hΨ₀_A₂ a ha).1) hΨ₀_out hA₂_in
      hB₂_KA2 hΨ₀_dbar0 hΨ₀_dbar_bd
  -- Step 3: Carleson polynomial duality and holomorphic annulus correction `F`.
  let r₀' : ℝ := (5 + 3 * d.r₀) / 8
  let r₁ : ℝ := (3 + d.r₀) / 4
  have hrout_pos : 0 < r_out := by dsimp [r_out]; linarith [d.hr₀_nonneg]
  have h01 : r_out < r₀' := by dsimp [r_out, r₀']; linarith [d.hr₀_lt]
  have h12 : r₀' < r₁ := by dsimp [r₀', r₁]; linarith [d.hr₀_lt]
  have h21 : r₁ < 1 := by dsimp [r₁]; linarith [d.hr₀_lt]
  have hr₀'0 : 0 < r₀' := hrout_pos.trans h01
  have hr₀'1 : r₀' < 1 := h12.trans h21
  let b : ℕ → ℂ := fun k ↦ (r₀' : ℂ) ^ k * ∫ t : UnitAddCircle,
    Q ((r₀' : ℂ) * (AddCircle.toCircle t : ℂ)) * (AddCircle.toCircle t : ℂ) ^ k
  have hpoly_bd : ∀ p : Polynomial ℂ,
      ‖∑ k ∈ p.support, p.coeff k * b (k + 1)‖ ≤
        M_car * ∫ s : UnitAddCircle, ‖p.eval (AddCircle.toCircle s : ℂ)‖ := fun p ↦
    carleson_poly_moment_bound hr₀'0 hr₀'1 hCQ_nn hKA2_closed.measurableSet d.hcar
      (hQ_cd.of_le (by simp)) hQ_dbar0 hQ_dbar_bd p
  obtain ⟨h₁, hh₁_meas, hh₁_bd, hmom⟩ := exists_linfty_rep_of_poly_bound hMcar_nn b hpoly_bd
  obtain ⟨F, C_tail, _, hF_diff, hQF_bd⟩ :=
    exists_holomorphic_correction_of_annulus hrout_pos h01 h12 h21 (by linarith) hQ_out
      hh₁_meas hh₁_bd hmom
  -- Step 4: Holomorphic logarithm `W = P + B₂ * F` and exponential interpolant `G = exp ∘ W`.
  let B₂ : ℂ → ℂ := blaschkeProduct u₂ A₂.val
  have hA₂_ms : IsUnitDiscBlaschkeZeros A₂.val :=
    isUnitDiscBlaschkeZeros_iff.mpr fun a ha ↦ hA₂ a (Finset.mem_val.mp ha)
  have hB₂_diff : DifferentiableOn ℂ B₂ (ball (0 : ℂ) 1) :=
    differentiableOn_blaschkeProduct_ball u₂ hA₂_ms
  let W : ℂ → ℂ := fun z ↦ P z + B₂ z * F z
  have hW_diff : DifferentiableOn ℂ W (ball (0 : ℂ) 1) :=
    hP_diff.add (hB₂_diff.mul hF_diff)
  have hW_re_out : ∀ w ∈ ball (0 : ℂ) 1, r₁ ≤ ‖w‖ →
      |(W w).re| ≤ M_tot + C_tail * (1 - ‖w‖ ^ 2) := by
    intro w hw hwr₁
    have hw_out : w ∈ ball (0 : ℂ) 1 \ closedBall (0 : ℂ) r_out :=
      ⟨hw, fun h ↦ by linarith [mem_closedBall_zero_iff.mp h]⟩
    have hW_sub : W w - Ψ₀ w = -(B₂ w * (Q w - F w)) := by
      have h1 := hB₂_Q w hw
      dsimp only [W, B₂] at h1 ⊢
      linear_combination h1
    have hB₂_le1 : ‖B₂ w‖ ≤ 1 := norm_blaschkeProduct_le_one u₂ hA₂_ms hw
    have hdiff_bd : ‖W w - Ψ₀ w‖ ≤ 2 * M_car + C_tail * (1 - ‖w‖ ^ 2) := by
      rw [hW_sub, norm_neg, norm_mul]
      calc ‖B₂ w‖ * ‖Q w - F w‖
          ≤ 1 * ‖Q w - F w‖ := mul_le_mul_of_nonneg_right hB₂_le1 (norm_nonneg _)
        _ = ‖Q w - F w‖ := one_mul _
        _ ≤ 2 * M_car + C_tail * (1 - ‖w‖ ^ 2) := hQF_bd w hw hwr₁
    have hΨ_abs : |(Ψ₀ w).re| ≤ max (Real.log (4 / δ₀)) (potentialBound δ₀) := by
      have hre := hΨ₀_re w hw_out
      exact abs_le.mpr ⟨by linarith [le_max_left (Real.log (4 / δ₀)) (potentialBound δ₀)],
        hre.2.trans (le_max_right _ _)⟩
    have hre_diff : |(W w).re - (Ψ₀ w).re| ≤ ‖W w - Ψ₀ w‖ := by
      simpa only [Complex.sub_re] using Complex.abs_re_le_norm (W w - Ψ₀ w)
    have htri : |(W w).re| ≤ |(Ψ₀ w).re| + |(W w).re - (Ψ₀ w).re| := by
      have := abs_add_le (Ψ₀ w).re ((W w).re - (Ψ₀ w).re)
      rwa [add_sub_cancel] at this
    dsimp only [M_tot]
    linarith
  have hexp_bds : ∀ z ∈ ball (0 : ℂ) 1,
      ‖Complex.exp (W z)‖ ≤ C ∧ C⁻¹ ≤ ‖Complex.exp (W z)‖ := fun z hz ↦
    norm_exp_bounds_of_annulus_re h21 hW_diff hW_re_out hz
  have hG_bh : IsBoundedHolomorphicOn (ball (0 : ℂ) 1) (fun z ↦ Complex.exp (W z)) :=
    isBoundedHolomorphicOn_iff.mpr
      ⟨Complex.differentiable_exp.comp_differentiableOn hW_diff, C, (Real.exp_pos M_tot).le,
        fun z hz ↦ (hexp_bds z hz).1⟩
  let G : HInftyBanachAlg (ball (0 : ℂ) 1) := toHInftyBanachAlg hG_bh
  refine ⟨G, ?_, fun z ↦ (hexp_bds z.1 z.2).2, fun a ha ↦ ?_⟩
  · change ‖G.1‖ ≤ C
    exact (BoundedContinuousFunction.norm_le (Real.exp_pos M_tot).le).mpr
      fun z ↦ (hexp_bds z.1 z.2).1
  · change Complex.exp (W a) = blaschkeProduct u₁ A₁ a
    have ha_ball : a ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr (hA₂ a ha)
    have hB0 : B₂ a = 0 :=
      (blaschkeProduct_eq_zero_iff u₂ hA₂_ms ha_ball).mpr (Finset.mem_val.mpr ha)
    have hWa : W a = Ψ₀ a := by dsimp only [W]; rw [hB0, zero_mul, add_zero, hP_interp a ha]
    rw [hWa]
    exact (hΨ₀_A₂ a ha).2

/-- **Treil's Stable-Rank Theorem (pure-proof under standard Lean axioms)**: unconditional proof
of the canonical
`Complex.treil_stableRank_ball` statement. -/
public theorem treil_stableRank_ball_proved {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ f₁ f₂ : HInftyBanachAlg (ball (0 : ℂ) 1),
        ‖f₁‖ ≤ 1 → ‖f₂‖ ≤ 1 → coronaPairInf f₁ f₂ = δ →
        Ring.HasBoundedUnitBezoutSolution C f₁ f₂ :=
  treilStableRankTheorem_of_finiteBlaschke finiteBlaschke_unit_interp δ hδ

end Complex
