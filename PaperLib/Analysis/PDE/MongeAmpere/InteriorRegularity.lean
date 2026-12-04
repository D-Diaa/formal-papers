module

public import PaperLib.Analysis.PDE.MongeAmpere.HessianSpectral
public import PaperLib.Analysis.PDE.MongeAmpere.LaplacianIntegral
public import PaperLib.Analysis.PDE.MongeAmpere.StoppingSection
public import PaperLib.Analysis.PDE.MongeAmpere.SavinStrict
public import TauCeti.Analysis.Convex.MongeAmpere.Basic
public import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic
import TauCeti.Analysis.Convex.AffineNormalization
import TauCeti.Analysis.Convex.MongeAmpere.Affine
import TauCeti.Analysis.Convex.MongeAmpere.Section
import TauCeti.Analysis.Convex.MongeAmpere.Vitali
import TauCeti.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Interior `W^{2, 1+ε}` Regularity for Monge–Ampère Solutions

Pure-proof under standard Lean axioms of the De Philippis–Figalli–Savin (2013) interior `W^{2,
1+ε}` estimate for
normalized Monge–Ampère solutions and its affine pullback to arbitrary interior sections.

## Main statements

* `TauCeti.PDE.MongeAmpere.height_frobSq_mul_pow_le_of_normalized` — upper bound
  `h * frobSq T.linear * h ^ (n - 1) ≤ C_upper` on a normalized interior section.
* `TauCeti.PDE.MongeAmpere.lintegral_rpow_le_of_geometric_decay` — general layer-cake summation
  converting geometric decay of superlevel `L¹` integrals into an `L^{1 + ε₀}` bound.
* `TauCeti.PDE.MongeAmpere.exists_interior_laplacian_rpow_le_of_normalized` — on an open
  `G ⊆ ball 0 1` with `v = 0` on `frontier G` and `lam μ ≤ MA_v ≤ Lam μ`, there exist
  `ε₀ ∈ (0, 1]` and `C_DFS > 0` such that
  `∫⁻ x in {y ∈ G | v y < -1 / 2}, (Δ v x)^(1+ε₀) ∂μ ≤ C_DFS * μ G`.
* `TauCeti.PDE.MongeAmpere.exists_interior_laplacian_rpow_le_of_convexSection` — affine
  pullback to any normalized interior section `S = convexSection Ω u y ℓ H`:
  `∫⁻ x in S(y, H/2), (Δ u x)^(1+ε₀) ∂μ`
  ` ≤ C_sec * (H ‖T.linear‖²)^(1+ε₀) * μ S`.
-/

public section

noncomputable section

namespace TauCeti.PDE.MongeAmpere

open Filter InnerProductSpace Laplacian MeasureTheory Metric Module Set Topology
open scoped ContDiff ENNReal Gradient NNReal RealInnerProductSpace

section InteriorDFS

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [Nontrivial E] [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]

/-- **Upper bound on `h * frobSq T.linear * h ^ (n - 1)` for a normalized interior section.**
Uses the Aleksandrov lower volume bound `h ^ n ≤ C_lo * μ S * MA_v(S)` and the spectral
determinant-norm inequality `frobSq T.linear ≤ n * (4 / r) ^ (2(n - 1)) / |det T.symm|²`. -/
theorem height_frobSq_mul_pow_le_of_normalized {G : Set E} [DecidablePred (· ∈ G)] {v : E → ℝ}
    {z : E} {h r R : ℝ} {T : E ≃ᵃ[ℝ] E} {Lam C_lo : ℝ≥0}
    (hGo : IsOpen G) (hGR : G ⊆ ball 0 R) (hh : 0 < h) (hr : 0 < r) (hR : 0 < R)
    (hTr : ball 0 r ⊆ T '' convexSection G v z (fderiv ℝ v z).toLinearMap h)
    (hT1 : T '' convexSection G v z (fderiv ℝ v z).toLinearMap h ⊆ ball 0 1)
    (hMAhi : mongeAmpereMeasure μ (fun y ↦ if y ∈ G then (v y : EReal) else ⊤) ≤
      (Lam : ℝ≥0∞) • μ.restrict G)
    (hvol : ENNReal.ofReal h ^ finrank ℝ E ≤
      (C_lo : ℝ≥0∞) * μ (convexSection G v z (fderiv ℝ v z).toLinearMap h) *
        mongeAmpereMeasure μ (fun y ↦ if y ∈ G then (v y : EReal) else ⊤)
          (convexSection G v z (fderiv ℝ v z).toLinearMap h)) :
    h * frobSq (T.linear : E →ₗ[ℝ] E) * h ^ (finrank ℝ E - 1) ≤
      (finrank ℝ E : ℝ) * (4 * R / r) ^ (2 * (finrank ℝ E - 1)) *
        max 1 (C_lo : ℝ) * ((Lam : ℝ) + 1) * ((μ (ball (0 : E) 1)).toReal) ^ 2 := by
  set n := finrank ℝ E
  have hn_pos : 1 ≤ n := finrank_pos
  set B1 : ℝ := (μ (ball (0 : E) 1)).toReal
  have hB1_pos : 0 < B1 :=
    ENNReal.toReal_pos (measure_ball_pos μ 0 one_pos).ne' measure_ball_lt_top.ne
  set C_lo' : ℝ := max 1 (C_lo : ℝ)
  have hClo'_pos : 0 < C_lo' := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  set S := convexSection G v z (fderiv ℝ v z).toLinearMap h
  have hop := opNorm_symm_linear_le_of_normalized hr hR hTr (convexSection_subset.trans hGR)
  set d : ℝ := |LinearMap.det (T.symm.linear : E →ₗ[ℝ] E)|
  have hd_pos : 0 < d := abs_pos.2 (by
    rw [← LinearEquiv.coe_det]; exact (LinearEquiv.det T.symm.linear).ne_zero)
  have hfrob_le : frobSq (T.linear : E →ₗ[ℝ] E) ≤
      (n : ℝ) * (4 * R / r) ^ (2 * (n - 1)) / d ^ 2 :=
    frobSq_inv_le_of_opNorm_le_and_det_ge (B := T.symm.linear) (M := 4 * R / r) (d := d)
      (by positivity) hd_pos hop le_rfl
  have hMA_S : mongeAmpereMeasure μ (fun y ↦ if y ∈ G then (v y : EReal) else ⊤) S ≤
      ENNReal.ofReal ((Lam : ℝ) + 1) * μ S := by
    have h1 := Measure.le_iff'.1 hMAhi S
    rw [_root_.smul_apply, smul_eq_mul, Measure.restrict_apply' hGo.measurableSet,
      inter_eq_left.2 convexSection_subset] at h1
    refine h1.trans ?_
    have hLam_le : (Lam : ℝ≥0∞) ≤ ENNReal.ofReal ((Lam : ℝ) + 1) := by
      rw [← ENNReal.ofReal_coe_nnreal]; exact ENNReal.ofReal_le_ofReal (by linarith)
    gcongr
  have hμS_le : μ S ≤ ENNReal.ofReal (d * B1) := by
    have hS_eq : S = T.symm '' (T '' S) := by ext y; simp [mem_image]
    have hμS : μ S = ENNReal.ofReal d * μ (T '' S) := by
      conv_lhs => rw [hS_eq]
      exact Measure.addHaar_image_affineEquiv μ T.symm (T '' S)
    rw [hμS, ENNReal.ofReal_mul hd_pos.le, ENNReal.ofReal_toReal measure_ball_lt_top.ne]
    gcongr
  have hMA_S' : mongeAmpereMeasure μ (fun y ↦ if y ∈ G then (v y : EReal) else ⊤) S ≤
      ENNReal.ofReal ((Lam : ℝ) + 1) * ENNReal.ofReal (d * B1) :=
    hMA_S.trans (by gcongr)
  have hhn_le : h ^ n ≤ C_lo' * ((Lam : ℝ) + 1) * B1 ^ 2 * d ^ 2 := by
    have hClo_le : (C_lo : ℝ≥0∞) ≤ ENNReal.ofReal C_lo' := by
      rw [← ENNReal.ofReal_coe_nnreal]; exact ENNReal.ofReal_le_ofReal (le_max_right _ _)
    have h1 : ENNReal.ofReal (h ^ n) ≤
        ENNReal.ofReal (C_lo' * ((Lam : ℝ) + 1) * B1 ^ 2 * d ^ 2) := by
      calc ENNReal.ofReal (h ^ n) = ENNReal.ofReal h ^ n := ENNReal.ofReal_pow hh.le n
        _ ≤ (C_lo : ℝ≥0∞) * μ S *
              mongeAmpereMeasure μ (fun y ↦ if y ∈ G then (v y : EReal) else ⊤) S := hvol
        _ ≤ ENNReal.ofReal C_lo' * ENNReal.ofReal (d * B1) *
              (ENNReal.ofReal ((Lam : ℝ) + 1) * ENNReal.ofReal (d * B1)) := by gcongr
        _ = ENNReal.ofReal (C_lo' * ((Lam : ℝ) + 1) * B1 ^ 2 * d ^ 2) := by
              rw [← ENNReal.ofReal_mul hClo'_pos.le, ← ENNReal.ofReal_mul (by positivity),
                ← ENNReal.ofReal_mul (by positivity)]
              congr 1; ring
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h1
  have hpow_eq : h * h ^ (n - 1) = h ^ n := by
    rw [← pow_succ', show n - 1 + 1 = n by omega]
  calc h * frobSq (T.linear : E →ₗ[ℝ] E) * h ^ (n - 1)
      = h ^ n * frobSq (T.linear : E →ₗ[ℝ] E) := by rw [← hpow_eq]; ring
    _ ≤ (C_lo' * ((Lam : ℝ) + 1) * B1 ^ 2 * d ^ 2) *
          ((n : ℝ) * (4 * R / r) ^ (2 * (n - 1)) / d ^ 2) :=
        mul_le_mul hhn_le hfrob_le (frobSq_nonneg _) (by positivity)
    _ = (n : ℝ) * (4 * R / r) ^ (2 * (n - 1)) * C_lo' * ((Lam : ℝ) + 1) * B1 ^ 2 := by
        field_simp

end InteriorDFS

section LayerCake

variable {E : Type*} [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E] (μ : Measure E)

/-- **Layer-cake summation from geometric superlevel `L¹` decay to an `L^{1 + ε₀}` bound.**
Given a continuous function `f` on an open set `D ⊆ G` and superlevel sets `A k` containing
`{x ∈ D | M_base * M ^ k < f x}` whose `L¹` integrals decay geometrically
`∫⁻ x in A k, f x ≤ C_I * γ ^ k * μ G`, if `M ^ ε₀ * γ < 1` then `f ^ (1 + ε₀)` is integrable
on `D` with explicit bound `(M_base ^ (1 + ε₀) + (M_base * M) ^ ε₀ * C_I / (1 - M ^ ε₀ * γ)) * μ G`.
-/
theorem lintegral_rpow_le_of_geometric_decay {G D : Set E} {f : E → ℝ} {A : ℕ → Set E}
    {M_base M γ ε₀ C_I : ℝ}
    (hDo : IsOpen D) (hDG : D ⊆ G) (hf_cont : ContinuousOn f D)
    (hMbase : 0 < M_base) (hM : 1 < M) (hγ_pos : 0 < γ) (hε₀_pos : 0 < ε₀) (hCI_nn : 0 ≤ C_I)
    (hq_lt1 : M ^ ε₀ * γ < 1)
    (hsub : ∀ k : ℕ, {x ∈ D | M_base * M ^ k < f x} ⊆ A k)
    (hIk : ∀ k : ℕ, ∫⁻ x in A k, ENNReal.ofReal (f x) ∂μ ≤
      ENNReal.ofReal (γ ^ k * C_I) * μ G) :
    ∫⁻ x in D, ENNReal.ofReal (f x) ^ (1 + ε₀) ∂μ ≤
      ENNReal.ofReal (M_base ^ (1 + ε₀) +
        (M_base * M) ^ ε₀ * C_I * (1 - M ^ ε₀ * γ)⁻¹) * μ G := by
  have hM_pos : 0 < M := lt_trans zero_lt_one hM
  set q_geom : ℝ := M ^ ε₀ * γ
  have hq_pos : 0 < q_geom := by positivity
  set B_low : Set E := {y ∈ D | f y ≤ M_base}
  set B_hi : ℕ → Set E := fun k ↦
    {y ∈ D | M_base * M ^ k < f y ∧ f y ≤ M_base * M ^ (k + 1)}
  have hD_cov : D ⊆ B_low ∪ ⋃ k : ℕ, B_hi k := fun x hx ↦ by
    rcases le_or_gt (f x) M_base with hle | hgt
    · exact Or.inl ⟨hx, hle⟩
    · refine Or.inr (mem_iUnion.2 ?_)
      have hex : ∃ m : ℕ, f x ≤ M_base * M ^ (m + 1) := by
        have ht : Tendsto (fun m : ℕ ↦ M_base * M ^ (m + 1)) atTop atTop :=
          ((tendsto_pow_atTop_atTop_of_one_lt hM).comp
            (tendsto_add_atTop_nat 1)).const_mul_atTop hMbase
        exact (ht.eventually (Filter.eventually_ge_atTop (f x))).exists
      classical
      set k := Nat.find hex with hk_def
      have hle_k : f x ≤ M_base * M ^ (k + 1) := Nat.find_spec hex
      have hgt_k : M_base * M ^ k < f x := by
        rcases hk : k with _ | k'
        · simpa only [pow_zero, mul_one] using hgt
        · exact lt_of_not_ge (Nat.find_min hex (m := k') (by omega))
      exact ⟨k, hx, hgt_k, hle_k⟩
  have hB_low_int :
      ∫⁻ x in B_low, ENNReal.ofReal (f x) ^ (1 + ε₀) ∂μ ≤
        ENNReal.ofReal (M_base ^ (1 + ε₀)) * μ G := by
    have hpt : ∀ x ∈ B_low,
        ENNReal.ofReal (f x) ^ (1 + ε₀) ≤ ENNReal.ofReal (M_base ^ (1 + ε₀)) :=
      fun x hx ↦ by
        rw [← ENNReal.ofReal_rpow_of_pos hMbase]
        exact ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hx.2) (by positivity)
    have hBlow_meas : MeasurableSet B_low := by
      have hopen_gt : IsOpen {x ∈ D | M_base < f x} :=
        hf_cont.isOpen_inter_preimage hDo isOpen_Ioi
      have heq : B_low = D \ {x ∈ D | M_base < f x} := by
        ext x; simp only [B_low, Set.mem_sdiff, mem_ofPred_eq, not_and, not_lt]
        exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, fun _ ↦ h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2 h1⟩⟩
      rw [heq]; exact hDo.measurableSet.diff hopen_gt.measurableSet
    calc ∫⁻ x in B_low, ENNReal.ofReal (f x) ^ (1 + ε₀) ∂μ
        ≤ ∫⁻ _ in B_low, ENNReal.ofReal (M_base ^ (1 + ε₀)) ∂μ :=
          setLIntegral_mono' hBlow_meas hpt
      _ = ENNReal.ofReal (M_base ^ (1 + ε₀)) * μ B_low := setLIntegral_const _ _
      _ ≤ ENNReal.ofReal (M_base ^ (1 + ε₀)) * μ G := by gcongr; exact fun _ hx ↦ hDG hx.1
  have hB_hi_int : ∀ k : ℕ,
      ∫⁻ x in B_hi k, ENNReal.ofReal (f x) ^ (1 + ε₀) ∂μ ≤
        ENNReal.ofReal ((M_base * M) ^ ε₀ * C_I) * ENNReal.ofReal (q_geom ^ k) * μ G :=
    fun k ↦ by
      have hBk_sub_Ak : B_hi k ⊆ A k := fun x hx ↦ hsub k ⟨hx.1, hx.2.1⟩
      have hBk_meas : MeasurableSet (B_hi k) := by
        have h1 : IsOpen {x ∈ D | M_base * M ^ k < f x} :=
          hf_cont.isOpen_inter_preimage hDo isOpen_Ioi
        have h2 : IsOpen {x ∈ D | M_base * M ^ (k + 1) < f x} :=
          hf_cont.isOpen_inter_preimage hDo isOpen_Ioi
        have heq : B_hi k = {x ∈ D | M_base * M ^ k < f x} \
            {x ∈ D | M_base * M ^ (k + 1) < f x} := by
          ext x; simp only [B_hi, Set.mem_sdiff, mem_ofPred_eq, not_and, not_lt]
          exact ⟨fun ⟨h1', h2', h3'⟩ ↦ ⟨⟨h1', h2'⟩, fun _ ↦ h3'⟩,
            fun ⟨⟨h1', h2'⟩, h3'⟩ ↦ ⟨h1', h2', h3' h1'⟩⟩
        rw [heq]; exact h1.measurableSet.diff h2.measurableSet
      have hpt : ∀ x ∈ B_hi k, ENNReal.ofReal (f x) ^ (1 + ε₀) ≤
          ENNReal.ofReal ((M_base * M) ^ ε₀ * (M ^ ε₀) ^ k) * ENNReal.ofReal (f x) :=
        fun x hx ↦ by
          have hf_pos : 0 < f x := lt_trans (by positivity) hx.2.1
          have hrpow : (M_base * M ^ (k + 1)) ^ ε₀ = (M_base * M) ^ ε₀ * (M ^ ε₀) ^ k := by
            rw [pow_succ, show M_base * (M ^ k * M) = (M_base * M) * M ^ k by ring,
              Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast M k,
              ← Real.rpow_mul hM_pos.le, mul_comm (k : ℝ) ε₀, Real.rpow_mul hM_pos.le,
              Real.rpow_natCast]
          rw [ENNReal.ofReal_rpow_of_pos hf_pos, ← ENNReal.ofReal_mul (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          rw [Real.rpow_add hf_pos, Real.rpow_one, mul_comm (f x)]
          refine mul_le_mul_of_nonneg_right ?_ hf_pos.le
          rw [← hrpow]
          exact Real.rpow_le_rpow hf_pos.le hx.2.2 hε₀_pos.le
      calc ∫⁻ x in B_hi k, ENNReal.ofReal (f x) ^ (1 + ε₀) ∂μ
          ≤ ∫⁻ x in B_hi k, ENNReal.ofReal ((M_base * M) ^ ε₀ * (M ^ ε₀) ^ k) *
              ENNReal.ofReal (f x) ∂μ := setLIntegral_mono' hBk_meas hpt
        _ = ENNReal.ofReal ((M_base * M) ^ ε₀ * (M ^ ε₀) ^ k) *
              ∫⁻ x in B_hi k, ENNReal.ofReal (f x) ∂μ :=
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
        _ ≤ ENNReal.ofReal ((M_base * M) ^ ε₀ * (M ^ ε₀) ^ k) *
              ∫⁻ x in A k, ENNReal.ofReal (f x) ∂μ := by gcongr
        _ ≤ ENNReal.ofReal ((M_base * M) ^ ε₀ * (M ^ ε₀) ^ k) *
              (ENNReal.ofReal (γ ^ k * C_I) * μ G) := by gcongr; exact hIk k
        _ = ENNReal.ofReal ((M_base * M) ^ ε₀ * C_I) * ENNReal.ofReal (q_geom ^ k) * μ G := by
            rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
              ← ENNReal.ofReal_mul (by positivity)]
            congr 2; dsimp only [q_geom]; rw [mul_pow]; ring
  have htsum_geom :
      ∑' k : ℕ, ENNReal.ofReal (q_geom ^ k) = ENNReal.ofReal ((1 - q_geom)⁻¹) := by
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ pow_nonneg hq_pos.le k)
      (summable_geometric_of_lt_one hq_pos.le hq_lt1),
      tsum_geometric_of_lt_one hq_pos.le hq_lt1]
  calc ∫⁻ x in D, ENNReal.ofReal (f x) ^ (1 + ε₀) ∂μ
      ≤ ∫⁻ x in B_low ∪ ⋃ k : ℕ, B_hi k, ENNReal.ofReal (f x) ^ (1 + ε₀) ∂μ :=
        lintegral_mono_set hD_cov
    _ ≤ ∫⁻ x in B_low, ENNReal.ofReal (f x) ^ (1 + ε₀) ∂μ +
          ∫⁻ x in ⋃ k : ℕ, B_hi k, ENNReal.ofReal (f x) ^ (1 + ε₀) ∂μ :=
        lintegral_union_le _ _ _
    _ ≤ ENNReal.ofReal (M_base ^ (1 + ε₀)) * μ G +
          ∑' k : ℕ, ∫⁻ x in B_hi k, ENNReal.ofReal (f x) ^ (1 + ε₀) ∂μ :=
        add_le_add hB_low_int (lintegral_iUnion_le _ _)
    _ ≤ ENNReal.ofReal (M_base ^ (1 + ε₀)) * μ G +
          ∑' k : ℕ, (ENNReal.ofReal ((M_base * M) ^ ε₀ * C_I) *
            ENNReal.ofReal (q_geom ^ k) * μ G) :=
        add_le_add le_rfl (tsum_le_tsum hB_hi_int)
    _ = ENNReal.ofReal (M_base ^ (1 + ε₀)) * μ G +
          ENNReal.ofReal ((M_base * M) ^ ε₀ * C_I) *
            (∑' k : ℕ, ENNReal.ofReal (q_geom ^ k)) * μ G := by
        congr 1
        rw [ENNReal.tsum_mul_right, ENNReal.tsum_mul_left]
    _ = ENNReal.ofReal (M_base ^ (1 + ε₀) +
          (M_base * M) ^ ε₀ * C_I * (1 - q_geom)⁻¹) * μ G := by
        rw [htsum_geom, ← ENNReal.ofReal_mul (by positivity), ← add_mul,
          ← ENNReal.ofReal_add (by positivity) (by positivity)]

end LayerCake

section InteriorDFS

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [Nontrivial E] [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]

omit [Nontrivial E] [μ.IsAddHaarMeasure] in
/-- **One-step geometric decay of superlevel Laplacian integrals** in the DFS iteration.
Given an open `G ⊆ ball 0 1`, convex `C²` `v`, a Vitali-covered stopping-section family on
`A (k + 1)`, and the section integral + good-subset lemma, we obtain
`I (k + 1) ≤ ENNReal.ofReal (L / (L + 1)) * I k`. -/
private lemma dfs_decay_step_of_stopping {G : Set E} [DecidablePred (· ∈ G)] {v : E → ℝ}
    {D : Set E} {lam Lam : ℝ≥0} {H_outer h_top r C_int M₀ c₀ δ₁ θ M_base M R_step D_vit : ℝ}
    {A : ℕ → Set E} {tk : ℕ → ℝ} {k : ℕ}
    (hGo : IsOpen G) (hv : ConvexOn ℝ G v) (hv_cd : ContDiffOn ℝ 2 v G)
    (hr_pos : 0 < r) (hCint_pos : 0 < C_int) (hM₀_pos : 0 < M₀)
    (hc₀_pos : 0 < c₀) (hδ₁_pos : 0 < δ₁) (hθ_ge1 : 1 ≤ θ) (hMbase_pos : 0 < M_base)
    (hM_pos : 0 < M) (hRstep_pos : 0 < R_step) (hDvit_pos : 0 < D_vit)
    (hhtop_outer : 4 * θ ^ 2 * h_top ≤ H_outer)
    (hM_good : 2 * M₀ * R_step / c₀ ≤ M)
    (hMAlo : (lam : ℝ≥0∞) • μ.restrict G ≤
      mongeAmpereMeasure μ (fun x ↦ if x ∈ G then (v x : EReal) else ⊤))
    (hMAhi : mongeAmpereMeasure μ (fun x ↦ if x ∈ G then (v x : EReal) else ⊤) ≤
      (Lam : ℝ≥0∞) • μ.restrict G)
    (hD_loc : ∀ z ∈ D, ∀ m : E →ₗ[ℝ] ℝ, (∀ y ∈ G, v z + (m y - m z) ≤ v y) →
      Bornology.IsBounded (convexSection G v z m H_outer) ∧
      closure (convexSection G v z m H_outer) ⊆ G)
    (hD_mem : ∀ j : A (k + 1), j.1 ∈ D)
    (hA_def : ∀ m : ℕ, A m = {x ∈ G | v x < -tk m ∧ M_base * M ^ m < Δ v x})
    (hA_open : IsOpen (A (k + 1))) (hA_anti : A (k + 1) ⊆ A k)
    (htk_D : ∀ y ∈ G, v y < -tk k → y ∈ D)
    (hnorm : ∀ s : Set E, Convex ℝ s → Bornology.IsBounded s → (interior s).Nonempty →
      ∃ T : E ≃ᵃ[ℝ] E, ball 0 r ⊆ T '' s ∧ T '' s ⊆ ball 0 1)
    (hsec_int : ∀ (Ω : Set E) [DecidablePred (· ∈ Ω)] (u : E → ℝ) (y : E) (ℓ : E →ₗ[ℝ] ℝ)
      (H : ℝ) (T : E ≃ᵃ[ℝ] E),
      IsOpen Ω → ConvexOn ℝ Ω u → ContDiffOn ℝ 2 u Ω → y ∈ Ω →
      (∀ x ∈ Ω, u y + (ℓ x - ℓ y) ≤ u x) → 0 < H →
      Bornology.IsBounded (convexSection Ω u y ℓ H) →
      closure (convexSection Ω u y ℓ H) ⊆ Ω →
      ball 0 r ⊆ T '' convexSection Ω u y ℓ H →
      T '' convexSection Ω u y ℓ H ⊆ ball 0 1 →
      (lam : ℝ≥0∞) • μ.restrict Ω ≤
        mongeAmpereMeasure μ (fun x ↦ if x ∈ Ω then (u x : EReal) else ⊤) →
      mongeAmpereMeasure μ (fun x ↦ if x ∈ Ω then (u x : EReal) else ⊤) ≤
        (Lam : ℝ≥0∞) • μ.restrict Ω →
      (∫⁻ x in convexSection Ω u y ℓ (H / 2), ENNReal.ofReal (Δ u x) ∂μ ≤
        ENNReal.ofReal (C_int * (H * frobSq (T.linear : E →ₗ[ℝ] E))) *
          μ (convexSection Ω u y ℓ H)) ∧
      ∃ E_good : Set E, E_good ⊆ convexSection Ω u y ℓ (H / 2) ∧ MeasurableSet E_good ∧
        ENNReal.ofReal δ₁ * μ (convexSection Ω u y ℓ H) ≤ μ E_good ∧
        ∀ x ∈ E_good, c₀ * (H * frobSq (T.linear : E →ₗ[ℝ] E)) ≤ Δ u x ∧
          Δ u x ≤ M₀ * (H * frobSq (T.linear : E →ₗ[ℝ] E)))
    (hvit : ∀ (c_pt : A (k + 1) → E) (ℓ_pt : A (k + 1) → E →ₗ[ℝ] ℝ) (hx_h : A (k + 1) → ℝ),
      (∀ p : A (k + 1), c_pt p ∈ G) →
      (∀ p : A (k + 1), ∀ y ∈ G, v (c_pt p) + (ℓ_pt p y - ℓ_pt p (c_pt p)) ≤ v y) →
      (∀ p : A (k + 1), convexSection G v (c_pt p) (ℓ_pt p) (hx_h p) ⊆ D) →
      (∀ p : A (k + 1), 0 < hx_h p) →
      (∀ p : A (k + 1), 4 * θ * hx_h p ≤ H_outer) →
      ∃ s : Set (A (k + 1)), s.Countable ∧
        s.PairwiseDisjoint (fun p ↦ convexSection G v (c_pt p) (ℓ_pt p) (hx_h p)) ∧
        ∀ p : A (k + 1), ∃ j ∈ s,
          convexSection G v (c_pt p) (ℓ_pt p) (hx_h p) ⊆
            convexSection G v (c_pt j) (ℓ_pt j) (2 * θ ^ 2 * hx_h j))
    (hdbl : ∀ (y : E) (ℓ : E →ₗ[ℝ] ℝ) (h : ℝ),
      y ∈ G → (∀ x ∈ G, v y + (ℓ x - ℓ y) ≤ v x) →
      Bornology.IsBounded (convexSection G v y ℓ (4 * θ ^ 2 * h)) →
      closure (convexSection G v y ℓ (4 * θ ^ 2 * h)) ⊆ G →
      μ (convexSection G v y ℓ (4 * θ ^ 2 * h)) ≤
        ENNReal.ofReal D_vit * μ (convexSection G v y ℓ h))
    (hstop : ∀ p : A (k + 1), ∃ (h_x : ℝ) (T_x : E ≃ᵃ[ℝ] E),
      0 < h_x ∧ h_x ≤ h_top ∧
      ball 0 r ⊆ T_x '' convexSection G v p.1 (fderiv ℝ v p.1).toLinearMap h_x ∧
      T_x '' convexSection G v p.1 (fderiv ℝ v p.1).toLinearMap h_x ⊆ ball 0 1 ∧
      (M_base / c₀) * M ^ k < h_x * frobSq (T_x.linear : E →ₗ[ℝ] E) ∧
      h_x * frobSq (T_x.linear : E →ₗ[ℝ] E) ≤ R_step * ((M_base / c₀) * M ^ k) ∧
      convexSection G v p.1 (fderiv ℝ v p.1).toLinearMap h_x ⊆ {y ∈ G | v y < -tk k}) :
    ∫⁻ x in A (k + 1), ENNReal.ofReal (Δ v x) ∂μ ≤
      ENNReal.ofReal
        (((C_int * (64 * θ ^ 2 / r ^ 2) * R_step * D_vit) / (c₀ * δ₁)) /
          ((C_int * (64 * θ ^ 2 / r ^ 2) * R_step * D_vit) / (c₀ * δ₁) + 1)) *
        ∫⁻ x in A k, ENNReal.ofReal (Δ v x) ∂μ := by
  classical
  have hv_cont : ContinuousOn v G := hv.continuousOn hGo
  set L : ℝ := (C_int * (64 * θ ^ 2 / r ^ 2) * R_step * D_vit) / (c₀ * δ₁)
  have hL_pos : 0 < L := by positivity
  set Tk : ℝ := (M_base / c₀) * M ^ k
  have hTk_pos : 0 < Tk := by positivity
  choose hx_h hx_T hh_pos hh_le hT_lo hT_hi hK_gt hK_le hS_sub_tk using hstop
  set c_pt : A (k + 1) → E := fun p ↦ p.1
  set ℓ_pt : A (k + 1) → E →ₗ[ℝ] ℝ := fun p ↦ (fderiv ℝ v p.1).toLinearMap
  have hc_G : ∀ p : A (k + 1), c_pt p ∈ G := fun p ↦ by
    have hp : c_pt p ∈ A (k + 1) := p.2
    rw [hA_def] at hp; exact hp.1
  have hℓ_supp : ∀ p : A (k + 1),
      ∀ y ∈ G, v (c_pt p) + (ℓ_pt p y - ℓ_pt p (c_pt p)) ≤ v y :=
    fun p y hy ↦ by
      have h1 := fderiv_sub_le_of_convexOn hGo hv (hc_G p)
        ((hv_cd.contDiffAt (hGo.mem_nhds (hc_G p))).differentiableAt two_ne_zero) hy
      simp only [c_pt, ℓ_pt, ContinuousLinearMap.coe_coe, ← map_sub] at h1 ⊢; exact h1
  obtain ⟨s, hs_cnt, hs_disj, hs_cov⟩ := hvit c_pt ℓ_pt hx_h hc_G hℓ_supp
    (fun p y hy ↦ htk_D y (hS_sub_tk p hy).1 (hS_sub_tk p hy).2)
    hh_pos
    (fun p ↦ by
      have hθ2 : θ ≤ θ ^ 2 := by nlinarith
      exact (by nlinarith [hh_pos p, hh_le p] : 4 * θ * hx_h p ≤ 4 * θ ^ 2 * h_top).trans
        hhtop_outer)
  have hper_sec : ∀ j : A (k + 1),
      ∃ E_j : Set E, E_j ⊆ convexSection G v (c_pt j) (ℓ_pt j) (hx_h j) ∧
        MeasurableSet E_j ∧ E_j ⊆ A k \ A (k + 1) ∧
        ∫⁻ x in convexSection G v (c_pt j) (ℓ_pt j) (2 * θ ^ 2 * hx_h j),
            ENNReal.ofReal (Δ v x) ∂μ ≤
          ENNReal.ofReal L * ∫⁻ x in E_j, ENNReal.ofReal (Δ v x) ∂μ := fun j ↦ by
    set Sj := convexSection G v (c_pt j) (ℓ_pt j) (hx_h j)
    set Hj_big : ℝ := 4 * θ ^ 2 * hx_h j
    set Sj_big := convexSection G v (c_pt j) (ℓ_pt j) Hj_big
    have hHj_big_pos : 0 < Hj_big := by positivity [hh_pos j]
    have hHj_big_le : Hj_big ≤ H_outer :=
      (mul_le_mul_of_nonneg_left (hh_le j) (by positivity)).trans hhtop_outer
    have hloc_big : Bornology.IsBounded Sj_big ∧ closure Sj_big ⊆ G :=
      isBounded_convexSection_and_closure_subset_of_le hHj_big_le
        (hD_loc (c_pt j) (hD_mem j) (ℓ_pt j) (hℓ_supp j))
    have hxh_le_big : hx_h j ≤ Hj_big := by
      have hθsq : 1 ≤ θ ^ 2 := by nlinarith [hθ_ge1]
      dsimp only [Hj_big]; nlinarith [hh_pos j, hθsq]
    have hloc_j : Bornology.IsBounded Sj ∧ closure Sj ⊆ G :=
      isBounded_convexSection_and_closure_subset_of_le (hxh_le_big.trans hHj_big_le)
        (hD_loc (c_pt j) (hD_mem j) (ℓ_pt j) (hℓ_supp j))
    have hSo_big : IsOpen Sj_big :=
      isOpen_convexSection hGo hv_cont (ℓ_pt j).continuous_of_finiteDimensional
    have hne_big : Sj_big.Nonempty :=
      (convexSection_nonempty_iff (hc_G j) (hℓ_supp j)).2 hHj_big_pos
    obtain ⟨Tj_big, hTj_big_lo, hTj_big_hi⟩ :=
      hnorm Sj_big (convex_convexSection hv) hloc_big.1 (by rwa [hSo_big.interior_eq])
    have hSj_sub_big : Sj ⊆ Sj_big := convexSection_mono_height hxh_le_big
    have hfrob_big : frobSq (Tj_big.linear : E →ₗ[ℝ] E) ≤
        (16 / r ^ 2) * frobSq ((hx_T j).linear : E →ₗ[ℝ] E) :=
      frobSq_le_of_nested_normalized hr_pos (hT_lo j) hTj_big_hi hSj_sub_big
    have hK_big_le : Hj_big * frobSq (Tj_big.linear : E →ₗ[ℝ] E) ≤
        (64 * θ ^ 2 / r ^ 2) * R_step * Tk := by
      calc Hj_big * frobSq (Tj_big.linear : E →ₗ[ℝ] E)
          ≤ (4 * θ ^ 2 * hx_h j) *
              ((16 / r ^ 2) * frobSq ((hx_T j).linear : E →ₗ[ℝ] E)) := by gcongr
        _ = (64 * θ ^ 2 / r ^ 2) * (hx_h j * frobSq ((hx_T j).linear : E →ₗ[ℝ] E)) := by ring
        _ ≤ (64 * θ ^ 2 / r ^ 2) * (R_step * Tk) :=
            mul_le_mul_of_nonneg_left (hK_le j) (by positivity)
        _ = (64 * θ ^ 2 / r ^ 2) * R_step * Tk := by ring
    have hL1_big :=
      (hsec_int G v (c_pt j) (ℓ_pt j) Hj_big Tj_big hGo hv hv_cd (hc_G j) (hℓ_supp j)
        hHj_big_pos hloc_big.1 hloc_big.2 hTj_big_lo hTj_big_hi hMAlo hMAhi).1
    rw [show Hj_big / 2 = 2 * θ ^ 2 * hx_h j by dsimp only [Hj_big]; ring] at hL1_big
    have hμ_dbl : μ Sj_big ≤ ENNReal.ofReal D_vit * μ Sj :=
      hdbl (c_pt j) (ℓ_pt j) (hx_h j) (hc_G j) (hℓ_supp j) hloc_big.1 hloc_big.2
    obtain ⟨-, E_j, hEj_half, hEj_meas, hμEj_ge, hEj_bd⟩ :=
      hsec_int G v (c_pt j) (ℓ_pt j) (hx_h j) (hx_T j) hGo hv hv_cd (hc_G j) (hℓ_supp j)
        (hh_pos j) hloc_j.1 hloc_j.2 (hT_lo j) (hT_hi j) hMAlo hMAhi
    have hEj_sub_Sj : E_j ⊆ Sj :=
      hEj_half.trans (convexSection_mono_height (by linarith [hh_pos j]))
    have hEj_sub_diff : E_j ⊆ A k \ A (k + 1) := fun x hx ↦ by
      have hxtk := hS_sub_tk j (hEj_sub_Sj hx)
      have hbd := hEj_bd x hx
      have hΔ_gt : M_base * M ^ k < Δ v x := by
        have h1 : c₀ * Tk < c₀ * (hx_h j * frobSq ((hx_T j).linear : E →ₗ[ℝ] E)) :=
          mul_lt_mul_of_pos_left (hK_gt j) hc₀_pos
        have h2 : c₀ * Tk = M_base * M ^ k := by dsimp only [Tk]; field_simp
        linarith [hbd.1]
      have hΔ_le : Δ v x ≤ M_base * M ^ (k + 1) := by
        have h1 : M₀ * (hx_h j * frobSq ((hx_T j).linear : E →ₗ[ℝ] E)) ≤ M₀ * (R_step * Tk) :=
          mul_le_mul_of_nonneg_left (hK_le j) hM₀_pos.le
        have h2 : M₀ * (R_step * Tk) ≤ M_base * M ^ (k + 1) := by
          have hM1 : 2 * M₀ * R_step ≤ M * c₀ := (div_le_iff₀ hc₀_pos).1 hM_good
          have hM2 : M₀ * R_step ≤ M * c₀ := by nlinarith [hM₀_pos, hRstep_pos]
          rw [pow_succ]
          have h3 : M₀ * (R_step * Tk) = ((M₀ * R_step) * M_base * M ^ k) / c₀ := by
            dsimp only [Tk]; ring
          have h4 : M_base * (M ^ k * M) = ((M * c₀) * M_base * M ^ k) / c₀ := by
            field_simp
          rw [h3, h4]
          exact div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hM2 hMbase_pos.le)
              (pow_nonneg hM_pos.le k)) hc₀_pos.le
        linarith [hbd.2]
      rw [hA_def k, hA_def (k + 1)]
      exact ⟨⟨hxtk.1, hxtk.2, hΔ_gt⟩, fun hmem ↦ not_lt.2 hΔ_le hmem.2.2⟩
    have hEj_int_lo : ENNReal.ofReal (c₀ * Tk * δ₁) * μ Sj ≤
        ∫⁻ x in E_j, ENNReal.ofReal (Δ v x) ∂μ := by
      calc ENNReal.ofReal (c₀ * Tk * δ₁) * μ Sj
          = ENNReal.ofReal (c₀ * Tk) * (ENNReal.ofReal δ₁ * μ Sj) := by
              rw [ENNReal.ofReal_mul (by positivity), mul_assoc]
        _ ≤ ENNReal.ofReal (c₀ * Tk) * μ E_j := by gcongr
        _ = ∫⁻ _ in E_j, ENNReal.ofReal (c₀ * Tk) ∂μ := (setLIntegral_const _ _).symm
        _ ≤ ∫⁻ x in E_j, ENNReal.ofReal (Δ v x) ∂μ :=
              setLIntegral_mono' hEj_meas fun x hx ↦ ENNReal.ofReal_le_ofReal (by
                have h1 :
                    c₀ * Tk < c₀ * (hx_h j * frobSq ((hx_T j).linear : E →ₗ[ℝ] E)) :=
                  mul_lt_mul_of_pos_left (hK_gt j) hc₀_pos
                linarith [(hEj_bd x hx).1])
    refine ⟨E_j, hEj_sub_Sj, hEj_meas, hEj_sub_diff, ?_⟩
    calc ∫⁻ x in convexSection G v (c_pt j) (ℓ_pt j) (2 * θ ^ 2 * hx_h j),
            ENNReal.ofReal (Δ v x) ∂μ
        ≤ ENNReal.ofReal (C_int * (Hj_big * frobSq (Tj_big.linear : E →ₗ[ℝ] E))) *
            μ Sj_big := hL1_big
      _ ≤ ENNReal.ofReal (C_int * ((64 * θ ^ 2 / r ^ 2) * R_step * Tk)) *
            (ENNReal.ofReal D_vit * μ Sj) := by gcongr
      _ = ENNReal.ofReal L * (ENNReal.ofReal (c₀ * Tk * δ₁) * μ Sj) := by
          rw [← mul_assoc (ENNReal.ofReal L), ← mul_assoc,
            ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hL_pos.le]
          congr 2; dsimp only [L]; field_simp
      _ ≤ ENNReal.ofReal L * ∫⁻ x in E_j, ENNReal.ofReal (Δ v x) ∂μ := by gcongr
  choose E_sec hE_sub_S hE_meas hE_sub_diff hE_int using hper_sec
  have hA_cov : A (k + 1) ⊆
      ⋃ j : s, convexSection G v (c_pt j.1) (ℓ_pt j.1) (2 * θ ^ 2 * hx_h j.1) := by
    intro x hx
    obtain ⟨j, hjs, hjcov⟩ := hs_cov ⟨x, hx⟩
    refine mem_iUnion.2 ⟨⟨j, hjs⟩, hjcov ?_⟩
    exact mem_convexSection_iff.2 ⟨hc_G ⟨x, hx⟩, by simp [c_pt, hh_pos ⟨x, hx⟩]⟩
  have hE_disj : s.PairwiseDisjoint E_sec := fun i hi j hj hij ↦
    (hs_disj hi hj hij).mono (hE_sub_S i) (hE_sub_S j)
  let _ : Countable s := hs_cnt.to_subtype
  have hI_le_diff : ∫⁻ x in A (k + 1), ENNReal.ofReal (Δ v x) ∂μ ≤
      ENNReal.ofReal L * ∫⁻ x in A k \ A (k + 1), ENNReal.ofReal (Δ v x) ∂μ := by
    calc ∫⁻ x in A (k + 1), ENNReal.ofReal (Δ v x) ∂μ
        ≤ ∫⁻ x in
            ⋃ j : s, convexSection G v (c_pt j.1) (ℓ_pt j.1) (2 * θ ^ 2 * hx_h j.1),
            ENNReal.ofReal (Δ v x) ∂μ := lintegral_mono_set hA_cov
      _ ≤ ∑' j : s,
            ∫⁻ x in convexSection G v (c_pt j.1) (ℓ_pt j.1) (2 * θ ^ 2 * hx_h j.1),
              ENNReal.ofReal (Δ v x) ∂μ := lintegral_iUnion_le _ _
      _ ≤ ∑' j : s, ENNReal.ofReal L * ∫⁻ x in E_sec j.1, ENNReal.ofReal (Δ v x) ∂μ :=
          tsum_le_tsum fun j ↦ hE_int j.1
      _ = ENNReal.ofReal L * ∑' j : s, ∫⁻ x in E_sec j.1, ENNReal.ofReal (Δ v x) ∂μ :=
          ENNReal.tsum_mul_left
      _ = ENNReal.ofReal L *
            ∫⁻ x in ⋃ j ∈ s, E_sec j, ENNReal.ofReal (Δ v x) ∂μ := by
          rw [lintegral_biUnion hs_cnt (fun j _ ↦ hE_meas j) hE_disj]
      _ ≤ ENNReal.ofReal L * ∫⁻ x in A k \ A (k + 1), ENNReal.ofReal (Δ v x) ∂μ := by
          gcongr
          exact iUnion₂_subset fun j _ ↦ hE_sub_diff j
  have hsplit : (∫⁻ x in A (k + 1), ENNReal.ofReal (Δ v x) ∂μ) +
      ∫⁻ x in A k \ A (k + 1), ENNReal.ofReal (Δ v x) ∂μ =
      ∫⁻ x in A k, ENNReal.ofReal (Δ v x) ∂μ := by
    have h1 := lintegral_inter_add_sdiff (μ := μ) (fun x ↦ ENNReal.ofReal (Δ v x))
      (A k) hA_open.measurableSet
    rwa [inter_eq_right.2 hA_anti] at h1
  have hadd : ENNReal.ofReal (L + 1) * ∫⁻ x in A (k + 1), ENNReal.ofReal (Δ v x) ∂μ ≤
      ENNReal.ofReal L * ∫⁻ x in A k, ENNReal.ofReal (Δ v x) ∂μ := by
    calc ENNReal.ofReal (L + 1) * ∫⁻ x in A (k + 1), ENNReal.ofReal (Δ v x) ∂μ
        = ENNReal.ofReal L * (∫⁻ x in A (k + 1), ENNReal.ofReal (Δ v x) ∂μ) +
            ∫⁻ x in A (k + 1), ENNReal.ofReal (Δ v x) ∂μ := by
            rw [ENNReal.ofReal_add hL_pos.le zero_le_one, ENNReal.ofReal_one, add_mul, one_mul]
      _ ≤ ENNReal.ofReal L * (∫⁻ x in A (k + 1), ENNReal.ofReal (Δ v x) ∂μ) +
            ENNReal.ofReal L * ∫⁻ x in A k \ A (k + 1), ENNReal.ofReal (Δ v x) ∂μ :=
          add_le_add le_rfl hI_le_diff
      _ = ENNReal.ofReal L * ∫⁻ x in A k, ENNReal.ofReal (Δ v x) ∂μ := by
          rw [← mul_add, hsplit]
  calc ∫⁻ x in A (k + 1), ENNReal.ofReal (Δ v x) ∂μ
      = ENNReal.ofReal ((L + 1)⁻¹) *
          (ENNReal.ofReal (L + 1) * ∫⁻ x in A (k + 1), ENNReal.ofReal (Δ v x) ∂μ) := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
            inv_mul_cancel₀ (by positivity), ENNReal.ofReal_one, one_mul]
    _ ≤ ENNReal.ofReal ((L + 1)⁻¹) *
          (ENNReal.ofReal L * ∫⁻ x in A k, ENNReal.ofReal (Δ v x) ∂μ) := by gcongr
    _ = ENNReal.ofReal (L / (L + 1)) * ∫⁻ x in A k, ENNReal.ofReal (Δ v x) ∂μ := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
          congr 2; ring

/-- Helper performing the `n ≥ 2` De Philippis–Figalli–Savin iteration for a fixed normalized
solution `(G, v)` once all universal constants and estimates have been chosen. -/
private lemma dfs_normalized_dim_ge_two_est
    {lam Lam lam4 Lam4 C_lo : ℝ≥0}
    {H_w0 h_wmax C_wdiam α_diam L_grad C_L1 r C_int M₀ c₀ δ₁ θ H_outer h_max C_diam
      h_top C_upper R_step M M_base D_vit L γ ε₀ : ℝ}
    (hn2 : 2 ≤ finrank ℝ E)
    (hr_pos : 0 < r)
    (hCint_pos : 0 < C_int) (hM₀_pos : 0 < M₀) (hc₀_pos : 0 < c₀) (hδ₁_pos : 0 < δ₁)
    (hθ_ge1 : 1 ≤ θ) (hhtop_pos : 0 < h_top) (hhtop_le1 : h_top ≤ 1)
    (hhtop_hmax : h_top ≤ h_max) (hhtop_outer : 4 * θ ^ 2 * h_top ≤ H_outer)
    (hCdiam_pos : 0 < C_diam) (hα_pos : 0 < α_diam) (hα_le1 : α_diam ≤ 1)
    (hLgrad_pos : 0 < L_grad) (hCL1_pos : 0 < C_L1) (hCupper_pos : 0 < C_upper)
    (hRstep_pos : 0 < R_step) (hM_ge2 : 2 ≤ M) (hM_low : 32 / (r ^ 2 * c₀) ≤ M)
    (hM_good : 2 * M₀ * R_step / c₀ ≤ M)
    (hM_pow : (2 : ℝ) ^ (((finrank ℝ E - 1 : ℕ) : ℝ) / α_diam) ≤ M)
    (hMbase_top : c₀ * C_upper / h_top ^ (finrank ℝ E - 1) < M_base)
    (hMbase_dec : c₀ * C_upper *
      (8 * (L_grad * C_diam + 1)) ^ (((finrank ℝ E - 1 : ℕ) : ℝ) / α_diam) ≤ M_base)
    (hDvit_pos : 0 < D_vit) (hγ_pos : 0 < γ) (hε₀_pos : 0 < ε₀) (hq_lt1 : M ^ ε₀ * γ < 1)
    (hlam4_eq : lam4 = (4 : ℝ≥0) ^ finrank ℝ E * lam)
    (hLam4_eq : Lam4 = (4 : ℝ≥0) ^ finrank ℝ E * Lam)
    (hHouter_eq : H_outer = (H_w0 / 2) / 4) (hhmax_eq : h_max = h_wmax / 4)
    (hCdiam_eq : C_diam = C_wdiam * (4 : ℝ) ^ α_diam)
    (hCupper_eq : C_upper = (finrank ℝ E : ℝ) * (4 * 1 / r) ^ (2 * (finrank ℝ E - 1)) *
      max 1 (C_lo : ℝ) * ((Lam : ℝ) + 1) * ((μ (ball (0 : E) 1)).toReal) ^ 2)
    (hL_eq : L = (C_int * (64 * θ ^ 2 / r ^ 2) * R_step * D_vit) / (c₀ * δ₁))
    (hγ_eq : γ = L / (L + 1)) (hRstep_eq : R_step = 32 / r ^ 2)
    (hHw : ∀ (G : Set E) [DecidablePred (· ∈ G)] (w : E → ℝ),
      IsOpen G → G ⊆ ball 0 1 → ConvexOn ℝ G w → ContinuousOn w (closure G) →
      (∀ x ∈ frontier G, w x = 0) →
      (lam4 : ℝ≥0∞) • μ.restrict G ≤
        mongeAmpereMeasure μ (fun x ↦ if x ∈ G then (w x : EReal) else ⊤) →
      mongeAmpereMeasure μ (fun x ↦ if x ∈ G then (w x : EReal) else ⊤) ≤
        (Lam4 : ℝ≥0∞) • μ.restrict G →
      ∀ x ∈ G, w x < -1 → ∀ m : E →ₗ[ℝ] ℝ, (∀ y ∈ G, w x + (m y - m x) ≤ w y) →
        closure (convexSection G w x m (H_w0 / 2)) ⊆ G)
    (hwdiam : ∀ (G : Set E) [DecidablePred (· ∈ G)] (w : E → ℝ),
      IsOpen G → G ⊆ ball 0 1 → ConvexOn ℝ G w → ContinuousOn w (closure G) →
      DifferentiableOn ℝ w G → (∀ x ∈ frontier G, w x = 0) →
      (lam4 : ℝ≥0∞) • μ.restrict G ≤
        mongeAmpereMeasure μ (fun x ↦ if x ∈ G then (w x : EReal) else ⊤) →
      mongeAmpereMeasure μ (fun x ↦ if x ∈ G then (w x : EReal) else ⊤) ≤
        (Lam4 : ℝ≥0∞) • μ.restrict G →
      ∀ x ∈ G, w x < -1 → ∀ h : ℝ, 0 < h → h ≤ h_wmax →
        ∀ y ∈ convexSection G w x (fderiv ℝ w x).toLinearMap h,
          ‖y - x‖ ≤ C_wdiam * h ^ α_diam)
    (hLgrad : ∀ (G : Set E) [DecidablePred (· ∈ G)] (v : E → ℝ),
      IsOpen G → G ⊆ ball 0 1 → ConvexOn ℝ G v → ContDiffOn ℝ 2 v G →
      ContinuousOn v (closure G) → (∀ x ∈ frontier G, v x = 0) →
      mongeAmpereMeasure μ (fun x ↦ if x ∈ G then (v x : EReal) else ⊤) ≤
        (Lam : ℝ≥0∞) • μ.restrict G →
      ∀ z ∈ G, v z < -(1 / 4) → ‖fderiv ℝ v z‖ ≤ L_grad)
    (hCL1 : ∀ (G : Set E) [DecidablePred (· ∈ G)] (v : E → ℝ),
      IsOpen G → G ⊆ ball 0 1 → ConvexOn ℝ G v → ContDiffOn ℝ 2 v G →
      ContinuousOn v (closure G) → (∀ x ∈ frontier G, v x = 0) →
      mongeAmpereMeasure μ (fun x ↦ if x ∈ G then (v x : EReal) else ⊤) ≤
        (Lam : ℝ≥0∞) • μ.restrict G →
      ∫⁻ x in {y ∈ G | v y < -(1 / 4)}, ENNReal.ofReal (Δ v x) ∂μ ≤ ENNReal.ofReal C_L1 * μ G)
    (hnorm : ∀ s : Set E, Convex ℝ s → Bornology.IsBounded s → (interior s).Nonempty →
      ∃ T : E ≃ᵃ[ℝ] E, ball 0 r ⊆ T '' s ∧ T '' s ⊆ ball 0 1)
    (hsec_int : ∀ (G : Set E) [DecidablePred (· ∈ G)] (v : E → ℝ) (y : E) (ℓ : E →ₗ[ℝ] ℝ)
      (H : ℝ) (T : E ≃ᵃ[ℝ] E),
      IsOpen G → ConvexOn ℝ G v → ContDiffOn ℝ 2 v G → y ∈ G →
      (∀ x ∈ G, v y + (ℓ x - ℓ y) ≤ v x) → 0 < H →
      Bornology.IsBounded (convexSection G v y ℓ H) →
      closure (convexSection G v y ℓ H) ⊆ G →
      ball 0 r ⊆ T '' convexSection G v y ℓ H →
      T '' convexSection G v y ℓ H ⊆ ball 0 1 →
      (lam : ℝ≥0∞) • μ.restrict G ≤
        mongeAmpereMeasure μ (fun x ↦ if x ∈ G then (v x : EReal) else ⊤) →
      mongeAmpereMeasure μ (fun x ↦ if x ∈ G then (v x : EReal) else ⊤) ≤
        (Lam : ℝ≥0∞) • μ.restrict G →
      ∫⁻ x in convexSection G v y ℓ (H / 2), ENNReal.ofReal (Δ v x) ∂μ ≤
          ENNReal.ofReal (C_int * (H * frobSq (T.linear : E →ₗ[ℝ] E))) *
            μ (convexSection G v y ℓ H) ∧
        ∃ E_sub : Set E, E_sub ⊆ convexSection G v y ℓ (H / 2) ∧ MeasurableSet E_sub ∧
          ENNReal.ofReal δ₁ * μ (convexSection G v y ℓ H) ≤ μ E_sub ∧
          ∀ x ∈ E_sub, c₀ * (H * frobSq (T.linear : E →ₗ[ℝ] E)) ≤ Δ v x ∧
            Δ v x ≤ M₀ * (H * frobSq (T.linear : E →ₗ[ℝ] E)))
    (hvit_all : ∀ (G : Set E) [DecidablePred (· ∈ G)] (v : E → ℝ) (D S : Set E)
      (c : S → E) (ℓ : S → E →ₗ[ℝ] ℝ) (h : S → ℝ),
      IsOpen G → ConvexOn ℝ G v →
      (∀ z ∈ D, ∀ m : E →ₗ[ℝ] ℝ, (∀ y ∈ G, v z + (m y - m z) ≤ v y) →
        Bornology.IsBounded (convexSection G v z m H_outer) ∧
        closure (convexSection G v z m H_outer) ⊆ G) →
      (lam : ℝ≥0∞) • μ.restrict G ≤
        mongeAmpereMeasure μ (fun x ↦ if x ∈ G then (v x : EReal) else ⊤) →
      mongeAmpereMeasure μ (fun x ↦ if x ∈ G then (v x : EReal) else ⊤) ≤
        (Lam : ℝ≥0∞) • μ.restrict G →
      (∀ i, c i ∈ G) → (∀ i, ∀ y ∈ G, v (c i) + (ℓ i y - ℓ i (c i)) ≤ v y) →
      (∀ i, convexSection G v (c i) (ℓ i) (h i) ⊆ D) → (∀ i, 0 < h i) →
      (∀ i, 4 * θ * h i ≤ H_outer) →
      ∃ s : Set S, s.Countable ∧
        s.PairwiseDisjoint (fun i ↦ convexSection G v (c i) (ℓ i) (h i)) ∧
        ∀ i, ∃ j ∈ s, convexSection G v (c i) (ℓ i) (h i) ⊆
          convexSection G v (c j) (ℓ j) (2 * θ ^ 2 * h j))
    (hdbl_all : ∀ (G : Set E) [DecidablePred (· ∈ G)] (v : E → ℝ) (y : E)
      (ℓ : E →ₗ[ℝ] ℝ) (h : ℝ),
      IsOpen G → ConvexOn ℝ G v → y ∈ G → (∀ x ∈ G, v y + (ℓ x - ℓ y) ≤ v x) →
      Bornology.IsBounded (convexSection G v y ℓ (4 * θ ^ 2 * h)) →
      closure (convexSection G v y ℓ (4 * θ ^ 2 * h)) ⊆ G →
      (lam : ℝ≥0∞) • μ.restrict G ≤
        mongeAmpereMeasure μ (fun x ↦ if x ∈ G then (v x : EReal) else ⊤) →
      mongeAmpereMeasure μ (fun x ↦ if x ∈ G then (v x : EReal) else ⊤) ≤
        (Lam : ℝ≥0∞) • μ.restrict G →
      μ (convexSection G v y ℓ (4 * θ ^ 2 * h)) ≤
        ENNReal.ofReal D_vit * μ (convexSection G v y ℓ h))
    (hClo : ∀ (G : Set E) [DecidablePred (· ∈ G)] (v : E → ℝ) (x : E) (ℓ : E →ₗ[ℝ] ℝ) (h : ℝ),
      IsOpen G → ConvexOn ℝ G v → x ∈ G →
      Bornology.IsBounded (convexSection G v x ℓ h) →
      closure (convexSection G v x ℓ h) ⊆ G →
      ENNReal.ofReal h ^ finrank ℝ E ≤
        (C_lo : ℝ≥0∞) * μ (convexSection G v x ℓ h) *
          mongeAmpereMeasure μ (fun y ↦ if y ∈ G then (v y : EReal) else ⊤)
            (convexSection G v x ℓ h))
    (G : Set E) [DecidablePred (· ∈ G)] (v : E → ℝ)
    (hGo : IsOpen G) (hG1 : G ⊆ ball 0 1) (hv : ConvexOn ℝ G v) (hv_cd : ContDiffOn ℝ 2 v G)
    (hvc : ContinuousOn v (closure G)) (hfr : ∀ x ∈ frontier G, v x = 0)
    (hMAlo : (lam : ℝ≥0∞) • μ.restrict G ≤
      mongeAmpereMeasure μ (fun x ↦ if x ∈ G then (v x : EReal) else ⊤))
    (hMAhi : mongeAmpereMeasure μ (fun x ↦ if x ∈ G then (v x : EReal) else ⊤) ≤
      (Lam : ℝ≥0∞) • μ.restrict G) :
    ∫⁻ x in {y ∈ G | v y < -(1 / 2)}, ENNReal.ofReal (Δ v x) ^ (1 + ε₀) ∂μ ≤
      ENNReal.ofReal (M_base ^ (1 + ε₀) +
        (M_base * M) ^ ε₀ * C_L1 * (1 - M ^ ε₀ * γ)⁻¹) * μ G := by
  set n := finrank ℝ E
  have hM_pos : 0 < M := by linarith
  have hMbase_pos : 0 < M_base := lt_trans (by positivity) hMbase_top
  have hGb : Bornology.IsBounded G := isBounded_ball.subset hG1
  have hv_cont : ContinuousOn v G := hv.continuousOn hGo
  have hΔ_cont : ContinuousOn (Δ v) G := hv_cd.continuousOn_laplacian hGo
  set w : E → ℝ := fun y ↦ 4 * v y
  have hw_conv : ConvexOn ℝ G w := hv.smul (by norm_num : (0 : ℝ) ≤ 4)
  have hw_cont : ContinuousOn w (closure G) := continuousOn_const.mul hvc
  have hw_diff : DifferentiableOn ℝ w G := (hv_cd.differentiableOn two_ne_zero).const_mul 4
  have hw_fr : ∀ x ∈ frontier G, w x = 0 := fun x hx ↦ by simp [w, hfr x hx]
  have hMAw_eq : mongeAmpereMeasure μ (fun x ↦ if x ∈ G then (w x : EReal) else ⊤) =
      ENNReal.ofReal ((4 : ℝ) ^ n) •
        mongeAmpereMeasure μ (fun x ↦ if x ∈ G then (v x : EReal) else ⊤) := by
    simpa only [w] using
      mongeAmpereMeasure_ite_mul_of_pos μ (Ω := G) (u := v) (by norm_num : (0 : ℝ) < 4)
  have h4n_coe : ENNReal.ofReal ((4 : ℝ) ^ n) = (((4 : ℝ≥0) ^ n : ℝ≥0) : ℝ≥0∞) := by
    rw [ENNReal.ofReal_pow (by norm_num), ENNReal.coe_pow]; congr 1; norm_num
  have hMAw_lo : (lam4 : ℝ≥0∞) • μ.restrict G ≤
      mongeAmpereMeasure μ (fun x ↦ if x ∈ G then (w x : EReal) else ⊤) := by
    rw [hMAw_eq, h4n_coe, hlam4_eq]
    refine Measure.le_iff.2 fun s _ ↦ ?_
    simp only [ENNReal.coe_mul, _root_.smul_apply, smul_eq_mul, mul_assoc]
    have hs := Measure.le_iff'.1 hMAlo s
    simp only [_root_.smul_apply, smul_eq_mul] at hs
    gcongr
  have hMAw_hi : mongeAmpereMeasure μ (fun x ↦ if x ∈ G then (w x : EReal) else ⊤) ≤
      (Lam4 : ℝ≥0∞) • μ.restrict G := by
    rw [hMAw_eq, h4n_coe, hLam4_eq]
    refine Measure.le_iff.2 fun s _ ↦ ?_
    simp only [ENNReal.coe_mul, _root_.smul_apply, smul_eq_mul, mul_assoc]
    have hs := Measure.le_iff'.1 hMAhi s
    simp only [_root_.smul_apply, smul_eq_mul] at hs
    gcongr
  set D : Set E := {z ∈ G | v z < -(1 / 4)}
  have hD_loc : ∀ z ∈ D, ∀ m : E →ₗ[ℝ] ℝ, (∀ y ∈ G, v z + (m y - m z) ≤ v y) →
      Bornology.IsBounded (convexSection G v z m H_outer) ∧
      closure (convexSection G v z m H_outer) ⊆ G := fun z hz m hm ↦ by
    have hsec_eq : convexSection G v z m H_outer =
        convexSection G w z ((4 : ℝ) • m) (H_w0 / 2) := by
      ext y; simp only [mem_convexSection_iff, w, LinearMap.smul_apply, smul_eq_mul, hHouter_eq]
      exact ⟨fun ⟨hy, hlt⟩ ↦ ⟨hy, by linarith only [hlt]⟩,
        fun ⟨hy, hlt⟩ ↦ ⟨hy, by linarith only [hlt]⟩⟩
    rw [hsec_eq]
    have hm4 : ∀ y ∈ G, w z + (((4 : ℝ) • m) y - ((4 : ℝ) • m) z) ≤ w y :=
      fun y hy ↦ by simp only [w, LinearMap.smul_apply, smul_eq_mul]; linarith only [hm y hy]
    exact ⟨hGb.subset convexSection_subset,
      hHw G w hGo hG1 hw_conv hw_cont hw_fr hMAw_lo hMAw_hi z hz.1
        (by dsimp only [w]; linarith only [hz.2]) ((4 : ℝ) • m) hm4⟩
  have hD_diam : ∀ z ∈ G, v z < -(1 / 4) → ∀ h : ℝ, 0 < h → h ≤ h_top →
      ∀ y ∈ convexSection G v z (fderiv ℝ v z).toLinearMap h,
        ‖y - z‖ ≤ C_diam * h ^ α_diam := fun z hzG hvz h hh hhtop y hy ↦ by
    have hfd_w : fderiv ℝ w z = (4 : ℝ) • fderiv ℝ v z :=
      fderiv_const_mul ((hv_cd.contDiffAt (hGo.mem_nhds hzG)).differentiableAt two_ne_zero) 4
    have hyw : y ∈ convexSection G w z (fderiv ℝ w z).toLinearMap (4 * h) := by
      have h1 := (mem_convexSection_iff.1 hy).2
      refine mem_convexSection_iff.2 ⟨convexSection_subset hy, ?_⟩
      simp only [w, hfd_w, ContinuousLinearMap.toLinearMap_smul, LinearMap.smul_apply,
        smul_eq_mul] at h1 ⊢
      linarith only [h1]
    have h4h_le : 4 * h ≤ h_wmax := by
      have hle : h ≤ h_wmax / 4 := hhtop.trans (hhtop_hmax.trans_eq hhmax_eq)
      linarith only [hle]
    have hbd := hwdiam G w hGo hG1 hw_conv hw_cont hw_diff hw_fr hMAw_lo hMAw_hi z hzG
      (by dsimp only [w]; linarith only [hvz]) (4 * h) (mul_pos (by norm_num) hh) h4h_le y hyw
    rw [Real.mul_rpow (by norm_num) hh.le] at hbd
    simpa only [hCdiam_eq, mul_assoc] using hbd
  have hupper : ∀ (z : E) (h : ℝ) (T : E ≃ᵃ[ℝ] E), z ∈ G → 0 < h →
      closure (convexSection G v z (fderiv ℝ v z).toLinearMap h) ⊆ G →
      ball 0 r ⊆ T '' convexSection G v z (fderiv ℝ v z).toLinearMap h →
      T '' convexSection G v z (fderiv ℝ v z).toLinearMap h ⊆ ball 0 1 →
      h * frobSq (T.linear : E →ₗ[ℝ] E) * h ^ (n - 1) ≤ C_upper :=
    fun z h T hzG hh hcl hTr hT1 ↦ by
      rw [hCupper_eq]
      exact height_frobSq_mul_pow_le_of_normalized μ hGo hG1 hh hr_pos one_pos hTr hT1 hMAhi
        (hClo G v z (fderiv ℝ v z).toLinearMap h hGo hv hzG (hGb.subset convexSection_subset) hcl)
  set tk : ℕ → ℝ := fun k ↦ 1 / 4 + (1 / 4) * (1 - (1 / 2 : ℝ) ^ k)
  set A : ℕ → Set E := fun k ↦ {x ∈ G | v x < -tk k ∧ M_base * M ^ k < Δ v x}
  have htk_ge : ∀ k : ℕ, (1 / 4 : ℝ) ≤ tk k := fun k ↦ by
    have hle : (1 / 2 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    dsimp only [tk]; linarith only [hle]
  have htk_lt : ∀ k : ℕ, tk k < 1 / 2 := fun k ↦ by
    have hpos : (0 : ℝ) < (1 / 2 : ℝ) ^ k := pow_pos (by norm_num) k
    dsimp only [tk]; linarith only [hpos]
  have hA_open : ∀ k : ℕ, IsOpen (A k) := fun k ↦ by
    have h1 : IsOpen {x ∈ G | v x < -tk k} := hv_cont.isOpen_inter_preimage hGo isOpen_Iio
    have h2 : IsOpen {x ∈ G | M_base * M ^ k < Δ v x} :=
      hΔ_cont.isOpen_inter_preimage hGo isOpen_Ioi
    have heq : A k = {x ∈ G | v x < -tk k} ∩ {x ∈ G | M_base * M ^ k < Δ v x} := by
      ext x; simp [A]
    rw [heq]; exact h1.inter h2
  have hA_anti : ∀ k : ℕ, A (k + 1) ⊆ A k := fun k x hx ↦ by
    have htk_le : tk k ≤ tk (k + 1) := by
      have hpow : (1 / 2 : ℝ) ^ (k + 1) ≤ (1 / 2 : ℝ) ^ k := by
        rw [pow_succ]; nlinarith only [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) k]
      dsimp only [tk]; linarith only [hpow]
    have hM_le : M_base * M ^ k ≤ M_base * M ^ (k + 1) := by
      rw [pow_succ]
      have h1 : M ^ k ≤ M ^ k * M :=
        le_mul_of_one_le_right (pow_nonneg hM_pos.le k) (by linarith only [hM_ge2])
      exact mul_le_mul_of_nonneg_left h1 hMbase_pos.le
    exact ⟨hx.1, by linarith only [hx.2.1, htk_le], by linarith only [hx.2.2, hM_le]⟩
  have hI0_le : ∫⁻ x in A 0, ENNReal.ofReal (Δ v x) ∂μ ≤ ENNReal.ofReal C_L1 * μ G := by
    have hsub0 : A 0 ⊆ {y ∈ G | v y < -(1 / 4)} := fun x hx ↦ by
      have h0 : tk 0 = 1 / 4 := by simp [tk]
      have h1 : v x < -tk 0 := hx.2.1
      rw [h0] at h1
      exact ⟨hx.1, h1⟩
    exact (lintegral_mono_set hsub0).trans (hCL1 G v hGo hG1 hv hv_cd hvc hfr hMAhi)
  have hcl_top : ∀ z ∈ G, v z < -(1 / 4) →
      closure (convexSection G v z (fderiv ℝ v z).toLinearMap h_top) ⊆ G :=
    fun z hz hvz ↦ by
      have hθsq : 1 ≤ θ ^ 2 := by nlinarith only [hθ_ge1]
      exact (closure_mono (convexSection_mono_height
        (by nlinarith only [hhtop_outer, hθsq, hhtop_pos]))).trans
        (hD_loc z ⟨hz, hvz⟩ (fderiv ℝ v z).toLinearMap (fun y hy ↦ by
          have h1 := fderiv_sub_le_of_convexOn hGo hv hz
            ((hv_cd.contDiffAt (hGo.mem_nhds hz)).differentiableAt two_ne_zero) hy
          simp only [ContinuousLinearMap.coe_coe, ← map_sub] at h1 ⊢; exact h1)).2
  have hdecay_step : ∀ k : ℕ,
      ∫⁻ x in A (k + 1), ENNReal.ofReal (Δ v x) ∂μ ≤
        ENNReal.ofReal γ * ∫⁻ x in A k, ENNReal.ofReal (Δ v x) ∂μ := fun k ↦ by
    rw [hγ_eq, hL_eq]
    exact dfs_decay_step_of_stopping (D := D) (A := A) (tk := tk) (k := k) μ
      hGo hv hv_cd hr_pos hCint_pos hM₀_pos hc₀_pos hδ₁_pos
      hθ_ge1 hMbase_pos hM_pos hRstep_pos hDvit_pos hhtop_outer hM_good hMAlo hMAhi hD_loc
      (fun j ↦ ⟨j.2.1, lt_of_lt_of_le j.2.2.1 (neg_le_neg (htk_ge (k + 1)))⟩) (fun _ ↦ rfl)
      (hA_open (k + 1)) (hA_anti k)
      (fun y hy hvy ↦ ⟨hy, lt_of_lt_of_le hvy (neg_le_neg (htk_ge k))⟩)
      hnorm hsec_int
      (fun c_pt ℓ_pt hx_h hcG hℓs hsubD hhp hhH ↦
        hvit_all G v D (A (k + 1)) c_pt ℓ_pt hx_h hGo hv hD_loc hMAlo hMAhi hcG hℓs hsubD hhp hhH)
      (fun y ℓ h hyG hℓs hbd hcl ↦ hdbl_all G v y ℓ h hGo hv hyG hℓs hbd hcl hMAlo hMAhi)
      (fun p ↦ by
        rw [hRstep_eq]
        exact exists_stopping_section_of_dim_ge_two hn2 hGo hG1 hv hv_cd hr_pos hhtop_pos
          hhtop_le1 hCdiam_pos hα_pos hα_le1 hLgrad_pos hCupper_pos hc₀_pos hMbase_pos hM_ge2 hM_low
          hM_pow hMbase_top hMbase_dec hnorm hcl_top hD_diam
          (fun z hz hvz ↦ hLgrad G v hGo hG1 hv hv_cd hvc hfr hMAhi z hz hvz)
          hupper k p.2.1 p.2.2.1 p.2.2.2)
  have hIk_le : ∀ k : ℕ, ∫⁻ x in A k, ENNReal.ofReal (Δ v x) ∂μ ≤
      ENNReal.ofReal (γ ^ k * C_L1) * μ G := by
    intro k
    induction k with
    | zero => simpa only [pow_zero, one_mul] using hI0_le
    | succ k ih =>
        calc ∫⁻ x in A (k + 1), ENNReal.ofReal (Δ v x) ∂μ
            ≤ ENNReal.ofReal γ * ∫⁻ x in A k, ENNReal.ofReal (Δ v x) ∂μ := hdecay_step k
          _ ≤ ENNReal.ofReal γ * (ENNReal.ofReal (γ ^ k * C_L1) * μ G) := by gcongr
          _ = ENNReal.ofReal (γ ^ (k + 1) * C_L1) * μ G := by
              rw [← mul_assoc, ← ENNReal.ofReal_mul hγ_pos.le, pow_succ']; congr 2; ring
  exact lintegral_rpow_le_of_geometric_decay (A := A) μ
    (hv_cont.isOpen_inter_preimage hGo isOpen_Iio)
    (fun _ hx ↦ hx.1) (hΔ_cont.mono fun _ hx ↦ hx.1) hMbase_pos (by linarith only [hM_ge2])
    hγ_pos hε₀_pos hCL1_pos.le hq_lt1
    (fun k x hx ↦ ⟨hx.1.1, lt_trans hx.1.2 (neg_lt_neg (htk_lt k)), hx.2⟩) hIk_le

/-- **Interior `W^{2, 1+ε}` estimate on normalized domains** (De Philippis–Figalli–Savin 2013).
On an open `G ⊆ ball 0 1` with `v = 0` on `frontier G` and `lam μ ≤ MA_v ≤ Lam μ`, there
exist universal `ε₀ ∈ (0, 1]` and `C_DFS > 0` depending only on `(E, μ, lam, Lam)` such that
`∫⁻ x in {y ∈ G | v y < -1/2}, (Δ v x)^(1+ε₀) ∂μ ≤ C_DFS * μ G`. -/
theorem exists_interior_laplacian_rpow_le_of_normalized (lam Lam : ℝ≥0)
    (hlam : 0 < lam) (hlamLam : lam ≤ Lam) :
    ∃ (ε₀ C_DFS : ℝ), 0 < ε₀ ∧ ε₀ ≤ 1 ∧ 0 < C_DFS ∧
      ∀ (G : Set E) [DecidablePred (· ∈ G)] (v : E → ℝ),
        IsOpen G → G ⊆ ball 0 1 → ConvexOn ℝ G v → ContDiffOn ℝ 2 v G →
        ContinuousOn v (closure G) → (∀ x ∈ frontier G, v x = 0) →
        (lam : ℝ≥0∞) • μ.restrict G ≤
          mongeAmpereMeasure μ (fun x ↦ if x ∈ G then (v x : EReal) else ⊤) →
        mongeAmpereMeasure μ (fun x ↦ if x ∈ G then (v x : EReal) else ⊤) ≤
          (Lam : ℝ≥0∞) • μ.restrict G →
        ∫⁻ x in {y ∈ G | v y < -(1 / 2)}, ENNReal.ofReal (Δ v x) ^ (1 + ε₀) ∂μ ≤
          ENNReal.ofReal C_DFS * μ G := by
  classical
  set n := finrank ℝ E
  have hn_pos : 1 ≤ n := finrank_pos
  -- Case 1: `n = 1` (`Δ v = det D²v ≤ Lam`).
  by_cases hn1 : n = 1
  · refine ⟨1, ((Lam : ℝ) + 1) ^ 2, zero_lt_one, le_rfl, by positivity,
      fun G _ v hGo _ hv hv_cd _ _ _ hMAhi ↦ ?_⟩
    have hdet_le := det_fderiv_gradient_le_of_mongeAmpereMeasure_le_smul μ hGo hv hv_cd hMAhi
    have hpt : ∀ x ∈ {y ∈ G | v y < -(1 / 2)},
        ENNReal.ofReal (Δ v x) ^ (1 + (1 : ℝ)) ≤ ENNReal.ofReal (((Lam : ℝ) + 1) ^ 2) := by
      intro x hx
      have hΔ : Δ v x ≤ (Lam : ℝ) + 1 := by
        rw [laplacian_eq_det_fderiv_gradient_of_finrank_eq_one v x hn1]
        linarith [hdet_le x hx.1]
      rw [show (1 : ℝ) + 1 = ((2 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast,
        ENNReal.ofReal_pow (by positivity)]
      exact pow_le_pow_left' (ENNReal.ofReal_le_ofReal hΔ) 2
    calc ∫⁻ x in {y ∈ G | v y < -(1 / 2)}, ENNReal.ofReal (Δ v x) ^ (1 + (1 : ℝ)) ∂μ
        ≤ ∫⁻ _ in {y ∈ G | v y < -(1 / 2)}, ENNReal.ofReal (((Lam : ℝ) + 1) ^ 2) ∂μ :=
          setLIntegral_mono'
            ((hv.continuousOn hGo).isOpen_inter_preimage hGo isOpen_Iio).measurableSet hpt
      _ = ENNReal.ofReal (((Lam : ℝ) + 1) ^ 2) * μ {y ∈ G | v y < -(1 / 2)} :=
          setLIntegral_const _ _
      _ ≤ ENNReal.ofReal (((Lam : ℝ) + 1) ^ 2) * μ G := by
          gcongr; exact fun _ hx ↦ hx.1
  -- Case 2: `n ≥ 2` (De Philippis–Figalli–Savin discrete dyadic stopping-time argument).
  have hn2 : 2 ≤ n := by omega
  set lam4 : ℝ≥0 := (4 : ℝ≥0) ^ n * lam
  set Lam4 : ℝ≥0 := (4 : ℝ≥0) ^ n * Lam
  have hlam4 : 0 < lam4 := mul_pos (pow_pos (by norm_num) n) hlam
  have hlam4Lam4 : lam4 ≤ Lam4 := mul_le_mul_of_nonneg_left hlamLam (by positivity)
  obtain ⟨H_w0, hHw0_pos, -, hHw⟩ :=
    exists_strictConvexity_height_of_normalized μ lam4 Lam4 hlam4 hlam4Lam4
  obtain ⟨h_wmax, C_wdiam, α_diam, hhwmax_pos, hCwdiam_pos, hα_pos, hα_le1, hwdiam⟩ :=
    exists_section_diam_rpow_le_of_normalized μ lam4 Lam4 hlam4 hlam4Lam4
  obtain ⟨L_grad, hLgrad_pos, hLgrad⟩ :=
    exists_gradient_bound_on_sublevel_of_normalized μ Lam (t := 1 / 4) (by norm_num)
  obtain ⟨C_L1, hCL1_pos, hCL1⟩ :=
    exists_lintegral_laplacian_le_of_normalized μ Lam (t := 1 / 4) (by norm_num) (by norm_num)
  obtain ⟨r, hr_pos, hnorm⟩ := exists_affineEquiv_ball_subset_image_subset_ball E
  obtain ⟨C_int, M₀, c₀, δ₁, hCint_pos, hM₀_pos, hc₀_pos, hδ₁_pos, hsec_int⟩ :=
    exists_laplacian_integral_and_good_subset_of_convexSection μ lam Lam hlam hlamLam hr_pos
  obtain ⟨C_vit, hCvit⟩ := exists_countable_pairwiseDisjoint_convexSection μ (E := E)
  obtain ⟨C_dbl, hCdbl⟩ := exists_measure_convexSection_le_sqrt_mul μ (E := E)
  obtain ⟨C_lo, hClo⟩ :=
    exists_ofReal_pow_le_mul_measure_convexSection_mul_mongeAmpereMeasure μ (E := E)
  set θ : ℝ := 1 + (C_vit : ℝ) * (Lam : ℝ) / (lam : ℝ)
  have hθ_ge1 : 1 ≤ θ := le_add_of_nonneg_right (by positivity)
  set H_outer : ℝ := (H_w0 / 2) / 4
  have hHouter_pos : 0 < H_outer := by positivity
  set h_max : ℝ := h_wmax / 4
  have hhmax_pos : 0 < h_max := by positivity
  set C_diam : ℝ := C_wdiam * (4 : ℝ) ^ α_diam
  have hCdiam_pos : 0 < C_diam := by positivity
  set h_top : ℝ := min 1 (min h_max (H_outer / (4 * θ ^ 2)))
  have hhtop_pos : 0 < h_top := lt_min zero_lt_one (lt_min hhmax_pos (by positivity))
  have hhtop_le1 : h_top ≤ 1 := min_le_left _ _
  have hhtop_hmax : h_top ≤ h_max := (min_le_right _ _).trans (min_le_left _ _)
  have hhtop_outer : 4 * θ ^ 2 * h_top ≤ H_outer := by
    have h1 : h_top ≤ H_outer / (4 * θ ^ 2) := (min_le_right _ _).trans (min_le_right _ _)
    rw [mul_comm]; exact (le_div_iff₀ (by positivity)).1 h1
  set B1 : ℝ := (μ (ball (0 : E) 1)).toReal
  have hB1_pos : 0 < B1 :=
    ENNReal.toReal_pos (measure_ball_pos μ 0 one_pos).ne' measure_ball_lt_top.ne
  set C_lo' : ℝ := max 1 (C_lo : ℝ)
  have hClo'_pos : 0 < C_lo' := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  set C_upper : ℝ := (n : ℝ) * (4 * 1 / r) ^ (2 * (n - 1)) * C_lo' * ((Lam : ℝ) + 1) * B1 ^ 2
  have hCupper_pos : 0 < C_upper := by positivity
  set R_step : ℝ := 32 / r ^ 2
  have hRstep_pos : 0 < R_step := by positivity
  set M : ℝ := max (max 2 (32 / (r ^ 2 * c₀)))
    (max (2 * M₀ * R_step / c₀) ((2 : ℝ) ^ (((n - 1 : ℕ) : ℝ) / α_diam)))
  have hM_ge2 : 2 ≤ M := (le_max_left _ _).trans (le_max_left _ _)
  have hM_pos : 0 < M := by linarith
  have hM_low : 32 / (r ^ 2 * c₀) ≤ M := (le_max_right _ _).trans (le_max_left _ _)
  have hM_good : 2 * M₀ * R_step / c₀ ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  have hM_pow : (2 : ℝ) ^ (((n - 1 : ℕ) : ℝ) / α_diam) ≤ M :=
    (le_max_right _ _).trans (le_max_right _ _)
  set M_base : ℝ := max (c₀ * C_upper / h_top ^ (n - 1) + 1)
    (c₀ * C_upper * (8 * (L_grad * C_diam + 1)) ^ (((n - 1 : ℕ) : ℝ) / α_diam))
  have hMbase_top : c₀ * C_upper / h_top ^ (n - 1) < M_base := by
    have := le_max_left (c₀ * C_upper / h_top ^ (n - 1) + 1)
      (c₀ * C_upper * (8 * (L_grad * C_diam + 1)) ^ (((n - 1 : ℕ) : ℝ) / α_diam))
    linarith
  have hMbase_pos : 0 < M_base := lt_trans (by positivity) hMbase_top
  have hMbase_dec : c₀ * C_upper *
      (8 * (L_grad * C_diam + 1)) ^ (((n - 1 : ℕ) : ℝ) / α_diam) ≤ M_base := le_max_right _ _
  set K_vit : ℝ≥0 := (4 * θ ^ 2).toNNReal
  have hKvit_val : (K_vit : ℝ) = 4 * θ ^ 2 := Real.coe_toNNReal _ (by positivity)
  have hKvit_ge1 : (1 : ℝ≥0) ≤ K_vit := by
    rw [← NNReal.coe_le_coe, NNReal.coe_one, hKvit_val]; nlinarith
  set D_vit : ℝ := max 1 ((NNReal.sqrt (C_dbl * K_vit ^ n * Lam / lam) : ℝ≥0) : ℝ)
  have hDvit_pos : 0 < D_vit := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  set L : ℝ := (C_int * (64 * θ ^ 2 / r ^ 2) * R_step * D_vit) / (c₀ * δ₁)
  have hL_pos : 0 < L := by positivity
  set γ : ℝ := L / (L + 1)
  have hγ_pos : 0 < γ := by positivity
  have hγ_lt1 : γ < 1 := (div_lt_one (by linarith)).2 (by linarith)
  set ε₀ : ℝ := min 1 (Real.log (1 / γ) / (2 * Real.log M))
  have hlogγ_pos : 0 < Real.log (1 / γ) := Real.log_pos ((one_lt_div hγ_pos).2 hγ_lt1)
  have hlogM_pos : 0 < Real.log M := Real.log_pos (by linarith)
  have hε₀_pos : 0 < ε₀ := lt_min zero_lt_one (div_pos hlogγ_pos (by positivity))
  have hε₀_le1 : ε₀ ≤ 1 := min_le_left _ _
  have hq_lt1 : M ^ ε₀ * γ < 1 := by
    have hε_le : ε₀ ≤ Real.log (1 / γ) / (2 * Real.log M) := min_le_right _ _
    have hmul : ε₀ * Real.log M ≤ Real.log (1 / γ) / 2 := by
      have h1 := mul_le_mul_of_nonneg_right hε_le hlogM_pos.le
      refine h1.trans_eq ?_; field_simp
    have hMrpow : M ^ ε₀ ≤ Real.sqrt (1 / γ) := by
      rw [Real.rpow_def_of_pos hM_pos, Real.sqrt_eq_rpow,
        Real.rpow_def_of_pos (one_div_pos.2 hγ_pos), mul_comm (Real.log M)]
      exact Real.exp_le_exp.2 (by linarith)
    have hsqrt : Real.sqrt (1 / γ) * γ = Real.sqrt γ := by
      have hsq : 0 < Real.sqrt γ := Real.sqrt_pos.2 hγ_pos
      rw [Real.sqrt_div zero_le_one, Real.sqrt_one]
      field_simp
      exact (Real.sq_sqrt hγ_pos.le).symm
    have hsq_lt1 : Real.sqrt γ < 1 := by
      rw [Real.sqrt_lt' zero_lt_one]; linarith
    calc M ^ ε₀ * γ ≤ Real.sqrt (1 / γ) * γ := mul_le_mul_of_nonneg_right hMrpow hγ_pos.le
      _ = Real.sqrt γ := hsqrt
      _ < 1 := hsq_lt1
  set C_DFS : ℝ := M_base ^ (1 + ε₀) + (M_base * M) ^ ε₀ * C_L1 * (1 - M ^ ε₀ * γ)⁻¹
  refine ⟨ε₀, C_DFS, hε₀_pos, hε₀_le1, by positivity,
    fun G _ v hGo hG1 hv hv_cd hvc hfr hMAlo hMAhi ↦
      dfs_normalized_dim_ge_two_est μ hn2 hr_pos hCint_pos hM₀_pos hc₀_pos hδ₁_pos hθ_ge1
        hhtop_pos hhtop_le1 hhtop_hmax hhtop_outer hCdiam_pos hα_pos hα_le1 hLgrad_pos hCL1_pos
        hCupper_pos hRstep_pos hM_ge2 hM_low hM_good hM_pow hMbase_top hMbase_dec hDvit_pos hγ_pos
        hε₀_pos hq_lt1 rfl rfl rfl rfl rfl rfl rfl rfl rfl
        (fun G' _ w' hGo' hG1' hw' hwc' hfr' hlo' hhi' x hx hwx m hm ↦
          (hHw G' w' hGo' hG1' hw' hwc' hfr' hlo' hhi' x hx (by linarith) m hm).2)
        (fun G' _ w' hGo' hG1' hw' hwc' hwd' hfr' hlo' hhi' x hx hwx h hh hhmax y hy ↦
          hwdiam G' w' hGo' hG1' hw' hwc' hwd' hfr' hlo' hhi' x hx (by linarith) h hh hhmax y hy)
        hLgrad hCL1 hnorm hsec_int
        (fun G' _ v' D' S' c ℓ h hGo' hv' hDloc' hlo' hhi' hcG' hℓs' hsubD' hhp' hhH' ↦ by
          obtain ⟨s, -, hs_cnt, hs_disj, hs_cov⟩ :=
            hCvit G' v' D' H_outer lam Lam Set.univ c ℓ h hGo' hv' hDloc' hlam hlo' hhi'
              (fun p _ ↦ hcG' p) (fun p _ ↦ hℓs' p) (fun p _ ↦ hsubD' p) (fun p _ ↦ hhp' p)
              (fun p _ ↦ hhH' p)
          exact ⟨s, hs_cnt, hs_disj, fun p ↦ hs_cov p (Set.mem_univ _)⟩)
        (fun G' _ v' y ℓ h hGo' hv' hyG' hℓs' hbd' hcl' hlo' hhi' ↦ by
          have hEqH : (K_vit : ℝ) * h = 4 * θ ^ 2 * h := by rw [hKvit_val]
          have hdbl := hCdbl G' v' y ℓ h K_vit lam Lam hGo' hv' hyG' hℓs' hKvit_ge1
            (by rw [hEqH]; exact hbd') (by rw [hEqH]; exact hcl') hlam hlo' hhi'
          rw [hEqH] at hdbl
          refine hdbl.trans ?_
          have hle : (NNReal.sqrt (C_dbl * K_vit ^ n * Lam / lam) : ℝ≥0∞) ≤
              ENNReal.ofReal D_vit := by
            rw [← ENNReal.ofReal_coe_nnreal]; exact ENNReal.ofReal_le_ofReal (le_max_right _ _)
          gcongr)
        hClo G v hGo hG1 hv hv_cd hvc hfr hMAlo hMAhi⟩

/-- **Interior `W^{2, 1+ε}` estimate on any normalized interior Monge–Ampère section.**
Pullback of `exists_interior_laplacian_rpow_le_of_normalized` to any bounded interior section
`S = convexSection Ω u y ℓ H` normalized by `ball 0 r ⊆ T '' S ⊆ ball 0 1`. -/
theorem exists_interior_laplacian_rpow_le_of_convexSection (lam Lam : ℝ≥0) {r : ℝ}
    (hlam : 0 < lam) (hlamLam : lam ≤ Lam) (hr : 0 < r) :
    ∃ (ε₀ C_sec : ℝ), 0 < ε₀ ∧ ε₀ ≤ 1 ∧ 0 < C_sec ∧
      ∀ (Ω : Set E) [DecidablePred (· ∈ Ω)] (u : E → ℝ) (y : E) (ℓ : E →ₗ[ℝ] ℝ)
        (H : ℝ) (T : E ≃ᵃ[ℝ] E),
        IsOpen Ω → ConvexOn ℝ Ω u → ContDiffOn ℝ 2 u Ω → y ∈ Ω →
        (∀ x ∈ Ω, u y + (ℓ x - ℓ y) ≤ u x) → 0 < H →
        Bornology.IsBounded (convexSection Ω u y ℓ H) →
        closure (convexSection Ω u y ℓ H) ⊆ Ω →
        ball 0 r ⊆ T '' convexSection Ω u y ℓ H →
        T '' convexSection Ω u y ℓ H ⊆ ball 0 1 →
        (lam : ℝ≥0∞) • μ.restrict Ω ≤
          mongeAmpereMeasure μ (fun x ↦ if x ∈ Ω then (u x : EReal) else ⊤) →
        mongeAmpereMeasure μ (fun x ↦ if x ∈ Ω then (u x : EReal) else ⊤) ≤
          (Lam : ℝ≥0∞) • μ.restrict Ω →
        ∫⁻ x in convexSection Ω u y ℓ (H / 2),
            ENNReal.ofReal (Δ u x) ^ (1 + ε₀) ∂μ ≤
          ENNReal.ofReal (C_sec *
            (H * ‖(T.linear : E →ₗ[ℝ] E).toContinuousLinearMap‖ ^ 2) ^ (1 + ε₀)) *
            μ (convexSection Ω u y ℓ H) := by
  classical
  obtain ⟨C_up, hC_up⟩ := exists_mul_measure_convexSection_sq_le_mul_ofReal_pow μ (E := E)
  obtain ⟨C_lo, hC_lo⟩ :=
    exists_ofReal_pow_le_mul_measure_convexSection_mul_mongeAmpereMeasure μ (E := E)
  set n := finrank ℝ E
  set B1 : ℝ := (μ (ball (0 : E) 1)).toReal
  set Br : ℝ := (μ (ball (0 : E) r)).toReal
  have hB1_pos : 0 < B1 :=
    ENNReal.toReal_pos (measure_ball_pos μ 0 one_pos).ne' measure_ball_lt_top.ne
  have hBr_pos : 0 < Br :=
    ENNReal.toReal_pos (measure_ball_pos μ 0 hr).ne' measure_ball_lt_top.ne
  have hlam_pos : (0 : ℝ) < (lam : ℝ) := by exact_mod_cast hlam
  have hLam_pos : (0 : ℝ) < (Lam : ℝ) := lt_of_lt_of_le hlam_pos (by exact_mod_cast hlamLam)
  set c_min : ℝ := 1 / (max 1 (C_lo : ℝ) * (Lam : ℝ) * B1 ^ 2)
  set c_max : ℝ := max 1 (C_up : ℝ) / ((lam : ℝ) * Br ^ 2)
  set lam' : ℝ≥0 := (min ((lam : ℝ) * c_min) ((Lam : ℝ) * c_max)).toNNReal
  set Lam' : ℝ≥0 := (max ((lam : ℝ) * c_min) ((Lam : ℝ) * c_max)).toNNReal
  have hlam'_pos : 0 < lam' := by
    rw [← NNReal.coe_pos, Real.coe_toNNReal _ (by positivity)]
    exact lt_min (by positivity) (by positivity)
  have hlam'_le_Lam' : lam' ≤ Lam' := by
    rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (by positivity),
      Real.coe_toNNReal _ (by positivity)]
    exact min_le_max
  obtain ⟨ε₀, C_DFS, hε₀_pos, hε₀_le1, hCDFS_pos, hDFS⟩ :=
    exists_interior_laplacian_rpow_le_of_normalized μ lam' Lam' hlam'_pos hlam'_le_Lam'
  set C_sec : ℝ := C_DFS * (n : ℝ) ^ (1 + ε₀)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 finrank_pos
  refine ⟨ε₀, C_sec, hε₀_pos, hε₀_le1, by positivity,
    fun Ω _ u y ℓ H T hΩ hu hu_cd hy hℓ hH hSb hSΩ hTr hT1 hMAlo hMAhi ↦ ?_⟩
  set S := convexSection Ω u y ℓ H
  set S_half := convexSection Ω u y ℓ (H / 2)
  set G' := T.symm ⁻¹' S
  have hG'_eq : G' = T '' S := by
    ext x'; simp only [G', mem_preimage, mem_image]
    exact ⟨fun hx' ↦ ⟨T.symm x', hx', T.apply_symm_apply x'⟩,
      fun ⟨x, hx, hxx'⟩ ↦ by simpa [← hxx'] using hx⟩
  rw [← hG'_eq] at hTr hT1
  have huc : ContinuousOn u Ω := hu.continuousOn hΩ
  have hℓc : Continuous ℓ := ℓ.continuous_of_finiteDimensional
  have hSo : IsOpen S := isOpen_convexSection hΩ huc hℓc
  have hS_half_o : IsOpen S_half := isOpen_convexSection hΩ huc hℓc
  set d : ℝ := |LinearMap.det (T.symm.linear : E →ₗ[ℝ] E)|
  have hd_pos : 0 < d := abs_pos.2 (by
    rw [← LinearEquiv.coe_det]; exact (LinearEquiv.det T.symm.linear).ne_zero)
  have hμS : μ S = ENNReal.ofReal d * μ G' := by
    have hS_im : S = T.symm '' G' := by
      ext x; simp only [G', mem_image, mem_preimage]
      exact ⟨fun hx ↦ ⟨T x, by simpa using hx, T.symm_apply_apply x⟩,
        fun ⟨z, hz, hzx⟩ ↦ hzx ▸ hz⟩
    conv_lhs => rw [hS_im]
    exact Measure.addHaar_image_affineEquiv μ T.symm G'
  have hμG'_top : μ G' ≠ ⊤ := ne_top_of_le_ne_top measure_ball_lt_top.ne (measure_mono hT1)
  have hμS_lo : ENNReal.ofReal (d * Br) ≤ μ S := by
    rw [hμS, ENNReal.ofReal_mul hd_pos.le, ENNReal.ofReal_toReal measure_ball_lt_top.ne]
    gcongr
  have hμS_hi : μ S ≤ ENNReal.ofReal (d * B1) := by
    rw [hμS, ENNReal.ofReal_mul hd_pos.le, ENNReal.ofReal_toReal measure_ball_lt_top.ne]
    gcongr
  have hratio_lo : c_min ≤ d ^ 2 / H ^ n := by
    have hlo := hC_lo Ω u y ℓ H hΩ hu hy hSb hSΩ
    have hMAS : mongeAmpereMeasure μ (fun x ↦ if x ∈ Ω then (u x : EReal) else ⊤) S ≤
        (Lam : ℝ≥0∞) * ENNReal.ofReal (d * B1) := by
      have h1 := Measure.le_iff'.1 hMAhi S
      rw [_root_.smul_apply, smul_eq_mul, Measure.restrict_apply' hΩ.measurableSet,
        inter_eq_left.2 convexSection_subset] at h1
      exact h1.trans (by gcongr)
    have h1 : ENNReal.ofReal (H ^ n) ≤
        ENNReal.ofReal (max 1 (C_lo : ℝ) * (Lam : ℝ) * (d * B1) ^ 2) := by
      have hClo_le : (C_lo : ℝ≥0∞) ≤ ENNReal.ofReal (max 1 (C_lo : ℝ)) := by
        rw [← ENNReal.ofReal_coe_nnreal]; exact ENNReal.ofReal_le_ofReal (le_max_right _ _)
      calc ENNReal.ofReal (H ^ n) = ENNReal.ofReal H ^ n := ENNReal.ofReal_pow hH.le n
        _ ≤ (C_lo : ℝ≥0∞) * μ S *
              mongeAmpereMeasure μ (fun x ↦ if x ∈ Ω then (u x : EReal) else ⊤) S := hlo
        _ ≤ ENNReal.ofReal (max 1 (C_lo : ℝ)) * ENNReal.ofReal (d * B1) *
              ((Lam : ℝ≥0∞) * ENNReal.ofReal (d * B1)) := by gcongr
        _ = ENNReal.ofReal (max 1 (C_lo : ℝ) * (Lam : ℝ) * (d * B1) ^ 2) := by
              rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (by positivity),
                ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
              congr 1; ring
    have hreal := (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h1
    rw [show c_min = 1 / (max 1 (C_lo : ℝ) * (Lam : ℝ) * B1 ^ 2) from rfl,
      div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hratio_hi : d ^ 2 / H ^ n ≤ c_max := by
    have hup := hC_up Ω u y ℓ H lam hΩ hu hℓ hSb hSΩ hMAlo
    have h1 : ENNReal.ofReal ((lam : ℝ) * (d * Br) ^ 2) ≤
        ENNReal.ofReal (max 1 (C_up : ℝ) * H ^ n) := by
      have hCup_le : (C_up : ℝ≥0∞) ≤ ENNReal.ofReal (max 1 (C_up : ℝ)) := by
        rw [← ENNReal.ofReal_coe_nnreal]; exact ENNReal.ofReal_le_ofReal (le_max_right _ _)
      calc ENNReal.ofReal ((lam : ℝ) * (d * Br) ^ 2)
          = (lam : ℝ≥0∞) * (ENNReal.ofReal (d * Br)) ^ 2 := by
              rw [ENNReal.ofReal_mul hlam_pos.le, ENNReal.ofReal_coe_nnreal,
                ENNReal.ofReal_pow (by positivity)]
        _ ≤ (lam : ℝ≥0∞) * μ S ^ 2 := by gcongr
        _ ≤ (C_up : ℝ≥0∞) * ENNReal.ofReal H ^ n := hup
        _ ≤ ENNReal.ofReal (max 1 (C_up : ℝ)) * ENNReal.ofReal (H ^ n) := by
              rw [← ENNReal.ofReal_pow hH.le n]; gcongr
        _ = ENNReal.ofReal (max 1 (C_up : ℝ) * H ^ n) :=
              (ENNReal.ofReal_mul (by positivity)).symm
    have hreal := (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h1
    rw [show c_max = max 1 (C_up : ℝ) / ((lam : ℝ) * Br ^ 2) from rfl,
      div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  set c_sh : ℝ := ℓ y - u y - H
  set v₀ : E → ℝ := fun x ↦ u x + (-ℓ) x + c_sh
  set v : E → ℝ := fun x ↦ H⁻¹ * v₀ x
  set v' : E → ℝ := fun x' ↦ H⁻¹ * (u (T.symm x') - u y - ℓ (T.symm x' - y) - H)
  have hv'_eq_v : ∀ x' : E, v' x' = v (T.symm x') := fun x' ↦ by
    simp only [v', v, v₀, c_sh, LinearMap.neg_apply, map_sub]; ring
  set Hhomeo : E ≃ₜ E := (AffineEquiv.toContinuousAffineEquiv T.symm).toHomeomorph
  have hG'o : IsOpen G' := hSo.preimage Hhomeo.continuous
  have hv_conv : ConvexOn ℝ S v :=
    (convexOn_convexSection_add_linearMap hu (-ℓ) c_sh).smul (inv_pos.2 hH).le
  have hv_cont : ContinuousOn v (closure S) :=
    continuousOn_const.mul
      (continuousOn_closure_convexSection_add_linearMap huc hℓc.neg hSΩ c_sh)
  have hv'_conv : ConvexOn ℝ G' v' := by
    have heq : v' = v ∘ (T.symm : E →ᵃ[ℝ] E) := funext hv'_eq_v
    rw [heq]; exact hv_conv.comp_affineMap (T.symm : E →ᵃ[ℝ] E)
  have hv'_cont : ContinuousOn v' (closure G') := by
    have heq : v' = v ∘ Hhomeo := funext hv'_eq_v
    rw [heq]
    exact hv_cont.comp Hhomeo.continuous.continuousOn fun x' hx' ↦ by
      have hcl_eq : closure G' = Hhomeo ⁻¹' closure S := (Hhomeo.preimage_closure S).symm
      rw [hcl_eq] at hx'; exact hx'
  have hv'_cd : ContDiffOn ℝ 2 v' G' := by
    have hT_cd : ContDiff ℝ 2 (T.symm : E → E) := affineEquiv_contDiff T.symm
    have hu_comp : ContDiffOn ℝ 2 (fun x' ↦ u (T.symm x')) G' :=
      hu_cd.comp hT_cd.contDiffOn fun _ hx' ↦ convexSection_subset hx'
    exact contDiffOn_const.mul
      (((hu_comp.sub contDiffOn_const).sub
        (ℓ.toContinuousLinearMap.contDiff.contDiffOn.comp
          (hT_cd.contDiffOn.sub contDiffOn_const) (mapsTo_univ _ _))).sub contDiffOn_const)
  have hv'_fr : ∀ x' ∈ frontier G', v' x' = 0 := fun x' hx' ↦ by
    have hfrS : T.symm x' ∈ frontier S := by
      have h1 : frontier G' = Hhomeo ⁻¹' frontier S := (Hhomeo.preimage_frontier S).symm
      rw [h1] at hx'; exact hx'
    have heq := eq_of_mem_frontier_convexSection hΩ huc hℓc hSΩ hfrS
    rw [hv'_eq_v]
    simp only [v, v₀, c_sh, LinearMap.neg_apply, map_sub] at heq ⊢
    have : u (T.symm x') + -ℓ (T.symm x') + (ℓ y - u y - H) = 0 := by linarith
    rw [this, mul_zero]
  have hMAv : mongeAmpereMeasure μ (fun x ↦ if x ∈ S then (v x : EReal) else ⊤) =
      ENNReal.ofReal ((H⁻¹) ^ n) •
        (mongeAmpereMeasure μ (fun x ↦ if x ∈ Ω then (u x : EReal) else ⊤)).restrict S := by
    rw [show (fun x ↦ if x ∈ S then (v x : EReal) else ⊤) =
        (fun x ↦ if x ∈ S then ((H⁻¹ * v₀ x : ℝ) : EReal) else ⊤) from rfl,
      mongeAmpereMeasure_ite_mul_of_pos μ (inv_pos.2 hH),
      mongeAmpereMeasure_ite_convexSection_add_linearMap μ hΩ hu (-ℓ) c_sh]
  have hMAv'_lo : (lam' : ℝ≥0∞) • μ.restrict G' ≤
      mongeAmpereMeasure μ (fun x' ↦ if x' ∈ G' then (v' x' : EReal) else ⊤) := by
    refine Measure.le_iff.2 fun s hs ↦ ?_
    have heq_f : (fun x' ↦ if x' ∈ G' then (v' x' : EReal) else ⊤) =
        (fun x' ↦ if x' ∈ T.symm ⁻¹' S then (v (T.symm x') : EReal) else ⊤) :=
      funext fun x' ↦ by simp only [G', hv'_eq_v]
    rw [heq_f, mongeAmpereMeasure_ite_comp_symm_apply μ T S v hs, hMAv]
    simp only [_root_.smul_apply, smul_eq_mul, Measure.restrict_apply hs,
      Measure.restrict_apply' hSo.measurableSet]
    have hlo_s := Measure.le_iff'.1 hMAlo (T.symm '' s ∩ S)
    rw [_root_.smul_apply, smul_eq_mul, Measure.restrict_apply' hΩ.measurableSet,
      inter_eq_left.2 (inter_subset_right.trans convexSection_subset)] at hlo_s
    have hμeq : μ (T.symm '' s ∩ S) = ENNReal.ofReal d * μ (s ∩ G') := by
      rw [show T.symm '' s ∩ S = T.symm '' (s ∩ G') by rw [image_inter_preimage],
        Measure.addHaar_image_affineEquiv μ T.symm]
    have hlam'_le :
        (lam' : ℝ≥0∞) ≤ ENNReal.ofReal (d ^ 2 / H ^ n) * (lam : ℝ≥0∞) := by
      rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_coe_nnreal,
        ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [Real.coe_toNNReal _ (by positivity)]
      calc min ((lam : ℝ) * c_min) ((Lam : ℝ) * c_max)
          ≤ (lam : ℝ) * c_min := min_le_left _ _
        _ ≤ (lam : ℝ) * (d ^ 2 / H ^ n) := by gcongr
        _ = d ^ 2 / H ^ n * (lam : ℝ) := by ring
    calc (lam' : ℝ≥0∞) * μ (s ∩ G')
        ≤ (ENNReal.ofReal (d ^ 2 / H ^ n) * (lam : ℝ≥0∞)) * μ (s ∩ G') := by gcongr
      _ = ENNReal.ofReal d * (ENNReal.ofReal ((H⁻¹) ^ n) * ((lam : ℝ≥0∞) *
            (ENNReal.ofReal d * μ (s ∩ G')))) := by
          rw [inv_pow, div_eq_mul_inv, ENNReal.ofReal_mul (by positivity),
            ENNReal.ofReal_pow hd_pos.le]; ring
      _ = ENNReal.ofReal d * (ENNReal.ofReal ((H⁻¹) ^ n) *
            ((lam : ℝ≥0∞) * μ (T.symm '' s ∩ S))) := by rw [hμeq]
      _ ≤ _ := by gcongr
  have hMAv'_hi : mongeAmpereMeasure μ (fun x' ↦ if x' ∈ G' then (v' x' : EReal) else ⊤) ≤
      (Lam' : ℝ≥0∞) • μ.restrict G' := by
    refine Measure.le_iff.2 fun s hs ↦ ?_
    have heq_f : (fun x' ↦ if x' ∈ G' then (v' x' : EReal) else ⊤) =
        (fun x' ↦ if x' ∈ T.symm ⁻¹' S then (v (T.symm x') : EReal) else ⊤) :=
      funext fun x' ↦ by simp only [G', hv'_eq_v]
    rw [heq_f, mongeAmpereMeasure_ite_comp_symm_apply μ T S v hs, hMAv]
    simp only [_root_.smul_apply, smul_eq_mul, Measure.restrict_apply hs,
      Measure.restrict_apply' hSo.measurableSet]
    have hhi_s := Measure.le_iff'.1 hMAhi (T.symm '' s ∩ S)
    rw [_root_.smul_apply, smul_eq_mul, Measure.restrict_apply' hΩ.measurableSet,
      inter_eq_left.2 (inter_subset_right.trans convexSection_subset)] at hhi_s
    have hμeq : μ (T.symm '' s ∩ S) = ENNReal.ofReal d * μ (s ∩ G') := by
      rw [show T.symm '' s ∩ S = T.symm '' (s ∩ G') by rw [image_inter_preimage],
        Measure.addHaar_image_affineEquiv μ T.symm]
    have hLam'_ge :
        ENNReal.ofReal (d ^ 2 / H ^ n) * (Lam : ℝ≥0∞) ≤ (Lam' : ℝ≥0∞) := by
      rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_coe_nnreal,
        ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [Real.coe_toNNReal _ (by positivity)]
      calc d ^ 2 / H ^ n * (Lam : ℝ) = (Lam : ℝ) * (d ^ 2 / H ^ n) := by ring
        _ ≤ (Lam : ℝ) * c_max := by gcongr
        _ ≤ max ((lam : ℝ) * c_min) ((Lam : ℝ) * c_max) := le_max_right _ _
    calc ENNReal.ofReal d * (ENNReal.ofReal ((H⁻¹) ^ n) *
            mongeAmpereMeasure μ (fun x ↦ if x ∈ Ω then (u x : EReal) else ⊤)
              (T.symm '' s ∩ S))
        ≤ ENNReal.ofReal d * (ENNReal.ofReal ((H⁻¹) ^ n) *
            ((Lam : ℝ≥0∞) * μ (T.symm '' s ∩ S))) := by gcongr
      _ = ENNReal.ofReal d * (ENNReal.ofReal ((H⁻¹) ^ n) *
            ((Lam : ℝ≥0∞) * (ENNReal.ofReal d * μ (s ∩ G')))) := by rw [hμeq]
      _ = (ENNReal.ofReal (d ^ 2 / H ^ n) * (Lam : ℝ≥0∞)) * μ (s ∩ G') := by
          rw [inv_pow, div_eq_mul_inv, ENNReal.ofReal_mul (by positivity),
            ENNReal.ofReal_pow hd_pos.le]; ring
      _ ≤ (Lam' : ℝ≥0∞) * μ (s ∩ G') := by gcongr
  set G'_half : Set E := {y' ∈ G' | v' y' < -(1 / 2)}
  have hG'_half_o : IsOpen G'_half :=
    (hv'_cont.mono subset_closure).isOpen_inter_preimage hG'o isOpen_Iio
  have hS_half_pre : S_half = T ⁻¹' G'_half := by
    ext x
    simp only [S_half, G'_half, G', S, mem_preimage, mem_ofPred_eq, mem_convexSection_iff,
      v', AffineEquiv.symm_apply_apply]
    constructor
    · rintro ⟨hxΩ, hlt⟩
      refine ⟨⟨hxΩ, by linarith⟩, ?_⟩
      rw [show -(1 / 2 : ℝ) = H⁻¹ * (-(H / 2)) by field_simp]
      exact mul_lt_mul_of_pos_left (by linarith) (inv_pos.2 hH)
    · rintro ⟨⟨hxΩ, _⟩, hlt⟩
      refine ⟨hxΩ, ?_⟩
      rw [show -(1 / 2 : ℝ) = H⁻¹ * (-(H / 2)) by field_simp] at hlt
      have h1 := lt_of_mul_lt_mul_left hlt (inv_pos.2 hH).le
      linarith
  have hDFS_v' := hDFS G' v' hG'o hT1 hv'_conv hv'_cd hv'_cont hv'_fr hMAv'_lo hMAv'_hi
  set K_op : ℝ := (n : ℝ) * (H * ‖(T.linear : E →ₗ[ℝ] E).toContinuousLinearMap‖ ^ 2)
  have hKop_nn : 0 ≤ K_op := by positivity
  have hpt : ∀ x ∈ S_half, ENNReal.ofReal (Δ u x) ^ (1 + ε₀) ≤
      ENNReal.ofReal (K_op ^ (1 + ε₀)) * ENNReal.ofReal (Δ v' (T x)) ^ (1 + ε₀) := by
    intro x hx
    have hxS : x ∈ S := convexSection_mono_height (by linarith) hx
    have hTxG' : T x ∈ G' := by simp [G', hxS]
    have hΔv'_nn : 0 ≤ Δ v' (T x) :=
      (laplacian_nonneg_and_iteratedFDeriv_two_le_of_convexOn hG'o hv'_conv hv'_cd hTxG').1
    have hle : Δ u x ≤ K_op * Δ v' (T x) := by
      have h1 := laplacian_le_mul_frobSq_mul_laplacian_affine (T := T) (y := y) (ℓ := ℓ)
        hSo hH (hu.subset convexSection_subset (convex_convexSection hu))
        (hu_cd.mono convexSection_subset) hxS
      have h2 := frobSq_le_finrank_mul_opNorm_sq (T.linear : E →ₗ[ℝ] E)
      have h3 : H * frobSq (T.linear : E →ₗ[ℝ] E) ≤ K_op := by
        dsimp only [K_op]; nlinarith
      exact h1.trans (mul_le_mul_of_nonneg_right h3 hΔv'_nn)
    calc ENNReal.ofReal (Δ u x) ^ (1 + ε₀)
        ≤ ENNReal.ofReal (K_op * Δ v' (T x)) ^ (1 + ε₀) :=
          ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hle) (by positivity)
      _ = (ENNReal.ofReal K_op * ENNReal.ofReal (Δ v' (T x))) ^ (1 + ε₀) := by
          rw [ENNReal.ofReal_mul hKop_nn]
      _ = ENNReal.ofReal K_op ^ (1 + ε₀) * ENNReal.ofReal (Δ v' (T x)) ^ (1 + ε₀) :=
          ENNReal.mul_rpow_of_nonneg _ _ (by positivity)
      _ = ENNReal.ofReal (K_op ^ (1 + ε₀)) * ENNReal.ofReal (Δ v' (T x)) ^ (1 + ε₀) := by
          rw [ENNReal.ofReal_rpow_of_nonneg hKop_nn (by positivity)]
  have hrpow_K : K_op ^ (1 + ε₀) =
      (n : ℝ) ^ (1 + ε₀) *
        (H * ‖(T.linear : E →ₗ[ℝ] E).toContinuousLinearMap‖ ^ 2) ^ (1 + ε₀) := by
    dsimp only [K_op]; exact Real.mul_rpow hn_pos.le (by positivity)
  calc ∫⁻ x in S_half, ENNReal.ofReal (Δ u x) ^ (1 + ε₀) ∂μ
      ≤ ∫⁻ x in S_half, ENNReal.ofReal (K_op ^ (1 + ε₀)) *
          ENNReal.ofReal (Δ v' (T x)) ^ (1 + ε₀) ∂μ :=
        setLIntegral_mono' hS_half_o.measurableSet hpt
    _ = ENNReal.ofReal (K_op ^ (1 + ε₀)) *
          ∫⁻ x in T ⁻¹' G'_half, ENNReal.ofReal (Δ v' (T x)) ^ (1 + ε₀) ∂μ := by
        rw [lintegral_const_mul', hS_half_pre]; exact ENNReal.ofReal_ne_top
    _ = ENNReal.ofReal (K_op ^ (1 + ε₀)) *
          (ENNReal.ofReal d *
            ∫⁻ y' in G'_half, ENNReal.ofReal (Δ v' y') ^ (1 + ε₀) ∂μ) := by
        rw [setLIntegral_comp_affineEquiv μ T hG'_half_o.measurableSet
          (g := fun y' ↦ ENNReal.ofReal (Δ v' y') ^ (1 + ε₀))]
    _ ≤ ENNReal.ofReal (K_op ^ (1 + ε₀)) *
          (ENNReal.ofReal d * (ENNReal.ofReal C_DFS * μ G')) := by gcongr
    _ = (ENNReal.ofReal (K_op ^ (1 + ε₀)) * ENNReal.ofReal C_DFS) *
          (ENNReal.ofReal d * μ G') := by ring
    _ = ENNReal.ofReal (C_sec *
          (H * ‖(T.linear : E →ₗ[ℝ] E).toContinuousLinearMap‖ ^ 2) ^ (1 + ε₀)) *
          μ S := by
        rw [← hμS, ← ENNReal.ofReal_mul (by positivity), hrpow_K]
        congr 2; dsimp only [C_sec]; ring

end InteriorDFS

end TauCeti.PDE.MongeAmpere
