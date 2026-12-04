module

public import PaperLib.Geometry.Convex.PolyhedralCutting.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Basic.Real.ConjExponents
public import Mathlib.Basic.Real.Sign

import PaperLib.Analysis.NormedSpace.BirkhoffPreserver
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.Normed.Lp.PiLp

/-!
# Convergence Rates for $H(r, A)$-Sequences and Strictly Convex $\ell_p$ Nearest Points

Reusable convergence and variational theory building on
`PaperLib.Geometry.Convex.PolyhedralCutting.Basic`:

1. **General $H(r, A)$-sequence convergence and algebraic rate (`namespace Convex`)**:
   `Convex.hausdorffDist_le_general_rate_of_isHSequence`,
   `Convex.eventually_hausdorffDist_le_general_rate_of_isHSequence`, and
   `Convex.tendsto_hausdorffDist_zero_of_isHSequence`.
2. **Strictly convex $\ell_p$ nearest-point theory (`namespace PiLp`)**:
   `PiLp.existsUnique_mem_nearestPts_of_isClosed_convex`, `PiLp.lpGrad`, `PiLp.lpGradDual`,
   `PiLp.hasFDerivAt_norm`, `PiLp.dotProduct_lpGrad_self`, `PiLp.norm_lpGrad_dual`, and
   `PiLp.dotProduct_lpGrad_sub_nonneg_of_mem_nearestPts`.
3. **Benchmark and hypothesis-sharpness witnesses**:
   `Convex.closedInradius_singleton_zero_real`, `Convex.exists_isHSequence_segment_fin_two`,
   `PiLp.not_unique_nearestPts_ellOne_fin_two`, and `PiLp.norm_lpGrad_witness_fin_two`.
-/

@[expose] public section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Pointwise RealInnerProductSpace

namespace Convex

/-! ### 3. General $H(r, A)$-sequence convergence and algebraic rate -/

section HSequenceRate

private lemma exists_unit_dual_finrank_one {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (h1 : Module.finrank ℝ E = 1) :
    ∃ (e₀ : E) (w₀ : StrongDual ℝ E), ‖e₀‖ = 1 ∧ ‖w₀‖ = 1 ∧ w₀ e₀ = 1 ∧
      (∀ w : StrongDual ℝ E, ‖w‖ = 1 → w = w₀ ∨ w = -w₀) ∧ Function.Injective w₀ := by
  have : FiniteDimensional ℝ E := Module.finite_of_finrank_pos (h1.symm ▸ Nat.zero_lt_one)
  have : Nontrivial E := Module.finrank_pos_iff.mp (h1.symm ▸ Nat.zero_lt_one)
  obtain ⟨x₀, hx₀⟩ := exists_ne (0 : E)
  let e₀ : E := ‖x₀‖⁻¹ • x₀
  have he₀_norm : ‖e₀‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx₀)]
  have he₀_ne : e₀ ≠ 0 := fun h ↦ by simp [h] at he₀_norm
  have hspan : ∀ x : E, ∃ t : ℝ, x = t • e₀ := fun x ↦ by
    obtain ⟨t, ht⟩ := (finrank_eq_one_iff_of_ne_zero' e₀ he₀_ne).mp h1 x; exact ⟨t, ht.symm⟩
  let e : E ≃L[ℝ] ℝ := ContinuousLinearEquiv.ofFinrankEq (by simp [h1])
  have he_e₀ : e e₀ ≠ 0 := fun h ↦ he₀_ne (e.injective (by simpa using h))
  let w₀ : StrongDual ℝ E := (e e₀)⁻¹ • (e : StrongDual ℝ E)
  have hw₀_e₀ : w₀ e₀ = 1 := by
    simp only [w₀, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
      ContinuousLinearEquiv.coe_coe, inv_mul_cancel₀ he_e₀]
  have hop_eq : ∀ w : StrongDual ℝ E, ‖w‖ = |w e₀| := fun w ↦ le_antisymm
    (ContinuousLinearMap.opNorm_le_bound w (abs_nonneg _) fun x ↦ by
      obtain ⟨t, rfl⟩ := hspan x
      rw [map_smul, smul_eq_mul, Real.norm_eq_abs, abs_mul, norm_smul,
        Real.norm_eq_abs, he₀_norm, mul_one, mul_comm])
    (by simpa [he₀_norm, Real.norm_eq_abs] using w.le_opNorm e₀)
  refine ⟨e₀, w₀, he₀_norm, by rw [hop_eq, hw₀_e₀, abs_one], hw₀_e₀, fun w hw_norm ↦ ?_,
    fun x y hxy ↦ ?_⟩
  · rw [hop_eq] at hw_norm
    rcases (abs_eq zero_le_one).mp hw_norm with hpos | hneg
    · left; ext x; obtain ⟨t, rfl⟩ := hspan x; simp [map_smul, hpos, hw₀_e₀]
    · right; ext x; obtain ⟨t, rfl⟩ := hspan x; simp [map_smul, hneg, hw₀_e₀]
  · obtain ⟨tx, rfl⟩ := hspan x; obtain ⟨ty, rfl⟩ := hspan y
    simp only [map_smul, smul_eq_mul, hw₀_e₀, mul_one] at hxy; rw [hxy]

private lemma band_fiber_card_le {α β : Type*} [DecidableEq β] (band : Finset α)
    (M : Finset β) (m_of : α → β) {K_num : ℕ} (_ : 0 < K_num) (slot : α → Fin K_num)
    (hinj : ∀ m ∈ M, Set.InjOn slot ↑(band.filter fun i ↦ m_of i = m))
    (hm_mem : ∀ i ∈ band, m_of i ∈ M) : band.card ≤ M.card * K_num := by
  classical
  have hfiber (m : β) (hm : m ∈ M) : (band.filter fun i ↦ m_of i = m).card ≤ K_num :=
    (Finset.card_le_card_of_injOn slot (fun _ _ ↦ Finset.mem_univ _) (hinj m hm)).trans_eq
      (Finset.card_fin K_num)
  calc band.card
      ≤ (M.biUnion fun m ↦ band.filter fun i ↦ m_of i = m).card :=
        Finset.card_le_card fun i hi ↦ Finset.mem_biUnion.mpr
          ⟨m_of i, hm_mem i hi, Finset.mem_filter.mpr ⟨hi, rfl⟩⟩
    _ ≤ ∑ m ∈ M, (band.filter fun i ↦ m_of i = m).card := Finset.card_biUnion_le
    _ ≤ ∑ _m ∈ M, K_num := Finset.sum_le_sum hfiber
    _ = M.card * K_num := by simp

private lemma outward_offset_diff_ineq {q : ℕ}
    {a₁ a₂ u₁ u₂ v₁ v₂ m : EuclideanSpace ℝ (Fin q)} {d₁ d₂ η ρ c₁ r h : ℝ}
    (hη : 0 < η) (hd₁_nn : 0 ≤ d₁) (hd₁ : d₁ ≤ η) (hu₂ : ‖u₂‖ = 1)
    (h1 : ⟪u₁, a₂ - a₁⟫ ≤ 0) (h2 : ⟪u₂, a₁ - a₂⟫ ≤ 0)
    (hv₁ : v₁ = a₁ + d₁ • u₁) (hv₂ : v₂ = a₂ + d₂ • u₂)
    (hm₁ : dist (a₁ + η • u₁) m ≤ ρ) (hm₂ : dist (a₂ + η • u₂) m ≤ ρ)
    (hv_sep : c₁ * r * h ≤ ‖v₁ - v₂‖) (hρ : ρ = c₁ * r * h / 8) :
    c₁ * r * h / 2 ≤ |d₁ - d₂| := by
  have hα_dist : ‖(a₁ + η • u₁) - (a₂ + η • u₂)‖ ≤ 2 * ρ := calc
    ‖(a₁ + η • u₁) - (a₂ + η • u₂)‖ = dist (a₁ + η • u₁) (a₂ + η • u₂) := (dist_eq_norm _ _).symm
    _ ≤ dist (a₁ + η • u₁) m + dist m (a₂ + η • u₂) := dist_triangle _ _ _
    _ ≤ ρ + ρ := add_le_add hm₁ (by rw [dist_comm]; exact hm₂)
    _ = 2 * ρ := by ring
  have hinner_nn : 0 ≤ ⟪a₁ - a₂, u₁ - u₂⟫ := by
    have ha : -⟪u₁, a₂ - a₁⟫ = ⟪a₁ - a₂, u₁⟫ := by
      rw [← inner_neg_right, neg_sub, real_inner_comm]
    have hb : -⟪u₂, a₁ - a₂⟫ = -⟪a₁ - a₂, u₂⟫ := by rw [real_inner_comm]
    rw [inner_sub_right, ← ha, sub_eq_add_neg, ← hb]; linarith
  have hsq : ‖a₁ - a₂‖ ^ 2 + (η * ‖u₁ - u₂‖) ^ 2 ≤ ‖(a₁ + η • u₁) - (a₂ + η • u₂)‖ ^ 2 := by
    rw [show (a₁ + η • u₁) - (a₂ + η • u₂) = (a₁ - a₂) + η • (u₁ - u₂) by rw [smul_sub]; abel,
      @norm_add_sq_real]
    have hcross : 0 ≤ 2 * ⟪a₁ - a₂, η • (u₁ - u₂)⟫ := by rw [inner_smul_right]; positivity
    rw [norm_smul, Real.norm_of_nonneg hη.le] at *; linarith
  have ha_le : ‖a₁ - a₂‖ ≤ ‖(a₁ + η • u₁) - (a₂ + η • u₂)‖ := by
    nlinarith [sq_nonneg (η * ‖u₁ - u₂‖), norm_nonneg (a₁ - a₂),
      norm_nonneg ((a₁ + η • u₁) - (a₂ + η • u₂))]
  have hu_le : η * ‖u₁ - u₂‖ ≤ ‖(a₁ + η • u₁) - (a₂ + η • u₂)‖ := by
    nlinarith [sq_nonneg ‖a₁ - a₂‖, mul_nonneg hη.le (norm_nonneg (u₁ - u₂)),
      norm_nonneg ((a₁ + η • u₁) - (a₂ + η • u₂))]
  have hv_ub : ‖v₁ - v₂‖ ≤ ‖a₁ - a₂‖ + d₁ * ‖u₁ - u₂‖ + |d₁ - d₂| := by
    rw [hv₁, hv₂, show (a₁ + d₁ • u₁) - (a₂ + d₂ • u₂) =
      (a₁ - a₂) + (d₁ • (u₁ - u₂) + (d₁ - d₂) • u₂) by rw [smul_sub, sub_smul]; abel]
    have htri : ‖d₁ • (u₁ - u₂) + (d₁ - d₂) • u₂‖ ≤ d₁ * ‖u₁ - u₂‖ + |d₁ - d₂| :=
      (norm_add_le _ _).trans_eq (by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg hd₁_nn, Real.norm_eq_abs, hu₂, mul_one])
    linarith [norm_add_le (a₁ - a₂) (d₁ • (u₁ - u₂) + (d₁ - d₂) • u₂)]
  have hdi_le := mul_le_mul_of_nonneg_right hd₁ (norm_nonneg (u₁ - u₂))
  linarith

private lemma band_card_le_of_isHSequence {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (hq : 2 ≤ Module.finrank ℝ E)
    {A : Set E} (hAne : A.Nonempty) (hAcpt : IsCompact A) (hAconv : Convex ℝ A) :
    ∃ C_low > 0, ∃ C_high > 0, ∃ R₂ > 0,
      ∀ {P : ℕ → Set E} {r : ℝ}, IsHSequence A P r → ∀ {k : ℕ} {h : ℝ}, 0 < h →
        let band := (Finset.range k).filter (fun i ↦
          h ≤ Metric.hausdorffDist (P i) A ∧ Metric.hausdorffDist (P i) A < 2 * h)
        (R₂ ≤ h → (band.card : ℝ) ≤ C_high * (1 + r⁻¹) * r⁻¹ ^ (Module.finrank ℝ E - 1)) ∧
          (h ≤ R₂ → (band.card : ℝ) ≤ C_low * (1 + r⁻¹) * r⁻¹ ^ (Module.finrank ℝ E - 1) *
            h ^ (1 - (Module.finrank ℝ E : ℝ))) := by
  let q := Module.finrank ℝ E
  obtain ⟨e, c₁, c₂, hc₁, hc₁_le, he_lb, he_ub⟩ := exists_euclideanEquiv_bounds (by omega : 1 ≤ q)
  have hc₂ : 0 < c₂ := hc₁.trans_le hc₁_le
  let A₂ : Set (EuclideanSpace ℝ (Fin q)) := e '' A
  have hA₂_ne : A₂.Nonempty := hAne.image e
  have hA₂_cpt : IsCompact A₂ := hAcpt.image e.continuous
  have hA₂_cl : IsClosed A₂ := hA₂_cpt.isClosed
  have hA₂_conv : Convex ℝ A₂ := hAconv.linear_image e.toLinearMap
  obtain ⟨R₀, hR₀⟩ := hA₂_cpt.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin q))
  let R₂ : ℝ := max R₀ 1; have hR₂_pos : 0 < R₂ := lt_of_lt_of_le zero_lt_one (le_max_right R₀ 1)
  have hA₂_sub := hR₀.trans (Metric.closedBall_subset_closedBall (le_max_left R₀ 1))
  let C_cov : ℝ := (2 * (q : ℝ)) * (1 + 8 * 3 * Real.sqrt ((q - 1 : ℕ) : ℝ)) ^ (q - 1)
  let K_slope : ℝ := max (4 * c₂ / c₁) 1
  let C_high : ℝ := C_cov * K_slope * ((8 * (1 + 2 * c₂)) / c₁) ^ (q - 1)
  let C_low : ℝ := C_cov * K_slope * ((8 * R₂ * (1 + 2 * c₂)) / c₁) ^ (q - 1)
  refine ⟨C_low, by positivity, C_high, by positivity, R₂, hR₂_pos, ?_⟩
  intro P r hP k h hh band
  have hr_pos : 0 < r := hP.pos
  rcases band.eq_empty_or_nonempty with hemp | hband_ne
  · simp only [hemp, Finset.card_empty, Nat.cast_zero]
    exact ⟨fun _ ↦ by positivity, fun _ ↦ by positivity⟩
  · have hcut := hP.isCuttingSequence
    have hr_le_one : r ≤ 1 := by
      obtain ⟨i₀, hi₀⟩ := hband_ne
      have h_step : Metric.hausdorffDist (P i₀) (P (i₀ + 1)) ≤ Metric.hausdorffDist (P i₀) A := by
        rw [hausdorffDist_eq_directedHausdorffDist (hcut.nonempty (i₀ + 1)) (hcut.isCompact i₀)
            (hcut.antitone (Nat.le_succ i₀)),
          hausdorffDist_eq_directedHausdorffDist hAne (hcut.isCompact i₀) (hcut.subset i₀)]
        exact Metric.directedHausdorffDist_antitone_right (hcut.isCompact i₀).isBounded hAne
          (hcut.subset (i₀ + 1))
      exact (mul_le_iff_le_one_left (hh.trans_le (Finset.mem_filter.mp hi₀).2.1)).mp
        ((hP.step_le i₀).trans h_step)
    have hv'_exists (i : ℕ) (_ : i ∈ band) : ∃ v' ∈ P i,
        r * Metric.hausdorffDist (P i) A ≤ Metric.infDist v' (P (i + 1)) := by
      obtain ⟨v', hv'P, hv'inf⟩ := Metric.exists_mem_infDist_eq_directedHausdorffDist
        (hcut.isCompact i) (hcut.nonempty i)
      exact ⟨v', hv'P, (hP.step_le i).trans <| by
        rw [hausdorffDist_eq_directedHausdorffDist (hcut.nonempty (i + 1)) (hcut.isCompact i)
            (hcut.antitone (Nat.le_succ i)), hv'inf]⟩
    choose v' hv'_mem hv'_inf using fun i : band ↦ hv'_exists i.1 i.2
    obtain ⟨proj, hproj⟩ := VariationalAnalysis.exists_isMetricProj_of_isClosed_convex
      hA₂_ne hA₂_cl hA₂_conv
    let v (i : band) := e (v' i); let a (i : band) := proj (v i)
    let d (i : band) := ‖v i - a i‖
    have ha_mem (i : band) : a i ∈ A₂ := hproj.apply_mem _
    have hhi_band (i : band) := (Finset.mem_filter.mp i.2).2
    have hd_lb (i : band) : c₁ * r * h ≤ d i := by
      obtain ⟨z, hzA, hza⟩ := ha_mem i
      have hdist_le := (mul_le_mul_of_nonneg_left (hhi_band i).1 hr_pos.le).trans
        ((hv'_inf i).trans (Metric.infDist_le_dist_of_mem (hcut.subset (i.1 + 1) hzA)))
      rw [mul_assoc]
      exact (mul_le_mul_of_nonneg_left hdist_le hc₁.le).trans (by
        simpa [d, v, hza, map_sub, dist_eq_norm] using he_lb (v' i - z))
    have hd_ub (i : band) : d i ≤ 2 * c₂ * h := by
      obtain ⟨z', hz'A, hz'dist⟩ := hAcpt.exists_infDist_eq_dist hAne (v' i)
      have hz'_le : dist (v' i) z' ≤ Metric.hausdorffDist (P i.1) A := by
        rw [← hz'dist, hausdorffDist_eq_directedHausdorffDist hAne (hcut.isCompact i.1)
          (hcut.subset i.1)]
        exact Metric.infDist_le_directedHausdorffDist (hcut.isCompact i.1) (hv'_mem i)
      have hproj_opt : d i ≤ dist (e (v' i)) (e z') := by
        simpa [d, v, dist_eq_norm] using hproj.dist_le (v i) ⟨z', hz'A, rfl⟩
      have h2 := he_ub (v' i - z'); rw [map_sub, ← dist_eq_norm, ← dist_eq_norm] at h2
      have h3 : dist (v' i) z' ≤ 2 * h := hz'_le.trans (hhi_band i).2.le
      calc d i ≤ dist (e (v' i)) (e z') := hproj_opt
        _ ≤ c₂ * dist (v' i) z' := h2
        _ ≤ c₂ * (2 * h) := mul_le_mul_of_nonneg_left h3 hc₂.le
        _ = 2 * c₂ * h := by ring
    have hd_pos (i : band) : 0 < d i := lt_of_lt_of_le (by positivity) (hd_lb i)
    let η : ℝ := 2 * c₂ * h; have hη_pos : 0 < η := by positivity
    let u (i : band) := (d i)⁻¹ • (v i - a i); let α (i : band) := a i + η • u i
    have hu_norm (i : band) : ‖u i‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hd_pos i).le),
        inv_mul_cancel₀ (hd_pos i).ne']
    have hu_out (i : band) : ∀ z ∈ A₂, ⟪u i, z - a i⟫ ≤ 0 := fun z hz ↦ by
      rw [inner_smul_left]
      exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (hd_pos i).le)
        ((VariationalAnalysis.mem_nearestPts_iff_inner_le_zero_of_convex hA₂_conv).mp
          (hproj (v i)) |>.2 z hz)
    let ρ : ℝ := c₁ * r * h / 8
    obtain ⟨M, hM_cov, hM_card⟩ := exists_finset_isCover_deviation_euclidean (by omega : 1 ≤ q)
      (N := norm) (c₁ := 1) (c₂ := 1) zero_lt_one (fun _ ↦ by rw [one_mul])
      (fun _ ↦ by rw [one_mul]) norm_add_le (fun t x ↦ by rw [norm_smul, Real.norm_eq_abs])
      hA₂_ne hA₂_cl hA₂_conv (c := (0 : EuclideanSpace ℝ (Fin q))) (R₂ := R₂) (η := η) (ρ := ρ)
      hR₂_pos.le hA₂_sub hη_pos.le (by positivity) (by positivity)
      (by have hle1 : c₁ * r ≤ 2 * c₂ := by nlinarith
          dsimp only [ρ, η]; nlinarith)
    rw [Metric.isCover_iff_subset_iUnion_closedBall] at hM_cov
    have hM_cov' : ∀ i : band, ∃ m ∈ M, dist (α i) m ≤ ρ := fun i ↦ by
      have hi_mem := hM_cov ⟨a i, ha_mem i, u i, hu_norm i, hu_out i, rfl⟩
      simp only [Set.mem_iUnion, Metric.mem_closedBall, exists_prop] at hi_mem
      exact ⟨hi_mem.choose, hi_mem.choose_spec.1,
        by simpa [Real.coe_toNNReal _ (by positivity : 0 ≤ ρ)] using hi_mem.choose_spec.2⟩
    choose m_of hm_mem hm_dist using hM_cov'
    have hv_sep : ∀ i j : band, i ≠ j → c₁ * r * h ≤ ‖v i - v j‖ := fun i j hne ↦ by
      suffices hord : ∀ i₀ j₀ : band, i₀.1 < j₀.1 → c₁ * r * h ≤ ‖v i₀ - v j₀‖ by
        rcases lt_or_gt_of_ne (fun h0 ↦ hne (Subtype.ext h0)) with hlt | hgt
        · exact hord i j hlt
        · rw [norm_sub_rev]; exact hord j i hgt
      intro i₀ j₀ hlt
      have hdist := (mul_le_mul_of_nonneg_left (hhi_band i₀).1 hr_pos.le).trans
        ((hv'_inf i₀).trans (Metric.infDist_le_dist_of_mem
          (hcut.antitone (Nat.succ_le_of_lt hlt) (hv'_mem j₀))))
      rw [mul_assoc]
      exact (mul_le_mul_of_nonneg_left hdist hc₁.le).trans (by
        simpa [v, dist_eq_norm, map_sub] using he_lb (v' i₀ - v' j₀))
    let Δ : ℝ := c₁ * r * h / 2; have hΔ_pos : 0 < Δ := by positivity
    let K_num := Nat.floor (4 * c₂ / (c₁ * r)) + 1
    have hK_bound : (K_num : ℝ) ≤ K_slope * (1 + r⁻¹) := by
      have h1 : (K_num : ℝ) ≤ (4 * c₂ / c₁) * r⁻¹ + 1 := by
        dsimp only [K_num]; push_cast
        linarith [Nat.floor_le (by positivity : 0 ≤ 4 * c₂ / (c₁ * r)),
          show 4 * c₂ / (c₁ * r) = (4 * c₂ / c₁) * r⁻¹ by ring]
      have hK1 : 4 * c₂ / c₁ ≤ K_slope := le_max_left _ _
      have hK2 : 1 ≤ K_slope := le_max_right _ _
      nlinarith [inv_nonneg.mpr hr_pos.le]
    let slot : band → Fin K_num := fun i ↦ ⟨Nat.floor (d i / Δ), Nat.lt_succ_iff.mpr <|
      Nat.floor_mono (by
        dsimp only [Δ]; rw [div_le_div_iff₀ hΔ_pos (by positivity)]
        calc d i * (c₁ * r) ≤ (2 * c₂ * h) * (c₁ * r) := by gcongr; exact hd_ub i
          _ = 4 * c₂ * (c₁ * r * h / 2) := by ring)⟩
    have hband_card : band.card ≤ M.card * K_num := by
      rw [← Finset.card_attach (s := band)]
      refine band_fiber_card_le Finset.univ M m_of (Nat.succ_pos _) slot (fun m _ ↦ ?_)
        (fun i _ ↦ hm_mem i)
      intro i hi j hj hslot; by_contra hne
      have hmi : m_of i = m := (Finset.mem_filter.mp hi).2
      have hmj : m_of j = m := (Finset.mem_filter.mp hj).2
      have hm_eq : m_of i = m_of j := hmi.trans hmj.symm
      have hΔ : Δ ≤ |d i - d j| := outward_offset_diff_ineq hη_pos (hd_pos i).le (hd_ub i)
        (hu_norm j) (hu_out i (a j) (ha_mem j)) (hu_out j (a i) (ha_mem i))
        (by dsimp only [u]; rw [smul_smul, mul_inv_cancel₀ (hd_pos i).ne', one_smul,
          add_sub_cancel])
        (by dsimp only [u]; rw [smul_smul, mul_inv_cancel₀ (hd_pos j).ne', one_smul,
          add_sub_cancel])
        (hm_dist i) (hm_eq ▸ hm_dist j) (hv_sep i j hne) rfl
      have hfl : Nat.floor (d i / Δ) = Nat.floor (d j / Δ) := congrArg Fin.val hslot
      have h1 : |d i / Δ - d j / Δ| < 1 := by
        have hi1 := Nat.floor_le (div_nonneg (hd_pos i).le hΔ_pos.le)
        have hi2 := Nat.lt_floor_add_one (d i / Δ)
        have hj1 := Nat.floor_le (div_nonneg (hd_pos j).le hΔ_pos.le)
        have hj2 := Nat.lt_floor_add_one (d j / Δ)
        rw [hfl] at hi1 hi2; rw [abs_lt]; constructor <;> linarith
      rw [show d i / Δ - d j / Δ = (d i - d j) / Δ by ring, abs_div,
        abs_of_pos hΔ_pos, div_lt_one hΔ_pos] at h1
      linarith
    rw [show (1 : ℝ) + (1 : ℝ)⁻¹ + (1 : ℝ) / (1 : ℝ) ^ 2 = 3 by norm_num] at hM_card
    have hM_mul_K : (band.card : ℝ) ≤ (C_cov * K_slope * (1 + r⁻¹)) * ((R₂ + η) / ρ) ^ (q - 1) :=
      (by exact_mod_cast hband_card : (band.card : ℝ) ≤ (M.card : ℝ) * (K_num : ℝ)).trans
        ((mul_le_mul (by simpa [C_cov] using hM_card) hK_bound (by positivity)
          (by positivity)).trans_eq (by ring))
    refine ⟨fun hR₂h ↦ ?_, fun hhR₂ ↦ ?_⟩
    · have hratio : (R₂ + η) / ρ ≤ ((8 * (1 + 2 * c₂)) / c₁) * r⁻¹ := by
        dsimp only [ρ, η]
        rw [show ((8 * (1 + 2 * c₂)) / c₁) * r⁻¹ = (h * (1 + 2 * c₂)) / (c₁ * r * h / 8) by
          field_simp [hc₁.ne', hr_pos.ne', hh.ne']]
        exact div_le_div_of_nonneg_right (by nlinarith) (by positivity)
      calc (band.card : ℝ) ≤ (C_cov * K_slope * (1 + r⁻¹)) * ((R₂ + η) / ρ) ^ (q - 1) := hM_mul_K
        _ ≤ (C_cov * K_slope * (1 + r⁻¹)) *
            (((8 * (1 + 2 * c₂)) / c₁) ^ (q - 1) * r⁻¹ ^ (q - 1)) := by
            rw [← mul_pow]
            exact mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (by positivity) hratio _) (by positivity)
        _ = C_high * (1 + r⁻¹) * r⁻¹ ^ (q - 1) := by dsimp only [C_high]; ring
    · have hratio : (R₂ + η) / ρ ≤ ((8 * R₂ * (1 + 2 * c₂)) / c₁) * r⁻¹ * h⁻¹ := by
        dsimp only [ρ, η]
        rw [show ((8 * R₂ * (1 + 2 * c₂)) / c₁) * r⁻¹ * h⁻¹ =
          (R₂ * (1 + 2 * c₂)) / (c₁ * r * h / 8) by field_simp [hc₁.ne', hr_pos.ne', hh.ne']]
        exact div_le_div_of_nonneg_right (by nlinarith) (by positivity)
      have hh_pow : (h⁻¹) ^ (q - 1) = h ^ (1 - (q : ℝ)) := by
        rw [← Real.rpow_natCast h⁻¹ (q - 1), Real.inv_rpow hh.le, ← Real.rpow_neg hh.le,
          Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_one]; ring_nf
      calc (band.card : ℝ) ≤ (C_cov * K_slope * (1 + r⁻¹)) * ((R₂ + η) / ρ) ^ (q - 1) := hM_mul_K
        _ ≤ (C_cov * K_slope * (1 + r⁻¹)) *
            (((8 * R₂ * (1 + 2 * c₂)) / c₁) ^ (q - 1) * r⁻¹ ^ (q - 1) * h ^ (1 - (q : ℝ))) := by
            rw [← hh_pow, ← mul_pow, ← mul_pow]
            exact mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (by positivity) hratio _) (by positivity)
        _ = C_low * (1 + r⁻¹) * r⁻¹ ^ (q - 1) * h ^ (1 - (q : ℝ)) := by dsimp only [C_low]; ring

private lemma step_count_le_of_isHSequence {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (hq : 2 ≤ Module.finrank ℝ E)
    {A : Set E} (hAne : A.Nonempty) (hAcpt : IsCompact A) (hAconv : Convex ℝ A) {r : ℝ}
    (hr : 0 < r) :
    ∃ C₁ > 0, ∃ C₂ > 0, ∃ R₂ > 0, ∀ {P : ℕ → Set E}, IsHSequence A P r → ∀ {K_high : ℕ},
      Metric.hausdorffDist (P 0) A / R₂ < (2 : ℝ) ^ K_high → ∀ {k : ℕ},
      1 ≤ k → 0 < Metric.hausdorffDist (P k) A →
      (k : ℝ) ≤ (K_high : ℝ) * C₂ + 2 * C₁ * (Metric.hausdorffDist (P k) A) ^
        (1 - (Module.finrank ℝ E : ℝ)) := by
  obtain ⟨C_low, hC_low, C_high, hC_high, R₂, hR₂, hband⟩ :=
    band_card_le_of_isHSequence hq hAne hAcpt hAconv
  let q := Module.finrank ℝ E
  let C₁ := C_low * (1 + r⁻¹) * r⁻¹ ^ (q - 1); let C₂ := C_high * (1 + r⁻¹) * r⁻¹ ^ (q - 1)
  refine ⟨C₁, by positivity, C₂, by positivity, R₂, hR₂, fun {P} hP {K_high} hK_high {k} _ hhk ↦ ?_⟩
  let h : ℕ → ℝ := fun i ↦ Metric.hausdorffDist (P i) A
  have hanti : Antitone h := antitone_hausdorffDist hP.isCuttingSequence hAne
  obtain ⟨M, hM⟩ := pow_unbounded_of_one_lt (h 0 / h k) one_lt_two
  have hM_mul : h 0 < (2 : ℝ) ^ M * h k := (div_lt_iff₀ hhk).mp hM
  let band : ℕ → Finset ℕ := fun m ↦
    (Finset.range k).filter (fun i ↦ (2 : ℝ) ^ m * h k ≤ h i ∧ h i < (2 : ℝ) ^ (m + 1) * h k)
  have hcover : k ≤ ∑ m ∈ Finset.range (M + 1), (band m).card := by
    rw [← Finset.card_range k]
    refine (Finset.card_le_card fun i hi ↦ ?_).trans Finset.card_biUnion_le
    let S : Finset ℕ := (Finset.range (M + 1)).filter (fun m ↦ (2 : ℝ) ^ m * h k ≤ h i)
    have hS0 : 0 ∈ S := Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.zero_lt_succ M), by simpa using hanti (Finset.mem_range.mp hi).le⟩
    let m := S.max' ⟨0, hS0⟩; have hmS := Finset.max'_mem S ⟨0, hS0⟩
    have hm_lt_M : m < M := by
      by_contra hge; push Not at hge
      have heq : m = M := le_antisymm (Nat.lt_succ_iff.mp (Finset.mem_range.mp
        (Finset.mem_filter.mp hmS).1)) hge
      have hi0 := hanti (Nat.zero_le i); have hm_le := (Finset.mem_filter.mp hmS).2
      dsimp only [m] at heq; rw [heq] at hm_le; linarith
    have hm_ub : h i < (2 : ℝ) ^ (m + 1) * h k := by
      by_contra hge; push Not at hge
      exact absurd (Finset.le_max' S (m + 1) (Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (by omega), hge⟩)) (by omega)
    exact Finset.mem_biUnion.mpr ⟨m, (Finset.mem_filter.mp hmS).1,
      Finset.mem_filter.mpr ⟨hi, (Finset.mem_filter.mp hmS).2, hm_ub⟩⟩
  let low := (Finset.range (M + 1)).filter (fun m ↦ (2 : ℝ) ^ m * h k ≤ R₂)
  let high := (Finset.range (M + 1)).filter (fun m ↦ R₂ < (2 : ℝ) ^ m * h k ∧ (band m).Nonempty)
  have hsplit : (k : ℝ) ≤ (∑ m ∈ low, ((band m).card : ℝ)) + (∑ m ∈ high, ((band m).card : ℝ)) := by
    have hdisj : Disjoint low high :=
      Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ absurd h1 h2.1.not_ge
    have hnat : k ≤ (∑ m ∈ low, (band m).card) + (∑ m ∈ high, (band m).card) := by
      calc k ≤ ∑ m ∈ Finset.range (M + 1), (band m).card := hcover
        _ ≤ ∑ m ∈ low ∪ high, (band m).card := Finset.sum_le_sum_of_ne_zero fun m hm hnz ↦ by
            by_cases hR : (2 : ℝ) ^ m * h k ≤ R₂
            · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hm, hR⟩)
            · push Not at hR
              exact Finset.mem_union_right _ (Finset.mem_filter.mpr
                ⟨hm, hR, Finset.card_pos.mp (Nat.pos_of_ne_zero hnz)⟩)
        _ = (∑ m ∈ low, (band m).card) + (∑ m ∈ high, (band m).card) := Finset.sum_union hdisj
    exact_mod_cast hnat
  have hband_eq (m : ℕ) : band m = (Finset.range k).filter
      (fun i ↦ (2 : ℝ) ^ m * h k ≤ Metric.hausdorffDist (P i) A ∧
        Metric.hausdorffDist (P i) A < 2 * ((2 : ℝ) ^ m * h k)) := by
    ext i; simp [band, h, pow_succ', mul_assoc]
  have hlow_sum : ∑ m ∈ low, ((band m).card : ℝ) ≤ 2 * C₁ * (h k) ^ (1 - (q : ℝ)) := by
    have hterm : ∀ m ∈ low, ((band m).card : ℝ) ≤ C₁ * (h k) ^ (1 - (q : ℝ)) * (2⁻¹ : ℝ) ^ m := by
      intro m hm
      have hm_le := (Finset.mem_filter.mp hm).2
      have hpos_m : 0 < (2 : ℝ) ^ m * h k := by positivity
      have hcard := (hband hP hpos_m (k := k)).2 hm_le
      have hpow_mul : ((2 : ℝ) ^ m * h k) ^ (1 - (q : ℝ)) =
          ((2 : ℝ) ^ (1 - (q : ℝ))) ^ m * (h k) ^ (1 - (q : ℝ)) := by
        rw [Real.mul_rpow (by positivity) hhk.le, ← Real.rpow_natCast (2 : ℝ) m,
          ← Real.rpow_mul (by positivity), mul_comm ((m : ℕ) : ℝ), Real.rpow_mul (by positivity),
          Real.rpow_natCast]
      have h2_le : (2 : ℝ) ^ (1 - (q : ℝ)) ≤ 2⁻¹ := by
        rw [show (2⁻¹ : ℝ) = (2 : ℝ) ^ (-1 : ℝ) by norm_num]
        exact Real.rpow_le_rpow_of_exponent_le one_le_two (by
          have : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
          linarith)
      calc ((band m).card : ℝ) ≤ C₁ * ((2 : ℝ) ^ m * h k) ^ (1 - (q : ℝ)) := by
            rw [hband_eq m]; simpa [C₁] using hcard
        _ = C₁ * (h k) ^ (1 - (q : ℝ)) * ((2 : ℝ) ^ (1 - (q : ℝ))) ^ m := by rw [hpow_mul]; ring
        _ ≤ C₁ * (h k) ^ (1 - (q : ℝ)) * (2⁻¹ : ℝ) ^ m := by gcongr
    have hgeom : ∑ m ∈ low, (2⁻¹ : ℝ) ^ m ≤ 2 := calc
      ∑ m ∈ low, (2⁻¹ : ℝ) ^ m ≤ ∑ m ∈ Finset.range (M + 1), (2⁻¹ : ℝ) ^ m :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦ by positivity
      _ = ((2⁻¹ : ℝ) ^ (M + 1) - 1) / (2⁻¹ - 1) :=
          geom_sum_eq (by norm_num : (2⁻¹ : ℝ) ≠ 1) (M + 1)
      _ = (1 - (2⁻¹ : ℝ) ^ (M + 1)) / (1 - 2⁻¹) := by ring
      _ ≤ 1 / (1 - 2⁻¹) := by gcongr; exact sub_le_self 1 (by positivity)
      _ = 2 := by norm_num
    calc ∑ m ∈ low, ((band m).card : ℝ)
        ≤ ∑ m ∈ low, C₁ * (h k) ^ (1 - (q : ℝ)) * (2⁻¹ : ℝ) ^ m := Finset.sum_le_sum hterm
      _ = C₁ * (h k) ^ (1 - (q : ℝ)) * ∑ m ∈ low, (2⁻¹ : ℝ) ^ m := by rw [← Finset.mul_sum]
      _ ≤ C₁ * (h k) ^ (1 - (q : ℝ)) * 2 := by gcongr
      _ = 2 * C₁ * (h k) ^ (1 - (q : ℝ)) := by ring
  have hhigh_sum : ∑ m ∈ high, ((band m).card : ℝ) ≤ (K_high : ℝ) * C₂ := by
    rcases high.eq_empty_or_nonempty with hemp | hne
    · simp only [hemp, Finset.sum_empty]; positivity
    · let m₀ := high.min' hne
      have hm₀_lt : R₂ < (2 : ℝ) ^ m₀ * h k := (Finset.mem_filter.mp (high.min'_mem hne)).2.1
      have hsub_Ico : high ⊆ Finset.Ico m₀ (m₀ + K_high) := by
        intro m hm
        have hm_le_0 : m₀ ≤ m := Finset.min'_le high m hm
        obtain ⟨i, hi_band⟩ := (Finset.mem_filter.mp hm).2.2
        have hi_lb : (2 : ℝ) ^ m * h k ≤ h i := (Finset.mem_filter.mp hi_band).2.1
        have hi_ub : h i ≤ h 0 := hanti (Nat.zero_le i)
        have hpow_mul : (2 : ℝ) ^ (m - m₀) * ((2 : ℝ) ^ m₀ * h k) = (2 : ℝ) ^ m * h k := by
          rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hm_le_0]
        have h2lt : (2 : ℝ) ^ (m - m₀) < (2 : ℝ) ^ K_high := by
          have h1 : (2 : ℝ) ^ (m - m₀) * R₂ < (2 : ℝ) ^ (m - m₀) * ((2 : ℝ) ^ m₀ * h k) :=
            mul_lt_mul_of_pos_left hm₀_lt (by positivity)
          exact ((lt_div_iff₀ hR₂).mpr (h1.trans_le (hpow_mul.symm ▸ hi_lb.trans hi_ub))).trans
            hK_high
        exact Finset.mem_Ico.mpr ⟨hm_le_0, by
          have := (pow_lt_pow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp h2lt; omega⟩
      have hterm : ∀ m ∈ high, ((band m).card : ℝ) ≤ C₂ := fun m hm ↦ by
        have hm_gt := (Finset.mem_filter.mp hm).2.1
        rw [hband_eq m]
        simpa [C₂] using
          (hband hP (by positivity : 0 < (2 : ℝ) ^ m * h k) (k := k)).1 hm_gt.le
      calc ∑ m ∈ high, ((band m).card : ℝ)
          ≤ ∑ _m ∈ high, C₂ := Finset.sum_le_sum hterm
        _ = (high.card : ℝ) * C₂ := by simp
        _ ≤ ((Finset.Ico m₀ (m₀ + K_high)).card : ℝ) * C₂ := by gcongr
        _ = (K_high : ℝ) * C₂ := by simp [Nat.card_Ico]
  linarith

/-- **Global algebraic rate $O(k^{1 / (1 - q)})$ for general $H(r, A)$-sequences** when
$q = \dim E \ge 2$. -/
theorem hausdorffDist_le_general_rate_of_isHSequence {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (hq : 2 ≤ Module.finrank ℝ E)
    {A : Set E} (hAne : A.Nonempty) (hAcpt : IsCompact A) (hAconv : Convex ℝ A)
    {P : ℕ → Set E} {r : ℝ} (hP : IsHSequence A P r) :
    ∃ Λ > 0, ∀ k : ℕ, 1 ≤ k →
      Metric.hausdorffDist (P k) A ≤ Λ * (k : ℝ) ^ (1 / (1 - (Module.finrank ℝ E : ℝ))) := by
  obtain ⟨C₁, hC₁, C₂, hC₂, R₂, hR₂, hstep⟩ :=
    step_count_le_of_isHSequence hq hAne hAcpt hAconv hP.pos
  let q := Module.finrank ℝ E
  obtain ⟨K_high, hK_high⟩ := pow_unbounded_of_one_lt (Metric.hausdorffDist (P 0) A / R₂) one_lt_two
  have hq_real : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hq_sub : 0 < (q : ℝ) - 1 := by linarith
  let C_tot : ℝ := (K_high : ℝ) * C₂ * (Metric.hausdorffDist (P 0) A) ^ ((q : ℝ) - 1) + 2 * C₁
  have hC_tot : 0 < C_tot := add_pos_of_nonneg_of_pos
    (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hC₂.le)
      (Real.rpow_nonneg Metric.hausdorffDist_nonneg _)) (by positivity)
  refine ⟨C_tot ^ (1 / ((q : ℝ) - 1)), Real.rpow_pos_of_pos hC_tot _, fun k hk1 ↦ ?_⟩
  rcases eq_or_lt_of_le (Metric.hausdorffDist_nonneg (s := P k) (t := A)) with hk0 | hhk
  · rw [← hk0]
    exact mul_nonneg (Real.rpow_pos_of_pos hC_tot _).le (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  · have hband := hstep hP hK_high hk1 hhk
    have hanti := antitone_hausdorffDist hP.isCuttingSequence hAne (Nat.zero_le k)
    have hpow_le : (Metric.hausdorffDist (P k) A) ^ ((q : ℝ) - 1) ≤
        (Metric.hausdorffDist (P 0) A) ^ ((q : ℝ) - 1) :=
      Real.rpow_le_rpow hhk.le hanti hq_sub.le
    have hmul : (k : ℝ) ≤ C_tot * (Metric.hausdorffDist (P k) A) ^ (1 - (q : ℝ)) := by
      have h1 : (K_high : ℝ) * C₂ ≤ (K_high : ℝ) * C₂ *
          (Metric.hausdorffDist (P 0) A) ^ ((q : ℝ) - 1) *
          (Metric.hausdorffDist (P k) A) ^ (1 - (q : ℝ)) := calc
        (K_high : ℝ) * C₂
            = (K_high : ℝ) * C₂ * ((Metric.hausdorffDist (P k) A) ^ ((q : ℝ) - 1) *
                (Metric.hausdorffDist (P k) A) ^ (1 - (q : ℝ))) := by
                  rw [← Real.rpow_add hhk, show ((q : ℝ) - 1) + (1 - (q : ℝ)) = 0 by ring,
                    Real.rpow_zero, mul_one]
          _ ≤ (K_high : ℝ) * C₂ * ((Metric.hausdorffDist (P 0) A) ^ ((q : ℝ) - 1) *
                (Metric.hausdorffDist (P k) A) ^ (1 - (q : ℝ))) := by gcongr
          _ = _ := by ring
      linarith [show C_tot * (Metric.hausdorffDist (P k) A) ^ (1 - (q : ℝ)) =
        (K_high : ℝ) * C₂ * (Metric.hausdorffDist (P 0) A) ^ ((q : ℝ) - 1) *
          (Metric.hausdorffDist (P k) A) ^ (1 - (q : ℝ)) +
        2 * C₁ * (Metric.hausdorffDist (P k) A) ^ (1 - (q : ℝ)) by dsimp only [C_tot]; ring]
    have hinv_le : (Metric.hausdorffDist (P k) A) ^ ((q : ℝ) - 1) ≤ C_tot / (k : ℝ) := by
      have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
      rw [le_div_iff₀ hk_pos]
      calc (Metric.hausdorffDist (P k) A) ^ ((q : ℝ) - 1) * (k : ℝ)
          ≤ (Metric.hausdorffDist (P k) A) ^ ((q : ℝ) - 1) *
              (C_tot * (Metric.hausdorffDist (P k) A) ^ (1 - (q : ℝ))) := by gcongr
        _ = C_tot * ((Metric.hausdorffDist (P k) A) ^ ((q : ℝ) - 1) *
              (Metric.hausdorffDist (P k) A) ^ (1 - (q : ℝ))) := by ring
        _ = C_tot := by rw [← Real.rpow_add hhk, show ((q : ℝ) - 1) + (1 - (q : ℝ)) = 0 by ring,
            Real.rpow_zero, mul_one]
    have hres :=
      Real.rpow_le_rpow (Real.rpow_nonneg hhk.le _) hinv_le (one_div_nonneg.mpr hq_sub.le)
    rw [← Real.rpow_mul hhk.le, mul_one_div_cancel hq_sub.ne', Real.rpow_one,
      Real.div_rpow hC_tot.le (by exact_mod_cast (Nat.zero_le k)),
      div_eq_mul_inv, ← Real.rpow_neg (by exact_mod_cast (Nat.zero_le k)),
      show -(1 / ((q : ℝ) - 1)) = 1 / (1 - (q : ℝ)) by
        have h1q : (1 : ℝ) - (q : ℝ) ≠ 0 := by linarith
        have hq1 : (q : ℝ) - 1 ≠ 0 := hq_sub.ne'
        field_simp; ring] at hres
    exact hres

/-- **Asymptotic rate with explicit leading constant independent of $P$** for $H(r, A)$-sequences
when $q = \dim E \ge 2$. -/
theorem eventually_hausdorffDist_le_general_rate_of_isHSequence {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (hq : 2 ≤ Module.finrank ℝ E) {A : Set E} (hAne : A.Nonempty) (hAcpt : IsCompact A)
    (hAconv : Convex ℝ A) {r : ℝ} (hr : 0 < r) :
    ∃ Λ > 0, ∀ (P : ℕ → Set E) (ε : ℝ), IsHSequence A P r → ε ∈ Set.Ioo 0 1 →
      ∃ N : ℕ, ∀ k ≥ N,
        Metric.hausdorffDist (P k) A ≤
          (1 + ε) * Λ * (k : ℝ) ^ (1 / (1 - (Module.finrank ℝ E : ℝ))) := by
  obtain ⟨C₁, hC₁, C₂, hC₂, R₂, hR₂, hstep⟩ := step_count_le_of_isHSequence hq hAne hAcpt hAconv hr
  let q := Module.finrank ℝ E
  have hq_real : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hq_sub : 0 < (q : ℝ) - 1 := by linarith
  refine ⟨(2 * C₁) ^ (1 / ((q : ℝ) - 1)), Real.rpow_pos_of_pos (by positivity) _, ?_⟩
  intro P ε hP ⟨hε0, _⟩
  let δ : ℝ := 1 - (1 + ε) ^ (1 - (q : ℝ))
  have hδ : 0 < δ := sub_pos.mpr
    (Real.rpow_lt_one_of_one_lt_of_neg (by linarith) (by linarith))
  obtain ⟨K_high, hK_high⟩ := pow_unbounded_of_one_lt (Metric.hausdorffDist (P 0) A / R₂) one_lt_two
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt ((K_high : ℝ) * C₂ / δ)
  refine ⟨max N₀ 1, fun k hk ↦ ?_⟩
  have hk1 : 1 ≤ k := le_trans (le_max_right N₀ 1) hk
  have hkN₀ : (K_high : ℝ) * C₂ / δ < (k : ℝ) :=
    hN₀.trans_le (by exact_mod_cast le_trans (le_max_left N₀ 1) hk)
  rcases eq_or_lt_of_le (Metric.hausdorffDist_nonneg (s := P k) (t := A)) with hk0 | hhk
  · rw [← hk0]; positivity
  · have hband := hstep hP hK_high hk1 hhk
    have hK_lt : (K_high : ℝ) * C₂ < δ * (k : ℝ) :=
      ((div_lt_iff₀ hδ).mp hkN₀).trans_eq (mul_comm _ _)
    have hsub_ring : (1 - δ) * (k : ℝ) = (k : ℝ) - δ * (k : ℝ) := by ring
    have hrem : (1 - δ) * (k : ℝ) ≤ 2 * C₁ * (Metric.hausdorffDist (P k) A) ^ (1 - (q : ℝ)) := by
      linarith
    have h1δ : 1 - δ = (1 + ε) ^ (1 - (q : ℝ)) := by dsimp only [δ]; ring
    rw [h1δ] at hrem
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
    have hpow_le : (Metric.hausdorffDist (P k) A) ^ ((q : ℝ) - 1) ≤
        ((1 + ε) ^ ((q : ℝ) - 1)) * (2 * C₁ / (k : ℝ)) := by
      have hmul : (Metric.hausdorffDist (P k) A) ^ ((q : ℝ) - 1) *
          ((1 + ε) ^ (1 - (q : ℝ)) * (k : ℝ)) ≤ 2 * C₁ := calc
        (Metric.hausdorffDist (P k) A) ^ ((q : ℝ) - 1) * ((1 + ε) ^ (1 - (q : ℝ)) * (k : ℝ))
            ≤ (Metric.hausdorffDist (P k) A) ^ ((q : ℝ) - 1) *
                (2 * C₁ * (Metric.hausdorffDist (P k) A) ^ (1 - (q : ℝ))) := by gcongr
          _ = 2 * C₁ * ((Metric.hausdorffDist (P k) A) ^ ((q : ℝ) - 1) *
                (Metric.hausdorffDist (P k) A) ^ (1 - (q : ℝ))) := by ring
          _ = 2 * C₁ := by rw [← Real.rpow_add hhk, show ((q : ℝ) - 1) + (1 - (q : ℝ)) = 0 by ring,
              Real.rpow_zero, mul_one]
      have hinv1 : ((1 + ε) ^ (1 - (q : ℝ)))⁻¹ = (1 + ε) ^ ((q : ℝ) - 1) := by
        rw [← Real.rpow_neg (by linarith), show -(1 - (q : ℝ)) = (q : ℝ) - 1 by ring]
      rw [← mul_div_assoc, le_div_iff₀ hk_pos]
      calc (Metric.hausdorffDist (P k) A) ^ ((q : ℝ) - 1) * (k : ℝ)
          = (Metric.hausdorffDist (P k) A) ^ ((q : ℝ) - 1) * ((1 + ε) ^ (1 - (q : ℝ)) * (k : ℝ)) *
              (1 + ε) ^ ((q : ℝ) - 1) := by
            rw [mul_assoc, mul_assoc ((1 + ε) ^ (1 - (q : ℝ))), mul_comm (k : ℝ),
              ← mul_assoc ((1 + ε) ^ (1 - (q : ℝ))), ← hinv1,
              mul_inv_cancel₀ (Real.rpow_pos_of_pos (by linarith) _).ne', one_mul]
        _ ≤ 2 * C₁ * (1 + ε) ^ ((q : ℝ) - 1) := by gcongr
        _ = ((1 + ε) ^ ((q : ℝ) - 1)) * (2 * C₁) := by ring
    have hres :=
      Real.rpow_le_rpow (Real.rpow_nonneg hhk.le _) hpow_le (one_div_nonneg.mpr hq_sub.le)
    rw [← Real.rpow_mul hhk.le, mul_one_div_cancel hq_sub.ne', Real.rpow_one,
      Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_mul (by linarith), mul_one_div_cancel hq_sub.ne', Real.rpow_one,
      Real.div_rpow (by positivity) hk_pos.le, div_eq_mul_inv, ← Real.rpow_neg hk_pos.le,
      show -(1 / ((q : ℝ) - 1)) = 1 / (1 - (q : ℝ)) by
        have h1q : (1 : ℝ) - (q : ℝ) ≠ 0 := by linarith
        have hq1 : (q : ℝ) - 1 ≠ 0 := hq_sub.ne'
        field_simp; ring] at hres
    simpa [mul_assoc] using hres

/-- **Convergence of every $H(r, A)$-sequence** to $A$ in Hausdorff distance on any
finite-dimensional real normed space. -/
theorem tendsto_hausdorffDist_zero_of_isHSequence {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {A : Set E} (hAne : A.Nonempty)
    (hAcpt : IsCompact A) (hAconv : Convex ℝ A) {P : ℕ → Set E} {r : ℝ}
    (hP : IsHSequence A P r) :
    Tendsto (fun k ↦ Metric.hausdorffDist (P k) A) atTop (𝓝 0) := by
  by_cases h0 : Module.finrank ℝ E = 0
  · have : Subsingleton E := Module.finrank_zero_iff.mp h0
    have ⟨a, ha⟩ := hAne
    have heq : ∀ k, P k = A := fun k ↦ Set.Subset.antisymm
      (fun x _ ↦ Subsingleton.elim x a ▸ ha) (hP.isCuttingSequence.subset k)
    simp [heq]
  · by_cases h1 : Module.finrank ℝ E = 1
    · obtain ⟨e₀, w₀, he₀, _, hw₀_e₀, hw₀_dich, hw₀_inj⟩ := exists_unit_dual_finrank_one h1
      obtain ⟨I, ω, _, hω_norm, hP0⟩ := hP.isCuttingSequence.2.1
      have ⟨a, haA⟩ := hAne
      obtain ⟨R, hR⟩ := hP.isCuttingSequence.1.isCompact.isBounded.subset_closedBall a
      have hR0 : 0 ≤ R := by
        simpa using Metric.mem_closedBall.mp (hR (hP.isCuttingSequence.2.2.1 haA))
      have hw_pos : ∃ i, ω i = w₀ := by
        by_contra hnone; push Not at hnone
        have hall : ∀ i, ω i = -w₀ :=
          fun i ↦ (hw₀_dich (ω i) (hω_norm i)).resolve_left fun h ↦ hnone i h
        have hmem : a + (R + 1) • e₀ ∈ P 0 := by
          rw [hP0, mem_iInter]; intro i; rw [hall i, mem_supportHalfspace_iff]
          have hs := apply_le_supportVal_of_isCompact hAcpt (-w₀) haA
          simp only [neg_apply, map_add, map_smul, smul_eq_mul, hw₀_e₀] at hs ⊢
          linarith
        have hdist : ‖(R + 1) • e₀‖ ≤ R := by
          simpa [dist_eq_norm] using Metric.mem_closedBall.mp (hR hmem)
        rw [norm_smul, Real.norm_of_nonneg (by linarith), he₀, mul_one] at hdist
        linarith
      have hw_neg : ∃ i, ω i = -w₀ := by
        by_contra hnone; push Not at hnone
        have hall : ∀ i, ω i = w₀ :=
          fun i ↦ (hw₀_dich (ω i) (hω_norm i)).resolve_right fun h ↦ hnone i h
        have hmem : a - (R + 1) • e₀ ∈ P 0 := by
          rw [hP0, mem_iInter]; intro i; rw [hall i, mem_supportHalfspace_iff]
          have hs := apply_le_supportVal_of_isCompact hAcpt w₀ haA
          simp only [map_sub, map_smul, smul_eq_mul, hw₀_e₀, mul_one] at hs ⊢
          linarith
        have hdist : ‖(a - (R + 1) • e₀) - a‖ ≤ R := by
          rw [← dist_eq_norm]; exact Metric.mem_closedBall.mp (hR hmem)
        rw [show (a - (R + 1) • e₀) - a = -(R + 1) • e₀ by module, norm_smul, norm_neg,
          Real.norm_of_nonneg (by linarith), he₀, mul_one] at hdist
        linarith
      obtain ⟨i₁, hi₁⟩ := hw_pos; obtain ⟨i₂, hi₂⟩ := hw_neg
      obtain ⟨a₁, ha₁, hwa₁⟩ := exists_mem_eq_supportVal hAne hAcpt w₀
      obtain ⟨a₂, ha₂, hwa₂⟩ := exists_mem_eq_supportVal hAne hAcpt (-w₀)
      have hP0_sub : P 0 ⊆ A := fun x hx ↦ by
        have hx_i (i : Fin I) : x ∈ supportHalfspace A (ω i) := (mem_iInter.mp (hP0 ▸ hx)) i
        have hle1 : w₀ x ≤ w₀ a₁ := by
          have h := mem_supportHalfspace_iff.mp (hx_i i₁); rw [hi₁, ← hwa₁] at h; exact h
        have hle2 : w₀ a₂ ≤ w₀ x := by
          have h := mem_supportHalfspace_iff.mp (hx_i i₂)
          rw [hi₂, ← hwa₂, neg_apply, neg_apply] at h
          linarith
        have hconv_img : Convex ℝ (w₀ '' A) := hAconv.linear_image w₀.toLinearMap
        have hseg : w₀ x ∈ segment ℝ (w₀ a₂) (w₀ a₁) := by
          rw [segment_eq_Icc (hle2.trans hle1)]; exact ⟨hle2, hle1⟩
        obtain ⟨y, hyA, hyx⟩ := hconv_img.segment_subset ⟨a₂, ha₂, rfl⟩ ⟨a₁, ha₁, rfl⟩ hseg
        exact hw₀_inj hyx ▸ hyA
      have heq : ∀ k, P k = A := fun k ↦ Set.Subset.antisymm
        ((hP.isCuttingSequence.antitone (Nat.zero_le k)).trans hP0_sub)
        (hP.isCuttingSequence.subset k)
      simp [heq]
    · have hq2 : 2 ≤ Module.finrank ℝ E := by omega
      obtain ⟨Λ, _, hrate⟩ := hausdorffDist_le_general_rate_of_isHSequence hq2 hAne hAcpt hAconv hP
      have hexp : 1 / (1 - (Module.finrank ℝ E : ℝ)) < 0 := by
        have h2 : (2 : ℝ) ≤ (Module.finrank ℝ E : ℝ) := by exact_mod_cast hq2
        exact div_neg_of_pos_of_neg zero_lt_one (by linarith)
      have htend :
          Tendsto (fun k : ℕ ↦ Λ * (k : ℝ) ^ (1 / (1 - (Module.finrank ℝ E : ℝ)))) atTop (𝓝 0) := by
        simpa using tendsto_const_nhds.mul
          ((tendsto_rpow_neg_atTop (neg_pos.mpr hexp)).comp tendsto_natCast_atTop_atTop)
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htend
        (Eventually.of_forall fun _ ↦ Metric.hausdorffDist_nonneg)
        (eventually_atTop.mpr ⟨1, hrate⟩)

end HSequenceRate

end Convex

/-! ### 4. Strictly convex $\ell_p$ nearest-point theory -/

namespace PiLp

section NearestPointAndGradient

/-- Existence and uniqueness of metric nearest points onto nonempty closed convex sets in
`PiLp p (fun _ : ι ↦ ℝ)` for $1 < p < \infty$. -/
theorem existsUnique_mem_nearestPts_of_isClosed_convex {ι : Type*} [Fintype ι]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p.toReal)
    {A : Set (PiLp p (fun _ : ι ↦ ℝ))} (hAne : A.Nonempty) (hAcl : IsClosed A)
    (hAconv : Convex ℝ A) (v : PiLp p (fun _ : ι ↦ ℝ)) :
    ∃! y, y ∈ VariationalAnalysis.nearestPts A v := by
  have hp_pos : 0 < p.toReal := zero_lt_one.trans hp
  obtain ⟨y, hy⟩ := VariationalAnalysis.nonempty_nearestPts_of_isClosed hAne hAcl v
  refine ⟨y, hy, fun z hz ↦ ?_⟩
  by_contra hne
  have hdist_eq : dist v z = dist v y := VariationalAnalysis.dist_eq_of_mem_nearestPts hz hy
  have hne_vec : v - z ≠ v - y := fun h ↦ hne (sub_right_inj.mp h)
  have hmid_mem : (2⁻¹ : ℝ) • z + (2⁻¹ : ℝ) • y ∈ A :=
    hAconv hz.1 hy.1 (by norm_num) (by norm_num) (by norm_num)
  let x₁ := v - z; let x₂ := v - y
  have hnorm_eq : ‖x₁‖ = ‖x₂‖ := by simpa [x₁, x₂, dist_eq_norm] using hdist_eq
  have hsum_eq : ∀ u : PiLp p (fun _ : ι ↦ ℝ), ∑ i : ι, |u i| ^ p.toReal = ‖u‖ ^ p.toReal :=
    fun u ↦ by
      rw [PiLp.norm_eq_sum hp_pos, ← Real.rpow_mul (Finset.sum_nonneg fun _ _ ↦ by positivity),
        one_div_mul_cancel hp_pos.ne', Real.rpow_one]
      simp [Real.norm_eq_abs]
  have hle_coord : ∀ i : ι, |(2⁻¹ : ℝ) * x₁ i + (2⁻¹ : ℝ) * x₂ i| ^ p.toReal ≤
      2⁻¹ * |x₁ i| ^ p.toReal + 2⁻¹ * |x₂ i| ^ p.toReal := fun i ↦ by
    have htri : |(2⁻¹ : ℝ) * x₁ i + (2⁻¹ : ℝ) * x₂ i| ≤ 2⁻¹ * |x₁ i| + 2⁻¹ * |x₂ i| :=
      (abs_add_le _ _).trans_eq (by
        rw [abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2⁻¹)])
    have hconv := (convexOn_rpow hp.le).2 (abs_nonneg (x₁ i)) (abs_nonneg (x₂ i))
      (by positivity : (0 : ℝ) ≤ 2⁻¹) (by positivity : (0 : ℝ) ≤ 2⁻¹) (by norm_num)
    exact (Real.rpow_le_rpow (abs_nonneg _) htri hp_pos.le).trans
      (by simpa [smul_eq_mul] using hconv)
  obtain ⟨i₀, hi₀⟩ : ∃ i : ι, x₁ i ≠ x₂ i := by
    by_contra hall; push Not at hall; exact hne_vec (by ext i; exact hall i)
  have hlt_coord : |(2⁻¹ : ℝ) * x₁ i₀ + (2⁻¹ : ℝ) * x₂ i₀| ^ p.toReal <
      2⁻¹ * |x₁ i₀| ^ p.toReal + 2⁻¹ * |x₂ i₀| ^ p.toReal := by
    by_cases habs : |x₁ i₀| = |x₂ i₀|
    · have hopp : x₁ i₀ = -x₂ i₀ := (abs_eq_abs.mp habs).resolve_left fun h ↦ hi₀ h
      rw [hopp, show (2⁻¹ : ℝ) * -x₂ i₀ + 2⁻¹ * x₂ i₀ = 0 by ring, abs_zero,
        Real.zero_rpow hp_pos.ne', abs_neg]
      have hpos_i : 0 < |x₂ i₀| ^ p.toReal :=
        Real.rpow_pos_of_pos (abs_pos.mpr fun h0 ↦ hi₀ (by rw [hopp, h0, neg_zero])) _
      linarith
    · have htri : |(2⁻¹ : ℝ) * x₁ i₀ + (2⁻¹ : ℝ) * x₂ i₀| ≤ 2⁻¹ * |x₁ i₀| + 2⁻¹ * |x₂ i₀| :=
        (abs_add_le _ _).trans_eq (by
          rw [abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2⁻¹)])
      have hsc := (strictConvexOn_rpow hp).2 (abs_nonneg (x₁ i₀)) (abs_nonneg (x₂ i₀)) habs
        (by positivity : (0 : ℝ) < 2⁻¹) (by positivity : (0 : ℝ) < 2⁻¹) (by norm_num)
      exact (Real.rpow_le_rpow (abs_nonneg _) htri hp_pos.le).trans_lt
        (by simpa [smul_eq_mul] using hsc)
  have hsum_lt : ∑ i : ι, |((2⁻¹ : ℝ) • x₁ + (2⁻¹ : ℝ) • x₂) i| ^ p.toReal <
      ∑ i : ι, (2⁻¹ * |x₁ i| ^ p.toReal + 2⁻¹ * |x₂ i| ^ p.toReal) :=
    Finset.sum_lt_sum (fun i _ ↦ by simpa [PiLp.add_apply, PiLp.smul_apply] using hle_coord i)
      ⟨i₀, Finset.mem_univ i₀, by simpa [PiLp.add_apply, PiLp.smul_apply] using hlt_coord⟩
  have hnorm_lt : ‖(2⁻¹ : ℝ) • x₁ + (2⁻¹ : ℝ) • x₂‖ < ‖x₂‖ := by
    have hpow_lt : ‖(2⁻¹ : ℝ) • x₁ + (2⁻¹ : ℝ) • x₂‖ ^ p.toReal < ‖x₂‖ ^ p.toReal := by
      calc ‖(2⁻¹ : ℝ) • x₁ + (2⁻¹ : ℝ) • x₂‖ ^ p.toReal
          = ∑ i : ι, |((2⁻¹ : ℝ) • x₁ + (2⁻¹ : ℝ) • x₂) i| ^ p.toReal := (hsum_eq _).symm
        _ < ∑ i : ι, (2⁻¹ * |x₁ i| ^ p.toReal + 2⁻¹ * |x₂ i| ^ p.toReal) := hsum_lt
        _ = 2⁻¹ * ‖x₁‖ ^ p.toReal + 2⁻¹ * ‖x₂‖ ^ p.toReal := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hsum_eq, hsum_eq]
        _ = ‖x₂‖ ^ p.toReal := by rw [hnorm_eq]; ring
    have hr := Real.rpow_lt_rpow (Real.rpow_nonneg (norm_nonneg _) _) hpow_lt
      (one_div_pos.mpr hp_pos)
    rwa [← Real.rpow_mul (norm_nonneg _), ← Real.rpow_mul (norm_nonneg _),
      mul_one_div_cancel hp_pos.ne', Real.rpow_one, Real.rpow_one] at hr
  have hmid_eq : v - ((2⁻¹ : ℝ) • z + (2⁻¹ : ℝ) • y) = (2⁻¹ : ℝ) • x₁ + (2⁻¹ : ℝ) • x₂ := by
    dsimp only [x₁, x₂]; rw [smul_sub, smul_sub, ← add_sub_add_comm, ← add_smul]
    norm_num
  have hopt : ‖x₂‖ ≤ ‖(2⁻¹ : ℝ) • x₁ + (2⁻¹ : ℝ) • x₂‖ := by
    rw [← hmid_eq]; simpa [x₂, dist_eq_norm] using hy.2 _ hmid_mem
  linarith

/-- Explicit $\ell_p$ norm gradient `lpGrad p z i = ‖z‖^(1 - p) * |z i|^(p - 1) * sign(z i)`. -/
noncomputable def lpGrad {ι : Type*} [Fintype ι] (p : ℝ≥0∞)
    (z : PiLp p (fun _ : ι ↦ ℝ)) : ι → ℝ :=
  fun i ↦ ‖z‖ ^ (1 - p.toReal) * |z i| ^ (p.toReal - 1) * Real.sign (z i)

/-- Definitional unfolding of `PiLp.lpGrad`. -/
theorem lpGrad_def {ι : Type*} [Fintype ι] (p : ℝ≥0∞) (z : PiLp p (fun _ : ι ↦ ℝ)) :
    lpGrad p z = fun i ↦ ‖z‖ ^ (1 - p.toReal) * |z i| ^ (p.toReal - 1) * Real.sign (z i) := rfl

/-- Coordinate evaluation of `PiLp.lpGrad`. -/
@[simp]
theorem lpGrad_apply {ι : Type*} [Fintype ι] (p : ℝ≥0∞) (z : PiLp p (fun _ : ι ↦ ℝ)) (i : ι) :
    lpGrad p z i = ‖z‖ ^ (1 - p.toReal) * |z i| ^ (p.toReal - 1) * Real.sign (z i) := rfl

/-- Continuous dual functional corresponding to `PiLp.lpGrad p z`. -/
noncomputable def lpGradDual {ι : Type*} [Fintype ι] (p : ℝ≥0∞)
    (z : PiLp p (fun _ : ι ↦ ℝ)) : StrongDual ℝ (PiLp p (fun _ : ι ↦ ℝ)) where
  toFun v := ∑ i : ι, lpGrad p z i * v i
  map_add' u v := by simp [mul_add, Finset.sum_add_distrib]
  map_smul' c v := by
    simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  cont := by
    change Continuous fun v : PiLp p (fun _ : ι ↦ ℝ) ↦ ∑ i : ι, lpGrad p z i * v i
    fun_prop

/-- Evaluation of `PiLp.lpGradDual`. -/
@[simp, grind =]
theorem lpGradDual_apply {ι : Type*} [Fintype ι] (p : ℝ≥0∞)
    (z v : PiLp p (fun _ : ι ↦ ℝ)) : lpGradDual p z v = ∑ i : ι, lpGrad p z i * v i := rfl

private lemma sign_mul_self (x : ℝ) : Real.sign x * x = |x| := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [Real.sign_of_neg hx, abs_of_neg hx]; ring
  · simp
  · rw [Real.sign_of_pos hx, abs_of_pos hx]; ring

private lemma hasDerivAt_abs_rpow {q : ℝ} (hq : 1 < q) (a : ℝ) :
    HasDerivAt (fun t : ℝ ↦ |t| ^ q) (q * |a| ^ (q - 1) * Real.sign a) a := by
  rcases lt_trichotomy a 0 with ha | rfl | ha
  · have hev : (fun t : ℝ ↦ |t| ^ q) =ᶠ[𝓝 a] fun t : ℝ ↦ (-t) ^ q := by
      filter_upwards [Iio_mem_nhds ha] with t ht; rw [abs_of_neg ht]
    refine (((hasDerivAt_neg a).rpow_const (Or.inl (by linarith))).congr_deriv
      ?_).congr_of_eventuallyEq hev
    rw [Real.sign_of_neg ha, abs_of_neg ha]; ring
  · simp only [Real.sign_zero, mul_zero]
    rw [hasDerivAt_iff_tendsto_slope_zero, tendsto_zero_iff_norm_tendsto_zero]
    have hq_sub : 0 < q - 1 := sub_pos.mpr hq
    have htend : Tendsto (fun t : ℝ ↦ |t| ^ (q - 1)) (𝓝[≠] 0) (𝓝 0) := by
      simpa [Real.zero_rpow hq_sub.ne'] using
        ((continuous_abs.rpow_const fun _ ↦ Or.inr hq_sub.le).tendsto 0).mono_left
          nhdsWithin_le_nhds
    refine htend.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : t ≠ 0)
    have ht_abs := abs_pos.mpr ht
    simp only [zero_add, abs_zero, Real.zero_rpow (by linarith : q ≠ 0), sub_zero, smul_eq_mul,
      norm_mul, norm_inv, Real.norm_eq_abs, Real.norm_of_nonneg (Real.rpow_nonneg ht_abs.le q)]
    rw [Real.rpow_sub_one ht_abs.ne', mul_comm |t|⁻¹, div_eq_mul_inv]
  · have hev : (fun t : ℝ ↦ |t| ^ q) =ᶠ[𝓝 a] fun t : ℝ ↦ t ^ q := by
      filter_upwards [Ioi_mem_nhds ha] with t ht; rw [abs_of_pos ht]
    refine (((Real.hasDerivAt_rpow_const (p := q) (Or.inl ha.ne')).congr_deriv
      ?_).congr_of_eventuallyEq hev)
    rw [Real.sign_of_pos ha, abs_of_pos ha]; ring

/-- Fréchet differentiability of the $\ell_p$ norm away from the origin for $1 < p < \infty$. -/
theorem hasFDerivAt_norm {ι : Type*} [Fintype ι] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : 1 < p.toReal) {z : PiLp p (fun _ : ι ↦ ℝ)} (hz : z ≠ 0) :
    HasFDerivAt (fun x : PiLp p (fun _ : ι ↦ ℝ) ↦ ‖x‖) (lpGradDual p z) z := by
  have hp_pos : 0 < p.toReal := zero_lt_one.trans hp
  have hp_ne : p.toReal ≠ 0 := hp_pos.ne'
  have hnorm_eq : ∀ x : PiLp p (fun _ : ι ↦ ℝ),
      ‖x‖ = (∑ i : ι, |x i| ^ p.toReal) ^ (1 / p.toReal) := fun x ↦ by
    rw [PiLp.norm_eq_sum hp_pos]; simp [Real.norm_eq_abs]
  let coord (i : ι) : PiLp p (fun _ : ι ↦ ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj i).comp
      (WithLp.linearEquiv p ℝ (ι → ℝ)).toContinuousLinearEquiv.toContinuousLinearMap
  have hsum_fderiv : HasFDerivAt (fun x : PiLp p (fun _ : ι ↦ ℝ) ↦ ∑ i : ι, |x i| ^ p.toReal)
      (∑ i : ι, (p.toReal * |z i| ^ (p.toReal - 1) * Real.sign (z i)) • coord i) z :=
    HasFDerivAt.fun_sum fun i _ ↦
      ((hasDerivAt_abs_rpow hp (z i)).comp_hasFDerivAt z
        (coord i).hasFDerivAt).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
  have hnorm_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hsum0 : ∑ i : ι, |z i| ^ p.toReal = ‖z‖ ^ p.toReal := by
    rw [hnorm_eq z, ← Real.rpow_mul (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _),
      one_div_mul_cancel hp_ne, Real.rpow_one]
  have hf : HasFDerivAt
      (fun x : PiLp p (fun _ : ι ↦ ℝ) ↦ (∑ i : ι, |x i| ^ p.toReal) ^ (1 / p.toReal))
      (lpGradDual p z) z :=
    ((Real.hasDerivAt_rpow_const (p := 1 / p.toReal) (Or.inl (hsum0 ▸
      (Real.rpow_pos_of_pos hnorm_pos _).ne'))).comp_hasFDerivAt z hsum_fderiv).congr_fderiv
    (by
      ext v
      dsimp only [coord]
      simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
        FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearEquiv.coe_coe, ContinuousLinearMap.proj_apply,
        lpGradDual_apply, lpGrad_apply]
      rw [hsum0, ← Real.rpow_mul hnorm_pos.le, show p.toReal * (1 / p.toReal - 1) = 1 - p.toReal by
        field_simp [hp_ne], Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by
        change _ = ‖z‖ ^ (1 - p.toReal) * |z i| ^ (p.toReal - 1) * Real.sign (z i) * v i
        have hev : (WithLp.linearEquiv p ℝ (ι → ℝ)).toContinuousLinearEquiv v i = v i := rfl
        rw [hev]; field_simp [hp_ne])
  exact hf.congr_of_eventuallyEq (Eventually.of_forall fun x ↦ hnorm_eq x)

/-- Euler pairing identity `∑ i, lpGrad p z i * z i = ‖z‖` for `1 < p < ∞`. -/
theorem dotProduct_lpGrad_self {ι : Type*} [Fintype ι] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : 1 < p.toReal) (z : PiLp p (fun _ : ι ↦ ℝ)) :
    ∑ i : ι, lpGrad p z i * z i = ‖z‖ := by
  have hp_pos : 0 < p.toReal := zero_lt_one.trans hp
  rcases eq_or_ne z 0 with rfl | hz
  · simp [Real.zero_rpow (sub_ne_zero.mpr hp.ne')]
  have hnorm_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hsum_eq : ∑ i : ι, |z i| ^ p.toReal = ‖z‖ ^ p.toReal := by
    rw [PiLp.norm_eq_sum hp_pos, ← Real.rpow_mul (Finset.sum_nonneg fun _ _ ↦ by positivity),
      one_div_mul_cancel hp_pos.ne', Real.rpow_one]
    simp [Real.norm_eq_abs]
  calc ∑ i : ι, lpGrad p z i * z i
      = ‖z‖ ^ (1 - p.toReal) * ∑ i : ι, |z i| ^ p.toReal := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [lpGrad_apply, mul_assoc, mul_assoc, sign_mul_self]
          rcases eq_or_ne |z i| 0 with h0 | hne
          · simp [h0, Real.zero_rpow hp_pos.ne']
          · have hpos := (abs_nonneg (z i)).lt_of_ne' hne
            rw [← Real.rpow_add_one hpos.ne', sub_add_cancel]
    _ = ‖z‖ ^ (1 - p.toReal) * ‖z‖ ^ p.toReal := by rw [hsum_eq]
    _ = ‖z‖ := by rw [← Real.rpow_add hnorm_pos, sub_add_cancel, Real.rpow_one]

/-- Dual unit sphere normalization `‖WithLp.toLp q (lpGrad p z)‖ = 1` for Hölder conjugates
`(p, q)` with `1 < p < ∞` and `z ≠ 0`. -/
theorem norm_lpGrad_dual {ι : Type*} [Fintype ι] {p q : ℝ≥0∞} [Fact (1 ≤ p)]
    [ENNReal.HolderConjugate p q] (hp : 1 < p.toReal) {z : PiLp p (fun _ : ι ↦ ℝ)}
    (hz : z ≠ 0) : ‖WithLp.toLp q (lpGrad p z)‖ = 1 := by
  have hpq : p.toReal.HolderConjugate q.toReal := ENNReal.HolderConjugate.toReal hp
  have hq_pos : 0 < q.toReal := hpq.symm.pos
  have hnorm_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz
  rw [PiLp.norm_eq_sum hq_pos]
  have hsum : ∑ i : ι, ‖lpGrad p z i‖ ^ q.toReal = 1 := by
    have hpow_term : ∀ i : ι, ‖lpGrad p z i‖ ^ q.toReal = ‖z‖ ^ (-p.toReal) * |z i| ^ p.toReal :=
      fun i ↦ by
        rw [lpGrad_apply, Real.norm_eq_abs, abs_mul, abs_mul,
          abs_of_nonneg (Real.rpow_nonneg (norm_nonneg z) _),
          abs_of_nonneg (Real.rpow_nonneg (abs_nonneg (z i)) _)]
        rcases eq_or_ne (z i) 0 with hi0 | hine
        · simp [hi0, Real.zero_rpow (zero_lt_one.trans hp).ne', Real.zero_rpow hq_pos.ne']
        · have hsign : |Real.sign (z i)| = 1 := by
            rcases lt_or_gt_of_ne hine with hneg | hpos
            · simp [Real.sign_of_neg hneg]
            · simp [Real.sign_of_pos hpos]
          rw [hsign, mul_one, Real.mul_rpow (Real.rpow_nonneg (norm_nonneg z) _)
              (Real.rpow_nonneg (abs_nonneg _) _),
            ← Real.rpow_mul (norm_nonneg z), ← Real.rpow_mul (abs_nonneg (z i)),
            hpq.sub_one_mul_conj,
            show (1 - p.toReal) * q.toReal = -p.toReal by
              have := hpq.sub_one_mul_conj; linarith]
    have hsum_z : ∑ i : ι, |z i| ^ p.toReal = ‖z‖ ^ p.toReal := by
      rw [PiLp.norm_eq_sum (zero_lt_one.trans hp),
        ← Real.rpow_mul (Finset.sum_nonneg fun _ _ ↦ by positivity),
        one_div_mul_cancel (zero_lt_one.trans hp).ne', Real.rpow_one]
      simp [Real.norm_eq_abs]
    simp_rw [hpow_term, ← Finset.mul_sum, hsum_z, ← Real.rpow_add hnorm_pos, neg_add_cancel,
      Real.rpow_zero]
  rw [hsum, Real.one_rpow]

/-- Variational inequality at a nearest point onto a convex set in `PiLp p` (`1 < p < ∞`). -/
theorem dotProduct_lpGrad_sub_nonneg_of_mem_nearestPts {ι : Type*} [Fintype ι]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p.toReal) {A : Set (PiLp p (fun _ : ι ↦ ℝ))}
    (hAconv : Convex ℝ A) {v y : PiLp p (fun _ : ι ↦ ℝ)} (hv : v ∉ A)
    (hy : y ∈ VariationalAnalysis.nearestPts A v) :
    ∀ u ∈ A, 0 ≤ ∑ i : ι, lpGrad p (y - v) i * (u i - y i) := by
  intro u huA
  have hzv : y - v ≠ 0 := sub_ne_zero.mpr fun h ↦ hv (h ▸ hy.1)
  have hd := PiLp.hasDerivAt_norm_add_smul hp hzv (u - y)
  have hmin : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖y - v‖ ≤ ‖(y - v) + t • (u - y)‖ := fun t ⟨ht0, ht1⟩ ↦ by
    have hm : (1 - t) • y + t • u ∈ A :=
      hAconv hy.1 huA (sub_nonneg.mpr ht1) ht0 (sub_add_cancel 1 t)
    have heq : (y - v) + t • (u - y) = ((1 - t) • y + t • u) - v := by module
    rw [heq, ← dist_eq_norm, dist_comm, ← dist_eq_norm, dist_comm ((1 - t) • y + t • u) v]
    exact hy.2 _ hm
  have hslope_nn : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 ≤ t⁻¹ * (‖(y - v) + t • (u - y)‖ - ‖y - v‖) := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ⟨ht0, ht1⟩
    exact mul_nonneg (inv_nonneg.mpr ht0.le) (sub_nonneg.mpr (hmin t ⟨ht0.le, ht1.le⟩))
  have htend := (hasDerivAt_iff_tendsto_slope.mp hd).mono_left
    (nhdsWithin_mono 0 (show Set.Ioi (0 : ℝ) ⊆ {0}ᶜ from fun _ (hx : 0 < _) ↦ ne_of_gt hx))
  have hlim_nn : 0 ≤ ‖y - v‖ ^ (1 - p.toReal) *
      ∑ i, |(y - v) i| ^ (p.toReal - 1) * Real.sign ((y - v) i) * (u - y) i :=
    ge_of_tendsto htend
      (hslope_nn.mono fun t ht ↦ by simpa [slope_def_module, smul_eq_mul] using ht)
  rw [Finset.mul_sum] at hlim_nn
  exact hlim_nn.trans_eq (Finset.sum_congr rfl fun i _ ↦ by
    simp only [lpGrad_apply, PiLp.sub_apply]; ring)

end NearestPointAndGradient

end PiLp

/-! ### 5. Benchmark and hypothesis-sharpness witnesses -/

namespace Convex

/-- Sharpness witness for `closedInradius_pos_of_nonempty_interior`: `{0} ⊆ ℝ` has empty
interior and `closedInradius {0} = 0`. -/
theorem closedInradius_singleton_zero_real : closedInradius ({0} : Set ℝ) = 0 := by
  refine le_antisymm ?_ (closedInradius_nonneg _)
  rw [closedInradius_def]
  have hemp : {r : ℝ | 0 < r ∧ ∃ c ∈ ({0} : Set ℝ), Metric.closedBall c r ⊆ {0}} = ∅ := by
    ext r; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and, not_exists]
    rintro hr0 c rfl hc
    have h0 := Set.mem_singleton_iff.mp
      (hc (by simp [abs_of_pos hr0] : r ∈ Metric.closedBall (0 : ℝ) r))
    linarith
  simp only [hemp, Real.sSup_empty, le_refl]

private lemma diamond_inter_eq_l1 :
    let E := EuclideanSpace ℝ (Fin 2)
    let A : Set E := {x | |x 0| ≤ 1 ∧ x 1 = 0}
    let v₁ : E := WithLp.toLp 2 ![(Real.sqrt 2)⁻¹, (Real.sqrt 2)⁻¹]
    let v₂ : E := WithLp.toLp 2 ![-(Real.sqrt 2)⁻¹, (Real.sqrt 2)⁻¹]
    let v₃ : E := WithLp.toLp 2 ![-(Real.sqrt 2)⁻¹, -(Real.sqrt 2)⁻¹]
    let v₄ : E := WithLp.toLp 2 ![(Real.sqrt 2)⁻¹, -(Real.sqrt 2)⁻¹]
    let ω : Fin 4 → StrongDual ℝ E := ![innerSL ℝ v₁, innerSL ℝ v₂, innerSL ℝ v₃, innerSL ℝ v₄]
    (⋂ i : Fin 4, supportHalfspace A (ω i)) = {x : E | |x 0| + |x 1| ≤ 1} := by
  intro E A v₁ v₂ v₃ v₄ ω
  have hAne : A.Nonempty := ⟨0, by simp [A]⟩
  have hAbdd : Bornology.IsBounded A := (Metric.isBounded_closedBall (x := (0 : E)) (r := 1)).subset
    fun x ⟨hx0, hx1⟩ ↦ by
      rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq, Fin.sum_univ_two, hx1]
      simp only [Real.norm_eq_abs, abs_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, add_zero, Real.sqrt_sq (abs_nonneg _)]
      exact hx0
  have hAcl : IsClosed A :=
    (isClosed_le (continuous_abs.comp (PiLp.continuous_apply 2 _ 0)) continuous_const).inter
      (isClosed_eq (PiLp.continuous_apply 2 _ 1) continuous_const)
  have hAcpt : IsCompact A := Metric.isCompact_of_isClosed_isBounded hAcl hAbdd
  have hdot : ∀ u x : E, innerSL ℝ u x = u 0 * x 0 + u 1 * x 1 := fun u x ↦ by
    rw [innerSL_apply_apply, PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply,
      RCLike.inner_apply, conj_trivial, conj_trivial]; ring
  let e₀ : E := WithLp.toLp 2 ![1, 0]
  have hs : ∀ i : Fin 4, supportVal A (ω i) = (Real.sqrt 2)⁻¹ := fun i ↦ by
    fin_cases i
    · change supportVal A (innerSL ℝ v₁) = (Real.sqrt 2)⁻¹
      refine le_antisymm ((supportVal_le_iff hAne hAbdd).mpr fun x ⟨hx0, hx1⟩ ↦ ?_) ?_
      · rw [hdot, hx1, mul_zero, add_zero]
        change (Real.sqrt 2)⁻¹ * x 0 ≤ (Real.sqrt 2)⁻¹
        nlinarith [abs_le.mp hx0, inv_nonneg.mpr (Real.sqrt_nonneg 2)]
      · exact (apply_le_supportVal_of_isCompact hAcpt _ (x := e₀) (by simp [A, e₀])).trans_eq'
          (by rw [hdot]; simp [v₁, e₀])
    · change supportVal A (innerSL ℝ v₂) = (Real.sqrt 2)⁻¹
      refine le_antisymm ((supportVal_le_iff hAne hAbdd).mpr fun x ⟨hx0, hx1⟩ ↦ ?_) ?_
      · rw [hdot, hx1, mul_zero, add_zero]
        change -(Real.sqrt 2)⁻¹ * x 0 ≤ (Real.sqrt 2)⁻¹
        nlinarith [abs_le.mp hx0, inv_nonneg.mpr (Real.sqrt_nonneg 2)]
      · exact (apply_le_supportVal_of_isCompact hAcpt _ (x := -e₀)
            ⟨by change |-(1 : ℝ)| ≤ 1; norm_num, by change -(0 : ℝ) = 0; ring⟩).trans_eq'
          (by rw [hdot]; change -(Real.sqrt 2)⁻¹ * (-1) + (Real.sqrt 2)⁻¹ * (-0) =
            (Real.sqrt 2)⁻¹; ring)
    · change supportVal A (innerSL ℝ v₃) = (Real.sqrt 2)⁻¹
      refine le_antisymm ((supportVal_le_iff hAne hAbdd).mpr fun x ⟨hx0, hx1⟩ ↦ ?_) ?_
      · rw [hdot, hx1, mul_zero, add_zero]
        change -(Real.sqrt 2)⁻¹ * x 0 ≤ (Real.sqrt 2)⁻¹
        nlinarith [abs_le.mp hx0, inv_nonneg.mpr (Real.sqrt_nonneg 2)]
      · exact (apply_le_supportVal_of_isCompact hAcpt _ (x := -e₀)
            ⟨by change |-(1 : ℝ)| ≤ 1; norm_num, by change -(0 : ℝ) = 0; ring⟩).trans_eq'
          (by rw [hdot]; change -(Real.sqrt 2)⁻¹ * (-1) + -(Real.sqrt 2)⁻¹ * (-0) =
            (Real.sqrt 2)⁻¹; ring)
    · change supportVal A (innerSL ℝ v₄) = (Real.sqrt 2)⁻¹
      refine le_antisymm ((supportVal_le_iff hAne hAbdd).mpr fun x ⟨hx0, hx1⟩ ↦ ?_) ?_
      · rw [hdot, hx1, mul_zero, add_zero]
        change (Real.sqrt 2)⁻¹ * x 0 ≤ (Real.sqrt 2)⁻¹
        nlinarith [abs_le.mp hx0, inv_nonneg.mpr (Real.sqrt_nonneg 2)]
      · exact (apply_le_supportVal_of_isCompact hAcpt _ (x := e₀) (by simp [A, e₀])).trans_eq'
          (by rw [hdot]; simp [v₄, e₀])
  ext x
  simp only [mem_iInter, mem_supportHalfspace_iff, Fin.forall_fin_succ, Fin.isValue,
    IsEmpty.forall_iff, and_true, mem_ofPred_eq, hs]
  change ((innerSL ℝ v₁) x ≤ (Real.sqrt 2)⁻¹ ∧ (innerSL ℝ v₂) x ≤ (Real.sqrt 2)⁻¹ ∧
      (innerSL ℝ v₃) x ≤ (Real.sqrt 2)⁻¹ ∧ (innerSL ℝ v₄) x ≤ (Real.sqrt 2)⁻¹) ↔
    |x 0| + |x 1| ≤ 1
  rw [hdot, hdot, hdot, hdot]
  have hv10 : v₁ 0 = (Real.sqrt 2)⁻¹ := rfl
  have hv11 : v₁ 1 = (Real.sqrt 2)⁻¹ := rfl
  have hv20 : v₂ 0 = -(Real.sqrt 2)⁻¹ := rfl
  have hv21 : v₂ 1 = (Real.sqrt 2)⁻¹ := rfl
  have hv30 : v₃ 0 = -(Real.sqrt 2)⁻¹ := rfl
  have hv31 : v₃ 1 = -(Real.sqrt 2)⁻¹ := rfl
  have hv40 : v₄ 0 = (Real.sqrt 2)⁻¹ := rfl
  have hv41 : v₄ 1 = -(Real.sqrt 2)⁻¹ := rfl
  rw [hv10, hv11, hv20, hv21, hv30, hv31, hv40, hv41]
  have hinv : 0 < (Real.sqrt 2)⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr zero_lt_two)
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    have h1' : x 0 + x 1 ≤ 1 := by nlinarith
    have h2' : -x 0 + x 1 ≤ 1 := by nlinarith
    have h3' : -x 0 - x 1 ≤ 1 := by nlinarith
    have h4' : x 0 - x 1 ≤ 1 := by nlinarith
    rcases le_total 0 (x 0) with hx0 | hx0 <;> rcases le_total 0 (x 1) with hx1 | hx1
    · rw [abs_of_nonneg hx0, abs_of_nonneg hx1]; linarith
    · rw [abs_of_nonneg hx0, abs_of_nonpos hx1]; linarith
    · rw [abs_of_nonpos hx0, abs_of_nonneg hx1]; linarith
    · rw [abs_of_nonpos hx0, abs_of_nonpos hx1]; linarith
  · intro hsum
    have ha : |x 0| + |x 1| ≤ 1 := hsum
    rcases le_total 0 (x 0) with hx0 | hx0 <;> rcases le_total 0 (x 1) with hx1 | hx1
    · rw [abs_of_nonneg hx0, abs_of_nonneg hx1] at ha
      refine ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩
    · rw [abs_of_nonneg hx0, abs_of_nonpos hx1] at ha
      refine ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩
    · rw [abs_of_nonpos hx0, abs_of_nonneg hx1] at ha
      refine ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩
    · rw [abs_of_nonpos hx0, abs_of_nonpos hx1] at ha
      refine ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩

private lemma hausdorffDist_diamond_segment :
    Metric.hausdorffDist ({x : EuclideanSpace ℝ (Fin 2) | |x 0| + |x 1| ≤ 1})
      ({x : EuclideanSpace ℝ (Fin 2) | |x 0| ≤ 1 ∧ x 1 = 0}) = 1 := by
  let E := EuclideanSpace ℝ (Fin 2)
  let P0 : Set E := {x | |x 0| + |x 1| ≤ 1}
  let A : Set E := {x | |x 0| ≤ 1 ∧ x 1 = 0}
  have hAne : A.Nonempty := ⟨0, by simp [A]⟩
  have hP0_bdd : P0 ⊆ Metric.closedBall (0 : E) 1 := fun x hx ↦ by
    have hmem : |x 0| + |x 1| ≤ 1 := hx
    rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq, Fin.sum_univ_two]
    refine Real.sqrt_le_one.mpr ?_
    simp only [Real.norm_eq_abs]
    nlinarith [abs_nonneg (x 0), abs_nonneg (x 1)]
  have hP0_cl : IsClosed P0 := isClosed_le
    ((continuous_abs.comp (PiLp.continuous_apply 2 _ 0)).add
      (continuous_abs.comp (PiLp.continuous_apply 2 _ 1)))
    continuous_const
  have hP0_cpt : IsCompact P0 := (isCompact_closedBall (0 : E) 1).of_isClosed_subset hP0_cl hP0_bdd
  have hA_sub : A ⊆ P0 := fun x ⟨hx0, hx1⟩ ↦ by
    change |x 0| + |x 1| ≤ 1; rw [hx1, abs_zero, add_zero]; exact hx0
  rw [hausdorffDist_eq_directedHausdorffDist hAne hP0_cpt hA_sub]
  refine le_antisymm ?_ ?_
  · rw [Metric.directedHausdorffDist_le_iff hP0_cpt (hAne.mono hA_sub)]
    intro x hx
    have hx_sum : |x 0| + |x 1| ≤ 1 := hx
    let y : E := WithLp.toLp 2 ![x 0, 0]
    have hyA : y ∈ A := ⟨(le_add_of_nonneg_right (abs_nonneg (x 1))).trans hx_sum, rfl⟩
    refine (Metric.infDist_le_dist_of_mem hyA).trans ?_
    have hsub0 : (x - y) 0 = 0 := by change x 0 - x 0 = 0; ring
    have hsub1 : (x - y) 1 = x 1 := by change x 1 - 0 = x 1; ring
    rw [dist_eq_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.norm_eq_abs,
      Real.norm_eq_abs, hsub0, hsub1, abs_zero, sq, zero_mul, zero_add,
      Real.sqrt_sq (abs_nonneg _)]
    exact (le_add_of_nonneg_left (abs_nonneg (x 0))).trans hx_sum
  · let e₁ : E := WithLp.toLp 2 ![0, 1]
    have he₁_P0 : e₁ ∈ P0 := by change |(0 : ℝ)| + |(1 : ℝ)| ≤ 1; norm_num
    have hinf : Metric.infDist e₁ A ≤ Metric.directedHausdorffDist P0 A :=
      Metric.infDist_le_directedHausdorffDist hP0_cpt he₁_P0
    refine ((Metric.le_infDist hAne).mpr fun y hyA ↦ ?_).trans hinf
    have h1 : (1 : ℝ) ≤ |1 - y 1| := by rw [hyA.2, sub_zero, abs_one]
    have hsub1 : (e₁ - y) 1 = 1 - y 1 := by change (1 : ℝ) - y 1 = 1 - y 1; rfl
    rw [dist_eq_norm]
    exact h1.trans (by rw [← hsub1, ← Real.norm_eq_abs]; exact PiLp.norm_apply_le (e₁ - y) 1)

/-- Concrete nontrivial $H(1, A)$-sequence witness on the segment
$A = [-1, 1] \times \{0\} \subseteq \mathbb{R}^2$ inside the diamond
$P_0 = \{x \mid |x_0| + |x_1| \le 1\}$. -/
theorem exists_isHSequence_segment_fin_two :
    ∃ (A : Set (EuclideanSpace ℝ (Fin 2))) (P : ℕ → Set (EuclideanSpace ℝ (Fin 2))),
      A.Nonempty ∧ IsCompact A ∧ Convex ℝ A ∧ IsHSequence A P 1 ∧
      Metric.hausdorffDist (P 0) A = 1 := by
  let E := EuclideanSpace ℝ (Fin 2)
  let A : Set E := {x | |x 0| ≤ 1 ∧ x 1 = 0}
  have hAne : A.Nonempty := ⟨0, by simp [A]⟩
  have hAcl : IsClosed A :=
    (isClosed_le (continuous_abs.comp (PiLp.continuous_apply 2 _ 0)) continuous_const).inter
      (isClosed_eq (PiLp.continuous_apply 2 _ 1) continuous_const)
  have hAbdd : A ⊆ Metric.closedBall (0 : E) 1 := fun x ⟨hx0, hx1⟩ ↦ by
    rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq, Fin.sum_univ_two, hx1]
    simp only [Real.norm_eq_abs, abs_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      add_zero]
    rw [Real.sqrt_sq (abs_nonneg _)]; exact hx0
  have hAcpt : IsCompact A := (isCompact_closedBall (0 : E) 1).of_isClosed_subset hAcl hAbdd
  have hAconv : Convex ℝ A := fun x ⟨hx0, hx1⟩ y ⟨hy0, hy1⟩ a b ha hb hab ↦ by
    refine ⟨?_, by change a * x 1 + b * y 1 = 0; rw [hx1, hy1, mul_zero, mul_zero, add_zero]⟩
    calc |a * x 0 + b * y 0| ≤ |a * x 0| + |b * y 0| := abs_add_le _ _
      _ = a * |x 0| + b * |y 0| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
      _ ≤ a * 1 + b * 1 := by gcongr
      _ = 1 := by linarith
  let v₁ : E := WithLp.toLp 2 ![(Real.sqrt 2)⁻¹, (Real.sqrt 2)⁻¹]
  let v₂ : E := WithLp.toLp 2 ![-(Real.sqrt 2)⁻¹, (Real.sqrt 2)⁻¹]
  let v₃ : E := WithLp.toLp 2 ![-(Real.sqrt 2)⁻¹, -(Real.sqrt 2)⁻¹]
  let v₄ : E := WithLp.toLp 2 ![(Real.sqrt 2)⁻¹, -(Real.sqrt 2)⁻¹]
  let e₁ : E := WithLp.toLp 2 ![0, 1]
  let ω : Fin 4 → StrongDual ℝ E := ![innerSL ℝ v₁, innerSL ℝ v₂, innerSL ℝ v₃, innerSL ℝ v₄]
  have hdot : ∀ u x : E, innerSL ℝ u x = u 0 * x 0 + u 1 * x 1 := fun u x ↦ by
    rw [innerSL_apply_apply, PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply,
      RCLike.inner_apply, conj_trivial, conj_trivial]; ring
  have hsq : (Real.sqrt 2)⁻¹ ^ 2 + (Real.sqrt 2)⁻¹ ^ 2 = 1 := by
    rw [inv_pow, Real.sq_sqrt zero_le_two]; norm_num
  have hnorm2 : ∀ a b : ℝ, a ^ 2 + b ^ 2 = 1 → ‖WithLp.toLp 2 ![a, b]‖ = 1 := fun a b hab ↦ by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp [Real.norm_eq_abs, hab]
  have hv_norm : ∀ i : Fin 4, ‖ω i‖ = 1 := fun i ↦ by
    fin_cases i
    · change ‖innerSL ℝ v₁‖ = 1; rw [innerSL_apply_norm]; exact hnorm2 _ _ hsq
    · change ‖innerSL ℝ v₂‖ = 1; rw [innerSL_apply_norm]
      exact hnorm2 _ _ (by simpa [neg_sq] using hsq)
    · change ‖innerSL ℝ v₃‖ = 1; rw [innerSL_apply_norm]
      exact hnorm2 _ _ (by simpa [neg_sq] using hsq)
    · change ‖innerSL ℝ v₄‖ = 1; rw [innerSL_apply_norm]
      exact hnorm2 _ _ (by simpa [neg_sq] using hsq)
  have hP0_eq : (⋂ i : Fin 4, supportHalfspace A (ω i)) = {x : E | |x 0| + |x 1| ≤ 1} :=
    diamond_inter_eq_l1
  let w₀ : StrongDual ℝ E := innerSL ℝ e₁
  let w₁ : StrongDual ℝ E := innerSL ℝ (-e₁)
  have hw₀_norm : ‖w₀‖ = 1 := by
    rw [innerSL_apply_norm]; exact hnorm2 0 1 (by norm_num)
  have hw₁_norm : ‖w₁‖ = 1 := by
    rw [innerSL_apply_norm, norm_neg]; exact hnorm2 0 1 (by norm_num)
  have hw₀_val : supportVal A w₀ = 0 := le_antisymm
    ((supportVal_le_iff hAne hAcpt.isBounded).mpr fun x ⟨_, hx1⟩ ↦ by
      change innerSL ℝ e₁ x ≤ 0; rw [hdot, hx1, mul_zero, add_zero]
      change (e₁ 0) * x 0 ≤ 0; simp [e₁])
    ((apply_le_supportVal_of_isCompact hAcpt _ (x := 0) (by simp [A])).trans_eq' (by simp))
  have hw₁_val : supportVal A w₁ = 0 := le_antisymm
    ((supportVal_le_iff hAne hAcpt.isBounded).mpr fun x ⟨_, hx1⟩ ↦ by
      change innerSL ℝ (-e₁) x ≤ 0; rw [hdot, hx1, mul_zero, add_zero]
      have h0 : (-e₁) 0 = 0 := by change -(0 : ℝ) = 0; ring
      rw [h0, zero_mul])
    ((apply_le_supportVal_of_isCompact hAcpt _ (x := 0) (by simp [A])).trans_eq' (by simp))
  let P0 : Set E := ⋂ i : Fin 4, supportHalfspace A (ω i)
  let P : ℕ → Set E
    | 0 => P0
    | 1 => P0 ∩ supportHalfspace A w₀
    | _ + 2 => A
  have hA_sub_P0 : A ⊆ P0 := fun x hx ↦ mem_iInter.mpr fun i ↦
    subset_supportHalfspace_of_isCompact hAcpt (ω i) hx
  have hP0_bdd : P0 ⊆ Metric.closedBall (0 : E) 1 := fun x hx ↦ by
    have hmem : |x 0| + |x 1| ≤ 1 := by dsimp only [P0] at hx; rw [hP0_eq] at hx; exact hx
    rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq, Fin.sum_univ_two]
    refine Real.sqrt_le_one.mpr ?_
    simp only [Real.norm_eq_abs]
    nlinarith [abs_nonneg (x 0), abs_nonneg (x 1)]
  have hP0_poly : IsCompactPolyhedron P0 := by
    rw [isCompactPolyhedron_iff]
    have hP0_inter : P0 =
        ((supportHalfspace A (ω 0) ∩ supportHalfspace A (ω 1)) ∩
          supportHalfspace A (ω 2)) ∩ supportHalfspace A (ω 3) := by
      ext x; simp [P0, Fin.forall_fin_succ, and_assoc]
    have hpoly : TauCeti.IsConvexPolyhedron P0 := by
      rw [hP0_inter]
      exact (((isConvexPolyhedron_supportHalfspace A (ω 0)).inter
        (isConvexPolyhedron_supportHalfspace A (ω 1))).inter
        (isConvexPolyhedron_supportHalfspace A (ω 2))).inter
        (isConvexPolyhedron_supportHalfspace A (ω 3))
    exact ⟨hAne.mono hA_sub_P0,
      (isCompact_closedBall (0 : E) 1).of_isClosed_subset hpoly.isClosed hP0_bdd, hpoly⟩
  have hP2_eq : P 1 ∩ supportHalfspace A w₁ = A := by
    ext x
    simp only [P, mem_inter_iff, mem_supportHalfspace_iff, hw₀_val, hw₁_val,
      show P0 = {x : E | |x 0| + |x 1| ≤ 1} from hP0_eq, mem_ofPred_eq, A]
    change (|x 0| + |x 1| ≤ 1 ∧ innerSL ℝ e₁ x ≤ 0) ∧ innerSL ℝ (-e₁) x ≤ 0 ↔
      |x 0| ≤ 1 ∧ x 1 = 0
    rw [hdot, hdot]
    have he10 : e₁ 0 = 0 := rfl
    have he11 : e₁ 1 = 1 := rfl
    have hne10 : (-e₁) 0 = 0 := by change -(0 : ℝ) = 0; ring
    have hne11 : (-e₁) 1 = -1 := by change -(1 : ℝ) = -1; ring
    rw [he10, he11, hne10, hne11]
    constructor
    · rintro ⟨⟨hsum, hle0⟩, hge0⟩
      have hx1 : x 1 = 0 := by linarith
      rw [hx1, abs_zero, add_zero] at hsum; exact ⟨hsum, hx1⟩
    · rintro ⟨hx0, hx1⟩; simp [hx1, hx0]
  have hA_inter_w₁ : A ∩ supportHalfspace A w₁ = A :=
    Set.inter_eq_left.mpr (subset_supportHalfspace_of_isCompact hAcpt w₁)
  have hcut : IsCuttingSequence A P := by
    refine ⟨hP0_poly, ⟨4, ω, by norm_num, hv_norm, rfl⟩, hA_sub_P0, fun k ↦ ?_⟩
    rcases k with _ | _ | k
    · exact ⟨hA_sub_P0, w₀, hw₀_norm, rfl⟩
    · exact ⟨Set.subset_inter hA_sub_P0 (subset_supportHalfspace_of_isCompact hAcpt w₀),
        w₁, hw₁_norm, hP2_eq.symm⟩
    · exact ⟨Set.Subset.rfl, w₁, hw₁_norm, hA_inter_w₁.symm⟩
  have hP0_hd : Metric.hausdorffDist (P 0) A = 1 := by
    change Metric.hausdorffDist P0 A = 1
    dsimp only [P0]; rw [hP0_eq]; exact hausdorffDist_diamond_segment
  refine ⟨A, P, hAne, hAcpt, hAconv, ⟨zero_lt_one, hcut, fun k ↦ ?_⟩, hP0_hd⟩
  rcases k with _ | _ | k
  · rw [one_mul, hP0_hd, hausdorffDist_eq_directedHausdorffDist (hcut.nonempty 1)
      (hcut.isCompact 0) (hcut.antitone (Nat.le_succ 0))]
    have he10 : e₁ 0 = 0 := rfl
    have he11 : e₁ 1 = 1 := rfl
    have he₁_P0 : e₁ ∈ P 0 := by
      change e₁ ∈ P0; dsimp only [P0]; rw [hP0_eq]
      change |e₁ 0| + |e₁ 1| ≤ 1; rw [he10, he11]; norm_num
    have hinf : Metric.infDist e₁ (P 1) ≤ Metric.directedHausdorffDist (P 0) (P 1) :=
      Metric.infDist_le_directedHausdorffDist (hcut.isCompact 0) he₁_P0
    refine ((Metric.le_infDist (hcut.nonempty 1)).mpr fun y hy1 ↦ ?_).trans hinf
    have hy_le : y 1 ≤ 0 := by
      have h := mem_supportHalfspace_iff.mp hy1.2
      rw [hw₀_val] at h
      change innerSL ℝ e₁ y ≤ 0 at h
      rw [hdot, he10, he11] at h; linarith
    have h1 : (1 : ℝ) ≤ |1 - y 1| := by rw [abs_of_nonneg (by linarith)]; linarith
    have hsub1 : (e₁ - y) 1 = 1 - y 1 := by rw [PiLp.sub_apply, he11]
    rw [dist_eq_norm]
    exact h1.trans (by rw [← hsub1, ← Real.norm_eq_abs]; exact PiLp.norm_apply_le (e₁ - y) 1)
  · rw [one_mul]
  · simp [P]

end Convex

namespace PiLp

/-- Sharpness witness for `PiLp.existsUnique_mem_nearestPts_of_isClosed_convex`: at `p = 1` in
`PiLp 1 (fun _ : Fin 2 ↦ ℝ)`, `{x | 1 ≤ x 0 + x 1}` admits multiple nearest points to `0`. -/
theorem not_unique_nearestPts_ellOne_fin_two :
    ∃ (A : Set (PiLp 1 (fun _ : Fin 2 ↦ ℝ))) (v y₁ y₂ : PiLp 1 (fun _ : Fin 2 ↦ ℝ)),
      A.Nonempty ∧ IsClosed A ∧ Convex ℝ A ∧
      y₁ ∈ VariationalAnalysis.nearestPts A v ∧
      y₂ ∈ VariationalAnalysis.nearestPts A v ∧ y₁ ≠ y₂ := by
  let A : Set (PiLp 1 (fun _ : Fin 2 ↦ ℝ)) := {x | 1 ≤ x 0 + x 1}
  let y₁ : PiLp 1 (fun _ : Fin 2 ↦ ℝ) := WithLp.toLp 1 ![1, 0]
  let y₂ : PiLp 1 (fun _ : Fin 2 ↦ ℝ) := WithLp.toLp 1 ![0, 1]
  refine ⟨A, 0, y₁, y₂, ⟨y₁, by simp [A, y₁]⟩,
    isClosed_le continuous_const ((PiLp.continuous_apply 1 _ 0).add (PiLp.continuous_apply 1 _ 1)),
    fun x hx y hy a b ha hb hab ↦ ?_, ?_, ?_, ?_⟩
  · change 1 ≤ (a * x 0 + b * y 0) + (a * x 1 + b * y 1)
    have hx' : 1 ≤ x 0 + x 1 := hx; have hy' : 1 ≤ y 0 + y 1 := hy; nlinarith
  · refine ⟨by simp [A, y₁], fun z hz ↦ ?_⟩
    rw [dist_zero_left, dist_zero_left, PiLp.norm_eq_of_L1, PiLp.norm_eq_of_L1, Fin.sum_univ_two,
      Fin.sum_univ_two]
    have hz' : 1 ≤ z 0 + z 1 := hz; simp [y₁]; linarith [le_abs_self (z 0), le_abs_self (z 1)]
  · refine ⟨by simp [A, y₂], fun z hz ↦ ?_⟩
    rw [dist_zero_left, dist_zero_left, PiLp.norm_eq_of_L1, PiLp.norm_eq_of_L1, Fin.sum_univ_two,
      Fin.sum_univ_two]
    have hz' : 1 ≤ z 0 + z 1 := hz; simp [y₂]; linarith [le_abs_self (z 0), le_abs_self (z 1)]
  · intro h; have := congrArg (fun x : PiLp 1 (fun _ : Fin 2 ↦ ℝ) ↦ x 0) h; simp [y₁, y₂] at this

/-- Benchmark evaluation of `PiLp.lpGrad` and `PiLp.norm_lpGrad_dual` at `p = 3`, `q = 3/2`,
and `z = WithLp.toLp 3 ![1, 0]`. -/
theorem norm_lpGrad_witness_fin_two :
    let z : PiLp 3 (fun _ : Fin 2 ↦ ℝ) := WithLp.toLp 3 ![1, 0]
    lpGrad 3 z = ![1, 0] ∧ ‖WithLp.toLp (3 / 2 : ℝ≥0∞) (lpGrad 3 z)‖ = 1 := by
  intro z
  have hz_norm : ‖z‖ = 1 := by
    rw [PiLp.norm_eq_sum (by norm_num : (0 : ℝ) < (3 : ℝ≥0∞).toReal)]
    simp [z, Fin.sum_univ_two]
  have hgrad : lpGrad 3 z = ![1, 0] := by
    ext i; fin_cases i <;> simp [lpGrad, z, hz_norm]
  have : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  have hsub : (3 : ℝ≥0∞) - 1 = 2 := by
    rw [show (3 : ℝ≥0∞) = 2 + 1 by norm_num, ENNReal.add_sub_cancel_right (by simp)]
  have : ENNReal.HolderConjugate (3 : ℝ≥0∞) (3 / 2 : ℝ≥0∞) := by
    rw [ENNReal.isConjExponent_iff_eq_conjExponent (by norm_num), hsub,
      ← ENNReal.toReal_eq_toReal_iff' (ENNReal.div_ne_top (by norm_num) (by norm_num))
        (ENNReal.add_ne_top.mpr ⟨by simp, ENNReal.inv_ne_top.mpr (by norm_num)⟩),
      ENNReal.toReal_div, ENNReal.toReal_add (by simp) (ENNReal.inv_ne_top.mpr (by norm_num)),
      ENNReal.toReal_one, ENNReal.toReal_inv]
    norm_num
  refine ⟨hgrad, norm_lpGrad_dual (p := 3) (q := 3 / 2) (by norm_num) ?_⟩
  intro h; have := congrArg (fun x : PiLp 3 (fun _ : Fin 2 ↦ ℝ) ↦ x 0) h; simp [z] at this

end PiLp
