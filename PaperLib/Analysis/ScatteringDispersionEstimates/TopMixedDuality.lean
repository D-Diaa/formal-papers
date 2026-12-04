module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.SpecialFunctions.Pow.NNReal
import TauCeti.MeasureTheory.Function.Lp.Integral.Functional
import TauCeti.MeasureTheory.Function.Lp.Iterated
import TauCeti.MeasureTheory.Function.Lp.LIntegralRpow
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Function.LpSeminorm.Lintegral

/-!
# Mixed-Norm Duality at the $L^\infty$ Spatial Endpoint

Establishes mixed-norm $L^q_t L^\infty_x$ duality for $L^2$-valued curves on $\sigma$-finite
measure spaces at $1 < q < \infty$ under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

* `MeasureTheory.eLpNorm_mixed_top_le_of_forall_enorm_integral_inner_le`: lifts a weak pairing
  bound `‖∫ t, ⟪u t, G t⟫_ℂ‖ₑ ≤ C * ‖G‖_{L^p_t L^1_x}` against bounded compactly-supported test
  functions to `‖t ↦ ‖u t‖_{L^\infty(\mu)}‖_{L^q(\mathbb{R})} \le C` for `1 < q < ∞`.
-/

public section

open Filter Function MeasureTheory Set TauCeti
open scoped ENNReal NNReal InnerProductSpace Topology

namespace MeasureTheory

section MixedNormDualityTop

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

private theorem exists_stronglyMeasurable_slab_ae_eq [SigmaFinite μ]
    {u : ℝ → Lp ℂ 2 μ} (hu : AEStronglyMeasurable u volume) {B : ℝ}
    (hbound : ∀ᵐ t ∂(volume : Measure ℝ), ‖u t‖ ≤ B) (N : ℕ) :
    ∃ hN : ℝ × X → ℂ, StronglyMeasurable hN ∧
      ∀ᵐ t ∂((volume : Measure ℝ).restrict (Icc (-(N : ℝ)) N)),
        (fun x ↦ hN (t, x)) =ᵐ[μ] (u t : X → ℂ) := by
  set ρ : Measure ℝ := (volume : Measure ℝ).restrict (Icc (-(N : ℝ)) N)
  have : IsFiniteMeasure ρ := ⟨by
    rw [Measure.restrict_apply_univ, Real.volume_Icc]; exact ENNReal.ofReal_lt_top⟩
  have huρ : MemLp u 2 ρ := (memLp_top_of_bound hu.restrict B
    (ae_restrict_of_ae hbound)).mono_exponent le_top
  have hex (n : ℕ) : ∃ φ : SimpleFunc ℝ (Lp ℂ 2 μ), eLpNorm (u - ⇑φ) 2 ρ < (2 : ℝ≥0∞)⁻¹ ^ n :=
    let ⟨φ, hφ, _⟩ := huρ.exists_simpleFunc_eLpNorm_sub_lt ENNReal.ofNat_ne_top
      (ENNReal.pow_pos (ENNReal.inv_pos.2 ENNReal.ofNat_ne_top) _).ne'; ⟨φ, hφ⟩
  choose φ hφ using hex; let valRep (v : Lp ℂ 2 μ) : X → ℂ := (Lp.aestronglyMeasurable v).mk v
  let g (n : ℕ) : ℝ × X → ℂ := fun p ↦
    ∑ v ∈ (φ n).range, ((φ n) ⁻¹' {v}).indicator (fun _ ↦ valRep v p.2) p.1
  have hgMeas (n : ℕ) : StronglyMeasurable (g n) := by
    have heq : g n = ∑ v ∈ (φ n).range,
        (((φ n) ⁻¹' {v}) ×ˢ (univ : Set X)).indicator (fun p : ℝ × X ↦ valRep v p.2) := by
      ext ⟨t, x⟩; simp only [g, Finset.sum_apply]; refine Finset.sum_congr rfl fun v _ ↦ ?_
      by_cases ht : t ∈ (φ n) ⁻¹' {v} <;> simp [ht]
    rw [heq]; exact Finset.stronglyMeasurable_sum _ fun v _ ↦
      ((Lp.aestronglyMeasurable v).stronglyMeasurable_mk.comp_measurable measurable_snd).indicator
        (((φ n).measurableSet_fiber v).prod MeasurableSet.univ)
  have hgSlice (n : ℕ) (t : ℝ) : (fun x ↦ g n (t, x)) =ᵐ[μ] ((φ n t : Lp ℂ 2 μ) : X → ℂ) := by
    refine (Lp.aestronglyMeasurable (φ n t)).ae_eq_mk.symm.congr (ae_of_all _ fun x ↦ ?_)
    simp only [g, eq_comm]
    rw [Finset.sum_eq_single (φ n t) (fun v _ hne ↦ by simp [Ne.symm hne])
      (fun hnot ↦ absurd ((φ n).mem_range_self t) hnot), Set.indicator_of_mem rfl]
  have hdiff_eLpNorm (n m : ℕ) :
      eLpNorm (fun p ↦ g n p - g m p) 2 (ρ.prod μ) = eLpNorm (⇑(φ n) - ⇑(φ m)) 2 ρ := by
    have hm : AEStronglyMeasurable (fun p : ℝ × X ↦ g n p - g m p) (ρ.prod μ) :=
      ((hgMeas n).sub (hgMeas m)).aestronglyMeasurable
    rw [eLpNorm_prod_eq_eLpNorm_eLpNorm hm,
      ← eLpNorm_eNorm _ ((φ n).aestronglyMeasurable.sub (φ m).aestronglyMeasurable)]
    refine eLpNorm_congr_ae (ae_of_all _ fun t ↦ ?_)
    have hsub : (fun x ↦ g n (t, x) - g m (t, x)) =ᵐ[μ] ((φ n t - φ m t : Lp ℂ 2 μ) : X → ℂ) := by
      filter_upwards [hgSlice n t, hgSlice m t, Lp.coeFn_sub (φ n t) (φ m t)] with x h1 h2 h3
      rw [h3, Pi.sub_apply, h1, h2]
    exact (eLpNorm_congr_ae hsub).trans (MeasureTheory.Lp.eNorm_def (φ n t - φ m t)).symm
  have hgMem (n : ℕ) : MemLp (g n) 2 (ρ.prod μ) := by
    rw [memLp_iff, eLpNorm_prod_eq_eLpNorm_eLpNorm (hgMeas n).aestronglyMeasurable,
      eLpNorm_congr_ae (ae_of_all _ fun t ↦
        (eLpNorm_congr_ae (hgSlice n t)).trans (MeasureTheory.Lp.eNorm_def (φ n t)).symm),
      eLpNorm_eNorm _ (φ n).aestronglyMeasurable,
      show (⇑(φ n) : ℝ → Lp ℂ 2 μ) = u - (u - ⇑(φ n)) by funext t; simp]
    exact (huρ.sub (memLp_iff.2 ((hφ n).trans_le le_top))).eLpNorm_lt_top
  let G (n : ℕ) : Lp ℂ 2 (ρ.prod μ) := (hgMem n).toLp (g n)
  have hφ_tendsto : Tendsto (fun n ↦ eLpNorm (u - ⇑(φ n)) 2 ρ) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (2 : ℝ≥0∞)⁻¹ < 1))
      (fun _ ↦ zero_le) (fun n ↦ (hφ n).le)
  have hG_cauchy : CauchySeq G := by
    rw [Metric.cauchySeq_iff]; intro ε hε
    obtain ⟨N₀, hN₀⟩ := (ENNReal.tendsto_atTop_zero.1 hφ_tendsto)
      (ENNReal.ofReal (ε / 3)) (ENNReal.ofReal_pos.2 (by linarith))
    refine ⟨N₀, fun m hm n hn ↦ ?_⟩
    rw [dist_eq_norm, ← ENNReal.ofReal_lt_ofReal_iff hε, ofReal_norm, MeasureTheory.Lp.eNorm_def]
    have hGm : (⇑(G m - G n) : ℝ × X → ℂ) =ᵐ[ρ.prod μ] fun p ↦ g m p - g n p := by
      filter_upwards [Lp.coeFn_sub (G m) (G n), (hgMem m).coeFn_toLp, (hgMem n).coeFn_toLp]
        with p hsub h1 h2; rw [hsub, Pi.sub_apply, h1, h2]
    rw [eLpNorm_congr_ae hGm, hdiff_eLpNorm]
    calc eLpNorm (⇑(φ m) - ⇑(φ n)) 2 ρ
        ≤ eLpNorm (u - ⇑(φ m)) 2 ρ + eLpNorm (u - ⇑(φ n)) 2 ρ := by
          rw [show (⇑(φ m) - ⇑(φ n) : ℝ → Lp ℂ 2 μ) = (u - ⇑(φ n)) - (u - ⇑(φ m)) by
            funext t; simp [sub_sub_sub_cancel_left], add_comm]
          exact eLpNorm_sub_le one_le_two
      _ ≤ ENNReal.ofReal (ε / 3) + ENNReal.ofReal (ε / 3) := add_le_add (hN₀ m hm) (hN₀ n hn)
      _ < ENNReal.ofReal ε := by
          rw [← ENNReal.ofReal_add (by linarith) (by linarith), ENNReal.ofReal_lt_ofReal_iff hε]
          linarith
  obtain ⟨Glim, hGlim⟩ := cauchySeq_tendsto_of_complete hG_cauchy
  let hN : ℝ × X → ℂ := (Lp.aestronglyMeasurable Glim).mk Glim
  have hhN_meas : StronglyMeasurable hN := (Lp.aestronglyMeasurable Glim).stronglyMeasurable_mk
  have hhN_ae : (Glim : ℝ × X → ℂ) =ᵐ[ρ.prod μ] hN := (Lp.aestronglyMeasurable Glim).ae_eq_mk
  have hdiff_tendsto : Tendsto (fun n ↦ eLpNorm
      (fun t ↦ eLpNorm (fun x ↦ g n (t, x) - hN (t, x)) 2 μ) 2 ρ) atTop (𝓝 0) := by
    have hnorm : Tendsto (fun n ↦ ‖G n - Glim‖ₑ) atTop (𝓝 0) := by
      simpa only [Function.comp_def, dist_eq_norm, ofReal_norm, ENNReal.ofReal_zero] using
        (ENNReal.continuous_ofReal.tendsto 0).comp (tendsto_iff_dist_tendsto_zero.1 hGlim)
    refine (hnorm.congr fun n ↦ ?_).congr fun n ↦
      eLpNorm_prod_eq_eLpNorm_eLpNorm ((hgMeas n).sub hhN_meas).aestronglyMeasurable
    rw [MeasureTheory.Lp.eNorm_def]; refine eLpNorm_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (G n) Glim, (hgMem n).coeFn_toLp, hhN_ae] with p h1 h2 h3
    rw [h1, Pi.sub_apply, h2, h3]; rfl
  have htoReal_tm {f : ℕ → ℝ → ℝ≥0∞} (hf : ∀ n, AEStronglyMeasurable (f n) ρ)
      (ht : Tendsto (fun n ↦ eLpNorm (f n) 2 ρ) atTop (𝓝 0)) :
      TendstoInMeasure ρ (fun n t ↦ (f n t).toReal) atTop 0 :=
    tendstoInMeasure_of_tendsto_eLpNorm (p := 2) two_ne_zero
      (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
        (fun _ ↦ zero_le) fun n ↦ by
        simp only [sub_zero]; refine eLpNorm_mono_eNorm
          (hf n).aemeasurable.ennreal_toReal.aestronglyMeasurable fun t ↦ ?_
        simp only [eNorm_eq_self, ← ofReal_norm, Real.norm_of_nonneg ENNReal.toReal_nonneg]
        exact ENNReal.ofReal_toReal_le)
  have htm1 : TendstoInMeasure ρ
      (fun n t ↦ (eLpNorm (fun x ↦ g n (t, x) - hN (t, x)) 2 μ).toReal) atTop 0 := htoReal_tm
    (fun n ↦ ((hgMeas n).sub hhN_meas).aestronglyMeasurable.eLpNorm_prod_right) hdiff_tendsto
  obtain ⟨ns, hns, hns_ae⟩ := htm1.exists_seq_tendsto_ae
  have htm2 : TendstoInMeasure ρ (fun k ↦ ⇑(φ (ns k))) atTop u := by
    refine tendstoInMeasure_of_tendsto_eLpNorm (p := 2) two_ne_zero ?_
    simp_rw [show ∀ k, eLpNorm (⇑(φ (ns k)) - u) 2 ρ = eLpNorm (u - ⇑(φ (ns k))) 2 ρ from
      fun k ↦ by rw [← eLpNorm_neg, neg_sub]]
    exact hφ_tendsto.comp hns.tendsto_atTop
  obtain ⟨ms, hms, hms_ae⟩ := htm2.exists_seq_tendsto_ae; refine ⟨hN, hhN_meas, ?_⟩
  filter_upwards [hns_ae, hms_ae, ((Lp.memLp Glim).ae_eq hhN_ae).ae_memLp_prod_right]
    with t ht1 ht2 ht_mem
  have hdist_zero : eLpNorm (fun x ↦ hN (t, x) - u t x) 2 μ = 0 := by
    let idx (k : ℕ) : ℕ := ns (ms k)
    have hfin1 (k : ℕ) : eLpNorm (fun x ↦ g (idx k) (t, x) - hN (t, x)) 2 μ ≠ ∞ :=
      (((Lp.memLp (φ (idx k) t)).ae_eq (hgSlice (idx k) t).symm).sub ht_mem).eLpNorm_ne_top
    have hconv1 : Tendsto
        (fun k ↦ ENNReal.ofReal (eLpNorm (fun x ↦ g (idx k) (t, x) - hN (t, x)) 2 μ).toReal)
        atTop (𝓝 0) := by
      simpa only [Function.comp_def, ENNReal.ofReal_zero] using
        (ENNReal.continuous_ofReal.tendsto 0).comp (ht1.comp hms.tendsto_atTop)
    have h1_tend : Tendsto (fun k ↦ eLpNorm (fun x ↦ g (idx k) (t, x) - hN (t, x)) 2 μ)
        atTop (𝓝 0) := hconv1.congr fun k ↦ ENNReal.ofReal_toReal (hfin1 k)
    have h2_tend : Tendsto (fun k ↦ ‖φ (idx k) t - u t‖ₑ) atTop (𝓝 0) := by
      simpa only [Function.comp_def, dist_eq_norm, ofReal_norm, ENNReal.ofReal_zero] using
        (ENNReal.continuous_ofReal.tendsto 0).comp (tendsto_iff_dist_tendsto_zero.1 ht2)
    refine le_antisymm (le_of_tendsto_of_tendsto' tendsto_const_nhds
      (by simpa only [zero_add] using h1_tend.add h2_tend) fun k ↦ ?_) zero_le
    have hae2 : (fun x ↦ g (idx k) (t, x) - u t x) =ᵐ[μ]
        ((φ (idx k) t - u t : Lp ℂ 2 μ) : X → ℂ) := by
      filter_upwards [hgSlice (idx k) t, Lp.coeFn_sub (φ (idx k) t) (u t)] with x hx1 hx2
      rw [hx2, Pi.sub_apply, hx1]
    calc eLpNorm (fun x ↦ hN (t, x) - u t x) 2 μ ≤ eLpNorm (fun x ↦ hN (t, x) - g (idx k) (t, x))
          2 μ + eLpNorm (fun x ↦ g (idx k) (t, x) - u t x) 2 μ := by
          rw [show (fun x ↦ hN (t, x) - u t x) = (fun x ↦ hN (t, x) - g (idx k) (t, x)) +
              (fun x ↦ g (idx k) (t, x) - u t x) by funext x; simp]
          exact eLpNorm_add_le one_le_two
      _ = eLpNorm (fun x ↦ g (idx k) (t, x) - hN (t, x)) 2 μ + ‖φ (idx k) t - u t‖ₑ := by
          rw [show (fun x ↦ hN (t, x) - g (idx k) (t, x)) =
              -(fun x ↦ g (idx k) (t, x) - hN (t, x)) by funext x; simp,
            eLpNorm_neg, eLpNorm_congr_ae hae2, ← MeasureTheory.Lp.eNorm_def]
  exact ((eLpNorm_eq_zero_iff two_ne_zero).1 hdist_zero).mono fun x hx ↦ sub_eq_zero.1 hx

private theorem exists_stronglyMeasurable_prod_ae_eq [SigmaFinite μ]
    {u : ℝ → Lp ℂ 2 μ} (hu : AEStronglyMeasurable u volume) {B : ℝ}
    (hbound : ∀ᵐ t ∂(volume : Measure ℝ), ‖u t‖ ≤ B) :
    ∃ h : ℝ × X → ℂ, StronglyMeasurable h ∧
      ∀ᵐ t ∂(volume : Measure ℝ), (fun x ↦ h (t, x)) =ᵐ[μ] (u t : X → ℂ) := by
  choose hN hhN_meas hhN_ae using fun N ↦ exists_stronglyMeasurable_slab_ae_eq hu hbound N
  let S (n : ℕ) : Set ℝ := Icc (-(n : ℝ)) n
  let A : ℕ → Set ℝ | 0 => S 0 | n + 1 => S (n + 1) \ S n
  have hA_meas (n : ℕ) : MeasurableSet (A n) := by
    cases n with
    | zero => exact measurableSet_Icc
    | succ => exact measurableSet_Icc.diff measurableSet_Icc
  have hA_sub (n : ℕ) : A n ⊆ S n := by cases n <;> simp [A, sdiff_subset]
  have hA_disj : Pairwise (Disjoint on A) := by
    intro m n hmn; wlog hlt : m < n generalizing m n
    · exact (this hmn.symm (lt_of_le_of_ne (not_lt.1 hlt) hmn.symm)).symm
    cases n with
    | zero => exact absurd hlt (Nat.not_lt_zero _)
    | succ n =>
      have hm_le : m ≤ n := Nat.lt_succ_iff.1 hlt; exact Set.disjoint_left.2 fun t htm htn ↦
        htn.2 ((Icc_subset_Icc (by gcongr) (by gcongr)) (hA_sub m htm))
  have hA_cover (t : ℝ) : ∃ n, t ∈ A n := by
    obtain ⟨n, hn⟩ := exists_nat_ge |t|; have hmem : t ∈ S n := abs_le.1 hn; clear hn
    induction n with
    | zero => exact ⟨0, hmem⟩
    | succ n ih => exact if hprev : t ∈ S n then ih hprev else ⟨n + 1, hmem, hprev⟩
  let h : ℝ × X → ℂ := fun p ↦ ∑' n : ℕ, (A n ×ˢ (univ : Set X)).indicator (hN n) p
  have hzero {t : ℝ} {x : X} {n₀ : ℕ} (hn₀ : t ∈ A n₀) {n : ℕ} (hne : n ≠ n₀) :
      (A n ×ˢ (univ : Set X)).indicator (hN n) (t, x) = 0 := Set.indicator_of_notMem
    (fun hp : (t, x) ∈ A n ×ˢ (univ : Set X) ↦ Set.disjoint_left.1 (hA_disj hne) hp.1 hn₀) _
  have hh_eq (t : ℝ) (x : X) {n₀ : ℕ} (hn₀ : t ∈ A n₀) : h (t, x) = hN n₀ (t, x) := by
    simp only [h]; rw [tsum_eq_single n₀ (fun n hne ↦ hzero hn₀ hne),
      Set.indicator_of_mem (mem_prod.2 ⟨hn₀, trivial⟩)]
  have hh_meas : StronglyMeasurable h := by
    have hpart (K : ℕ) : StronglyMeasurable
        (fun p : ℝ × X ↦ ∑ n ∈ Finset.range K, (A n ×ˢ (univ : Set X)).indicator (hN n) p) := by
      rw [show (fun p : ℝ × X ↦ ∑ n ∈ Finset.range K,
            (A n ×ˢ (univ : Set X)).indicator (hN n) p) =
          ∑ n ∈ Finset.range K, (A n ×ˢ (univ : Set X)).indicator (hN n) by ext p; simp]
      exact Finset.stronglyMeasurable_sum _ fun n _ ↦
        (hhN_meas n).indicator ((hA_meas n).prod MeasurableSet.univ)
    refine stronglyMeasurable_of_tendsto atTop hpart (tendsto_pi_nhds.2 fun p ↦ ?_)
    obtain ⟨n₀, hn₀⟩ := hA_cover p.1; rw [hh_eq p.1 p.2 hn₀]
    refine tendsto_const_nhds.congr' ((eventually_gt_atTop n₀).mono fun K hK ↦ ?_)
    dsimp only; rw [Finset.sum_eq_single n₀ (fun n _ hne ↦ hzero hn₀ hne)
      (fun hnot ↦ absurd (Finset.mem_range.2 hK) hnot),
      Set.indicator_of_mem (mem_prod.2 ⟨hn₀, trivial⟩)]
  have hh_ae : ∀ᵐ t ∂(volume : Measure ℝ), (fun x ↦ h (t, x)) =ᵐ[μ] (u t : X → ℂ) := by
    filter_upwards [ae_all_iff.2 fun n ↦ (ae_restrict_iff' measurableSet_Icc).1 (hhN_ae n)]
      with t ht
    obtain ⟨n₀, hn₀⟩ := hA_cover t
    rw [show (fun x ↦ h (t, x)) = fun x ↦ hN n₀ (t, x) from funext fun x ↦ hh_eq t x hn₀]
    exact ht n₀ (hA_sub n₀ hn₀)
  exact ⟨h, hh_meas, hh_ae⟩

private lemma memLp_slice_indicator {T : ℝ} {K : Set X} (hK : MeasurableSet K)
    (hK_fin : μ K ≠ ∞) {U : Set (ℝ × X)} (hU : MeasurableSet U) (t : ℝ) :
    MemLp (fun x ↦ (U ∩ (Icc (-T) T ×ˢ K)).indicator (fun _ ↦ (1 : ℂ)) (t, x)) 2 μ := by
  have hm : StronglyMeasurable
      (fun x ↦ (U ∩ (Icc (-T) T ×ˢ K)).indicator (fun _ ↦ (1 : ℂ)) (t, x)) :=
    (stronglyMeasurable_const.indicator
      (hU.inter (measurableSet_Icc.prod hK))).comp_measurable measurable_prodMk_left
  have htop : MemLp (fun x ↦ (U ∩ (Icc (-T) T ×ˢ K)).indicator (fun _ ↦ (1 : ℂ)) (t, x)) ∞ μ :=
    memLp_top_of_bound hm.aestronglyMeasurable 1 (ae_of_all _ fun x ↦ by
      by_cases hx : (t, x) ∈ U ∩ (Icc (-T) T ×ˢ K) <;> simp [hx])
  exact htop.mono_exponent_of_measure_support_ne_top (s := K)
    (fun x hx ↦ Set.indicator_of_notMem (fun hm : (t, x) ∈ U ∩ (Icc (-T) T ×ˢ K) ↦ hx hm.2.2) _)
    hK_fin le_top

private theorem aestronglyMeasurable_slice_indicator
    {T : ℝ} {K : Set X} (hK : MeasurableSet K) (hK_fin : μ K ≠ ∞)
    (W : Set (ℝ × X)) (hW : MeasurableSet W) :
    AEStronglyMeasurable (fun t : ℝ ↦ (memLp_slice_indicator (T := T) hK hK_fin hW t).toLp
      (fun x ↦ (W ∩ (Icc (-T) T ×ˢ K)).indicator (fun _ ↦ (1 : ℂ)) (t, x))) volume := by
  let R : Set (ℝ × X) := Icc (-T) T ×ˢ K
  have hR_meas : MeasurableSet R := measurableSet_Icc.prod hK
  let toLpInd (U : Set (ℝ × X)) (hU : MeasurableSet U) (t : ℝ) : Lp ℂ 2 μ :=
    (memLp_slice_indicator (T := T) hK hK_fin hU t).toLp
      (fun x ↦ (U ∩ R).indicator (fun _ ↦ (1 : ℂ)) (t, x))
  have hcoe (U : Set (ℝ × X)) (hU : MeasurableSet U) (t : ℝ) :
      (toLpInd U hU t : X → ℂ) =ᵐ[μ] fun x ↦ (U ∩ R).indicator (fun _ ↦ (1 : ℂ)) (t, x) :=
    (memLp_slice_indicator (T := T) hK hK_fin hU t).coeFn_toLp
  change AEStronglyMeasurable (toLpInd W hW) volume
  have hrect (A : Set ℝ) (hA : MeasurableSet A) (B : Set X) (hB : MeasurableSet B) :
      AEStronglyMeasurable (toLpInd (A ×ˢ B) (hA.prod hB)) volume := by
    have heq : toLpInd (A ×ˢ B) (hA.prod hB) =
        (A ∩ Icc (-T) T).indicator (fun _ ↦ indicatorConstLp 2 (hB.inter hK)
          (ne_top_of_le_ne_top hK_fin (measure_mono inter_subset_right)) (1 : ℂ)) := by
      funext t; apply Lp.ext; by_cases ht : t ∈ A ∩ Icc (-T) T
      · rw [Set.indicator_of_mem ht]
        filter_upwards [hcoe _ (hA.prod hB) t,
          indicatorConstLp_coeFn (p := 2) (c := (1 : ℂ))] with x h1 h2; rw [h1, h2]
        by_cases hx : x ∈ B ∩ K
        · rw [Set.indicator_of_mem hx,
            Set.indicator_of_mem (show (t, x) ∈ (A ×ˢ B) ∩ R from ⟨⟨ht.1, hx.1⟩, ⟨ht.2, hx.2⟩⟩)]
        · rw [Set.indicator_of_notMem hx,
            Set.indicator_of_notMem (fun hm : (t, x) ∈ (A ×ˢ B) ∩ R ↦ hx ⟨hm.1.2, hm.2.2⟩)]
      · rw [Set.indicator_of_notMem ht]
        filter_upwards [hcoe _ (hA.prod hB) t, Lp.coeFn_zero ℂ 2 μ] with x h1 h2; rw [h1, h2,
          Set.indicator_of_notMem (fun hm : (t, x) ∈ (A ×ˢ B) ∩ R ↦ ht ⟨hm.1.1, hm.2.1⟩)]; rfl
    rw [heq]; exact aestronglyMeasurable_const.indicator (hA.inter measurableSet_Icc)
  induction W, hW using MeasurableSpace.induction_on_inter
      generateFrom_prod.symm isPiSystem_prod with
  | empty =>
    exact (aestronglyMeasurable_zero (μ := volume)).congr (ae_of_all _ fun t ↦ Lp.ext <| by
      filter_upwards [hcoe ∅ MeasurableSet.empty t, Lp.coeFn_zero ℂ 2 μ] with x h1 h2
      change ((0 : Lp ℂ 2 μ) : X → ℂ) x = (toLpInd ∅ MeasurableSet.empty t : X → ℂ) x
      rw [h2]; simpa [toLpInd] using h1.symm)
  | basic U hU => rcases hU with ⟨A, hA, B, hB, rfl⟩; exact hrect A hA B hB
  | compl U hU ih =>
    have hdiff : toLpInd Uᶜ hU.compl = toLpInd univ MeasurableSet.univ - toLpInd U hU :=
      funext fun t ↦ Lp.ext <| by
        filter_upwards [hcoe Uᶜ hU.compl t,
          Lp.coeFn_sub (toLpInd univ MeasurableSet.univ t) (toLpInd U hU t),
          hcoe univ MeasurableSet.univ t, hcoe U hU t] with x h1 h2 h3 h4
        change (toLpInd Uᶜ hU.compl t : X → ℂ) x =
          ((toLpInd univ MeasurableSet.univ t - toLpInd U hU t : Lp ℂ 2 μ) : X → ℂ) x
        rw [h1, h2, Pi.sub_apply, h3, h4]; by_cases hR : (t, x) ∈ R
        · by_cases hx : (t, x) ∈ U <;> simp [R, hR, hx]
        · simp [R, hR]
    have huniv : AEStronglyMeasurable (toLpInd univ MeasurableSet.univ) volume :=
      (hrect univ MeasurableSet.univ univ MeasurableSet.univ).congr (ae_of_all _ fun t ↦ by
        simp [toLpInd, Set.univ_prod_univ])
    exact (huniv.sub ih).congr (ae_of_all _ (funext_iff.1 hdiff.symm))
  | iUnion g hdisj hg ih =>
    have hlim : ∀ t, Tendsto (fun m : ℕ ↦ ∑ k ∈ Finset.range m, toLpInd (g k) (hg k) t)
        atTop (𝓝 (toLpInd (⋃ k, g k) (MeasurableSet.iUnion hg) t)) := fun t ↦ by
      rw [tendsto_iff_norm_sub_tendsto_zero]; let s (m : ℕ) (x : X) : ℂ :=
        ∑ k ∈ Finset.range m, (g k ∩ R).indicator (fun _ ↦ (1 : ℂ)) (t, x)
      let sLim (x : X) : ℂ := ((⋃ k, g k) ∩ R).indicator (fun _ ↦ (1 : ℂ)) (t, x)
      have hs_meas (m : ℕ) : StronglyMeasurable (s m) := by
        rw [show s m = ∑ k ∈ Finset.range m,
            fun x ↦ (g k ∩ R).indicator (fun _ ↦ (1 : ℂ)) (t, x) by ext x; simp [s]]
        exact Finset.stronglyMeasurable_sum _ fun k _ ↦
          (stronglyMeasurable_const.indicator ((hg k).inter hR_meas)).comp_measurable
            measurable_prodMk_left
      have hsLim_meas : StronglyMeasurable sLim := (stronglyMeasurable_const.indicator
        ((MeasurableSet.iUnion hg).inter hR_meas)).comp_measurable measurable_prodMk_left
      have huniq {x : X} {k₀ : ℕ} (hk₀ : (t, x) ∈ g k₀) {k : ℕ} (hne : k ≠ k₀) :
          (g k ∩ R).indicator (fun _ ↦ (1 : ℂ)) (t, x) = 0 := Set.indicator_of_notMem
        (fun hm : (t, x) ∈ g k ∩ R ↦ Set.disjoint_left.1 (hdisj hne) hm.1 hk₀) _
      have hs_tend (x : X) : Tendsto (fun m ↦ s m x) atTop (𝓝 (sLim x)) := by
        by_cases hx : (t, x) ∈ (⋃ k, g k) ∩ R
        · obtain ⟨k₀, hk₀⟩ := mem_iUnion.1 hx.1
          refine tendsto_const_nhds.congr' ((eventually_gt_atTop k₀).mono fun m hm ↦ ?_)
          dsimp only [s, sLim]; rw [Finset.sum_eq_single k₀ (fun k _ hne ↦ huniq hk₀ hne)
            (fun hnot ↦ absurd (Finset.mem_range.2 hm) hnot),
            Set.indicator_of_mem (show (t, x) ∈ g k₀ ∩ R from ⟨hk₀, hx.2⟩),
            Set.indicator_of_mem hx]
        · have hs0 : ∀ m, s m x = 0 := fun m ↦ Finset.sum_eq_zero fun k _ ↦
            Set.indicator_of_notMem
              (fun hm : (t, x) ∈ g k ∩ R ↦ hx ⟨mem_iUnion.2 ⟨k, hm.1⟩, hm.2⟩) _
          simp only [sLim, Set.indicator_of_notMem hx, hs0, tendsto_const_nhds]
      have hdom_int : Integrable (K.indicator (fun _ ↦ (1 : ℝ))) μ :=
        (integrable_indicator_iff hK).2 (integrableOn_const hK_fin eNorm_ne_top)
      have hbd (m : ℕ) : ∀ᵐ x ∂μ, ‖‖s m x - sLim x‖ ^ 2‖ ≤ K.indicator (fun _ ↦ (1 : ℝ)) x :=
        ae_of_all _ fun x ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _)]; by_cases hxK : x ∈ K
          · rw [Set.indicator_of_mem hxK]
            by_cases hxU : (t, x) ∈ (⋃ k, g k) ∩ R
            · obtain ⟨k₀, hk₀⟩ := mem_iUnion.1 hxU.1
              dsimp only [s, sLim]; rw [Set.indicator_of_mem hxU]; by_cases hlt : k₀ < m
              · rw [Finset.sum_eq_single k₀ (fun k _ hne ↦ huniq hk₀ hne)
                  (fun hnot ↦ absurd (Finset.mem_range.2 hlt) hnot),
                  Set.indicator_of_mem (show (t, x) ∈ g k₀ ∩ R from ⟨hk₀, hxU.2⟩),
                  sub_self, norm_zero]; norm_num
              · rw [Finset.sum_eq_zero fun k hk ↦ huniq hk₀ (ne_of_lt (lt_of_lt_of_le
                  (Finset.mem_range.1 hk) (not_lt.1 hlt))), zero_sub, norm_neg, norm_one, one_pow]
            · have hs0 : s m x = 0 := Finset.sum_eq_zero fun k _ ↦ Set.indicator_of_notMem
                (fun hm : (t, x) ∈ g k ∩ R ↦ hxU ⟨mem_iUnion.2 ⟨k, hm.1⟩, hm.2⟩) _
              simp [sLim, hs0, hxU]
          · have hnotR : (t, x) ∉ R := fun hm ↦ hxK hm.2; have hs0 : s m x = 0 :=
              Finset.sum_eq_zero fun k _ ↦
                Set.indicator_of_notMem (fun hm : (t, x) ∈ g k ∩ R ↦ hnotR hm.2) _
            simp [sLim, hs0, hnotR, Set.indicator_of_notMem hxK]
      have htend_sq : Tendsto (fun m ↦ ‖∑ k ∈ Finset.range m, toLpInd (g k) (hg k) t -
          toLpInd (⋃ k, g k) (MeasurableSet.iUnion hg) t‖ ^ 2) atTop (𝓝 0) := by
        have hnorm_sq (m : ℕ) :
            ‖∑ k ∈ Finset.range m, toLpInd (g k) (hg k) t -
                toLpInd (⋃ k, g k) (MeasurableSet.iUnion hg) t‖ ^ 2 =
              ∫ x, ‖s m x - sLim x‖ ^ 2 ∂μ := by
          rw [← Lp.integral_norm_sq_eq_norm_sq]; refine integral_congr_ae ?_
          filter_upwards [Lp.coeFn_sub (∑ k ∈ Finset.range m, toLpInd (g k) (hg k) t)
              (toLpInd (⋃ k, g k) (MeasurableSet.iUnion hg) t),
            Lp.coeFn_fun_finsetSum (Finset.range m) (fun k ↦ toLpInd (g k) (hg k) t),
            ae_all_iff.2 fun k ↦ hcoe (g k) (hg k) t,
            hcoe (⋃ k, g k) (MeasurableSet.iUnion hg) t] with x hsub hsum hgk hgu
          rw [hsub, Pi.sub_apply, hsum, Finset.sum_congr rfl (fun k _ ↦ hgk k), hgu]
        simp_rw [hnorm_sq]; rw [show (0 : ℝ) = ∫ _ : X, (0 : ℝ) ∂μ by simp]
        exact tendsto_integral_of_dominated_convergence (K.indicator (fun _ ↦ (1 : ℝ)))
          (fun m ↦ ((hs_meas m).sub hsLim_meas).norm.measurable.pow_const 2
            |>.aestronglyMeasurable)
          hdom_int hbd (ae_of_all _ fun x ↦ by
            simpa using ((hs_tend x).sub_const (sLim x)).norm.pow 2)
      simpa only [Function.comp_def, Real.sqrt_zero, Real.sqrt_sq (norm_nonneg _)] using
        (Real.continuous_sqrt.tendsto 0).comp htend_sq
    exact aestronglyMeasurable_of_tendsto_ae atTop
      (fun m ↦ Finset.aestronglyMeasurable_fun_sum _ fun k _ ↦ ih k) (ae_of_all _ hlim)

private theorem aestronglyMeasurable_slice_toLp
    {T : ℝ} {K : Set X} (hK : MeasurableSet K) (hK_fin : μ K ≠ ∞)
    {f : ℝ × X → ℂ} (hf_meas : StronglyMeasurable f) {M : ℝ} (hM : ∀ p, ‖f p‖ ≤ M)
    (hsupp : ∀ p, p ∉ Icc (-T) T ×ˢ K → f p = 0) (hmem : ∀ t, MemLp (fun x ↦ f (t, x)) 2 μ) :
    AEStronglyMeasurable (fun t : ℝ ↦ (hmem t).toLp (fun x ↦ f (t, x))) volume := by
  set R : Set (ℝ × X) := Icc (-T) T ×ˢ K
  have hR_meas : MeasurableSet R := measurableSet_Icc.prod hK
  let M' : ℝ := max M 0; have hM' : ∀ p, ‖f p‖ ≤ M' := fun p ↦ (hM p).trans (le_max_left M 0)
  have hM'_nonneg : 0 ≤ M' := le_max_right M 0
  let ψ : ℕ → SimpleFunc (ℝ × X) ℂ := hf_meas.approxBounded M'
  let ψR (k : ℕ) : ℝ × X → ℂ := R.indicator (ψ k)
  have hψR_le (k : ℕ) (p : ℝ × X) : ‖ψR k p‖ ≤ M' := by
    by_cases hp : p ∈ R
    · simp only [ψR, Set.indicator_of_mem hp]; exact hf_meas.norm_approxBounded_le hM'_nonneg k p
    · simp [ψR, hp, hM'_nonneg]
  have hψR_mem (k : ℕ) (t : ℝ) : MemLp (fun x ↦ ψR k (t, x)) 2 μ :=
    (memLp_top_of_bound (((ψ k).stronglyMeasurable.indicator hR_meas).comp_measurable
      measurable_prodMk_left).aestronglyMeasurable M'
      (ae_of_all _ fun x ↦ hψR_le k (t, x))).mono_exponent_of_measure_support_ne_top (s := K)
      (fun x hx ↦ Set.indicator_of_notMem (fun hm : (t, x) ∈ R ↦ hx hm.2) _) hK_fin le_top
  let Ψ (k : ℕ) (t : ℝ) : Lp ℂ 2 μ := (hψR_mem k t).toLp (fun x ↦ ψR k (t, x))
  have hΨ_meas (k : ℕ) : AEStronglyMeasurable (Ψ k) volume := by
    let fib (c : ℂ) : Set (ℝ × X) := ⇑(ψ k) ⁻¹' {c}
    let toLpInd (U : Set (ℝ × X)) (hU : MeasurableSet U) (t : ℝ) : Lp ℂ 2 μ :=
      (memLp_slice_indicator (T := T) hK hK_fin hU t).toLp
        (fun x ↦ (U ∩ R).indicator (fun _ ↦ (1 : ℂ)) (t, x))
    have hcoe (U : Set (ℝ × X)) (hU : MeasurableSet U) (t : ℝ) :
        (toLpInd U hU t : X → ℂ) =ᵐ[μ] fun x ↦ (U ∩ R).indicator (fun _ ↦ (1 : ℂ)) (t, x) :=
      (memLp_slice_indicator (T := T) hK hK_fin hU t).coeFn_toLp
    have heq : Ψ k =
        fun t ↦ ∑ c ∈ (ψ k).range, c • toLpInd (fib c) ((ψ k).measurableSet_fiber c) t := by
      funext t; apply Lp.ext; filter_upwards [(hψR_mem k t).coeFn_toLp,
        Lp.coeFn_fun_finsetSum (ψ k).range
          (fun c ↦ c • toLpInd (fib c) ((ψ k).measurableSet_fiber c) t),
        ae_all_iff.2 fun c : (ψ k).range ↦
          Lp.coeFn_smul c.1 (toLpInd (fib c.1) ((ψ k).measurableSet_fiber c.1) t),
        ae_all_iff.2 fun c : (ψ k).range ↦
          hcoe (fib c.1) ((ψ k).measurableSet_fiber c.1) t] with x h1 h2 h3 h4
      rw [h1, h2, show ∑ c ∈ (ψ k).range,
          (c • toLpInd (fib c) ((ψ k).measurableSet_fiber c) t) x =
          ∑ c ∈ (ψ k).range, c * (fib c ∩ R).indicator (fun _ ↦ (1 : ℂ)) (t, x) from
        Finset.sum_congr rfl fun c hc ↦ by
          have h3c := h3 ⟨c, hc⟩
          simp only [Pi.smul_apply, smul_eq_mul] at h3c ⊢; rw [h3c, h4 ⟨c, hc⟩]]
      by_cases hR : (t, x) ∈ R
      · simp only [ψR, Set.indicator_of_mem hR]
        rw [Finset.sum_eq_single (ψ k (t, x))
          (fun c _ hne ↦ by rw [Set.indicator_of_notMem
            (fun hm : (t, x) ∈ fib c ∩ R ↦ hne hm.1.symm), mul_zero])
          (fun hnot ↦ absurd ((ψ k).mem_range_self (t, x)) hnot),
          Set.indicator_of_mem (show (t, x) ∈ fib (ψ k (t, x)) ∩ R from ⟨rfl, hR⟩), mul_one]
      · simp only [ψR, Set.indicator_of_notMem hR]; symm
        exact Finset.sum_eq_zero fun c _ ↦ by
          rw [Set.indicator_of_notMem (fun hm : (t, x) ∈ fib c ∩ R ↦ hR hm.2), mul_zero]
    rw [heq]; exact Finset.aestronglyMeasurable_fun_sum _ fun c _ ↦
      (aestronglyMeasurable_slice_indicator (T := T) hK hK_fin
        (fib c) ((ψ k).measurableSet_fiber c)).const_smul c
  refine aestronglyMeasurable_of_tendsto_ae atTop hΨ_meas (ae_of_all _ fun t ↦ ?_)
  rw [tendsto_iff_norm_sub_tendsto_zero]; have hnorm_sq (k : ℕ) :
      ‖Ψ k t - (hmem t).toLp (fun x ↦ f (t, x))‖ ^ 2 = ∫ x, ‖ψR k (t, x) - f (t, x)‖ ^ 2 ∂μ := by
    rw [← Lp.integral_norm_sq_eq_norm_sq]; refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (Ψ k t) ((hmem t).toLp (fun x ↦ f (t, x))),
      (hψR_mem k t).coeFn_toLp, (hmem t).coeFn_toLp] with x h1 h2 h3
    rw [h1, Pi.sub_apply, h2, h3]
  have htend_sq :
      Tendsto (fun k ↦ ‖Ψ k t - (hmem t).toLp (fun x ↦ f (t, x))‖ ^ 2) atTop (𝓝 0) := by
    simp_rw [hnorm_sq]; rw [show (0 : ℝ) = ∫ _ : X, (0 : ℝ) ∂μ by simp]
    refine tendsto_integral_of_dominated_convergence (K.indicator (fun _ ↦ (2 * M') ^ 2))
      (fun k ↦ ((((ψ k).stronglyMeasurable.indicator hR_meas).sub hf_meas).comp_measurable
        measurable_prodMk_left).norm.measurable.pow_const 2 |>.aestronglyMeasurable)
      ((integrable_indicator_iff hK).2 (integrableOn_const hK_fin eNorm_ne_top))
      (fun k ↦ ae_of_all _ fun x ↦ ?_) (ae_of_all _ fun x ↦ ?_)
    · rw [Real.norm_of_nonneg (sq_nonneg _)]; by_cases hxK : x ∈ K
      · rw [Set.indicator_of_mem hxK]; exact pow_le_pow_left₀ (norm_nonneg _)
          ((norm_sub_le _ _).trans (by linarith [hψR_le k (t, x), hM' (t, x)])) 2
      · have hnotR : (t, x) ∉ R := fun hm ↦ hxK hm.2
        simp [ψR, hnotR, hsupp (t, x) hnotR, Set.indicator_of_notMem hxK]
    · have hpt_k : Tendsto (fun k ↦ ψR k (t, x)) atTop (𝓝 (f (t, x))) := by
        by_cases hR : (t, x) ∈ R
        · simp only [ψR, Set.indicator_of_mem hR]
          exact hf_meas.tendsto_approxBounded_of_norm_le (hM' (t, x))
        · simp [ψR, hR, hsupp (t, x) hR]
      simpa using (hpt_k.sub_const (f (t, x))).norm.pow 2
  simpa only [Function.comp_def, Real.sqrt_zero, Real.sqrt_sq (norm_nonneg _)] using
    (Real.continuous_sqrt.tendsto 0).comp htend_sq

private noncomputable def topSliceSet (μ : Measure X) [SigmaFinite μ] (h : ℝ × X → ℂ)
    (b : ℝ → ℝ≥0∞) (δ : ℝ) (N : ℕ) (t : ℝ) : Set X :=
  spanningSets μ N ∩ {x | (1 - δ) * (b t).toReal ≤ ‖h (t, x)‖}

private lemma topSliceSet_subset [SigmaFinite μ] (h : ℝ × X → ℂ) (b : ℝ → ℝ≥0∞) (δ : ℝ) (N : ℕ)
    (t : ℝ) : topSliceSet μ h b δ N t ⊆ spanningSets μ N := inter_subset_left

private noncomputable def topTimeSet (μ : Measure X) [SigmaFinite μ] (h : ℝ × X → ℂ)
    (b : ℝ → ℝ≥0∞) (δ : ℝ) (N : ℕ) : Set ℝ :=
  Icc (-(N : ℝ)) N ∩ {t | ((N : ℝ) + 1)⁻¹ ≤ (b t).toReal ∧
    ((N : ℝ) + 1)⁻¹ ≤ (μ (topSliceSet μ h b δ N t)).toReal}

private lemma measurableSet_topSliceSet [SigmaFinite μ] {h : ℝ × X → ℂ}
    (hh_meas : StronglyMeasurable h) (b : ℝ → ℝ≥0∞) (δ : ℝ) (N : ℕ) (t : ℝ) :
    MeasurableSet (topSliceSet μ h b δ N t) := (measurableSet_spanningSets μ N).inter
  (((hh_meas.comp_measurable measurable_prodMk_left).norm.measurable) measurableSet_Ici)

private lemma measurable_measure_topSliceSet [SigmaFinite μ] {h : ℝ × X → ℂ}
    (hh_meas : StronglyMeasurable h) {b : ℝ → ℝ≥0∞} (hb_meas : Measurable b) (δ : ℝ) (N : ℕ) :
    Measurable (fun t ↦ μ (topSliceSet μ h b δ N t)) := by
  let S_A : Set (ℝ × X) :=
    (univ ×ˢ spanningSets μ N) ∩ {p : ℝ × X | (1 - δ) * (b p.1).toReal ≤ ‖h p‖}
  have hSA_meas : MeasurableSet S_A :=
    (MeasurableSet.univ.prod (measurableSet_spanningSets μ N)).inter
      (measurableSet_le (measurable_const.mul (hb_meas.ennreal_toReal.comp measurable_fst))
        hh_meas.norm.measurable)
  have heq : (fun t ↦ μ (topSliceSet μ h b δ N t)) =
      fun t ↦ ∫⁻ x, S_A.indicator (fun _ ↦ (1 : ℝ≥0∞)) (t, x) ∂μ := by
    funext t; have hsec : (fun x ↦ S_A.indicator (fun _ ↦ (1 : ℝ≥0∞)) (t, x)) =
        (topSliceSet μ h b δ N t).indicator (fun _ ↦ 1) := by
      ext x; by_cases hx : x ∈ topSliceSet μ h b δ N t
      · rw [Set.indicator_of_mem (show (t, x) ∈ S_A from ⟨⟨trivial, hx.1⟩, hx.2⟩),
          Set.indicator_of_mem hx]
      · rw [Set.indicator_of_notMem (fun h' : (t, x) ∈ S_A ↦ hx ⟨h'.1.2, h'.2⟩),
          Set.indicator_of_notMem hx]
    rw [hsec, lintegral_indicator (measurableSet_topSliceSet hh_meas b δ N t),
      setLIntegral_const, one_mul]
  rw [heq]; exact (measurable_const.indicator hSA_meas).lintegral_prod_right'

private lemma measurableSet_topTimeSet [SigmaFinite μ] {h : ℝ × X → ℂ}
    (hh_meas : StronglyMeasurable h) {b : ℝ → ℝ≥0∞} (hb_meas : Measurable b) (δ : ℝ) (N : ℕ) :
    MeasurableSet (topTimeSet μ h b δ N) := measurableSet_Icc.inter
  ((measurableSet_le measurable_const hb_meas.ennreal_toReal).inter
    (measurableSet_le measurable_const
      (measurable_measure_topSliceSet hh_meas hb_meas δ N).ennreal_toReal))

private lemma mixed_top_inner_slice_lower {u_t g_t : Lp ℂ 2 μ} {h_t : X → ℂ}
    (ht : h_t =ᵐ[μ] (u_t : X → ℂ)) {b_t δ q : ℝ} (hb_pos : 0 < b_t) (h1δ_pos : 0 < 1 - δ)
    {A : Set X} (hA_meas : MeasurableSet A) (hmA_pos : 0 < (μ A).toReal) (hmA_ne_top : μ A ≠ ∞)
    (hA_lb : ∀ x ∈ A, (1 - δ) * b_t ≤ ‖h_t x‖)
    (hg_ae : (g_t : X → ℂ) =ᵐ[μ] fun x ↦ ((b_t ^ (q - 1) / (μ A).toReal : ℝ) : ℂ) *
      A.indicator (fun y ↦ h_t y / (‖h_t y‖ : ℂ)) x) :
    (∃ r : ℝ, ⟪u_t, g_t⟫_ℂ = (r : ℂ)) ∧ (1 - δ) * b_t ^ q ≤ (⟪u_t, g_t⟫_ℂ).re := by
  let c : ℝ := b_t ^ (q - 1) / (μ A).toReal
  have hc_nonneg : 0 ≤ c := div_nonneg (Real.rpow_nonneg hb_pos.le _) ENNReal.toReal_nonneg
  let r_real (x : X) : ℝ := c * A.indicator (fun y ↦ ‖h_t y‖) x
  have hpt : (fun x ↦ ⟪(u_t : X → ℂ) x, (g_t : X → ℂ) x⟫_ℂ) =ᵐ[μ]
      fun x ↦ ((r_real x : ℝ) : ℂ) := by
    filter_upwards [ht, hg_ae] with x htx hgx; rw [← htx, hgx]; by_cases hx : x ∈ A
    · have hh_pos : 0 < ‖h_t x‖ := lt_of_lt_of_le (mul_pos h1δ_pos hb_pos) (hA_lb x hx)
      have hpair_x : ⟪h_t x, h_t x / (‖h_t x‖ : ℂ)⟫_ℂ = ((‖h_t x‖ : ℝ) : ℂ) := by
        rw [show h_t x / (‖h_t x‖ : ℂ) = (((‖h_t x‖ : ℝ) : ℂ)⁻¹) • h_t x by
            rw [div_eq_inv_mul, smul_eq_mul], inner_smul_right, inner_self_eq_norm_sq_to_K, sq]
        field_simp [Complex.ofReal_ne_zero.2 hh_pos.ne']; rfl
      simp only [r_real, Set.indicator_of_mem hx]
      rw [show (c : ℂ) * (h_t x / (‖h_t x‖ : ℂ)) = (c : ℂ) • (h_t x / (‖h_t x‖ : ℂ)) by
          simp [smul_eq_mul], inner_smul_right, hpair_x, ← Complex.ofReal_mul]
    · simp [r_real, hx]
  have hint_r : Integrable r_real μ :=
    (Complex.reCLM.integrable_comp (L2.integrable_inner u_t g_t)).congr
      (hpt.mono fun x hx ↦ by simp only [Complex.reCLM_apply, hx, Complex.ofReal_re])
  have hval : ⟪u_t, g_t⟫_ℂ = ((∫ x, r_real x ∂μ : ℝ) : ℂ) := by
    rw [L2.inner_def, integral_congr_ae hpt, integral_complex_ofReal]
  have hlb_pt : ∀ x, (c * ((1 - δ) * b_t)) * A.indicator (fun _ ↦ (1 : ℝ)) x ≤ r_real x :=
    fun x ↦ by
      by_cases hx : x ∈ A
      · simp only [r_real, Set.indicator_of_mem hx, mul_one]
        exact mul_le_mul_of_nonneg_left (hA_lb x hx) hc_nonneg
      · simp [r_real, hx]
  have hmono := integral_mono (((integrable_indicator_iff hA_meas).2
    (integrableOn_const hmA_ne_top eNorm_ne_top)).const_mul _) hint_r hlb_pt
  rw [integral_const_mul, integral_indicator hA_meas, setIntegral_const,
    smul_eq_mul, mul_one, Measure.real] at hmono
  have hpow : b_t ^ (q - 1) * b_t = b_t ^ q := by
    conv_rhs => rw [show q = (q - 1) + 1 by ring]; rw [Real.rpow_add hb_pos, Real.rpow_one]
  have heq_lhs : (c * ((1 - δ) * b_t)) * (μ A).toReal = (1 - δ) * b_t ^ q := by
    dsimp only [c]; field_simp [hmA_pos.ne']; rw [← hpow]
  rw [heq_lhs] at hmono; refine ⟨⟨∫ x, r_real x ∂μ, hval⟩, ?_⟩
  rw [hval, Complex.ofReal_re]; exact hmono

section DualityStep

variable [SigmaFinite μ] {p q : ℝ≥0} (hq : 1 < q) (hpq : p.HolderConjugate q)
  {u : ℝ → Lp ℂ 2 μ} (hu : AEStronglyMeasurable u volume) {B : ℝ}
  (hbound : ∀ᵐ t ∂(volume : Measure ℝ), ‖u t‖ ≤ B) {C : ℝ≥0∞}
  (hC : ∀ (G : ℝ → Lp ℂ 2 μ) (M : ℝ) (T : ℝ),
    AEStronglyMeasurable G volume → (∀ t, ‖G t‖ ≤ M) → (∀ t, t ∉ Icc (-T) T → G t = 0) →
    ‖∫ t, ⟪u t, G t⟫_ℂ‖ₑ ≤ C * eLpNorm (fun t ↦ eLpNorm (G t) 1 μ) p volume)
  {h : ℝ × X → ℂ} (hh_meas : StronglyMeasurable h)
  (hh_ae : ∀ᵐ t ∂(volume : Measure ℝ), (fun x ↦ h (t, x)) =ᵐ[μ] (u t : X → ℂ))

include hq hpq hh_meas hh_ae in private theorem exists_mixed_top_test_family
    {K : ℕ} {b : ℝ → ℝ≥0∞} (hb_meas : Measurable b) (hb_ne_top : ∀ t, b t ≠ ∞)
    (hb_real_le : ∀ t, (b t).toReal ≤ (K : ℝ)) {δ : ℝ} (hδ1 : δ < 1) (N : ℕ) :
    let EN := topTimeSet μ h b δ N; ∃ (G : ℝ → Lp ℂ 2 μ) (M : ℝ),
      AEStronglyMeasurable G volume ∧ (∀ t, ‖G t‖ ≤ M) ∧ (∀ t, t ∉ Icc (-(N : ℝ)) N → G t = 0) ∧
        eLpNorm (fun t ↦ eLpNorm (G t) 1 μ) p volume =
          eLpNorm (EN.indicator b) q volume ^ ((q : ℝ) - 1) ∧
        ∀ᵐ t ∂(volume : Measure ℝ), (∃ r : ℝ, ⟪u t, G t⟫_ℂ = (r : ℂ)) ∧
          EN.indicator (fun τ ↦ (1 - δ) * (b τ).toReal ^ (q : ℝ)) t ≤ (⟪u t, G t⟫_ℂ).re := by
  intro EN; let A (t : ℝ) : Set X := topSliceSet μ h b δ N t
  let mA (t : ℝ) : ℝ≥0∞ := μ (A t)
  have hA_meas (t : ℝ) : MeasurableSet (A t) := measurableSet_topSliceSet hh_meas b δ N t
  have hmA_meas : Measurable mA := measurable_measure_topSliceSet hh_meas hb_meas δ N
  have hmA_ne_top (t : ℝ) : mA t ≠ ∞ := ne_top_of_le_ne_top (measure_spanningSets_lt_top μ N).ne
    (measure_mono (topSliceSet_subset h b δ N t))
  have hEN_meas : MeasurableSet EN := measurableSet_topTimeSet hh_meas hb_meas δ N
  have h1δ_pos : 0 < 1 - δ := sub_pos.2 hδ1
  have hq0 : (q : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.2 (zero_lt_one.trans hq).ne'
  have hq_pos : (0 : ℝ) < q := by exact_mod_cast zero_lt_one.trans hq
  have hp0 : (p : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.2 hpq.pos.ne'; let gN (t : ℝ) (x : X) : ℂ :=
    EN.indicator (fun τ ↦ (((b τ).toReal ^ ((q : ℝ) - 1) / (mA τ).toReal : ℝ) : ℂ)) t *
      (A t).indicator (fun y ↦ h (t, y) / (‖h (t, y)‖ : ℂ)) x
  have hgN_joint : StronglyMeasurable (Function.uncurry gN) := by
    let S_A : Set (ℝ × X) :=
      (univ ×ˢ spanningSets μ N) ∩ {p : ℝ × X | (1 - δ) * (b p.1).toReal ≤ ‖h p‖}
    have hSA_meas : MeasurableSet S_A :=
      (MeasurableSet.univ.prod (measurableSet_spanningSets μ N)).inter
        (measurableSet_le (measurable_const.mul (hb_meas.ennreal_toReal.comp measurable_fst))
          hh_meas.norm.measurable)
    let f₁ : ℝ → ℂ :=
      EN.indicator (fun τ ↦ (((b τ).toReal ^ ((q : ℝ) - 1) / (mA τ).toReal : ℝ) : ℂ))
    let f₂ : ℝ × X → ℂ := S_A.indicator (fun p ↦ h p / (‖h p‖ : ℂ))
    have heq : Function.uncurry gN = fun p ↦ f₁ p.1 * f₂ p := by
      ext ⟨t, x⟩; dsimp only [Function.uncurry, gN, f₁, f₂]; by_cases hx : x ∈ A t
      · rw [Set.indicator_of_mem hx,
          Set.indicator_of_mem (show (t, x) ∈ S_A from ⟨⟨trivial, hx.1⟩, hx.2⟩)]
      · rw [Set.indicator_of_notMem hx,
          Set.indicator_of_notMem (fun hm : (t, x) ∈ S_A ↦ hx ⟨hm.1.2, hm.2⟩)]
    rw [heq]; have hf₂_meas : StronglyMeasurable f₂ := ((hh_meas.measurable.div
      (Complex.continuous_ofReal.measurable.comp
        hh_meas.norm.measurable)).stronglyMeasurable).indicator hSA_meas
    exact ((Complex.continuous_ofReal.measurable.comp ((hb_meas.ennreal_toReal.pow_const _).div
      hmA_meas.ennreal_toReal)).stronglyMeasurable.indicator hEN_meas).comp_measurable
      measurable_fst |>.mul hf₂_meas
  have hdiv_norm {t : ℝ} {x : X} (ht : t ∈ EN) (hx : x ∈ A t) :
      ‖h (t, x) / (‖h (t, x)‖ : ℂ)‖ = 1 := by
    have hh_pos : 0 < ‖h (t, x)‖ :=
      lt_of_lt_of_le (mul_pos h1δ_pos (lt_of_lt_of_le (inv_pos.2 (by positivity)) ht.2.1)) hx.2
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _), div_self hh_pos.ne']
  let Mg : ℝ := (K : ℝ) ^ ((q : ℝ) - 1) * ((N : ℝ) + 1)
  have hMg_nonneg : 0 ≤ Mg := by positivity
  have hgN_pt_le (t : ℝ) (x : X) : ‖gN t x‖ ≤ Mg := by
    by_cases ht : t ∈ EN
    · by_cases hx : x ∈ A t
      · have hc_nonneg : 0 ≤ (b t).toReal ^ ((q : ℝ) - 1) / (mA t).toReal :=
          div_nonneg (Real.rpow_nonneg ENNReal.toReal_nonneg _) ENNReal.toReal_nonneg
        have hpow_le : (b t).toReal ^ ((q : ℝ) - 1) ≤ (K : ℝ) ^ ((q : ℝ) - 1) :=
          Real.rpow_le_rpow ENNReal.toReal_nonneg (hb_real_le t)
            (sub_nonneg.2 (by exact_mod_cast hq.le))
        calc ‖gN t x‖ = ‖(((b t).toReal ^ ((q : ℝ) - 1) / (mA t).toReal : ℝ) : ℂ)‖ *
              ‖h (t, x) / (‖h (t, x)‖ : ℂ)‖ := by
              simp only [gN, Set.indicator_of_mem ht, Set.indicator_of_mem hx, norm_mul]
          _ = (b t).toReal ^ ((q : ℝ) - 1) * ((mA t).toReal)⁻¹ := by
              rw [Complex.norm_real, Real.norm_of_nonneg hc_nonneg, hdiv_norm ht hx, mul_one,
                div_eq_mul_inv]
          _ ≤ Mg := mul_le_mul hpow_le (inv_le_of_inv_le₀ (by positivity) ht.2.2)
                (inv_nonneg.2 ENNReal.toReal_nonneg) (by positivity)
      · simp [gN, ht, hx, hMg_nonneg]
    · simp [gN, ht, hMg_nonneg]
  have hgN_supp_x (t : ℝ) (x : X) (hx : x ∉ spanningSets μ N) : gN t x = 0 := by
    simp [gN, show x ∉ A t from fun hm ↦ hx hm.1]
  have hgN_mem2 (t : ℝ) : MemLp (gN t) 2 μ :=
    (memLp_top_of_bound (hgN_joint.comp_measurable measurable_prodMk_left).aestronglyMeasurable
      Mg (ae_of_all _ (hgN_pt_le t))).mono_exponent_of_measure_support_ne_top (hgN_supp_x t)
      (measure_spanningSets_lt_top μ N).ne le_top
  let G (t : ℝ) : Lp ℂ 2 μ := (hgN_mem2 t).toLp (gN t)
  have hG_supp (t : ℝ) (ht : t ∉ Icc (-(N : ℝ)) N) : G t = 0 := by
    apply Lp.ext; filter_upwards [(hgN_mem2 t).coeFn_toLp, Lp.coeFn_zero ℂ 2 μ] with x h1 h2
    rw [h1, h2, show gN t x = 0 by simp [gN, show t ∉ EN from fun hm ↦ ht hm.1]]; rfl
  let MG : ℝ := Mg * (μ (spanningSets μ N)).toReal ^ (2⁻¹ : ℝ)
  have hG_norm (t : ℝ) : ‖G t‖ ≤ MG := by
    rw [Lp.norm_toLp]; have hpt : ∀ x, ‖gN t x‖ₑ ≤
        (spanningSets μ N).indicator (fun _ ↦ ENNReal.ofReal Mg) x := fun x ↦ by
      by_cases hx : x ∈ spanningSets μ N
      · rw [Set.indicator_of_mem hx, ← ofReal_norm]
        exact ENNReal.ofReal_le_ofReal (hgN_pt_le t x)
      · rw [hgN_supp_x t x hx, eNorm_zero, Set.indicator_of_notMem hx]
    have hle : eLpNorm (gN t) 2 μ ≤
        ENNReal.ofReal Mg * μ (spanningSets μ N) ^ (1 / (2 : ℝ≥0∞).toReal) := (eLpNorm_mono_eNorm
      (hgN_joint.comp_measurable measurable_prodMk_left).aestronglyMeasurable hpt).trans_eq
      (by rw [eLpNorm_indicator_const (c := ENNReal.ofReal Mg)
        (measurableSet_spanningSets μ N).nullMeasurableSet two_ne_zero
        ENNReal.ofNat_ne_top, eNorm_eq_self])
    have hreal := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.rpow_ne_top_of_nonneg (by positivity) (measure_spanningSets_lt_top μ N).ne)) hle
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hMg_nonneg, ← ENNReal.toReal_rpow,
      ENNReal.toReal_ofNat, one_div] at hreal
  have hG_meas : AEStronglyMeasurable G volume := by
    refine aestronglyMeasurable_slice_toLp (T := (N : ℝ)) (K := spanningSets μ N)
      (measurableSet_spanningSets μ N) (measure_spanningSets_lt_top μ N).ne hgN_joint
      (fun p ↦ hgN_pt_le p.1 p.2) (fun p hp ↦ ?_) hgN_mem2
    rcases p with ⟨t, x⟩; change gN t x = 0; by_cases ht : t ∈ Icc (-(N : ℝ)) N
    · exact hgN_supp_x t x (fun hx ↦ hp ⟨ht, hx⟩)
    · simp [gN, show t ∉ EN from fun hm ↦ ht hm.1]
  have hG_dual_slice (t : ℝ) :
      eLpNorm (G t) 1 μ = EN.indicator (fun τ ↦ b τ ^ ((q : ℝ) - 1)) t := by
    have hmeas_t : AEStronglyMeasurable (gN t) μ :=
      (hgN_joint.comp_measurable measurable_prodMk_left).aestronglyMeasurable
    rw [eLpNorm_congr_ae (hgN_mem2 t).coeFn_toLp, eLpNorm_one_eq_lintegral_eNorm hmeas_t]
    by_cases htE : t ∈ EN
    · rw [Set.indicator_of_mem htE]
      have hbt_pos : 0 < (b t).toReal := lt_of_lt_of_le (inv_pos.2 (by positivity)) htE.2.1
      have hmAt_pos : 0 < (mA t).toReal := lt_of_lt_of_le (inv_pos.2 (by positivity)) htE.2.2
      let c : ℝ := (b t).toReal ^ ((q : ℝ) - 1) / (mA t).toReal
      have hc_nonneg : 0 ≤ c := by positivity
      have hpt_enorm : (fun x ↦ ‖gN t x‖ₑ) = (A t).indicator (fun _ ↦ ENNReal.ofReal c) := by
        funext x; by_cases hx : x ∈ A t
        · rw [Set.indicator_of_mem hx, ← ofReal_norm]
          simp only [gN, Set.indicator_of_mem htE, Set.indicator_of_mem hx, norm_mul,
            Complex.norm_real, hdiv_norm htE hx, mul_one]
          exact congrArg ENNReal.ofReal (Real.norm_of_nonneg hc_nonneg)
        · simp [gN, htE, hx]
      rw [hpt_enorm, lintegral_indicator (hA_meas t), setLIntegral_const]
      change ENNReal.ofReal c * mA t = b t ^ ((q : ℝ) - 1)
      rw [← ENNReal.ofReal_toReal (hmA_ne_top t), ← ENNReal.ofReal_mul hc_nonneg,
        show c * (mA t).toReal = (b t).toReal ^ ((q : ℝ) - 1) by
          dsimp only [c]; field_simp [hmAt_pos.ne'],
        ← ENNReal.ofReal_rpow_of_pos hbt_pos, ENNReal.ofReal_toReal (hb_ne_top t)]
    · rw [Set.indicator_of_notMem htE,
        show (fun x ↦ ‖gN t x‖ₑ) = fun _ ↦ 0 from funext fun x ↦ by simp [gN, htE],
        lintegral_zero]
  have hG_dual : eLpNorm (fun t ↦ eLpNorm (G t) 1 μ) p volume =
      eLpNorm (EN.indicator b) q volume ^ ((q : ℝ) - 1) := by
    rw [show (fun t ↦ eLpNorm (G t) 1 μ) = EN.indicator (fun τ ↦ b τ ^ ((q : ℝ) - 1)) from
        funext hG_dual_slice,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 ENNReal.coe_ne_top
        ((hb_meas.pow_const _).indicator hEN_meas).aestronglyMeasurable,
      ENNReal.coe_toReal, eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 ENNReal.coe_ne_top
        (hb_meas.indicator hEN_meas).aestronglyMeasurable, ENNReal.coe_toReal]
    simp only [eNorm_eq_self]
    have hpq_inv : (1 : ℝ) / (p : ℝ) = 1 / (q : ℝ) * ((q : ℝ) - 1) := by
      have := hpq.coe.inv_add_inv_eq_one; field_simp at this ⊢; linarith
    have hint_eq : ∫⁻ t, EN.indicator (fun τ ↦ b τ ^ ((q : ℝ) - 1)) t ^ (p : ℝ) =
        ∫⁻ t, EN.indicator b t ^ (q : ℝ) := lintegral_congr fun t ↦ by
      by_cases htE : t ∈ EN
      · rw [Set.indicator_of_mem htE, Set.indicator_of_mem htE, ← ENNReal.rpow_mul,
          hpq.coe.symm.sub_one_mul_conj]
      · rw [Set.indicator_of_notMem htE, Set.indicator_of_notMem htE,
          ENNReal.zero_rpow_of_pos (by exact_mod_cast hpq.pos), ENNReal.zero_rpow_of_pos hq_pos]
    rw [hint_eq, ← ENNReal.rpow_mul, hpq_inv]
  refine ⟨G, MG, hG_meas, hG_norm, hG_supp, hG_dual, ?_⟩; filter_upwards [hh_ae] with t ht
  by_cases htE : t ∈ EN
  · rw [Set.indicator_of_mem htE]
    have hbt_pos : 0 < (b t).toReal := lt_of_lt_of_le (inv_pos.2 (by positivity)) htE.2.1
    have hmAt_pos : 0 < (mA t).toReal := lt_of_lt_of_le (inv_pos.2 (by positivity)) htE.2.2
    have hG_ae_t : (G t : X → ℂ) =ᵐ[μ] fun x ↦
        (((b t).toReal ^ ((q : ℝ) - 1) / (mA t).toReal : ℝ) : ℂ) *
          (A t).indicator (fun y ↦ h (t, y) / (‖h (t, y)‖ : ℂ)) x := by
      filter_upwards [(hgN_mem2 t).coeFn_toLp] with x hgx; rw [hgx]; simp [gN, htE]
    exact mixed_top_inner_slice_lower ht hbt_pos h1δ_pos (hA_meas t) hmAt_pos
      (hmA_ne_top t) (fun _ hx ↦ hx.2) hG_ae_t
  · rw [Set.indicator_of_notMem htE]; have hG0 : G t = 0 := by
      apply Lp.ext; filter_upwards [(hgN_mem2 t).coeFn_toLp, Lp.coeFn_zero ℂ 2 μ] with x h1 h2
      rw [h1, h2, show gN t x = 0 by simp [gN, htE]]; rfl
    rw [hG0, inner_zero_right]; exact ⟨⟨0, rfl⟩, by simp⟩

include hq hpq hu hbound hC hh_meas hh_ae in private theorem eLpNorm_indicator_mixed_top_le
    {K : ℕ} {b : ℝ → ℝ≥0∞} (hb_meas : Measurable b) (hb_le_K : ∀ t, b t ≤ (K : ℝ≥0∞))
    (hb_ne_top : ∀ t, b t ≠ ∞) (hb_real_le : ∀ t, (b t).toReal ≤ (K : ℝ))
    {δ : ℝ} (hδ1 : δ < 1) (N : ℕ) :
    eLpNorm ((topTimeSet μ h b δ N).indicator b) q volume ≤ (ENNReal.ofReal (1 - δ))⁻¹ * C := by
  let EN := topTimeSet μ h b δ N
  have hEN_meas : MeasurableSet EN := measurableSet_topTimeSet hh_meas hb_meas δ N
  have h1δ_pos : 0 < 1 - δ := sub_pos.2 hδ1
  have h1δ_ne0 : ENNReal.ofReal (1 - δ) ≠ 0 := (ENNReal.ofReal_pos.2 h1δ_pos).ne'
  have hq0 : (q : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.2 (zero_lt_one.trans hq).ne'
  have hq_pos : (0 : ℝ) < q := by exact_mod_cast zero_lt_one.trans hq
  obtain ⟨G, MG, hG_meas, hG_norm, hG_supp, hG_dual, hinner_slice⟩ :=
    exists_mixed_top_test_family hq hpq hh_meas hh_ae hb_meas hb_ne_top hb_real_le hδ1 N
  set XN := eLpNorm (EN.indicator b) q volume with hXN_def; have hXN_ne_top : XN ≠ ∞ := by
    have hpt : ∀ t, ‖EN.indicator b t‖ₑ ≤ (Icc (-(N : ℝ)) N).indicator (fun _ ↦ (K : ℝ≥0∞)) t :=
      fun t ↦ by
        simp only [eNorm_eq_self]; by_cases htE : t ∈ EN
        · rw [Set.indicator_of_mem htE, Set.indicator_of_mem htE.1]; exact hb_le_K t
        · rw [Set.indicator_of_notMem htE]; exact zero_le
    have hbd : XN ≤ (K : ℝ≥0∞) * volume (Icc (-(N : ℝ)) N) ^ (1 / (q : ℝ)) :=
      (eLpNorm_mono_eNorm (hb_meas.indicator hEN_meas).aestronglyMeasurable hpt).trans_eq
        (by rw [eLpNorm_indicator_const (c := (K : ℝ≥0∞)) measurableSet_Icc.nullMeasurableSet
          hq0 ENNReal.coe_ne_top, eNorm_eq_self, ENNReal.coe_toReal])
    refine ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.natCast_ne_top K)
      (ENNReal.rpow_ne_top_of_nonneg (by positivity)
        (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top))) hbd
  have hinner_int : Integrable (fun t ↦ ⟪u t, G t⟫_ℂ) volume := by
    have hdom : Integrable ((Icc (-(N : ℝ)) N).indicator (fun _ ↦ max B 0 * MG)) volume :=
      (integrable_indicator_iff measurableSet_Icc).2
        (integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top) eNorm_ne_top)
    refine hdom.mono' (hu.inner hG_meas) ?_; filter_upwards [hbound] with t htB
    by_cases ht : t ∈ Icc (-(N : ℝ)) N
    · rw [Set.indicator_of_mem ht]
      exact (norm_inner_le_norm _ _).trans (mul_le_mul (htB.trans (le_max_left B 0))
        (hG_norm t) (norm_nonneg _) (le_max_right B 0))
    · rw [Set.indicator_of_notMem ht, hG_supp t ht, inner_zero_right, norm_zero]
  have hXN_lower : ENNReal.ofReal (1 - δ) * XN ^ (q : ℝ) ≤ ‖∫ t, ⟪u t, G t⟫_ℂ‖ₑ := by
    let φ (t : ℝ) : ℝ := (⟪u t, G t⟫_ℂ).re
    have hint_eq : ∫ t, ⟪u t, G t⟫_ℂ = ((∫ t, φ t : ℝ) : ℂ) := by
      have hae : (fun t ↦ ⟪u t, G t⟫_ℂ) =ᵐ[volume] fun t ↦ ((φ t : ℝ) : ℂ) :=
        hinner_slice.mono fun t ht ↦ by rcases ht.1 with ⟨r, hr⟩; simp [φ, hr]
      rw [integral_congr_ae hae, integral_complex_ofReal]
    let ψ (t : ℝ) : ℝ := EN.indicator (fun τ ↦ (b τ).toReal ^ (q : ℝ)) t
    have hψ_nonneg (t : ℝ) : 0 ≤ ψ t := by
      by_cases ht : t ∈ EN <;> simp [ψ, ht, Real.rpow_nonneg ENNReal.toReal_nonneg]
    have hψ_int : Integrable ψ volume := by
      have hdom : Integrable ((Icc (-(N : ℝ)) N).indicator (fun _ ↦ (K : ℝ) ^ (q : ℝ))) volume :=
        (integrable_indicator_iff measurableSet_Icc).2
          (integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top) eNorm_ne_top)
      refine hdom.mono' (((hb_meas.ennreal_toReal.pow_const _).indicator
        hEN_meas).aestronglyMeasurable) (ae_of_all _ fun t ↦ ?_)
      by_cases htE : t ∈ EN
      · rw [Set.indicator_of_mem htE.1, Real.norm_of_nonneg (hψ_nonneg t)]
        simp only [ψ, Set.indicator_of_mem htE]
        exact Real.rpow_le_rpow ENNReal.toReal_nonneg (hb_real_le t) hq_pos.le
      · simp only [ψ, Set.indicator_of_notMem htE, norm_zero]
        exact indicator_nonneg (fun _ _ ↦ by positivity) t
    have hmono_int : (1 - δ) * ∫ t, ψ t ≤ ∫ t, φ t := by
      rw [← integral_const_mul]
      refine integral_mono_ae (hψ_int.const_mul _) (Complex.reCLM.integrable_comp hinner_int) ?_
      filter_upwards [hinner_slice] with t ht
      rw [show (1 - δ) * ψ t = EN.indicator (fun τ ↦ (1 - δ) * (b τ).toReal ^ (q : ℝ)) t from by
        by_cases htE : t ∈ EN <;> simp [ψ, htE]]
      exact ht.2
    have hψ_rpow : ENNReal.ofReal (∫ t, ψ t) = XN ^ (q : ℝ) := by
      rw [ofReal_integral_eq_lintegral_ofReal hψ_int (ae_of_all _ hψ_nonneg), hXN_def,
        ← ENNReal.coe_toReal (r := q), eLpNorm_rpow_eq_lintegral hq0 ENNReal.coe_ne_top
          (hb_meas.indicator hEN_meas).aemeasurable, ENNReal.coe_toReal]
      refine lintegral_congr fun t ↦ ?_; by_cases htE : t ∈ EN
      · simp only [ψ, Set.indicator_of_mem htE]
        rw [← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hq_pos.le,
          ENNReal.ofReal_toReal (hb_ne_top t)]
      · simp [ψ, htE, ENNReal.zero_rpow_of_pos hq_pos]
    calc ENNReal.ofReal (1 - δ) * XN ^ (q : ℝ)
        = ENNReal.ofReal ((1 - δ) * ∫ t, ψ t) := by rw [ENNReal.ofReal_mul h1δ_pos.le, hψ_rpow]
      _ ≤ ENNReal.ofReal (∫ t, φ t) := ENNReal.ofReal_le_ofReal hmono_int
      _ ≤ ENNReal.ofReal |∫ t, φ t| := ENNReal.ofReal_le_ofReal (le_abs_self _)
      _ = ‖∫ t, ⟪u t, G t⟫_ℂ‖ₑ := by
          rw [hint_eq, ← ofReal_norm, Complex.norm_real, Real.norm_eq_abs]
  have hXN_main : ENNReal.ofReal (1 - δ) * XN ^ (q : ℝ) ≤ C * XN ^ ((q : ℝ) - 1) :=
    hXN_lower.trans ((hC G MG N hG_meas hG_norm hG_supp).trans_eq (by rw [hG_dual]))
  refine ENNReal.le_of_rpow_le_mul_rpow_sub_one (r := (q : ℝ)) hXN_ne_top ?_
  calc XN ^ (q : ℝ) = (ENNReal.ofReal (1 - δ))⁻¹ * (ENNReal.ofReal (1 - δ) * XN ^ (q : ℝ)) := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel h1δ_ne0 ENNReal.ofReal_ne_top, one_mul]
    _ ≤ (ENNReal.ofReal (1 - δ))⁻¹ * (C * XN ^ ((q : ℝ) - 1)) := mul_le_mul_right hXN_main _
    _ = ((ENNReal.ofReal (1 - δ))⁻¹ * C) * XN ^ ((q : ℝ) - 1) := by rw [mul_assoc]

include hq hpq hu hbound hC hh_meas hh_ae in private theorem eLpNorm_trunc_mixed_top_le
    (a : ℝ → ℝ≥0∞) (ha_def : ∀ t, a t = eLpNorm (fun x ↦ h (t, x)) ∞ μ) (ha_meas : Measurable a)
    (K : ℕ) : eLpNorm (fun t ↦ min (a t) (K : ℝ≥0∞)) q volume ≤ C := by
  let b (t : ℝ) : ℝ≥0∞ := min (a t) (K : ℝ≥0∞)
  have hb_meas : Measurable b := ha_meas.min measurable_const
  have hb_le_K (t : ℝ) : b t ≤ (K : ℝ≥0∞) := min_le_right _ _
  have hb_ne_top (t : ℝ) : b t ≠ ∞ := ne_top_of_le_ne_top (ENNReal.natCast_ne_top K) (hb_le_K t)
  have hb_real_le (t : ℝ) : (b t).toReal ≤ (K : ℝ) := by
    simpa only [ENNReal.toReal_natCast] using
      ENNReal.toReal_mono (ENNReal.natCast_ne_top K) (hb_le_K t)
  have hstep_delta (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
      ENNReal.ofReal (1 - δ) * eLpNorm b q volume ≤ C := by
    have h1δ_pos : 0 < 1 - δ := sub_pos.2 hδ1
    have h1δ_ne0 : ENNReal.ofReal (1 - δ) ≠ 0 := (ENNReal.ofReal_pos.2 h1δ_pos).ne'
    have hN_div (N : ℕ) : eLpNorm ((topTimeSet μ h b δ N).indicator b) q volume ≤
        (ENNReal.ofReal (1 - δ))⁻¹ * C := eLpNorm_indicator_mixed_top_le hq hpq hu hbound hC
      hh_meas hh_ae hb_meas hb_le_K hb_ne_top hb_real_le hδ1 N
    have hb_tend : ∀ t : ℝ,
        Tendsto (fun N : ℕ ↦ (topTimeSet μ h b δ N).indicator b t) atTop (𝓝 (b t)) := by
      intro t; rcases eq_or_ne (b t) 0 with hb0 | hb_pos
      · have h0 : ∀ N : ℕ, (topTimeSet μ h b δ N).indicator b t = 0 := fun N ↦ by
          by_cases ht : t ∈ topTimeSet μ h b δ N <;> simp [ht, hb0]
        simp [h0, hb0]
      have hbt_pos : 0 < (b t).toReal := ENNReal.toReal_pos hb_pos (hb_ne_top t)
      let c : ℝ≥0∞ := ENNReal.ofReal ((1 - δ) * (b t).toReal)
      have hc_lt : c < a t := calc c < ENNReal.ofReal (b t).toReal :=
            (ENNReal.ofReal_lt_ofReal_iff hbt_pos).2 (by nlinarith)
        _ = b t := ENNReal.ofReal_toReal (hb_ne_top t)
        _ ≤ a t := min_le_left _ _
      let S : Set X := {x | c < ‖h (t, x)‖ₑ}; have hS_ne_zero : μ S ≠ 0 := fun h0 ↦ by
        have hae : ∀ᵐ x ∂μ, ‖h (t, x)‖ₑ ≤ c :=
          (measure_eq_zero_iff_ae_notMem.1 h0).mono fun x hx ↦ not_lt.1 hx
        have hm : AEStronglyMeasurable (fun x ↦ h (t, x)) μ :=
          (hh_meas.comp_measurable measurable_prodMk_left).aestronglyMeasurable
        have hle : a t ≤ c := by
          rw [ha_def t, eLpNorm_exponent_top hm]; exact eLpNormEssSup_le_of_ae_eNorm_bound hae
        exact hc_lt.not_ge hle
      have hex_N0 : ∃ N₀ : ℕ, μ (spanningSets μ N₀ ∩ S) ≠ 0 := by
        by_contra! hall; have hcov : S ⊆ ⋃ N : ℕ, spanningSets μ N ∩ S := fun x hx ↦ by
          obtain ⟨N, hN⟩ := (eventually_mem_spanningSets μ x).exists
          exact mem_iUnion.2 ⟨N, hN, hx⟩
        exact hS_ne_zero (measure_mono_null hcov (measure_iUnion_null hall))
      obtain ⟨N₀, hN₀⟩ := hex_N0
      have hη_pos : 0 < (μ (spanningSets μ N₀ ∩ S)).toReal := ENNReal.toReal_pos hN₀
        (ne_top_of_le_ne_top (measure_spanningSets_lt_top μ N₀).ne
          (measure_mono inter_subset_left))
      have hev_Icc : ∀ᶠ N : ℕ in atTop, t ∈ Icc (-(N : ℝ)) N :=
        let ⟨N₁, hN₁⟩ := exists_nat_ge |t|
        (eventually_ge_atTop N₁).mono fun _ hN ↦ abs_le.1 (hN₁.trans (Nat.cast_le.2 hN))
      have htend_inv : Tendsto (fun N : ℕ ↦ ((N : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hev_Icc, (htend_inv.eventually (Iio_mem_nhds hbt_pos)).mono fun _ h ↦ h.le,
        (htend_inv.eventually (Iio_mem_nhds hη_pos)).mono fun _ h ↦ h.le,
        eventually_ge_atTop N₀] with N h1 h2 h3 hN
      have hsub : spanningSets μ N₀ ∩ S ⊆ topSliceSet μ h b δ N t := fun x hx ↦ by
        refine ⟨monotone_spanningSets μ hN hx.1, ?_⟩
        have hle : c ≤ ‖h (t, x)‖ₑ := hx.2.le; rw [← ofReal_norm] at hle
        exact (ENNReal.ofReal_le_ofReal_iff (norm_nonneg _)).1 hle
      have hmA_ne_top : μ (topSliceSet μ h b δ N t) ≠ ∞ := ne_top_of_le_ne_top
        (measure_spanningSets_lt_top μ N).ne (measure_mono (topSliceSet_subset h b δ N t))
      exact (Set.indicator_of_mem (show t ∈ topTimeSet μ h b δ N from
        ⟨h1, h2, h3.trans (ENNReal.toReal_mono hmA_ne_top (measure_mono hsub))⟩) b).symm
    have hle_div : eLpNorm b q volume ≤ (ENNReal.ofReal (1 - δ))⁻¹ * C :=
      eLpNorm_ennreal_le_of_ae_tendsto
        (fun N ↦ (hb_meas.indicator (measurableSet_topTimeSet hh_meas hb_meas δ N)).aemeasurable)
        (ae_of_all _ hb_tend) (Frequently.of_forall hN_div)
    calc ENNReal.ofReal (1 - δ) * eLpNorm b q volume
        ≤ ENNReal.ofReal (1 - δ) * ((ENNReal.ofReal (1 - δ))⁻¹ * C) := mul_le_mul_right hle_div _
      _ = C := by rw [← mul_assoc, ENNReal.mul_inv_cancel h1δ_ne0 ENNReal.ofReal_ne_top, one_mul]
  have htend_1 : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (1 - ((n : ℝ) + 2)⁻¹)) atTop (𝓝 1) := by
    have h0 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 2)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have h1 : Tendsto (fun n : ℕ ↦ 1 - ((n : ℝ) + 2)⁻¹) atTop (𝓝 1) := by
      simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub h0
    simpa only [Function.comp_def, ENNReal.ofReal_one] using
      (ENNReal.continuous_ofReal.tendsto 1).comp h1
  have hmul_tend :=
    ENNReal.Tendsto.mul_const htend_1 (Or.inl one_ne_zero) (b := eLpNorm b q volume)
  rw [one_mul] at hmul_tend
  exact le_of_tendsto hmul_tend (Eventually.of_forall fun n ↦ hstep_delta _
    (inv_pos.2 (by positivity))
    (inv_lt_one_of_one_lt₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])))

end DualityStep

/-- **Mixed-norm duality at the spatial `L^∞` endpoint (`1 < q < ∞`, `r = ∞`).** Let
`u : ℝ → L²(X, μ)` be almost everywhere strongly measurable with uniformly bounded `L²` norm on a
σ-finite measure space `(X, μ)`. If `u` satisfies the weak pairing bound
`‖∫ t, ⟪u t, G t⟫_ℂ‖ₑ ≤ C * ‖G‖_{L^p_t L^1_x}` for every bounded compactly-supported test family
`G : ℝ → L²(X, μ)` vanishing outside a compact time interval `[-T, T]`, then
`‖t ↦ ‖u t‖_{L^∞(μ)}‖_{L^q(ℝ)} ≤ C`. -/
theorem eLpNorm_mixed_top_le_of_forall_enorm_integral_inner_le [SigmaFinite μ]
    {p q : ℝ≥0} (hq : 1 < q) (hpq : p.HolderConjugate q)
    {u : ℝ → Lp ℂ 2 μ} (hu : AEStronglyMeasurable u volume) {B : ℝ}
    (hbound : ∀ᵐ t ∂(volume : Measure ℝ), ‖u t‖ ≤ B) {C : ℝ≥0∞}
    (hC : ∀ (G : ℝ → Lp ℂ 2 μ) (M : ℝ) (T : ℝ),
      AEStronglyMeasurable G volume → (∀ t, ‖G t‖ ≤ M) →
      (∀ t, t ∉ Icc (-T) T → G t = 0) →
      ‖∫ t, ⟪u t, G t⟫_ℂ‖ₑ ≤ C * eLpNorm (fun t ↦ eLpNorm (G t) 1 μ) p volume) :
    eLpNorm (fun t ↦ eLpNorm (u t) ∞ μ) q volume ≤ C := by
  rcases eq_or_ne C ∞ with rfl | _; · exact le_top
  obtain ⟨h, hh_meas, hh_ae⟩ := exists_stronglyMeasurable_prod_ae_eq hu hbound
  let a (t : ℝ) : ℝ≥0∞ := eLpNorm (fun x ↦ h (t, x)) ∞ μ; have ha_meas : Measurable a := by
    rw [show a = fun t ↦ eLpNorm (fun x ↦ ‖h (t, x)‖ₑ) ∞ μ from funext fun t ↦ (eLpNorm_eNorm _
      (hh_meas.comp_measurable measurable_prodMk_left).aestronglyMeasurable).symm]
    exact hh_meas.measurable.eNorm.eLpNorm_prod_right
  have ha_ae : (fun t ↦ eLpNorm (u t) ∞ μ) =ᵐ[volume] a :=
    hh_ae.mono fun t ht ↦ (eLpNorm_congr_ae ht).symm
  have hstep_K (K : ℕ) : eLpNorm (fun t ↦ min (a t) (K : ℝ≥0∞)) q volume ≤ C :=
    eLpNorm_trunc_mixed_top_le hq hpq hu hbound hC hh_meas hh_ae a (fun _ ↦ rfl) ha_meas K
  have ha_tend : ∀ t : ℝ, Tendsto (fun K : ℕ ↦ min (a t) (K : ℝ≥0∞)) atTop (𝓝 (a t)) := fun t ↦ by
    rcases eq_or_ne (a t) ∞ with hat | hat
    · simp only [hat, min_top_left]; exact ENNReal.tendsto_nat_nhds_top
    · obtain ⟨K₀, hK₀⟩ := exists_nat_gt (a t).toReal
      refine tendsto_const_nhds.congr' ((eventually_ge_atTop K₀).mono fun K hK ↦ ?_)
      refine (min_eq_left ?_).symm; rw [← ENNReal.ofReal_toReal hat, ← ENNReal.ofReal_natCast]
      exact ENNReal.ofReal_le_ofReal (hK₀.le.trans (Nat.cast_le.2 hK))
  exact (eLpNorm_congr_ae ha_ae).le.trans (eLpNorm_ennreal_le_of_ae_tendsto
    (fun K ↦ (ha_meas.min measurable_const).aemeasurable) (ae_of_all _ ha_tend)
    (Frequently.of_forall hstep_K))

end MixedNormDualityTop

end MeasureTheory
