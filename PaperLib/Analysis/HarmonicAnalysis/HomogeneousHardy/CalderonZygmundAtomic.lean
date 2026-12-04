module

public import PaperLib.Analysis.HarmonicAnalysis.HomogeneousHardy.CalderonZygmund

/-!
# Dyadic Atomic Assembly for the Folland–Stein Decomposition of $H^p(\mathbb{H}^n)$

This module assembles the Folland–Stein atomic decomposition of $H^p(\mathbb{H}^n)$ ($0 < p \le 1$)
from the dyadic Calderón–Zygmund decompositions $f = g_{2^k} + b_{2^k}$ ($k \in \mathbb{Z}$)
constructed in `PaperLib.Analysis.HarmonicAnalysis.HomogeneousHardy.CalderonZygmund`,
following Folland and Stein (1982, Theorem 3.30, pp. 104–114):

1. Dyadic layer-cake bound $\sum_{k \in \mathbb{Z}} 2^{kp} V(\Omega_{2^k}) \le
   \frac{2^p}{2^p - 1} \|f\|_{H^p}^p$.
2. Construction of the unnormalized atomic pieces
   $A_{k, i} = (g_{k+1} - P_i^k)\eta_i^k + \sum_j c_{i, j}^k \eta_j^{k+1}$ supported in
   $B(x_i^k, 9 r_i^k)$, with uniform $L^\infty$ bound $|A_{k, i}| \le C_A 2^k$, vanishing moments
   up to homogeneous degree $s$, and telescoping identity $\sum_i A_{k, i} = g_{k+1} - g_k$ a.e.
3. Normalization into $(p, \infty, s)$-atoms, $\ell^p$ coefficient bound, countable reindexing
   into $\mathbb{N}$, and unconditional convergence in $\mathcal{S}'(\mathbb{H}^n)$ to $f$.

## References

* G. B. Folland and E. M. Stein, *Hardy Spaces on Homogeneous Groups*, Mathematical Notes,
  Vol. 28, Princeton University Press, Princeton, NJ, 1982, Chapter 3, Theorem 3.30, pp. 104–114.
  ISBN: 978-0-691-08295-0; DOI: `10.1515/9780691222455`.

## Tags

Heisenberg group, Hardy space, atomic decomposition, Folland–Stein theorem, dyadic telescoping
-/

public noncomputable section

open Complex CRHeisenberg Filter Function MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Pointwise SchwartzMap

namespace PaperLib.CRHeisenberg

/-! ### 1. Elementary Helpers: Measurability, Layer Cake, and Telescoping -/

section Helpers

private lemma aestronglyMeasurable_tsum_of_continuous {n : ℕ} {ι : Type*} [Countable ι]
    {g : ι → CRHeisenberg n → ℂ} (hg : ∀ j, Continuous (g j))
    (hfin : ∀ x, {j : ι | g j x ≠ 0}.Finite) :
    AEStronglyMeasurable (fun x ↦ ∑' j : ι, g j x)
      (HomogeneousGroup.haarMeasure (CRHeisenberg n)) := by
  obtain ⟨e, he⟩ := Countable.exists_injective_nat ι
  let h : ℕ → CRHeisenberg n → ℂ := Function.extend e g (fun _ _ ↦ 0)
  have hh_cont : ∀ m : ℕ, Continuous (h m) := fun m ↦ by
    by_cases hm : ∃ j : ι, e j = m
    · obtain ⟨j, rfl⟩ := hm
      have heq : h (e j) = g j := he.extend_apply g (fun _ _ ↦ 0) j
      rw [heq]; exact hg j
    · have heq : h m = fun _ ↦ 0 := Function.extend_apply' g (fun _ _ ↦ 0) m hm
      rw [heq]; exact continuous_const
  have hlim : ∀ x : CRHeisenberg n,
      Tendsto (fun M : ℕ ↦ ∑ m ∈ Finset.range M, h m x) atTop (𝓝 (∑' j : ι, g j x)) := by
    intro x
    let S : Finset ι := (hfin x).toFinset
    let T : Finset ℕ := S.image e
    let M₀ : ℕ := T.sup id + 1
    have hevt : ∀ᶠ M : ℕ in atTop, ∑ m ∈ Finset.range M, h m x = ∑' j : ι, g j x := by
      filter_upwards [Filter.eventually_ge_atTop M₀] with M hM
      have hT_sub : T ⊆ Finset.range M := fun m hm ↦ by
        rw [Finset.mem_range]
        have hle : m ≤ T.sup id := Finset.le_sup (f := id) hm
        omega
      have hzero_out : ∀ m ∈ Finset.range M, m ∉ T → h m x = 0 := fun m _ hmT ↦ by
        by_cases hm : ∃ j : ι, e j = m
        · obtain ⟨j, rfl⟩ := hm
          have heq : h (e j) = g j := he.extend_apply g (fun _ _ ↦ 0) j
          rw [heq]
          by_contra hne
          exact hmT (Finset.mem_image.mpr ⟨j, (hfin x).mem_toFinset.mpr hne, rfl⟩)
        · have heq : h m = fun _ ↦ 0 := Function.extend_apply' g (fun _ _ ↦ 0) m hm
          rw [heq]
      rw [← Finset.sum_subset hT_sub hzero_out, Finset.sum_image (fun a _ b _ hab ↦ he hab)]
      have hsum_eq : ∑ j ∈ S, h (e j) x = ∑ j ∈ S, g j x :=
        Finset.sum_congr rfl fun j _ ↦ by
          dsimp only [h]; rw [he.extend_apply g (fun _ _ ↦ 0) j]
      rw [hsum_eq]
      exact (tsum_eq_sum fun j hj ↦ by
        by_contra hne; exact hj ((hfin x).mem_toFinset.mpr hne)).symm
    exact tendsto_const_nhds.congr' (hevt.mono fun _ h ↦ h.symm)
  exact aestronglyMeasurable_of_tendsto_ae atTop
    (fun M ↦ (continuous_finsetSum (Finset.range M) fun m _ ↦ hh_cont m).aestronglyMeasurable)
    (.of_forall hlim)

private lemma dyadic_layerCake_pointwise {p : ℝ} (hp0 : 0 < p) (y : ℝ≥0∞) :
    ∑' k : ℤ, (if ENNReal.ofReal ((2 : ℝ) ^ k) < y
        then ENNReal.ofReal (((2 : ℝ) ^ k) ^ p) else 0) ≤
      ENNReal.ofReal ((2 : ℝ) ^ p / ((2 : ℝ) ^ p - 1)) * y ^ p := by
  have h2p_gt1 : (1 : ℝ) < (2 : ℝ) ^ p := Real.one_lt_rpow one_lt_two hp0
  have h2p_pos : 0 < (2 : ℝ) ^ p / ((2 : ℝ) ^ p - 1) :=
    div_pos (by positivity) (sub_pos.mpr h2p_gt1)
  rcases eq_or_ne y 0 with rfl | hy0
  · simp
  rcases eq_or_ne y ⊤ with rfl | hytop
  · rw [ENNReal.top_rpow_of_pos hp0,
      ENNReal.mul_top (ENNReal.ofReal_pos.mpr h2p_pos).ne']
    exact le_top
  let r : ℝ := y.toReal
  have hr_pos : 0 < r := ENNReal.toReal_pos hy0 hytop
  have hy_eq : y = ENNReal.ofReal r := (ENNReal.ofReal_toReal hytop).symm
  rw [hy_eq, ENNReal.ofReal_rpow_of_pos hr_pos, ← ENNReal.ofReal_mul h2p_pos.le]
  let M : ℤ := Int.floor (Real.log r / Real.log 2)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have h2M_le : (2 : ℝ) ^ M ≤ r := by
    have hfl : (M : ℝ) ≤ Real.log r / Real.log 2 := Int.floor_le _
    have hmul : (M : ℝ) * Real.log 2 ≤ Real.log r := (le_div_iff₀ hlog2_pos).mp hfl
    have hexp : Real.exp ((M : ℝ) * Real.log 2) ≤ Real.exp (Real.log r) :=
      Real.exp_le_exp.mpr hmul
    rw [Real.exp_log hr_pos] at hexp
    have hpow_eq : (2 : ℝ) ^ M = Real.exp ((M : ℝ) * Real.log 2) := by
      rw [← Real.rpow_intCast (2 : ℝ) M, Real.rpow_def_of_pos two_pos, mul_comm]
    rwa [hpow_eq]
  have hr_lt_2M1 : r < (2 : ℝ) ^ (M + 1) := by
    have hfl : Real.log r / Real.log 2 < (M : ℝ) + 1 := Int.lt_floor_add_one _
    have hmul : Real.log r < ((M : ℝ) + 1) * Real.log 2 := (div_lt_iff₀ hlog2_pos).mp hfl
    have hexp : Real.exp (Real.log r) < Real.exp (((M : ℝ) + 1) * Real.log 2) :=
      Real.exp_lt_exp.mpr hmul
    rw [Real.exp_log hr_pos] at hexp
    have hpow_eq : (2 : ℝ) ^ (M + 1) = Real.exp (((M : ℝ) + 1) * Real.log 2) := by
      rw [← Real.rpow_intCast (2 : ℝ) (M + 1), Real.rpow_def_of_pos two_pos, mul_comm]
      push_cast; rfl
    rwa [hpow_eq]
  have hk_le_M : ∀ k : ℤ, ENNReal.ofReal ((2 : ℝ) ^ k) < ENNReal.ofReal r → k ≤ M := by
    intro k hk
    have hk_real : (2 : ℝ) ^ k < r := (ENNReal.ofReal_lt_ofReal_iff hr_pos).mp hk
    have hk_lt : (2 : ℝ) ^ k < (2 : ℝ) ^ (M + 1) := hk_real.trans hr_lt_2M1
    have hlt_int : k < M + 1 := by
      by_contra hge
      push Not at hge
      have hpow_ge : (2 : ℝ) ^ (M + 1) ≤ (2 : ℝ) ^ k := zpow_le_zpow_right₀ one_le_two hge
      linarith
    omega
  let q : ℝ := (2 : ℝ) ^ (-p)
  have hq_nn : 0 ≤ q := Real.rpow_nonneg two_pos.le _
  have hq_lt1 : q < 1 := by
    dsimp [q]; rw [Real.rpow_neg two_pos.le]; exact inv_lt_one_of_one_lt₀ h2p_gt1
  have hgeom_eq : (1 - q)⁻¹ = (2 : ℝ) ^ p / ((2 : ℝ) ^ p - 1) := by
    dsimp [q]; rw [Real.rpow_neg two_pos.le]
    have hne : (2 : ℝ) ^ p ≠ 0 := by positivity
    have hsub_ne : (2 : ℝ) ^ p - 1 ≠ 0 := (sub_pos.mpr h2p_gt1).ne'
    field_simp [hne, hsub_ne]
  have hsumm_nat : Summable (fun j : ℕ ↦ ((2 : ℝ) ^ M) ^ p * q ^ j) :=
    (summable_geometric_of_lt_one hq_nn hq_lt1).mul_left _
  have htsum_nat : ∑' j : ℕ, ((2 : ℝ) ^ M) ^ p * q ^ j =
      (2 : ℝ) ^ p / ((2 : ℝ) ^ p - 1) * ((2 : ℝ) ^ M) ^ p := by
    rw [tsum_mul_left, tsum_geometric_of_lt_one hq_nn hq_lt1, hgeom_eq, mul_comm]
  rw [tsum_eq_iSup_sum]
  refine iSup_le fun F ↦ ?_
  let F' : Finset ℤ := F.filter (fun k ↦ k ≤ M)
  have hF_le : ∑ k ∈ F, (if ENNReal.ofReal ((2 : ℝ) ^ k) < ENNReal.ofReal r
        then ENNReal.ofReal (((2 : ℝ) ^ k) ^ p) else 0) ≤
      ∑ k ∈ F', ENNReal.ofReal (((2 : ℝ) ^ k) ^ p) := by
    calc ∑ k ∈ F, (if ENNReal.ofReal ((2 : ℝ) ^ k) < ENNReal.ofReal r
            then ENNReal.ofReal (((2 : ℝ) ^ k) ^ p) else 0)
        = ∑ k ∈ F', (if ENNReal.ofReal ((2 : ℝ) ^ k) < ENNReal.ofReal r
            then ENNReal.ofReal (((2 : ℝ) ^ k) ^ p) else 0) := by
          symm
          refine Finset.sum_subset (Finset.filter_subset _ F) fun k hkF hkF' ↦ ?_
          have hgt : ¬ k ≤ M := fun hle ↦ hkF' (Finset.mem_filter.mpr ⟨hkF, hle⟩)
          have hnot : ¬ ENNReal.ofReal ((2 : ℝ) ^ k) < ENNReal.ofReal r :=
            fun hlt ↦ hgt (hk_le_M k hlt)
          simp [hnot]
      _ ≤ ∑ k ∈ F', ENNReal.ofReal (((2 : ℝ) ^ k) ^ p) :=
          Finset.sum_le_sum fun k _ ↦ by split_ifs <;> simp
  refine hF_le.trans ?_
  rw [← ENNReal.ofReal_sum_of_nonneg (fun k _ ↦ by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  let e : ℤ → ℕ := fun k ↦ (M - k).toNat
  have he_inj : Set.InjOn e (F' : Set ℤ) := fun k₁ hk₁ k₂ hk₂ heq ↦ by
    have h1 : k₁ ≤ M := (Finset.mem_filter.mp hk₁).2
    have h2 : k₂ ≤ M := (Finset.mem_filter.mp hk₂).2
    have hz1 : ((e k₁ : ℕ) : ℤ) = M - k₁ := Int.toNat_of_nonneg (by omega)
    have hz2 : ((e k₂ : ℕ) : ℤ) = M - k₂ := Int.toNat_of_nonneg (by omega)
    have : (M - k₁ : ℤ) = M - k₂ := by rw [← hz1, ← hz2, heq]
    omega
  have hterm : ∀ k ∈ F', ((2 : ℝ) ^ k) ^ p = ((2 : ℝ) ^ M) ^ p * q ^ (e k) := fun k hk ↦ by
    have hkM : k ≤ M := (Finset.mem_filter.mp hk).2
    have he_cast : ((e k : ℕ) : ℝ) = (M : ℝ) - (k : ℝ) := by
      have hz : ((e k : ℕ) : ℤ) = M - k := Int.toNat_of_nonneg (by omega)
      exact_mod_cast hz
    have hqpow : q ^ (e k) = (2 : ℝ) ^ (-((e k : ℕ) : ℝ) * p) := by
      dsimp [q]
      rw [← Real.rpow_natCast ((2 : ℝ) ^ (-p)) (e k), ← Real.rpow_mul two_pos.le]
      congr 1; ring
    rw [hqpow, ← Real.rpow_intCast (2 : ℝ) k, ← Real.rpow_intCast (2 : ℝ) M,
      ← Real.rpow_mul two_pos.le, ← Real.rpow_mul two_pos.le,
      ← Real.rpow_add two_pos, he_cast]
    congr 1; ring
  calc ∑ k ∈ F', ((2 : ℝ) ^ k) ^ p
      = ∑ k ∈ F', ((2 : ℝ) ^ M) ^ p * q ^ (e k) := Finset.sum_congr rfl hterm
    _ = ∑ j ∈ F'.image e, ((2 : ℝ) ^ M) ^ p * q ^ j :=
        (Finset.sum_image (f := fun j : ℕ ↦ ((2 : ℝ) ^ M) ^ p * q ^ j) he_inj).symm
    _ ≤ ∑' j : ℕ, ((2 : ℝ) ^ M) ^ p * q ^ j :=
        hsumm_nat.sum_le_tsum (F'.image e) (fun j _ ↦ by positivity)
    _ = (2 : ℝ) ^ p / ((2 : ℝ) ^ p - 1) * ((2 : ℝ) ^ M) ^ p := htsum_nat
    _ ≤ (2 : ℝ) ^ p / ((2 : ℝ) ^ p - 1) * r ^ p :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) h2M_le hp0.le) h2p_pos.le

private lemma dyadic_layerCake (n : ℕ) {p : ℝ} (hp0 : 0 < p) {f : TemperedDist n}
    (hf : MemHardySpace n p f) :
    ∑' k : ℤ, ENNReal.ofReal (((2 : ℝ) ^ k) ^ p) *
        HomogeneousGroup.haarMeasure (CRHeisenberg n)
          (grandLevelSet n (hardySchwartzOrder n p) f ((2 : ℝ) ^ k)) ≤
      ENNReal.ofReal ((2 : ℝ) ^ p / ((2 : ℝ) ^ p - 1) * hardyQuasiNorm n p f ^ p) := by
  let μ := HomogeneousGroup.haarMeasure (CRHeisenberg n)
  let N := hardySchwartzOrder n p
  have h2p_gt1 : (1 : ℝ) < (2 : ℝ) ^ p := Real.one_lt_rpow one_lt_two hp0
  have h2p_pos : 0 < (2 : ℝ) ^ p / ((2 : ℝ) ^ p - 1) :=
    div_pos (by positivity) (sub_pos.mpr h2p_gt1)
  have hterm_eq : ∀ k : ℤ,
      ENNReal.ofReal (((2 : ℝ) ^ k) ^ p) *
          HomogeneousGroup.haarMeasure (CRHeisenberg n) (grandLevelSet n N f ((2 : ℝ) ^ k)) =
        ∫⁻ x : CRHeisenberg n,
          (grandLevelSet n N f ((2 : ℝ) ^ k)).indicator
            (fun _ ↦ ENNReal.ofReal (((2 : ℝ) ^ k) ^ p)) x ∂μ := fun k ↦ by
    rw [lintegral_indicator_const (isOpen_grandLevelSet n N f ((2 : ℝ) ^ k)).measurableSet]
  change ∑' k : ℤ, ENNReal.ofReal (((2 : ℝ) ^ k) ^ p) *
      HomogeneousGroup.haarMeasure (CRHeisenberg n) (grandLevelSet n N f ((2 : ℝ) ^ k)) ≤ _
  simp_rw [hterm_eq]
  rw [← lintegral_tsum (fun k ↦
    measurable_const.indicator (isOpen_grandLevelSet n N f ((2 : ℝ) ^ k)).measurableSet
      |>.aemeasurable)]
  calc ∫⁻ x : CRHeisenberg n, ∑' k : ℤ,
          (grandLevelSet n N f ((2 : ℝ) ^ k)).indicator
            (fun _ ↦ ENNReal.ofReal (((2 : ℝ) ^ k) ^ p)) x ∂μ
      ≤ ∫⁻ x : CRHeisenberg n,
          ENNReal.ofReal ((2 : ℝ) ^ p / ((2 : ℝ) ^ p - 1)) *
            grandMaximalFn n N f x ^ p ∂μ := by
        refine lintegral_mono fun x ↦ ?_
        have hpt := dyadic_layerCake_pointwise hp0 (grandMaximalFn n N f x)
        refine (le_of_eq ?_).trans hpt
        congr 1; funext k
        by_cases hx : x ∈ grandLevelSet n N f ((2 : ℝ) ^ k)
        · have hx' : ENNReal.ofReal ((2 : ℝ) ^ k) < grandMaximalFn n N f x :=
            mem_grandLevelSet_iff.mp hx
          simp only [Set.indicator_of_mem hx, hx', ↓reduceIte]
        · have hx' : ¬ ENNReal.ofReal ((2 : ℝ) ^ k) < grandMaximalFn n N f x :=
            fun h ↦ hx (mem_grandLevelSet_iff.mpr h)
          simp only [Set.indicator_of_notMem hx, hx', ↓reduceIte]
    _ = ENNReal.ofReal ((2 : ℝ) ^ p / ((2 : ℝ) ^ p - 1)) *
          ∫⁻ x : CRHeisenberg n, grandMaximalFn n N f x ^ p ∂μ :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ = ENNReal.ofReal ((2 : ℝ) ^ p / ((2 : ℝ) ^ p - 1)) *
          ENNReal.ofReal (hardyQuasiNorm n p f ^ p) := by
        rw [← hardyQuasiNorm_rpow_p hf]
    _ = ENNReal.ofReal ((2 : ℝ) ^ p / ((2 : ℝ) ^ p - 1) * hardyQuasiNorm n p f ^ p) :=
        (ENNReal.ofReal_mul h2p_pos.le).symm

private lemma sum_Ico_int_sub_succ (G : ℤ → ℂ) (m : ℕ) :
    ∑ k ∈ Finset.Ico (-(m : ℤ)) (m : ℤ), (G (k + 1) - G k) = G (m : ℤ) - G (-(m : ℤ)) := by
  induction m with
  | zero => simp
  | succ m ih =>
      have hstep : ((m + 1 : ℕ) : ℤ) = (m : ℤ) + 1 := by push_cast; ring
      have hneg_eq : -((m : ℤ) + 1) = -(m : ℤ) - 1 := by ring
      have h1 : Finset.Ico (-(m : ℤ) - 1) ((m : ℤ) + 1) =
          insert (m : ℤ) (Finset.Ico (-(m : ℤ) - 1) (m : ℤ)) := by
        ext z; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      have h2 : Finset.Ico (-(m : ℤ) - 1) (m : ℤ) =
          insert (-(m : ℤ) - 1) (Finset.Ico (-(m : ℤ)) (m : ℤ)) := by
        ext z; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      have hnot1 : (m : ℤ) ∉ Finset.Ico (-(m : ℤ) - 1) (m : ℤ) := by
        simp only [Finset.mem_Ico]; omega
      have hnot2 : -(m : ℤ) - 1 ∉ Finset.Ico (-(m : ℤ)) (m : ℤ) := by
        simp only [Finset.mem_Ico]; omega
      have hcancel : -(m : ℤ) - 1 + 1 = -(m : ℤ) := by ring
      rw [hstep, hneg_eq, h1, Finset.sum_insert hnot1, h2, Finset.sum_insert hnot2,
        hcancel, ih]
      ring

private lemma tsum_int_sub_succ_eq {G : ℤ → ℂ} {L : ℂ}
    (hsumm : Summable (fun k : ℤ ↦ G (k + 1) - G k))
    (htop : Tendsto G atTop (𝓝 L)) (hbot : Tendsto G atBot (𝓝 0)) :
    ∑' k : ℤ, (G (k + 1) - G k) = L := by
  have hF_tendsto : Tendsto (fun m : ℕ ↦ Finset.Ico (-(m : ℤ)) (m : ℤ)) atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro A
    refine ⟨A.sup (fun z : ℤ ↦ z.natAbs) + 1, fun m hm z hz ↦ ?_⟩
    rw [Finset.mem_Ico]
    have hle : z.natAbs ≤ A.sup (fun w : ℤ ↦ w.natAbs) :=
      Finset.le_sup (f := fun w : ℤ ↦ w.natAbs) hz
    have hlt : z.natAbs < m := by omega
    have h1 : -(m : ℤ) ≤ z := by omega
    have h2 : z < (m : ℤ) := by omega
    exact ⟨h1, h2⟩
  have h1 : Tendsto (fun m : ℕ ↦ ∑ k ∈ Finset.Ico (-(m : ℤ)) (m : ℤ), (G (k + 1) - G k))
      atTop (𝓝 (∑' k : ℤ, (G (k + 1) - G k))) :=
    hsumm.hasSum.comp hF_tendsto
  have h2 : Tendsto (fun m : ℕ ↦ G (m : ℤ) - G (-(m : ℤ))) atTop (𝓝 (L - 0)) := by
    have ht : Tendsto (fun m : ℕ ↦ G (m : ℤ)) atTop (𝓝 L) :=
      htop.comp tendsto_natCast_atTop_atTop
    have hb : Tendsto (fun m : ℕ ↦ G (-(m : ℤ))) atTop (𝓝 0) :=
      hbot.comp (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)
    exact ht.sub hb
  have h2' : Tendsto (fun m : ℕ ↦ ∑ k ∈ Finset.Ico (-(m : ℤ)) (m : ℤ), (G (k + 1) - G k))
      atTop (𝓝 L) := by
    rw [sub_zero] at h2
    exact h2.congr fun m ↦ (sum_Ico_int_sub_succ G m).symm
  exact tendsto_nhds_unique h1 h2'

end Helpers

/-! ### 2. Unnormalized Dyadic Atomic Pieces and Their Properties -/

section AtomicPiece

private lemma memLp_two_schwartzEval {n : ℕ} (φ : SchwartzSpace n) :
    MemLp (schwartzEval φ) 2 (HomogeneousGroup.haarMeasure (CRHeisenberg n)) := by
  let μ := HomogeneousGroup.haarMeasure (CRHeisenberg n)
  let M : ℝ := SchwartzMap.seminorm ℂ 0 0 φ
  have hint_sq : Integrable (fun x : CRHeisenberg n ↦ ‖schwartzEval φ x‖ ^ 2) μ := by
    refine ((integrable_schwartzEval φ).norm.const_mul M).mono'
      ((continuous_schwartzEval φ).norm.pow 2).aestronglyMeasurable (.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), sq]
    exact mul_le_mul_of_nonneg_right (norm_schwartzEval_le_seminorm φ x) (norm_nonneg _)
  exact (memLp_two_iff_integrable_sq_norm (continuous_schwartzEval φ).aestronglyMeasurable).mpr
    hint_sq

/-- Unnormalized atomic piece associated with Whitney ball `i : W₁.idx` between two nested
levels $\Omega_2 \subseteq \Omega_1$, zeroed out on the null exceptional set `E`. -/
private def czAtomicPiece (n s : ℕ) {Ω₁ Ω₂ : Set (CRHeisenberg n)}
    (W₁ : WhitneyCover n Ω₁) (W₂ : WhitneyCover n Ω₂) (f : TemperedDist n)
    (g₂ : CRHeisenberg n → ℂ) (E : Set (CRHeisenberg n)) (i : W₁.idx)
    (x : CRHeisenberg n) : ℂ :=
  Set.indicator Eᶜ (fun y ↦
    (g₂ y - czPoly n s W₁ f i y) * (W₁.pou i y : ℂ) +
      ∑' j : W₂.idx, czCrossPoly n s W₁ W₂ f i j y * (W₂.pou j y : ℂ)) x

private lemma czAtomicPiece_of_notMem_E {n s : ℕ} {Ω₁ Ω₂ : Set (CRHeisenberg n)}
    (W₁ : WhitneyCover n Ω₁) (W₂ : WhitneyCover n Ω₂) (f : TemperedDist n)
    (g₂ : CRHeisenberg n → ℂ) (E : Set (CRHeisenberg n)) (i : W₁.idx) {x : CRHeisenberg n}
    (hxE : x ∉ E) :
    czAtomicPiece n s W₁ W₂ f g₂ E i x =
      (g₂ x - czPoly n s W₁ f i x) * (W₁.pou i x : ℂ) +
        ∑' j : W₂.idx, czCrossPoly n s W₁ W₂ f i j x * (W₂.pou j x : ℂ) :=
  Set.indicator_of_mem hxE _

private lemma czAtomicPiece_of_mem_E {n s : ℕ} {Ω₁ Ω₂ : Set (CRHeisenberg n)}
    (W₁ : WhitneyCover n Ω₁) (W₂ : WhitneyCover n Ω₂) (f : TemperedDist n)
    (g₂ : CRHeisenberg n → ℂ) (E : Set (CRHeisenberg n)) (i : W₁.idx) {x : CRHeisenberg n}
    (hxE : x ∈ E) :
    czAtomicPiece n s W₁ W₂ f g₂ E i x = 0 :=
  Set.indicator_of_notMem (not_not.mpr hxE) _

private lemma czAtomicPiece_eq_zero_of_notMem {n s : ℕ} {Ω₁ Ω₂ : Set (CRHeisenberg n)}
    (hsub : Ω₂ ⊆ Ω₁) (W₁ : WhitneyCover n Ω₁) (W₂ : WhitneyCover n Ω₂) (f : TemperedDist n)
    (g₂ : CRHeisenberg n → ℂ) (E : Set (CRHeisenberg n)) (i : W₁.idx) {x : CRHeisenberg n}
    (hx : x ∉ Metric.ball (W₁.center i) (9 * W₁.radius i)) :
    czAtomicPiece n s W₁ W₂ f g₂ E i x = 0 := by
  by_cases hxE : x ∈ E
  · exact czAtomicPiece_of_mem_E W₁ W₂ f g₂ E i hxE
  · rw [czAtomicPiece_of_notMem_E W₁ W₂ f g₂ E i hxE]
    have hx2 : x ∉ Metric.ball (W₁.center i) (2 * W₁.radius i) := fun h ↦
      hx (Metric.ball_subset_ball (by linarith [W₁.radius_pos i]) h)
    have h1 : W₁.pou i x = 0 := W₁.pou_eq_zero_of_notMem i hx2
    have h2 : ∀ j : W₂.idx, czCrossPoly n s W₁ W₂ f i j x * (W₂.pou j x : ℂ) = 0 := fun j ↦ by
      by_cases hinter : (Metric.ball (W₁.center i) (2 * W₁.radius i) ∩
          Metric.ball (W₂.center j) (2 * W₂.radius j)).Nonempty
      · have hball := (czCross_radius_lt_and_subset hsub W₁ W₂ i j hinter).2
        have hxj : x ∉ Metric.ball (W₂.center j) (2 * W₂.radius j) := fun h ↦ hx (hball h)
        rw [W₂.pou_eq_zero_of_notMem j hxj, Complex.ofReal_zero, mul_zero]
      · have hdisj : Metric.ball (W₁.center i) (2 * W₁.radius i) ∩
            Metric.ball (W₂.center j) (2 * W₂.radius j) = ∅ :=
          Set.not_nonempty_iff_eq_empty.mp hinter
        rw [czCrossPoly_eq_zero_of_disjoint n s W₁ W₂ f i j hdisj]
        simp
    simp [h1, h2]

private lemma norm_czAtomicPiece_le {n s : ℕ} {Ω₁ Ω₂ : Set (CRHeisenberg n)}
    (W₁ : WhitneyCover n Ω₁) (W₂ : WhitneyCover n Ω₂) (f : TemperedDist n)
    (g₂ : CRHeisenberg n → ℂ) (E : Set (CRHeisenberg n))
    {Cg Cp Cc lam₁ lam₂ : ℝ} (hCg : 0 < Cg) (hCp : 0 < Cp) (hCc : 0 < Cc)
    (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂)
    (hg₂_in : ∀ x ∉ E, x ∈ Ω₂ →
      g₂ x = ∑' j : W₂.idx, czPoly n s W₂ f j x * (W₂.pou j x : ℂ))
    (hg₂_out : ∀ x ∉ E, x ∉ Ω₂ → ‖g₂ x‖ ≤ Cg * lam₂)
    (hP₁ : ∀ (i : W₁.idx) (x : CRHeisenberg n),
      dist x (W₁.center i) ≤ 2 * W₁.radius i → ‖czPoly n s W₁ f i x‖ ≤ Cp * lam₁)
    (hP₂ : ∀ (j : W₂.idx) (x : CRHeisenberg n),
      dist x (W₂.center j) ≤ 2 * W₂.radius j → ‖czPoly n s W₂ f j x‖ ≤ Cp * lam₂)
    (hC : ∀ (i : W₁.idx) (j : W₂.idx) (x : CRHeisenberg n),
      dist x (W₂.center j) ≤ 2 * W₂.radius j → ‖czCrossPoly n s W₁ W₂ f i j x‖ ≤ Cc * lam₂)
    (i : W₁.idx) (x : CRHeisenberg n) :
    ‖czAtomicPiece n s W₁ W₂ f g₂ E i x‖ ≤ max Cg Cp * lam₂ + Cp * lam₁ + Cc * lam₂ := by
  have hmax_pos : 0 < max Cg Cp := lt_of_lt_of_le hCg (le_max_left _ _)
  by_cases hxE : x ∈ E
  · rw [czAtomicPiece_of_mem_E W₁ W₂ f g₂ E i hxE, norm_zero]; positivity
  · rw [czAtomicPiece_of_notMem_E W₁ W₂ f g₂ E i hxE]
    have hg₂_bnd : ‖g₂ x‖ ≤ max Cg Cp * lam₂ := by
      by_cases hx₂ : x ∈ Ω₂
      · rw [hg₂_in x hxE hx₂]
        let S₂ : Finset W₂.idx := (W₂.overlap_five_finite x hx₂).toFinset
        have hout : ∀ j : W₂.idx, j ∉ S₂ → W₂.pou j x = 0 := fun j hj ↦
          W₂.pou_eq_zero_of_notMem j fun hmem ↦ hj ((W₂.overlap_five_finite x hx₂).mem_toFinset.mpr
            (Metric.ball_subset_ball (by linarith [W₂.radius_pos j]) hmem))
        have htsum : ∑' j : W₂.idx, czPoly n s W₂ f j x * (W₂.pou j x : ℂ) =
            ∑ j ∈ S₂, czPoly n s W₂ f j x * (W₂.pou j x : ℂ) :=
          tsum_eq_sum fun j hj ↦ by rw [hout j hj, Complex.ofReal_zero, mul_zero]
        have hpou_sum : ∑ j ∈ S₂, W₂.pou j x = 1 :=
          (tsum_eq_sum hout).symm.trans (W₂.tsum_pou_eq_one hx₂)
        rw [htsum]
        calc ‖∑ j ∈ S₂, czPoly n s W₂ f j x * (W₂.pou j x : ℂ)‖
            ≤ ∑ j ∈ S₂, ‖czPoly n s W₂ f j x * (W₂.pou j x : ℂ)‖ := norm_sum_le _ _
          _ ≤ ∑ j ∈ S₂, (Cp * lam₂) * W₂.pou j x := by
              refine Finset.sum_le_sum fun j _ ↦ ?_
              rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (W₂.pou_nonneg j x)]
              by_cases hxj : x ∈ Metric.ball (W₂.center j) (2 * W₂.radius j)
              · exact mul_le_mul_of_nonneg_right
                  (hP₂ j x (le_of_lt (Metric.mem_ball.mp hxj))) (W₂.pou_nonneg j x)
              · rw [W₂.pou_eq_zero_of_notMem j hxj, mul_zero, mul_zero]
          _ = Cp * lam₂ * ∑ j ∈ S₂, W₂.pou j x := (Finset.mul_sum _ _ _).symm
          _ = Cp * lam₂ := by rw [hpou_sum, mul_one]
          _ ≤ max Cg Cp * lam₂ := mul_le_mul_of_nonneg_right (le_max_right _ _) hlam₂.le
      · exact (hg₂_out x hxE hx₂).trans
          (mul_le_mul_of_nonneg_right (le_max_left _ _) hlam₂.le)
    have hterm1 : ‖(g₂ x - czPoly n s W₁ f i x) * (W₁.pou i x : ℂ)‖ ≤
        max Cg Cp * lam₂ + Cp * lam₁ := by
      by_cases hxi : x ∈ Metric.ball (W₁.center i) (2 * W₁.radius i)
      · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (W₁.pou_nonneg i x)]
        have hsub_le : ‖g₂ x - czPoly n s W₁ f i x‖ ≤ max Cg Cp * lam₂ + Cp * lam₁ :=
          (norm_sub_le _ _).trans
            (add_le_add hg₂_bnd (hP₁ i x (le_of_lt (Metric.mem_ball.mp hxi))))
        calc ‖g₂ x - czPoly n s W₁ f i x‖ * W₁.pou i x
            ≤ (max Cg Cp * lam₂ + Cp * lam₁) * 1 :=
              mul_le_mul hsub_le (W₁.pou_le_one i x) (W₁.pou_nonneg i x) (by positivity)
          _ = max Cg Cp * lam₂ + Cp * lam₁ := mul_one _
      · rw [W₁.pou_eq_zero_of_notMem i hxi, Complex.ofReal_zero, mul_zero, norm_zero]
        positivity
    have hterm2 : ‖∑' j : W₂.idx, czCrossPoly n s W₁ W₂ f i j x * (W₂.pou j x : ℂ)‖ ≤
        Cc * lam₂ := by
      by_cases hx₂ : x ∈ Ω₂
      · let S₂ : Finset W₂.idx := (W₂.overlap_five_finite x hx₂).toFinset
        have hout : ∀ j : W₂.idx, j ∉ S₂ → W₂.pou j x = 0 := fun j hj ↦
          W₂.pou_eq_zero_of_notMem j fun hmem ↦ hj ((W₂.overlap_five_finite x hx₂).mem_toFinset.mpr
            (Metric.ball_subset_ball (by linarith [W₂.radius_pos j]) hmem))
        have htsum : ∑' j : W₂.idx, czCrossPoly n s W₁ W₂ f i j x * (W₂.pou j x : ℂ) =
            ∑ j ∈ S₂, czCrossPoly n s W₁ W₂ f i j x * (W₂.pou j x : ℂ) :=
          tsum_eq_sum fun j hj ↦ by rw [hout j hj, Complex.ofReal_zero, mul_zero]
        have hpou_sum : ∑ j ∈ S₂, W₂.pou j x = 1 :=
          (tsum_eq_sum hout).symm.trans (W₂.tsum_pou_eq_one hx₂)
        rw [htsum]
        calc ‖∑ j ∈ S₂, czCrossPoly n s W₁ W₂ f i j x * (W₂.pou j x : ℂ)‖
            ≤ ∑ j ∈ S₂, ‖czCrossPoly n s W₁ W₂ f i j x * (W₂.pou j x : ℂ)‖ := norm_sum_le _ _
          _ ≤ ∑ j ∈ S₂, (Cc * lam₂) * W₂.pou j x := by
              refine Finset.sum_le_sum fun j _ ↦ ?_
              rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (W₂.pou_nonneg j x)]
              by_cases hxj : x ∈ Metric.ball (W₂.center j) (2 * W₂.radius j)
              · exact mul_le_mul_of_nonneg_right
                  (hC i j x (le_of_lt (Metric.mem_ball.mp hxj))) (W₂.pou_nonneg j x)
              · rw [W₂.pou_eq_zero_of_notMem j hxj, mul_zero, mul_zero]
          _ = Cc * lam₂ * ∑ j ∈ S₂, W₂.pou j x := (Finset.mul_sum _ _ _).symm
          _ = Cc * lam₂ := by rw [hpou_sum, mul_one]
      · have h0 : ∀ j : W₂.idx, czCrossPoly n s W₁ W₂ f i j x * (W₂.pou j x : ℂ) = 0 := fun j ↦ by
          rw [W₂.pou_eq_zero_of_notMem j fun h ↦ hx₂ (W₂.ball_two_subset j h)]
          simp
        simp only [h0, tsum_zero, norm_zero]; positivity
    exact (norm_add_le _ _).trans (add_le_add hterm1 hterm2)

private lemma aestronglyMeasurable_czAtomicPiece {n s : ℕ} {Ω₁ Ω₂ : Set (CRHeisenberg n)}
    (W₁ : WhitneyCover n Ω₁) (W₂ : WhitneyCover n Ω₂) (f : TemperedDist n)
    {g₂ : CRHeisenberg n → ℂ}
    (hg₂ : AEStronglyMeasurable g₂ (HomogeneousGroup.haarMeasure (CRHeisenberg n)))
    {E : Set (CRHeisenberg n)} (hE : HomogeneousGroup.haarMeasure (CRHeisenberg n) E = 0)
    (i : W₁.idx) :
    AEStronglyMeasurable (czAtomicPiece n s W₁ W₂ f g₂ E i)
      (HomogeneousGroup.haarMeasure (CRHeisenberg n)) := by
  let μ := HomogeneousGroup.haarMeasure (CRHeisenberg n)
  have hm1 : AEStronglyMeasurable
      (fun x ↦ (g₂ x - czPoly n s W₁ f i x) * (W₁.pou i x : ℂ)) μ :=
    (hg₂.sub (continuous_of_mem_homogPolySubmodule (czPoly_mem n s W₁ f i)).aestronglyMeasurable)
      |>.mul (Complex.continuous_ofReal.comp (continuous_pou W₁ i)).aestronglyMeasurable
  have hm2 : AEStronglyMeasurable
      (fun x ↦ ∑' j : W₂.idx, czCrossPoly n s W₁ W₂ f i j x * (W₂.pou j x : ℂ)) μ := by
    refine aestronglyMeasurable_tsum_of_continuous (fun j ↦
      (continuous_of_mem_homogPolySubmodule (czCrossPoly_mem n s W₁ W₂ f i j)).mul
        (Complex.continuous_ofReal.comp (continuous_pou W₂ j))) fun x ↦ ?_
    by_cases hx₂ : x ∈ Ω₂
    · refine (W₂.overlap_five_finite x hx₂).subset fun j hj ↦ ?_
      change x ∈ Metric.ball (W₂.center j) (5 * W₂.radius j)
      by_contra hnot
      have hnot2 : x ∉ Metric.ball (W₂.center j) (2 * W₂.radius j) := fun h ↦
        hnot (Metric.ball_subset_ball (by linarith [W₂.radius_pos j]) h)
      exact hj (by simp [W₂.pou_eq_zero_of_notMem j hnot2])
    · refine Set.finite_empty.subset fun j hj ↦ ?_
      exact False.elim (hj (by
        simp [W₂.pou_eq_zero_of_notMem j fun h ↦ hx₂ (W₂.ball_two_subset j h)]))
  refine (hm1.add hm2).congr ?_
  filter_upwards [compl_mem_ae_iff.mpr hE] with x hxE
  exact (czAtomicPiece_of_notMem_E W₁ W₂ f g₂ E i hxE).symm

private lemma tsum_measure_ball_scale_lt_top {n : ℕ} {Ω : Set (CRHeisenberg n)}
    (W : WhitneyCover n Ω)
    (hΩ : HomogeneousGroup.haarMeasure (CRHeisenberg n) Ω < ⊤)
    {c : ℝ} (hc : 0 < c) :
    ∑' i : W.idx, HomogeneousGroup.haarMeasure (CRHeisenberg n)
        (Metric.ball (W.center i) (c * W.radius i)) < ⊤ := by
  let μ := HomogeneousGroup.haarMeasure (CRHeisenberg n)
  have hscale : ∀ i : W.idx,
      HomogeneousGroup.haarMeasure (CRHeisenberg n)
          (Metric.ball (W.center i) (c * W.radius i)) =
        ENNReal.ofReal (c ^ homogDim n) * μ (Metric.ball (W.center i) (W.radius i)) := fun i ↦ by
    change μ (Metric.ball (W.center i) (c * W.radius i)) = _
    rw [haarMeasure_ball (W.center i) (mul_pos hc (W.radius_pos i)),
      haarMeasure_ball (W.center i) (W.radius_pos i),
      mul_pow, ENNReal.ofReal_mul (by positivity), mul_assoc]
  simp_rw [hscale, ENNReal.tsum_mul_left]
  calc ENNReal.ofReal (c ^ homogDim n) * ∑' i : W.idx, μ (Metric.ball (W.center i) (W.radius i))
      ≤ ENNReal.ofReal (c ^ homogDim n) *
          (ENNReal.ofReal ((4 : ℝ) ^ homogDim n) * μ Ω) := by
        gcongr; exact W.tsum_measure_ball_le
    _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hΩ)

private lemma integral_czAtomicPiece_mul_poly {n s N : ℕ} {f : TemperedDist n}
    {lam₁ lam₂ : ℝ} (hlam₂ : 0 < lam₂) (hlam₁₂ : lam₁ ≤ lam₂)
    (W₁ : WhitneyCover n (grandLevelSet n N f lam₁))
    (W₂ : WhitneyCover n (grandLevelSet n N f lam₂))
    (hΩ₂ : HomogeneousGroup.haarMeasure (CRHeisenberg n) (grandLevelSet n N f lam₂) < ⊤)
    {g₂ : CRHeisenberg n → ℂ}
    (hg₂ : MemLp g₂ 2 (HomogeneousGroup.haarMeasure (CRHeisenberg n)))
    (hrep₂ : ∀ ψ : SchwartzSpace n,
      czGoodDist n s N hlam₂ W₂ hΩ₂ ψ =
        ∫ x : CRHeisenberg n, g₂ x * schwartzEval ψ x
          ∂HomogeneousGroup.haarMeasure (CRHeisenberg n))
    {E : Set (CRHeisenberg n)} (hE : HomogeneousGroup.haarMeasure (CRHeisenberg n) E = 0)
    {Cc : ℝ} (hCc : 0 < Cc)
    (hC : ∀ (i : W₁.idx) (j : W₂.idx) (x : CRHeisenberg n),
      dist x (W₂.center j) ≤ 2 * W₂.radius j → ‖czCrossPoly n s W₁ W₂ f i j x‖ ≤ Cc * lam₂)
    (i : W₁.idx) {P : CRHeisenberg n → ℂ} (hP : P ∈ homogPolySubmodule n s) :
    ∫ x : CRHeisenberg n, czAtomicPiece n s W₁ W₂ f g₂ E i x * P x
        ∂HomogeneousGroup.haarMeasure (CRHeisenberg n) = 0 := by
  let μ := HomogeneousGroup.haarMeasure (CRHeisenberg n)
  have hsub : grandLevelSet n N f lam₂ ⊆ grandLevelSet n N f lam₁ :=
    grandLevelSet_antitone f hlam₁₂
  have hP_cont : Continuous P := continuous_of_mem_homogPolySubmodule hP
  have hP_smooth : ContDiff ℝ (⊤ : ℕ∞) (P ∘ (euclidCoords n).symm) :=
    contDiff_of_mem_homogPolySubmodule hP
  let ψP : SchwartzSpace n := schwartzMulPou W₁ i P hP_smooth
  have hdropE :
      ∫ x : CRHeisenberg n, czAtomicPiece n s W₁ W₂ f g₂ E i x * P x ∂μ =
        ∫ x : CRHeisenberg n,
          ((g₂ x - czPoly n s W₁ f i x) * (W₁.pou i x : ℂ) * P x +
            (∑' j : W₂.idx, czCrossPoly n s W₁ W₂ f i j x * (W₂.pou j x : ℂ)) * P x) ∂μ := by
    refine integral_congr_ae ?_
    filter_upwards [compl_mem_ae_iff.mpr hE] with x hxE
    rw [czAtomicPiece_of_notMem_E W₁ W₂ f g₂ E i hxE, add_mul]
  rw [hdropE]
  -- Integrability of the first part: `g₂ * ψP - P_i * P * η_i`
  have hint_g2P : Integrable (fun x ↦ g₂ x * schwartzEval ψP x) μ :=
    hg₂.integrable_mul (memLp_two_schwartzEval ψP)
  have hint_PiP : Integrable (fun x ↦ czPoly n s W₁ f i x * P x * (W₁.pou i x : ℂ)) μ := by
    have hcont : Continuous (fun x ↦ czPoly n s W₁ f i x * P x) :=
      (continuous_of_mem_homogPolySubmodule (czPoly_mem n s W₁ f i)).mul hP_cont
    simpa [mul_assoc] using integrable_mul_pou W₁ i hcont
  have hint1 : Integrable (fun x ↦ (g₂ x - czPoly n s W₁ f i x) * (W₁.pou i x : ℂ) * P x) μ := by
    refine (hint_g2P.sub hint_PiP).congr (.of_forall fun x ↦ ?_)
    simp only [Pi.sub_apply]
    dsimp only [ψP]
    rw [schwartzEval_schwartzMulPou]
    ring
  -- Bound `P` on the compact closed ball `closedBall (W₁.center i) (9 * W₁.radius i)`
  have hK_comp : IsCompact (Metric.closedBall (W₁.center i) (9 * W₁.radius i)) := by
    have h1 := isCompact_koranyiClosedBall n (9 * W₁.radius i)
    have himg : Metric.closedBall (W₁.center i) (9 * W₁.radius i) =
        (fun u ↦ W₁.center i * u) '' {u | koranyiNorm u ≤ 9 * W₁.radius i} := by
      ext x; constructor
      · intro hx
        refine ⟨(W₁.center i)⁻¹ * x, ?_, by simp⟩
        change koranyiNorm ((W₁.center i)⁻¹ * x) ≤ 9 * W₁.radius i
        rwa [Metric.mem_closedBall, dist_comm, dist_def] at hx
      · rintro ⟨u, hu, rfl⟩
        rw [Metric.mem_closedBall, dist_comm, dist_def, inv_mul_cancel_left]
        exact hu
    rw [himg]; exact h1.image (continuous_const.mul continuous_id)
  obtain ⟨MP, hMP⟩ := hK_comp.exists_bound_of_continuousOn hP_cont.continuousOn
  let MP' : ℝ := max MP 0
  have hMP'_nn : 0 ≤ MP' := le_max_right _ _
  have hP_bnd : ∀ x ∈ Metric.ball (W₁.center i) (9 * W₁.radius i), ‖P x‖ ≤ MP' := fun x hx ↦
    (hMP x (Metric.ball_subset_closedBall hx)).trans (le_max_left _ _)
  -- Summable L^1 bound for the cross-term series
  let F : W₂.idx → CRHeisenberg n → ℂ := fun j x ↦
    czCrossPoly n s W₁ W₂ f i j x * P x * (W₂.pou j x : ℂ)
  have hF_meas : ∀ j : W₂.idx, AEStronglyMeasurable (F j) μ := fun j ↦
    (((continuous_of_mem_homogPolySubmodule (czCrossPoly_mem n s W₁ W₂ f i j)).mul hP_cont).mul
      (Complex.continuous_ofReal.comp (continuous_pou W₂ j))).aestronglyMeasurable
  have hF_enorm_le : ∀ j : W₂.idx,
      ∫⁻ x : CRHeisenberg n, ‖F j x‖ₑ ∂μ ≤
        ENNReal.ofReal (Cc * lam₂ * MP') *
          μ (Metric.ball (W₂.center j) (2 * W₂.radius j)) := fun j ↦ by
    calc ∫⁻ x : CRHeisenberg n, ‖F j x‖ₑ ∂μ
        ≤ ∫⁻ x : CRHeisenberg n,
            (Metric.ball (W₂.center j) (2 * W₂.radius j)).indicator
              (fun _ ↦ ENNReal.ofReal (Cc * lam₂ * MP')) x ∂μ := by
          refine lintegral_mono fun x ↦ ?_
          by_cases hxj : x ∈ Metric.ball (W₂.center j) (2 * W₂.radius j)
          · rw [Set.indicator_of_mem hxj, ← ofReal_norm]
            refine ENNReal.ofReal_le_ofReal ?_
            by_cases hinter : (Metric.ball (W₁.center i) (2 * W₁.radius i) ∩
                Metric.ball (W₂.center j) (2 * W₂.radius j)).Nonempty
            · have hxi : x ∈ Metric.ball (W₁.center i) (9 * W₁.radius i) :=
                (czCross_radius_lt_and_subset hsub W₁ W₂ i j hinter).2 hxj
              dsimp only [F]
              rw [norm_mul, norm_mul, Complex.norm_real,
                Real.norm_of_nonneg (W₂.pou_nonneg j x)]
              calc ‖czCrossPoly n s W₁ W₂ f i j x‖ * ‖P x‖ * W₂.pou j x
                  ≤ (Cc * lam₂) * MP' * 1 := by
                    refine mul_le_mul (mul_le_mul (hC i j x (le_of_lt (Metric.mem_ball.mp hxj)))
                      (hP_bnd x hxi) (norm_nonneg _) (by positivity))
                      (W₂.pou_le_one j x) (W₂.pou_nonneg j x) (by positivity)
                _ = Cc * lam₂ * MP' := mul_one _
            · have hdisj : Metric.ball (W₁.center i) (2 * W₁.radius i) ∩
                  Metric.ball (W₂.center j) (2 * W₂.radius j) = ∅ :=
                Set.not_nonempty_iff_eq_empty.mp hinter
              simp only [F, czCrossPoly_eq_zero_of_disjoint n s W₁ W₂ f i j hdisj,
                Pi.zero_apply, zero_mul, norm_zero]
              positivity
          · rw [Set.indicator_of_notMem hxj]
            simp [F, W₂.pou_eq_zero_of_notMem j hxj]
      _ = ENNReal.ofReal (Cc * lam₂ * MP') *
            μ (Metric.ball (W₂.center j) (2 * W₂.radius j)) :=
          lintegral_indicator_const Metric.isOpen_ball.measurableSet _
  have hF_sum_lt_top : ∑' j : W₂.idx, ∫⁻ x : CRHeisenberg n, ‖F j x‖ₑ ∂μ < ⊤ := by
    calc ∑' j : W₂.idx, ∫⁻ x : CRHeisenberg n, ‖F j x‖ₑ ∂μ
        ≤ ∑' j : W₂.idx, ENNReal.ofReal (Cc * lam₂ * MP') *
            μ (Metric.ball (W₂.center j) (2 * W₂.radius j)) :=
          tsum_le_tsum hF_enorm_le
      _ = ENNReal.ofReal (Cc * lam₂ * MP') *
            ∑' j : W₂.idx, μ (Metric.ball (W₂.center j) (2 * W₂.radius j)) :=
          ENNReal.tsum_mul_left
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top
          (tsum_measure_ball_scale_lt_top W₂ hΩ₂ two_pos)
  have hF_tsum_eq : ∀ x : CRHeisenberg n,
      (∑' j : W₂.idx, czCrossPoly n s W₁ W₂ f i j x * (W₂.pou j x : ℂ)) * P x =
        ∑' j : W₂.idx, F j x := fun x ↦ by
    rw [← tsum_mul_right]
    congr 1; funext j; dsimp only [F]; ring
  have hint2 : Integrable
      (fun x ↦ (∑' j : W₂.idx, czCrossPoly n s W₁ W₂ f i j x * (W₂.pou j x : ℂ)) * P x) μ := by
    simp_rw [hF_tsum_eq]
    have hmeas_sum : AEStronglyMeasurable (fun x ↦ ∑' j : W₂.idx, F j x) μ := by
      refine aestronglyMeasurable_tsum_of_continuous (fun j ↦
        ((continuous_of_mem_homogPolySubmodule (czCrossPoly_mem n s W₁ W₂ f i j)).mul hP_cont).mul
          (Complex.continuous_ofReal.comp (continuous_pou W₂ j))) fun x ↦ ?_
      by_cases hx₂ : x ∈ grandLevelSet n N f lam₂
      · refine (W₂.overlap_five_finite x hx₂).subset fun j hj ↦ ?_
        change x ∈ Metric.ball (W₂.center j) (5 * W₂.radius j)
        by_contra hnot
        exact hj (by
          simp [F, W₂.pou_eq_zero_of_notMem j fun h ↦
            hnot (Metric.ball_subset_ball (by linarith [W₂.radius_pos j]) h)])
      · refine Set.finite_empty.subset fun j hj ↦ False.elim (hj (by
          simp [F, W₂.pou_eq_zero_of_notMem j fun h ↦ hx₂ (W₂.ball_two_subset j h)]))
    refine ⟨hmeas_sum, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm]
    calc ∫⁻ x : CRHeisenberg n, ‖∑' j : W₂.idx, F j x‖ₑ ∂μ
        ≤ ∫⁻ x : CRHeisenberg n, ∑' j : W₂.idx, ‖F j x‖ₑ ∂μ :=
          lintegral_mono fun x ↦ eNorm_tsum_le_tsum_eNorm
      _ = ∑' j : W₂.idx, ∫⁻ x : CRHeisenberg n, ‖F j x‖ₑ ∂μ :=
          lintegral_tsum fun j ↦ (hF_meas j).eNorm
      _ < ⊤ := hF_sum_lt_top
  rw [integral_add hint1 hint2]
  -- Evaluate the first integral
  have hI1 : ∫ x : CRHeisenberg n,
        (g₂ x - czPoly n s W₁ f i x) * (W₁.pou i x : ℂ) * P x ∂μ =
      -∑' j : W₂.idx, czBadPiece n s W₂ f j ψP := by
    have hrew : ∫ x : CRHeisenberg n,
          (g₂ x - czPoly n s W₁ f i x) * (W₁.pou i x : ℂ) * P x ∂μ =
        ∫ x : CRHeisenberg n, (g₂ x * schwartzEval ψP x -
          czPoly n s W₁ f i x * P x * (W₁.pou i x : ℂ)) ∂μ := by
      refine integral_congr_ae (.of_forall fun x ↦ ?_)
      dsimp only [ψP]; rw [schwartzEval_schwartzMulPou]; ring
    rw [hrew, integral_sub hint_g2P hint_PiP, ← hrep₂ ψP,
      integral_czPoly_mul_pou n s W₁ f i hP, czGoodDist_apply, czBadSum_apply]
    ring
  -- Evaluate the second integral via `integral_tsum`
  have hI2 : ∫ x : CRHeisenberg n,
        (∑' j : W₂.idx, czCrossPoly n s W₁ W₂ f i j x * (W₂.pou j x : ℂ)) * P x ∂μ =
      ∑' j : W₂.idx, czBadPiece n s W₂ f j ψP := by
    simp_rw [hF_tsum_eq]
    rw [integral_tsum hF_meas hF_sum_lt_top.ne]
    congr 1; funext j
    dsimp only [F]
    rw [integral_czCrossPoly_mul_pou n s W₁ W₂ f i j hP, czBadPiece_apply]
    have hψ_eq : schwartzMulPou W₂ j (fun x ↦ P x * (W₁.pou i x : ℂ))
          (hP_smooth.mul (Complex.ofRealCLM.contDiff.comp (W₁.contDiff_pou i))) =
        schwartzMulPouCLM W₂ j ψP := by
      apply schwartzEval_injective; funext x
      rw [schwartzEval_schwartzMulPou, schwartzEval_schwartzMulPouCLM]
      dsimp only [ψP]; rw [schwartzEval_schwartzMulPou]
    rw [hψ_eq]
    congr 1
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    dsimp only [ψP]; rw [schwartzEval_schwartzMulPou]; ring
  rw [hI1, hI2, neg_add_cancel]

private lemma tsum_czAtomicPiece_eq_sub {n s : ℕ} {Ω₁ Ω₂ : Set (CRHeisenberg n)}
    (hsub : Ω₂ ⊆ Ω₁) (W₁ : WhitneyCover n Ω₁) (W₂ : WhitneyCover n Ω₂) (f : TemperedDist n)
    (g₁ g₂ : CRHeisenberg n → ℂ) (E : Set (CRHeisenberg n))
    (hg₁_in : ∀ x ∉ E, x ∈ Ω₁ →
      g₁ x = ∑' i : W₁.idx, czPoly n s W₁ f i x * (W₁.pou i x : ℂ))
    (hg_compl : ∀ x ∉ E, x ∉ Ω₁ → g₂ x = g₁ x)
    {x : CRHeisenberg n} (hxE : x ∉ E) :
    ∑' i : W₁.idx, czAtomicPiece n s W₁ W₂ f g₂ E i x = g₂ x - g₁ x := by
  by_cases hx₁ : x ∈ Ω₁
  · by_cases hx₂ : x ∈ Ω₂
    · let S₂ : Finset W₂.idx := (W₂.overlap_five_finite x hx₂).toFinset
      have hS₂_out : ∀ j : W₂.idx, j ∉ S₂ → W₂.pou j x = 0 := fun j hj ↦
        W₂.pou_eq_zero_of_notMem j fun h ↦ hj ((W₂.overlap_five_finite x hx₂).mem_toFinset.mpr
          (Metric.ball_subset_ball (by linarith [W₂.radius_pos j]) h))
      let Sset : Set W₁.idx :=
        {i : W₁.idx | x ∈ Metric.ball (W₁.center i) (5 * W₁.radius i)} ∪
        ⋃ j ∈ S₂, {i : W₁.idx |
          (Metric.ball (W₁.center i) (2 * W₁.radius i) ∩
            Metric.ball (W₂.center j) (2 * W₂.radius j)).Nonempty}
      have hS_fin : Sset.Finite :=
        (W₁.overlap_five_finite x hx₁).union
          (S₂.finite_toSet.biUnion fun j _ ↦ finite_cross_overlap hsub W₁ W₂ j)
      let S : Finset W₁.idx := hS_fin.toFinset
      have hS_out_pou : ∀ i : W₁.idx, i ∉ S → W₁.pou i x = 0 := fun i hi ↦
        W₁.pou_eq_zero_of_notMem i fun h ↦ hi (hS_fin.mem_toFinset.mpr
          (Or.inl (Metric.ball_subset_ball (by linarith [W₁.radius_pos i]) h)))
      have hS_out_cross : ∀ i : W₁.idx, i ∉ S → ∀ j ∈ S₂,
          czCrossPoly n s W₁ W₂ f i j x = 0 := fun i hi j hj ↦ by
        have hdisj : Metric.ball (W₁.center i) (2 * W₁.radius i) ∩
            Metric.ball (W₂.center j) (2 * W₂.radius j) = ∅ :=
          Set.not_nonempty_iff_eq_empty.mp fun hne ↦
            hi (hS_fin.mem_toFinset.mpr (Or.inr (Set.mem_iUnion₂.mpr ⟨j, hj, hne⟩)))
        rw [czCrossPoly_eq_zero_of_disjoint n s W₁ W₂ f i j hdisj]; rfl
      have hS_out_A : ∀ i : W₁.idx, i ∉ S →
          czAtomicPiece n s W₁ W₂ f g₂ E i x = 0 := fun i hi ↦ by
        rw [czAtomicPiece_of_notMem_E W₁ W₂ f g₂ E i hxE, hS_out_pou i hi, Complex.ofReal_zero,
          mul_zero, zero_add]
        have htsum_j : ∑' j : W₂.idx, czCrossPoly n s W₁ W₂ f i j x * (W₂.pou j x : ℂ) =
            ∑ j ∈ S₂, czCrossPoly n s W₁ W₂ f i j x * (W₂.pou j x : ℂ) :=
          tsum_eq_sum fun j hj ↦ by rw [hS₂_out j hj, Complex.ofReal_zero, mul_zero]
        rw [htsum_j]
        exact Finset.sum_eq_zero fun j hj ↦ by rw [hS_out_cross i hi j hj, zero_mul]
      rw [tsum_eq_sum hS_out_A]
      have hterm_eq : ∀ i ∈ S,
          czAtomicPiece n s W₁ W₂ f g₂ E i x =
            g₂ x * (W₁.pou i x : ℂ) - czPoly n s W₁ f i x * (W₁.pou i x : ℂ) +
              ∑ j ∈ S₂, czCrossPoly n s W₁ W₂ f i j x * (W₂.pou j x : ℂ) := fun i _ ↦ by
        rw [czAtomicPiece_of_notMem_E W₁ W₂ f g₂ E i hxE, sub_mul]
        congr 1
        exact tsum_eq_sum fun j hj ↦ by rw [hS₂_out j hj, Complex.ofReal_zero, mul_zero]
      rw [Finset.sum_congr rfl hterm_eq, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      have hsum1 : ∑ i ∈ S, g₂ x * (W₁.pou i x : ℂ) = g₂ x := by
        have hpou : ∑' i : W₁.idx, W₁.pou i x = ∑ i ∈ S, W₁.pou i x := tsum_eq_sum hS_out_pou
        rw [← Finset.mul_sum, ← Complex.ofReal_sum, ← hpou,
          W₁.tsum_pou_eq_one hx₁, Complex.ofReal_one, mul_one]
      have hsum2 : ∑ i ∈ S, czPoly n s W₁ f i x * (W₁.pou i x : ℂ) = g₁ x := by
        rw [hg₁_in x hxE hx₁]
        exact (tsum_eq_sum fun i hi ↦ by rw [hS_out_pou i hi, Complex.ofReal_zero, mul_zero]).symm
      have hsum3 : ∑ i ∈ S, ∑ j ∈ S₂, czCrossPoly n s W₁ W₂ f i j x * (W₂.pou j x : ℂ) = 0 := by
        rw [Finset.sum_comm]
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        have hcr : ∑' i : W₁.idx, czCrossPoly n s W₁ W₂ f i j x =
            ∑ i ∈ S, czCrossPoly n s W₁ W₂ f i j x :=
          tsum_eq_sum fun i hi ↦ hS_out_cross i hi j hj
        rw [← Finset.sum_mul, ← hcr, tsum_czCrossPoly_eq_zero n s hsub W₁ W₂ f j x, zero_mul]
      rw [hsum1, hsum2, hsum3, add_zero]
    · -- `x ∈ Ω₁` and `x ∉ Ω₂`: cross terms vanish identically
      let S₁ : Finset W₁.idx := (W₁.overlap_five_finite x hx₁).toFinset
      have hS₁_out : ∀ i : W₁.idx, i ∉ S₁ → W₁.pou i x = 0 := fun i hi ↦
        W₁.pou_eq_zero_of_notMem i fun h ↦ hi ((W₁.overlap_five_finite x hx₁).mem_toFinset.mpr
          (Metric.ball_subset_ball (by linarith [W₁.radius_pos i]) h))
      have hcross0 : ∀ i : W₁.idx,
          ∑' j : W₂.idx, czCrossPoly n s W₁ W₂ f i j x * (W₂.pou j x : ℂ) = 0 := fun i ↦ by
        have hz : ∀ j : W₂.idx, czCrossPoly n s W₁ W₂ f i j x * (W₂.pou j x : ℂ) = 0 := fun j ↦ by
          rw [W₂.pou_eq_zero_of_notMem j fun h ↦ hx₂ (W₂.ball_two_subset j h),
            Complex.ofReal_zero, mul_zero]
        simp [hz]
      have hA_eq : ∀ i : W₁.idx,
          czAtomicPiece n s W₁ W₂ f g₂ E i x =
            (g₂ x - czPoly n s W₁ f i x) * (W₁.pou i x : ℂ) := fun i ↦ by
        rw [czAtomicPiece_of_notMem_E W₁ W₂ f g₂ E i hxE, hcross0 i, add_zero]
      simp_rw [hA_eq]
      rw [tsum_eq_sum (fun i hi ↦ by rw [hS₁_out i hi, Complex.ofReal_zero, mul_zero])]
      simp_rw [sub_mul]
      rw [Finset.sum_sub_distrib]
      have hsum1 : ∑ i ∈ S₁, g₂ x * (W₁.pou i x : ℂ) = g₂ x := by
        have hpou : ∑' i : W₁.idx, W₁.pou i x = ∑ i ∈ S₁, W₁.pou i x := tsum_eq_sum hS₁_out
        rw [← Finset.mul_sum, ← Complex.ofReal_sum, ← hpou,
          W₁.tsum_pou_eq_one hx₁, Complex.ofReal_one, mul_one]
      have hsum2 : ∑ i ∈ S₁, czPoly n s W₁ f i x * (W₁.pou i x : ℂ) = g₁ x := by
        rw [hg₁_in x hxE hx₁]
        exact (tsum_eq_sum fun i hi ↦ by rw [hS₁_out i hi, Complex.ofReal_zero, mul_zero]).symm
      rw [hsum1, hsum2]
  · -- `x ∉ Ω₁`: every term is zero and `g₂ x = g₁ x`
    have hx₂ : x ∉ Ω₂ := fun h ↦ hx₁ (hsub h)
    have hA0 : ∀ i : W₁.idx, czAtomicPiece n s W₁ W₂ f g₂ E i x = 0 := fun i ↦ by
      have hp1 : W₁.pou i x = 0 :=
        W₁.pou_eq_zero_of_notMem i fun h ↦ hx₁ (W₁.ball_two_subset i h)
      have hp2 : ∀ j : W₂.idx, czCrossPoly n s W₁ W₂ f i j x * (W₂.pou j x : ℂ) = 0 := fun j ↦ by
        rw [W₂.pou_eq_zero_of_notMem j fun h ↦ hx₂ (W₂.ball_two_subset j h),
          Complex.ofReal_zero, mul_zero]
      rw [czAtomicPiece_of_notMem_E W₁ W₂ f g₂ E i hxE, hp1, Complex.ofReal_zero, mul_zero,
        zero_add]
      simp [hp2]
    simp [hA0, hg_compl x hxE hx₁]

private lemma tsum_integral_czAtomicPiece_mul_schwartz {n s N : ℕ} {f : TemperedDist n}
    {lam₁ lam₂ : ℝ} (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂) (hlam₁₂ : lam₁ ≤ lam₂)
    (W₁ : WhitneyCover n (grandLevelSet n N f lam₁))
    (W₂ : WhitneyCover n (grandLevelSet n N f lam₂))
    (hΩ₁ : HomogeneousGroup.haarMeasure (CRHeisenberg n) (grandLevelSet n N f lam₁) < ⊤)
    (hΩ₂ : HomogeneousGroup.haarMeasure (CRHeisenberg n) (grandLevelSet n N f lam₂) < ⊤)
    {g₁ g₂ : CRHeisenberg n → ℂ}
    (hg₁ : MemLp g₁ 2 (HomogeneousGroup.haarMeasure (CRHeisenberg n)))
    (hg₂ : MemLp g₂ 2 (HomogeneousGroup.haarMeasure (CRHeisenberg n)))
    (hrep₁ : ∀ ψ : SchwartzSpace n,
      czGoodDist n s N hlam₁ W₁ hΩ₁ ψ =
        ∫ x : CRHeisenberg n, g₁ x * schwartzEval ψ x
          ∂HomogeneousGroup.haarMeasure (CRHeisenberg n))
    (hrep₂ : ∀ ψ : SchwartzSpace n,
      czGoodDist n s N hlam₂ W₂ hΩ₂ ψ =
        ∫ x : CRHeisenberg n, g₂ x * schwartzEval ψ x
          ∂HomogeneousGroup.haarMeasure (CRHeisenberg n))
    {E : Set (CRHeisenberg n)} (hE : HomogeneousGroup.haarMeasure (CRHeisenberg n) E = 0)
    {M : ℝ} (hM_nn : 0 ≤ M)
    (hM_bnd : ∀ (i : W₁.idx) (x : CRHeisenberg n),
      ‖czAtomicPiece n s W₁ W₂ f g₂ E i x‖ ≤ M)
    (hg₁_in : ∀ x ∉ E, x ∈ grandLevelSet n N f lam₁ →
      g₁ x = ∑' i : W₁.idx, czPoly n s W₁ f i x * (W₁.pou i x : ℂ))
    (hg_compl : ∀ x ∉ E, x ∉ grandLevelSet n N f lam₁ → g₂ x = g₁ x)
    (φ : SchwartzSpace n) :
    ∑' i : W₁.idx, ∫ x : CRHeisenberg n,
        czAtomicPiece n s W₁ W₂ f g₂ E i x * schwartzEval φ x
          ∂HomogeneousGroup.haarMeasure (CRHeisenberg n) =
      czGoodDist n s N hlam₂ W₂ hΩ₂ φ - czGoodDist n s N hlam₁ W₁ hΩ₁ φ := by
  let μ := HomogeneousGroup.haarMeasure (CRHeisenberg n)
  have hsub : grandLevelSet n N f lam₂ ⊆ grandLevelSet n N f lam₁ :=
    grandLevelSet_antitone f hlam₁₂
  let Mφ : ℝ := heisenbergSchwartzNorm n 0 φ
  have hMφ_nn : 0 ≤ Mφ := heisenbergSchwartzNorm_nonneg n 0 φ
  have hF_meas : ∀ i : W₁.idx,
      AEStronglyMeasurable (fun x ↦ czAtomicPiece n s W₁ W₂ f g₂ E i x * schwartzEval φ x) μ :=
    fun i ↦ (aestronglyMeasurable_czAtomicPiece W₁ W₂ f hg₂.aestronglyMeasurable hE i).mul
      (continuous_schwartzEval φ).aestronglyMeasurable
  have hF_sum_lt_top :
      ∑' i : W₁.idx, ∫⁻ x : CRHeisenberg n,
        ‖czAtomicPiece n s W₁ W₂ f g₂ E i x * schwartzEval φ x‖ₑ ∂μ < ⊤ := by
    have hterm : ∀ i : W₁.idx,
        ∫⁻ x : CRHeisenberg n,
            ‖czAtomicPiece n s W₁ W₂ f g₂ E i x * schwartzEval φ x‖ₑ ∂μ ≤
          ENNReal.ofReal (M * Mφ) * μ (Metric.ball (W₁.center i) (9 * W₁.radius i)) := fun i ↦ by
      calc ∫⁻ x : CRHeisenberg n,
              ‖czAtomicPiece n s W₁ W₂ f g₂ E i x * schwartzEval φ x‖ₑ ∂μ
          ≤ ∫⁻ x : CRHeisenberg n,
              (Metric.ball (W₁.center i) (9 * W₁.radius i)).indicator
                (fun _ ↦ ENNReal.ofReal (M * Mφ)) x ∂μ := by
            refine lintegral_mono fun x ↦ ?_
            by_cases hx : x ∈ Metric.ball (W₁.center i) (9 * W₁.radius i)
            · rw [Set.indicator_of_mem hx, ← ofReal_norm]
              refine ENNReal.ofReal_le_ofReal ?_
              rw [norm_mul]
              exact mul_le_mul (hM_bnd i x)
                (norm_schwartzEval_le_heisenbergSchwartzNorm n 0 φ x)
                (norm_nonneg _) hM_nn
            · rw [Set.indicator_of_notMem hx,
                czAtomicPiece_eq_zero_of_notMem hsub W₁ W₂ f g₂ E i hx]
              simp
        _ = ENNReal.ofReal (M * Mφ) * μ (Metric.ball (W₁.center i) (9 * W₁.radius i)) :=
            lintegral_indicator_const Metric.isOpen_ball.measurableSet _
    calc ∑' i : W₁.idx, ∫⁻ x : CRHeisenberg n,
            ‖czAtomicPiece n s W₁ W₂ f g₂ E i x * schwartzEval φ x‖ₑ ∂μ
        ≤ ∑' i : W₁.idx, ENNReal.ofReal (M * Mφ) *
            μ (Metric.ball (W₁.center i) (9 * W₁.radius i)) :=
          tsum_le_tsum hterm
      _ = ENNReal.ofReal (M * Mφ) *
            ∑' i : W₁.idx, μ (Metric.ball (W₁.center i) (9 * W₁.radius i)) :=
          ENNReal.tsum_mul_left
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top
          (tsum_measure_ball_scale_lt_top W₁ hΩ₁ (by norm_num))
  rw [← integral_tsum hF_meas hF_sum_lt_top.ne]
  have hae : (fun x ↦ ∑' i : W₁.idx, czAtomicPiece n s W₁ W₂ f g₂ E i x * schwartzEval φ x) =ᵐ[μ]
      fun x ↦ g₂ x * schwartzEval φ x - g₁ x * schwartzEval φ x := by
    filter_upwards [compl_mem_ae_iff.mpr hE] with x hxE
    rw [tsum_mul_right,
      tsum_czAtomicPiece_eq_sub hsub W₁ W₂ f g₁ g₂ E hg₁_in hg_compl hxE, sub_mul]
  have hint_g2 : Integrable (fun x ↦ g₂ x * schwartzEval φ x) μ :=
    hg₂.integrable_mul (memLp_two_schwartzEval φ)
  have hint_g1 : Integrable (fun x ↦ g₁ x * schwartzEval φ x) μ :=
    hg₁.integrable_mul (memLp_two_schwartzEval φ)
  rw [integral_congr_ae hae, integral_sub hint_g2 hint_g1, ← hrep₂ φ, ← hrep₁ φ]

end AtomicPiece

/-! ### 3. Main Theorem: Folland–Stein Atomic Decomposition of $H^p(\mathbb{H}^n)$ -/

section MainTheorem

/-- Full proof of the Folland–Stein atomic decomposition of $H^p(\mathbb{H}^n)$ ($0 < p \le 1$)
under standard Lean axioms, assembled from the dyadic Calderón–Zygmund decompositions of
`PaperLib.Analysis.HarmonicAnalysis.HomogeneousHardy.CalderonZygmund`. -/
theorem follandStein_atomicDecomposition_aux (n : ℕ) {p : ℝ} {s : ℤ}
    (hp0 : 0 < p) (hp1 : p ≤ 1)
    (hs : Int.floor ((homogDim n : ℝ) * (1 / p - 1)) ≤ s) :
    ∃ C > 0, ∀ (f : TemperedDist n), MemHardySpace n p f →
      ∃ (β : ℕ → ℂ) (x₀ : ℕ → CRHeisenberg n) (R : ℕ → ℝ) (a : ℕ → CRHeisenberg n → ℂ)
        (ha : ∀ k, IsAtom n p ⊤ s (x₀ k) (R k) (a k)),
        HasSum (fun k ↦ β k • toTemperedDistOfIntegrable (a k) (ha k).integrable) f ∧
        Summable (fun k ↦ ‖β k‖ ^ p) ∧
        (∑' k : ℕ, ‖β k‖ ^ p) ^ (1 / p) ≤ C * hardyQuasiNorm n p f := by
  let μ := HomogeneousGroup.haarMeasure (CRHeisenberg n)
  let N := hardySchwartzOrder n p
  let Q := homogDim n
  have hadm : IsAdmissibleTriple n p ⊤ s :=
    ⟨hp0, hp1, le_top, (ENNReal.ofReal_lt_top).ne, hs⟩
  have hs_nn : 0 ≤ s := hadm.s_nonneg
  let s₀ : ℕ := s.toNat
  have hs₀_cast : (s₀ : ℤ) = s := Int.toNat_of_nonneg hs_nn
  have hs₀_ineq : Int.floor ((Q : ℝ) * (1 / p - 1)) ≤ (s₀ : ℤ) := hs₀_cast.symm ▸ hs
  -- Universal constants depending only on `(n, p, s)`
  obtain ⟨Cg, hCg, hCg_good⟩ := exists_czGoodFun n s₀ hp0 hp1
  obtain ⟨Cp, hCp, hCp_poly⟩ := exists_czPoly_norm_bound n s₀ N
  obtain ⟨Cc, hCc, hCc_cross⟩ := exists_czCrossPoly_norm_bound n s₀ N
  let CA : ℝ := 2 * max Cg Cp + Cp + 2 * Cc
  have hCA_pos : 0 < CA := by
    have : 0 < max Cg Cp := lt_of_lt_of_le hCg (le_max_left _ _)
    dsimp [CA]; positivity
  have h2p_gt1 : (1 : ℝ) < (2 : ℝ) ^ p := Real.one_lt_rpow one_lt_two hp0
  let Clc : ℝ := (2 : ℝ) ^ p / ((2 : ℝ) ^ p - 1)
  have hClc_pos : 0 < Clc := div_pos (by positivity) (sub_pos.mpr h2p_gt1)
  let C : ℝ := CA * ((36 : ℝ) ^ Q * Clc) ^ (1 / p)
  have hC_pos : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hC_pos, fun f hf ↦ ?_⟩
  -- Dyadic levels, Whitney covers, and good functions
  let lam : ℤ → ℝ := fun k ↦ (2 : ℝ) ^ k
  have hlam_pos : ∀ k : ℤ, 0 < lam k := fun k ↦ zpow_pos two_pos k
  have hlam_succ : ∀ k : ℤ, lam (k + 1) = 2 * lam k := fun k ↦ by
    dsimp [lam]; rw [zpow_add_one₀ two_ne_zero, mul_comm]
  have hlam_le : ∀ k : ℤ, lam k ≤ lam (k + 1) := fun k ↦ by
    rw [hlam_succ k]; linarith [hlam_pos k]
  let Ω : ℤ → Set (CRHeisenberg n) := fun k ↦ grandLevelSet n N f (lam k)
  have hΩ_lt : ∀ k : ℤ, μ (Ω k) < ⊤ := fun k ↦ measure_grandLevelSet_lt_top hf (hlam_pos k)
  have hΩ_sub : ∀ k : ℤ, Ω (k + 1) ⊆ Ω k := fun k ↦ grandLevelSet_antitone f (hlam_le k)
  let W : ∀ k : ℤ, WhitneyCover n (Ω k) := fun k ↦
    (exists_whitneyCover n (isOpen_grandLevelSet n N f (lam k))
      (compl_grandLevelSet_nonempty hf (hlam_pos k))).some
  let gChoice : ∀ k : ℤ, { g₀ : CRHeisenberg n → ℂ //
      MemLp g₀ 2 μ ∧
      eLpNorm g₀ 2 μ ≤
        ENNReal.ofReal (Cg * lam k ^ (1 - p / 2) * hardyQuasiNorm n p f ^ (p / 2)) ∧
      (∀ ψ : SchwartzSpace n,
        czGoodDist n s₀ N (hlam_pos k) (W k) (hΩ_lt k) ψ =
          ∫ x : CRHeisenberg n, g₀ x * schwartzEval ψ x ∂μ) ∧
      (∀ᵐ x ∂μ, x ∈ Ω k → g₀ x = ∑' i : (W k).idx, czPoly n s₀ (W k) f i x * ((W k).pou i x : ℂ)) ∧
      (∀ᵐ x ∂μ, x ∉ Ω k → ‖g₀ x‖ ≤ Cg * lam k) } := fun k ↦
    Classical.indefiniteDescription _ (hCg_good hf (hlam_pos k) (W k))
  let g₀ : ℤ → CRHeisenberg n → ℂ := fun k ↦ (gChoice k).1
  have hg₀_mem : ∀ k : ℤ, MemLp (g₀ k) 2 μ := fun k ↦ (gChoice k).2.1
  have hg₀_rep : ∀ (k : ℤ) (ψ : SchwartzSpace n),
      czGoodDist n s₀ N (hlam_pos k) (W k) (hΩ_lt k) ψ =
        ∫ x : CRHeisenberg n, g₀ k x * schwartzEval ψ x ∂μ := fun k ↦ (gChoice k).2.2.2.1
  -- Collect all a.e. exceptional sets into a single countable-union null set `E`
  let E₁ : ℤ → Set (CRHeisenberg n) := fun k ↦
    {x | ¬ (x ∈ Ω k → g₀ k x = ∑' i : (W k).idx, czPoly n s₀ (W k) f i x * ((W k).pou i x : ℂ))}
  let E₂ : ℤ → Set (CRHeisenberg n) := fun k ↦
    {x | ¬ (x ∉ Ω k → ‖g₀ k x‖ ≤ Cg * lam k)}
  let E₃ : ℤ → Set (CRHeisenberg n) := fun k ↦
    {x | ¬ (x ∉ Ω k → g₀ (k + 1) x = g₀ k x)}
  have hE₁_null : ∀ k : ℤ, μ (E₁ k) = 0 := fun k ↦ ae_iff.mp (gChoice k).2.2.2.2.1
  have hE₂_null : ∀ k : ℤ, μ (E₂ k) = 0 := fun k ↦ ae_iff.mp (gChoice k).2.2.2.2.2
  have hE₃_null : ∀ k : ℤ, μ (E₃ k) = 0 := fun k ↦
    ae_iff.mp (czGoodFun_ae_eq_on_compl n s₀ N (hlam_pos k) (hlam_pos (k + 1)) (hlam_le k)
      (W k) (W (k + 1)) (hΩ_lt k) (hΩ_lt (k + 1)) (hg₀_mem k) (hg₀_mem (k + 1))
      (hg₀_rep k) (hg₀_rep (k + 1)))
  let E : Set (CRHeisenberg n) := ⋃ k : ℤ, (E₁ k ∪ E₂ k ∪ E₃ k)
  have hE_null : μ E = 0 := measure_iUnion_null fun k ↦
    measure_union_null (measure_union_null (hE₁_null k) (hE₂_null k)) (hE₃_null k)
  have hnotE_in : ∀ (k : ℤ) (x : CRHeisenberg n), x ∉ E → x ∈ Ω k →
      g₀ k x = ∑' i : (W k).idx, czPoly n s₀ (W k) f i x * ((W k).pou i x : ℂ) :=
    fun k x hxE hxΩ ↦ by
      have hnot1 : x ∉ E₁ k := fun h ↦ hxE (Set.mem_iUnion.mpr ⟨k, Or.inl (Or.inl h)⟩)
      exact not_not.mp hnot1 hxΩ
  have hnotE_out : ∀ (k : ℤ) (x : CRHeisenberg n), x ∉ E → x ∉ Ω k →
      ‖g₀ k x‖ ≤ Cg * lam k := fun k x hxE hxΩ ↦ by
    have hnot2 : x ∉ E₂ k := fun h ↦ hxE (Set.mem_iUnion.mpr ⟨k, Or.inl (Or.inr h)⟩)
    exact not_not.mp hnot2 hxΩ
  have hnotE_compl : ∀ (k : ℤ) (x : CRHeisenberg n), x ∉ E → x ∉ Ω k →
      g₀ (k + 1) x = g₀ k x := fun k x hxE hxΩ ↦ by
    have hnot3 : x ∉ E₃ k := fun h ↦ hxE (Set.mem_iUnion.mpr ⟨k, Or.inr h⟩)
    exact not_not.mp hnot3 hxΩ
  -- Sigma-indexed atomic pieces, normalized atoms, and coefficients
  let ι := Σ k : ℤ, (W k).idx
  let A : ι → CRHeisenberg n → ℂ := fun p ↦
    czAtomicPiece n s₀ (W p.1) (W (p.1 + 1)) f (g₀ (p.1 + 1)) E p.2
  let x₀_sig : ι → CRHeisenberg n := fun q ↦ (W q.1).center q.2
  let R_sig : ι → ℝ := fun q ↦ 9 * (W q.1).radius q.2
  have hR_pos : ∀ q : ι, 0 < R_sig q := fun q ↦ mul_pos (by norm_num) ((W q.1).radius_pos q.2)
  have hball_pos : ∀ q : ι, 0 < (μ (Metric.ball (1 : CRHeisenberg n) (R_sig q))).toReal :=
    fun q ↦ by
      have hpos : 0 < μ (Metric.ball (1 : CRHeisenberg n) (R_sig q)) :=
        Metric.isOpen_ball.measure_pos _ ⟨1, Metric.mem_ball_self (hR_pos q)⟩
      have hne : μ (Metric.ball (1 : CRHeisenberg n) (R_sig q)) ≠ ⊤ := by
        rw [haarMeasure_ball 1 (hR_pos q)]
        exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
          ((measure_mono Metric.ball_subset_closedBall).trans_lt
            (haarMeasure_closedBall_one_pos_and_ne_top n).2.lt_top).ne
      exact ENNReal.toReal_pos hpos.ne' hne
  let β_real : ι → ℝ := fun q ↦
    CA * lam q.1 * (μ (Metric.ball (1 : CRHeisenberg n) (R_sig q))).toReal ^ (1 / p)
  have hβ_pos : ∀ q : ι, 0 < β_real q := fun q ↦
    mul_pos (mul_pos hCA_pos (hlam_pos q.1)) (Real.rpow_pos_of_pos (hball_pos q) _)
  let β_sig : ι → ℂ := fun q ↦ (β_real q : ℂ)
  let a_sig : ι → CRHeisenberg n → ℂ := fun q x ↦ (β_sig q)⁻¹ * A q x
  have hA_bnd : ∀ (q : ι) (x : CRHeisenberg n), ‖A q x‖ ≤ CA * lam q.1 := fun q x ↦ by
    have h1 := norm_czAtomicPiece_le (W q.1) (W (q.1 + 1)) f (g₀ (q.1 + 1)) E hCg hCp hCc
      (hlam_pos q.1) (hlam_pos (q.1 + 1))
      (fun y hyE hyΩ ↦ hnotE_in (q.1 + 1) y hyE hyΩ)
      (fun y hyE hyΩ ↦ hnotE_out (q.1 + 1) y hyE hyΩ)
      (fun i y hy ↦ hCp_poly (hlam_pos q.1) (W q.1) i y hy)
      (fun j y hy ↦ hCp_poly (hlam_pos (q.1 + 1)) (W (q.1 + 1)) j y hy)
      (fun i j y hy ↦ hCc_cross (hlam_pos q.1) (hlam_le q.1) (W q.1) (W (q.1 + 1)) i j y hy)
      q.2 x
    refine h1.trans_eq ?_
    rw [hlam_succ q.1]
    dsimp [CA]; ring
  -- Verify `IsAtom` for every `q : ι`
  have ha_sig : ∀ q : ι, IsAtom n p ⊤ s (x₀_sig q) (R_sig q) (a_sig q) := fun q ↦ by
    refine IsAtom.of_bound_top hadm (hR_pos q) ?_ ?_ ?_ ?_
    · exact (aestronglyMeasurable_czAtomicPiece (W q.1) (W (q.1 + 1)) f
        (hg₀_mem (q.1 + 1)).aestronglyMeasurable hE_null q.2).const_mul _
    · intro x hx
      dsimp only [a_sig, A]
      rw [czAtomicPiece_eq_zero_of_notMem (hΩ_sub q.1) (W q.1) (W (q.1 + 1)) f
        (g₀ (q.1 + 1)) E q.2 hx, mul_zero]
    · intro x _
      dsimp only [a_sig, β_sig]
      rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (hβ_pos q).le]
      have hdiv : (β_real q)⁻¹ * (CA * lam q.1) =
          (μ (Metric.ball (1 : CRHeisenberg n) (R_sig q))).toReal ^ (-p⁻¹) := by
        dsimp only [β_real]
        rw [one_div, Real.rpow_neg (hball_pos q).le, mul_inv, mul_comm (CA * lam q.1)⁻¹,
          mul_assoc, inv_mul_cancel₀ (mul_pos hCA_pos (hlam_pos q.1)).ne', mul_one]
      calc (β_real q)⁻¹ * ‖A q x‖
          ≤ (β_real q)⁻¹ * (CA * lam q.1) :=
            mul_le_mul_of_nonneg_left (hA_bnd q x) (inv_nonneg.mpr (hβ_pos q).le)
        _ = (μ (Metric.ball (1 : CRHeisenberg n) (R_sig q))).toReal ^ (-p⁻¹) := hdiv
    · intro P hP
      have hvan := integral_czAtomicPiece_mul_poly (hlam_pos (q.1 + 1)) (hlam_le q.1)
        (W q.1) (W (q.1 + 1)) (hΩ_lt (q.1 + 1)) (hg₀_mem (q.1 + 1)) (hg₀_rep (q.1 + 1))
        hE_null hCc
        (fun i j y hy ↦ hCc_cross (hlam_pos q.1) (hlam_le q.1) (W q.1) (W (q.1 + 1)) i j y hy)
        q.2 hP
      have hrew : (fun x ↦ a_sig q x * P x) = fun x ↦ (β_sig q)⁻¹ * (A q x * P x) := by
        funext x; dsimp only [a_sig]; ring
      rw [hrew, integral_const_mul, hvan, mul_zero]
  -- `ℓ^p` coefficient bound over `ι` via `dyadic_layerCake`
  have hβ_rpow_eq : ∀ q : ι,
      ENNReal.ofReal (‖β_sig q‖ ^ p) =
        ENNReal.ofReal ((CA * lam q.1) ^ p) *
          μ (Metric.ball (x₀_sig q) (R_sig q)) := fun q ↦ by
    have hnorm_β : ‖β_sig q‖ = β_real q := by
      dsimp only [β_sig]; rw [Complex.norm_real, Real.norm_of_nonneg (hβ_pos q).le]
    rw [hnorm_β]
    dsimp only [β_real]
    rw [Real.mul_rpow (mul_pos hCA_pos (hlam_pos q.1)).le
        (Real.rpow_nonneg (hball_pos q).le _),
      ← Real.rpow_mul (hball_pos q).le, one_div_mul_cancel hp0.ne', Real.rpow_one,
      ENNReal.ofReal_mul (by positivity)]
    congr 1
    have hball_eq : μ (Metric.ball (1 : CRHeisenberg n) (R_sig q)) =
        μ (Metric.ball (x₀_sig q) (R_sig q)) := by
      rw [haarMeasure_ball 1 (hR_pos q), haarMeasure_ball (x₀_sig q) (hR_pos q)]
    have hne : μ (Metric.ball (1 : CRHeisenberg n) (R_sig q)) ≠ ⊤ := by
      rw [haarMeasure_ball 1 (hR_pos q)]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        ((measure_mono Metric.ball_subset_closedBall).trans_lt
          (haarMeasure_closedBall_one_pos_and_ne_top n).2.lt_top).ne
    rw [ENNReal.ofReal_toReal hne, hball_eq]
  have htsum_enn :
      ∑' q : ι, ENNReal.ofReal (‖β_sig q‖ ^ p) ≤
        ENNReal.ofReal (C ^ p * hardyQuasiNorm n p f ^ p) := by
    have hsigma : ∑' q : ι, ENNReal.ofReal (‖β_sig q‖ ^ p) =
        ∑' k : ℤ, ∑' i : (W k).idx, ENNReal.ofReal (‖β_sig ⟨k, i⟩‖ ^ p) :=
      tsum_sigma' _
    rw [hsigma]
    have hinner : ∀ k : ℤ,
        ∑' i : (W k).idx, ENNReal.ofReal (‖β_sig ⟨k, i⟩‖ ^ p) ≤
          ENNReal.ofReal (CA ^ p * (36 : ℝ) ^ Q) *
            (ENNReal.ofReal (lam k ^ p) * μ (Ω k)) := fun k ↦ by
      simp_rw [hβ_rpow_eq]
      rw [ENNReal.tsum_mul_left]
      have hscale : ∀ i : (W k).idx,
          μ (Metric.ball (x₀_sig ⟨k, i⟩) (R_sig ⟨k, i⟩)) =
            ENNReal.ofReal ((9 : ℝ) ^ Q) * μ (Metric.ball ((W k).center i) ((W k).radius i)) :=
        fun i ↦ by
          dsimp only [x₀_sig, R_sig]
          rw [haarMeasure_ball ((W k).center i) (mul_pos (by norm_num) ((W k).radius_pos i)),
            haarMeasure_ball ((W k).center i) ((W k).radius_pos i),
            mul_pow, ENNReal.ofReal_mul (by positivity), mul_assoc]
      simp_rw [hscale, ENNReal.tsum_mul_left]
      have hmul_pow : ENNReal.ofReal ((CA * lam k) ^ p) =
          ENNReal.ofReal (CA ^ p) * ENNReal.ofReal (lam k ^ p) := by
        rw [Real.mul_rpow hCA_pos.le (hlam_pos k).le, ENNReal.ofReal_mul (by positivity)]
      have h36 : (9 : ℝ) ^ Q * (4 : ℝ) ^ Q = (36 : ℝ) ^ Q := by
        rw [← mul_pow]; norm_num
      calc ENNReal.ofReal ((CA * lam k) ^ p) *
            (ENNReal.ofReal ((9 : ℝ) ^ Q) *
              ∑' i : (W k).idx, μ (Metric.ball ((W k).center i) ((W k).radius i)))
          ≤ ENNReal.ofReal ((CA * lam k) ^ p) *
              (ENNReal.ofReal ((9 : ℝ) ^ Q) *
                (ENNReal.ofReal ((4 : ℝ) ^ Q) * μ (Ω k))) := by
            gcongr; exact (W k).tsum_measure_ball_le
        _ = ENNReal.ofReal (CA ^ p * (36 : ℝ) ^ Q) *
              (ENNReal.ofReal (lam k ^ p) * μ (Ω k)) := by
            rw [hmul_pow, ← mul_assoc, ← mul_assoc,
              ENNReal.ofReal_mul (by positivity)]
            have h94 : ENNReal.ofReal ((9 : ℝ) ^ Q) * ENNReal.ofReal ((4 : ℝ) ^ Q) =
                ENNReal.ofReal ((36 : ℝ) ^ Q) := by
              rw [← ENNReal.ofReal_mul (by positivity), h36]
            rw [← h94]; ring
    calc ∑' k : ℤ, ∑' i : (W k).idx, ENNReal.ofReal (‖β_sig ⟨k, i⟩‖ ^ p)
        ≤ ∑' k : ℤ, ENNReal.ofReal (CA ^ p * (36 : ℝ) ^ Q) *
            (ENNReal.ofReal (lam k ^ p) * μ (Ω k)) :=
          tsum_le_tsum hinner
      _ = ENNReal.ofReal (CA ^ p * (36 : ℝ) ^ Q) *
            ∑' k : ℤ, ENNReal.ofReal (lam k ^ p) * μ (Ω k) := ENNReal.tsum_mul_left
      _ ≤ ENNReal.ofReal (CA ^ p * (36 : ℝ) ^ Q) *
            ENNReal.ofReal (Clc * hardyQuasiNorm n p f ^ p) := by
          gcongr; exact dyadic_layerCake n hp0 hf
      _ = ENNReal.ofReal (C ^ p * hardyQuasiNorm n p f ^ p) := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          congr 1
          have hCp_eq : C ^ p = CA ^ p * ((36 : ℝ) ^ Q * Clc) := by
            dsimp only [C]
            rw [Real.mul_rpow hCA_pos.le (by positivity),
              ← Real.rpow_mul (by positivity), one_div_mul_cancel hp0.ne', Real.rpow_one]
          rw [hCp_eq]; ring
  have hβ_sig_summ : Summable (fun q : ι ↦ ‖β_sig q‖ ^ p) := by
    have h1 := ENNReal.summable_toReal (f := fun q : ι ↦ ENNReal.ofReal (‖β_sig q‖ ^ p))
      (htsum_enn.trans_lt ENNReal.ofReal_lt_top).ne
    exact h1.congr fun q ↦ ENNReal.toReal_ofReal (by positivity)
  have hβ_sig_le : ∑' q : ι, ‖β_sig q‖ ^ p ≤ C ^ p * hardyQuasiNorm n p f ^ p := by
    have h1 : ENNReal.ofReal (∑' q : ι, ‖β_sig q‖ ^ p) ≤
        ENNReal.ofReal (C ^ p * hardyQuasiNorm n p f ^ p) := by
      rwa [ENNReal.ofReal_tsum_of_nonneg (fun q ↦ by positivity) hβ_sig_summ]
    exact (ENNReal.ofReal_le_ofReal_iff (by
      exact mul_nonneg (Real.rpow_nonneg hC_pos.le p)
        (Real.rpow_nonneg (hardyQuasiNorm_nonneg n p f) p))).mp h1
  -- Reindex `ι` into `ℕ`
  have hcount_ι : Countable ι := inferInstance
  obtain ⟨e, he⟩ := Countable.exists_injective_nat ι
  let β_nat : ℕ → ℂ := Function.extend e β_sig (fun _ ↦ 0)
  let x₀_nat : ℕ → CRHeisenberg n := Function.extend e x₀_sig (fun _ ↦ 1)
  let R_nat : ℕ → ℝ := Function.extend e R_sig (fun _ ↦ 1)
  let a_nat : ℕ → CRHeisenberg n → ℂ := Function.extend e a_sig (fun _ _ ↦ 0)
  have hzero_atom : IsAtom n p ⊤ s (1 : CRHeisenberg n) 1 (fun _ ↦ 0) :=
    IsAtom.of_bound_top hadm zero_lt_one aestronglyMeasurable_const (fun _ _ ↦ rfl)
      (fun _ _ ↦ by rw [norm_zero]; exact Real.rpow_nonneg ENNReal.toReal_nonneg _)
      (fun _ _ ↦ by simp)
  have ha_nat : ∀ m : ℕ, IsAtom n p ⊤ s (x₀_nat m) (R_nat m) (a_nat m) := fun m ↦ by
    by_cases hm : ∃ q : ι, e q = m
    · obtain ⟨q, rfl⟩ := hm
      dsimp only [x₀_nat, R_nat, a_nat]
      rw [he.extend_apply x₀_sig _ q, he.extend_apply R_sig _ q, he.extend_apply a_sig _ q]
      exact ha_sig q
    · dsimp only [x₀_nat, R_nat, a_nat]
      rw [Function.extend_apply' x₀_sig _ m hm, Function.extend_apply' R_sig _ m hm,
        Function.extend_apply' a_sig _ m hm]
      exact hzero_atom
  have hβ_nat_apply : ∀ q : ι, β_nat (e q) = β_sig q := fun q ↦ he.extend_apply β_sig _ q
  have hβ_nat_out : ∀ m : ℕ, m ∉ Set.range e → β_nat m = 0 := fun m hm ↦
    Function.extend_apply' β_sig _ m hm
  have hβ_nat_summ : Summable (fun m : ℕ ↦ ‖β_nat m‖ ^ p) := by
    rw [← he.summable_iff (f := fun m ↦ ‖β_nat m‖ ^ p)]
    · exact hβ_sig_summ.congr fun q ↦ by simp [hβ_nat_apply q]
    · intro m hm; rw [hβ_nat_out m hm, norm_zero, Real.zero_rpow hp0.ne']
  have hβ_nat_tsum : ∑' m : ℕ, ‖β_nat m‖ ^ p = ∑' q : ι, ‖β_sig q‖ ^ p := by
    have hsupp : Function.support (fun m : ℕ ↦ ‖β_nat m‖ ^ p) ⊆ Set.range e := fun m hm ↦ by
      by_contra hnot
      exact hm (by dsimp only; rw [hβ_nat_out m hnot, norm_zero, Real.zero_rpow hp0.ne'])
    simpa [hβ_nat_apply] using (he.tsum_eq hsupp).symm
  -- Unconditional convergence in `TemperedDist n` to `f`
  obtain ⟨f', hf'⟩ := hasSum_toTemperedDist_of_atoms hadm ha_nat hβ_nat_summ
  have hf'_eq : f' = f := by
    ext φ
    have heval : f' φ = ∑' m : ℕ,
        β_nat m * toTemperedDistOfIntegrable (a_nat m) (ha_nat m).integrable φ := by
      rw [← hf'.tsum_eq, toTemperedDist_tsum_apply hadm ha_nat hβ_nat_summ φ]
    rw [heval]
    have hterm_eq : ∀ q : ι,
        β_nat (e q) * toTemperedDistOfIntegrable (a_nat (e q)) (ha_nat (e q)).integrable φ =
          ∫ x : CRHeisenberg n, A q x * schwartzEval φ x ∂μ := fun q ↦ by
      rw [toTemperedDistOfIntegrable_apply, hβ_nat_apply q, ← integral_const_mul]
      refine integral_congr_ae (.of_forall fun x ↦ ?_)
      dsimp only
      have ha_eq : a_nat (e q) x = (β_sig q)⁻¹ * A q x := by
        have := he.extend_apply a_sig (fun _ _ ↦ 0) q
        exact congrFun this x
      rw [ha_eq]
      have hne : β_sig q ≠ 0 := Complex.ofReal_ne_zero.mpr (hβ_pos q).ne'
      field_simp [hne]
    have hsupp_φ : Function.support (fun m : ℕ ↦
        β_nat m * toTemperedDistOfIntegrable (a_nat m) (ha_nat m).integrable φ) ⊆ Set.range e :=
      fun m hm ↦ by
        by_contra hnot
        exact hm (by dsimp only; rw [hβ_nat_out m hnot, zero_mul])
    rw [← he.tsum_eq hsupp_φ]
    simp_rw [hterm_eq]
    -- Absolute summability over `ι` to apply `Summable.tsum_sigma'` and `tsum_int_sub_succ_eq`
    have hsumm_nat_φ := summable_atom_schwartz_pairing hadm ha_nat hβ_nat_summ φ
    have hsumm_sig_φ : Summable (fun q : ι ↦
        ∫ x : CRHeisenberg n, A q x * schwartzEval φ x ∂μ) := by
      have h1 := hsumm_nat_φ.comp_injective he
      exact h1.congr hterm_eq
    have hsumm_sig_norm : Summable (fun q : ι ↦
        ‖∫ x : CRHeisenberg n, A q x * schwartzEval φ x ∂μ‖) := by
      obtain ⟨Cpair, hCpair, hpair⟩ := exists_atom_schwartz_pairing_const n hadm
      have hβ1_nat : Summable (fun m : ℕ ↦ ‖β_nat m‖) :=
        summable_norm_of_summable_norm_rpow hp0 hp1 hβ_nat_summ
      have hβ1_sig : Summable (fun q : ι ↦ ‖β_sig q‖) :=
        (hβ1_nat.comp_injective he).congr fun q ↦ by simp [hβ_nat_apply q]
      refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun q ↦ ?_)
        (hβ1_sig.mul_right (Cpair * heisenbergSchwartzNorm n (s.toNat + 1) φ))
      rw [← hterm_eq q, norm_mul, hβ_nat_apply q]
      exact mul_le_mul_of_nonneg_left (hpair (ha_nat (e q)) φ) (norm_nonneg _)
    have htsum_sigma : ∑' q : ι, ∫ x : CRHeisenberg n, A q x * schwartzEval φ x ∂μ =
        ∑' k : ℤ, ∑' i : (W k).idx, ∫ x : CRHeisenberg n, A ⟨k, i⟩ x * schwartzEval φ x ∂μ :=
      hsumm_sig_φ.tsum_sigma' (fun k ↦ hsumm_sig_φ.comp_injective sigma_mk_injective)
    rw [htsum_sigma]
    let G : ℤ → ℂ := fun k ↦ czGoodDist n s₀ N (hlam_pos k) (W k) (hΩ_lt k) φ
    have hlevel : ∀ k : ℤ,
        ∑' i : (W k).idx, ∫ x : CRHeisenberg n, A ⟨k, i⟩ x * schwartzEval φ x ∂μ =
          G (k + 1) - G k := fun k ↦
      tsum_integral_czAtomicPiece_mul_schwartz (hlam_pos k) (hlam_pos (k + 1)) (hlam_le k)
        (W k) (W (k + 1)) (hΩ_lt k) (hΩ_lt (k + 1)) (hg₀_mem k) (hg₀_mem (k + 1))
        (hg₀_rep k) (hg₀_rep (k + 1)) hE_null (mul_pos hCA_pos (hlam_pos k)).le
        (fun i x ↦ hA_bnd ⟨k, i⟩ x) (fun x hxE hxΩ ↦ hnotE_in k x hxE hxΩ)
        (fun x hxE hxΩ ↦ hnotE_compl k x hxE hxΩ) φ
    simp_rw [hlevel]
    have hsumm_G : Summable (fun k : ℤ ↦ G (k + 1) - G k) := by
      have hnorm_G : Summable (fun k : ℤ ↦ ∑' i : (W k).idx,
          ‖∫ x : CRHeisenberg n, A ⟨k, i⟩ x * schwartzEval φ x ∂μ‖) :=
        hsumm_sig_norm.sigma
      refine Summable.of_norm_bounded hnorm_G fun k ↦ ?_
      rw [← hlevel k]
      exact norm_tsum_le_tsum_norm (hsumm_sig_norm.comp_injective sigma_mk_injective)
    have hG_top : Tendsto G atTop (𝓝 (f φ)) := by
      have hb_top := tendsto_czBadSum_atTop n s₀ hp0 hs₀_ineq hf W φ
      have hsub_t := tendsto_const_nhds (x := f φ) |>.sub hb_top
      rw [sub_zero] at hsub_t
      exact hsub_t.congr fun k ↦ (czGoodDist_apply n s₀ N (hlam_pos k) (W k) (hΩ_lt k) φ).symm
    have hG_bot : Tendsto G atBot (𝓝 0) := tendsto_czGoodDist_atBot n s₀ hp0 hp1 hf W φ
    exact tsum_int_sub_succ_eq hsumm_G hG_top hG_bot
  refine ⟨β_nat, x₀_nat, R_nat, a_nat, ha_nat, hf'_eq ▸ hf', hβ_nat_summ, ?_⟩
  rw [hβ_nat_tsum]
  have htsum_nn : 0 ≤ ∑' q : ι, ‖β_sig q‖ ^ p :=
    tsum_nonneg fun q ↦ Real.rpow_nonneg (norm_nonneg _) p
  calc (∑' q : ι, ‖β_sig q‖ ^ p) ^ (1 / p)
      ≤ (C ^ p * hardyQuasiNorm n p f ^ p) ^ (1 / p) :=
        Real.rpow_le_rpow htsum_nn hβ_sig_le (by positivity)
    _ = C * hardyQuasiNorm n p f := by
        rw [Real.mul_rpow (Real.rpow_nonneg hC_pos.le p)
            (Real.rpow_nonneg (hardyQuasiNorm_nonneg n p f) p),
          ← Real.rpow_mul hC_pos.le, ← Real.rpow_mul (hardyQuasiNorm_nonneg n p f),
          mul_one_div_cancel hp0.ne', Real.rpow_one, Real.rpow_one]

end MainTheorem

end PaperLib.CRHeisenberg
