module

public import PaperLib.Probability.FunctionalLimit.MartingaleFCLT.Convergence
public import Mathlib.Probability.ProductMeasure
public import TauCeti.Probability.Distributions.Rademacher.Basic

import Mathlib.MeasureTheory.SpecificCodomains.Pi
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Independence.InfinitePi

/-!
# Donsker's Invariance Principle for the Rademacher Random Walk

Specializes Touati's multivariate martingale functional central limit theorem
(`PaperLib.ProbabilityTheory.tendstoInDistribution_martingale_fclt`) to the one-dimensional
symmetric Rademacher random walk on `(ℕ → ℝ, Measure.infinitePi fun _ : ℕ ↦ rademacherMeasure)`,
establishing Donsker's invariance principle in `SkorokhodSpace (EuclideanSpace ℝ (Fin 1))`
under standard Lean axioms.

## Main results

* `PaperLib.ProbabilityTheory.tendstoInDistribution_rademacherWalk_martingaleFCLT`: Donsker's
  invariance principle for the rescaled 1D i.i.d. Rademacher random walk.

## References

* P. Hall and C. C. Heyde, *Martingale Limit Theory and Its Application*, Academic Press,
  New York, 1980, doi:10.1016/c2013-0-10818-5.
* J. Jacod and A. N. Shiryaev, *Limit Theorems for Stochastic Processes*, 2nd ed.,
  Springer-Verlag, Berlin, 2003, doi:10.1007/978-3-662-05265-5.
* A. Touati, *On the functional convergence in distribution of sequences of semimartingales to a
  mixture of Brownian motions*, Theory Probab. Appl. 36(4):752–771, 1992,
  doi:10.1137/1136090.

## Tags

Donsker invariance principle, Rademacher random walk, Brownian motion, martingale functional
central limit theorem, Skorokhod space
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Matrix NNReal Topology

namespace PaperLib.ProbabilityTheory

private lemma measureReal_eq_zero_of_ae_notMem {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (P : Measure Ω) {s : Set Ω} (hs : ∀ᵐ ω ∂P, ω ∉ s) :
    P.real s = 0 := by
  have hnull : P s = 0 := by simpa using ae_iff.mp hs
  simp [Measure.real, hnull]

/-- **Donsker's invariance principle for the 1D i.i.d. Rademacher random walk**: on the product
probability space `(ℕ → ℝ, Measure.infinitePi fun _ ↦ TauCeti.Probability.rademacherMeasure)`, the
rescaled càdlàg random walk paths `t ↦ n^(-1/2) * ∑ i < ⌊n * t⌋, ω i` converge in distribution in
`SkorokhodSpace (EuclideanSpace ℝ (Fin 1))` to a continuous centered Gaussian process `G`
starting at `0` with covariance `Vlim s a b = (s : ℝ)` for `s ≤ t`. -/
theorem tendstoInDistribution_rademacherWalk_martingaleFCLT :
    let M : ℕ → (ℕ → ℝ) → EuclideanSpace ℝ (Fin 1) :=
      fun k ω ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ ∑ i ∈ Finset.range k, ω i)
    let V : ℕ → Matrix (Fin 1) (Fin 1) ℝ :=
      fun n ↦ Matrix.of fun _ _ ↦ 1 / Real.sqrt n
    let τ : ℝ≥0 → ℕ := fun t ↦ ⌊(t : ℝ)⌋₊
    let Vlim : ℝ≥0 → Matrix (Fin 1) (Fin 1) ℝ :=
      fun t ↦ Matrix.of fun _ _ ↦ (t : ℝ)
    ∃ (Ω' : Type) (_ : MeasurableSpace Ω') (P' : Measure Ω') (_ : IsProbabilityMeasure P')
      (G : Ω' → C(ℝ≥0, EuclideanSpace ℝ (Fin 1))),
      Measurable G ∧
      (∀ ω', G ω' 0 = 0) ∧
      IsGaussianProcess (fun t ω' ↦ G ω' t) P' ∧
      (∀ t : ℝ≥0, ∫ ω', G ω' t ∂P' = 0) ∧
      (∀ (s t : ℝ≥0) (a b : Fin 1), s ≤ t →
        ∫ ω', G ω' s a * G ω' t b ∂P' = Vlim s a b) ∧
      TendstoInDistribution
        (fun n ↦ rescaledMartingalePath (V n) M τ
          (fun _ _ h ↦ Nat.floor_mono (NNReal.coe_le_coe.mpr h))
          (fun t ↦ Filter.mem_of_superset (Ioo_mem_nhdsGT
            (by exact_mod_cast Nat.lt_floor_add_one (t : ℝ) :
              t < ⟨(⌊(t : ℝ)⌋₊ : ℝ) + 1, by positivity⟩)) fun s hs ↦
            (Nat.floor_eq_iff s.coe_nonneg).mpr
              ⟨(Nat.floor_le t.coe_nonneg).trans (NNReal.coe_le_coe.mpr hs.1.le),
                by exact_mod_cast hs.2⟩) n)
        atTop (fun ω' ↦ SkorokhodSpace.ofContinuous (G ω'))
        (fun _ ↦ Measure.infinitePi fun _ : ℕ ↦ TauCeti.Probability.rademacherMeasure) P' := by
  intro M V τ Vlim
  -- Step 1: Set up the product Rademacher space, coordinate moments, and natural filtration.
  let Ω := ℕ → ℝ
  let P : Measure Ω := Measure.infinitePi fun _ ↦ TauCeti.Probability.rademacherMeasure
  let ℱ : Filtration ℕ inferInstance :=
    { seq := fun k ↦ ⨆ i < k, MeasurableSpace.comap (fun ω : Ω ↦ ω i) inferInstance
      mono' := fun _ _ hle ↦ iSup₂_mono' fun i hi ↦ ⟨i, hi.trans_le hle, le_rfl⟩
      le' := fun _ ↦ iSup₂_le fun i _ ↦ (measurable_pi_apply i).comap_le }
  have hP_prob : IsProbabilityMeasure P := by dsimp only [P]; infer_instance
  have hind : iIndepFun (fun i (ω : Ω) ↦ ω i) P :=
    iIndepFun_infinitePi (P := fun _ ↦ TauCeti.Probability.rademacherMeasure)
      (X := fun _ x ↦ x) fun _ ↦ measurable_id
  have hlaw (i : ℕ) : HasLaw (fun ω : Ω ↦ ω i) TauCeti.Probability.rademacherMeasure P :=
    ⟨(measurable_pi_apply i).aemeasurable, Measure.infinitePi_map_eval _ i⟩
  have hae_bnd (i : ℕ) : ∀ᵐ ω ∂P, |ω i| ≤ 1 := by
    have hpm :=
      TauCeti.Probability.ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure (hlaw i).map_eq
    filter_upwards [hpm] with ω hω; rcases hω with h | h <;> simp [h]
  have hL2_coord (i : ℕ) : MemLp (fun ω : Ω ↦ ω i) 2 P :=
    MemLp.of_bound (measurable_pi_apply i).aestronglyMeasurable 1 (hae_bnd i)
  have hmean_coord (i : ℕ) : ∫ ω, ω i ∂P = 0 :=
    (hlaw i).integral_eq.trans TauCeti.Probability.integral_id_rademacherMeasure
  have hsq_coord (i : ℕ) : ∫ ω, (ω i) ^ 2 ∂P = 1 := by
    have hv := (hlaw i).variance_eq.trans TauCeti.Probability.variance_id_rademacherMeasure
    rw [variance_eq_sub (hL2_coord i), hmean_coord i] at hv
    dsimp only [Pi.pow_apply] at hv
    linarith [show (0 : ℝ) ^ 2 = 0 by norm_num]
  have hind_ℱ (k : ℕ) :
      Indep (MeasurableSpace.comap (fun ω : Ω ↦ ω k) inferInstance) (ℱ k) P := by
    suffices Indep (⨆ i ∈ ({k} : Set ℕ), MeasurableSpace.comap (fun ω : Ω ↦ ω i) inferInstance)
        (⨆ i ∈ {i | i < k}, MeasurableSpace.comap (fun ω : Ω ↦ ω i) inferInstance) P by
      rwa [iSup_singleton] at this
    exact indep_iSup_of_disjoint (fun i ↦ (measurable_pi_apply i).comap_le) hind (by simp)
  have hce_sq (k : ℕ) : P[fun ω : Ω ↦ (ω k) ^ 2 | ℱ k] =ᵐ[P] fun _ ↦ 1 := by
    have hm : Measurable[MeasurableSpace.comap (fun ω : Ω ↦ ω k) inferInstance]
        (fun ω : Ω ↦ (ω k) ^ 2) :=
      (measurable_id.pow_const 2).comp (Measurable.of_comap_le le_rfl)
    refine (condExp_indep_eq (measurable_pi_apply k).comap_le (ℱ.le k)
      hm.stronglyMeasurable (hind_ℱ k)).trans ?_
    filter_upwards with _; exact hsq_coord k
  -- Step 2: Verify `M` is an `L²` martingale starting at `0`.
  have hM0 : ∀ ω, M 0 ω = 0 := fun _ ↦ by ext _; simp [M]
  have hdiff_eq (k : ℕ) (ω : Ω) :
      M (k + 1) ω - M k ω = WithLp.toLp 2 (fun _ : Fin 1 ↦ ω k) := by
    ext _; simp [M, Finset.sum_range_succ]
  have hM_L2 (k : ℕ) : MemLp (fun ω ↦ M (k + 1) ω - M k ω) 2 P := by
    simp_rw [hdiff_eq k]
    exact ((PiLp.continuousLinearEquiv 2 ℝ
      (fun _ : Fin 1 ↦ ℝ)).symm.toContinuousLinearMap).comp_memLp'
      (memLp_pi_iff.mpr fun _ ↦ hL2_coord k)
  have hM_adapt : StronglyAdapted ℱ M := fun k ↦ by
    have hsm : StronglyMeasurable[ℱ k] (fun ω : Ω ↦ ∑ i ∈ Finset.range k, ω i) := by
      rw [show (fun ω : Ω ↦ ∑ i ∈ Finset.range k, ω i) =
          ∑ i ∈ Finset.range k, fun ω : Ω ↦ ω i from by ext; simp]
      exact Finset.stronglyMeasurable_sum _ fun i hi ↦
        (Measurable.of_comap_le
          (le_iSup₂
            (f := fun j (_ : j < k) ↦ MeasurableSpace.comap (fun ω : Ω ↦ ω j) inferInstance)
            i (Finset.mem_range.mp hi))).stronglyMeasurable
    exact ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 1 ↦ ℝ)).symm.continuous.comp
      (continuous_pi fun _ : Fin 1 ↦ continuous_id)).comp_stronglyMeasurable hsm
  have hM_int : ∀ k, Integrable (M k) P := by
    intro k
    induction k with
    | zero => rw [show M 0 = 0 from funext hM0]; exact integrable_zero _ _ _
    | succ k ih =>
      have heq : M (k + 1) = M k + fun ω ↦ M (k + 1) ω - M k ω := by ext ω a; simp
      rw [heq]
      exact ih.add ((hM_L2 k).integrable one_le_two)
  have hM_mart : Martingale M ℱ P := by
    refine martingale_nat hM_adapt hM_int fun k ↦ ?_
    have heq : M (k + 1) = M k + fun ω ↦ M (k + 1) ω - M k ω := by ext ω a; simp
    have hce1 : P[M k | ℱ k] = M k :=
      condExp_of_stronglyMeasurable (ℱ.le k) (hM_adapt k) (hM_int k)
    have hce2 : P[fun ω ↦ M (k + 1) ω - M k ω | ℱ k] =ᵐ[P] 0 := by
      have hm_meas : Measurable[MeasurableSpace.comap (fun ω : Ω ↦ ω k) inferInstance]
          (fun ω ↦ M (k + 1) ω - M k ω) := by
        simp_rw [hdiff_eq k]
        exact (((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 1 ↦ ℝ)).symm.continuous.comp
          (continuous_pi fun _ : Fin 1 ↦ continuous_id)).measurable.comp
            (Measurable.of_comap_le le_rfl))
      refine (condExp_indep_eq (measurable_pi_apply k).comap_le (ℱ.le k)
        hm_meas.stronglyMeasurable (hind_ℱ k)).trans ?_
      filter_upwards with _
      have hint_zero : ∫ ω', M (k + 1) ω' - M k ω' ∂P = 0 := by
        ext a
        have heval := ContinuousLinearMap.integral_comp_comm
          (EuclideanSpace.proj (𝕜 := ℝ) a) ((hM_L2 k).integrable one_le_two)
        have h_lhs : ∫ x, (EuclideanSpace.proj (𝕜 := ℝ) a) (M (k + 1) x - M k x) ∂P = 0 := by
          simp only [hdiff_eq k, PiLp.proj_apply]; exact hmean_coord k
        exact heval.symm.trans h_lhs
      rw [Pi.zero_apply]; exact hint_zero
    rw [heq]
    filter_upwards [condExp_add (hM_int k) ((hM_L2 k).integrable one_le_two) (ℱ k), hce2] with
      ω hadd h0
    rw [Pi.add_apply] at hadd
    rw [hadd, hce1, h0, Pi.zero_apply, add_zero]
  -- Step 3: Verify predictable quadratic variation convergence `(H1)`.
  have hH1 : ∀ (t : ℝ≥0) (a b : Fin 1) (ε : ℝ), 0 < ε →
      Tendsto (fun n ↦ P.real {ω | ε ≤ |(V n * predictableQuadVarMatrix M ℱ P
        (τ ((n : ℝ≥0) * t)) ω * (V n)ᵀ) a b - Vlim t a b|}) atTop (𝓝 0) := by
    intro t a b ε hε
    have hlim :
        Tendsto (fun n : ℕ ↦ ((⌊(n : ℝ) * (t : ℝ)⌋₊ : ℝ) / (n : ℝ))) atTop (𝓝 (t : ℝ)) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
        (g := fun n : ℕ ↦ (t : ℝ) - 1 / (n : ℝ)) (h := fun _ : ℕ ↦ (t : ℝ))
        ?_ tendsto_const_nhds ?_ ?_
      · simpa using tendsto_const_nhds.sub (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
      · filter_upwards [eventually_ge_atTop 1] with n hn
        have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
        rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ hn_pos]
        have hlt := Nat.lt_floor_add_one ((n : ℝ) * (t : ℝ))
        nlinarith
      · filter_upwards [eventually_ge_atTop 1] with n hn
        have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
        rw [div_le_iff₀ hn_pos]
        exact (Nat.floor_le (by positivity)).trans_eq (mul_comm _ _)
    have hev_dist : ∀ᶠ n : ℕ in atTop,
        |((⌊(n : ℝ) * (t : ℝ)⌋₊ : ℝ) / (n : ℝ)) - (t : ℝ)| < ε :=
      (tendsto_iff_dist_tendsto_zero.mp hlim).eventually (gt_mem_nhds hε)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1, hev_dist] with n _ hdist
    have hae_qv : ∀ᵐ ω ∂P,
        (V n * predictableQuadVarMatrix M ℱ P (τ ((n : ℝ≥0) * t)) ω * (V n)ᵀ) a b =
          (⌊(n : ℝ) * (t : ℝ)⌋₊ : ℝ) / (n : ℝ) := by
      have hall := eventually_all.mpr fun k : Fin (τ ((n : ℝ≥0) * t)) ↦ hce_sq k.1
      filter_upwards [hall] with ω hω
      have hqv : predictableQuadVarMatrix M ℱ P (τ ((n : ℝ≥0) * t)) ω 0 0 =
          (⌊(n : ℝ) * (t : ℝ)⌋₊ : ℝ) := by
        simp only [predictableQuadVarMatrix_apply, τ, NNReal.coe_mul, NNReal.coe_natCast]
        have hsum : ∑ k ∈ Finset.range ⌊(n : ℝ) * (t : ℝ)⌋₊,
            (P[fun ω' ↦ (M (k + 1) ω' 0 - M k ω' 0) * (M (k + 1) ω' 0 - M k ω' 0) | ℱ k]) ω =
              ∑ _ ∈ Finset.range ⌊(n : ℝ) * (t : ℝ)⌋₊, (1 : ℝ) := by
          refine Finset.sum_congr rfl fun k hk ↦ ?_
          have hfn : (fun ω' ↦ (M (k + 1) ω' 0 - M k ω' 0) * (M (k + 1) ω' 0 - M k ω' 0)) =
              fun ω' ↦ (ω' k) ^ 2 := by
            ext ω'
            have hd := congrFun (congrArg WithLp.ofLp (hdiff_eq k ω')) 0
            change ((M (k + 1) ω' - M k ω').ofLp 0) * ((M (k + 1) ω' - M k ω').ofLp 0) = _
            rw [hd]; simp [sq]
          rw [hfn]
          exact hω ⟨k, Finset.mem_range.mp hk⟩
        rw [hsum]; simp
      fin_cases a; fin_cases b
      simp only [Matrix.mul_apply, Fin.sum_univ_one, Matrix.transpose_apply, Matrix.of_apply, V]
      rw [hqv]
      have hn_nonneg : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      calc (1 / Real.sqrt n) * (⌊(n : ℝ) * (t : ℝ)⌋₊ : ℝ) * (1 / Real.sqrt n)
          = (⌊(n : ℝ) * (t : ℝ)⌋₊ : ℝ) * ((1 / Real.sqrt n) * (1 / Real.sqrt n)) := by ring
        _ = (⌊(n : ℝ) * (t : ℝ)⌋₊ : ℝ) / (n : ℝ) := by
            rw [one_div_mul_one_div, Real.mul_self_sqrt hn_nonneg, mul_one_div]
    symm
    refine measureReal_eq_zero_of_ae_notMem P ?_
    filter_upwards [hae_qv] with ω hω_eq hmem
    rw [hω_eq] at hmem
    simp only [Vlim, Matrix.of_apply] at hmem
    linarith
  -- Step 4: Verify conditional Lindeberg condition `(H2)`.
  have hH2 : ∀ (t : ℝ≥0) (ε : ℝ), 0 < ε → ∀ δ : ℝ, 0 < δ →
      Tendsto (fun n ↦ P.real {ω | δ ≤ condLindebergSum M ℱ P (V n)
        (τ ((n : ℝ≥0) * t)) ε ω}) atTop (𝓝 0) := by
    intro t ε hε δ hδ
    have hev_n : ∀ᶠ n : ℕ in atTop, 1 / Real.sqrt n ≤ ε := by
      have h0 : Tendsto (fun n : ℕ ↦ 1 / Real.sqrt n) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
      exact h0.eventually (Iic_mem_nhds hε)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hev_n] with n hn
    have hae_cs : ∀ᵐ ω ∂P, condLindebergSum M ℱ P (V n) (τ ((n : ℝ≥0) * t)) ε ω = 0 := by
      have hk_zero : ∀ k : Fin (τ ((n : ℝ≥0) * t)),
          ∀ᵐ ω ∂P, (P[fun ω' ↦
            ‖WithLp.toLp 2 ((V n).mulVec (M (k.1 + 1) ω' - M k.1 ω').ofLp)‖ ^ 2 *
            Set.indicator {ω'' |
              ε < ‖WithLp.toLp 2 ((V n).mulVec (M (k.1 + 1) ω'' - M k.1 ω'').ofLp)‖}
              (fun _ ↦ (1 : ℝ)) ω' | ℱ k.1]) ω = 0 := by
        intro k
        have hae_ind : (fun ω' ↦
            ‖WithLp.toLp 2 ((V n).mulVec (M (k.1 + 1) ω' - M k.1 ω').ofLp)‖ ^ 2 *
            Set.indicator {ω'' |
              ε < ‖WithLp.toLp 2 ((V n).mulVec (M (k.1 + 1) ω'' - M k.1 ω'').ofLp)‖}
              (fun _ ↦ (1 : ℝ)) ω') =ᵐ[P] 0 := by
          filter_upwards [hae_bnd k.1] with ω' hω'
          have hnorm :
              ‖WithLp.toLp 2 ((V n).mulVec (M (k.1 + 1) ω' - M k.1 ω').ofLp)‖ ≤ ε := by
            have hle : ‖WithLp.toLp 2 ((V n).mulVec (M (k.1 + 1) ω' - M k.1 ω').ofLp)‖ =
                |(1 / Real.sqrt n) * ω' k.1| := by
              rw [EuclideanSpace.norm_eq]
              simp [V, Matrix.mulVec, dotProduct, hdiff_eq k.1, Real.sqrt_sq_eq_abs]
            rw [hle, abs_mul, abs_of_nonneg (by positivity)]
            exact (mul_le_of_le_one_right (by positivity) hω').trans hn
          have hnot : ω' ∉ {ω'' |
              ε < ‖WithLp.toLp 2 ((V n).mulVec (M (k.1 + 1) ω'' - M k.1 ω'').ofLp)‖} :=
            not_lt.mpr hnorm
          dsimp only [Pi.zero_apply]
          rw [Set.indicator_of_notMem hnot, mul_zero]
        filter_upwards [condExp_congr_ae hae_ind] with ω h1
        rw [h1, condExp_zero, Pi.zero_apply]
      filter_upwards [eventually_all.mpr hk_zero] with ω hω
      simp only [condLindebergSum_def]
      exact Finset.sum_eq_zero fun k hk ↦ hω ⟨k, Finset.mem_range.mp hk⟩
    symm
    refine measureReal_eq_zero_of_ae_notMem P ?_
    filter_upwards [hae_cs] with ω hω_eq hmem
    rw [hω_eq] at hmem; linarith
  -- Step 5: Verify continuous PSD covariance increments and apply
  -- `tendstoInDistribution_martingale_fclt`.
  have hV_psd : ∀ s t : ℝ≥0, s ≤ t → (Vlim t - Vlim s).PosSemidef := by
    intro s t hst
    have hsymm : (Vlim t - Vlim s).IsHermitian := by
      ext a b; fin_cases a; fin_cases b; simp [Vlim]
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hsymm fun x ↦ ?_
    simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_one, Matrix.sub_apply,
      Vlim, Matrix.of_apply]
    have hdiff_nn : 0 ≤ (t : ℝ) - (s : ℝ) := sub_nonneg.mpr (NNReal.coe_le_coe.mpr hst)
    nlinarith [sq_nonneg (x 0)]
  have hV_cont : Continuous Vlim := continuous_matrix fun _ _ ↦ NNReal.continuous_coe
  exact tendstoInDistribution_martingale_fclt hM0 hM_L2 hM_mart (by simp)
    (fun _ _ h ↦ Nat.floor_mono (NNReal.coe_le_coe.mpr h)) _ hH1 hH2 hV_psd hV_cont

end PaperLib.ProbabilityTheory
