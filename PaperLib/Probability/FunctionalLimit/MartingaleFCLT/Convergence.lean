module

public import PaperLib.Probability.FunctionalLimit.MartingaleFCLT.Basic

import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
import PaperLib.Probability.FunctionalLimit.MartingaleFCLT.FDD
import PaperLib.Probability.FunctionalLimit.MartingaleFCLT.Tightness
import PaperLib.Probability.FunctionalLimit.Modulus
import PaperLib.Probability.SkorokhodSpace.AdditiveReduction
import TauCeti.MeasureTheory.Measure.Prokhorov
import TauCeti.MeasureTheory.Measure.Tight.ContinuousMap

/-!
# Multivariate Martingale Functional Central Limit Theorem (Deterministic Covariance)

Combines finite-dimensional Gaussian convergence (`FDD`), compact-interval grid-interpolation
tightness (`Tightness`), Prokhorov–Billingsley convergence on compact intervals, and half-line
truncation reduction (`AdditiveReduction`) to establish the deterministic continuous covariance
specialization of **Touati's (1992) Multivariate Martingale Functional Central Limit Theorem**
(Theorem 1 part 2, where Touati treats general random mixture-of-Brownian-motions limits) in the
half-line Skorokhod space `SkorokhodSpace (EuclideanSpace ℝ (Fin d))` under standard Lean axioms.

## Main results

* `PaperLib.ProbabilityTheory.tendstoInDistribution_rescaledMartingalePath_of_isGaussianProcess`:
  functional central limit theorem in `SkorokhodSpace (EuclideanSpace ℝ (Fin d))` under `(H1)`,
  `(H2)`, and `Continuous Vlim` toward a given continuous centered Gaussian process `G` with
  covariance `Vlim (min s t)`.
* `PaperLib.ProbabilityTheory.tendstoInDistribution_martingale_fclt`: deterministic continuous
  covariance specialization of Touati's (1992) multivariate martingale functional central limit
  theorem (deriving `Vlim 0 = 0` from `τ 0 = 0` and `(H1)` and constructing the continuous
  centered Gaussian limit process `G` from `Vlim`).

## References

* A. Touati, *On the functional convergence in distribution of sequences of semimartingales to a
  mixture of Brownian motions*, Theory Probab. Appl. 36(4):752–771, 1992,
  doi:10.1137/1136090.
* P. Hall and C. C. Heyde, *Martingale Limit Theory and Its Application*, Academic Press,
  New York, 1980, doi:10.1016/c2013-0-10818-5.
* J. Jacod and A. N. Shiryaev, *Limit Theorems for Stochastic Processes*, 2nd ed.,
  Springer-Verlag, Berlin, 2003, doi:10.1007/978-3-662-05265-5.
* D. L. McLeish, *Dependent central limit theorems and invariance principles*, Ann. Probab.
  2(4):620–628, 1974, doi:10.1214/aop/1176996608.
* I. S. Helland, *Central limit theorems for martingales with discrete or continuous time*,
  Scand. J. Statist. 9(2):79–94, 1982.

## Tags

martingale, functional central limit theorem, Skorokhod space, tightness, invariance principle
-/

public section

open Filter MeasureTheory ProbabilityTheory Set TopologicalSpace
open scoped ENNReal Matrix Nat NNReal RealInnerProductSpace Topology

namespace PaperLib.ProbabilityTheory

section ClampingAndGrid

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private noncomputable def clampIcc (N : ℕ) (f : C(Set.Icc (0 : ℝ≥0) (N : ℝ≥0), E)) :
    C(ℝ≥0, E) where
  toFun t := f ⟨min t (N : ℝ≥0), ⟨zero_le, min_le_right t (N : ℝ≥0)⟩⟩
  continuous_toFun :=
    f.continuous.comp (Continuous.subtype_mk (continuous_id.min continuous_const) _)

omit [NormedSpace ℝ E] in
private lemma clampIcc_apply_of_le (N : ℕ) (f : C(Set.Icc (0 : ℝ≥0) (N : ℝ≥0), E))
    {t : ℝ≥0} (ht : t ≤ (N : ℝ≥0)) :
    clampIcc N f t = f ⟨t, ⟨zero_le, ht⟩⟩ := by
  simp [clampIcc, min_eq_left ht]

omit [NormedSpace ℝ E] in
private lemma continuous_clampIcc (N : ℕ) :
    Continuous (clampIcc (E := E) N) :=
  ContinuousMap.continuous_precomp
    (⟨fun t : ℝ≥0 ↦ ⟨min t (N : ℝ≥0), ⟨zero_le, min_le_right t (N : ℝ≥0)⟩⟩,
      Continuous.subtype_mk (continuous_id.min continuous_const) _⟩ :
        C(ℝ≥0, Set.Icc (0 : ℝ≥0) (N : ℝ≥0)))

private lemma dist_gridInterpIcc_step_le {N m : ℕ} (hN : 1 ≤ N) (hm : 1 ≤ m)
    (X : SkorokhodSpace E) (t : Set.Icc (0 : ℝ≥0) (N : ℝ≥0)) :
    let g : ℕ → ℝ≥0 := fun j ↦ ((j : ℝ≥0) * (N : ℝ≥0)) / (m : ℝ≥0)
    let Y := gridInterpIcc N m (fun j ↦ X (g j))
    ∃ j < m,
      dist (Y t) (X (g j)) ≤ dist (X (g (j + 1))) (X (g j)) ∧
        dist (g j) t.1 ≤ (N : ℝ) / m ∧ dist (g (j + 1)) (g j) ≤ (N : ℝ) / m := by
  intro g Y
  obtain ⟨j, hj, hdist, hlo, hhi⟩ := dist_gridInterpIcc_le hN hm (fun j ↦ X (g j)) t
  have hgj : (g j : ℝ) = (j : ℝ) * (N : ℝ) / m := by simp [g]
  have hgj1 : (g (j + 1) : ℝ) = ((j : ℝ) + 1) * (N : ℝ) / m := by simp [g]
  refine ⟨j, hj, hdist, ?_, ?_⟩
  · rw [NNReal.dist_eq, hgj, abs_of_nonpos (sub_nonpos.mpr hlo), neg_sub]
    linarith [show ((j : ℝ) + 1) * (N : ℝ) / m = (j : ℝ) * (N : ℝ) / m + (N : ℝ) / m by ring]
  · rw [NNReal.dist_eq, hgj1, hgj, abs_of_nonneg (by
      have : ((j : ℝ) + 1) * (N : ℝ) / m - (j : ℝ) * (N : ℝ) / m = (N : ℝ) / m := by ring
      rw [this]; positivity)]
    ring_nf; exact le_rfl

private lemma modulusOfContinuity_gridInterpIcc_le {N m : ℕ} (hN : 1 ≤ N) (hm : 1 ≤ m)
    (X : SkorokhodSpace E) {δ : ℝ} (hδ : 0 < δ) :
    let g : ℕ → ℝ≥0 := fun j ↦ ((j : ℝ≥0) * (N : ℝ≥0)) / (m : ℝ≥0)
    let Y := gridInterpIcc N m (fun j ↦ X (g j))
    Y.modulusOfContinuity δ ≤
      3 * sSup ((fun p : Set.Icc (0 : ℝ≥0) (N : ℝ≥0) × Set.Icc (0 : ℝ≥0) (N : ℝ≥0) ↦
        dist (X p.1.1) (X p.2.1)) ''
          {p | dist p.1 p.2 ≤ δ + 2 * ((N : ℝ) / (m : ℝ))}) := by
  intro g Y
  set step : ℝ := (N : ℝ) / (m : ℝ)
  set S_set := (fun p : Set.Icc (0 : ℝ≥0) (N : ℝ≥0) × Set.Icc (0 : ℝ≥0) (N : ℝ≥0) ↦
    dist (X p.1.1) (X p.2.1)) '' {p | dist p.1 p.2 ≤ δ + 2 * step}
  have hBdd : BddAbove S_set := by
    obtain ⟨C, _, hC⟩ :=
      (isBounded_image_Iic_of_isCadlag X.isCadlag (N : ℝ≥0)).exists_pos_norm_le
    refine ⟨2 * C, ?_⟩
    rintro _ ⟨⟨s, t⟩, _, rfl⟩
    calc dist (X s.1) (X t.1) ≤ ‖X s.1‖ + ‖X t.1‖ := dist_le_norm_add_norm _ _
      _ ≤ C + C := add_le_add (hC _ ⟨s.1, s.2.2, rfl⟩) (hC _ ⟨t.1, t.2.2, rfl⟩)
      _ = 2 * C := by ring
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hsSup_nonneg : 0 ≤ sSup S_set := by
    let p0 : Set.Icc (0 : ℝ≥0) (N : ℝ≥0) := ⟨0, ⟨zero_le, zero_le⟩⟩
    have hmem : (0 : ℝ) ∈ S_set :=
      ⟨(p0, p0), by simp only [Set.mem_ofPred_eq, dist_self]; positivity, dist_self _⟩
    exact le_csSup hBdd hmem
  have hg_le (k : ℕ) (hk : k ≤ m) : g k ≤ (N : ℝ≥0) := by
    rw [← NNReal.coe_le_coe]; simp only [g, NNReal.coe_div, NNReal.coe_mul, NNReal.coe_natCast]
    rw [div_le_iff₀ hm_pos, mul_comm]
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hk) hN_pos.le
  rw [Y.modulusOfContinuity_le_iff hδ.le (by positivity)]
  intro s t hst
  obtain ⟨js, hjs_lt, hds, hgs_s, hgs_step⟩ := dist_gridInterpIcc_step_le hN hm X s
  obtain ⟨jt, hjt_lt, hdt, hgt_t, hgt_step⟩ := dist_gridInterpIcc_step_le hN hm X t
  let ps : Set.Icc (0 : ℝ≥0) (N : ℝ≥0) := ⟨g js, ⟨zero_le, hg_le js hjs_lt.le⟩⟩
  let ps1 : Set.Icc (0 : ℝ≥0) (N : ℝ≥0) := ⟨g (js + 1), ⟨zero_le, hg_le (js + 1) hjs_lt⟩⟩
  let pt : Set.Icc (0 : ℝ≥0) (N : ℝ≥0) := ⟨g jt, ⟨zero_le, hg_le jt hjt_lt.le⟩⟩
  let pt1 : Set.Icc (0 : ℝ≥0) (N : ℝ≥0) := ⟨g (jt + 1), ⟨zero_le, hg_le (jt + 1) hjt_lt⟩⟩
  have hstep_le : step ≤ δ + 2 * step := by
    have : 0 ≤ step := div_nonneg hN_pos.le hm_pos.le
    linarith
  have h_s_mem : dist (X ps1.1) (X ps.1) ≤ sSup S_set :=
    le_csSup hBdd ⟨(ps1, ps), hgs_step.trans hstep_le, rfl⟩
  have h_t_mem : dist (X pt1.1) (X pt.1) ≤ sSup S_set :=
    le_csSup hBdd ⟨(pt1, pt), hgt_step.trans hstep_le, rfl⟩
  have h_gap : dist ps pt ≤ δ + 2 * step := by
    calc dist ps pt = dist (g js) (g jt) := Subtype.dist_eq _ _
      _ ≤ dist (g js) s.1 + dist s.1 t.1 + dist t.1 (g jt) := dist_triangle4 _ _ _ _
      _ = dist (g js) s.1 + dist s t + dist (g jt) t.1 := by
          rw [Subtype.dist_eq s t, dist_comm t.1 (g jt)]
      _ ≤ step + δ + step := add_le_add (add_le_add hgs_s hst) hgt_t
      _ = δ + 2 * step := by ring
  have h_st_mem : dist (X ps.1) (X pt.1) ≤ sSup S_set :=
    le_csSup hBdd ⟨(ps, pt), h_gap, rfl⟩
  calc dist (Y s) (Y t)
      ≤ dist (Y s) (X ps.1) + dist (X ps.1) (X pt.1) + dist (X pt.1) (Y t) :=
        dist_triangle4 _ _ _ _
    _ ≤ dist (X ps1.1) (X ps.1) + dist (X ps.1) (X pt.1) + dist (X pt1.1) (X pt.1) := by
        gcongr; rw [dist_comm]; exact hdt
    _ ≤ sSup S_set + sSup S_set + sSup S_set := add_le_add (add_le_add h_s_mem h_st_mem) h_t_mem
    _ = 3 * sSup S_set := by ring

private lemma measurable_gridInterpIcc_eval {Ω : Type*} {mΩ : MeasurableSpace Ω}
    [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    {N m : ℕ} {X : Ω → ℝ≥0 → E} (hX_meas : ∀ t, Measurable (fun ω ↦ X ω t)) :
    Measurable (fun ω ↦ gridInterpIcc (N + 1) m
      (fun j ↦ X ω (((j : ℝ≥0) * ((N + 1 : ℕ) : ℝ≥0)) / (m : ℝ≥0)))) := by
  rw [ContinuousMap.measurable_iff_eval]; intro t
  let idx (j : ℕ) : Fin (m + 1) := ⟨min j m, Nat.lt_succ_of_le (Nat.min_le_right j m)⟩
  let u : ℝ := if ((N + 1 : ℕ) : ℝ) = 0 then 0 else (t.1 : ℝ) / ((N + 1 : ℕ) : ℝ)
  let k : ℕ := ⌊(m : ℝ) * u⌋₊
  have hcont : Continuous (fun x : Fin (m + 1) → E ↦
      gridInterpIcc (N + 1) m (fun j ↦ x (idx j)) t) := by
    simp only [gridInterpIcc_apply, brokenLine_apply]
    have hsum_cont : ∀ s : Finset ℕ, Continuous (fun x : Fin (m + 1) → E ↦
        ∑ j ∈ s, (x (idx (j + 1)) - x (idx j))) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simpa using continuous_const
      | insert a s ha ih =>
        simp only [Finset.sum_insert ha]
        exact ((continuous_apply (idx (a + 1))).sub (continuous_apply (idx a))).add ih
    exact (continuous_apply (idx 0)).add ((hsum_cont _).add
      (((continuous_apply (idx (k + 1))).sub (continuous_apply (idx k))).const_smul
        ((m : ℝ) * u - (k : ℝ))))
  have heq : (fun ω ↦ gridInterpIcc (N + 1) m
        (fun j ↦ X ω (((j : ℝ≥0) * ((N + 1 : ℕ) : ℝ≥0)) / (m : ℝ≥0))) t) =
      (fun x : Fin (m + 1) → E ↦ gridInterpIcc (N + 1) m (fun j ↦ x (idx j)) t) ∘
        fun ω (j : Fin (m + 1)) ↦
          X ω (((j.1 : ℝ≥0) * ((N + 1 : ℕ) : ℝ≥0)) / (m : ℝ≥0)) := by
    funext ω
    simp only [Function.comp_apply, gridInterpIcc_apply, brokenLine_apply]
    have h0 : idx 0 = ⟨0, Nat.zero_lt_succ m⟩ := by ext; simp [idx]
    rw [h0]
    refine congrArg (X ω ((((0 : ℕ) : ℝ≥0) * ((N + 1 : ℕ) : ℝ≥0)) / (m : ℝ≥0)) + ·) ?_
    have hu_le : u ≤ 1 := by
      dsimp only [u]; split_ifs with h0'
      · exact zero_le_one
      · exact (div_le_one (Nat.cast_pos.mpr (Nat.succ_pos N))).mpr (by exact_mod_cast t.2.2)
    have hk_le : k ≤ m := by
      dsimp only [k]
      rcases Nat.eq_zero_or_pos m with rfl | _
      · simp
      · exact Nat.floor_le_of_le (by
          have : (m : ℝ) * u ≤ (m : ℝ) * 1 :=
            mul_le_mul_of_nonneg_left hu_le (Nat.cast_nonneg m)
          linarith)
    have hsum_eq : ∑ j ∈ Finset.range k,
        (X ω (((((j + 1 : ℕ) : ℝ≥0) * ((N + 1 : ℕ) : ℝ≥0)) / (m : ℝ≥0))) -
          X ω ((((j : ℝ≥0) * ((N + 1 : ℕ) : ℝ≥0)) / (m : ℝ≥0)))) =
        ∑ j ∈ Finset.range k,
          (X ω ((((idx (j + 1)).1 : ℝ≥0) * ((N + 1 : ℕ) : ℝ≥0)) / (m : ℝ≥0)) -
            X ω ((((idx j).1 : ℝ≥0) * ((N + 1 : ℕ) : ℝ≥0)) / (m : ℝ≥0))) := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj_lt : j < m := (Finset.mem_range.mp hj).trans_le hk_le
      have h1 : (idx j).1 = j := Nat.min_eq_left hj_lt.le
      have h2 : (idx (j + 1)).1 = j + 1 := Nat.min_eq_left hj_lt
      rw [h1, h2]
    change ∑ j ∈ Finset.range k, _ + ((m : ℝ) * u - (k : ℝ)) • _ =
      ∑ j ∈ Finset.range k, _ + ((m : ℝ) * u - (k : ℝ)) • _
    rw [hsum_eq]
    refine congrArg _ ?_
    rcases lt_or_eq_of_le hk_le with hlt | heq_m
    · have h1 : (idx k).1 = k := Nat.min_eq_left hlt.le
      have h2 : (idx (k + 1)).1 = k + 1 := Nat.min_eq_left hlt
      rw [h1, h2]
    · have hu_nn : 0 ≤ u := by
        dsimp only [u]; split_ifs
        · exact le_rfl
        · exact div_nonneg t.1.coe_nonneg (Nat.cast_nonneg _)
      have hle1 : (m : ℝ) * u ≤ (m : ℝ) * 1 :=
        mul_le_mul_of_nonneg_left hu_le (Nat.cast_nonneg m)
      have hle2 : (m : ℝ) ≤ (m : ℝ) * u := by
        have := Nat.floor_le (mul_nonneg (Nat.cast_nonneg m) hu_nn)
        change (k : ℝ) ≤ (m : ℝ) * u at this
        rw [heq_m] at this; exact this
      have hzero : (m : ℝ) * u - (k : ℝ) = 0 := by rw [heq_m]; linarith
      rw [hzero, zero_smul, zero_smul]
  rw [heq]
  exact hcont.measurable.comp (measurable_pi_iff.mpr fun j ↦ hX_meas _)

private lemma isTightMeasureSet_image_Iio {α : Type*} [TopologicalSpace α]
    [MeasurableSpace α] [BorelSpace α] [PolishSpace α]
    (μ : ℕ → Measure α) (hμ : ∀ k, IsFiniteMeasure (μ k)) (N₀ : ℕ) :
    IsTightMeasureSet ((fun k ↦ μ k) '' Set.Iio N₀) := by
  induction N₀ with
  | zero =>
    rw [show (Set.Iio (0 : ℕ) : Set ℕ) = ∅ by ext x; simp, Set.image_empty,
      isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
    exact fun _ _ ↦ ⟨∅, isCompact_empty, by simp⟩
  | succ m ih =>
    have hset : (Set.Iio (m + 1) : Set ℕ) = insert m (Set.Iio m) := by ext x; simp
    rw [hset, Set.image_insert_eq]
    have : IsFiniteMeasure (μ m) := hμ m
    exact isTightMeasureSet_singleton.union ih

end ClampingAndGrid

/-! ### 1. Multivariate Martingale Functional Central Limit Theorem -/

section MainTheorem

/-- **Multivariate Martingale Functional Central Limit Theorem** (given Gaussian limit process,
deterministic continuous covariance specialization of Touati 1992, Theorem 1 part 2): under
predictable quadratic variation convergence `(H1)`, conditional Lindeberg condition `(H2)`, and
continuity `Continuous Vlim`, the rescaled càdlàg martingale paths `t ↦ V_n M_{τ(nt)}` converge in
distribution in `SkorokhodSpace (EuclideanSpace ℝ (Fin d))` to the continuous centered Gaussian
process `G` with covariance `Vlim (min s t)`. -/
theorem tendstoInDistribution_rescaledMartingalePath_of_isGaussianProcess
    {Ω Ω' : Type*} {mΩ : MeasurableSpace Ω} {mΩ' : MeasurableSpace Ω'}
    {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {ℱ : Filtration ℕ mΩ} {d : ℕ}
    {M : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hM0 : ∀ ω, M 0 ω = 0)
    (hM_L2 : ∀ k, MemLp (fun ω ↦ M (k + 1) ω - M k ω) 2 P)
    (hM_mart : Martingale M ℱ P)
    {V : ℕ → Matrix (Fin d) (Fin d) ℝ} {τ : ℝ≥0 → ℕ}
    (hτ0 : τ 0 = 0) (hτ_mono : Monotone τ)
    (hτ_rc : ∀ t : ℝ≥0, ∀ᶠ s in 𝓝[>] t, τ s = τ t)
    {Vlim : ℝ≥0 → Matrix (Fin d) (Fin d) ℝ}
    (hH1 : ∀ (t : ℝ≥0) (a b : Fin d) (ε : ℝ), 0 < ε →
      Tendsto (fun n ↦ P.real {ω | ε ≤ |(V n * predictableQuadVarMatrix M ℱ P
        (τ ((n : ℝ≥0) * t)) ω * (V n)ᵀ) a b - Vlim t a b|}) atTop (𝓝 0))
    (hH2 : ∀ (t : ℝ≥0) (ε : ℝ), 0 < ε → ∀ δ : ℝ, 0 < δ →
      Tendsto (fun n ↦ P.real {ω | δ ≤ condLindebergSum M ℱ P (V n)
        (τ ((n : ℝ≥0) * t)) ε ω}) atTop (𝓝 0))
    (hV_cont : Continuous Vlim)
    {G : Ω' → C(ℝ≥0, EuclideanSpace ℝ (Fin d))}
    (hG_meas : Measurable G)
    (hG_gauss : IsGaussianProcess (fun t ω' ↦ G ω' t) P')
    (hG_mean : ∀ t : ℝ≥0, ∫ ω', G ω' t ∂P' = 0)
    (hG_cov : ∀ (s t : ℝ≥0) (a b : Fin d), s ≤ t →
      ∫ ω', G ω' s a * G ω' t b ∂P' = Vlim s a b) :
    TendstoInDistribution (fun n ↦ rescaledMartingalePath (V n) M τ hτ_mono hτ_rc n) atTop
      (fun ω' ↦ SkorokhodSpace.ofContinuous (G ω')) (fun _ ↦ P) P' := by
  -- Step 1: Define rescaled paths `X`, limit `L`, and clamped compact-horizon limits `Lseq N → L`.
  let X (n : ℕ) : Ω → SkorokhodSpace (EuclideanSpace ℝ (Fin d)) :=
    rescaledMartingalePath (V n) M τ hτ_mono hτ_rc n
  have hX_meas (n : ℕ) : Measurable (X n) :=
    measurable_rescaledMartingalePath (V n)
      (fun k ↦ (hM_mart.stronglyAdapted k).measurable.mono (ℱ.le k) le_rfl)
      τ hτ_mono hτ_rc n
  let L : Ω' → SkorokhodSpace (EuclideanSpace ℝ (Fin d)) :=
    fun ω' ↦ SkorokhodSpace.ofContinuous (G ω')
  have hL_meas : Measurable L := SkorokhodSpace.continuous_ofContinuous.measurable.comp hG_meas
  let Lseq (N : ℕ) (ω' : Ω') : SkorokhodSpace (EuclideanSpace ℝ (Fin d)) :=
    SkorokhodSpace.ofContinuous (clampIcc (N + 1) ((G ω').restrict (Set.Icc 0 ((N + 1 : ℕ) : ℝ≥0))))
  have hLseq_meas (N : ℕ) : Measurable (Lseq N) :=
    SkorokhodSpace.continuous_ofContinuous.measurable.comp
      ((continuous_clampIcc (N + 1)).measurable.comp
        ((ContinuousMap.continuous_restrict _).measurable.comp hG_meas))
  have hL_conv : TendstoInDistribution Lseq atTop L (fun _ ↦ P') P' := by
    refine tendstoInDistribution_of_ae_tendsto (fun N ↦ (hLseq_meas N).aemeasurable)
      hL_meas.aemeasurable (Eventually.of_forall fun ω' ↦ ?_)
    refine SkorokhodSpace.tendsto_of_uniformOn_Iic fun T ε hε ↦ ?_
    obtain ⟨N₀, hN₀⟩ := exists_nat_ge T
    filter_upwards [eventually_ge_atTop N₀] with N hN t ht
    have ht_le : t ≤ ((N + 1 : ℕ) : ℝ≥0) :=
      ht.trans (hN₀.trans (by exact_mod_cast (by omega : N₀ ≤ N + 1)))
    have heq : Lseq N ω' t = L ω' t := by
      change clampIcc (N + 1) ((G ω').restrict (Set.Icc 0 ((N + 1 : ℕ) : ℝ≥0))) t = G ω' t
      rw [clampIcc_apply_of_le (N + 1) _ ht_le]; rfl
    rw [heq, dist_self]; exact hε
  -- Step 2: Build grid interpolations `Ygrid` and a diagonal mesh schedule `(mOf N n)` from
  -- tightness.
  let Ygrid (N m n : ℕ) (ω : Ω) :
      C(Set.Icc (0 : ℝ≥0) ((N + 1 : ℕ) : ℝ≥0), EuclideanSpace ℝ (Fin d)) :=
    gridInterpIcc (N + 1) m (fun j ↦ X n ω (((j : ℝ≥0) * ((N + 1 : ℕ) : ℝ≥0)) / (m : ℝ≥0)))
  have hYgrid_meas (N m n : ℕ) : Measurable (Ygrid N m n) :=
    measurable_gridInterpIcc_eval (X := fun ω s ↦ X n ω s) fun s ↦
      (Matrix.toEuclideanLin (V n)).toContinuousLinearMap.continuous.measurable.comp
        ((hM_mart.stronglyAdapted _).measurable.mono (ℱ.le _) le_rfl)
  have hex_mk (N k : ℕ) : ∃ (m : ℕ), 1 ≤ m ∧
      ∀ᶠ n in atTop, P.real {ω | ∃ s t : Set.Icc (0 : ℝ≥0) ((N + 1 : ℕ) : ℝ≥0),
        dist s t ≤ ((N + 1 : ℕ) : ℝ) / (m : ℝ) ∧
          (1 / ((k : ℝ) + 1)) / 2 ≤ dist (X n ω s.1) (X n ω t.1)} ≤ 1 / ((k : ℝ) + 1) :=
    tightness_rescaledMartingale_Icc hM_L2 hM_mart hτ_mono hτ_rc hH1 hH2 hV_cont
      (Nat.succ_pos N) ((1 / ((k : ℝ) + 1)) / 2) (by positivity) (1 / ((k : ℝ) + 1)) (by positivity)
  choose m_grid hm_grid_pos hm_grid_ev using hex_mk
  choose n_grid hn_grid using fun N k ↦ eventually_atTop.mp (hm_grid_ev N k)
  let mSched (N : ℕ) : ℕ → ℕ := Nat.rec (m_grid N 0) fun k prev ↦ max (prev + 1) (m_grid N (k + 1))
  have hmSched_s (N : ℕ) : StrictMono (mSched N) :=
    strictMono_nat_of_lt_succ fun k ↦ Nat.lt_of_succ_le (le_max_left _ _)
  have hmSched_ge (N k : ℕ) : m_grid N k ≤ mSched N k := by
    cases k <;> [exact le_rfl; exact le_max_right _ _]
  let nSched (N : ℕ) : ℕ → ℕ := Nat.rec (n_grid N 0) fun k prev ↦ max (prev + 1) (n_grid N (k + 1))
  have hnSched_s (N : ℕ) : StrictMono (nSched N) :=
    strictMono_nat_of_lt_succ fun k ↦ Nat.lt_of_succ_le (le_max_left _ _)
  have hnSched_ge (N k : ℕ) : n_grid N k ≤ nSched N k := by
    cases k <;> [exact le_rfl; exact le_max_right _ _]
  let kIdx (N n : ℕ) : ℕ := sInf {k : ℕ | n < nSched N k} - 1
  have hkIdx_ge {N k n : ℕ} (hkn : nSched N k ≤ n) : k ≤ kIdx N n :=
    Nat.le_sub_one_of_lt <| by
      by_contra! hle
      exact not_lt_of_ge (((hnSched_s N).monotone hle).trans hkn)
        (Nat.sInf_mem (s := {k : ℕ | n < nSched N k}) ⟨n + 1, (hnSched_s N).id_le (n + 1)⟩)
  have hkIdx_le {N n : ℕ} (hn0 : nSched N 0 ≤ n) : nSched N (kIdx N n) ≤ n := by
    let K := sInf {k : ℕ | n < nSched N k}
    have hK_spec : n < nSched N K :=
      Nat.sInf_mem (s := {k : ℕ | n < nSched N k}) ⟨n + 1, (hnSched_s N).id_le (n + 1)⟩
    have hpos : 0 < K := Nat.pos_of_ne_zero fun h0 ↦ not_lt_of_ge hn0 (h0 ▸ hK_spec)
    rw [← not_lt]
    intro hlt
    exact absurd (Nat.sInf_le hlt) (not_le_of_gt (Nat.sub_lt hpos Nat.zero_lt_one))
  have hkIdx_top (N : ℕ) : Tendsto (kIdx N) atTop atTop :=
    tendsto_atTop_atTop.mpr fun B ↦ ⟨nSched N B, fun _ hn ↦ hkIdx_ge hn⟩
  let mOf (N n : ℕ) : ℕ := mSched N (kIdx N n)
  have hmOf_pos (N n : ℕ) : 1 ≤ mOf N n :=
    (hm_grid_pos N (kIdx N n)).trans (hmSched_ge N (kIdx N n))
  have hmOf_top (N : ℕ) : Tendsto (mOf N) atTop atTop :=
    tendsto_atTop_atTop.mpr fun B ↦ ⟨nSched N B, fun n hn ↦
      ((hmSched_s N).id_le _).trans ((hmSched_s N).monotone (hkIdx_ge hn))⟩
  let YIcc (N n : ℕ) : Ω → C(Set.Icc (0 : ℝ≥0) ((N + 1 : ℕ) : ℝ≥0), EuclideanSpace ℝ (Fin d)) :=
    Ygrid N (mOf N n) n
  let Y (N n : ℕ) (ω : Ω) : SkorokhodSpace (EuclideanSpace ℝ (Fin d)) :=
    SkorokhodSpace.ofContinuous (clampIcc (N + 1) (YIcc N n ω))
  have hYIcc_meas (N n : ℕ) : Measurable (YIcc N n) := hYgrid_meas N (mOf N n) n
  -- Step 3: Show `X n` and `Y N n` are uniformly close on `[0, N + 1]` in probability.
  have h_unif_prob (N : ℕ) (ε : ℝ) (hε : 0 < ε) :
      Tendsto (fun n ↦ P.real {ω | ∃ t ≤ ((N + 1 : ℕ) : ℝ≥0),
        ε < dist (X n ω t) (Y N n ω t)}) atTop (𝓝 0) := by
    have h_rhs : Tendsto (fun n : ℕ ↦ 1 / ((kIdx N n : ℝ) + 1)) atTop (𝓝 0) :=
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (hkIdx_top N)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_rhs
      (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
    filter_upwards [eventually_ge_atTop (nSched N 0),
      h_rhs.eventually (Iic_mem_nhds hε)] with n hn0 hkε
    let k := kIdx N n
    have hkn : n_grid N k ≤ n := (hnSched_ge N k).trans (hkIdx_le hn0)
    have hm_ge : m_grid N k ≤ mOf N n := hmSched_ge N k
    have hm_pos : (0 : ℝ) < Nat.cast (R := ℝ) (mOf N n) :=
      Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one (hmOf_pos N n))
    have hH_pos : (0 : ℝ) < (N + 1 : ℕ) := Nat.cast_pos.mpr (Nat.succ_pos N)
    let g : ℕ → ℝ≥0 :=
      fun j ↦ ((j : ℝ≥0) * ((N + 1 : ℕ) : ℝ≥0)) / Nat.cast (R := ℝ≥0) (mOf N n)
    have hg_le (j : ℕ) (hj : j ≤ mOf N n) : g j ≤ ((N + 1 : ℕ) : ℝ≥0) := by
      rw [← NNReal.coe_le_coe]; simp only [g, NNReal.coe_div, NNReal.coe_mul, NNReal.coe_natCast]
      rw [div_le_iff₀ hm_pos]
      exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hj) hH_pos.le).trans_eq (mul_comm _ _)
    have h_tight_m : P.real {ω | ∃ s t : Set.Icc (0 : ℝ≥0) ((N + 1 : ℕ) : ℝ≥0),
        dist s t ≤ ((N + 1 : ℕ) : ℝ) / Nat.cast (R := ℝ) (mOf N n) ∧
          (1 / ((k : ℝ) + 1)) / 2 ≤ dist (X n ω s.1) (X n ω t.1)} ≤ 1 / ((k : ℝ) + 1) := by
      refine (measureReal_mono fun ω hω ↦ ?_).trans (hn_grid N k n hkn)
      rcases hω with ⟨s, t, hst, hdist⟩
      refine ⟨s, t, hst.trans ?_, hdist⟩
      have hm_grid_r : (0 : ℝ) < (m_grid N k : ℝ) :=
        Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one (hm_grid_pos N k))
      exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) hm_grid_r (Nat.cast_le.mpr hm_ge)
    refine (measureReal_mono fun ω hω ↦ ?_).trans h_tight_m
    rcases hω with ⟨t, ht, hgt⟩
    have heq : Y N n ω t = YIcc N n ω ⟨t, ⟨zero_le, ht⟩⟩ := by
      change clampIcc (N + 1) (YIcc N n ω) t = _; rw [clampIcc_apply_of_le (N + 1) _ ht]
    let ts : Set.Icc (0 : ℝ≥0) ((N + 1 : ℕ) : ℝ≥0) := ⟨t, ⟨zero_le, ht⟩⟩
    obtain ⟨j, hj, hdist, hgs_t, hgs_step⟩ :=
      dist_gridInterpIcc_step_le (Nat.succ_pos N) (hmOf_pos N n) (X n ω) ts
    let ps : Set.Icc (0 : ℝ≥0) ((N + 1 : ℕ) : ℝ≥0) := ⟨g j, ⟨zero_le, hg_le j hj.le⟩⟩
    let ps1 : Set.Icc (0 : ℝ≥0) ((N + 1 : ℕ) : ℝ≥0) := ⟨g (j + 1), ⟨zero_le, hg_le (j + 1) hj⟩⟩
    have htri : dist (X n ω t) (YIcc N n ω ts) ≤
        dist (X n ω ts.1) (X n ω ps.1) + dist (X n ω ps1.1) (X n ω ps.1) := by
      calc dist (X n ω t) (YIcc N n ω ts)
          ≤ dist (X n ω t) (X n ω (g j)) + dist (YIcc N n ω ts) (X n ω (g j)) := by
            rw [dist_comm (YIcc N n ω ts)]; exact dist_triangle _ _ _
        _ ≤ dist (X n ω ts.1) (X n ω ps.1) + dist (X n ω ps1.1) (X n ω ps.1) :=
            add_le_add_right hdist _
    have hgt' : 1 / ((k : ℝ) + 1) < dist (X n ω t) (YIcc N n ω ts) :=
      hkε.trans_lt (heq ▸ hgt)
    have hts_ps : dist ts ps ≤ ((N + 1 : ℕ) : ℝ) / Nat.cast (R := ℝ) (mOf N n) := by
      rw [Subtype.dist_eq, dist_comm]; exact hgs_t
    have hps1_ps : dist ps1 ps ≤ ((N + 1 : ℕ) : ℝ) / Nat.cast (R := ℝ) (mOf N n) := hgs_step
    rcases le_or_gt ((1 / ((k : ℝ) + 1)) / 2) (dist (X n ω ts.1) (X n ω ps.1)) with h1 | h1
    · exact ⟨ts, ps, hts_ps, h1⟩
    · refine ⟨ps1, ps, hps1_ps, ?_⟩; linarith
  -- Step 4: Prove compact-interval convergence `YIcc N → GIcc` via FDD + Arzelà–Ascoli tightness.
  have hY_conv (N : ℕ) : TendstoInDistribution (Y N) atTop (Lseq N) (fun _ ↦ P) P' := by
    let GIcc : Ω' → C(Set.Icc (0 : ℝ≥0) ((N + 1 : ℕ) : ℝ≥0), EuclideanSpace ℝ (Fin d)) :=
      fun ω' ↦ (G ω').restrict (Set.Icc 0 ((N + 1 : ℕ) : ℝ≥0))
    suffices hIcc : TendstoInDistribution (YIcc N) atTop GIcc (fun _ ↦ P) P' by
      exact hIcc.continuous_comp
        (SkorokhodSpace.continuous_ofContinuous.comp (continuous_clampIcc (N + 1)))
    have h_fdd_Icc (I : Finset (Set.Icc (0 : ℝ≥0) ((N + 1 : ℕ) : ℝ≥0))) :
        TendstoInDistribution (fun n ↦ ContinuousMap.evalFinset I ∘ YIcc N n) atTop
          (ContinuousMap.evalFinset I ∘ GIcc) (fun _ ↦ P) P' := by
      let Inn : Finset ℝ≥0 := I.image Subtype.val
      have hfdd_nn := tendstoInDistribution_evalFinset_rescaledMartingale
        (fun k ↦ (hM_mart.stronglyAdapted k).measurable.mono (ℱ.le k) le_rfl)
        hM_L2 hM_mart (funext hM0) hτ0 hτ_mono hτ_rc hH1 hH2 hG_meas hG_gauss hG_mean hG_cov Inn
      let projI : (Inn → EuclideanSpace ℝ (Fin d)) → (I → EuclideanSpace ℝ (Fin d)) :=
        fun f t ↦ f ⟨t.1, Finset.mem_image_of_mem _ t.2⟩
      have hproj_cont : Continuous projI := continuous_pi fun _ ↦ continuous_apply _
      have hfdd_X : TendstoInDistribution
          (fun n ω (t : I) ↦ X n ω t.1.1) atTop
          (ContinuousMap.evalFinset I ∘ GIcc) (fun _ ↦ P) P' := by
        have hcomp : (ContinuousMap.evalFinset I ∘ GIcc) = projI ∘ fun ω' (t : Inn) ↦ G ω' t.1 := by
          ext ω' t; simp [GIcc, projI]
        rw [hcomp]
        exact hfdd_nn.continuous_comp hproj_cont
      have hI_dist (ε : ℝ) (hε : 0 < ε) :
          Tendsto (fun n ↦ P {ω | ε ≤ dist
            (ContinuousMap.evalFinset I (YIcc N n ω))
            (fun t : I ↦ X n ω t.1.1)}) atTop (𝓝 0) := by
        have h_real : Tendsto (fun n ↦ P.real {ω | ε ≤ dist
            (ContinuousMap.evalFinset I (YIcc N n ω))
            (fun t : I ↦ X n ω t.1.1)}) atTop (𝓝 0) := by
          refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ ?_)
            (h_unif_prob N (ε / 2) (half_pos hε))
          refine measureReal_mono fun ω hω ↦ ?_
          simp only [Set.mem_ofPred_eq] at hω ⊢
          by_cases hI_ne : I.Nonempty
          · have hI_univ : (Finset.univ : Finset I).Nonempty :=
              Finset.univ_nonempty_iff.mpr ⟨⟨hI_ne.choose, hI_ne.choose_spec⟩⟩
            obtain ⟨t₀, _, ht₀⟩ := Finset.exists_max_image Finset.univ
              (fun t : I ↦ dist (YIcc N n ω t) (X n ω t.1.1)) hI_univ
            have hd : dist (ContinuousMap.evalFinset I (YIcc N n ω))
                (fun t : I ↦ X n ω t.1.1) ≤ dist (YIcc N n ω t₀) (X n ω t₀.1.1) := by
              rw [dist_pi_def, dist_nndist]
              simp only [ContinuousMap.evalFinset_apply]
              exact NNReal.coe_le_coe.mpr
                (Finset.sup_le fun t _ ↦ NNReal.coe_le_coe.mp
                  ((dist_nndist _ _).symm.trans_le (ht₀ t (Finset.mem_univ t))))
            have heq_t₀ : Y N n ω t₀.1.1 = YIcc N n ω t₀ := by
              change clampIcc (N + 1) (YIcc N n ω) t₀.1.1 = _
              exact clampIcc_apply_of_le (N + 1) _ t₀.1.2.2
            refine ⟨t₀.1.1, t₀.1.2.2, ?_⟩
            rw [heq_t₀, dist_comm]; linarith
          · rw [Finset.not_nonempty_iff_eq_empty] at hI_ne
            have h_zero : dist (ContinuousMap.evalFinset I (YIcc N n ω))
                (fun t : I ↦ X n ω t.1.1) = 0 := by
              rw [dist_eq_zero]; ext t; exact False.elim (by simpa [hI_ne] using t.2)
            linarith
        have h_enn : Tendsto (fun n ↦ ENNReal.ofReal (P.real {ω | ε ≤ dist
            (ContinuousMap.evalFinset I (YIcc N n ω))
            (fun t : I ↦ X n ω t.1.1)})) atTop (𝓝 0) := by
          have h0 := (ENNReal.continuous_ofReal.tendsto 0).comp h_real
          rw [ENNReal.ofReal_zero] at h0
          exact h0
        exact h_enn.congr fun n ↦ ENNReal.ofReal_toReal (measure_ne_top P _)
      exact tendstoInDistribution_of_tendsto_measure_dist_ge' hfdd_X
        (fun n ↦ (ContinuousMap.measurable_evalFinset I).aemeasurable.comp_aemeasurable
          (hYIcc_meas N n).aemeasurable)
        (fun ε hε ↦ hI_dist ε hε)
    rw [tendstoInDistribution_continuousMap_iff_isTightMeasureSet_and_forall_finset]
    refine ⟨?_, h_fdd_Icc⟩
    rw [TauCeti.isTightMeasureSet_iff_map_eval_and_continuity_modulus (D := Set.univ) dense_univ,
      ← forall_modulusOfContinuity_le_iff_continuity_modulus]
    refine ⟨fun t _ ↦ ?_, fun η hη ε hε ↦ ?_⟩
    · have h_ev_t : TendstoInDistribution (fun n ω ↦ YIcc N n ω t) atTop
          (fun ω' ↦ GIcc ω' t) (fun _ ↦ P) P' := by
        simpa only [Function.comp_def, ContinuousMap.evalFinset_apply] using
          TendstoInDistribution.continuous_comp
            (continuous_apply (⟨t, Finset.mem_singleton_self t⟩ :
              ({t} : Finset (Set.Icc (0 : ℝ≥0) ((N + 1 : ℕ) : ℝ≥0)))))
            (h_fdd_Icc {t})
      have h_tight_t := TauCeti.isTightMeasureSet_range_of_tendsto h_ev_t.tendsto
      refine h_tight_t.subset ?_
      rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩
      dsimp only
      rw [Measure.map_map (continuous_eval_const t).measurable (hYIcc_meas N n)]
      exact ⟨n, rfl⟩
    · obtain ⟨ε_r, _, hε_r_lt⟩ := ENNReal.lt_iff_exists_real_btwn.mp hε
      have hε_r_pos : 0 < ε_r := ENNReal.ofReal_pos.mp hε_r_lt.1
      obtain ⟨r, hr_pos, hr_ev⟩ := tightness_rescaledMartingale_Icc hM_L2 hM_mart hτ_mono hτ_rc
        hH1 hH2 hV_cont (Nat.succ_pos N) (η / 4) (by positivity) (ε_r / 2) (half_pos hε_r_pos)
      obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp hr_ev
      obtain ⟨N₂, hN₂⟩ :=
        eventually_atTop.mp ((hmOf_top N).eventually (eventually_ge_atTop (3 * r)))
      let N₀ : ℕ := max N₁ N₂
      let δ₀ : ℝ := ((N + 1 : ℕ) : ℝ) / (3 * (r : ℝ))
      have hδ₀_pos : 0 < δ₀ := div_pos (Nat.cast_pos.mpr (Nat.succ_pos N)) (by positivity)
      have h_large (n : ℕ) (hn : N₀ ≤ n) :
          (P.map (YIcc N n)) {γ | η ≤ γ.modulusOfContinuity δ₀} ≤ ENNReal.ofReal ε_r := by
        rw [show {γ : C(Set.Icc (0 : ℝ≥0) ((N + 1 : ℕ) : ℝ≥0), EuclideanSpace ℝ (Fin d)) |
              η ≤ γ.modulusOfContinuity δ₀} =
            (fun γ ↦ γ.modulusOfContinuity δ₀) ⁻¹' Set.Ici η from rfl,
          Measure.map_apply (hYIcc_meas N n)
            (ContinuousMap.measurable_modulusOfContinuity _ measurableSet_Ici)]
        have h_sub : (YIcc N n) ⁻¹' {γ | η ≤ γ.modulusOfContinuity δ₀} ⊆
            {ω | ∃ s t : Set.Icc (0 : ℝ≥0) ((N + 1 : ℕ) : ℝ≥0),
              dist s t ≤ ((N + 1 : ℕ) : ℝ) / (r : ℝ) ∧ η / 4 ≤ dist (X n ω s.1) (X n ω t.1)} := by
          intro ω hω
          have hm_ge : 3 * r ≤ mOf N n := hN₂ n ((le_max_right N₁ N₂).trans hn)
          have hstep_le : ((N + 1 : ℕ) : ℝ) / Nat.cast (R := ℝ) (mOf N n) ≤ δ₀ := by
            dsimp [δ₀]; rw [show 3 * (r : ℝ) = ((3 * r : ℕ) : ℝ) by push_cast; ring]
            have hle_m : ((3 * r : ℕ) : ℝ) ≤ Nat.cast (R := ℝ) (mOf N n) := Nat.cast_le.mpr hm_ge
            exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) hle_m
          have hmod := modulusOfContinuity_gridInterpIcc_le (Nat.succ_pos N) (hmOf_pos N n)
            (X n ω) hδ₀_pos
          by_contra h_not
          simp only [Set.mem_ofPred_eq, not_exists, not_and, not_le] at h_not
          have h_sup_le : sSup ((fun p : Set.Icc (0 : ℝ≥0) ((N + 1 : ℕ) : ℝ≥0) ×
              Set.Icc (0 : ℝ≥0) ((N + 1 : ℕ) : ℝ≥0) ↦ dist (X n ω p.1.1) (X n ω p.2.1)) ''
                {p | dist p.1 p.2 ≤ δ₀ + 2 * (((N + 1 : ℕ) : ℝ) / Nat.cast (R := ℝ) (mOf N n))}) ≤
              η / 4 := by
            refine Real.sSup_le ?_ (by positivity)
            rintro _ ⟨⟨s, t⟩, hst, rfl⟩
            simp only [Set.mem_ofPred_eq] at hst
            have hst_r : dist s t ≤ ((N + 1 : ℕ) : ℝ) / (r : ℝ) := by
              have h3δ : δ₀ + 2 * δ₀ = ((N + 1 : ℕ) : ℝ) / (r : ℝ) := by dsimp [δ₀]; ring
              linarith
            exact (h_not s t hst_r).le
          have hlt : (YIcc N n ω).modulusOfContinuity δ₀ < η := by linarith
          exact not_le_of_gt hlt hω
        have h_mr : P.real ((YIcc N n) ⁻¹' {γ | η ≤ γ.modulusOfContinuity δ₀}) ≤ ε_r :=
          ((measureReal_mono h_sub).trans (hN₁ n ((le_max_left N₁ N₂).trans hn))).trans
            (by linarith)
        rw [← ENNReal.ofReal_toReal (measure_ne_top P _)]
        exact ENNReal.ofReal_le_ofReal h_mr
      have h_fin_tight :
          IsTightMeasureSet ((fun k ↦ P.map (YIcc N k)) '' (Set.Iio N₀)) :=
        isTightMeasureSet_image_Iio (fun k ↦ P.map (YIcc N k)) (fun _ ↦ inferInstance) N₀
      rw [TauCeti.isTightMeasureSet_iff_map_eval_and_continuity_modulus (D := Set.univ) dense_univ,
        ← forall_modulusOfContinuity_le_iff_continuity_modulus] at h_fin_tight
      obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := h_fin_tight.2 η hη ε hε
      refine ⟨min δ₀ δ₁, lt_min hδ₀_pos hδ₁_pos, ?_⟩
      rintro _ ⟨n, rfl⟩
      by_cases hn : N₀ ≤ n
      · exact ((measure_mono fun γ hγ ↦ (le_trans hγ
          (γ.modulusOfContinuity_mono (min_le_left δ₀ δ₁)))).trans (h_large n hn)).trans
          hε_r_lt.2.le
      · push Not at hn
        have hmem : P.map (YIcc N n) ∈ ((fun k ↦ P.map (YIcc N k)) '' (Set.Iio N₀)) :=
          ⟨n, hn, rfl⟩
        exact (measure_mono fun γ hγ ↦ (le_trans hγ
          (γ.modulusOfContinuity_mono (min_le_right δ₀ δ₁)))).trans (hδ₁ _ hmem)
  -- Step 5: Assemble half-line convergence via Skorokhod truncation reduction.
  refine tendstoInDistribution_skorokhod_of_dist_truncation
    (fun n ↦ (hX_meas n).aemeasurable) hY_conv hL_conv fun T ε hε η hη ↦ ?_
  obtain ⟨N₀, hN₀⟩ := exists_nat_ge T
  refine ⟨N₀, fun N hN ↦ ?_⟩
  have hT_le : T ≤ ((N + 1 : ℕ) : ℝ≥0) :=
    hN₀.trans (by exact_mod_cast (by omega : N₀ ≤ N + 1))
  let η' : ℝ≥0∞ := min η 1
  have hη'_pos : 0 < η' := lt_min hη zero_lt_one
  have hη'_top : η' ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _)
  filter_upwards [(h_unif_prob N ε hε).eventually
    (gt_mem_nhds (ENNReal.toReal_pos hη'_pos.ne' hη'_top))] with n hn
  calc P {ω | ∃ t ≤ T, ε < dist (X n ω t) (Y N n ω t)}
      ≤ P {ω | ∃ t ≤ ((N + 1 : ℕ) : ℝ≥0), ε < dist (X n ω t) (Y N n ω t)} :=
        measure_mono fun ω ⟨t, ht, hgt⟩ ↦ ⟨t, ht.trans hT_le, hgt⟩
    _ = ENNReal.ofReal (P.real {ω | ∃ t ≤ ((N + 1 : ℕ) : ℝ≥0), ε < dist (X n ω t) (Y N n ω t)}) :=
        (ENNReal.ofReal_toReal (measure_ne_top P _)).symm
    _ < ENNReal.ofReal η'.toReal :=
        (ENNReal.ofReal_lt_ofReal_iff (ENNReal.toReal_pos hη'_pos.ne' hη'_top)).mpr hn
    _ = η' := ENNReal.ofReal_toReal hη'_top
    _ ≤ η := min_le_left _ _

/-- **Multivariate Martingale Functional Central Limit Theorem** (deterministic continuous
covariance specialization of Touati 1992, Theorem 1 part 2): under predictable quadratic variation
convergence `(H1)`, conditional Lindeberg condition `(H2)`, `Continuous Vlim`, and positive
semidefinite increments of `Vlim` (`Vlim 0 = 0` is derived from `τ 0 = 0` and `(H1)`), there exists
a continuous centered Gaussian process `G` starting at `0` with covariance `Vlim (min s t)` such
that the rescaled càdlàg martingale paths `t ↦ V_n M_{τ(nt)}` converge in distribution to `G` in
`SkorokhodSpace (EuclideanSpace ℝ (Fin d))`. -/
theorem tendstoInDistribution_martingale_fclt
    {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} {d : ℕ}
    {M : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hM0 : ∀ ω, M 0 ω = 0)
    (hM_L2 : ∀ k, MemLp (fun ω ↦ M (k + 1) ω - M k ω) 2 P)
    (hM_mart : Martingale M ℱ P)
    {V : ℕ → Matrix (Fin d) (Fin d) ℝ} {τ : ℝ≥0 → ℕ}
    (hτ0 : τ 0 = 0) (hτ_mono : Monotone τ)
    (hτ_rc : ∀ t : ℝ≥0, ∀ᶠ s in 𝓝[>] t, τ s = τ t)
    {Vlim : ℝ≥0 → Matrix (Fin d) (Fin d) ℝ}
    (hH1 : ∀ (t : ℝ≥0) (a b : Fin d) (ε : ℝ), 0 < ε →
      Tendsto (fun n ↦ P.real {ω | ε ≤ |(V n * predictableQuadVarMatrix M ℱ P
        (τ ((n : ℝ≥0) * t)) ω * (V n)ᵀ) a b - Vlim t a b|}) atTop (𝓝 0))
    (hH2 : ∀ (t : ℝ≥0) (ε : ℝ), 0 < ε → ∀ δ : ℝ, 0 < δ →
      Tendsto (fun n ↦ P.real {ω | δ ≤ condLindebergSum M ℱ P (V n)
        (τ ((n : ℝ≥0) * t)) ε ω}) atTop (𝓝 0))
    (hV_psd : ∀ s t : ℝ≥0, s ≤ t → (Vlim t - Vlim s).PosSemidef)
    (hV_cont : Continuous Vlim) :
    ∃ (Ω' : Type) (_ : MeasurableSpace Ω') (P' : Measure Ω') (_ : IsProbabilityMeasure P')
      (G : Ω' → C(ℝ≥0, EuclideanSpace ℝ (Fin d))),
      Measurable G ∧
      (∀ ω', G ω' 0 = 0) ∧
      IsGaussianProcess (fun t ω' ↦ G ω' t) P' ∧
      (∀ t : ℝ≥0, ∫ ω', G ω' t ∂P' = 0) ∧
      (∀ (s t : ℝ≥0) (a b : Fin d), s ≤ t →
        ∫ ω', G ω' s a * G ω' t b ∂P' = Vlim s a b) ∧
      TendstoInDistribution (fun n ↦ rescaledMartingalePath (V n) M τ hτ_mono hτ_rc n) atTop
        (fun ω' ↦ SkorokhodSpace.ofContinuous (G ω')) (fun _ ↦ P) P' := by
  have hV0 : Vlim 0 = 0 := by
    ext a b
    by_contra hne
    have htend := hH1 0 a b |Vlim 0 a b| (abs_pos.mpr hne)
    have hconst : (fun n : ℕ ↦ P.real {ω | |Vlim 0 a b| ≤
        |(V n * predictableQuadVarMatrix M ℱ P (τ ((n : ℝ≥0) * 0)) ω * (V n)ᵀ) a b -
          Vlim 0 a b|}) = fun _ ↦ (1 : ℝ) := by
      ext n
      have hset : {ω | |Vlim 0 a b| ≤
          |(V n * predictableQuadVarMatrix M ℱ P (τ ((n : ℝ≥0) * 0)) ω * (V n)ᵀ) a b -
            Vlim 0 a b|} = Set.univ := by
        ext ω
        simp [mul_zero, hτ0]
      rw [hset]
      simp only [Measure.real, measure_univ, ENNReal.toReal_one]
    rw [hconst] at htend
    exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds htend)
  obtain ⟨Ω', mΩ', P', hP', G, hG_meas, hG0, hG_gauss, hG_mean, hG_cov⟩ :=
    exists_continuous_centered_gaussianProcess hV0 hV_psd hV_cont
  exact ⟨Ω', mΩ', P', hP', G, hG_meas, hG0, hG_gauss, hG_mean, hG_cov,
    tendstoInDistribution_rescaledMartingalePath_of_isGaussianProcess
      hM0 hM_L2 hM_mart hτ0 hτ_mono hτ_rc hH1 hH2 hV_cont hG_meas hG_gauss hG_mean hG_cov⟩

end MainTheorem

end PaperLib.ProbabilityTheory
