module

public import PaperLib.Probability.Renewal.UniformRenewal.UniformKey
public import TauCeti.MeasureTheory.Measure.TotalVariation.Basic
public import TauCeti.Probability.Renewal.Excess.Limit

/-!
# Total-Variation Convergence of Excess Life for Spread-Out Interarrival Laws

This module proves that for i.i.d. nonnegative increments $T_n$ on a probability space $(\Omega, P)$
whose common law $F = P.\mathrm{map}(T_0)$ has finite mean and spread-out pushforward to
$\mathbb{R}$, the law of the residual waiting time (`renewalExcess`) converges in total variation
distance (`etvDist` and `tvDist`) to the equilibrium excess-life distribution
(`equilibriumExcessLaw`) as $t \to \infty$.

By conditioning on the renewal arrival immediately preceding $t$, for every Borel event
$B \subseteq \mathbb{R}$, the event probability $P((E_t : \mathbb{R}) \in B)$ equals the renewal
convolution $(z_B * U)(t)$ of $z_B(v) = F(\{u > v \mid u - v \in B\})$, which is uniformly
dominated across all measurable $B$ by the integrable tail envelope $g(v) = F((v, \infty))$.
Applying the indexed-family Arjas–Nummelin–Tweedie uniform key renewal theorem yields uniform
eventwise convergence to $F.\mathrm{equilibriumExcessLaw}(B)$, and hence total-variation
convergence.

## Main declarations

- `TauCeti.Probability.tendsto_etvDist_renewalExcess_equilibriumExcessLaw`,
  `TauCeti.Probability.tendsto_tvDist_renewalExcess_equilibriumExcessLaw`: total-variation
  convergence of `renewalExcess` to `equilibriumExcessLaw` under spread-out real pushforward.
- `TauCeti.Probability.tendsto_tvDist_renewalExcess_equilibriumExcessLaw_of_absolutelyContinuous`:
  specialization when `(P.map (T 0)).map (↑) ≪ volume`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Function Topology TauCeti
open scoped ENNReal NNReal MeasureTheory

namespace TauCeti.Probability

/-- On a nonexplosive path, the excess at `t` lies in a Borel set `B ⊆ ℝ` if and only if for some
arrival index `n`, `arrival T n ω ≤ t < arrival T (n + 1) ω` and `arrival T (n + 1) ω - t ∈ B`. -/
private lemma renewalExcess_coe_mem_iff {Ω : Type*} {T : ℕ → Ω → ℝ≥0} {ω : Ω}
    (hω : Tendsto (fun n ↦ arrival T n ω) atTop atTop) (t : ℝ≥0) (B : Set ℝ) :
    (renewalExcess T t ω : ℝ) ∈ B ↔
      ∃ n, arrival T n ω ≤ t ∧ t < arrival T (n + 1) ω ∧
        ((arrival T (n + 1) ω - t : ℝ≥0) : ℝ) ∈ B := by
  constructor
  · intro hB
    rw [renewalExcess_def] at hB
    exact ⟨renewalCountNat T t ω, arrival_renewalCountNat_le hω t,
      lt_arrival_renewalCountNat_succ hω t, hB⟩
  · rintro ⟨n, hs, ht_lt, hB⟩
    have hN : renewalCountNat T t ω = n := (renewalCountNat_eq_iff hω).2 ⟨hs, ht_lt⟩
    simpa [renewalExcess_def, hN] using hB

private lemma measurable_measure_shifted_event (F : Measure ℝ≥0) [IsFiniteMeasure F]
    {B : Set ℝ} (hB : MeasurableSet B) :
    Measurable fun v : ℝ≥0 ↦ F {u : ℝ≥0 | v < u ∧ ((u - v : ℝ≥0) : ℝ) ∈ B} := by
  have hp : MeasurableSet {p : ℝ≥0 × ℝ≥0 | p.1 < p.2 ∧ ((p.2 - p.1 : ℝ≥0) : ℝ) ∈ B} :=
    (measurableSet_lt measurable_fst measurable_snd).inter
      ((measurable_coe_nnreal_real.comp (measurable_snd.sub measurable_fst)) hB)
  have hsec : (fun v : ℝ≥0 ↦ F {u : ℝ≥0 | v < u ∧ ((u - v : ℝ≥0) : ℝ) ∈ B}) =
      fun v ↦ ∫⁻ u, {p : ℝ≥0 × ℝ≥0 | p.1 < p.2 ∧ ((p.2 - p.1 : ℝ≥0) : ℝ) ∈ B}.indicator
        1 (v, u) ∂F := by
    ext v
    have hmv : MeasurableSet {u : ℝ≥0 | v < u ∧ ((u - v : ℝ≥0) : ℝ) ∈ B} :=
      (measurableSet_lt measurable_const measurable_id).inter
        ((measurable_coe_nnreal_real.comp (measurable_id.sub_const v)) hB)
    rw [← lintegral_indicator_one hmv]
    exact lintegral_congr fun u ↦ by
      by_cases hu : v < u ∧ ((u - v : ℝ≥0) : ℝ) ∈ B
      · rw [indicator_of_mem (show u ∈ {u : ℝ≥0 | v < u ∧ ((u - v : ℝ≥0) : ℝ) ∈ B} from hu),
          indicator_of_mem (show (v, u) ∈ {p : ℝ≥0 × ℝ≥0 | p.1 < p.2 ∧
            ((p.2 - p.1 : ℝ≥0) : ℝ) ∈ B} from hu)]
        rfl
      · rw [indicator_of_notMem (show u ∉ {u : ℝ≥0 | v < u ∧ ((u - v : ℝ≥0) : ℝ) ∈ B} from hu),
          indicator_of_notMem (show (v, u) ∉ {p : ℝ≥0 × ℝ≥0 | p.1 < p.2 ∧
            ((p.2 - p.1 : ℝ≥0) : ℝ) ∈ B} from hu)]
  rw [hsec]
  exact (measurable_one.indicator hp).lintegral_prod_right'

/-- Renewal convolution representation for `P((renewalExcess T t ω : ℝ) ∈ B)` for an arbitrary
measurable event `B ⊆ ℝ`. -/
private lemma measureReal_renewalExcess_mem {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {T : ℕ → Ω → ℝ≥0} (hT : ∀ n, Measurable (T n)) (hindep : iIndepFun T P)
    (hid : ∀ n, IdentDistrib (T n) (T 0) P P) (hzero : P {ω | T 0 ω = 0} < 1)
    (t : ℝ≥0) {B : Set ℝ} (hB : MeasurableSet B) :
    P.real {ω | (renewalExcess T t ω : ℝ) ∈ B} =
      renewalConv (fun v ↦ (P.map (T 0)).real
        {u : ℝ≥0 | v < u ∧ ((u - v : ℝ≥0) : ℝ) ∈ B}) (P.map (T 0)).renewalMeasure t := by
  have := hindep.isProbabilityMeasure
  let F := P.map (T 0)
  let E_n (n : ℕ) : Set Ω :=
    {ω | arrival T n ω ≤ t ∧ t < arrival T (n + 1) ω ∧
      ((arrival T (n + 1) ω - t : ℝ≥0) : ℝ) ∈ B}
  have hEn_meas (n : ℕ) : MeasurableSet (E_n n) :=
    (measurableSet_le (measurable_arrival hT n) measurable_const).inter
      ((measurableSet_lt measurable_const (measurable_arrival hT (n + 1))).inter
        ((measurable_coe_nnreal_real.comp ((measurable_arrival hT (n + 1)).sub_const t)) hB))
  have hEn_disj : Pairwise (Disjoint on E_n) := by
    refine (pairwise_disjoint_on E_n).2 fun m n hmn ↦ disjoint_left.2 fun ω hm hn ↦ ?_
    have hle := monotone_arrival T ω (Nat.succ_le_of_lt hmn)
    exact (hm.2.1.trans_le (hle.trans hn.1)).false
  have hae : {ω | (renewalExcess T t ω : ℝ) ∈ B} =ᵐ[P] ⋃ n, E_n n := by
    refine eventuallyEqSet_iff.2 ?_
    filter_upwards [ae_tendsto_arrival_atTop hindep hid hzero] with ω hω
    simpa only [mem_iUnion, E_n, mem_ofPred_eq] using renewalExcess_coe_mem_iff hω t B
  have hterm (n : ℕ) : P (E_n n) =
      ∫⁻ s in Iic t, F {u : ℝ≥0 | t - s < u ∧ ((u - (t - s) : ℝ≥0) : ℝ) ∈ B}
        ∂F.convolutionPower n := by
    have hS : arrival T n = ∑ j ∈ Finset.range n, T j := by ext ω; simp [arrival_def]
    have hind : IndepFun (arrival T n) (T n) P := hS ▸ hindep.indepFun_sum_range_succ hT n
    have hpair : Measurable fun ω ↦ (arrival T n ω, T n ω) :=
      (measurable_arrival hT n).prodMk (hT n)
    have hmap : P.map (fun ω ↦ (arrival T n ω, T n ω)) =
        (F.convolutionPower n).prod F := by
      rw [(indepFun_iff_map_prod_eq_prod_map_map (measurable_arrival hT n).aemeasurable
        (hT n).aemeasurable).1 hind, (hasLaw_arrival hindep hid n).map_eq, (hid n).map_eq]
    let Q : Set (ℝ≥0 × ℝ≥0) :=
      {p | p.1 ≤ t ∧ t < p.1 + p.2 ∧ ((p.1 + p.2 - t : ℝ≥0) : ℝ) ∈ B}
    have hQ : MeasurableSet Q :=
      (measurableSet_le measurable_fst measurable_const).inter
        ((measurableSet_lt measurable_const (measurable_fst.add measurable_snd)).inter
          ((measurable_coe_nnreal_real.comp
            ((measurable_fst.add measurable_snd).sub_const t)) hB))
    have hset : E_n n = (fun ω ↦ (arrival T n ω, T n ω)) ⁻¹' Q := by
      ext ω; simp [E_n, Q, arrival_succ]
    rw [hset, ← Measure.map_apply hpair hQ, hmap, Measure.prod_apply hQ,
      ← lintegral_indicator measurableSet_Iic]
    refine lintegral_congr fun s ↦ ?_
    by_cases hs : s ≤ t
    · rw [indicator_of_mem (mem_Iic.2 hs)]
      congr 1
      ext u
      simp only [Q, mem_preimage, mem_ofPred_eq, hs, true_and, tsub_lt_iff_left hs]
      refine and_congr_right fun htu ↦ ?_
      have heq_nn : s + u - t = u - (t - s) := by
        apply NNReal.coe_injective
        rw [NNReal.coe_sub htu.le, NNReal.coe_add,
          NNReal.coe_sub ((tsub_lt_iff_left hs).2 htu).le, NNReal.coe_sub hs]
        ring
      rw [heq_nn]
    · rw [indicator_of_notMem (show s ∉ Iic t from hs)]
      simp [Q, hs]
  have hP_eq : P {ω | (renewalExcess T t ω : ℝ) ∈ B} =
      ∫⁻ s in Iic t, F {u : ℝ≥0 | t - s < u ∧ ((u - (t - s) : ℝ≥0) : ℝ) ∈ B}
        ∂F.renewalMeasure := by
    rw [measure_congr hae, measure_iUnion hEn_disj hEn_meas, Measure.renewalMeasure_def,
      Measure.restrict_sum _ measurableSet_Iic, lintegral_sum_measure]
    exact tsum_congr hterm
  have hmeas_s : Measurable fun s : ℝ≥0 ↦
      F.real {u : ℝ≥0 | t - s < u ∧ ((u - (t - s) : ℝ≥0) : ℝ) ∈ B} :=
    ENNReal.measurable_toReal.comp
      ((measurable_measure_shifted_event F hB).comp (measurable_const.sub measurable_id))
  rw [measureReal_def, hP_eq, renewalConv_def,
    integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ measureReal_nonneg)
      hmeas_s.aestronglyMeasurable]
  congr 1
  exact setLIntegral_congr_fun measurableSet_Iic fun s _ ↦
    (ofReal_measureReal (measure_ne_top F _)).symm

/-- Tonelli identity identifying the integrated shifted event mass with
`F.equilibriumExcessLaw.real B`. -/
private lemma equilibriumExcessLaw_real_eq_integral_shifted_event
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    {B : Set ℝ} (hB : MeasurableSet B) :
    F.equilibriumExcessLaw.real B =
      ((∫⁻ u, (u : ℝ≥0∞) ∂F)⁻¹).toReal *
        ∫ x in Ioi (0 : ℝ),
          F.real {u : ℝ≥0 | x.toNNReal < u ∧ ((u - x.toNNReal : ℝ≥0) : ℝ) ∈ B} := by
  let S : Set (ℝ × ℝ≥0) := {p | p.1 < (p.2 : ℝ) ∧ (p.2 : ℝ) - p.1 ∈ B}
  have hp : MeasurableSet S :=
    (measurableSet_lt measurable_fst (measurable_coe_nnreal_real.comp measurable_snd)).inter
      (((measurable_coe_nnreal_real.comp measurable_snd).sub measurable_fst) hB)
  have htonelli :
      ∫⁻ x in Ioi (0 : ℝ), F {u : ℝ≥0 | x < (u : ℝ) ∧ (u : ℝ) - x ∈ B} =
        ∫⁻ w in B ∩ Ioi (0 : ℝ), F {u : ℝ≥0 | w < (u : ℝ)} := by
    let indF : ℝ → ℝ≥0 → ℝ≥0∞ := fun x u ↦ S.indicator 1 (x, u)
    have hind_meas : Measurable (Function.uncurry indF) := measurable_one.indicator hp
    have hlhs : ∫⁻ x in Ioi (0 : ℝ), F {u : ℝ≥0 | x < (u : ℝ) ∧ (u : ℝ) - x ∈ B} =
        ∫⁻ x in Ioi (0 : ℝ), ∫⁻ u, indF x u ∂F := by
      refine setLIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
      have hmx : MeasurableSet {u : ℝ≥0 | x < (u : ℝ) ∧ (u : ℝ) - x ∈ B} :=
        (measurableSet_lt measurable_const measurable_coe_nnreal_real).inter
          ((measurable_coe_nnreal_real.sub_const x) hB)
      rw [← lintegral_indicator_one hmx]
      refine lintegral_congr fun u ↦ ?_
      dsimp only [indF]
      by_cases hu : x < (u : ℝ) ∧ (u : ℝ) - x ∈ B
      · rw [indicator_of_mem (show u ∈ {u : ℝ≥0 | x < (u : ℝ) ∧ (u : ℝ) - x ∈ B} from hu),
          indicator_of_mem (show (x, u) ∈ S from hu)]
        rfl
      · rw [indicator_of_notMem (show u ∉ {u : ℝ≥0 | x < (u : ℝ) ∧ (u : ℝ) - x ∈ B} from hu),
          indicator_of_notMem (show (x, u) ∉ S from hu)]
    rw [hlhs, lintegral_lintegral_swap hind_meas.aemeasurable]
    have hinner (u : ℝ≥0) : ∫⁻ x in Ioi (0 : ℝ), indF x u =
        ∫⁻ w in B ∩ Ioi (0 : ℝ), {v : ℝ | v < (u : ℝ)}.indicator 1 w := by
      rw [← lintegral_indicator measurableSet_Ioi,
        ← lintegral_indicator (hB.inter measurableSet_Ioi)]
      let φ : ℝ → ℝ≥0∞ := (Ioi (0 : ℝ)).indicator (fun x ↦ indF x u)
      change ∫⁻ x, φ x ∂volume = _
      have hrefl := (Measure.measurePreserving_sub_left (volume : Measure ℝ) (u : ℝ)).lintegral_comp
        (f := φ) ((measurable_one.indicator (hp.preimage (measurable_id.prodMk
          measurable_const))).indicator measurableSet_Ioi)
      rw [← hrefl]
      refine lintegral_congr fun w ↦ ?_
      dsimp only [Function.comp_apply, φ, indF]
      by_cases hw_pos : 0 < w
      · by_cases hwu : w < (u : ℝ)
        · have huw_pos : (u : ℝ) - w ∈ Ioi (0 : ℝ) := sub_pos.2 hwu
          have hsub_sub : (u : ℝ) - ((u : ℝ) - w) = w := sub_sub_cancel _ _
          rw [indicator_of_mem huw_pos]
          by_cases hwB : w ∈ B
          · have hmem1 : ((u : ℝ) - w, u) ∈ S :=
              ⟨sub_lt_self (u : ℝ) hw_pos, by rw [hsub_sub]; exact hwB⟩
            have hmem2 : w ∈ B ∩ Ioi (0 : ℝ) := ⟨hwB, hw_pos⟩
            rw [indicator_of_mem hmem1, indicator_of_mem hmem2,
              indicator_of_mem (show w ∈ {v : ℝ | v < (u : ℝ)} from hwu)]
            rfl
          · have hnot1 : ((u : ℝ) - w, u) ∉ S := by
              rintro ⟨-, h2⟩; rw [hsub_sub] at h2; exact hwB h2
            have hnot2 : w ∉ B ∩ Ioi (0 : ℝ) := fun h ↦ hwB h.1
            rw [indicator_of_notMem hnot1, indicator_of_notMem hnot2]
        · have hnot_pos : (u : ℝ) - w ∉ Ioi (0 : ℝ) := by simp only [mem_Ioi]; linarith
          rw [indicator_of_notMem hnot_pos]
          by_cases hwB : w ∈ B
          · have hmem2 : w ∈ B ∩ Ioi (0 : ℝ) := ⟨hwB, hw_pos⟩
            rw [indicator_of_mem hmem2,
              indicator_of_notMem (show w ∉ {v : ℝ | v < (u : ℝ)} from hwu)]
          · have hnot2 : w ∉ B ∩ Ioi (0 : ℝ) := fun h ↦ hwB h.1
            rw [indicator_of_notMem hnot2]
      · have hnot2 : w ∉ B ∩ Ioi (0 : ℝ) := fun h ↦ hw_pos h.2
        by_cases hwu : w < (u : ℝ)
        · have huw_pos : (u : ℝ) - w ∈ Ioi (0 : ℝ) := sub_pos.2 hwu
          have hnot_lt : ¬ (u : ℝ) - w < (u : ℝ) := by linarith
          have hnot1 : ((u : ℝ) - w, u) ∉ S := fun h ↦ hnot_lt h.1
          rw [indicator_of_mem huw_pos, indicator_of_notMem hnot1, indicator_of_notMem hnot2]
        · have hnot_pos : (u : ℝ) - w ∉ Ioi (0 : ℝ) := by simp only [mem_Ioi]; linarith
          rw [indicator_of_notMem hnot_pos, indicator_of_notMem hnot2]
    simp_rw [hinner]
    have hprod2 : Measurable fun p : ℝ≥0 × ℝ ↦ ({v : ℝ | v < (p.1 : ℝ)}.indicator
        (1 : ℝ → ℝ≥0∞) p.2) := by
      have hset2 : MeasurableSet {p : ℝ≥0 × ℝ | p.2 < (p.1 : ℝ)} :=
        measurableSet_lt measurable_snd (measurable_coe_nnreal_real.comp measurable_fst)
      have heq2 : (fun p : ℝ≥0 × ℝ ↦ {v : ℝ | v < (p.1 : ℝ)}.indicator (1 : ℝ → ℝ≥0∞) p.2) =
          {p : ℝ≥0 × ℝ | p.2 < (p.1 : ℝ)}.indicator 1 := by
        funext p
        rcases p with ⟨u, w⟩
        by_cases h : w < (u : ℝ)
        · rw [indicator_of_mem (show w ∈ {v : ℝ | v < (u : ℝ)} from h),
            indicator_of_mem (show (u, w) ∈ {p : ℝ≥0 × ℝ | p.2 < (p.1 : ℝ)} from h)]
          rfl
        · rw [indicator_of_notMem (show w ∉ {v : ℝ | v < (u : ℝ)} from h),
            indicator_of_notMem (show (u, w) ∉ {p : ℝ≥0 × ℝ | p.2 < (p.1 : ℝ)} from h)]
      rw [heq2]
      exact measurable_one.indicator hset2
    rw [lintegral_lintegral_swap hprod2.aemeasurable]
    refine setLIntegral_congr_fun (hB.inter measurableSet_Ioi) fun w _ ↦ ?_
    have heq_ind : (fun u : ℝ≥0 ↦ {v : ℝ | v < (u : ℝ)}.indicator (1 : ℝ → ℝ≥0∞) w) =
        {u : ℝ≥0 | w < (u : ℝ)}.indicator 1 := by
      funext u
      by_cases h : w < (u : ℝ)
      · rw [indicator_of_mem (show w ∈ {v : ℝ | v < (u : ℝ)} from h),
          indicator_of_mem (show u ∈ {u : ℝ≥0 | w < (u : ℝ)} from h)]
        rfl
      · rw [indicator_of_notMem (show w ∉ {v : ℝ | v < (u : ℝ)} from h),
          indicator_of_notMem (show u ∉ {u : ℝ≥0 | w < (u : ℝ)} from h)]
    rw [heq_ind, lintegral_indicator_one
      (measurableSet_lt measurable_const measurable_coe_nnreal_real)]
  have hreal_nn : EqOn
      (fun x : ℝ ↦ F {u : ℝ≥0 | x.toNNReal < u ∧ ((u - x.toNNReal : ℝ≥0) : ℝ) ∈ B})
      (fun x : ℝ ↦ F {u : ℝ≥0 | x < (u : ℝ) ∧ (u : ℝ) - x ∈ B}) (Ioi 0) := by
    intro x hx
    dsimp only
    congr 1
    ext u
    have hlt_iff : x.toNNReal < u ↔ x < (u : ℝ) := Real.toNNReal_lt_iff_lt_coe hx.le
    refine ⟨fun ⟨h1, h2⟩ ↦ ⟨hlt_iff.1 h1, ?_⟩, fun ⟨h1, h2⟩ ↦ ⟨hlt_iff.2 h1, ?_⟩⟩
    · simpa [NNReal.coe_sub h1.le, Real.coe_toNNReal x hx.le] using h2
    · have h1' := hlt_iff.2 h1
      simpa [NNReal.coe_sub h1'.le, Real.coe_toNNReal x hx.le] using h2
  have hmeas_lhs : Measurable fun x : ℝ ↦
      F {u : ℝ≥0 | x.toNNReal < u ∧ ((u - x.toNNReal : ℝ≥0) : ℝ) ∈ B} :=
    (measurable_measure_shifted_event F hB).comp measurable_real_toNNReal
  rw [measureReal_def, F.equilibriumExcessLaw_apply hB, ENNReal.toReal_mul,
    ← htonelli, ← setLIntegral_congr_fun measurableSet_Ioi hreal_nn,
    ← integral_toReal hmeas_lhs.aemeasurable (ae_of_all _ fun _ ↦ measure_lt_top F _)]
  rfl

/-- **Total-Variation Convergence of `renewalExcess` to `equilibriumExcessLaw` (`etvDist` Form).**
Let `T : ℕ → Ω → ℝ≥0` be i.i.d. increments on a probability space `(Ω, P)` whose common law
`F = P.map (T 0)` has finite mean and spread-out pushforward to `ℝ`. Then the law of the excess
`renewalExcess T t` (pushed forward to `ℝ`) converges in extended total variation distance
`etvDist` to `F.equilibriumExcessLaw` as `t → ∞`. -/
theorem tendsto_etvDist_renewalExcess_equilibriumExcessLaw
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {T : ℕ → Ω → ℝ≥0}
    (hT : ∀ n, Measurable (T n)) (hindep : iIndepFun T P)
    (hid : ∀ n, IdentDistrib (T n) (T 0) P P)
    (hspread : ((P.map (T 0)).map ((↑) : ℝ≥0 → ℝ)).IsSpreadOut)
    (hmean : (∫⁻ u, (u : ℝ≥0∞) ∂P.map (T 0)) ≠ ∞) :
    Tendsto (fun t : ℝ≥0 ↦
      etvDist (P.map (fun ω ↦ (renewalExcess T t ω : ℝ))) (P.map (T 0)).equilibriumExcessLaw)
      atTop (𝓝 0) := by
  have := hindep.isProbabilityMeasure
  let F := P.map (T 0)
  have hF0 : F {0} < 1 := Measure.measure_singleton_zero_lt_one_of_isSpreadOut_map_coe hspread
  have hzero : P {ω | T 0 ω = 0} < 1 := by
    rwa [Measure.map_apply (hT 0) (measurableSet_singleton 0)] at hF0
  have := F.isProbabilityMeasure_equilibriumExcessLaw_of_measure_singleton_lt_one hF0 hmean
  let g : ℝ≥0 → ℝ := fun v ↦ F.real (Ioi v)
  have hg_meas : Measurable g :=
    Antitone.measurable fun _ _ h ↦ measureReal_mono (Ioi_subset_Ioi h)
  have hg0 (v : ℝ≥0) : 0 ≤ g v := measureReal_nonneg
  have hgM : ∃ M, ∀ v, g v ≤ M := ⟨1, fun v ↦ by
    calc
      F.real (Ioi v) ≤ F.real Set.univ := measureReal_mono (subset_univ _)
      _ = 1 := probReal_univ⟩
  have hg_int : IntegrableOn (fun x : ℝ ↦ g x.toNNReal) (Ioi 0) volume := by
    simpa [g] using F.integrableOn_Ioi_measureReal_tail_add 0 hmean
  have hg_lim : Tendsto g atTop (𝓝 0) := by
    have hseq : Tendsto (fun n : ℕ ↦ F (Ioi (n : ℝ≥0))) atTop (𝓝 0) := by
      have hempty : (⋂ n : ℕ, Ioi (n : ℝ≥0)) = ∅ := by
        ext u
        simp only [mem_iInter, mem_Ioi, mem_empty_iff_false, iff_false, not_forall, not_lt]
        exact exists_nat_ge u
      have h := tendsto_measure_iInter_atTop (μ := F) (s := fun n : ℕ ↦ Ioi (n : ℝ≥0))
        (fun n ↦ measurableSet_Ioi.nullMeasurableSet)
        (fun m n hmn ↦ Ioi_subset_Ioi ((Nat.cast_le (α := ℝ≥0)).2 hmn)) ⟨0, measure_ne_top F _⟩
      simpa [hempty, Function.comp_def] using h
    have hseq_real : Tendsto (fun n : ℕ ↦ g n) atTop (𝓝 0) := by
      simpa only [Function.comp_def, ENNReal.toReal_zero, g, measureReal_def] using
        (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hseq
    refine Metric.tendsto_atTop.2 fun ε hε ↦ ?_
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hseq_real ε hε
    refine ⟨N, fun v hv ↦ ?_⟩
    have hle : g v ≤ g N := measureReal_mono (Ioi_subset_Ioi hv)
    have hNv := hN N le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hg0 _)] at hNv ⊢
    exact hle.trans_lt hNv
  let SubM := {B : Set ℝ // MeasurableSet B}
  let z : SubM → ℝ≥0 → ℝ := fun B v ↦
    F.real {u : ℝ≥0 | v < u ∧ ((u - v : ℝ≥0) : ℝ) ∈ B.1}
  have hz_meas (B : SubM) : Measurable (z B) :=
    ENNReal.measurable_toReal.comp (measurable_measure_shifted_event F B.2)
  have hzg (B : SubM) (v : ℝ≥0) : |z B v| ≤ g v := by
    rw [abs_of_nonneg measureReal_nonneg]
    exact measureReal_mono fun u hu ↦ hu.1
  refine ENNReal.tendsto_nhds_zero.2 fun ε hε ↦ ?_
  let δ : ℝ := (min ε 1).toReal / 3
  have hδ_pos : 0 < δ := by
    have hmin_pos : 0 < min ε 1 := lt_min hε zero_lt_one
    have hmin_top : min ε 1 < ∞ := (min_le_right ε 1).trans_lt ENNReal.one_lt_top
    exact div_pos (ENNReal.toReal_pos hmin_pos.ne' hmin_top.ne) (by norm_num)
  filter_upwards [eventually_abs_renewalConv_family_sub_lt_of_isSpreadOut_map_coe F hspread
    hz_meas hg_meas hg0 hgM hg_int hg_lim hzg hδ_pos] with t ht
  have hmeas_exc : Measurable (fun ω ↦ (renewalExcess T t ω : ℝ)) :=
    measurable_coe_nnreal_real.comp (measurable_renewalExcess hT t)
  have h_etv_le : etvDist (P.map (fun ω ↦ (renewalExcess T t ω : ℝ))) F.equilibriumExcessLaw ≤
      2 * ENNReal.ofReal δ := by
    rw [etvDist_le_two_mul_iff (by simp)]
    intro A hA
    have hA_diff := ht ⟨A, hA⟩
    rw [← measureReal_renewalExcess_mem hT hindep hid hzero t hA,
      ← equilibriumExcessLaw_real_eq_integral_shifted_event F hA] at hA_diff
    have hmap_real : (P.map (fun ω ↦ (renewalExcess T t ω : ℝ))).real A =
        P.real {ω | (renewalExcess T t ω : ℝ) ∈ A} :=
      map_measureReal_apply hmeas_exc hA
    have hreal_le : (P.map (fun ω ↦ (renewalExcess T t ω : ℝ))).real A ≤
        F.equilibriumExcessLaw.real A + δ := by
      rw [hmap_real]
      linarith [(le_abs_self _).trans hA_diff.le]
    have hlhs : P.map (fun ω ↦ (renewalExcess T t ω : ℝ)) A =
        ENNReal.ofReal ((P.map (fun ω ↦ (renewalExcess T t ω : ℝ))).real A) :=
      (ofReal_measureReal (measure_ne_top _ _)).symm
    have hrhs : F.equilibriumExcessLaw A + ENNReal.ofReal δ =
        ENNReal.ofReal (F.equilibriumExcessLaw.real A + δ) := by
      rw [ENNReal.ofReal_add measureReal_nonneg hδ_pos.le, ofReal_measureReal]
    rw [hlhs, hrhs]
    exact ENNReal.ofReal_le_ofReal hreal_le
  refine h_etv_le.trans ?_
  have h2δ : 2 * ENNReal.ofReal δ ≤ min ε 1 := by
    have hmin_top : min ε 1 ≠ ∞ := ((min_le_right ε 1).trans_lt ENNReal.one_lt_top).ne
    have h2 : (2 : ℝ≥0∞) * ENNReal.ofReal δ = ENNReal.ofReal (2 * δ) := by
      rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
    rw [h2, ← ENNReal.ofReal_toReal hmin_top]
    exact ENNReal.ofReal_le_ofReal (by dsimp [δ]; linarith [ENNReal.toReal_nonneg (a := min ε 1)])
  exact h2δ.trans (min_le_left ε 1)

/-- **Total-Variation Convergence of `renewalExcess` to `equilibriumExcessLaw` (`tvDist` Form).** -/
theorem tendsto_tvDist_renewalExcess_equilibriumExcessLaw
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {T : ℕ → Ω → ℝ≥0}
    (hT : ∀ n, Measurable (T n)) (hindep : iIndepFun T P)
    (hid : ∀ n, IdentDistrib (T n) (T 0) P P)
    (hspread : ((P.map (T 0)).map ((↑) : ℝ≥0 → ℝ)).IsSpreadOut)
    (hmean : (∫⁻ u, (u : ℝ≥0∞) ∂P.map (T 0)) ≠ ∞) :
    Tendsto (fun t : ℝ≥0 ↦
      tvDist (P.map (fun ω ↦ (renewalExcess T t ω : ℝ))) (P.map (T 0)).equilibriumExcessLaw)
      atTop (𝓝 0) := by
  simpa only [Function.comp_def, ENNReal.toReal_zero, tvDist] using
    (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp
      (tendsto_etvDist_renewalExcess_equilibriumExcessLaw hT hindep hid hspread hmean)

/-- **Total-Variation Convergence of `renewalExcess` for Absolutely Continuous Half-Line Laws.** -/
theorem tendsto_tvDist_renewalExcess_equilibriumExcessLaw_of_absolutelyContinuous
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {T : ℕ → Ω → ℝ≥0}
    (hT : ∀ n, Measurable (T n)) (hindep : iIndepFun T P)
    (hid : ∀ n, IdentDistrib (T n) (T 0) P P)
    (hac : (P.map (T 0)).map ((↑) : ℝ≥0 → ℝ) ≪ volume)
    (hmean : (∫⁻ u, (u : ℝ≥0∞) ∂P.map (T 0)) ≠ ∞) :
    Tendsto (fun t : ℝ≥0 ↦
      tvDist (P.map (fun ω ↦ (renewalExcess T t ω : ℝ))) (P.map (T 0)).equilibriumExcessLaw)
      atTop (𝓝 0) := by
  have := hindep.isProbabilityMeasure
  exact tendsto_tvDist_renewalExcess_equilibriumExcessLaw hT hindep hid
    (Measure.isSpreadOut_map_coe_of_absolutelyContinuous hac) hmean

end TauCeti.Probability
