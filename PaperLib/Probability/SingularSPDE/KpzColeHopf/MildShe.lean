module

public import PaperLib.Probability.SingularSPDE.KpzColeHopf.SheChaos
public import PaperLib.Probability.SingularSPDE.KpzColeHopf.ChaosHyper
public import PaperLib.Probability.SingularSPDE.KpzColeHopf.WickExpansion
public import PaperLib.Probability.SingularSPDE.KpzColeHopf.WalshPredictable

/-!
# Unique Mild Itô–Walsh Solution for the Periodic 1D Multiplicative SHE

This module constructs the canonical continuous, adapted mild Itô–Walsh solution
`mildTorusSheSol` to the 1D periodic multiplicative stochastic heat equation
$\partial_t w = \partial_{xx} w + w \xi$ on $[0, T] \times \mathbb{T}^1$ with arbitrary continuous
initial datum $w_0 \in C(\mathbb{T}^1, \mathbb{R})$ via its ordered Wiener chaos expansion
$w(t, x) = P_t w_0(x) + \sum_{n=1}^\infty I_n^{\mathrm{ord}}(f_n(t, x))$.

## Main results

- `exists_measurable_whiteNoiseFiltration_orderedWienerIntegral`: any ordered Wiener integral whose
  kernel vanishes outside $(0, t]^n$ admits a `whiteNoiseFiltration`-measurable representative at
  time $t$.
- `mildTorusSheSol`: continuous modification of the chaos series agreeing pointwise with $w_0$ at
  $t = 0$.
- `isUniqueMildTorusMultiplicativeSheSolution_mildTorusSheSol`: `mildTorusSheSol` satisfies
  `IsUniqueMildTorusMultiplicativeSheSolution` relative to `whiteNoiseFiltration`.
- `measure_mildTorusSheSol_one_deviation_le`: quantitative $O(\Delta^2)$ small-slab supremum
  deviation bound around $1$ for constant initial datum $w_0 \equiv 1$, powering the Mueller
  slab-comparison strict positivity proof.
-/

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace ProbabilityTheory.KpzColeHopf

section FiltrationAdaptedness

private lemma exists_measurable_of_tendsto_Lp {Ω : Type*}
    {m : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
    {X : ℕ → Lp ℝ 2 μ} {Z : Lp ℝ 2 μ} (htend : Tendsto X atTop (𝓝 Z))
    {Y : ℕ → Ω → ℝ} (hYm : ∀ k, Measurable[m] (Y k))
    (hXY : ∀ k, (X k : Ω → ℝ) =ᵐ[μ] Y k) :
    ∃ Ylim : Ω → ℝ, Measurable[m] Ylim ∧ (Z : Ω → ℝ) =ᵐ[μ] Ylim := by
  obtain ⟨ns, _, hae⟩ := (tendstoInMeasure_of_tendsto_Lp htend).exists_seq_tendsto_ae
  refine ⟨fun om ↦ (limsup (fun j ↦ (Y (ns j) om : EReal)) atTop).toReal,
    (Measurable.limsup fun j ↦ measurable_coe_real_ereal.comp (hYm (ns j))).ereal_toReal, ?_⟩
  filter_upwards [hae, ae_all_iff.mpr fun j ↦ hXY (ns j)] with om hom heq
  rw [(EReal.tendsto_coe.mpr (hom.congr fun j ↦ heq j)).limsup_eq, EReal.toReal_coe]

private def clampRect (t : ℝ) {n : ℕ} (r : OrderedRect n) : OrderedRect n where
  a k := max 0 (min t (r.a k))
  b k := max 0 (min t (r.b k))
  φ := r.φ
  hab k := max_le_max_left 0 (min_le_min_left t (r.hab k))
  hord i j hij := max_le_max_left 0 (min_le_min_left t (r.hord i j hij))
  hφ := r.hφ

private lemma clampRect_fun {t : ℝ} {n : ℕ} (r : OrderedRect n)
    (z : Fin n → ℝ × UnitAddTorus (Fin 1)) :
    orderedRectFun (clampRect t r) z =
      (if ∀ k : Fin n, 0 < (z k).1 ∧ (z k).1 ≤ t then 1 else 0) * orderedRectFun r z := by
  have h1d : ∀ a b s : ℝ, (max 0 (min t a) < s ∧ s ≤ max 0 (min t b)) ↔
      (0 < s ∧ s ≤ t) ∧ (a < s ∧ s ≤ b) := fun a b s ↦ by
    constructor
    · rintro ⟨h1, h2⟩
      have hs0 : 0 < s := lt_of_le_of_lt (le_max_left _ _) h1
      have hminb : s ≤ min t b := by
        rcases max_cases (0 : ℝ) (min t b) with ⟨heq, _⟩ | ⟨heq, _⟩ <;> linarith [heq ▸ h2]
      have hmina : min t a < s := lt_of_le_of_lt (le_max_right _ _) h1
      have ha : a < s := by
        rcases min_cases t a with ⟨heq, _⟩ | ⟨heq, _⟩
        · linarith [heq ▸ hmina, hminb.trans (min_le_left t b)]
        · exact heq ▸ hmina
      exact ⟨⟨hs0, hminb.trans (min_le_left t b)⟩, ⟨ha, hminb.trans (min_le_right t b)⟩⟩
    · rintro ⟨⟨hs0, hst⟩, ⟨ha, hb⟩⟩
      exact ⟨max_lt hs0 ((min_le_right t a).trans_lt ha), le_max_of_le_right (le_min hst hb)⟩
  split_ifs with hz
  · rw [one_mul, orderedRectFun_apply, orderedRectFun_apply]
    exact Finset.prod_congr rfl fun k _ ↦ by
      simp only [clampRect, rectKernel_apply, h1d, hz k, true_and]
  · rw [zero_mul, orderedRectFun_apply]; push Not at hz; obtain ⟨k₀, hk₀⟩ := hz
    refine Finset.prod_eq_zero (Finset.mem_univ k₀) ?_
    have hnot : ¬ (max 0 (min t (r.a k₀)) < (z k₀).1 ∧ (z k₀).1 ≤ max 0 (min t (r.b k₀))) := by
      rw [h1d]; rintro ⟨⟨h1, h2⟩, _⟩; exact not_le.mpr (hk₀ h1) h2
    simp only [clampRect, rectKernel_apply, hnot, ↓reduceIte]

/-- Any ordered multiple Wiener–Itô integral whose kernel vanishes whenever some coordinate lies
outside $(0, t]$ admits a `whiteNoiseFiltration`-measurable representative at time $t$. -/
public theorem exists_measurable_whiteNoiseFiltration_orderedWienerIntegral
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
    {W : (ℝ × UnitAddTorus (Fin 1) → ℝ) → Ω → ℝ} (hW : IsTorusSpaceTimeWhiteNoise 1 μ W)
    {t : ℝ} (ht : 0 ≤ t) (n : ℕ)
    {f : (Fin n → ℝ × UnitAddTorus (Fin 1)) → ℝ}
    (hf : MemLp f 2 (orderedSimplexMeasure n))
    (hsupp : ∀ z, (∃ k : Fin n, ¬ (0 < (z k).1 ∧ (z k).1 ≤ t)) → f z = 0) :
    ∃ Y : Ω → ℝ, Measurable[whiteNoiseFiltration μ W hW t] Y ∧
      (orderedWienerIntegral hW n (hf.toLp f) : Ω → ℝ) =ᵐ[μ] Y := by
  let ℱ := whiteNoiseFiltration μ W hW
  have hrect_ad : ∀ r : OrderedRect n,
      ∃ Y : Ω → ℝ, Measurable[ℱ t] Y ∧
        (orderedRectOutLp hW n (clampRect t r) : Ω → ℝ) =ᵐ[μ] Y := fun r ↦ by
    have hfac : ∀ k : Fin n, ∃ Yk : Ω → ℝ, Measurable[ℱ t] Yk ∧
        W (rectKernel ((clampRect t r).a k) ((clampRect t r).b k) ((clampRect t r).φ k)) =ᵐ[μ] Yk :=
      fun k ↦ by
        refine whiteNoiseFiltration_causal_past hW t ht _
          (memLp_rectKernel _ _ ((clampRect t r).hφ k)) fun z hz ↦ ?_
        have hble : (clampRect t r).b k ≤ t := max_le ht (min_le_left t _)
        have hnot : ¬ ((clampRect t r).a k < z.1 ∧ z.1 ≤ (clampRect t r).b k) :=
          fun h ↦ not_lt_of_ge (h.2.trans hble) hz
        simp only [rectKernel_apply, hnot, ↓reduceIte]
    choose Yf hYf_m hYf_ae using hfac
    refine ⟨fun om ↦ ∏ k : Fin n, Yf k om, Finset.measurable_prod _ fun k _ ↦ hYf_m k, ?_⟩
    filter_upwards [orderedRectOutLp_coeFn hW n (clampRect t r),
      ae_all_iff.mpr hYf_ae] with om h1 h2
    rw [h1, orderedRectOutFun_apply]
    exact Finset.prod_congr rfl fun k _ ↦ h2 k
  have hcomb_ad : ∀ c : OrderedRect n →₀ ℝ,
      ∃ Y : Ω → ℝ, Measurable[ℱ t] Y ∧
        ((c.sum fun r a ↦ a • orderedRectOutLp hW n (clampRect t r) : Lp ℝ 2 μ) : Ω → ℝ) =ᵐ[μ]
          Y := fun c ↦ by
    choose Yr hYr_m hYr_ae using hrect_ad
    refine ⟨fun om ↦ ∑ r ∈ c.support, c r * Yr r om,
      Finset.measurable_sum _ fun r _ ↦ (hYr_m r).const_mul _, ?_⟩
    have hsum_ae := Lp.coeFn_finsetSum c.support
      (fun r ↦ c r • orderedRectOutLp hW n (clampRect t r))
    have hsmul_ae : ∀ r ∈ c.support,
        ((c r • orderedRectOutLp hW n (clampRect t r) : Lp ℝ 2 μ) : Ω → ℝ) =ᵐ[μ]
          fun om ↦ c r * Yr r om := fun r _ ↦ by
      filter_upwards [Lp.coeFn_smul (c r) (orderedRectOutLp hW n (clampRect t r)),
        hYr_ae r] with om h1 h2
      rw [h1, Pi.smul_apply, smul_eq_mul, h2]
    filter_upwards [hsum_ae, (ae_ball_iff c.support.countable_toSet).mpr hsmul_ae] with om h1 h2
    rw [Finsupp.sum, h1, Finset.sum_apply]
    exact Finset.sum_congr rfl fun r hr ↦ h2 r hr
  -- Approximate `hf.toLp f` by clamped combinations of ordered rectangles
  have happrox : ∀ m : ℕ, ∃ c : OrderedRect n →₀ ℝ,
      ‖Finsupp.linearCombination ℝ (orderedRectLp n) c - hf.toLp f‖ < 1 / ((m : ℝ) + 1) :=
    fun m ↦ by
      have hpos : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
      obtain ⟨c, hc⟩ := (denseRange_orderedRectSpan n).exists_dist_lt (hf.toLp f) hpos
      rw [dist_eq_norm, norm_sub_rev] at hc
      exact ⟨c, hc⟩
  choose c hc using happrox
  let G : ℕ → Lp ℝ 2 (orderedSimplexMeasure n) := fun m ↦
    (c m).sum fun r a ↦ a • orderedRectLp n (clampRect t r)
  have hG_dist : ∀ m : ℕ, ‖G m - hf.toLp f‖ ≤
      ‖Finsupp.linearCombination ℝ (orderedRectLp n) (c m) - hf.toLp f‖ := fun m ↦ by
    let F_orig : Lp ℝ 2 (orderedSimplexMeasure n) :=
      Finsupp.linearCombination ℝ (orderedRectLp n) (c m)
    have hle_sq : ∫ z, ((G m - hf.toLp f : Lp ℝ 2 (orderedSimplexMeasure n)) z) ^ 2
          ∂orderedSimplexMeasure n ≤
        ∫ z, ((F_orig - hf.toLp f : Lp ℝ 2 (orderedSimplexMeasure n)) z) ^ 2
          ∂orderedSimplexMeasure n := by
      refine integral_mono_ae (Lp.memLp _).integrable_sq (Lp.memLp _).integrable_sq ?_
      have hG_ae : (G m : _ → ℝ) =ᵐ[orderedSimplexMeasure n]
          fun z ↦ ∑ r ∈ (c m).support, c m r * orderedRectFun (clampRect t r) z := by
        have h1 := Lp.coeFn_finsetSum (c m).support
          (fun r ↦ c m r • orderedRectLp n (clampRect t r))
        have h2 : ∀ r ∈ (c m).support,
            ((c m r • orderedRectLp n (clampRect t r) :
              Lp ℝ 2 (orderedSimplexMeasure n)) : _ → ℝ) =ᵐ[orderedSimplexMeasure n]
              fun z ↦ c m r * orderedRectFun (clampRect t r) z := fun r _ ↦ by
          filter_upwards [Lp.coeFn_smul (c m r) (orderedRectLp n (clampRect t r)),
            orderedRectLp_coeFn n (clampRect t r)] with z ha hb
          rw [ha, Pi.smul_apply, smul_eq_mul, hb]
        filter_upwards [h1, (ae_ball_iff (c m).support.countable_toSet).mpr h2] with z hz1 hz2
        dsimp only [G]
        rw [Finsupp.sum, hz1, Finset.sum_apply]
        exact Finset.sum_congr rfl fun r hr ↦ hz2 r hr
      have hF_ae : (F_orig : _ → ℝ) =ᵐ[orderedSimplexMeasure n]
          fun z ↦ ∑ r ∈ (c m).support, c m r * orderedRectFun r z := by
        have h1 := Lp.coeFn_finsetSum (c m).support (fun r ↦ c m r • orderedRectLp n r)
        have h2 : ∀ r ∈ (c m).support,
            ((c m r • orderedRectLp n r :
              Lp ℝ 2 (orderedSimplexMeasure n)) : _ → ℝ) =ᵐ[orderedSimplexMeasure n]
              fun z ↦ c m r * orderedRectFun r z := fun r _ ↦ by
          filter_upwards [Lp.coeFn_smul (c m r) (orderedRectLp n r),
            orderedRectLp_coeFn n r] with z ha hb
          rw [ha, Pi.smul_apply, smul_eq_mul, hb]
        filter_upwards [h1, (ae_ball_iff (c m).support.countable_toSet).mpr h2] with z hz1 hz2
        dsimp only [F_orig]
        rw [Finsupp.linearCombination_apply, Finsupp.sum, hz1, Finset.sum_apply]
        exact Finset.sum_congr rfl fun r hr ↦ hz2 r hr
      filter_upwards [Lp.coeFn_sub (G m) (hf.toLp f), Lp.coeFn_sub F_orig (hf.toLp f),
        hG_ae, hF_ae, hf.coeFn_toLp] with z hs1 hs2 hGz hFz hfz
      rw [hs1, hs2, Pi.sub_apply, Pi.sub_apply, hGz, hFz, hfz]
      by_cases hz : ∀ k : Fin n, 0 < (z k).1 ∧ (z k).1 ≤ t
      · have heq : ∑ r ∈ (c m).support, c m r * orderedRectFun (clampRect t r) z =
            ∑ r ∈ (c m).support, c m r * orderedRectFun r z :=
          Finset.sum_congr rfl fun r _ ↦ by
            rw [clampRect_fun]; split_ifs; rw [one_mul]
        rw [heq]
      · have hzero1 : ∑ r ∈ (c m).support, c m r * orderedRectFun (clampRect t r) z = 0 :=
          Finset.sum_eq_zero fun r _ ↦ by
            simp only [clampRect_fun, hz, ↓reduceIte, zero_mul, mul_zero]
        have hzero2 : f z = 0 := by
          apply hsupp; push Not at hz
          obtain ⟨k, hk⟩ := hz
          exact ⟨k, fun h ↦ not_le.mpr (hk h.1) h.2⟩
        rw [hzero1, hzero2, sub_self, zero_pow two_ne_zero]
        exact sq_nonneg _
    have hnorm_sq : ∀ Z : Lp ℝ 2 (orderedSimplexMeasure n),
        ‖Z‖ ^ 2 = ∫ z, (Z z) ^ 2 ∂orderedSimplexMeasure n := fun Z ↦ by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      exact integral_congr_ae (.of_forall fun _ ↦ by simp [sq])
    have hnorm1 := hnorm_sq (G m - hf.toLp f)
    have hnorm2 := hnorm_sq (F_orig - hf.toLp f)
    nlinarith [norm_nonneg (G m - hf.toLp f), norm_nonneg (F_orig - hf.toLp f)]
  have hG_tend : Tendsto G atTop (𝓝 (hf.toLp f)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    refine ⟨N, fun m hm ↦ ?_⟩
    rw [dist_eq_norm]
    have hm_le : (1 : ℝ) / ((m : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hm 1)
    exact ((hG_dist m).trans_lt (hc m)).trans_le (hm_le.trans hN.le)
  have hI_tend : Tendsto (fun m ↦ orderedWienerIntegral hW n (G m)) atTop
      (𝓝 (orderedWienerIntegral hW n (hf.toLp f))) :=
    (orderedWienerIntegral hW n).continuous.tendsto _ |>.comp hG_tend
  have hIG_eq : ∀ m, orderedWienerIntegral hW n (G m) =
      (c m).sum fun r a ↦ a • orderedRectOutLp hW n (clampRect t r) := fun m ↦ by
    dsimp only [G]
    rw [Finsupp.sum, Finsupp.sum, map_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [map_smul, orderedWienerIntegral_orderedRectLp]
  choose Ym hYm_m hYm_ae using fun m ↦ hcomb_ad (c m)
  refine exists_measurable_of_tendsto_Lp hI_tend hYm_m fun m ↦ ?_
  rw [hIG_eq m]
  exact hYm_ae m

end FiltrationAdaptedness

section ChaosSeries

/-- Degree-$n$ Wiener chaos component $I_n^{\mathrm{ord}}(f_n(t, x)) \in L^2(\mu)$ of the 1D
periodic multiplicative SHE solution with continuous initial datum $w_0$. -/
public noncomputable def sheChaosTerm {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {W : (ℝ × UnitAddTorus (Fin 1) → ℝ) → Ω → ℝ} (hW : IsTorusSpaceTimeWhiteNoise 1 μ W)
    {w₀ : UnitAddTorus (Fin 1) → ℝ} (hw₀ : Continuous w₀)
    {T : ℝ} (hT : 0 ≤ T) {t : ℝ} (ht0 : 0 ≤ t) (htT : t ≤ T)
    (x : UnitAddTorus (Fin 1)) (n : ℕ) : Lp ℝ 2 μ :=
  orderedWienerIntegral hW n
    ((memLp_sheChaosKernel hw₀ hT ht0 htT x n).toLp (sheChaosKernel w₀ t x n))

public lemma sheChaosTerm_def {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {W : (ℝ × UnitAddTorus (Fin 1) → ℝ) → Ω → ℝ} (hW : IsTorusSpaceTimeWhiteNoise 1 μ W)
    {w₀ : UnitAddTorus (Fin 1) → ℝ} (hw₀ : Continuous w₀) {T : ℝ} (hT : 0 ≤ T) {t : ℝ}
    (ht0 : 0 ≤ t) (htT : t ≤ T) (x : UnitAddTorus (Fin 1)) (n : ℕ) :
    sheChaosTerm hW hw₀ hT ht0 htT x n = orderedWienerIntegral hW n
      ((memLp_sheChaosKernel hw₀ hT ht0 htT x n).toLp (sheChaosKernel w₀ t x n)) := by rfl

public lemma norm_sheChaosTerm_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {W : (ℝ × UnitAddTorus (Fin 1) → ℝ) → Ω → ℝ} (hW : IsTorusSpaceTimeWhiteNoise 1 μ W)
    {w₀ : UnitAddTorus (Fin 1) → ℝ} (hw₀ : Continuous w₀)
    {M : ℝ} (hM_nn : 0 ≤ M) (hM : ∀ y, |w₀ y| ≤ M)
    {T : ℝ} (hT : 0 ≤ T) {t : ℝ} (ht0 : 0 ≤ t) (htT : t ≤ T)
    (x : UnitAddTorus (Fin 1)) (n : ℕ) :
    ‖sheChaosTerm hW hw₀ hT ht0 htT x n‖ ≤
      M * (sheChaosBase T * Real.sqrt t) ^ ((n : ℝ) / 2) / (n.factorial : ℝ) ^ (1 / 4 : ℝ) := by
  dsimp only [sheChaosTerm]; rw [LinearIsometry.norm_map]
  exact norm_toLp_sheChaosKernel_le hw₀ hM_nn hM hT ht0 htT x n

public lemma sheChaosTerm_zero_ae {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {W : (ℝ × UnitAddTorus (Fin 1) → ℝ) → Ω → ℝ} (hW : IsTorusSpaceTimeWhiteNoise 1 μ W)
    {w₀ : UnitAddTorus (Fin 1) → ℝ} (hw₀ : Continuous w₀)
    {T : ℝ} (hT : 0 ≤ T) {t : ℝ} (ht0 : 0 ≤ t) (htT : t ≤ T)
    (x : UnitAddTorus (Fin 1)) :
    (sheChaosTerm hW hw₀ hT ht0 htT x 0 : Ω → ℝ) =ᵐ[μ] fun _ ↦ torusHeatFlow1D w₀ t x := by
  dsimp only [sheChaosTerm]
  have hmem0 : MemLp (fun _ : Fin 0 → ℝ × UnitAddTorus (Fin 1) ↦ torusHeatFlow1D w₀ t x) 2
      (orderedSimplexMeasure 0) :=
    (memLp_sheChaosKernel hw₀ hT ht0 htT x 0).ae_eq
      (.of_forall fun z ↦ sheChaosKernel_zero w₀ t x z)
  have heq : (memLp_sheChaosKernel hw₀ hT ht0 htT x 0).toLp (sheChaosKernel w₀ t x 0) =
      hmem0.toLp _ := by
    apply Lp.ext
    filter_upwards [(memLp_sheChaosKernel hw₀ hT ht0 htT x 0).coeFn_toLp,
      hmem0.coeFn_toLp] with z h1 h2; rw [h1, h2, sheChaosKernel_zero]
  rw [heq]; exact orderedWienerIntegral_zero_const hW (torusHeatFlow1D w₀ t x) hmem0

public lemma sheChaosTerm_of_time_zero {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {W : (ℝ × UnitAddTorus (Fin 1) → ℝ) → Ω → ℝ} (hW : IsTorusSpaceTimeWhiteNoise 1 μ W)
    {w₀ : UnitAddTorus (Fin 1) → ℝ} (hw₀ : Continuous w₀)
    {T : ℝ} (hT : 0 ≤ T) (x : UnitAddTorus (Fin 1)) (n : ℕ) :
    sheChaosTerm hW hw₀ hT le_rfl hT x (n + 1) = 0 := by
  dsimp only [sheChaosTerm]
  have h0 : (memLp_sheChaosKernel hw₀ hT le_rfl hT x (n + 1)).toLp
      (sheChaosKernel w₀ 0 x (n + 1)) = 0 := by
    apply Lp.ext
    filter_upwards [(memLp_sheChaosKernel hw₀ hT le_rfl hT x (n + 1)).coeFn_toLp,
      Lp.coeFn_zero ℝ 2 (orderedSimplexMeasure (n + 1))] with z h1 h2
    rw [h1, h2, sheChaosKernel_of_nonpos w₀ le_rfl x n z]; rfl
  rw [h0, map_zero]

private lemma exists_nonneg_bound_of_continuous {w₀ : UnitAddTorus (Fin 1) → ℝ}
    (hw₀ : Continuous w₀) : ∃ M : ℝ, 0 ≤ M ∧ ∀ y, |w₀ y| ≤ M := by
  obtain ⟨M₀, hM₀⟩ := isCompact_univ.exists_bound_of_continuousOn hw₀.continuousOn
  exact ⟨max 0 M₀, le_max_left 0 M₀, fun y ↦
    (Real.norm_eq_abs _ ▸ hM₀ y (mem_univ y)).trans (le_max_right 0 M₀)⟩

private lemma summable_rpow_half_div_rpow_factorial {R : ℝ} (hR : 0 ≤ R) :
    Summable fun n : ℕ ↦ R ^ ((n : ℝ) / 2) / (n.factorial : ℝ) ^ (1 / 4 : ℝ) :=
  (summable_pow_div_rpow_factorial (Real.sqrt R)).congr fun n ↦ by
    congr 1; rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (R ^ (1 / 2 : ℝ)) n, ← Real.rpow_mul hR]
    congr 1; ring

public lemma summable_sheChaosTerm {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {W : (ℝ × UnitAddTorus (Fin 1) → ℝ) → Ω → ℝ} (hW : IsTorusSpaceTimeWhiteNoise 1 μ W)
    {w₀ : UnitAddTorus (Fin 1) → ℝ} (hw₀ : Continuous w₀)
    {T : ℝ} (hT : 0 ≤ T) {t : ℝ} (ht0 : 0 ≤ t) (htT : t ≤ T)
    (x : UnitAddTorus (Fin 1)) :
    Summable fun n : ℕ ↦ sheChaosTerm hW hw₀ hT ht0 htT x n := by
  obtain ⟨M, hM_nn, hM⟩ := exists_nonneg_bound_of_continuous hw₀
  refine Summable.of_norm_bounded ((summable_rpow_half_div_rpow_factorial
    (mul_nonneg (sheChaosBase_pos T).le (Real.sqrt_nonneg t))).mul_left M) fun n ↦ ?_
  rw [← mul_div_assoc]; exact norm_sheChaosTerm_le hW hw₀ hM_nn hM hT ht0 htT x n

/-- Stochastic ($n \ge 1$) part of the ordered Wiener chaos series in $L^2(\mu)$. -/
public noncomputable def sheStochLp {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {W : (ℝ × UnitAddTorus (Fin 1) → ℝ) → Ω → ℝ} (hW : IsTorusSpaceTimeWhiteNoise 1 μ W)
    {w₀ : UnitAddTorus (Fin 1) → ℝ} (hw₀ : Continuous w₀)
    {T : ℝ} (hT : 0 ≤ T) {t : ℝ} (ht0 : 0 ≤ t) (htT : t ≤ T)
    (x : UnitAddTorus (Fin 1)) : Lp ℝ 2 μ :=
  ∑' n : ℕ, sheChaosTerm hW hw₀ hT ht0 htT x (n + 1)

public lemma sheStochLp_def {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {W : (ℝ × UnitAddTorus (Fin 1) → ℝ) → Ω → ℝ} (hW : IsTorusSpaceTimeWhiteNoise 1 μ W)
    {w₀ : UnitAddTorus (Fin 1) → ℝ} (hw₀ : Continuous w₀) {T : ℝ} (hT : 0 ≤ T) {t : ℝ}
    (ht0 : 0 ≤ t) (htT : t ≤ T) (x : UnitAddTorus (Fin 1)) :
    sheStochLp hW hw₀ hT ht0 htT x = ∑' n : ℕ, sheChaosTerm hW hw₀ hT ht0 htT x (n + 1) := by rfl

public lemma sheStochLp_time_zero {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {W : (ℝ × UnitAddTorus (Fin 1) → ℝ) → Ω → ℝ} (hW : IsTorusSpaceTimeWhiteNoise 1 μ W)
    {w₀ : UnitAddTorus (Fin 1) → ℝ} (hw₀ : Continuous w₀)
    {T : ℝ} (hT : 0 ≤ T) (x : UnitAddTorus (Fin 1)) :
    sheStochLp hW hw₀ hT le_rfl hT x = 0 := by
  dsimp only [sheStochLp]; simp only [sheChaosTerm_of_time_zero, tsum_zero]

private lemma lintegral_pow16_le_of_eLpNorm_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : Ω → ℝ} (hf : AEStronglyMeasurable f μ) {R : ℝ} (hR : 0 ≤ R)
    (hbd : eLpNorm f (16 : ℕ) μ ≤ ENNReal.ofReal R) :
    ∫⁻ om, ‖f om‖ₑ ^ (16 : ℝ) ∂μ ≤ ENNReal.ofReal (R ^ (16 : ℕ)) := by
  have hcast : ((16 : ℕ) : ℝ) = (16 : ℝ) := by norm_num
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (ENNReal.natCast_ne_top 16) hf,
    ENNReal.toReal_natCast, hcast] at hbd
  have hr := ENNReal.rpow_le_rpow hbd (by norm_num : (0 : ℝ) ≤ 16)
  rwa [← ENNReal.rpow_mul, one_div_mul_cancel (by norm_num : (16 : ℝ) ≠ 0), ENNReal.rpow_one,
    ENNReal.ofReal_rpow_of_nonneg hR (by norm_num : (0 : ℝ) ≤ 16), ← hcast, Real.rpow_natCast] at hr

/-- Hypercontractive $L^{16}$ increment constant for the stochastic chaos series on a slab
$[0, \Delta] \times \mathbb{T}^1$ with $0 < \Delta \le T$. -/
public noncomputable def sheIncConst (M Δ T : ℝ) : ℝ :=
  (M * Real.sqrt 15 *
    (Real.sqrt 32 * Δ ^ (1 / 8 : ℝ) + Real.sqrt (3 + Real.sqrt T) * Δ ^ (1 / 4 : ℝ)) *
    ∑' n : ℕ, (15 * sheChaosBase T * Real.sqrt Δ) ^ ((n : ℝ) / 2) /
      (n.factorial : ℝ) ^ (1 / 4 : ℝ)) ^ (16 : ℕ)

public lemma sheIncConst_def (M Δ T : ℝ) :
    sheIncConst M Δ T = (M * Real.sqrt 15 *
      (Real.sqrt 32 * Δ ^ (1 / 8 : ℝ) + Real.sqrt (3 + Real.sqrt T) * Δ ^ (1 / 4 : ℝ)) *
      ∑' n : ℕ, (15 * sheChaosBase T * Real.sqrt Δ) ^ ((n : ℝ) / 2) /
        (n.factorial : ℝ) ^ (1 / 4 : ℝ)) ^ (16 : ℕ) := by rfl

public lemma sheIncConst_nonneg {M Δ T : ℝ} (hM : 0 ≤ M) (hΔ : 0 ≤ Δ) :
    0 ≤ sheIncConst M Δ T := by
  unfold sheIncConst
  exact pow_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hM (Real.sqrt_nonneg _)) (by positivity))
    (tsum_nonneg fun _ ↦ div_nonneg (Real.rpow_nonneg (by
      have := sheChaosBase_pos T; positivity) _) (by positivity))) _

/-- $L^{16}$ hypercontractive increment bound for `sheStochLp` along `squareMap Δ` for any
$0 < \Delta \le T$. -/
public theorem lintegral_sheStochLp_sub_pow16_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {W : (ℝ × UnitAddTorus (Fin 1) → ℝ) → Ω → ℝ} (hW : IsTorusSpaceTimeWhiteNoise 1 μ W)
    {w₀ : UnitAddTorus (Fin 1) → ℝ} (hw₀ : Continuous w₀)
    {M : ℝ} (hM_nn : 0 ≤ M) (hM : ∀ y, |w₀ y| ≤ M)
    {Δ T : ℝ} (hΔ : 0 < Δ) (hΔT : Δ ≤ T) (a b : Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1) :
    let za := squareMap Δ hΔ.le a
    let zb := squareMap Δ hΔ.le b
    ∫⁻ om, ‖(sheStochLp hW hw₀ (hΔ.le.trans hΔT) za.1.2.1 (za.1.2.2.trans hΔT) za.2 : Ω → ℝ) om -
        (sheStochLp hW hw₀ (hΔ.le.trans hΔT) zb.1.2.1 (zb.1.2.2.trans hΔT) zb.2 : Ω → ℝ) om‖ₑ ^
        (16 : ℝ) ∂μ ≤
      ENNReal.ofReal (sheIncConst M Δ T * squareDist a b ^ (4 : ℝ)) := by
  intro za zb
  have hT : 0 ≤ T := hΔ.le.trans hΔT
  let Xa : Lp ℝ 2 μ := sheStochLp hW hw₀ hT za.1.2.1 (za.1.2.2.trans hΔT) za.2
  let Xb : Lp ℝ 2 μ := sheStochLp hW hw₀ hT zb.1.2.1 (zb.1.2.2.trans hΔT) zb.2
  let diffK : ∀ n : ℕ, Lp ℝ 2 (orderedSimplexMeasure n)
    | 0 => 0
    | n + 1 =>
        (memLp_sheChaosKernel hw₀ hT za.1.2.1 (za.1.2.2.trans hΔT) za.2 (n + 1)).toLp _ -
        (memLp_sheChaosKernel hw₀ hT zb.1.2.1 (zb.1.2.2.trans hΔT) zb.2 (n + 1)).toLp _
  have hsum_a : HasSum (fun n ↦ sheChaosTerm hW hw₀ hT za.1.2.1 (za.1.2.2.trans hΔT) za.2 (n + 1))
      Xa :=
    ((summable_sheChaosTerm hW hw₀ hT za.1.2.1 (za.1.2.2.trans hΔT) za.2).comp_injective
      Nat.succ_injective).hasSum
  have hsum_b : HasSum (fun n ↦ sheChaosTerm hW hw₀ hT zb.1.2.1 (zb.1.2.2.trans hΔT) zb.2 (n + 1))
      Xb :=
    ((summable_sheChaosTerm hW hw₀ hT zb.1.2.1 (zb.1.2.2.trans hΔT) zb.2).comp_injective
      Nat.succ_injective).hasSum
  have hsum_diff : HasSum (fun n ↦ orderedWienerIntegral hW n (diffK n)) (Xa - Xb) := by
    rw [← hasSum_nat_add_iff' 1]
    simp only [Finset.sum_range_one, diffK, map_zero, sub_zero]
    have heq : (fun n : ℕ ↦ orderedWienerIntegral hW (n + 1) (diffK (n + 1))) =
        fun n ↦ sheChaosTerm hW hw₀ hT za.1.2.1 (za.1.2.2.trans hΔT) za.2 (n + 1) -
          sheChaosTerm hW hw₀ hT zb.1.2.1 (zb.1.2.2.trans hΔT) zb.2 (n + 1) :=
      funext fun n ↦ by dsimp only [diffK, sheChaosTerm]; rw [map_sub]
    rw [heq]
    exact hsum_a.sub hsum_b
  let pref : ℝ := M * Real.sqrt 15 *
    (Real.sqrt 32 * Δ ^ (1 / 8 : ℝ) + Real.sqrt (3 + Real.sqrt T) * Δ ^ (1 / 4 : ℝ))
  have hpref_nn : 0 ≤ pref := mul_nonneg (mul_nonneg hM_nn (Real.sqrt_nonneg _)) (by positivity)
  let tailTerm : ℕ → ℝ := fun n ↦
    (15 * sheChaosBase T * Real.sqrt Δ) ^ ((n : ℝ) / 2) / (n.factorial : ℝ) ^ (1 / 4 : ℝ)
  have htail_summ : Summable tailTerm :=
    summable_rpow_half_div_rpow_factorial (by have := sheChaosBase_pos T; positivity)
  have hwt_le : ∀ n : ℕ, ((2 * (8 : ℕ) - 1 : ℝ) ^ (((n + 1 : ℕ) : ℝ) / 2)) * ‖diffK (n + 1)‖ ≤
      pref * squareDist a b ^ (1 / 4 : ℝ) * tailTerm n := fun n ↦ by
    have h15 : (2 * (8 : ℕ) - 1 : ℝ) = 15 := by norm_num
    have hpow15 : (15 : ℝ) ^ (((n + 1 : ℕ) : ℝ) / 2) = Real.sqrt 15 * (15 : ℝ) ^ ((n : ℝ) / 2) := by
      have hexp : ((n + 1 : ℕ) : ℝ) / 2 = 1 / 2 + (n : ℝ) / 2 := by push_cast; ring
      rw [hexp, Real.rpow_add (by norm_num : (0 : ℝ) < 15), ← Real.sqrt_eq_rpow]
    have hmul_rpow : (15 : ℝ) ^ ((n : ℝ) / 2) * (sheChaosBase T * Real.sqrt Δ) ^ ((n : ℝ) / 2) =
        (15 * sheChaosBase T * Real.sqrt Δ) ^ ((n : ℝ) / 2) := by
      rw [← Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 15)
        (mul_nonneg (sheChaosBase_pos T).le (Real.sqrt_nonneg _)), mul_assoc]
    have hkd := norm_toLp_sheChaosKernel_sub_squareMap_le hw₀ hM_nn hM hΔ hΔT a b n
    rw [h15, hpow15]
    calc Real.sqrt 15 * (15 : ℝ) ^ ((n : ℝ) / 2) * ‖diffK (n + 1)‖
        ≤ Real.sqrt 15 * (15 : ℝ) ^ ((n : ℝ) / 2) *
            (M * (Real.sqrt 32 * Δ ^ (1 / 8 : ℝ) + Real.sqrt (3 + Real.sqrt T) * Δ ^ (1 / 4 : ℝ)) *
              ((sheChaosBase T * Real.sqrt Δ) ^ ((n : ℝ) / 2) / (n.factorial : ℝ) ^ (1 / 4 : ℝ)) *
              squareDist a b ^ (1 / 4 : ℝ)) :=
          mul_le_mul_of_nonneg_left hkd (by positivity)
      _ = pref * squareDist a b ^ (1 / 4 : ℝ) * tailTerm n := by
          dsimp only [pref, tailTerm]
          rw [← hmul_rpow]; ring
  have hsumm_wt : Summable fun n : ℕ ↦ ((2 * (8 : ℕ) - 1 : ℝ) ^ ((n : ℝ) / 2)) * ‖diffK n‖ := by
    rw [← summable_nat_add_iff 1]
    refine Summable.of_nonneg_of_le (fun n ↦ mul_nonneg (Real.rpow_nonneg (by norm_num) _)
      (norm_nonneg _)) hwt_le (htail_summ.mul_left _)
  have hhyper := (chaos_series_memLp_two_mul hW 8 (by norm_num) diffK (Xa - Xb)
    hsum_diff hsumm_wt).2.1
  have htsum_le : ∑' n : ℕ, ((2 * (8 : ℕ) - 1 : ℝ) ^ ((n : ℝ) / 2)) * ‖diffK n‖ ≤
      pref * (∑' n : ℕ, tailTerm n) * squareDist a b ^ (1 / 4 : ℝ) := by
    rw [hsumm_wt.tsum_eq_zero_add]
    have h0 : ((2 * (8 : ℕ) - 1 : ℝ) ^ (((0 : ℕ) : ℝ) / 2)) * ‖diffK 0‖ = 0 := by
      simp [diffK]
    rw [h0, zero_add]
    have h1 := Summable.tsum_le_tsum hwt_le ((summable_nat_add_iff 1).mpr hsumm_wt)
      (htail_summ.mul_left _)
    rw [tsum_mul_left] at h1
    linarith
  have heLp_le : eLpNorm (fun om ↦ (Xa : Ω → ℝ) om - (Xb : Ω → ℝ) om) (16 : ℕ) μ ≤
      ENNReal.ofReal (pref * (∑' n : ℕ, tailTerm n) * squareDist a b ^ (1 / 4 : ℝ)) := by
    have hae_sub : (fun om ↦ (Xa : Ω → ℝ) om - (Xb : Ω → ℝ) om) =ᵐ[μ] (Xa - Xb : Lp ℝ 2 μ) :=
      (Lp.coeFn_sub Xa Xb).symm
    rw [eLpNorm_congr_ae hae_sub]
    exact hhyper.trans (ENNReal.ofReal_le_ofReal htsum_le)
  have hR_nn : 0 ≤ pref * (∑' n : ℕ, tailTerm n) * squareDist a b ^ (1 / 4 : ℝ) :=
    mul_nonneg (mul_nonneg hpref_nn (tsum_nonneg fun n ↦
      div_nonneg (Real.rpow_nonneg (by have := sheChaosBase_pos T; positivity) _)
        (by positivity))) (Real.rpow_nonneg (squareDist_nonneg a b) _)
  have hlint := lintegral_pow16_le_of_eLpNorm_le
    ((Lp.aestronglyMeasurable Xa).sub (Lp.aestronglyMeasurable Xb)) hR_nn heLp_le
  refine hlint.trans_eq ?_
  congr 1
  rw [mul_pow, ← Real.rpow_natCast (squareDist a b ^ (1 / 4 : ℝ)) 16,
    ← Real.rpow_mul (squareDist_nonneg a b)]
  have hexp : (1 / 4 : ℝ) * ((16 : ℕ) : ℝ) = 4 := by norm_num
  rw [hexp]
  rfl

end ChaosSeries

section MildSolutionConstruction

/-- Existence of a continuous, ambient-measurable modification of the stochastic chaos series
`sheStochLp` vanishing identically at $t = 0$. -/
private lemma exists_mildTorusSheStoch {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {W : (ℝ × UnitAddTorus (Fin 1) → ℝ) → Ω → ℝ} (hW : IsTorusSpaceTimeWhiteNoise 1 μ W)
    {T : ℝ} (hT : 0 < T) {w₀ : UnitAddTorus (Fin 1) → ℝ} (hw₀ : Continuous w₀) :
    ∃ v : Ω → C(Icc (0 : ℝ) T × UnitAddTorus (Fin 1), ℝ),
      (∀ z : Icc (0 : ℝ) T × UnitAddTorus (Fin 1),
        (fun om ↦ v om z) =ᵐ[μ] sheStochLp hW hw₀ hT.le z.1.2.1 z.1.2.2 z.2) ∧
      (∀ (om : Ω) (x : UnitAddTorus (Fin 1)), v om (⟨0, left_mem_Icc.mpr hT.le⟩, x) = 0) ∧
      (∀ z : Icc (0 : ℝ) T × UnitAddTorus (Fin 1), Measurable (fun om ↦ v om z)) := by
  obtain ⟨M, hM_nn, hM⟩ := exists_nonneg_bound_of_continuous hw₀
  let X : Icc (0 : ℝ) T × UnitAddTorus (Fin 1) → Ω → ℝ := fun z ↦
    if z.1.1 = 0 then fun _ ↦ 0 else (sheStochLp hW hw₀ hT.le z.1.2.1 z.1.2.2 z.2 : Ω → ℝ)
  have hX_ae : ∀ z : Icc (0 : ℝ) T × UnitAddTorus (Fin 1),
      X z =ᵐ[μ] (sheStochLp hW hw₀ hT.le z.1.2.1 z.1.2.2 z.2 : Ω → ℝ) := fun z ↦ by
    dsimp only [X]
    split_ifs with hz
    · have hz0 : z.1 = ⟨0, left_mem_Icc.mpr hT.le⟩ := Subtype.ext hz
      have hlp0 : sheStochLp hW hw₀ hT.le z.1.2.1 z.1.2.2 z.2 = 0 := by
        convert sheStochLp_time_zero hW hw₀ hT.le z.2
      rw [hlp0]
      exact (Lp.coeFn_zero ℝ 2 μ).symm
    · exact EventuallyEq.rfl
  have hX_meas : ∀ z, AEStronglyMeasurable (X z) μ := fun z ↦
    (Lp.aestronglyMeasurable _).congr (hX_ae z).symm
  have hX_init : ∀ om x, X (⟨0, left_mem_Icc.mpr hT.le⟩, x) om = 0 := fun _ _ ↦ by simp [X]
  have hX_inc : ∀ a b : Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1,
      ∫⁻ om, ‖X (squareMap T hT.le a) om - X (squareMap T hT.le b) om‖ₑ ^ ((16 : ℕ) : ℝ) ∂μ ≤
        ENNReal.ofReal (sheIncConst M T T * squareDist a b ^ (4 : ℝ)) := fun a b ↦ by
    have hae : (fun om ↦ ‖X (squareMap T hT.le a) om - X (squareMap T hT.le b) om‖ₑ ^
          ((16 : ℕ) : ℝ)) =ᵐ[μ]
        fun om ↦ ‖(sheStochLp hW hw₀ hT.le (squareMap T hT.le a).1.2.1
            (squareMap T hT.le a).1.2.2 (squareMap T hT.le a).2 : Ω → ℝ) om -
          (sheStochLp hW hw₀ hT.le (squareMap T hT.le b).1.2.1
            (squareMap T hT.le b).1.2.2 (squareMap T hT.le b).2 : Ω → ℝ) om‖ₑ ^ (16 : ℝ) := by
      filter_upwards [hX_ae (squareMap T hT.le a), hX_ae (squareMap T hT.le b)] with om h1 h2
      rw [h1, h2]; norm_num
    rw [lintegral_congr_ae hae]
    exact lintegral_sheStochLp_sub_pow16_le hW hw₀ hM_nn hM hT le_rfl a b
  obtain ⟨v, hv_ae, hv_init, hv_meas⟩ := exists_continuous_modification_torus hT X (fun _ ↦ 0)
    continuous_const hX_init (p := 16) (by norm_num) (β := 4) (by norm_num)
    (sheIncConst_nonneg hM_nn hT.le) hX_meas hX_inc
  exact ⟨v, fun z ↦ (hv_ae z).trans (hX_ae z), hv_init, hv_meas⟩

/-- Canonical continuous mild Itô–Walsh solution to the 1D periodic multiplicative SHE
$\partial_t w = \partial_{xx} w + w \xi$ with continuous initial datum $w_0$ on
$[0, T] \times \mathbb{T}^1$. -/
public noncomputable def mildTorusSheSol {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {W : (ℝ × UnitAddTorus (Fin 1) → ℝ) → Ω → ℝ} (hW : IsTorusSpaceTimeWhiteNoise 1 μ W)
    {T : ℝ} (hT : 0 < T) {w₀ : UnitAddTorus (Fin 1) → ℝ} (hw₀ : Continuous w₀) :
    Ω → C(Icc (0 : ℝ) T × UnitAddTorus (Fin 1), ℝ) :=
  let v := (exists_mildTorusSheStoch hW hT hw₀).choose
  fun om ↦
    { toFun := fun z ↦ torusHeatFlow1D w₀ z.1.1 z.2 + v om z
      continuous_toFun := by
        have hcont_hf : Continuous fun z : Icc (0 : ℝ) T × UnitAddTorus (Fin 1) ↦
            torusHeatFlow1D w₀ z.1.1 z.2 := by
          have hsub : MapsTo (fun z : Icc (0 : ℝ) T × UnitAddTorus (Fin 1) ↦ (z.1.1, z.2))
              univ (Ici (0 : ℝ) ×ˢ univ) := fun z _ ↦ ⟨z.1.2.1, mem_univ z.2⟩
          exact (continuousOn_torusHeatFlow1D hw₀).comp_continuous
            (continuous_subtype_val.comp continuous_fst |>.prodMk continuous_snd)
            fun z ↦ hsub (mem_univ z)
        exact hcont_hf.add (v om).continuous }

@[simp] public lemma mildTorusSheSol_zero {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {W : (ℝ × UnitAddTorus (Fin 1) → ℝ) → Ω → ℝ} (hW : IsTorusSpaceTimeWhiteNoise 1 μ W)
    {T : ℝ} (hT : 0 < T) {w₀ : UnitAddTorus (Fin 1) → ℝ} (hw₀ : Continuous w₀)
    (om : Ω) (x : UnitAddTorus (Fin 1)) :
    mildTorusSheSol hW hT hw₀ om (⟨0, left_mem_Icc.mpr hT.le⟩, x) = w₀ x := by
  dsimp only [mildTorusSheSol, ContinuousMap.coe_mk]
  rw [torusHeatFlow1D_of_nonpos w₀ le_rfl x,
    (exists_mildTorusSheStoch hW hT hw₀).choose_spec.2.1 om x, add_zero]

public lemma measurable_mildTorusSheSol {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {W : (ℝ × UnitAddTorus (Fin 1) → ℝ) → Ω → ℝ} (hW : IsTorusSpaceTimeWhiteNoise 1 μ W)
    {T : ℝ} (hT : 0 < T) {w₀ : UnitAddTorus (Fin 1) → ℝ} (hw₀ : Continuous w₀)
    (z : Icc (0 : ℝ) T × UnitAddTorus (Fin 1)) :
    Measurable fun om ↦ mildTorusSheSol hW hT hw₀ om z :=
  measurable_const.add ((exists_mildTorusSheStoch hW hT hw₀).choose_spec.2.2 z)

/-- At every space-time point $(t, x) \in [0, T] \times \mathbb{T}^1$, `mildTorusSheSol` agrees
$\mu$-a.e. with the full Wiener chaos series $\sum_{n=0}^\infty I_n^{\mathrm{ord}}(f_n(t, x))$. -/
public theorem mildTorusSheSol_ae_eq_tsum {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {W : (ℝ × UnitAddTorus (Fin 1) → ℝ) → Ω → ℝ} (hW : IsTorusSpaceTimeWhiteNoise 1 μ W)
    {T : ℝ} (hT : 0 < T) {w₀ : UnitAddTorus (Fin 1) → ℝ} (hw₀ : Continuous w₀)
    (z : Icc (0 : ℝ) T × UnitAddTorus (Fin 1)) :
    (fun om ↦ mildTorusSheSol hW hT hw₀ om z) =ᵐ[μ]
      ((∑' n : ℕ, sheChaosTerm hW hw₀ hT.le z.1.2.1 z.1.2.2 z.2 n : Lp ℝ 2 μ) : Ω → ℝ) := by
  have hsum := summable_sheChaosTerm hW hw₀ hT.le z.1.2.1 z.1.2.2 z.2
  rw [hsum.tsum_eq_zero_add]
  filter_upwards [Lp.coeFn_add (sheChaosTerm hW hw₀ hT.le z.1.2.1 z.1.2.2 z.2 0)
      (sheStochLp hW hw₀ hT.le z.1.2.1 z.1.2.2 z.2),
    sheChaosTerm_zero_ae hW hw₀ hT.le z.1.2.1 z.1.2.2 z.2,
    (exists_mildTorusSheStoch hW hT hw₀).choose_spec.1 z] with om hadd h0 hv
  dsimp only [mildTorusSheSol, ContinuousMap.coe_mk]
  dsimp only [sheStochLp] at hadd hv
  rw [hadd, Pi.add_apply, h0]
  exact congrArg _ hv

public lemma memLp_mildTorusSheSol {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {W : (ℝ × UnitAddTorus (Fin 1) → ℝ) → Ω → ℝ} (hW : IsTorusSpaceTimeWhiteNoise 1 μ W)
    {T : ℝ} (hT : 0 < T) {w₀ : UnitAddTorus (Fin 1) → ℝ} (hw₀ : Continuous w₀)
    (z : Icc (0 : ℝ) T × UnitAddTorus (Fin 1)) :
    MemLp (fun om ↦ mildTorusSheSol hW hT hw₀ om z) 2 μ :=
  (Lp.memLp _).ae_eq (mildTorusSheSol_ae_eq_tsum hW hT hw₀ z).symm

public theorem integral_sq_mildTorusSheSol_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {W : (ℝ × UnitAddTorus (Fin 1) → ℝ) → Ω → ℝ} (hW : IsTorusSpaceTimeWhiteNoise 1 μ W)
    {T : ℝ} (hT : 0 < T) {w₀ : UnitAddTorus (Fin 1) → ℝ} (hw₀ : Continuous w₀)
    {M : ℝ} (hM_nn : 0 ≤ M) (hM : ∀ y, |w₀ y| ≤ M)
    (z : Icc (0 : ℝ) T × UnitAddTorus (Fin 1)) :
    ∫ om, (mildTorusSheSol hW hT hw₀ om z) ^ 2 ∂μ ≤
      (M * ∑' n : ℕ, (sheChaosBase T * Real.sqrt T) ^ ((n : ℝ) / 2) /
        (n.factorial : ℝ) ^ (1 / 4 : ℝ)) ^ 2 := by
  let S : Lp ℝ 2 μ := ∑' n : ℕ, sheChaosTerm hW hw₀ hT.le z.1.2.1 z.1.2.2 z.2 n
  rw [show ∫ om, (mildTorusSheSol hW hT hw₀ om z) ^ 2 ∂μ = ‖S‖ ^ 2 by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    exact integral_congr_ae <| (mildTorusSheSol_ae_eq_tsum hW hT hw₀ z).mono fun om hom ↦ by
      simp [S, hom, sq]]
  have hterm_le : ∀ n : ℕ, ‖sheChaosTerm hW hw₀ hT.le z.1.2.1 z.1.2.2 z.2 n‖ ≤
      M * ((sheChaosBase T * Real.sqrt T) ^ ((n : ℝ) / 2) / (n.factorial : ℝ) ^ (1 / 4 : ℝ)) :=
    fun n ↦ (norm_sheChaosTerm_le hW hw₀ hM_nn hM hT.le z.1.2.1 z.1.2.2 z.2 n).trans <| by
      rw [mul_div_assoc]
      refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right ?_ (by positivity)) hM_nn
      exact Real.rpow_le_rpow (mul_nonneg (sheChaosBase_pos T).le (Real.sqrt_nonneg _))
        (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt z.1.2.2) (sheChaosBase_pos T).le)
        (by positivity)
  have hdom : Summable fun n : ℕ ↦ M * ((sheChaosBase T * Real.sqrt T) ^ ((n : ℝ) / 2) /
      (n.factorial : ℝ) ^ (1 / 4 : ℝ)) :=
    (summable_rpow_half_div_rpow_factorial
      (mul_nonneg (sheChaosBase_pos T).le (Real.sqrt_nonneg T))).mul_left M
  have hsumm_norm : Summable fun n : ℕ ↦ ‖sheChaosTerm hW hw₀ hT.le z.1.2.1 z.1.2.2 z.2 n‖ :=
    .of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_le hdom
  refine pow_le_pow_left₀ (norm_nonneg S) ((norm_tsum_le_tsum_norm hsumm_norm).trans ?_) 2
  rw [← tsum_mul_left]
  exact Summable.tsum_le_tsum hterm_le hsumm_norm hdom

public theorem measurable_whiteNoiseFiltration_mildTorusSheSol {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {μ : Measure Ω} {W : (ℝ × UnitAddTorus (Fin 1) → ℝ) → Ω → ℝ}
    (hW : IsTorusSpaceTimeWhiteNoise 1 μ W) {T : ℝ} (hT : 0 < T)
    {w₀ : UnitAddTorus (Fin 1) → ℝ} (hw₀ : Continuous w₀)
    (t : Icc (0 : ℝ) T) (x : UnitAddTorus (Fin 1)) :
    Measurable[whiteNoiseFiltration μ W hW t.1] fun om ↦ mildTorusSheSol hW hT hw₀ om (t, x) := by
  have hterm_ad : ∀ n : ℕ, ∃ Yn : Ω → ℝ,
      Measurable[whiteNoiseFiltration μ W hW t.1] Yn ∧
        (sheChaosTerm hW hw₀ hT.le t.2.1 t.2.2 x n : Ω → ℝ) =ᵐ[μ] Yn := fun n ↦
    exists_measurable_whiteNoiseFiltration_orderedWienerIntegral hW t.2.1 n
      (memLp_sheChaosKernel hw₀ hT.le t.2.1 t.2.2 x n)
      fun z hz ↦ sheChaosKernel_eq_zero_of_notMem_Ioc le_rfl x n hz
  choose Yn hYn_m hYn_ae using hterm_ad
  let SN : ℕ → Lp ℝ 2 μ := fun N ↦
    ∑ n ∈ Finset.range N, sheChaosTerm hW hw₀ hT.le t.2.1 t.2.2 x n
  have hSN_ae : ∀ N : ℕ, (SN N : Ω → ℝ) =ᵐ[μ] fun om ↦ ∑ n ∈ Finset.range N, Yn n om := fun N ↦ by
    filter_upwards [Lp.coeFn_finsetSum (Finset.range N)
        (fun n ↦ sheChaosTerm hW hw₀ hT.le t.2.1 t.2.2 x n),
      ae_all_iff.mpr hYn_ae] with om h1 h2
    rw [h1, Finset.sum_apply]; exact Finset.sum_congr rfl fun n _ ↦ h2 n
  obtain ⟨Ylim, hYlim_m, hYlim_ae⟩ := exists_measurable_of_tendsto_Lp
    (summable_sheChaosTerm hW hw₀ hT.le t.2.1 t.2.2 x).hasSum.tendsto_sum_nat
    (fun N ↦ Finset.measurable_sum _ fun n _ ↦ hYn_m n) hSN_ae
  exact whiteNoiseFiltration_measurable_of_ae_eq hW t.1
    (measurable_mildTorusSheSol hW hT hw₀ (t, x)) hYlim_m
    ((mildTorusSheSol_ae_eq_tsum hW hT hw₀ (t, x)).trans hYlim_ae)

/-- Small-slab $O(\Delta^2)$ supremum deviation bound around $1$ for `mildTorusSheSol` with
constant initial datum $w_0 \equiv 1$, for any $0 < \Delta \le \min(1, T)$ and $\delta > 0$. -/
public theorem measure_mildTorusSheSol_one_deviation_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {W : (ℝ × UnitAddTorus (Fin 1) → ℝ) → Ω → ℝ}
    (hW : IsTorusSpaceTimeWhiteNoise 1 μ W) {T : ℝ} (hT : 0 < T) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {Δ δ : ℝ}, 0 < Δ → Δ ≤ 1 → (hΔT : Δ ≤ T) → 0 < δ →
      μ {om : Ω | ∃ z : Icc (0 : ℝ) Δ × UnitAddTorus (Fin 1),
          δ ≤ |mildTorusSheSol hW hT (continuous_const (y := (1 : ℝ))) om
            (⟨z.1.1, ⟨z.1.2.1, z.1.2.2.trans hΔT⟩⟩, z.2) - 1|} ≤
        ENNReal.ofReal (K / δ ^ (16 : ℕ) * Δ ^ (2 : ℕ)) := by
  let S_T : ℝ := ∑' n : ℕ, (15 * sheChaosBase T * Real.sqrt T) ^ ((n : ℝ) / 2) /
    (n.factorial : ℝ) ^ (1 / 4 : ℝ)
  have hST_nn : 0 ≤ S_T := tsum_nonneg fun n ↦
    div_nonneg (Real.rpow_nonneg (by have := sheChaosBase_pos T; positivity) _) (by positivity)
  let C_T : ℝ := (Real.sqrt 15 * (Real.sqrt 32 + Real.sqrt (3 + Real.sqrt T)) * S_T) ^ (16 : ℕ)
  have hCT_nn : 0 ≤ C_T := by positivity
  refine ⟨kolmogorovConst 16 4 C_T, kolmogorovConst_nonneg (by norm_num) (by norm_num) hCT_nn,
    fun {Δ δ} hΔ hΔ1 hΔT hδ ↦ ?_⟩
  have h1c : Continuous (fun _ : UnitAddTorus (Fin 1) ↦ (1 : ℝ)) := continuous_const
  let wΔ : Ω → C(Icc (0 : ℝ) Δ × UnitAddTorus (Fin 1), ℝ) := fun om ↦
    { toFun := fun z ↦ mildTorusSheSol hW hT h1c om
        (⟨z.1.1, ⟨z.1.2.1, z.1.2.2.trans hΔT⟩⟩, z.2)
      continuous_toFun := (mildTorusSheSol hW hT h1c om).continuous.comp
        ((continuous_subtype_val.comp continuous_fst).subtype_mk _ |>.prodMk continuous_snd) }
  have hwΔ_meas : ∀ z, AEStronglyMeasurable (fun om ↦ wΔ om z) μ := fun z ↦
    (measurable_mildTorusSheSol hW hT h1c _).aestronglyMeasurable
  have hwΔ_inc : ∀ a b : Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1,
      ∫⁻ om, ‖wΔ om (squareMap Δ hΔ.le a) - wΔ om (squareMap Δ hΔ.le b)‖ₑ ^ ((16 : ℕ) : ℝ) ∂μ ≤
        ENNReal.ofReal (Δ ^ (2 : ℕ) * C_T * squareDist a b ^ (4 : ℝ)) := fun a b ↦ by
    let za := squareMap Δ hΔ.le a
    let zb := squareMap Δ hΔ.le b
    have hae : (fun om ↦ ‖wΔ om za - wΔ om zb‖ₑ ^ ((16 : ℕ) : ℝ)) =ᵐ[μ]
        fun om ↦ ‖(sheStochLp hW h1c hT.le za.1.2.1 (za.1.2.2.trans hΔT) za.2 : Ω → ℝ) om -
          (sheStochLp hW h1c hT.le zb.1.2.1 (zb.1.2.2.trans hΔT) zb.2 : Ω → ℝ) om‖ₑ ^ (16 : ℝ) := by
      filter_upwards [(exists_mildTorusSheStoch hW hT h1c).choose_spec.1
          (⟨za.1.1, ⟨za.1.2.1, za.1.2.2.trans hΔT⟩⟩, za.2),
        (exists_mildTorusSheStoch hW hT h1c).choose_spec.1
          (⟨zb.1.1, ⟨zb.1.2.1, zb.1.2.2.trans hΔT⟩⟩, zb.2)] with om ha hb
      change ‖(torusHeatFlow1D (fun _ ↦ 1) za.1.1 za.2 +
          (exists_mildTorusSheStoch hW hT h1c).choose om
            (⟨za.1.1, ⟨za.1.2.1, za.1.2.2.trans hΔT⟩⟩, za.2)) -
        (torusHeatFlow1D (fun _ ↦ 1) zb.1.1 zb.2 +
          (exists_mildTorusSheStoch hW hT h1c).choose om
            (⟨zb.1.1, ⟨zb.1.2.1, zb.1.2.2.trans hΔT⟩⟩, zb.2))‖ₑ ^ ((16 : ℕ) : ℝ) = _
      rw [torusHeatFlow1D_const, torusHeatFlow1D_const, add_sub_add_left_eq_sub, ha, hb]
      norm_num
    rw [lintegral_congr_ae hae]
    refine (lintegral_sheStochLp_sub_pow16_le hW h1c zero_le_one
      (fun _ ↦ by simp) hΔ hΔT a b).trans (ENNReal.ofReal_le_ofReal ?_)
    refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (squareDist_nonneg a b) _)
    have hΔ14_le : Δ ^ (1 / 4 : ℝ) ≤ Δ ^ (1 / 8 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_ge hΔ hΔ1 (by norm_num)
    have hsum_le : (∑' n : ℕ, (15 * sheChaosBase T * Real.sqrt Δ) ^ ((n : ℝ) / 2) /
        (n.factorial : ℝ) ^ (1 / 4 : ℝ)) ≤ S_T :=
      Summable.tsum_le_tsum (fun n ↦ div_le_div_of_nonneg_right
          (Real.rpow_le_rpow (by have := sheChaosBase_pos T; positivity)
            (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hΔT)
              (by have := sheChaosBase_pos T; positivity)) (by positivity))
          (by positivity))
        (summable_rpow_half_div_rpow_factorial (by have := sheChaosBase_pos T; positivity))
        (summable_rpow_half_div_rpow_factorial (by have := sheChaosBase_pos T; positivity))
    have hbase_le : 1 * Real.sqrt 15 *
          (Real.sqrt 32 * Δ ^ (1 / 8 : ℝ) + Real.sqrt (3 + Real.sqrt T) * Δ ^ (1 / 4 : ℝ)) *
          (∑' n : ℕ, (15 * sheChaosBase T * Real.sqrt Δ) ^ ((n : ℝ) / 2) /
            (n.factorial : ℝ) ^ (1 / 4 : ℝ)) ≤
        Δ ^ (1 / 8 : ℝ) * (Real.sqrt 15 * (Real.sqrt 32 + Real.sqrt (3 + Real.sqrt T)) * S_T) := by
      have hmid : Real.sqrt 32 * Δ ^ (1 / 8 : ℝ) + Real.sqrt (3 + Real.sqrt T) * Δ ^ (1 / 4 : ℝ) ≤
          (Real.sqrt 32 + Real.sqrt (3 + Real.sqrt T)) * Δ ^ (1 / 8 : ℝ) := by
        nlinarith [Real.sqrt_nonneg (3 + Real.sqrt T)]
      have h2 := mul_le_mul (mul_le_mul_of_nonneg_left hmid (Real.sqrt_nonneg 15)) hsum_le
        (tsum_nonneg fun n ↦ div_nonneg (Real.rpow_nonneg
          (by have := sheChaosBase_pos T; positivity) _) (by positivity))
        (mul_nonneg (Real.sqrt_nonneg 15) (by positivity))
      linarith
    have hpow_le := pow_le_pow_left₀ (mul_nonneg (mul_nonneg (mul_nonneg zero_le_one
      (Real.sqrt_nonneg _)) (by positivity))
      (tsum_nonneg fun n ↦ div_nonneg (Real.rpow_nonneg
        (by have := sheChaosBase_pos T; positivity) _) (by positivity))) hbase_le 16
    have hΔpow : (Δ ^ (1 / 8 : ℝ)) ^ (16 : ℕ) = Δ ^ (2 : ℕ) := by
      rw [← Real.rpow_natCast (Δ ^ (1 / 8 : ℝ)) 16, ← Real.rpow_mul hΔ.le]
      have hexp : (1 / 8 : ℝ) * ((16 : ℕ) : ℝ) = ((2 : ℕ) : ℝ) := by norm_num
      rw [hexp, Real.rpow_natCast]
    dsimp only [sheIncConst, C_T]
    calc _ ≤ (Δ ^ (1 / 8 : ℝ) *
          (Real.sqrt 15 * (Real.sqrt 32 + Real.sqrt (3 + Real.sqrt T)) * S_T)) ^ 16 := hpow_le
      _ = _ := by rw [mul_pow, hΔpow]
  have hbd := measure_exists_sub_zero_ge_le hΔ wΔ (by norm_num : 1 ≤ 16) (by norm_num : (2 : ℝ) < 4)
    (mul_nonneg (sq_nonneg Δ) hCT_nn) hwΔ_meas hwΔ_inc hδ
  have h0_eq : ∀ om, wΔ om (⟨0, left_mem_Icc.mpr hΔ.le⟩, 0) = 1 := fun om ↦
    mildTorusSheSol_zero hW hT h1c om 0
  have hset_eq : {om : Ω | ∃ z : Icc (0 : ℝ) Δ × UnitAddTorus (Fin 1),
      δ ≤ |mildTorusSheSol hW hT (continuous_const (y := (1 : ℝ))) om
        (⟨z.1.1, ⟨z.1.2.1, z.1.2.2.trans hΔT⟩⟩, z.2) - 1|} =
      {om : Ω | ∃ z : Icc (0 : ℝ) Δ × UnitAddTorus (Fin 1),
        δ ≤ |wΔ om z - wΔ om (⟨0, left_mem_Icc.mpr hΔ.le⟩, 0)|} := by
    ext om; simp only [mem_ofPred_eq, h0_eq, wΔ, ContinuousMap.coe_mk]
  rw [hset_eq]
  exact hbd.trans_eq (by rw [kolmogorovConst_mul, mul_div_assoc, mul_comm (Δ ^ 2)])

end MildSolutionConstruction

section MildEquationAndUniqueness

private lemma torusSheMildIntegrand_eq_ite {Ω : Type*} {T : ℝ} (σ : ℝ)
    (w : Ω → C(Icc (0 : ℝ) T × UnitAddTorus (Fin 1), ℝ)) (t : Icc (0 : ℝ) T)
    (x : UnitAddTorus (Fin 1)) (sy : ℝ × UnitAddTorus (Fin 1)) (om : Ω) :
    torusSheMildIntegrand σ w t x sy om =
      if h : 0 < sy.1 ∧ sy.1 ≤ t.1 then
        σ * torusHeatKernel1D (t.1 - sy.1) (x - sy.2) *
          w om (⟨sy.1, ⟨h.1.le, h.2.trans t.2.2⟩⟩, sy.2)
      else 0 := rfl

private lemma torusSpaceTimeMeasure_time_eq_zero (t : ℝ) :
    torusSpaceTimeMeasure 1 ({u : ℝ × UnitAddTorus (Fin 1) | u.1 = t}) = 0 := by
  have hset : {u : ℝ × UnitAddTorus (Fin 1) | u.1 = t} = ({t} : Set ℝ) ×ˢ univ := by
    ext ⟨s, _⟩; simp
  rw [hset]
  change ((volume : Measure ℝ).prod (volume : Measure (UnitAddTorus (Fin 1)))) _ = 0
  rw [Measure.prod_prod, Real.volume_singleton, zero_mul]

private lemma integrableOn_sub_rpow_neg_half (t : ℝ) :
    IntegrableOn (fun s : ℝ ↦ (t - s) ^ (-(1 / 2 : ℝ))) (Ioo 0 t) := by
  have hint : IntervalIntegrable (fun s : ℝ ↦ (t - s) ^ (-(1 / 2 : ℝ))) volume 0 t := by
    simpa only [sub_zero, sub_self] using ((intervalIntegral.intervalIntegrable_rpow'
      (a := 0) (b := t) (by norm_num : (-1 : ℝ) < -(1 / 2))).comp_sub_left t).symm
  by_cases ht : 0 ≤ t
  · rw [intervalIntegrable_iff_integrableOn_Ioo_of_le ht] at hint; exact hint
  · rw [Ioo_eq_empty (by linarith)]; exact integrableOn_empty

private lemma integral_torusHeatKernel1D_shift_sq_le {s t T : ℝ}
    (_hs0 : 0 < s) (hst : s < t) (htT : t ≤ T) (x : UnitAddTorus (Fin 1)) :
    ∫ y : UnitAddTorus (Fin 1), torusHeatKernel1D (t - s) (x - y) ^ 2 ≤
      (Real.sqrt T + 1) * (t - s) ^ (-(1 / 2 : ℝ)) := by
  have hshift : ∫ y : UnitAddTorus (Fin 1), torusHeatKernel1D (t - s) (x - y) ^ 2 =
      ∫ y : UnitAddTorus (Fin 1), torusHeatKernel1D (t - s) y ^ 2 := by
    have heq : (fun y : UnitAddTorus (Fin 1) ↦ torusHeatKernel1D (t - s) (x - y) ^ 2) =
        fun y ↦ torusHeatKernel1D (t - s) (y + -x) ^ 2 := funext fun y ↦ by
      rw [← torusHeatKernel1D_neg (t - s) (x - y), neg_sub, sub_eq_add_neg y x]
    rw [heq]
    exact integral_add_right_eq_self
      (fun y : UnitAddTorus (Fin 1) ↦ torusHeatKernel1D (t - s) y ^ 2) (-x)
  rw [hshift, integral_torusHeatKernel1D_sq (sub_pos.mpr hst)]
  have hts : 0 < t - s := sub_pos.mpr hst
  have hle := torusHeatKernel1D_le (by linarith : 0 < 2 * (t - s)) 0
  have hinv : (Real.sqrt (t - s))⁻¹ = (t - s) ^ (-(1 / 2 : ℝ)) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hts.le]
  have h1le : (1 : ℝ) ≤ Real.sqrt T * (t - s) ^ (-(1 / 2 : ℝ)) := by
    rw [← hinv]
    exact (le_mul_inv_iff₀ (Real.sqrt_pos.mpr hts)).mpr
      (by simpa using Real.sqrt_le_sqrt (by linarith : t - s ≤ T))
  have h2le : (2 * Real.sqrt (Real.pi * (2 * (t - s))))⁻¹ ≤ (t - s) ^ (-(1 / 2 : ℝ)) := by
    rw [show Real.pi * (2 * (t - s)) = (2 * Real.pi) * (t - s) by ring,
      Real.sqrt_mul (by positivity), mul_inv, mul_inv, hinv]
    have hge : 1 ≤ Real.sqrt (2 * Real.pi) := Real.one_le_sqrt.mpr (by linarith [Real.two_le_pi])
    have hinv2 : (2 : ℝ)⁻¹ * (Real.sqrt (2 * Real.pi))⁻¹ ≤ 1 := by
      linarith [inv_le_one_of_one_le₀ hge]
    nlinarith [Real.rpow_nonneg hts.le (-(1 / 2 : ℝ))]
  linarith

private lemma continuousOn_torusHeatKernel1D_Ioi :
    ContinuousOn (fun z : ℝ × UnitAddTorus (Fin 1) ↦ torusHeatKernel1D z.1 z.2)
      (Ioi (0 : ℝ) ×ˢ univ) := by
  have hq : IsOpenQuotientMap (Prod.map (id : ℝ → ℝ) (torusQuotient 1)) :=
    IsOpenQuotientMap.id.prodMap (isOpenQuotientMap_torusQuotient 1)
  have hlift : ContinuousOn (fun z : ℝ × (Fin 1 → ℝ) ↦
      torusHeatKernel1D z.1 (torusQuotient 1 z.2)) (Ioi (0 : ℝ) ×ˢ univ) :=
    torusHeatKernel1D_contDiffOn.continuousOn
  intro z hz
  rw [continuousWithinAt_iff_continuousAt ((isOpen_Ioi.prod isOpen_univ).mem_nhds hz)]
  obtain ⟨y, hy⟩ := hq.surjective z
  have hy_mem : y ∈ Ioi (0 : ℝ) ×ˢ (univ : Set (Fin 1 → ℝ)) :=
    ⟨by simpa [← hy] using hz.1, mem_univ _⟩
  have hcont_y : ContinuousAt (fun w : ℝ × (Fin 1 → ℝ) ↦
      torusHeatKernel1D w.1 (torusQuotient 1 w.2)) y :=
    (hlift y hy_mem).continuousAt ((isOpen_Ioi.prod isOpen_univ).mem_nhds hy_mem)
  rw [ContinuousAt, ← hy, ← hq.map_nhds_eq y, Filter.tendsto_map'_iff]
  exact hcont_y

private lemma memLp_torusHeatKernel1D_Ioc {t T : ℝ} (_ht0 : 0 < t) (htT : t ≤ T)
    (x : UnitAddTorus (Fin 1)) :
    MemLp (fun z : ℝ × UnitAddTorus (Fin 1) ↦
      if 0 < z.1 ∧ z.1 ≤ t then torusHeatKernel1D (t - z.1) (x - z.2) else 0) 2
      (torusSpaceTimeMeasure 1) := by
  have hcond : MeasurableSet {z : ℝ × UnitAddTorus (Fin 1) | 0 < z.1 ∧ z.1 ≤ t} :=
    (measurableSet_lt measurable_const measurable_fst).inter
      (measurableSet_le measurable_fst measurable_const)
  have hk_m : Measurable fun z : ℝ × UnitAddTorus (Fin 1) ↦
      torusHeatKernel1D (t - z.1) (x - z.2) :=
    measurable_torusHeatKernel1D_joint.comp
      ((measurable_const.sub measurable_fst).prodMk (measurable_const.sub measurable_snd))
  have hf_m : Measurable fun z : ℝ × UnitAddTorus (Fin 1) ↦
      if 0 < z.1 ∧ z.1 ≤ t then torusHeatKernel1D (t - z.1) (x - z.2) else 0 :=
    Measurable.ite hcond hk_m measurable_const
  rw [memLp_two_iff_integrable_sq hf_m.aestronglyMeasurable]
  have hfin : ∫⁻ z, ENNReal.ofReal
      ((if 0 < z.1 ∧ z.1 ≤ t then torusHeatKernel1D (t - z.1) (x - z.2) else 0) ^ 2)
      ∂torusSpaceTimeMeasure 1 < ⊤ := by
    change ∫⁻ z, _ ∂((volume : Measure ℝ).prod (volume : Measure (UnitAddTorus (Fin 1)))) < ⊤
    rw [lintegral_prod _ ((hf_m.pow_const 2).ennreal_ofReal.aemeasurable)]
    have hslice_le : ∀ s : ℝ, ∫⁻ y : UnitAddTorus (Fin 1),
        ENNReal.ofReal ((if 0 < s ∧ s ≤ t then torusHeatKernel1D (t - s) (x - y) else 0) ^ 2) ≤
        ENNReal.ofReal (if 0 < s ∧ s < t then
          (Real.sqrt T + 1) * (t - s) ^ (-(1 / 2 : ℝ)) else 0) := fun s ↦ by
      by_cases hs : 0 < s ∧ s < t
      · have hs' : 0 < s ∧ s ≤ t := ⟨hs.1, hs.2.le⟩
        simp only [hs, hs', and_self, ↓reduceIte]
        have hint_y : Integrable (fun y : UnitAddTorus (Fin 1) ↦
            torusHeatKernel1D (t - s) (x - y) ^ 2) volume :=
          (((continuous_torusHeatKernel1D (sub_pos.mpr hs.2)).comp
            (continuous_const.sub continuous_id)).pow 2).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)
        rw [← ofReal_integral_eq_lintegral_ofReal hint_y (.of_forall fun _ ↦ sq_nonneg _)]
        exact ENNReal.ofReal_le_ofReal (integral_torusHeatKernel1D_shift_sq_le hs.1 hs.2 htT x)
      · by_cases hst : s = t
        · subst hst; simp [sub_self]
        · have hs' : ¬ (0 < s ∧ s ≤ t) := fun h ↦ hs ⟨h.1, lt_of_le_of_ne h.2 hst⟩
          simp [hs, hs']
    have hint_g : Integrable (fun s : ℝ ↦
        if 0 < s ∧ s < t then (Real.sqrt T + 1) * (t - s) ^ (-(1 / 2 : ℝ)) else 0) volume := by
      have hind : (fun s : ℝ ↦
            if 0 < s ∧ s < t then (Real.sqrt T + 1) * (t - s) ^ (-(1 / 2 : ℝ)) else 0) =
          (Ioo (0 : ℝ) t).indicator (fun s ↦ (Real.sqrt T + 1) * (t - s) ^ (-(1 / 2 : ℝ))) := by
        ext s; by_cases hs : 0 < s ∧ s < t <;> simp [hs, Set.mem_Ioo]
      rw [hind, integrable_indicator_iff measurableSet_Ioo]
      exact (integrableOn_sub_rpow_neg_half t).const_mul _
    refine (lintegral_mono hslice_le).trans_lt ?_
    rw [← ofReal_integral_eq_lintegral_ofReal hint_g (.of_forall fun s ↦ by
      dsimp only; split_ifs with hs
      · exact mul_nonneg (by positivity) (Real.rpow_nonneg (sub_nonneg.mpr hs.2.le) _)
      · exact le_rfl)]
    exact ENNReal.ofReal_lt_top
  refine ⟨(hf_m.pow_const 2).aestronglyMeasurable, ?_⟩
  simpa only [HasFiniteIntegral, Real.eNorm_eq_ofReal (sq_nonneg _)] using hfin

private lemma isTorusPredictableWalshIntegrand_torusSheMildIntegrand
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℝ mΩ} {T : ℝ} {t : Icc (0 : ℝ) T} (ht0 : 0 < t.1)
    (x : UnitAddTorus (Fin 1))
    {w : Ω → C(Icc (0 : ℝ) T × UnitAddTorus (Fin 1), ℝ)}
    (hw_ad : ∀ (r : Icc (0 : ℝ) T) (y : UnitAddTorus (Fin 1)),
      Measurable[ℱ r.1] fun om ↦ w om (r, y))
    {M : ℝ} (hw_l2 : ∀ z : Icc (0 : ℝ) T × UnitAddTorus (Fin 1),
      MemLp (fun om ↦ w om z) 2 μ ∧ ∫ om, (w om z) ^ 2 ∂μ ≤ M) :
    IsTorusPredictableWalshIntegrand μ ℱ T (torusSheMildIntegrand 1 w t x) := by
  have heq : torusSheMildIntegrand 1 w t x =
      fun z om ↦ if h : 0 < z.1 ∧ z.1 ≤ t.1 then
        torusHeatKernel1D (t.1 - z.1) (x - z.2) *
          w om (⟨z.1, ⟨h.1.le, h.2.trans t.2.2⟩⟩, z.2) else 0 := by
    ext z om; rw [torusSheMildIntegrand_eq_ite]; simp only [one_mul]
  rw [heq]
  refine isTorusPredictableWalshIntegrand_of_continuous_mul ht0 t.2.2
    (K := fun z : ℝ × UnitAddTorus (Fin 1) ↦ torusHeatKernel1D (t.1 - z.1) (x - z.2))
    (fun s hs ↦ ?_) (memLp_torusHeatKernel1D_Ioc ht0 t.2.2 x) hw_ad hw_l2
  have hsub_c : Continuous fun z : ℝ × UnitAddTorus (Fin 1) ↦ (t.1 - z.1, x - z.2) :=
    (continuous_const.sub continuous_fst).prodMk (continuous_const.sub continuous_snd)
  exact continuousOn_torusHeatKernel1D_Ioi.comp hsub_c.continuousOn
    fun z hz ↦ ⟨sub_pos.mpr (lt_of_le_of_lt hz.1.2 hs.2), mem_univ _⟩

/-- Continuous, `whiteNoiseFiltration`-adapted modification of the single chaos component
`sheChaosTerm ... n`. -/
private lemma exists_wChaos {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
    {W : (ℝ × UnitAddTorus (Fin 1) → ℝ) → Ω → ℝ} (hW : IsTorusSpaceTimeWhiteNoise 1 μ W)
    {T : ℝ} (hT : 0 < T) {w₀ : UnitAddTorus (Fin 1) → ℝ} (hw₀ : Continuous w₀)
    {M : ℝ} (hM_nn : 0 ≤ M) (hM : ∀ y, |w₀ y| ≤ M) (n : ℕ) :
    ∃ wn : Ω → C(Icc (0 : ℝ) T × UnitAddTorus (Fin 1), ℝ),
      (∀ z : Icc (0 : ℝ) T × UnitAddTorus (Fin 1),
        (fun om ↦ wn om z) =ᵐ[μ] sheChaosTerm hW hw₀ hT.le z.1.2.1 z.1.2.2 z.2 n) ∧
      (∀ (r : Icc (0 : ℝ) T) (y : UnitAddTorus (Fin 1)),
        Measurable[whiteNoiseFiltration μ W hW r.1] fun om ↦ wn om (r, y)) ∧
      (∀ z : Icc (0 : ℝ) T × UnitAddTorus (Fin 1),
        MemLp (fun om ↦ wn om z) 2 μ ∧
          ∫ om, (wn om z) ^ 2 ∂μ ≤
            (M * (sheChaosBase T * Real.sqrt T) ^ ((n : ℝ) / 2) /
              (n.factorial : ℝ) ^ (1 / 4 : ℝ)) ^ 2) := by
  have hL2_of_ae : ∀ (wn : Ω → C(Icc (0 : ℝ) T × UnitAddTorus (Fin 1), ℝ)),
      (∀ z, (fun om ↦ wn om z) =ᵐ[μ] sheChaosTerm hW hw₀ hT.le z.1.2.1 z.1.2.2 z.2 n) →
      ∀ z : Icc (0 : ℝ) T × UnitAddTorus (Fin 1),
        MemLp (fun om ↦ wn om z) 2 μ ∧
          ∫ om, (wn om z) ^ 2 ∂μ ≤
            (M * (sheChaosBase T * Real.sqrt T) ^ ((n : ℝ) / 2) /
              (n.factorial : ℝ) ^ (1 / 4 : ℝ)) ^ 2 := fun wn hae z ↦ by
    refine ⟨(Lp.memLp _).ae_eq (hae z).symm, ?_⟩
    have hsq : ∫ om, (wn om z) ^ 2 ∂μ = ‖sheChaosTerm hW hw₀ hT.le z.1.2.1 z.1.2.2 z.2 n‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      exact integral_congr_ae ((hae z).mono fun om hom ↦ by simp [hom, sq])
    rw [hsq]
    have hbd := norm_sheChaosTerm_le hW hw₀ hM_nn hM hT.le z.1.2.1 z.1.2.2 z.2 n
    have hmon : M * (sheChaosBase T * Real.sqrt z.1.1) ^ ((n : ℝ) / 2) /
          (n.factorial : ℝ) ^ (1 / 4 : ℝ) ≤
        M * (sheChaosBase T * Real.sqrt T) ^ ((n : ℝ) / 2) /
          (n.factorial : ℝ) ^ (1 / 4 : ℝ) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (mul_nonneg (sheChaosBase_pos T).le (Real.sqrt_nonneg _))
          (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt z.1.2.2) (sheChaosBase_pos T).le)
          (by positivity)) hM_nn) (by positivity)
    exact pow_le_pow_left₀ (norm_nonneg _) (hbd.trans hmon) 2
  cases n with
  | zero =>
    let w0 : Ω → C(Icc (0 : ℝ) T × UnitAddTorus (Fin 1), ℝ) := fun _ ↦
      { toFun := fun z ↦ torusHeatFlow1D w₀ z.1.1 z.2
        continuous_toFun := (continuousOn_torusHeatFlow1D hw₀).comp_continuous
          ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
          fun z ↦ ⟨z.1.2.1, mem_univ z.2⟩ }
    have hae : ∀ z, (fun om ↦ w0 om z) =ᵐ[μ]
        sheChaosTerm hW hw₀ hT.le z.1.2.1 z.1.2.2 z.2 0 := fun z ↦
      (sheChaosTerm_zero_ae hW hw₀ hT.le z.1.2.1 z.1.2.2 z.2).symm
    exact ⟨w0, hae, fun _ _ ↦ measurable_const, hL2_of_ae w0 hae⟩
  | succ m =>
    let X : Icc (0 : ℝ) T × UnitAddTorus (Fin 1) → Ω → ℝ := fun z ↦
      if z.1.1 = 0 then fun _ ↦ 0 else
        (sheChaosTerm hW hw₀ hT.le z.1.2.1 z.1.2.2 z.2 (m + 1) : Ω → ℝ)
    have hX_ae : ∀ z, X z =ᵐ[μ]
        (sheChaosTerm hW hw₀ hT.le z.1.2.1 z.1.2.2 z.2 (m + 1) : Ω → ℝ) := fun z ↦ by
      dsimp only [X]
      split_ifs with hz
      · have hz0 : z.1 = ⟨0, left_mem_Icc.mpr hT.le⟩ := Subtype.ext hz
        have h0 : sheChaosTerm hW hw₀ hT.le z.1.2.1 z.1.2.2 z.2 (m + 1) = 0 := by
          convert sheChaosTerm_of_time_zero hW hw₀ hT.le z.2 m
        rw [h0]
        exact (Lp.coeFn_zero ℝ 2 μ).symm
      · exact EventuallyEq.rfl
    let A_m : ℝ := ((2 * (8 : ℕ) - 1 : ℝ) ^ (((m + 1 : ℕ) : ℝ) / 2)) *
      (M * (Real.sqrt 32 * T ^ (1 / 8 : ℝ) + Real.sqrt (3 + Real.sqrt T) * T ^ (1 / 4 : ℝ)) *
        ((sheChaosBase T * Real.sqrt T) ^ ((m : ℝ) / 2) / (m.factorial : ℝ) ^ (1 / 4 : ℝ)))
    have hAm_nn : 0 ≤ A_m := by
      dsimp only [A_m]; have := sheChaosBase_pos T; positivity
    have hX_inc : ∀ a b : Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1,
        ∫⁻ om, ‖X (squareMap T hT.le a) om - X (squareMap T hT.le b) om‖ₑ ^ ((16 : ℕ) : ℝ) ∂μ ≤
          ENNReal.ofReal (A_m ^ (16 : ℕ) * squareDist a b ^ (4 : ℝ)) := fun a b ↦ by
      let za := squareMap T hT.le a
      let zb := squareMap T hT.le b
      let fa := (memLp_sheChaosKernel hw₀ hT.le za.1.2.1 za.1.2.2 za.2 (m + 1)).toLp _
      let fb := (memLp_sheChaosKernel hw₀ hT.le zb.1.2.1 zb.1.2.2 zb.2 (m + 1)).toLp _
      have hae_sub : (fun om ↦ X za om - X zb om) =ᵐ[μ]
          (orderedWienerIntegral hW (m + 1) (fa - fb) : Ω → ℝ) := by
        rw [map_sub]
        filter_upwards [hX_ae za, hX_ae zb,
          Lp.coeFn_sub (orderedWienerIntegral hW (m + 1) fa)
            (orderedWienerIntegral hW (m + 1) fb)] with om h1 h2 h3
        rw [h1, h2, h3]; rfl
      have heLp := eLpNorm_orderedWienerIntegral_two_mul_le hW (m + 1) 8 (by norm_num) (fa - fb)
      have hkd := norm_toLp_sheChaosKernel_sub_squareMap_le hw₀ hM_nn hM hT le_rfl a b m
      have heLp' : eLpNorm (fun om ↦ X za om - X zb om) (16 : ℕ) μ ≤
          ENNReal.ofReal (A_m * squareDist a b ^ (1 / 4 : ℝ)) := by
        rw [eLpNorm_congr_ae hae_sub]
        refine heLp.trans (ENNReal.ofReal_le_ofReal ?_)
        have h1 := mul_le_mul_of_nonneg_left hkd
          (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2 * (8 : ℕ) - 1) (((m + 1 : ℕ) : ℝ) / 2))
        dsimp only [A_m]
        linarith
      have hlint := lintegral_pow16_le_of_eLpNorm_le
        (((Lp.aestronglyMeasurable _).congr (hX_ae za).symm).sub
          ((Lp.aestronglyMeasurable _).congr (hX_ae zb).symm))
        (mul_nonneg hAm_nn (Real.rpow_nonneg (squareDist_nonneg a b) _)) heLp'
      have hcast : ((16 : ℕ) : ℝ) = (16 : ℝ) := by norm_num
      rw [hcast]
      refine hlint.trans_eq ?_
      congr 1
      rw [mul_pow, ← Real.rpow_natCast (squareDist a b ^ (1 / 4 : ℝ)) 16,
        ← Real.rpow_mul (squareDist_nonneg a b)]
      have hexp : (1 / 4 : ℝ) * ((16 : ℕ) : ℝ) = 4 := by norm_num
      rw [hexp]
    obtain ⟨wn, hwn_ae, _, hwn_meas⟩ := exists_continuous_modification_torus hT X (fun _ ↦ 0)
      continuous_const (fun _ _ ↦ by simp [X]) (p := 16) (by norm_num) (β := 4) (by norm_num)
      (pow_nonneg hAm_nn 16) (fun z ↦ (Lp.aestronglyMeasurable _).congr (hX_ae z).symm) hX_inc
    have hwn_ae' : ∀ z, (fun om ↦ wn om z) =ᵐ[μ]
        sheChaosTerm hW hw₀ hT.le z.1.2.1 z.1.2.2 z.2 (m + 1) := fun z ↦
      (hwn_ae z).trans (hX_ae z)
    refine ⟨wn, hwn_ae', fun r y ↦ ?_, hL2_of_ae wn hwn_ae'⟩
    obtain ⟨Y, hYm, hYae⟩ := exists_measurable_whiteNoiseFiltration_orderedWienerIntegral
      hW r.2.1 (m + 1) (memLp_sheChaosKernel hw₀ hT.le r.2.1 r.2.2 y (m + 1))
      fun z hz ↦ sheChaosKernel_eq_zero_of_notMem_Ioc le_rfl y (m + 1) hz
    exact whiteNoiseFiltration_measurable_of_ae_eq hW r.1 (hwn_meas (r, y)) hYm
      ((hwn_ae' (r, y)).trans hYae)

/-- `mildTorusSheSol` satisfies `IsMildTorusMultiplicativeSheFor` relative to
`whiteNoiseFiltration` and any valid Walsh integral `J`. -/
public theorem isMildTorusMultiplicativeSheFor_mildTorusSheSol
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
    {W : (ℝ × UnitAddTorus (Fin 1) → ℝ) → Ω → ℝ} (hW : IsTorusSpaceTimeWhiteNoise 1 μ W)
    {T : ℝ} (hT : 0 < T) {w₀ : UnitAddTorus (Fin 1) → ℝ} (hw₀ : Continuous w₀)
    {J : (ℝ × UnitAddTorus (Fin 1) → Ω → ℝ) → Ω → ℝ}
    (hJ : IsTorusWalshIntegralFor μ (whiteNoiseFiltration μ W hW) T W J) :
    IsMildTorusMultiplicativeSheFor μ (whiteNoiseFiltration μ W hW) T 1 J w₀
      (mildTorusSheSol hW hT hw₀) := by
  have : IsProbabilityMeasure μ := hW.isProbabilityMeasure
  obtain ⟨M, hM_nn, hM⟩ := exists_nonneg_bound_of_continuous hw₀
  let B : ℝ := (M * ∑' n : ℕ, (sheChaosBase T * Real.sqrt T) ^ ((n : ℝ) / 2) /
    (n.factorial : ℝ) ^ (1 / 4 : ℝ)) ^ 2
  have hB_nn : 0 ≤ B := sq_nonneg _
  have hw_ad := measurable_whiteNoiseFiltration_mildTorusSheSol hW hT hw₀
  have hw_l2 : ∀ z : Icc (0 : ℝ) T × UnitAddTorus (Fin 1),
      MemLp (fun om ↦ mildTorusSheSol hW hT hw₀ om z) 2 μ ∧
        ∫ om, (mildTorusSheSol hW hT hw₀ om z) ^ 2 ∂μ ≤ B := fun z ↦
    ⟨memLp_mildTorusSheSol hW hT hw₀ z, integral_sq_mildTorusSheSol_le hW hT hw₀ hM_nn hM z⟩
  refine ⟨hw_ad, ⟨B, hB_nn, hw_l2⟩, fun h0 om x ↦ ?_, fun t ht0 x ↦ ?_⟩
  · have heq : (⟨0, h0⟩ : Icc (0 : ℝ) T) = ⟨0, left_mem_Icc.mpr hT.le⟩ := Subtype.ext rfl
    rw [heq]; exact mildTorusSheSol_zero hW hT hw₀ om x
  · have hH_pred := isTorusPredictableWalshIntegrand_torusSheMildIntegrand ht0 x hw_ad hw_l2
    refine ⟨hH_pred, ?_⟩
    choose wC hwC_ae hwC_ad hwC_l2 using fun n ↦ exists_wChaos hW hT hw₀ hM_nn hM n
    have hHn_pred : ∀ n, IsTorusPredictableWalshIntegrand μ (whiteNoiseFiltration μ W hW) T
        (torusSheMildIntegrand 1 (wC n) t x) := fun n ↦
      isTorusPredictableWalshIntegrand_torusSheMildIntegrand ht0 x (hwC_ad n) (hwC_l2 n)
    have hJHn : ∀ n : ℕ, J (torusSheMildIntegrand 1 (wC n) t x) =ᵐ[μ]
        (sheChaosTerm hW hw₀ hT.le t.2.1 t.2.2 x (n + 1) : Ω → ℝ) := fun n ↦ by
      refine walsh_eq_orderedWienerIntegral_succ hT.le hJ n
        (memLp_sheChaosKernel hw₀ hT.le t.2.1 t.2.2 x (n + 1))
        (fun z hz ↦ sheChaosKernel_eq_zero_of_notMem_Ioc t.2.2 x (n + 1) hz)
        (hHn_pred n) ?_
      filter_upwards [compl_mem_ae_iff.mpr (torusSpaceTimeMeasure_time_eq_zero t.1)] with u hu
      have hne_t : u.1 ≠ t.1 := hu
      by_cases hu_mem : 0 < u.1 ∧ u.1 < t.1
      · have hu_le : u.1 ≤ t.1 := hu_mem.2.le
        have hfun : (fun w : Fin n → ℝ × UnitAddTorus (Fin 1) ↦
            if ∀ k : Fin n, (w k).1 < u.1 then
              sheChaosKernel w₀ t.1 x (n + 1) (Fin.snoc w u) else 0) =
            fun w ↦ torusHeatKernel1D (t.1 - u.1) (x - u.2) *
              sheChaosKernel w₀ u.1 u.2 n w := funext fun w ↦ by
          rw [sheChaosKernel_succ_snoc_ite, sheChaosKernel_succ_snoc]
          simp only [hu_mem, and_self, ↓reduceIte]
        have hfu : MemLp (fun w : Fin n → ℝ × UnitAddTorus (Fin 1) ↦
            if ∀ k : Fin n, (w k).1 < u.1 then
              sheChaosKernel w₀ t.1 x (n + 1) (Fin.snoc w u) else 0) 2
            (orderedSimplexMeasure n) := by
          rw [hfun]
          exact (memLp_sheChaosKernel hw₀ hT.le hu_mem.1.le (hu_le.trans t.2.2) u.2 n).const_mul _
        refine ⟨hfu, ?_⟩
        have htoLp : hfu.toLp _ = torusHeatKernel1D (t.1 - u.1) (x - u.2) •
            (memLp_sheChaosKernel hw₀ hT.le hu_mem.1.le (hu_le.trans t.2.2) u.2 n).toLp _ := by
          apply Lp.ext
          filter_upwards [hfu.coeFn_toLp,
            Lp.coeFn_smul (torusHeatKernel1D (t.1 - u.1) (x - u.2))
              ((memLp_sheChaosKernel hw₀ hT.le hu_mem.1.le (hu_le.trans t.2.2) u.2 n).toLp _),
            (memLp_sheChaosKernel hw₀ hT.le hu_mem.1.le (hu_le.trans t.2.2) u.2 n).coeFn_toLp]
            with w h1 h2 h3
          rw [h1, h2, Pi.smul_apply, smul_eq_mul, h3, congr_fun hfun w]
        rw [htoLp, map_smul]
        filter_upwards [hwC_ae n (⟨u.1, ⟨hu_mem.1.le, hu_le.trans t.2.2⟩⟩, u.2),
          Lp.coeFn_smul (torusHeatKernel1D (t.1 - u.1) (x - u.2))
            (sheChaosTerm hW hw₀ hT.le hu_mem.1.le (hu_le.trans t.2.2) u.2 n)] with om h1 h2
        have hcond : 0 < u.1 ∧ u.1 ≤ t.1 := ⟨hu_mem.1, hu_le⟩
        simp only [torusSheMildIntegrand_eq_ite, hcond, and_self, ↓reduceDIte, one_mul]
        dsimp only [sheChaosTerm] at h1 h2
        rw [h2, Pi.smul_apply, smul_eq_mul, h1]
      · have hnot : ¬ (0 < u.1 ∧ u.1 ≤ t.1) := fun h ↦ hu_mem ⟨h.1, lt_of_le_of_ne h.2 hne_t⟩
        have hfun : (fun w : Fin n → ℝ × UnitAddTorus (Fin 1) ↦
            if ∀ k : Fin n, (w k).1 < u.1 then
              sheChaosKernel w₀ t.1 x (n + 1) (Fin.snoc w u) else 0) = 0 := funext fun w ↦ by
          rw [sheChaosKernel_succ_snoc_ite, sheChaosKernel_succ_snoc]
          simp only [hu_mem, ↓reduceIte]; rfl
        have hfu : MemLp (fun w : Fin n → ℝ × UnitAddTorus (Fin 1) ↦
            if ∀ k : Fin n, (w k).1 < u.1 then
              sheChaosKernel w₀ t.1 x (n + 1) (Fin.snoc w u) else 0) 2
            (orderedSimplexMeasure n) := by rw [hfun]; exact MemLp.zero
        refine ⟨hfu, ?_⟩
        have htoLp : hfu.toLp _ = 0 := by
          apply Lp.ext
          filter_upwards [hfu.coeFn_toLp, Lp.coeFn_zero ℝ 2 (orderedSimplexMeasure n)] with w h1 h2
          rw [h1, h2, congr_fun hfun w]
        rw [htoLp, map_zero]
        filter_upwards [Lp.coeFn_zero ℝ 2 μ] with om h0
        simp only [torusSheMildIntegrand_eq_ite, hnot, ↓reduceDIte, h0, Pi.zero_apply]
    let S : ℕ → ℝ × UnitAddTorus (Fin 1) → Ω → ℝ := fun N z om ↦
      ∑ n ∈ Finset.range N, torusSheMildIntegrand 1 (wC n) t x z om
    have hS_pred : ∀ N, IsTorusPredictableWalshIntegrand μ
        (whiteNoiseFiltration μ W hW) T (S N) := by
      intro N
      induction N with
      | zero =>
        have h0 : S 0 = 0 := by ext z om; simp [S]
        rw [h0]; exact isTorusPredictableWalshIntegrand_zero _ _ _
      | succ N ih =>
        have hadd : S (N + 1) = S N + torusSheMildIntegrand 1 (wC N) t x := by
          ext z om; simp only [S, Finset.sum_range_succ, Pi.add_apply]
        rw [hadd]
        exact isTorusPredictableWalshIntegrand_add ih (hHn_pred N)
    have hJS_ae : ∀ N, J (S N) =ᵐ[μ]
        ((∑ n ∈ Finset.range N, sheChaosTerm hW hw₀ hT.le t.2.1 t.2.2 x (n + 1) : Lp ℝ 2 μ) :
          Ω → ℝ) := by
      intro N
      induction N with
      | zero =>
        have h0 : S 0 = 0 := by ext z om; simp [S]
        rw [h0, Finset.range_zero, Finset.sum_empty]
        exact hJ.map_zero_ae_eq.trans (Lp.coeFn_zero ℝ 2 μ).symm
      | succ N ih =>
        have hadd : S (N + 1) = S N + torusSheMildIntegrand 1 (wC N) t x := by
          ext z om; simp only [S, Finset.sum_range_succ, Pi.add_apply]
        rw [hadd, Finset.sum_range_succ]
        filter_upwards [hJ.map_add (S N) _ (hS_pred N) (hHn_pred N), ih, hJHn N,
          Lp.coeFn_add (∑ n ∈ Finset.range N, sheChaosTerm hW hw₀ hT.le t.2.1 t.2.2 x (n + 1))
            (sheChaosTerm hW hw₀ hT.le t.2.1 t.2.2 x (N + 1))] with om h1 h2 h3 h4
        rw [h1, Pi.add_apply, h2, h3, h4, Pi.add_apply]
    let JH_lp : Lp ℝ 2 μ := (hJ.isometry _ hH_pred).1.toLp (J (torusSheMildIntegrand 1
      (mildTorusSheSol hW hT hw₀) t x))
    let JS_lp : ℕ → Lp ℝ 2 μ := fun N ↦
      ∑ n ∈ Finset.range N, sheChaosTerm hW hw₀ hT.le t.2.1 t.2.2 x (n + 1)
    let maj : ℕ → ℝ := fun n ↦
      M * ((sheChaosBase T * Real.sqrt T) ^ ((n : ℝ) / 2) / (n.factorial : ℝ) ^ (1 / 4 : ℝ))
    have hmaj_summ : Summable maj :=
      (summable_rpow_half_div_rpow_factorial
        (mul_nonneg (sheChaosBase_pos T).le (Real.sqrt_nonneg T))).mul_left M
    let rem : ℕ → ℝ := fun N ↦ ∑' k : ℕ, maj (k + N)
    have hrem_nn : ∀ N, 0 ≤ rem N := fun N ↦ tsum_nonneg fun k ↦ by
      dsimp only [maj]; have := sheChaosBase_pos T; positivity
    have hrem_tend : Tendsto rem atTop (𝓝 0) := by
      have heq : rem = fun N ↦ (∑' n, maj n) - ∑ n ∈ Finset.range N, maj n := funext fun N ↦ by
        have h1 := hmaj_summ.sum_add_tsum_nat_add N
        dsimp only [rem]; linarith
      rw [heq]
      simpa only [sub_self] using
        (tendsto_const_nhds (x := ∑' n, maj n)).sub hmaj_summ.hasSum.tendsto_sum_nat
    have htail_l2 : ∀ (N : ℕ) (z : Icc (0 : ℝ) T × UnitAddTorus (Fin 1)),
        ∫ om, (mildTorusSheSol hW hT hw₀ om z - ∑ n ∈ Finset.range N, wC n om z) ^ 2 ∂μ ≤
          (rem N) ^ 2 := fun N z ↦ by
      have hsumm_z := summable_sheChaosTerm hW hw₀ hT.le z.1.2.1 z.1.2.2 z.2
      let tailLp : Lp ℝ 2 μ :=
        ∑' k : ℕ, sheChaosTerm hW hw₀ hT.le z.1.2.1 z.1.2.2 z.2 (k + N)
      have hae_diff : (fun om ↦ mildTorusSheSol hW hT hw₀ om z -
            ∑ n ∈ Finset.range N, wC n om z) =ᵐ[μ] (tailLp : Ω → ℝ) := by
        have hsplit := hsumm_z.sum_add_tsum_nat_add N
        have heq_sub : (∑' n, sheChaosTerm hW hw₀ hT.le z.1.2.1 z.1.2.2 z.2 n) -
            (∑ n ∈ Finset.range N, sheChaosTerm hW hw₀ hT.le z.1.2.1 z.1.2.2 z.2 n) = tailLp := by
          dsimp only [tailLp]; rw [← hsplit, add_sub_cancel_left]
        filter_upwards [mildTorusSheSol_ae_eq_tsum hW hT hw₀ z,
          ae_all_iff.mpr (fun n ↦ hwC_ae n z),
          Lp.coeFn_finsetSum (Finset.range N)
            (fun n ↦ sheChaosTerm hW hw₀ hT.le z.1.2.1 z.1.2.2 z.2 n),
          Lp.coeFn_sub (∑' n, sheChaosTerm hW hw₀ hT.le z.1.2.1 z.1.2.2 z.2 n)
            (∑ n ∈ Finset.range N, sheChaosTerm hW hw₀ hT.le z.1.2.1 z.1.2.2 z.2 n)]
          with om h1 h2 h3 h4
        rw [h1, ← heq_sub, h4, Pi.sub_apply, h3, Finset.sum_apply]
        congr 1; exact Finset.sum_congr rfl fun n _ ↦ h2 n
      have hsq : ∫ om, (mildTorusSheSol hW hT hw₀ om z - ∑ n ∈ Finset.range N, wC n om z) ^ 2 ∂μ =
          ‖tailLp‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, L2.inner_def]
        exact integral_congr_ae (hae_diff.mono fun om hom ↦ by simp [hom, sq])
      rw [hsq]
      have hbd_k : ∀ k : ℕ, ‖sheChaosTerm hW hw₀ hT.le z.1.2.1 z.1.2.2 z.2 (k + N)‖ ≤
          maj (k + N) := fun k ↦ by
        refine (norm_sheChaosTerm_le hW hw₀ hM_nn hM hT.le z.1.2.1 z.1.2.2 z.2 (k + N)).trans ?_
        dsimp only [maj]; rw [mul_div_assoc]
        refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right ?_ (by positivity)) hM_nn
        exact Real.rpow_le_rpow (mul_nonneg (sheChaosBase_pos T).le (Real.sqrt_nonneg _))
          (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt z.1.2.2) (sheChaosBase_pos T).le)
          (by positivity)
      have hsumm_k : Summable fun k : ℕ ↦
          ‖sheChaosTerm hW hw₀ hT.le z.1.2.1 z.1.2.2 z.2 (k + N)‖ :=
        Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hbd_k
          ((summable_nat_add_iff N).mpr hmaj_summ)
      have hnorm_tail : ‖tailLp‖ ≤ rem N :=
        (norm_tsum_le_tsum_norm hsumm_k).trans
          (Summable.tsum_le_tsum hbd_k hsumm_k ((summable_nat_add_iff N).mpr hmaj_summ))
      exact pow_le_pow_left₀ (norm_nonneg _) hnorm_tail 2
    have hK_int : Integrable (fun u : ℝ × UnitAddTorus (Fin 1) ↦
        (if 0 < u.1 ∧ u.1 ≤ t.1 then torusHeatKernel1D (t.1 - u.1) (x - u.2) else 0) ^ 2)
        (torusSpaceTimeMeasure 1) :=
      (memLp_torusHeatKernel1D_Ioc ht0 t.2.2 x).integrable_sq
    have hdiff_norm_sq : ∀ N : ℕ, ‖JH_lp - JS_lp N‖ ^ 2 ≤
        (rem N) ^ 2 * ∫ u, (if 0 < u.1 ∧ u.1 ≤ t.1 then
          torusHeatKernel1D (t.1 - u.1) (x - u.2) else 0) ^ 2 ∂torusSpaceTimeMeasure 1 := fun N ↦ by
      have hsub_pred := isTorusPredictableWalshIntegrand_sub hH_pred (hS_pred N)
      have hisom := hJ.isometry _ hsub_pred
      have hnorm_eq : ‖JH_lp - JS_lp N‖ ^ 2 =
          ∫ p, ((torusSheMildIntegrand 1 (mildTorusSheSol hW hT hw₀) t x - S N) p.1 p.2) ^ 2
            ∂((torusSpaceTimeMeasure 1).prod μ) := by
        rw [← hisom.2.2, ← real_inner_self_eq_norm_sq, L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_sub JH_lp (JS_lp N),
          (hJ.isometry _ hH_pred).1.coeFn_toLp, hJS_ae N,
          walsh_map_sub hJ hH_pred (hS_pred N)] with om h1 h2 h3 h4
        rw [h1, Pi.sub_apply, h2, ← h3]
        have h4' : J (torusSheMildIntegrand 1 (mildTorusSheSol hW hT hw₀) t x - S N) om =
            J (torusSheMildIntegrand 1 (mildTorusSheSol hW hT hw₀) t x) om - J (S N) om := h4
        rw [h4']; simp [sq]
      rw [hnorm_eq]
      have hprod_eq : ∫ p, ((torusSheMildIntegrand 1 (mildTorusSheSol hW hT hw₀) t x - S N)
            p.1 p.2) ^ 2 ∂((torusSpaceTimeMeasure 1).prod μ) =
          ∫ u, (∫ om, ((torusSheMildIntegrand 1 (mildTorusSheSol hW hT hw₀) t x - S N) u om) ^ 2
            ∂μ) ∂torusSpaceTimeMeasure 1 :=
        integral_prod (fun p ↦ (Function.uncurry
          (torusSheMildIntegrand 1 (mildTorusSheSol hW hT hw₀) t x - S N) p) ^ 2)
          hsub_pred.choose.integrable_sq
      rw [hprod_eq, ← integral_const_mul]
      refine integral_mono_of_nonneg (.of_forall fun u ↦ integral_nonneg fun _ ↦ sq_nonneg _)
        (hK_int.const_mul _) (.of_forall fun u ↦ ?_)
      by_cases hu : 0 < u.1 ∧ u.1 ≤ t.1
      · have heq_u : (fun om ↦ ((torusSheMildIntegrand 1 (mildTorusSheSol hW hT hw₀) t x - S N)
            u om) ^ 2) = fun om ↦ torusHeatKernel1D (t.1 - u.1) (x - u.2) ^ 2 *
            (mildTorusSheSol hW hT hw₀ om (⟨u.1, ⟨hu.1.le, hu.2.trans t.2.2⟩⟩, u.2) -
              ∑ n ∈ Finset.range N, wC n om (⟨u.1, ⟨hu.1.le, hu.2.trans t.2.2⟩⟩, u.2)) ^ 2 :=
          funext fun om ↦ by
            simp only [Pi.sub_apply, S, torusSheMildIntegrand_eq_ite, hu, and_self, ↓reduceDIte,
              one_mul, ← Finset.mul_sum, ← mul_sub, mul_pow]
        dsimp only
        rw [heq_u, integral_const_mul]; simp only [hu, and_self, ↓reduceIte]
        rw [mul_comm ((rem N) ^ 2)]
        exact mul_le_mul_of_nonneg_left (htail_l2 N _) (sq_nonneg _)
      · have h0 : (fun om ↦ ((torusSheMildIntegrand 1 (mildTorusSheSol hW hT hw₀) t x - S N)
            u om) ^ 2) = fun _ ↦ 0 := funext fun om ↦ by
          simp [S, torusSheMildIntegrand_eq_ite, hu]
        dsimp only; rw [h0, integral_zero]; simp [hu]
    have hJS_tend_JH : Tendsto JS_lp atTop (𝓝 JH_lp) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      have hsq_tend : Tendsto (fun N ↦ ‖JH_lp - JS_lp N‖ ^ 2) atTop (𝓝 0) :=
        squeeze_zero (fun _ ↦ sq_nonneg _) hdiff_norm_sq
          (by simpa only [zero_pow two_ne_zero, zero_mul] using (hrem_tend.pow 2).mul_const _)
      simpa only [Real.sqrt_zero] using ((Real.continuous_sqrt.tendsto 0).comp hsq_tend).congr
        fun N ↦ by dsimp only [Function.comp_apply]; rw [Real.sqrt_sq (norm_nonneg _), norm_sub_rev]
    have hJH_eq : JH_lp = sheStochLp hW hw₀ hT.le t.2.1 t.2.2 x :=
      tendsto_nhds_unique hJS_tend_JH
        (((summable_sheChaosTerm hW hw₀ hT.le t.2.1 t.2.2 x).comp_injective
          Nat.succ_injective).hasSum.tendsto_sum_nat)
    filter_upwards [(exists_mildTorusSheStoch hW hT hw₀).choose_spec.1 (t, x),
      (hJ.isometry _ hH_pred).1.coeFn_toLp] with om hv hJlp
    change torusHeatFlow1D w₀ t.1 x + (exists_mildTorusSheStoch hW hT hw₀).choose om (t, x) = _
    rw [hv, ← hJH_eq, hJlp]

/-- **Uniqueness of the mild Itô–Walsh multiplicative SHE solution**: any two solutions on the
same filtration `(μ, ℱ, T, W)` agree almost surely as continuous space-time fields. -/
public theorem isMildTorusMultiplicativeSheFor_unique
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
    {ℱ : Filtration ℝ mΩ} {T : ℝ} (hT : 0 < T)
    {W : (ℝ × UnitAddTorus (Fin 1) → ℝ) → Ω → ℝ}
    {J J' : (ℝ × UnitAddTorus (Fin 1) → Ω → ℝ) → Ω → ℝ}
    (hJ : IsTorusWalshIntegralFor μ ℱ T W J) (hJ' : IsTorusWalshIntegralFor μ ℱ T W J')
    {w₀ : UnitAddTorus (Fin 1) → ℝ}
    {w w' : Ω → C(Icc (0 : ℝ) T × UnitAddTorus (Fin 1), ℝ)}
    (hw : IsMildTorusMultiplicativeSheFor μ ℱ T 1 J w₀ w)
    (hw' : IsMildTorusMultiplicativeSheFor μ ℱ T 1 J' w₀ w') :
    w' =ᵐ[μ] w := by
  have : IsProbabilityMeasure μ := hJ.whiteNoise.isProbabilityMeasure
  obtain ⟨M, hM_nn, hM⟩ := hw.2.1
  obtain ⟨M', hM'_nn, hM'⟩ := hw'.2.1
  let B : ℝ := 2 * M' + 2 * M
  have hB_nn : 0 ≤ B := by positivity
  -- Picard induction: `∫ (w'(t, x) - w(t, x))^2 ≤ B * (sheChaosBase T * √t)^k / √(k!)`
  have hpicard : ∀ (k : ℕ) (t : Icc (0 : ℝ) T) (x : UnitAddTorus (Fin 1)),
      ∫ om, (w' om (t, x) - w om (t, x)) ^ 2 ∂μ ≤
        B * (sheChaosBase T * Real.sqrt t.1) ^ k / Real.sqrt (k.factorial : ℝ) := by
    intro k
    induction k with
    | zero =>
      intro t x
      simp only [pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, Real.sqrt_one, div_one]
      have hsq_le : ∀ om, (w' om (t, x) - w om (t, x)) ^ 2 ≤
          2 * (w' om (t, x)) ^ 2 + 2 * (w om (t, x)) ^ 2 := fun om ↦ by
        nlinarith [sq_nonneg (w' om (t, x) + w om (t, x))]
      refine (integral_mono_of_nonneg (.of_forall fun _ ↦ sq_nonneg _)
        (((hM' (t, x)).1.integrable_sq.const_mul 2).add
          ((hM (t, x)).1.integrable_sq.const_mul 2)) (.of_forall hsq_le)).trans ?_
      change ∫ om, (2 * (w' om (t, x)) ^ 2 + 2 * (w om (t, x)) ^ 2) ∂μ ≤ B
      rw [integral_add ((hM' (t, x)).1.integrable_sq.const_mul 2)
        ((hM (t, x)).1.integrable_sq.const_mul 2), integral_const_mul, integral_const_mul]
      dsimp only [B]
      linarith [(hM' (t, x)).2, (hM (t, x)).2]
    | succ k ih =>
      intro t x
      rcases eq_or_lt_of_le t.2.1 with ht0 | ht_pos
      · have ht_eq : t = ⟨0, left_mem_Icc.mpr hT.le⟩ := Subtype.ext ht0.symm
        subst ht_eq
        have hzero : (fun om ↦ (w' om (⟨0, left_mem_Icc.mpr hT.le⟩, x) -
            w om (⟨0, left_mem_Icc.mpr hT.le⟩, x)) ^ 2) = fun _ ↦ 0 := funext fun om ↦ by
          rw [hw'.2.2.1 (left_mem_Icc.mpr hT.le) om x, hw.2.2.1 (left_mem_Icc.mpr hT.le) om x,
            sub_self, zero_pow two_ne_zero]
        rw [hzero, integral_zero]
        have := sheChaosBase_pos T; positivity
      · have hpred' := (hw'.2.2.2 t ht_pos x).1
        have hpred := (hw.2.2.2 t ht_pos x).1
        have hsub_pred := isTorusPredictableWalshIntegrand_sub hpred' hpred
        have hdiff_ae : (fun om ↦ w' om (t, x) - w om (t, x)) =ᵐ[μ]
            J (torusSheMildIntegrand 1 w' t x - torusSheMildIntegrand 1 w t x) := by
          filter_upwards [(hw'.2.2.2 t ht_pos x).2, (hw.2.2.2 t ht_pos x).2,
            walsh_ae_eq hJ' hJ hpred', walsh_map_sub hJ hpred' hpred] with om h1 h2 h3 h4
          have h4' : J (torusSheMildIntegrand 1 w' t x - torusSheMildIntegrand 1 w t x) om =
              J (torusSheMildIntegrand 1 w' t x) om - J (torusSheMildIntegrand 1 w t x) om := h4
          rw [h1, h2, h3, h4']; ring
        have hisom := (hJ.isometry _ hsub_pred).2.2
        have hlhs : ∫ om, (w' om (t, x) - w om (t, x)) ^ 2 ∂μ =
            ∫ u, (∫ om, ((torusSheMildIntegrand 1 w' t x -
              torusSheMildIntegrand 1 w t x) u om) ^ 2 ∂μ) ∂torusSpaceTimeMeasure 1 := by
          rw [integral_congr_ae (hdiff_ae.mono fun om hom ↦ by dsimp only at hom; rw [hom]), hisom]
          exact integral_prod (fun p ↦ (Function.uncurry
            (torusSheMildIntegrand 1 w' t x - torusSheMildIntegrand 1 w t x) p) ^ 2)
            hsub_pred.choose.integrable_sq
        rw [hlhs]
        let c_k : ℝ := B * sheChaosBase T ^ k / Real.sqrt (k.factorial : ℝ)
        have hck_nn : 0 ≤ c_k := by
          dsimp only [c_k]; have := sheChaosBase_pos T; positivity
        let g : ℝ × UnitAddTorus (Fin 1) → ℝ := fun u ↦
          if 0 < u.1 ∧ u.1 < t.1 then
            torusHeatKernel1D (t.1 - u.1) (x - u.2) ^ 2 * (c_k * u.1 ^ ((k : ℝ) / 2))
          else 0
        have hpt_le : (fun u ↦ ∫ om, ((torusSheMildIntegrand 1 w' t x -
              torusSheMildIntegrand 1 w t x) u om) ^ 2 ∂μ) ≤ᵐ[torusSpaceTimeMeasure 1] g := by
          filter_upwards [compl_mem_ae_iff.mpr (torusSpaceTimeMeasure_time_eq_zero t.1)] with u hu
          have hne_t : u.1 ≠ t.1 := hu
          by_cases hu_mem : 0 < u.1 ∧ u.1 < t.1
          · have hu' : 0 < u.1 ∧ u.1 ≤ t.1 := ⟨hu_mem.1, hu_mem.2.le⟩
            have heq_u : (fun om ↦ ((torusSheMildIntegrand 1 w' t x -
                torusSheMildIntegrand 1 w t x) u om) ^ 2) =
                fun om ↦ torusHeatKernel1D (t.1 - u.1) (x - u.2) ^ 2 *
                  (w' om (⟨u.1, ⟨hu_mem.1.le, hu'.2.trans t.2.2⟩⟩, u.2) -
                    w om (⟨u.1, ⟨hu_mem.1.le, hu'.2.trans t.2.2⟩⟩, u.2)) ^ 2 := funext fun om ↦ by
              simp only [Pi.sub_apply, torusSheMildIntegrand_eq_ite, hu', and_self, ↓reduceDIte,
                one_mul, ← mul_sub, mul_pow]
            rw [heq_u, integral_const_mul]
            simp only [g, hu_mem, and_self, ↓reduceIte]
            refine mul_le_mul_of_nonneg_left ((ih _ u.2).trans_eq ?_) (sq_nonneg _)
            dsimp only [c_k]
            rw [mul_pow, Real.sqrt_eq_rpow, ← Real.rpow_natCast (u.1 ^ (1 / 2 : ℝ)) k,
              ← Real.rpow_mul hu_mem.1.le]
            have hexp : (1 / 2 : ℝ) * (k : ℝ) = (k : ℝ) / 2 := by ring
            rw [hexp]; ring
          · have hnot : ¬ (0 < u.1 ∧ u.1 ≤ t.1) := fun h ↦
              hu_mem ⟨h.1, lt_of_le_of_ne h.2 hne_t⟩
            have h0 : (fun om ↦ ((torusSheMildIntegrand 1 w' t x -
                torusSheMildIntegrand 1 w t x) u om) ^ 2) = fun _ ↦ 0 := funext fun om ↦ by
              simp [torusSheMildIntegrand_eq_ite, hnot]
            rw [h0, integral_zero]
            simp [g, hu_mem]
        let h_s : ℝ → ℝ := fun s ↦
          if 0 < s ∧ s < t.1 then
            c_k * (Real.sqrt T + 1) * ((t.1 - s) ^ (-(1 / 2 : ℝ)) * s ^ ((k : ℝ) / 2))
          else 0
        have hind : h_s = (Ioo (0 : ℝ) t.1).indicator (fun s ↦
            c_k * (Real.sqrt T + 1) * ((t.1 - s) ^ (-(1 / 2 : ℝ)) * s ^ ((k : ℝ) / 2))) := by
          ext s; by_cases hs : 0 < s ∧ s < t.1 <;> simp [h_s, hs, Set.mem_Ioo]
        have hh_int : Integrable h_s volume := by
          rw [hind, integrable_indicator_iff measurableSet_Ioo]
          refine (((integrableOn_sub_rpow_neg_half t.1).const_mul (t.1 ^ ((k : ℝ) / 2))).mono'
            (((measurable_const.sub measurable_id).pow_const _).mul
              (measurable_id.pow_const _)).aestronglyMeasurable ?_).const_mul _
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
          dsimp only [Pi.mul_apply, Pi.sub_apply, id_eq]
          rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hs.2.le) _)
            (Real.rpow_nonneg hs.1.le _)), mul_comm]
          exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hs.1.le hs.2.le (by positivity))
            (Real.rpow_nonneg (sub_nonneg.mpr hs.2.le) _)
        have hg_nn : ∀ u, 0 ≤ g u := fun u ↦ by
          dsimp only [g]; split_ifs with hs
          · exact mul_nonneg (sq_nonneg _) (mul_nonneg hck_nn (Real.rpow_nonneg hs.1.le _))
          · exact le_rfl
        have hg_slice : ∀ s, ∫ y, g (s, y) ≤ h_s s := fun s ↦ by
          by_cases hs : 0 < s ∧ s < t.1
          · simp only [g, h_s, hs, and_self, ↓reduceIte]
            rw [integral_mul_const]
            have h2 := mul_le_mul_of_nonneg_right
              (integral_torusHeatKernel1D_shift_sq_le hs.1 hs.2 t.2.2 x)
              (mul_nonneg hck_nn (Real.rpow_nonneg hs.1.le ((k : ℝ) / 2)))
            linarith
          · rw [show (fun y : UnitAddTorus (Fin 1) ↦ g (s, y)) = fun _ ↦ 0 from
              funext fun y ↦ by simp [g, hs], integral_zero]; simp [h_s, hs]
        have hg_meas : Measurable g :=
          Measurable.ite ((measurableSet_lt measurable_const measurable_fst).inter
              (measurableSet_lt measurable_fst measurable_const))
            (((measurable_torusHeatKernel1D_joint.comp ((measurable_const.sub measurable_fst).prodMk
                (measurable_const.sub measurable_snd))).pow_const 2).mul
              (measurable_const.mul (measurable_fst.pow_const _))) measurable_const
        have hg_int : Integrable g (torusSpaceTimeMeasure 1) := by
          change Integrable g ((volume : Measure ℝ).prod (volume : Measure (UnitAddTorus (Fin 1))))
          rw [integrable_prod_iff hg_meas.aestronglyMeasurable]
          refine ⟨.of_forall fun s ↦ ?_, hh_int.mono'
            (hg_meas.norm.stronglyMeasurable.integral_prod_right.aestronglyMeasurable)
            (.of_forall fun s ↦ ?_)⟩
          · by_cases hs : 0 < s ∧ s < t.1
            · rw [show (fun y : UnitAddTorus (Fin 1) ↦ g (s, y)) = fun y ↦
                  torusHeatKernel1D (t.1 - s) (x - y) ^ 2 * (c_k * s ^ ((k : ℝ) / 2)) from
                funext fun y ↦ by simp [g, hs]]
              exact ((((continuous_torusHeatKernel1D (sub_pos.mpr hs.2)).comp
                (continuous_const.sub continuous_id)).pow 2).mul continuous_const)
                |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
            · rw [show (fun y : UnitAddTorus (Fin 1) ↦ g (s, y)) = fun _ ↦ 0 from
                funext fun y ↦ by simp [g, hs]]
              exact integrable_zero _ _ _
          · simp_rw [Real.norm_of_nonneg (hg_nn _)]
            rw [Real.norm_of_nonneg (integral_nonneg fun y ↦ hg_nn (s, y))]
            exact hg_slice s
        refine (integral_mono_of_nonneg (.of_forall fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
            hg_int hpt_le).trans ?_
        change ∫ u, g u ∂((volume : Measure ℝ).prod (volume : Measure (UnitAddTorus (Fin 1)))) ≤ _
        rw [integral_prod g hg_int]
        refine (integral_mono_of_nonneg (.of_forall fun s ↦ integral_nonneg fun y ↦ hg_nn (s, y))
            hh_int (.of_forall hg_slice)).trans ?_
        rw [hind, integral_indicator measurableSet_Ioo, integral_const_mul]
        have h4div : 4 / Real.sqrt ((k : ℝ) + 2) ≤ 4 / Real.sqrt ((k : ℝ) + 1) :=
          div_le_div_of_nonneg_left (by norm_num) (Real.sqrt_pos.mpr (by positivity))
            (Real.sqrt_le_sqrt (by linarith))
        refine (mul_le_mul_of_nonneg_left (a := c_k * (Real.sqrt T + 1))
          ((integral_rpow_neg_half_mul_pow_le k ht_pos.le).trans
            (mul_le_mul_of_nonneg_right h4div (Real.rpow_nonneg ht_pos.le _)))
          (mul_nonneg hck_nn (by positivity))).trans_eq ?_
        have hfact : Real.sqrt (((k + 1).factorial : ℕ) : ℝ) =
            Real.sqrt ((k : ℝ) + 1) * Real.sqrt (k.factorial : ℝ) := by
          rw [Nat.factorial_succ, Nat.cast_mul, Real.sqrt_mul (by positivity)]
          congr 2; push_cast; ring
        have hpow_t : t.1 ^ (((k : ℝ) + 1) / 2) = Real.sqrt t.1 ^ (k + 1) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (t.1 ^ (1 / 2 : ℝ)) (k + 1),
            ← Real.rpow_mul ht_pos.le]
          congr 1; push_cast; ring
        rw [hfact, hpow_t, mul_pow, pow_succ (sheChaosBase T) k]
        dsimp only [c_k]; rw [sheChaosBase_eq T]; ring
  have hpt_ae : ∀ z : Icc (0 : ℝ) T × UnitAddTorus (Fin 1),
      (fun om ↦ w' om z) =ᵐ[μ] fun om ↦ w om z := fun z ↦ by
    have hzero_int : ∫ om, (w' om z - w om z) ^ 2 ∂μ = 0 := by
      refine le_antisymm ?_ (integral_nonneg fun _ ↦ sq_nonneg _)
      have htend0 : Tendsto (fun k : ℕ ↦
          B * (sheChaosBase T * Real.sqrt z.1.1) ^ k / Real.sqrt (k.factorial : ℝ))
          atTop (𝓝 0) := by
        have hbase_nn : 0 ≤ sheChaosBase T * Real.sqrt z.1.1 := by
          have := sheChaosBase_pos T; positivity
        have hsq_tend : Tendsto (fun k : ℕ ↦
            ((sheChaosBase T * Real.sqrt z.1.1) ^ ((k : ℝ) / 2) /
              (k.factorial : ℝ) ^ (1 / 4 : ℝ)) ^ 2) atTop (𝓝 0) := by
          simpa only [zero_pow two_ne_zero] using
            (summable_rpow_half_div_rpow_factorial hbase_nn).tendsto_atTop_zero.pow 2
        have hmul := hsq_tend.const_mul B
        rw [mul_zero] at hmul
        refine hmul.congr fun k ↦ ?_
        have hexp1 : (k : ℝ) / 2 * ((2 : ℕ) : ℝ) = (k : ℝ) := by push_cast; ring
        have hexp2 : (1 / 4 : ℝ) * ((2 : ℕ) : ℝ) = (1 / 2 : ℝ) := by norm_num
        rw [div_pow, ← Real.rpow_natCast (_ ^ ((k : ℝ) / 2)) 2, ← Real.rpow_mul hbase_nn, hexp1,
          Real.rpow_natCast, ← Real.rpow_natCast ((k.factorial : ℝ) ^ (1 / 4 : ℝ)) 2,
          ← Real.rpow_mul (Nat.cast_nonneg _), hexp2, ← Real.sqrt_eq_rpow, mul_div_assoc]
      exact ge_of_tendsto htend0 (.of_forall fun k ↦ hpicard k z.1 z.2)
    have hae0 : (fun om ↦ (w' om z - w om z) ^ 2) =ᵐ[μ] 0 :=
      (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _)
        (((hM' z).1.sub (hM z).1).integrable_sq)).mp hzero_int
    filter_upwards [hae0] with om hom
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hom)
  -- Upgrade from a countable dense subset of `[0, T] × 𝕋¹` to a.e. equality of continuous maps
  obtain ⟨D, hD_count, hD_dense⟩ :=
    TopologicalSpace.exists_countable_dense (Icc (0 : ℝ) T × UnitAddTorus (Fin 1))
  filter_upwards [(ae_ball_iff hD_count).mpr fun z _ ↦ hpt_ae z] with om hom
  exact ContinuousMap.ext fun z ↦
    congrFun (Continuous.ext_on hD_dense (w' om).continuous (w om).continuous hom) z

/-- **Existence and uniqueness of the mild Itô–Walsh solution** to the 1D periodic multiplicative
SHE $\partial_t w = \partial_{xx} w + w \xi$ on $[0, T] \times \mathbb{T}^1$ for every continuous
initial datum $w_0 \in C(\mathbb{T}^1, \mathbb{R})$. -/
public theorem isUniqueMildTorusMultiplicativeSheSolution_mildTorusSheSol
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
    {W : (ℝ × UnitAddTorus (Fin 1) → ℝ) → Ω → ℝ} (hW : IsTorusSpaceTimeWhiteNoise 1 μ W)
    {T : ℝ} (hT : 0 < T) {w₀ : UnitAddTorus (Fin 1) → ℝ} (hw₀ : Continuous w₀) :
    IsUniqueMildTorusMultiplicativeSheSolution μ T W w₀ (mildTorusSheSol hW hT hw₀) := by
  obtain ⟨J, hJ⟩ := exists_isTorusWalshIntegralFor T hW
  have hmild := isMildTorusMultiplicativeSheFor_mildTorusSheSol hW hT hw₀ hJ
  exact ⟨whiteNoiseFiltration μ W hW, J, hJ, hmild,
    fun J' hJ' w' hw' ↦ isMildTorusMultiplicativeSheFor_unique hT hJ hJ' hmild hw'⟩

end MildEquationAndUniqueness

end ProbabilityTheory.KpzColeHopf
