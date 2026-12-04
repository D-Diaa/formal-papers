module

public import PaperLib.Analysis.StokesOseenExterior.BruhatOseenBounds
public import PaperLib.Analysis.StokesOseenExterior.BruhatWeakLimit

/-!
# Proof of the Schwartz--Bruhat Torus-Space Oseen Multiplier Representation

This module assembles the pure-proof under standard Lean axioms of
`TauCeti.PDE.bruhat_torus_oseen_multiplier_representation_proved`:

1. Given $f \in L^q(\mathbb{T}_{\mathcal{T}} \times \mathbb{R}^3; \mathbb{C}^3)$ ($q > 1$),
   construct a dyadic sequence of frequency-annular trigonometric polynomials $f_n \to f$ in
   $L^q(\mathbb{T}_{\mathcal{T}} \times \mathbb{R}^3)$ with $\|f_{n+1} - f_n\|_{L^q} \le 2^{-n}$.
2. Solve the modified time-periodic Oseen system exactly for each $f_n$ using the annular Fourier
   solver (`BruhatOseenSolver`, `BruhatOseenPDE`, `BruhatOseenBounds`), using the raw pressure
   `annularOseenPRaw` when $q < 3$ and the ball-mean-subtracted pressure `annularOseenPSubMean`
   when $q \ge 3$.
3. Apply the universal a priori constant $C_{\mathrm{CZ}}(q) > 0$ from
   `exists_annularOseen_apriori_const` to differences via `annularOseen_sub`, obtaining geometric
   convergence of $(u_n, W_n, D\mathfrak{p}_n, Du_n, D^2 u_n)$ in global $L^q$, ball-glued local
   $L^q$ convergence of $\mathfrak{p}_n \to \mathfrak{p}$, mixed Bochner--Lebesgue convergence
   when $q < 3$ and $q < 3 / 2$, and weak/distributional limit passage for all PDE and Sobolev
   identities.
-/

@[expose] public section

namespace TauCeti.PDE

open Filter MeasureTheory Metric Set PaperLib.Analysis.StokesOseenExterior
open scoped ENNReal FourierTransform NNReal SchwartzMap Topology

section BruhatLimitHelpers

private lemma memLp_gradCol_zero {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {p : ℝ≥0∞} {Du : α → Mat3C} (hDu : MemLp Du p μ) :
    MemLp (fun z ↦ gradCol (Du z) 0) p μ :=
  hDu.norm.mono' ((continuous_gradCol 0).comp_aestronglyMeasurable hDu.aestronglyMeasurable)
    (Eventually.of_forall fun z ↦ norm_gradCol_le (Du z) 0)

private lemma abs_lpNorm_sub_le {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    {μ : Measure α} {q : ℝ} (hq : 1 ≤ q) {a b : α → E}
    (ha : MemLp a (ENNReal.ofReal q) μ) (hb : MemLp b (ENNReal.ofReal q) μ) :
    |lpNorm a (ENNReal.ofReal q) μ - lpNorm b (ENNReal.ofReal q) μ| ≤
      lpNorm (a - b) (ENNReal.ofReal q) μ := by
  have hp1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal q := ENNReal.one_le_ofReal.mpr hq
  have hab := ha.sub hb
  have h1 : lpNorm a (ENNReal.ofReal q) μ ≤
      lpNorm (a - b) (ENNReal.ofReal q) μ + lpNorm b (ENNReal.ofReal q) μ := by
    have htri := ENNReal.toReal_mono
      (ENNReal.add_ne_top.mpr ⟨hab.eLpNorm_lt_top.ne, hb.eLpNorm_lt_top.ne⟩)
      (eLpNorm_add_le (f := a - b) (g := b) hp1)
    rw [show (a - b) + b = a by ext z; simp, ENNReal.toReal_add hab.eLpNorm_lt_top.ne
      hb.eLpNorm_lt_top.ne, toReal_eLpNorm, toReal_eLpNorm, toReal_eLpNorm] at htri
    exact htri
  have h2 : lpNorm b (ENNReal.ofReal q) μ ≤
      lpNorm (a - b) (ENNReal.ofReal q) μ + lpNorm a (ENNReal.ofReal q) μ := by
    have htri := ENNReal.toReal_mono
      (ENNReal.add_ne_top.mpr ⟨ha.eLpNorm_lt_top.ne, hab.eLpNorm_lt_top.ne⟩)
      (eLpNorm_sub_le (f := a) (g := a - b) hp1)
    rw [show a - (a - b) = b by ext z; simp, ENNReal.toReal_add ha.eLpNorm_lt_top.ne
      hab.eLpNorm_lt_top.ne, toReal_eLpNorm, toReal_eLpNorm, toReal_eLpNorm] at htri
    linarith
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma tendsto_lpNorm_gradCol_zero {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {q : ℝ} (hq : 1 ≤ q) {Du_seq : ℕ → α → Mat3C} {Du : α → Mat3C}
    (hDu_seq : ∀ n : ℕ, MemLp (Du_seq n) (ENNReal.ofReal q) μ)
    (hDu : MemLp Du (ENNReal.ofReal q) μ)
    (htend : Tendsto (fun n : ℕ ↦ lpNorm (Du_seq n - Du) (ENNReal.ofReal q) μ)
      atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦ lpNorm (fun z ↦ gradCol (Du_seq n z) 0) (ENNReal.ofReal q) μ)
      atTop (𝓝 (lpNorm (fun z ↦ gradCol (Du z) 0) (ENNReal.ofReal q) μ)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) htend
  have hsub_mem := (hDu_seq n).sub hDu
  let g_seq : α → Vec3C := fun z ↦ gradCol (Du_seq n z) 0
  let g_lim : α → Vec3C := fun z ↦ gradCol (Du z) 0
  have hdiff_le : lpNorm (g_seq - g_lim) (ENNReal.ofReal q) μ ≤
      lpNorm (Du_seq n - Du) (ENNReal.ofReal q) μ := by
    have heq : g_seq - g_lim = fun z ↦ gradCol ((Du_seq n - Du) z) 0 := by ext z j; rfl
    rw [heq, ← toReal_eLpNorm, ← toReal_eLpNorm]
    have hmono : eLpNorm (fun z ↦ gradCol ((Du_seq n - Du) z) 0) (ENNReal.ofReal q) μ ≤
        eLpNorm (Du_seq n - Du) (ENNReal.ofReal q) μ :=
      (eLpNorm_mono_real ((continuous_gradCol 0).comp_aestronglyMeasurable
        hsub_mem.aestronglyMeasurable) fun z ↦ norm_gradCol_le ((Du_seq n - Du) z) 0).trans_eq
        (eLpNorm_norm (hf := hsub_mem.aestronglyMeasurable))
    exact ENNReal.toReal_mono hsub_mem.eLpNorm_lt_top.ne hmono
  rw [Real.norm_eq_abs]
  exact (abs_lpNorm_sub_le hq (memLp_gradCol_zero (hDu_seq n)) (memLp_gradCol_zero hDu)).trans
    hdiff_le

private lemma memLp_torusSpace_ball_of_continuous (T : ℝ) [Fact (0 < T)] {q : ℝ}
    (R : ℝ) {g : AddCircle T × Euclid3 → ℂ} (hg : Continuous g) :
    MemLp g (ENNReal.ofReal q)
      ((torusSpaceMeasure T).restrict (Set.univ ×ˢ Metric.ball (0 : Euclid3) R)) := by
  set S : Set (AddCircle T × Euclid3) := Set.univ ×ˢ Metric.ball (0 : Euclid3) R
  have hS_meas : MeasurableSet S := MeasurableSet.univ.prod Metric.isOpen_ball.measurableSet
  have hK : IsCompact (Set.univ ×ˢ Metric.closedBall (0 : Euclid3) R :
      Set (AddCircle T × Euclid3)) :=
    isCompact_univ.prod (isCompact_closedBall (0 : Euclid3) R)
  obtain ⟨C₀, hC₀⟩ := hK.exists_bound_of_continuousOn hg.continuousOn
  set C : ℝ := max C₀ 0
  have hμS_fin : ((torusSpaceMeasure T).restrict S) Set.univ ≠ ⊤ := by
    rw [Measure.restrict_apply_univ, torusSpaceMeasure_prod, measure_univ, one_mul]
    exact (measure_ball_lt_top (x := (0 : Euclid3)) (r := R)).ne
  have hae : ∀ᵐ z ∂((torusSpaceMeasure T).restrict S), ‖g z‖ ≤ C := by
    refine (ae_restrict_mem hS_meas).mono fun z hz ↦ ?_
    refine (hC₀ z ⟨Set.mem_univ z.1, Metric.ball_subset_closedBall hz.2⟩).trans ?_
    exact le_max_left _ _
  change eLpNorm g (ENNReal.ofReal q) ((torusSpaceMeasure T).restrict S) < ⊤
  exact (eLpNorm_le_of_ae_bound hg.aestronglyMeasurable.restrict hae).trans_lt
    (ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (by positivity) hμS_fin)
      ENNReal.ofReal_lt_top)

private lemma exists_dyadic_annular_approx (T : ℝ) [Fact (0 < T)] {q : ℝ} (hq : 1 < q)
    {f : AddCircle T × Euclid3 → Vec3C}
    (hf : MemLp f (ENNReal.ofReal q) (torusSpaceMeasure T)) :
    ∃ (F : ℕ → Finset ℤ) (ψ : ℕ → ℤ → Fin 3 → 𝓢(Euclid3, ℂ)),
      (∀ n : ℕ, IsAnnularSymbol (ψ n)) ∧
      (∀ n : ℕ, ∀ k ∉ F n, ∀ j : Fin 3, ψ n k j = 0) ∧
      (∀ n : ℕ, lpNorm (annularOseenForcing T (F n) (ψ n) - f) (ENNReal.ofReal q)
        (torusSpaceMeasure T) < (1 / 2 : ℝ) ^ (n + 2)) ∧
      (∀ n : ℕ, lpNorm (annularOseenForcing T (F (n + 1)) (ψ (n + 1)) -
        annularOseenForcing T (F n) (ψ n)) (ENNReal.ofReal q) (torusSpaceMeasure T) ≤
        (1 / 2 : ℝ) ^ n) ∧
      Tendsto (fun n : ℕ ↦ lpNorm (annularOseenForcing T (F n) (ψ n) - f)
        (ENNReal.ofReal q) (torusSpaceMeasure T)) atTop (𝓝 0) ∧
      Tendsto (fun n : ℕ ↦ lpNorm (annularOseenForcing T (F n) (ψ n))
        (ENNReal.ofReal q) (torusSpaceMeasure T)) atTop
        (𝓝 (lpNorm f (ENNReal.ofReal q) (torusSpaceMeasure T))) := by
  have hp1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal q := ENNReal.one_le_ofReal.mpr hq.le
  have hex (n : ℕ) := exists_annular_torusTrigEval_lpNorm_sub_lt T hq hf
    (ε := (1 / 2 : ℝ) ^ (n + 2)) (by positivity)
  choose F ψ₀ hψ₀_supp hψ₀_zero hψ₀_err using hex
  let ψ : ℕ → ℤ → Fin 3 → 𝓢(Euclid3, ℂ) :=
    fun n k j ↦ if k ∈ F n then ψ₀ n k j else 0
  have hψ_ann (n : ℕ) : IsAnnularSymbol (ψ n) := by
    refine ⟨fun k j ↦ ?_, fun k j ↦ ?_⟩
    · by_cases hk : k ∈ F n
      · simpa [ψ, hk] using hψ₀_supp n k hk j
      · simp [ψ, hk, HasCompactSupport.zero]
    · by_cases hk : k ∈ F n
      · simpa [ψ, hk] using hψ₀_zero n k hk j
      · exact ⟨1, zero_lt_one, fun ξ _ ↦ by simp [ψ, hk]⟩
  have hψ_zero (n : ℕ) (k : ℤ) (hk : k ∉ F n) (j : Fin 3) : ψ n k j = 0 := by
    simp [ψ, hk]
  have hforcing_eq (n : ℕ) :
      annularOseenForcing T (F n) (ψ n) =
        fun p : AddCircle T × Euclid3 ↦ WithLp.toLp 2 fun j : Fin 3 ↦
          torusTrigEval T (F n) (fun k ↦ 𝓕⁻ (ψ₀ n k j)) p := by
    ext p j
    change torusTrigEval T (F n) (fun k ↦ 𝓕⁻ (ψ n k j)) p =
      torusTrigEval T (F n) (fun k ↦ 𝓕⁻ (ψ₀ n k j)) p
    rw [torusTrigEval_def, torusTrigEval_def]
    exact Finset.sum_congr rfl fun k hk ↦ by simp [ψ, hk]
  have hf_err (n : ℕ) : lpNorm (annularOseenForcing T (F n) (ψ n) - f) (ENNReal.ofReal q)
      (torusSpaceMeasure T) < (1 / 2 : ℝ) ^ (n + 2) := by
    rw [hforcing_eq n]
    exact hψ₀_err n
  have hf_diff (n : ℕ) :
      lpNorm (annularOseenForcing T (F (n + 1)) (ψ (n + 1)) -
        annularOseenForcing T (F n) (ψ n)) (ENNReal.ofReal q) (torusSpaceMeasure T) ≤
      (1 / 2 : ℝ) ^ n := by
    have heq : annularOseenForcing T (F (n + 1)) (ψ (n + 1)) -
        annularOseenForcing T (F n) (ψ n) =
        (annularOseenForcing T (F (n + 1)) (ψ (n + 1)) - f) -
          (annularOseenForcing T (F n) (ψ n) - f) := by ext z; simp
    have hm1 := (memLp_annularOseenForcing T hq.le (F (n + 1)) (ψ (n + 1))).sub hf
    have hm2 := (memLp_annularOseenForcing T hq.le (F n) (ψ n)).sub hf
    rw [heq]
    have htri := ENNReal.toReal_mono
      (ENNReal.add_ne_top.mpr ⟨hm1.eLpNorm_lt_top.ne, hm2.eLpNorm_lt_top.ne⟩)
      (eLpNorm_sub_le hp1)
    rw [ENNReal.toReal_add hm1.eLpNorm_lt_top.ne hm2.eLpNorm_lt_top.ne,
      toReal_eLpNorm, toReal_eLpNorm, toReal_eLpNorm] at htri
    have h1 := (hf_err (n + 1)).le
    have h2 := (hf_err n).le
    have hpow : (1 / 2 : ℝ) ^ (n + 1 + 2) + (1 / 2 : ℝ) ^ (n + 2) ≤ (1 / 2 : ℝ) ^ n := by
      have hnn : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ n := by positivity
      calc (1 / 2 : ℝ) ^ (n + 1 + 2) + (1 / 2 : ℝ) ^ (n + 2)
          = (3 / 8 : ℝ) * (1 / 2 : ℝ) ^ n := by rw [pow_add, pow_add]; ring
        _ ≤ 1 * (1 / 2 : ℝ) ^ n := mul_le_mul_of_nonneg_right (by norm_num) hnn
        _ = (1 / 2 : ℝ) ^ n := one_mul _
    linarith
  have hf_tend : Tendsto (fun n : ℕ ↦ lpNorm (annularOseenForcing T (F n) (ψ n) - f)
      (ENNReal.ofReal q) (torusSpaceMeasure T)) atTop (𝓝 0) := by
    have hpow0 : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n + 2)) atTop (𝓝 0) := by
      have h0 := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num)
      exact h0.comp (tendsto_add_atTop_nat 2)
    exact squeeze_zero (fun _ ↦ lpNorm_nonneg) (fun n ↦ (hf_err n).le) hpow0
  have hf_norm_tend : Tendsto (fun n : ℕ ↦ lpNorm (annularOseenForcing T (F n) (ψ n))
      (ENNReal.ofReal q) (torusSpaceMeasure T)) atTop
      (𝓝 (lpNorm f (ENNReal.ofReal q) (torusSpaceMeasure T))) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hf_tend
    rw [Real.norm_eq_abs]
    exact abs_lpNorm_sub_le hq.le (memLp_annularOseenForcing T hq.le (F n) (ψ n)) hf
  exact ⟨F, ψ, hψ_ann, hψ_zero, hf_err, hf_diff, hf_tend, hf_norm_tend⟩

end BruhatLimitHelpers

section BruhatRepresentationProof

private lemma slice_ball_of_global_slice {E : Type*} [NormedAddCommGroup E] {q : ℝ}
    {v_seq : ℕ → Euclid3 → E} {v : Euclid3 → E}
    (hv_s : ∀ n : ℕ, MemLp (v_seq n) (ENNReal.ofReal q) volume)
    (hv : MemLp v (ENNReal.ofReal q) volume)
    (hvt : Tendsto (fun n : ℕ ↦ lpNorm (v_seq n - v) (ENNReal.ofReal q) volume) atTop (𝓝 0))
    (m : ℕ) :
    (∀ n : ℕ, MemLp (v_seq n) (ENNReal.ofReal q)
      (volume.restrict (Metric.ball (0 : Euclid3) (m + 1 : ℝ)))) ∧
    MemLp v (ENNReal.ofReal q) (volume.restrict (Metric.ball (0 : Euclid3) (m + 1 : ℝ))) ∧
    Tendsto (fun n : ℕ ↦ lpNorm (fun x : Euclid3 ↦ v_seq n x - v x) (ENNReal.ofReal q)
      (volume.restrict (Metric.ball (0 : Euclid3) (m + 1 : ℝ)))) atTop (𝓝 0) := by
  refine ⟨fun n ↦ (hv_s n).restrict _, hv.restrict _, ?_⟩
  refine squeeze_zero (fun _ ↦ lpNorm_nonneg) (fun n ↦ ?_) hvt
  have hfin := ((hv_s n).sub hv).eLpNorm_lt_top.ne
  rw [← toReal_eLpNorm, ← toReal_eLpNorm]
  exact ENNReal.toReal_mono hfin (eLpNorm_mono_measure _ Measure.restrict_le_self)

/-- **Pure-proof under standard Lean axioms of the Schwartz--Bruhat Torus-Space Oseen Multiplier
Representation**. -/
theorem bruhat_torus_oseen_multiplier_representation_proved {q : ℝ} (hq : 1 < q) :
    ∃ C_CZ : ℝ, 0 < C_CZ ∧
      ∀ (T : ℝ) [Fact (0 < T)] (lam s B : ℝ),
        0 < lam → s ∉ latticeMultipleSet (2 * Real.pi / T) →
        HasAllOseenTorusMultipliers T lam s q B →
        ∀ f : AddCircle T × Euclid3 → Vec3C,
          MemLp f (ENNReal.ofReal q) (torusSpaceMeasure T) →
          ∃ (u Wt Dp : AddCircle T × Euclid3 → Vec3C) (Du : AddCircle T × Euclid3 → Mat3C)
            (D2u : AddCircle T × Euclid3 → Hess3C) (p : AddCircle T × Euclid3 → ℂ),
            IsDistributionalModifiedTimePeriodicOseen T lam s f u p ∧
            HasSpaceTimeSpatialHessVec T u Du D2u ∧ HasSpaceTimeSpatialGradScalar T p Dp ∧
            HasWeakShiftedTimeDerivVec T s u Wt ∧
            MemLp u (ENNReal.ofReal q) (torusSpaceMeasure T) ∧
            MemLp Wt (ENNReal.ofReal q) (torusSpaceMeasure T) ∧
            MemLp D2u (ENNReal.ofReal q) (torusSpaceMeasure T) ∧
            MemLp (fun z ↦ gradCol (Du z) 0) (ENNReal.ofReal q) (torusSpaceMeasure T) ∧
            MemLp Dp (ENNReal.ofReal q) (torusSpaceMeasure T) ∧
            (|s| * lpNorm u (ENNReal.ofReal q) (torusSpaceMeasure T) +
              lpNorm Wt (ENNReal.ofReal q) (torusSpaceMeasure T) +
              lpNorm D2u (ENNReal.ofReal q) (torusSpaceMeasure T) +
              lam * lpNorm (fun z ↦ gradCol (Du z) 0) (ENNReal.ofReal q) (torusSpaceMeasure T) +
              lpNorm Dp (ENNReal.ofReal q) (torusSpaceMeasure T) ≤
                C_CZ * B * lpNorm f (ENNReal.ofReal q) (torusSpaceMeasure T)) ∧
            (∀ᵐ t : AddCircle T ∂(@AddCircle.haarAddCircle T _),
              HasWeakSpatialHessVec Set.univ (fun x ↦ u (t, x)) (fun x ↦ Du (t, x))
                (fun x ↦ D2u (t, x)) ∧
              HasWeakGradScalarOn Set.univ (fun x ↦ p (t, x)) (fun x ↦ Dp (t, x)) ∧
              MemLp (fun x ↦ u (t, x)) (ENNReal.ofReal q) volume ∧
              MemLp (fun x ↦ D2u (t, x)) (ENNReal.ofReal q) volume ∧
              MemLp (fun x ↦ gradCol (Du (t, x)) 0) (ENNReal.ofReal q) volume) ∧
            (∀ R : ℝ, 0 < R →
              let μR := (torusSpaceMeasure T).restrict (Set.univ ×ˢ Metric.ball 0 R)
              MemLp u (ENNReal.ofReal q) μR ∧ MemLp Du (ENNReal.ofReal q) μR ∧
              MemLp p (ENNReal.ofReal q) μR) ∧
            (q < 3 → MemMixedTorusSpaceLp T q (3 * q / (3 - q)) Du ∧
              MemMixedTorusSpaceLp T q (3 * q / (3 - q)) p ∧
              mixedTorusSpaceLpNorm T q (3 * q / (3 - q)) Du +
                mixedTorusSpaceLpNorm T q (3 * q / (3 - q)) p ≤
                C_CZ * B * lpNorm f (ENNReal.ofReal q) (torusSpaceMeasure T)) ∧
            (q < 3 / 2 → MemMixedTorusSpaceLp T q (3 * q / (3 - 2 * q)) u ∧
              mixedTorusSpaceLpNorm T q (3 * q / (3 - 2 * q)) u ≤
                C_CZ * B * lpNorm f (ENNReal.ofReal q) (torusSpaceMeasure T)) := by
  obtain ⟨C_CZ, hC_CZ_pos, hapriori⟩ := exists_annularOseen_apriori_const hq
  refine ⟨C_CZ, hC_CZ_pos, fun T _ lam s B hlam hs hmult f hf ↦ ?_⟩
  have hq0 : 0 < q := by linarith
  have hq1 : 1 ≤ q := hq.le
  have hp1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal q := ENNReal.one_le_ofReal.mpr hq1
  have hB_pos : 0 < B := by linarith [hmult.1]
  have hs_abs_pos : 0 < |s| := abs_pos.mpr (add_mul_ne_zero_of_notMem_lattice hs).1
  set μ := torusSpaceMeasure T
  obtain ⟨F, ψ, hψ, hψ_zero, _, hf_diff, hf_tend, hf_norm_tend⟩ :=
    exists_dyadic_annular_approx T hq hf
  let f_seq : ℕ → AddCircle T × Euclid3 → Vec3C :=
    fun n ↦ annularOseenForcing T (F n) (ψ n)
  let u_seq : ℕ → AddCircle T × Euclid3 → Vec3C :=
    fun n ↦ annularOseenU T lam s hs (F n) (hψ n)
  let Wt_seq : ℕ → AddCircle T × Euclid3 → Vec3C :=
    fun n ↦ annularOseenWt T lam s hs (F n) (hψ n)
  let Dp_seq : ℕ → AddCircle T × Euclid3 → Vec3C :=
    fun n ↦ annularOseenDp T (F n) (hψ n)
  let Du_seq : ℕ → AddCircle T × Euclid3 → Mat3C :=
    fun n ↦ annularOseenDu T lam s hs (F n) (hψ n)
  let D2u_seq : ℕ → AddCircle T × Euclid3 → Hess3C :=
    fun n ↦ annularOseenD2u T lam s hs (F n) (hψ n)
  have hf_mem (n : ℕ) : MemLp (f_seq n) (ENNReal.ofReal q) μ :=
    memLp_annularOseenForcing T hq1 (F n) (ψ n)
  have hu_mem_seq (n : ℕ) : MemLp (u_seq n) (ENNReal.ofReal q) μ :=
    memLp_annularOseenU T hq1 lam s hs (F n) (hψ n)
  have hWt_mem_seq (n : ℕ) : MemLp (Wt_seq n) (ENNReal.ofReal q) μ :=
    memLp_annularOseenWt T hq1 lam s hs (F n) (hψ n)
  have hDp_mem_seq (n : ℕ) : MemLp (Dp_seq n) (ENNReal.ofReal q) μ :=
    memLp_annularOseenDp T hq1 (F n) (hψ n)
  have hDu_mem_seq (n : ℕ) : MemLp (Du_seq n) (ENNReal.ofReal q) μ :=
    memLp_annularOseenDu T hq1 lam s hs (F n) (hψ n)
  have hD2u_mem_seq (n : ℕ) : MemLp (D2u_seq n) (ENNReal.ofReal q) μ :=
    memLp_annularOseenD2u T hq1 lam s hs (F n) (hψ n)
  have hsub_all (n : ℕ) :=
    annularOseen_sub T lam s hs (F (n + 1)) (F n) (hψ (n + 1)) (hψ n)
      (hψ_zero (n + 1)) (hψ_zero n)
  have hmax_diff (n : ℕ) :
      |s| * lpNorm (u_seq (n + 1) - u_seq n) (ENNReal.ofReal q) μ +
        lpNorm (Wt_seq (n + 1) - Wt_seq n) (ENNReal.ofReal q) μ +
        lpNorm (D2u_seq (n + 1) - D2u_seq n) (ENNReal.ofReal q) μ +
        lam * lpNorm (fun z ↦ gradCol ((Du_seq (n + 1) - Du_seq n) z) 0) (ENNReal.ofReal q) μ +
        lpNorm (Dp_seq (n + 1) - Dp_seq n) (ENNReal.ofReal q) μ ≤
      C_CZ * B * (1 / 2 : ℝ) ^ n := by
    have h1 := (hapriori T lam s B hlam hs hmult (F (n + 1) ∪ F n) ((hψ (n + 1)).sub (hψ n))).1
    have hsub := hsub_all n
    rw [hsub.1, hsub.2.1, hsub.2.2.1, hsub.2.2.2.1, hsub.2.2.2.2.1, hsub.2.2.2.2.2.1] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left (hf_diff n) (by positivity))
  have hnn_u (n : ℕ) :
      (0 : ℝ) ≤ |s| * lpNorm (u_seq (n + 1) - u_seq n) (ENNReal.ofReal q) μ :=
    mul_nonneg (abs_nonneg _) lpNorm_nonneg
  have hnn_wt (n : ℕ) :
      (0 : ℝ) ≤ lpNorm (Wt_seq (n + 1) - Wt_seq n) (ENNReal.ofReal q) μ := lpNorm_nonneg
  have hnn_d2 (n : ℕ) :
      (0 : ℝ) ≤ lpNorm (D2u_seq (n + 1) - D2u_seq n) (ENNReal.ofReal q) μ := lpNorm_nonneg
  have hnn_dr (n : ℕ) : (0 : ℝ) ≤ lam *
      lpNorm (fun z ↦ gradCol ((Du_seq (n + 1) - Du_seq n) z) 0) (ENNReal.ofReal q) μ :=
    mul_nonneg hlam.le lpNorm_nonneg
  have hnn_dp (n : ℕ) :
      (0 : ℝ) ≤ lpNorm (Dp_seq (n + 1) - Dp_seq n) (ENNReal.ofReal q) μ := lpNorm_nonneg
  have hu_diff (n : ℕ) :
      lpNorm (u_seq (n + 1) - u_seq n) (ENNReal.ofReal q) μ ≤
        (C_CZ * B / |s|) * (1 / 2 : ℝ) ^ n := by
    have hle : |s| * lpNorm (u_seq (n + 1) - u_seq n) (ENNReal.ofReal q) μ ≤
        C_CZ * B * (1 / 2 : ℝ) ^ n := by
      linarith [hmax_diff n, hnn_wt n, hnn_d2 n, hnn_dr n, hnn_dp n]
    rw [div_mul_eq_mul_div, le_div_iff₀ hs_abs_pos, mul_comm]
    exact hle
  have hWt_diff (n : ℕ) :
      lpNorm (Wt_seq (n + 1) - Wt_seq n) (ENNReal.ofReal q) μ ≤
        C_CZ * B * (1 / 2 : ℝ) ^ n := by
    linarith [hmax_diff n, hnn_u n, hnn_d2 n, hnn_dr n, hnn_dp n]
  have hD2u_diff (n : ℕ) :
      lpNorm (D2u_seq (n + 1) - D2u_seq n) (ENNReal.ofReal q) μ ≤
        C_CZ * B * (1 / 2 : ℝ) ^ n := by
    linarith [hmax_diff n, hnn_u n, hnn_wt n, hnn_dr n, hnn_dp n]
  have hDp_diff (n : ℕ) :
      lpNorm (Dp_seq (n + 1) - Dp_seq n) (ENNReal.ofReal q) μ ≤
        C_CZ * B * (1 / 2 : ℝ) ^ n := by
    linarith [hmax_diff n, hnn_u n, hnn_wt n, hnn_d2 n, hnn_dr n]
  have hDu_diff (n : ℕ) :
      lpNorm (Du_seq (n + 1) - Du_seq n) (ENNReal.ofReal q) μ ≤
        (27 * (C_CZ * B / |s| + C_CZ * B)) * (1 / 2 : ℝ) ^ n := by
    have h1 := annularOseen_du_lp_bound T hq lam s hs (F (n + 1) ∪ F n)
      ((hψ (n + 1)).sub (hψ n))
    have hsub := hsub_all n
    rw [hsub.2.1, hsub.2.2.2.2.1, hsub.2.2.2.2.2.1] at h1
    linarith [hu_diff n, hD2u_diff n]
  -- Global L^q limits for u, Wt, Dp, Du, D2u.
  obtain ⟨u, hu_mem, hu_err, hu_tend, hu_norm_tend⟩ :=
    exists_memLp_tendsto_of_geometric_diff hp1 (by norm_num) (by norm_num) hu_mem_seq hu_diff
  obtain ⟨Wt, hWt_mem, _, hWt_tend, hWt_norm_tend⟩ :=
    exists_memLp_tendsto_of_geometric_diff hp1 (by norm_num) (by norm_num) hWt_mem_seq hWt_diff
  obtain ⟨Dp, hDp_mem, hDp_err, _, hDp_norm_tend⟩ :=
    exists_memLp_tendsto_of_geometric_diff hp1 (by norm_num) (by norm_num) hDp_mem_seq hDp_diff
  obtain ⟨Du, hDu_mem, hDu_err, hDu_tend, _⟩ :=
    exists_memLp_tendsto_of_geometric_diff hp1 (by norm_num) (by norm_num) hDu_mem_seq hDu_diff
  obtain ⟨D2u, hD2u_mem, hD2u_err, _, hD2u_norm_tend⟩ :=
    exists_memLp_tendsto_of_geometric_diff hp1 (by norm_num) (by norm_num) hD2u_mem_seq hD2u_diff
  -- Unified pressure sequence: raw pressure for q < 3, ball-mean-subtracted for q ≥ 3.
  let p_seq : ℕ → AddCircle T × Euclid3 → ℂ :=
    if q < 3 then fun n ↦ annularOseenPRaw T (F n) (hψ n)
    else fun n ↦ annularOseenPSubMean T (F n) (hψ n)
  have hp_dist_seq (n : ℕ) :
      IsDistributionalModifiedTimePeriodicOseen T lam s (f_seq n) (u_seq n) (p_seq n) := by
    dsimp only [p_seq]
    split_ifs
    · exact isDistributionalModifiedTimePeriodicOseen_annularOseenPRaw T lam s hs (F n) (hψ n)
    · exact isDistributionalModifiedTimePeriodicOseen_annularOseenPSubMean T lam s hs (F n) (hψ n)
  have hp_grad_seq (n : ℕ) (t : AddCircle T) :
      HasWeakGradScalarOn Set.univ (fun x ↦ p_seq n (t, x)) (fun x ↦ Dp_seq n (t, x)) := by
    dsimp only [p_seq]
    split_ifs
    · exact slice_hasWeakGradScalarOn_annularOseenPRaw T (F n) (hψ n) t
    · exact slice_hasWeakGradScalarOn_annularOseenPSubMean T (F n) (hψ n) t
  have hp_mem_ball (m n : ℕ) : MemLp (p_seq n) (ENNReal.ofReal q)
      (μ.restrict (Set.univ ×ˢ Metric.ball (0 : Euclid3) (m + 1 : ℝ))) := by
    dsimp only [p_seq]
    split_ifs
    · exact (memLp_annularOseenPRaw T (F n) (hψ n)).restrict _
    · exact memLp_torusSpace_ball_of_continuous T (m + 1 : ℝ)
        (continuous_annularOseenPSubMean T (F n) (hψ n))
  have hp_diff_exists : ∃ M_p : ℕ → ℝ, (∀ m : ℕ, 0 ≤ M_p m) ∧
      ∀ m n : ℕ, lpNorm (p_seq (n + 1) - p_seq n) (ENNReal.ofReal q)
        (μ.restrict (Set.univ ×ˢ Metric.ball (0 : Euclid3) (m + 1 : ℝ))) ≤
        M_p m * (1 / 2 : ℝ) ^ n := by
    by_cases hq3 : q < 3
    · have hex_m (m : ℕ) := annularOseen_ball_pRaw_bound (R := (m + 1 : ℝ)) hq hq3
      choose C_B hCB_pos hCB using hex_m
      refine ⟨fun m ↦ C_B m * (C_CZ * B),
        fun m ↦ mul_nonneg (hCB_pos m).le (by positivity), fun m n ↦ ?_⟩
      have hpeq : p_seq (n + 1) - p_seq n =
          annularOseenPRaw T (F (n + 1) ∪ F n) ((hψ (n + 1)).sub (hψ n)) := by
        simp only [p_seq, hq3, ↓reduceIte]
        exact (hsub_all n).2.2.2.2.2.2.1.symm
      rw [hpeq]
      have hstep := hCB m T (F (n + 1) ∪ F n) ((hψ (n + 1)).sub (hψ n))
      rw [(hsub_all n).2.2.2.1] at hstep
      exact hstep.trans (by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (hDp_diff n) (hCB_pos m).le)
    · have hex_m (m : ℕ) :=
        annularOseen_ball_pSubMean_bound (R := (m + 1 : ℝ)) hq (by positivity)
      choose C_B hCB_pos hCB using hex_m
      refine ⟨fun m ↦ C_B m * (C_CZ * B),
        fun m ↦ mul_nonneg (hCB_pos m).le (by positivity), fun m n ↦ ?_⟩
      have hpeq : p_seq (n + 1) - p_seq n =
          annularOseenPSubMean T (F (n + 1) ∪ F n) ((hψ (n + 1)).sub (hψ n)) := by
        simp only [p_seq, hq3, ↓reduceIte]
        exact (hsub_all n).2.2.2.2.2.2.2.symm
      rw [hpeq]
      have hstep := hCB m T (F (n + 1) ∪ F n) ((hψ (n + 1)).sub (hψ n))
      rw [(hsub_all n).2.2.2.1] at hstep
      exact hstep.trans (by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (hDp_diff n) (hCB_pos m).le)
  obtain ⟨M_p, _, hp_diff_ball⟩ := hp_diff_exists
  obtain ⟨p, hp_meas, hp_loc, hp_ball, hp_slice⟩ :=
    exists_ball_glued_limit_of_geometric_diff (μ := @AddCircle.haarAddCircle T _)
      (ν := (volume : Measure Euclid3)) (0 : Euclid3) hq1 (by norm_num) (by norm_num)
      hp_mem_ball hp_diff_ball
  -- Slicewise a.e. L^q convergence for u, Du, D2u, Dp.
  have hu_slice := ae_tendsto_slice_lpNorm_of_geometric_err (μ := @AddCircle.haarAddCircle T _)
    (ν := (volume : Measure Euclid3)) hq0 (by norm_num) (by norm_num) hu_mem_seq hu_mem hu_err
  have hDu_slice := ae_tendsto_slice_lpNorm_of_geometric_err (μ := @AddCircle.haarAddCircle T _)
    (ν := (volume : Measure Euclid3)) hq0 (by norm_num) (by norm_num) hDu_mem_seq hDu_mem hDu_err
  have hD2u_slice := ae_tendsto_slice_lpNorm_of_geometric_err (μ := @AddCircle.haarAddCircle T _)
    (ν := (volume : Measure Euclid3)) hq0 (by norm_num) (by norm_num) hD2u_mem_seq hD2u_mem hD2u_err
  have hDp_slice := ae_tendsto_slice_lpNorm_of_geometric_err (μ := @AddCircle.haarAddCircle T _)
    (ν := (volume : Measure Euclid3)) hq0 (by norm_num) (by norm_num) hDp_mem_seq hDp_mem hDp_err
  have hslice_all : ∀ᵐ t : AddCircle T ∂(@AddCircle.haarAddCircle T _),
      HasWeakSpatialHessVec Set.univ (fun x ↦ u (t, x)) (fun x ↦ Du (t, x))
        (fun x ↦ D2u (t, x)) ∧
      HasWeakGradScalarOn Set.univ (fun x ↦ p (t, x)) (fun x ↦ Dp (t, x)) ∧
      MemLp (fun x ↦ u (t, x)) (ENNReal.ofReal q) volume ∧
      MemLp (fun x ↦ D2u (t, x)) (ENNReal.ofReal q) volume ∧
      MemLp (fun x ↦ gradCol (Du (t, x)) 0) (ENNReal.ofReal q) volume := by
    filter_upwards [hu_slice, hDu_slice, hD2u_slice, hDp_slice, hp_slice] with
      t hut hDut hD2ut hDpt hpt
    have hhess_t : HasWeakSpatialHessVec Set.univ (fun x ↦ u (t, x)) (fun x ↦ Du (t, x))
        (fun x ↦ D2u (t, x)) :=
      hasWeakSpatialHessVec_univ_of_tendsto_ball hq1
        (fun n ↦ slice_hasWeakSpatialHessVec_annularOseen T lam s hs (F n) (hψ n) t)
        (slice_ball_of_global_slice hut.1 hut.2.1 hut.2.2)
        (slice_ball_of_global_slice hDut.1 hDut.2.1 hDut.2.2)
        (slice_ball_of_global_slice hD2ut.1 hD2ut.2.1 hD2ut.2.2)
    have hgrad_t : HasWeakGradScalarOn Set.univ (fun x ↦ p (t, x)) (fun x ↦ Dp (t, x)) := by
      have hp_seq_ball (m : ℕ) (n : ℕ) :
          MemLp (fun x : Euclid3 ↦ p_seq n (t, x)) (ENNReal.ofReal q)
            (volume.restrict (Metric.ball (0 : Euclid3) (m + 1 : ℝ))) := by
        dsimp only [p_seq]
        split_ifs
        · exact (((sliceP T (F n) (hψ n) t).memLp (ENNReal.ofReal q) volume).ae_eq
            (Eventually.of_forall fun x ↦ sliceP_apply T (F n) (hψ n) t x)).restrict _
        · have hc : Continuous (fun x : Euclid3 ↦ annularOseenPSubMean T (F n) (hψ n) (t, x)) :=
            (continuous_annularOseenPSubMean T (F n) (hψ n)).comp
              (continuous_const.prodMk continuous_id)
          obtain ⟨C₀, hC₀⟩ := (isCompact_closedBall (0 : Euclid3) (m + 1 : ℝ))
            |>.exists_bound_of_continuousOn hc.continuousOn
          set C : ℝ := max C₀ 0
          have hfin : (volume.restrict (Metric.ball (0 : Euclid3) (m + 1 : ℝ))) Set.univ ≠
              ⊤ := by
            rw [Measure.restrict_apply_univ]
            exact (measure_ball_lt_top (x := (0 : Euclid3)) (r := (m + 1 : ℝ))).ne
          change eLpNorm (fun x : Euclid3 ↦ annularOseenPSubMean T (F n) (hψ n) (t, x))
            (ENNReal.ofReal q) (volume.restrict (Metric.ball (0 : Euclid3) (m + 1 : ℝ))) < ⊤
          have hae : ∀ᵐ x ∂(volume.restrict (Metric.ball (0 : Euclid3) (m + 1 : ℝ))),
              ‖annularOseenPSubMean T (F n) (hψ n) (t, x)‖ ≤ C := by
            refine (ae_restrict_mem Metric.isOpen_ball.measurableSet).mono fun x hx ↦ ?_
            exact (hC₀ x (Metric.ball_subset_closedBall hx)).trans (le_max_left _ _)
          exact (eLpNorm_le_of_ae_bound hc.aestronglyMeasurable.restrict hae).trans_lt
            (ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (by positivity) hfin)
              ENNReal.ofReal_lt_top)
      exact hasWeakGradScalarOn_univ_of_tendsto_ball hq1 (fun n ↦ hp_grad_seq n t)
        (fun m ↦ ⟨hp_seq_ball m, (hpt m).1, (hpt m).2⟩)
        (slice_ball_of_global_slice hDpt.1 hDpt.2.1 hDpt.2.2)
    exact ⟨hhess_t, hgrad_t, hut.2.1, hD2ut.2.1, memLp_gradCol_zero hDut.2.1⟩
  -- Space-time weak spatial derivatives from slicewise weak derivatives.
  have hst_hess : HasSpaceTimeSpatialHessVec T u Du D2u := by
    have hu_loc (j : Fin 3) := (memLp_piLp_coord hu_mem j).locallyIntegrable hp1
    have hDu_loc (j k : Fin 3) := (memLp_piLp_coord hDu_mem (j, k)).locallyIntegrable hp1
    have hD2u_loc (j k l : Fin 3) := (memLp_piLp_coord hD2u_mem (j, k, l)).locallyIntegrable hp1
    refine ⟨fun j k ↦ hasSpaceTimeSpatialWeakDeriv_of_slicewise T (unitMultiIndex k)
        (hu_loc j) (hDu_loc j k) (hslice_all.mono fun _ ht ↦ ht.1.1 j k),
      fun j k l ↦ ⟨hasSpaceTimeSpatialWeakDeriv_of_slicewise T
          (unitMultiIndex k + unitMultiIndex l) (hu_loc j) (hD2u_loc j k l)
          (hslice_all.mono fun _ ht ↦ (ht.1.2 j k l).1),
        hasSpaceTimeSpatialWeakDeriv_of_slicewise T (unitMultiIndex l)
          (hDu_loc j k) (hD2u_loc j k l) (hslice_all.mono fun _ ht ↦ (ht.1.2 j k l).2)⟩⟩
  have hst_grad : HasSpaceTimeSpatialGradScalar T p Dp := fun k ↦
    hasSpaceTimeSpatialWeakDeriv_of_slicewise T (unitMultiIndex k) hp_loc
      ((memLp_piLp_coord hDp_mem k).locallyIntegrable hp1)
      (hslice_all.mono fun _ ht ↦ ht.2.1 k)
  -- Space-time weak shifted time derivative and distributional modified Oseen PDE.
  have hst_time : HasWeakShiftedTimeDerivVec T s u Wt :=
    hasWeakShiftedTimeDerivVec_of_tendsto T s hq1
      (fun n ↦ hasWeakShiftedTimeDerivVec_annularOseen T lam s hs (F n) (hψ n))
      hu_mem_seq hu_mem hu_tend hWt_mem_seq hWt_mem hWt_tend
  have hst_dist : IsDistributionalModifiedTimePeriodicOseen T lam s f u p :=
    isDistributionalModifiedTimePeriodicOseen_of_tendsto T lam s hq1 hp_dist_seq
      hf_mem hf hf_tend hu_mem_seq hu_mem hu_tend hp_loc fun R hR ↦ by
        let m : ℕ := Nat.ceil R
        have hRle : R ≤ (m + 1 : ℝ) := by linarith [Nat.le_ceil R]
        have hμle : μ.restrict (Set.univ ×ˢ Metric.ball (0 : Euclid3) R) ≤
            μ.restrict (Set.univ ×ˢ Metric.ball (0 : Euclid3) (m + 1 : ℝ)) :=
          Measure.restrict_mono (Set.prod_mono_right (Metric.ball_subset_ball hRle)) le_rfl
        exact ⟨fun n ↦ (hp_mem_ball m n).mono_measure hμle,
          (hp_ball R hR).1, (hp_ball R hR).2⟩
  -- Maximal L^q estimate via norm convergence.
  have hgradCol_norm_tend := tendsto_lpNorm_gradCol_zero hq1 hDu_mem_seq hDu_mem hDu_tend
  have hmax_lim :
      |s| * lpNorm u (ENNReal.ofReal q) μ +
        lpNorm Wt (ENNReal.ofReal q) μ +
        lpNorm D2u (ENNReal.ofReal q) μ +
        lam * lpNorm (fun z ↦ gradCol (Du z) 0) (ENNReal.ofReal q) μ +
        lpNorm Dp (ENNReal.ofReal q) μ ≤
      C_CZ * B * lpNorm f (ENNReal.ofReal q) μ := by
    have hL_tend := ((((hu_norm_tend.const_mul |s|).add hWt_norm_tend).add hD2u_norm_tend).add
      (hgradCol_norm_tend.const_mul lam)).add hDp_norm_tend
    have hR_tend := hf_norm_tend.const_mul (C_CZ * B)
    exact le_of_tendsto_of_tendsto hL_tend hR_tend (Eventually.of_forall fun n ↦
      (hapriori T lam s B hlam hs hmult (F n) (hψ n)).1)
  -- Mixed Bochner--Sobolev bounds for q < 3 and q < 3 / 2.
  have hmix1 : q < 3 → MemMixedTorusSpaceLp T q (3 * q / (3 - q)) Du ∧
      MemMixedTorusSpaceLp T q (3 * q / (3 - q)) p ∧
      mixedTorusSpaceLpNorm T q (3 * q / (3 - q)) Du +
        mixedTorusSpaceLpNorm T q (3 * q / (3 - q)) p ≤
      C_CZ * B * lpNorm f (ENNReal.ofReal q) μ := by
    intro hq3
    have hqr : q ≤ 3 * q / (3 - q) := by rw [le_div_iff₀ (by linarith)]; nlinarith
    have hDu_mix_diff (n : ℕ) :
        mixedTorusSpaceLpNorm T q (3 * q / (3 - q)) (Du_seq (n + 1) - Du_seq n) ≤
          C_CZ * B * (1 / 2 : ℝ) ^ n := by
      have h1 := ((hapriori T lam s B hlam hs hmult (F (n + 1) ∪ F n)
        ((hψ (n + 1)).sub (hψ n))).2.1 hq3).2.2
      have hsub := hsub_all n
      rw [hsub.1, hsub.2.2.2.2.1] at h1
      have hnn : 0 ≤ mixedTorusSpaceLpNorm T q (3 * q / (3 - q))
          (annularOseenPRaw T (F (n + 1) ∪ F n) ((hψ (n + 1)).sub (hψ n))) := by
        rw [mixedTorusSpaceLpNorm_def]; exact lpNorm_nonneg
      have hle : mixedTorusSpaceLpNorm T q (3 * q / (3 - q)) (Du_seq (n + 1) - Du_seq n) ≤
          C_CZ * B * lpNorm (f_seq (n + 1) - f_seq n) (ENNReal.ofReal q) μ := by linarith
      exact hle.trans (mul_le_mul_of_nonneg_left (hf_diff n) (by positivity))
    have hp_mix_diff (n : ℕ) :
        mixedTorusSpaceLpNorm T q (3 * q / (3 - q)) (p_seq (n + 1) - p_seq n) ≤
          C_CZ * B * (1 / 2 : ℝ) ^ n := by
      have h1 := ((hapriori T lam s B hlam hs hmult (F (n + 1) ∪ F n)
        ((hψ (n + 1)).sub (hψ n))).2.1 hq3).2.2
      have hsub := hsub_all n
      have hpeq : p_seq (n + 1) - p_seq n =
          annularOseenPRaw T (F (n + 1) ∪ F n) ((hψ (n + 1)).sub (hψ n)) := by
        simp only [p_seq, hq3, ↓reduceIte]
        exact hsub.2.2.2.2.2.2.1.symm
      rw [hsub.1, ← hpeq] at h1
      have hnn : 0 ≤ mixedTorusSpaceLpNorm T q (3 * q / (3 - q))
          (annularOseenDu T lam s hs (F (n + 1) ∪ F n) ((hψ (n + 1)).sub (hψ n))) := by
        rw [mixedTorusSpaceLpNorm_def]; exact lpNorm_nonneg
      have hle : mixedTorusSpaceLpNorm T q (3 * q / (3 - q)) (p_seq (n + 1) - p_seq n) ≤
          C_CZ * B * lpNorm (f_seq (n + 1) - f_seq n) (ENNReal.ofReal q) μ := by linarith
      exact hle.trans (mul_le_mul_of_nonneg_left (hf_diff n) (by positivity))
    obtain ⟨hDu_mix_mem, _, hDu_mix_tend⟩ :=
      memMixedTorusSpaceLp_and_tendsto_of_geometric_diff T hq1 hqr (by norm_num) (by norm_num)
        (fun n ↦ ((hapriori T lam s B hlam hs hmult (F n) (hψ n)).2.1 hq3).1)
        hDu_mix_diff hDu_mem.aestronglyMeasurable
        (hDu_slice.mono fun t ht m ↦
          ⟨(slice_ball_of_global_slice ht.1 ht.2.1 ht.2.2 m).2.1,
            (slice_ball_of_global_slice ht.1 ht.2.1 ht.2.2 m).2.2⟩)
    obtain ⟨hp_mix_mem, _, hp_mix_tend⟩ :=
      memMixedTorusSpaceLp_and_tendsto_of_geometric_diff T hq1 hqr (by norm_num) (by norm_num)
        (fun n ↦ by
          simp only [p_seq, hq3, ↓reduceIte]
          exact ((hapriori T lam s B hlam hs hmult (F n) (hψ n)).2.1 hq3).2.1)
        hp_mix_diff hp_meas hp_slice
    refine ⟨hDu_mix_mem, hp_mix_mem, le_of_tendsto_of_tendsto (hDu_mix_tend.add hp_mix_tend)
      (hf_norm_tend.const_mul (C_CZ * B)) (Eventually.of_forall fun n ↦ ?_)⟩
    simp only [p_seq, hq3, ↓reduceIte]
    exact ((hapriori T lam s B hlam hs hmult (F n) (hψ n)).2.1 hq3).2.2
  have hmix2 : q < 3 / 2 → MemMixedTorusSpaceLp T q (3 * q / (3 - 2 * q)) u ∧
      mixedTorusSpaceLpNorm T q (3 * q / (3 - 2 * q)) u ≤
      C_CZ * B * lpNorm f (ENNReal.ofReal q) μ := by
    intro hq32
    have hqr : q ≤ 3 * q / (3 - 2 * q) := by rw [le_div_iff₀ (by linarith)]; nlinarith
    have hu_mix_diff (n : ℕ) :
        mixedTorusSpaceLpNorm T q (3 * q / (3 - 2 * q)) (u_seq (n + 1) - u_seq n) ≤
          C_CZ * B * (1 / 2 : ℝ) ^ n := by
      have h1 := ((hapriori T lam s B hlam hs hmult (F (n + 1) ∪ F n)
        ((hψ (n + 1)).sub (hψ n))).2.2 hq32).2
      have hsub := hsub_all n
      rw [hsub.1, hsub.2.1] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left (hf_diff n) (by positivity))
    obtain ⟨hu_mix_mem, _, hu_mix_tend⟩ :=
      memMixedTorusSpaceLp_and_tendsto_of_geometric_diff T hq1 hqr (by norm_num) (by norm_num)
        (fun n ↦ ((hapriori T lam s B hlam hs hmult (F n) (hψ n)).2.2 hq32).1)
        hu_mix_diff hu_mem.aestronglyMeasurable
        (hu_slice.mono fun t ht m ↦
          ⟨(slice_ball_of_global_slice ht.1 ht.2.1 ht.2.2 m).2.1,
            (slice_ball_of_global_slice ht.1 ht.2.1 ht.2.2 m).2.2⟩)
    exact ⟨hu_mix_mem, le_of_tendsto_of_tendsto hu_mix_tend (hf_norm_tend.const_mul (C_CZ * B))
      (Eventually.of_forall fun n ↦
        ((hapriori T lam s B hlam hs hmult (F n) (hψ n)).2.2 hq32).2)⟩
  exact ⟨u, Wt, Dp, Du, D2u, p, hst_dist, hst_hess, hst_grad, hst_time, hu_mem, hWt_mem, hD2u_mem,
    memLp_gradCol_zero hDu_mem, hDp_mem, hmax_lim, hslice_all,
    fun R hR ↦ ⟨hu_mem.restrict _, hDu_mem.restrict _, (hp_ball R hR).1⟩, hmix1, hmix2⟩

end BruhatRepresentationProof

end TauCeti.PDE
