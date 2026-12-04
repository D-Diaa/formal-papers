module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Topology.ContinuousMap.StoneWeierstrass
public import TauCeti.MeasureTheory.Measure.NNReal
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Tightness and Weak Continuity for Measure-Valued Paths

This module proves Dini tightness and continuity of single and double integrals along weakly
continuous finite-measure-valued paths on $\mathbb{R}^d$:

* `radialCutoff`: continuous radial cutoff supported in $B(0, R + 1)$ and equal to $1$ on
  $\overline{B(0, R)}$.
* `exists_forall_mem_Icc_lt_of_antitone_tendsto_zero`: Dini's theorem on compact $[0, t]$.
* `exists_radius_compl_closedBall_lt`: uniform tightness of a weakly continuous curve of finite
  Borel measures on $[0, t]$.
* `continuous_integral_time_dep`: joint continuity of $(u, v) \mapsto \int \psi(u, x)\,d\nu_v$.
* `continuous_double_integral_fixed`: continuity of $s \mapsto \iint G(x, y)\,d\nu_s\,d\nu_s$.
* `continuousOn_double_integral_time_dep`: continuity on $[0, a]$ of
  $s \mapsto \iint g(x, y)\,\varphi(s, x)\,\psi(s, y)\,d\nu_s\,d\nu_s$.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Metric TauCeti
open scoped NNReal ENNReal

namespace ProbabilityTheory

section TightnessAndContinuity

variable {d : ℕ}

/-- Continuous radial cutoff equal to $1$ on $\overline{B(0, R)}$ and $0$ outside $B(0, R + 1)$. -/
noncomputable def radialCutoff (R : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  max 0 (min 1 (R + 1 - ‖x‖))

/-- Continuity of `ProbabilityTheory.radialCutoff`. -/
lemma continuous_radialCutoff (R : ℝ) : Continuous (radialCutoff (d := d) R) :=
  continuous_const.max (continuous_const.min (continuous_const.sub continuous_norm))

/-- Nonnegativity of `ProbabilityTheory.radialCutoff`. -/
lemma radialCutoff_nonneg (R : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    0 ≤ radialCutoff R x := le_max_left _ _

/-- Upper bound `radialCutoff R x ≤ 1`. -/
lemma radialCutoff_le_one (R : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    radialCutoff R x ≤ 1 := max_le zero_le_one (min_le_left _ _)

/-- `radialCutoff R` equals `1` on the closed ball of radius `R`. -/
lemma radialCutoff_eq_one_of_norm_le {R : ℝ} {x : EuclideanSpace ℝ (Fin d)} (hx : ‖x‖ ≤ R) :
    radialCutoff R x = 1 := by
  have h1 : 1 ≤ R + 1 - ‖x‖ := by linarith
  simp [radialCutoff, min_eq_left h1]

/-- `radialCutoff R` vanishes outside the open ball of radius `R + 1`. -/
lemma radialCutoff_eq_zero_of_le_norm {R : ℝ} {x : EuclideanSpace ℝ (Fin d)} (hx : R + 1 ≤ ‖x‖) :
    radialCutoff R x = 0 := by
  have h0 : R + 1 - ‖x‖ ≤ 0 := by linarith
  exact max_eq_left ((min_le_right _ _).trans h0)

/-- Monotonicity of `radialCutoff R x` in the radius `R`. -/
lemma radialCutoff_mono {R₁ R₂ : ℝ} (hR : R₁ ≤ R₂) (x : EuclideanSpace ℝ (Fin d)) :
    radialCutoff R₁ x ≤ radialCutoff R₂ x :=
  max_le_max le_rfl (min_le_min le_rfl (by linarith))

/-- Dini's theorem on compact `Icc 0 t` for antitone sequences of continuous functions converging
pointwise to `0`. -/
theorem exists_forall_mem_Icc_lt_of_antitone_tendsto_zero (t : ℝ≥0)
    {h : ℕ → ℝ≥0 → ℝ} (hcont : ∀ n, Continuous (h n))
    (hanti : ∀ s ∈ Icc (0 : ℝ≥0) t, Antitone (fun n ↦ h n s))
    (hlim : ∀ s ∈ Icc (0 : ℝ≥0) t, Tendsto (fun n ↦ h n s) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ s ∈ Icc (0 : ℝ≥0) t, h N s < ε := by
  let U : ℕ → Set ℝ≥0 := fun n ↦ {s | h n s < ε}
  have hU_open : ∀ n, IsOpen (U n) := fun n ↦ isOpen_lt (hcont n) continuous_const
  have hcov : Icc (0 : ℝ≥0) t ⊆ ⋃ n, U n := by
    intro s hs
    rcases eventually_atTop.mp ((hlim s hs).eventually (gt_mem_nhds hε)) with ⟨n, hn⟩
    exact Set.mem_iUnion.mpr ⟨n, hn n le_rfl⟩
  obtain ⟨F, hF⟩ := isCompact_Icc.elim_finite_subcover U hU_open hcov
  refine ⟨F.sup id, fun s hs ↦ ?_⟩
  rcases Set.mem_iUnion₂.mp (hF hs) with ⟨n, hnF, hsn⟩
  exact lt_of_le_of_lt (hanti s hs (Finset.le_sup (f := id) hnF)) hsn

/-- Uniform tightness on `[0, t]` of a weakly continuous curve of finite Borel measures on
$\mathbb{R}^d$. -/
theorem exists_radius_compl_closedBall_lt
    {ν : ℝ≥0 → Measure (EuclideanSpace ℝ (Fin d))}
    (hfin : ∀ s, IsFiniteMeasure (ν s))
    (hcont : ∀ f : EuclideanSpace ℝ (Fin d) → ℝ, Continuous f → (∃ C, ∀ x, |f x| ≤ C) →
      Continuous (fun s ↦ ∫ x, f x ∂(ν s)))
    (t : ℝ≥0) {ε : ℝ} (hε : 0 < ε) :
    ∃ R : ℝ, 0 < R ∧ ∀ s ∈ Icc (0 : ℝ≥0) t,
      (ν s).real (closedBall (0 : EuclideanSpace ℝ (Fin d)) R)ᶜ < ε := by
  let h : ℕ → ℝ≥0 → ℝ := fun n s ↦
    ∫ x, (1 - radialCutoff (d := d) (n : ℝ) x) ∂(ν s)
  have hbound : ∀ (k : ℕ) (x : EuclideanSpace ℝ (Fin d)),
      |1 - radialCutoff (d := d) (k : ℝ) x| ≤ 1 := fun k x ↦ by
    rw [abs_of_nonneg (sub_nonneg.mpr (radialCutoff_le_one _ x))]
    linarith [radialCutoff_nonneg (k : ℝ) x]
  have hcont_h : ∀ n, Continuous (h n) := fun n ↦
    hcont _ (continuous_const.sub (continuous_radialCutoff _)) ⟨1, hbound n⟩
  have hanti_h : ∀ s ∈ Icc (0 : ℝ≥0) t, Antitone (fun n ↦ h n s) := by
    intro s _ m n hmn
    have : IsFiniteMeasure (ν s) := hfin s
    have hint : ∀ k : ℕ, Integrable (fun x ↦ 1 - radialCutoff (d := d) (k : ℝ) x) (ν s) := fun k ↦
      Integrable.of_bound
        (continuous_const.sub (continuous_radialCutoff _)).aestronglyMeasurable 1
        (Eventually.of_forall fun x ↦ by simpa [Real.norm_eq_abs] using hbound k x)
    exact integral_mono (hint n) (hint m) fun x ↦
      sub_le_sub_left (radialCutoff_mono (Nat.cast_le.mpr hmn) x) 1
  have hlim_h : ∀ s ∈ Icc (0 : ℝ≥0) t, Tendsto (fun n ↦ h n s) atTop (𝓝 0) := by
    intro s _
    have : IsFiniteMeasure (ν s) := hfin s
    have h0 : (0 : ℝ) = ∫ (_ : EuclideanSpace ℝ (Fin d)), (0 : ℝ) ∂(ν s) := by simp
    rw [h0]
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
      (fun n ↦ (continuous_const.sub (continuous_radialCutoff _)).aestronglyMeasurable)
      (integrable_const 1)
      (fun n ↦ Eventually.of_forall fun x ↦ by simpa [Real.norm_eq_abs] using hbound n x)
      (Eventually.of_forall fun x ↦ ?_)
    obtain ⟨N, hN⟩ := exists_nat_ge ‖x‖
    refine tendsto_atTop_of_eventually_const (i₀ := N) fun n hn ↦ ?_
    rw [radialCutoff_eq_one_of_norm_le (hN.trans (Nat.cast_le.mpr hn)), sub_self]
  obtain ⟨N, hN⟩ := exists_forall_mem_Icc_lt_of_antitone_tendsto_zero t hcont_h hanti_h hlim_h hε
  refine ⟨(N : ℝ) + 1, by positivity, fun s hs ↦ ?_⟩
  have : IsFiniteMeasure (ν s) := hfin s
  have hmeas : MeasurableSet (closedBall (0 : EuclideanSpace ℝ (Fin d)) ((N : ℝ) + 1))ᶜ :=
    isClosed_closedBall.measurableSet.compl
  have hind_int : Integrable
      ((closedBall (0 : EuclideanSpace ℝ (Fin d)) ((N : ℝ) + 1))ᶜ.indicator fun _ ↦ (1 : ℝ))
      (ν s) := (integrable_const (1 : ℝ)).indicator hmeas
  have hcut_int : Integrable (fun x ↦ 1 - radialCutoff (d := d) (N : ℝ) x) (ν s) :=
    Integrable.of_bound
      (continuous_const.sub (continuous_radialCutoff _)).aestronglyMeasurable 1
      (Eventually.of_forall fun x ↦ by simpa [Real.norm_eq_abs] using hbound N x)
  have hle : (ν s).real (closedBall (0 : EuclideanSpace ℝ (Fin d)) ((N : ℝ) + 1))ᶜ ≤ h N s := by
    calc (ν s).real (closedBall (0 : EuclideanSpace ℝ (Fin d)) ((N : ℝ) + 1))ᶜ
        = ∫ x, (closedBall (0 : EuclideanSpace ℝ (Fin d)) ((N : ℝ) + 1))ᶜ.indicator
            (fun _ ↦ (1 : ℝ)) x ∂(ν s) := by
          rw [integral_indicator hmeas, setIntegral_const, smul_eq_mul, mul_one]
      _ ≤ ∫ x, (1 - radialCutoff (d := d) (N : ℝ) x) ∂(ν s) := by
          refine integral_mono hind_int hcut_int fun x ↦ ?_
          by_cases hx : x ∈ (closedBall (0 : EuclideanSpace ℝ (Fin d)) ((N : ℝ) + 1))ᶜ
          · rw [Set.indicator_of_mem hx]
            have hnorm : (N : ℝ) + 1 ≤ ‖x‖ := by
              rw [Set.mem_compl_iff, mem_closedBall_zero_iff, not_le] at hx
              exact hx.le
            rw [radialCutoff_eq_zero_of_le_norm hnorm, sub_zero]
          · rw [Set.indicator_of_notMem hx]
            exact sub_nonneg.mpr (radialCutoff_le_one _ x)
  exact lt_of_le_of_lt hle (hN s hs)

private lemma prod_compl_prod_real_le {μ : Measure (EuclideanSpace ℝ (Fin d))}
    [IsFiniteMeasure μ] (B : Set (EuclideanSpace ℝ (Fin d))) {M : ℝ} (hM : μ.real Set.univ ≤ M) :
    (μ.prod μ).real (B ×ˢ B)ᶜ ≤ 2 * μ.real Bᶜ * M := by
  have hsub : (B ×ˢ B)ᶜ ⊆ (Bᶜ ×ˢ Set.univ) ∪ (Set.univ ×ˢ Bᶜ) := by
    intro ⟨x, y⟩ hxy
    simp only [Set.mem_compl_iff, Set.mem_prod, not_and_or] at hxy
    rcases hxy with hx | hy
    · exact Or.inl ⟨hx, trivial⟩
    · exact Or.inr ⟨trivial, hy⟩
  have h1 : (μ.prod μ) (B ×ˢ B)ᶜ ≤
      (μ.prod μ) (Bᶜ ×ˢ Set.univ) + (μ.prod μ) (Set.univ ×ˢ Bᶜ) :=
    (measure_mono hsub).trans (measure_union_le _ _)
  have h2 : (μ.prod μ).real (B ×ˢ B)ᶜ ≤
      (μ.prod μ).real (Bᶜ ×ˢ Set.univ) + (μ.prod μ).real (Set.univ ×ˢ Bᶜ) := by
    rw [measureReal_def, measureReal_def, measureReal_def,
      ← ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
    exact ENNReal.toReal_mono
      (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, measure_ne_top _ _⟩) h1
  have hprod : ∀ s t : Set (EuclideanSpace ℝ (Fin d)),
      (μ.prod μ).real (s ×ˢ t) = μ.real s * μ.real t := fun s t ↦ by
    rw [measureReal_def, Measure.prod_prod, ENNReal.toReal_mul, ← measureReal_def,
      ← measureReal_def]
  rw [hprod, hprod] at h2
  nlinarith [measureReal_nonneg (μ := μ) (s := Bᶜ)]

private lemma abs_integral_sub_lt_of_bound_on_set {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsFiniteMeasure μ] {f g : α → ℝ} {S : Set α}
    (hf : Integrable f μ) (hg : Integrable g μ) (hS : MeasurableSet S)
    {η K ε : ℝ} (hin : ∀ x ∈ S, |f x - g x| ≤ η) (hout : ∀ x, |f x - g x| ≤ K)
    (hsum : η * μ.real S + K * μ.real Sᶜ < ε) :
    |∫ x, f x ∂μ - ∫ x, g x ∂μ| < ε := by
  have hsub : Integrable (fun x ↦ f x - g x) μ := hf.sub hg
  have habs : Integrable (fun x ↦ |f x - g x|) μ := hsub.norm
  rw [← integral_sub hf hg, ← integral_add_compl hS hsub]
  have h_in : |∫ x in S, (f x - g x) ∂μ| ≤ η * μ.real S := by
    calc |∫ x in S, (f x - g x) ∂μ|
        ≤ ∫ x in S, |f x - g x| ∂μ := abs_integral_le_integral_abs
      _ ≤ ∫ _ in S, η ∂μ :=
          setIntegral_mono_on habs.integrableOn (integrable_const η).integrableOn hS hin
      _ = η * μ.real S := by rw [setIntegral_const, smul_eq_mul, mul_comm]
  have h_out : |∫ x in Sᶜ, (f x - g x) ∂μ| ≤ K * μ.real Sᶜ := by
    calc |∫ x in Sᶜ, (f x - g x) ∂μ|
        ≤ ∫ x in Sᶜ, |f x - g x| ∂μ := abs_integral_le_integral_abs
      _ ≤ ∫ _ in Sᶜ, K ∂μ :=
          setIntegral_mono_on habs.integrableOn (integrable_const K).integrableOn hS.compl
            (fun x _ ↦ hout x)
      _ = K * μ.real Sᶜ := by rw [setIntegral_const, smul_eq_mul, mul_comm]
  have htri := abs_add_le (∫ x in S, (f x - g x) ∂μ) (∫ x in Sᶜ, (f x - g x) ∂μ)
  linarith

/-- Joint continuity of `(u, v) ↦ ∫ ψ(u, x) d(ν v)` for bounded jointly continuous `ψ` and weakly
continuous `ν`. -/
theorem continuous_integral_time_dep
    {ν : ℝ≥0 → Measure (EuclideanSpace ℝ (Fin d))}
    (hfin : ∀ s, IsFiniteMeasure (ν s))
    (hcont : ∀ f : EuclideanSpace ℝ (Fin d) → ℝ, Continuous f → (∃ C, ∀ x, |f x| ≤ C) →
      Continuous (fun s ↦ ∫ x, f x ∂(ν s)))
    {ψ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hψ_cont : Continuous (Function.uncurry ψ))
    (hψ_bdd : ∃ C, ∀ r x, |ψ r x| ≤ C) :
    Continuous (fun p : ℝ≥0 × ℝ≥0 ↦ ∫ x, ψ (p.1 : ℝ) x ∂(ν p.2)) := by
  rcases hψ_bdd with ⟨C, hC⟩
  let C' : ℝ := max C 1
  have hC' : 0 < C' := lt_of_lt_of_le zero_lt_one (le_max_right C 1)
  have hC_le : ∀ r x, |ψ r x| ≤ C' := fun r x ↦ (hC r x).trans (le_max_left C 1)
  rw [continuous_iff_continuousAt]
  intro ⟨u₀, v₀⟩
  rw [Metric.continuousAt_iff]
  intro ε hε
  let T : ℝ≥0 := max u₀ v₀ + 1
  have hmass_cont : Continuous (fun s : ℝ≥0 ↦ (ν s).real Set.univ) := by
    simpa using hcont (fun _ ↦ (1 : ℝ)) continuous_const ⟨1, fun _ ↦ by simp⟩
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc (0 : ℝ≥0) T) hmass_cont.continuousOn
  let M : ℝ := max M₀ 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right M₀ 1)
  have hmass_le : ∀ s ∈ Icc (0 : ℝ≥0) T, (ν s).real Set.univ ≤ M := fun s hs ↦ by
    have h1 : |(ν s).real Set.univ| ≤ M₀ := by
      simpa [Real.norm_eq_abs] using hM₀ s hs
    exact (le_abs_self _).trans (h1.trans (le_max_left M₀ 1))
  obtain ⟨R, _, hR⟩ := exists_radius_compl_closedBall_lt hfin hcont T
    (ε := ε / (6 * C')) (by positivity)
  have hK : IsCompact ((Icc (0 : ℝ) (T : ℝ)) ×ˢ
      closedBall (0 : EuclideanSpace ℝ (Fin d)) R) :=
    isCompact_Icc.prod (isCompact_closedBall _ _)
  have hunif := hK.uniformContinuousOn_of_continuous hψ_cont.continuousOn
  rw [Metric.uniformContinuousOn_iff] at hunif
  obtain ⟨δ₁, hδ₁, hδ₁_spec⟩ := hunif (ε / (3 * M)) (by positivity)
  have hv_cont : ContinuousAt (fun v : ℝ≥0 ↦ ∫ x, ψ (u₀ : ℝ) x ∂(ν v)) v₀ :=
    (hcont (ψ (u₀ : ℝ)) (hψ_cont.comp (continuous_const.prodMk continuous_id))
      ⟨C', hC_le _⟩).continuousAt
  obtain ⟨δ₂, hδ₂, hδ₂_spec⟩ := Metric.continuousAt_iff.mp hv_cont (ε / 3) (by positivity)
  refine ⟨min (min δ₁ δ₂) 1, lt_min (lt_min hδ₁ hδ₂) zero_lt_one, fun ⟨u, v⟩ hdist ↦ ?_⟩
  have hdu : dist u u₀ < min (min δ₁ δ₂) 1 := lt_of_le_of_lt (le_max_left _ _) hdist
  have hdv : dist v v₀ < min (min δ₁ δ₂) 1 := lt_of_le_of_lt (le_max_right _ _) hdist
  have hdu1 : dist (u : ℝ) (u₀ : ℝ) < δ₁ :=
    lt_of_lt_of_le hdu ((min_le_left _ _).trans (min_le_left _ _))
  have hdv2 : dist v v₀ < δ₂ :=
    lt_of_lt_of_le hdv ((min_le_left _ _).trans (min_le_right _ _))
  have huT : u ∈ Icc (0 : ℝ≥0) T := by
    refine ⟨bot_le, ?_⟩
    have h1 : (u : ℝ) - (u₀ : ℝ) < 1 :=
      (le_abs_self _).trans_lt (by
        simpa [NNReal.dist_eq] using lt_of_lt_of_le hdu (min_le_right _ _))
    exact_mod_cast (show (u : ℝ) ≤ (T : ℝ) by
      have : (u₀ : ℝ) ≤ (max u₀ v₀ : ℝ≥0) := by exact_mod_cast le_max_left u₀ v₀
      simp only [T, NNReal.coe_add, NNReal.coe_one]; linarith)
  have hvT : v ∈ Icc (0 : ℝ≥0) T := by
    refine ⟨bot_le, ?_⟩
    have h1 : (v : ℝ) - (v₀ : ℝ) < 1 :=
      (le_abs_self _).trans_lt (by
        simpa [NNReal.dist_eq] using lt_of_lt_of_le hdv (min_le_right _ _))
    exact_mod_cast (show (v : ℝ) ≤ (T : ℝ) by
      have : (v₀ : ℝ) ≤ (max u₀ v₀ : ℝ≥0) := by exact_mod_cast le_max_right u₀ v₀
      simp only [T, NNReal.coe_add, NNReal.coe_one]; linarith)
  have hu₀T : (u₀ : ℝ) ∈ Icc (0 : ℝ) (T : ℝ) := ⟨u₀.coe_nonneg, by
    have : (u₀ : ℝ) ≤ (max u₀ v₀ : ℝ≥0) := by exact_mod_cast le_max_left u₀ v₀
    simp only [T, NNReal.coe_add, NNReal.coe_one]; linarith⟩
  have huT' : (u : ℝ) ∈ Icc (0 : ℝ) (T : ℝ) := ⟨u.coe_nonneg, by exact_mod_cast huT.2⟩
  have : IsFiniteMeasure (ν v) := hfin v
  have hint_u : Integrable (fun x ↦ ψ (u : ℝ) x) (ν v) :=
    Integrable.of_bound (hψ_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
      C' (Eventually.of_forall fun x ↦ by simpa [Real.norm_eq_abs] using hC_le _ x)
  have hint_u₀ : Integrable (fun x ↦ ψ (u₀ : ℝ) x) (ν v) :=
    Integrable.of_bound (hψ_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
      C' (Eventually.of_forall fun x ↦ by simpa [Real.norm_eq_abs] using hC_le _ x)
  let B : Set (EuclideanSpace ℝ (Fin d)) := closedBall 0 R
  have hB_meas : MeasurableSet B := isClosed_closedBall.measurableSet
  have hterm1 : |∫ x, ψ (u : ℝ) x ∂(ν v) - ∫ x, ψ (u₀ : ℝ) x ∂(ν v)| < 2 * ε / 3 := by
    refine abs_integral_sub_lt_of_bound_on_set hint_u hint_u₀ hB_meas
      (η := ε / (3 * M)) (K := 2 * C') (fun x hx ↦ ?_) (fun x ↦ ?_) ?_
    · have hd : dist ((u : ℝ), x) ((u₀ : ℝ), x) < δ₁ := by
        rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]; exact hdu1
      have hspec := hδ₁_spec ((u : ℝ), x) ⟨huT', hx⟩ ((u₀ : ℝ), x) ⟨hu₀T, hx⟩ hd
      rw [Real.dist_eq] at hspec; exact hspec.le
    · calc |ψ (u : ℝ) x - ψ (u₀ : ℝ) x| ≤ |ψ (u : ℝ) x| + |ψ (u₀ : ℝ) x| := abs_sub _ _
        _ ≤ C' + C' := add_le_add (hC_le _ x) (hC_le _ x)
        _ = 2 * C' := by ring
    · have h1 : (ε / (3 * M)) * (ν v).real B ≤ ε / 3 := by
        have hB : (ν v).real B ≤ M := (measureReal_mono (Set.subset_univ B)).trans (hmass_le v hvT)
        calc (ε / (3 * M)) * (ν v).real B ≤ (ε / (3 * M)) * M :=
              mul_le_mul_of_nonneg_left hB (by positivity)
          _ = ε / 3 := by field_simp
      have h2 : (2 * C') * (ν v).real Bᶜ < ε / 3 := by
        calc (2 * C') * (ν v).real Bᶜ < (2 * C') * (ε / (6 * C')) :=
              mul_lt_mul_of_pos_left (hR v hvT) (by positivity)
          _ = ε / 3 := by field_simp; ring
      linarith
  have hterm2 : |∫ x, ψ (u₀ : ℝ) x ∂(ν v) - ∫ x, ψ (u₀ : ℝ) x ∂(ν v₀)| < ε / 3 := by
    simpa [Real.dist_eq] using hδ₂_spec hdv2
  rw [Real.dist_eq]
  have hsplit := abs_add_le
    (∫ x, ψ (u : ℝ) x ∂(ν v) - ∫ x, ψ (u₀ : ℝ) x ∂(ν v))
    (∫ x, ψ (u₀ : ℝ) x ∂(ν v) - ∫ x, ψ (u₀ : ℝ) x ∂(ν v₀))
  have heq : (∫ x, ψ (u : ℝ) x ∂(ν v) - ∫ x, ψ (u₀ : ℝ) x ∂(ν v)) +
      (∫ x, ψ (u₀ : ℝ) x ∂(ν v) - ∫ x, ψ (u₀ : ℝ) x ∂(ν v₀)) =
      ∫ x, ψ (u : ℝ) x ∂(ν v) - ∫ x, ψ (u₀ : ℝ) x ∂(ν v₀) := by ring
  rw [heq] at hsplit
  linarith

/-- Subalgebra of finite sums of products of bounded continuous functions on $\mathbb{R}^d$. -/
private def separableBddSubalgebra (d : ℕ) :
    Subalgebra ℝ C(EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d), ℝ) where
  carrier := {H | ∃ (n : ℕ) (a b : Fin n → EuclideanSpace ℝ (Fin d) → ℝ),
    (∀ i, Continuous (a i) ∧ ∃ C, ∀ x, |a i x| ≤ C) ∧
    (∀ i, Continuous (b i) ∧ ∃ C, ∀ y, |b i y| ≤ C) ∧
    ∀ p, H p = ∑ i : Fin n, a i p.1 * b i p.2}
  mul_mem' := by
    rintro H₁ H₂ ⟨n₁, a₁, b₁, ha₁, hb₁, hH₁⟩ ⟨n₂, a₂, b₂, ha₂, hb₂, hH₂⟩
    let e := (finProdFinEquiv (m := n₁) (n := n₂)).symm
    refine ⟨n₁ * n₂, fun k x ↦ a₁ (e k).1 x * a₂ (e k).2 x,
      fun k y ↦ b₁ (e k).1 y * b₂ (e k).2 y, ?_, ?_, ?_⟩
    · intro k
      rcases ha₁ (e k).1 with ⟨hc1, C1, hC1⟩
      rcases ha₂ (e k).2 with ⟨hc2, C2, hC2⟩
      exact ⟨hc1.mul hc2, C1 * C2, fun x ↦ by
        rw [abs_mul]; exact mul_le_mul (hC1 x) (hC2 x) (abs_nonneg _)
          ((abs_nonneg _).trans (hC1 0))⟩
    · intro k
      rcases hb₁ (e k).1 with ⟨hc1, C1, hC1⟩
      rcases hb₂ (e k).2 with ⟨hc2, C2, hC2⟩
      exact ⟨hc1.mul hc2, C1 * C2, fun y ↦ by
        rw [abs_mul]; exact mul_le_mul (hC1 y) (hC2 y) (abs_nonneg _)
          ((abs_nonneg _).trans (hC1 0))⟩
    · intro p
      change H₁ p * H₂ p = _
      rw [hH₁ p, hH₂ p, Finset.sum_mul_sum, ← Fintype.sum_prod_type']
      dsimp only
      rw [Equiv.sum_comp e
        (fun q : Fin n₁ × Fin n₂ ↦ (a₁ q.1 p.1 * a₂ q.2 p.1) * (b₁ q.1 p.2 * b₂ q.2 p.2))]
      exact Finset.sum_congr rfl fun q _ ↦ by ring
  add_mem' := by
    rintro H₁ H₂ ⟨n₁, a₁, b₁, ha₁, hb₁, hH₁⟩ ⟨n₂, a₂, b₂, ha₂, hb₂, hH₂⟩
    refine ⟨n₁ + n₂, Fin.append a₁ a₂, Fin.append b₁ b₂, ?_, ?_, ?_⟩
    · intro k; refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
      · simpa [Fin.append_left] using ha₁ i
      · simpa [Fin.append_right] using ha₂ j
    · intro k; refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
      · simpa [Fin.append_left] using hb₁ i
      · simpa [Fin.append_right] using hb₂ j
    · intro p
      change H₁ p + H₂ p = _
      rw [hH₁ p, hH₂ p, Fin.sum_univ_add]
      congr 1 <;> refine Finset.sum_congr rfl fun i _ ↦ by simp
  algebraMap_mem' := fun c ↦
    ⟨1, fun _ _ ↦ c, fun _ _ ↦ 1,
      fun _ ↦ ⟨continuous_const, |c|, fun _ ↦ le_rfl⟩,
      fun _ ↦ ⟨continuous_const, 1, fun _ ↦ by simp⟩,
      fun _ ↦ by simp⟩

private lemma separableBddSubalgebra_separatesPoints (d : ℕ) :
    (separableBddSubalgebra d).SeparatesPoints := by
  intro p q hpq
  by_cases h1 : p.1 ≠ q.1
  · let a : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ min 1 (dist x p.1)
    have ha_cont : Continuous a := continuous_const.min (continuous_id.dist continuous_const)
    have ha_bdd : ∀ x, |a x| ≤ 1 := fun x ↦ by
      rw [abs_of_nonneg (le_min zero_le_one dist_nonneg)]; exact min_le_left _ _
    let H : C(EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d), ℝ) :=
      ⟨fun z ↦ a z.1, ha_cont.comp continuous_fst⟩
    refine ⟨H, ⟨H, ⟨1, fun _ ↦ a, fun _ _ ↦ 1, fun _ ↦ ⟨ha_cont, 1, ha_bdd⟩,
      fun _ ↦ ⟨continuous_const, 1, fun _ ↦ by simp⟩, fun z ↦ by simp [H]⟩, rfl⟩, ?_⟩
    change a p.1 ≠ a q.1
    have hp0 : a p.1 = 0 := by simp [a]
    have hqpos : 0 < a q.1 := lt_min zero_lt_one (dist_pos.mpr h1.symm)
    linarith
  · push Not at h1
    have h2 : p.2 ≠ q.2 := fun h2 ↦ hpq (Prod.ext h1 h2)
    let b : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ min 1 (dist y p.2)
    have hb_cont : Continuous b := continuous_const.min (continuous_id.dist continuous_const)
    have hb_bdd : ∀ y, |b y| ≤ 1 := fun y ↦ by
      rw [abs_of_nonneg (le_min zero_le_one dist_nonneg)]; exact min_le_left _ _
    let H : C(EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d), ℝ) :=
      ⟨fun z ↦ b z.2, hb_cont.comp continuous_snd⟩
    refine ⟨H, ⟨H, ⟨1, fun _ _ ↦ 1, fun _ ↦ b,
      fun _ ↦ ⟨continuous_const, 1, fun _ ↦ by simp⟩,
      fun _ ↦ ⟨hb_cont, 1, hb_bdd⟩, fun z ↦ by simp [H]⟩, rfl⟩, ?_⟩
    change b p.2 ≠ b q.2
    have hp0 : b p.2 = 0 := by simp [b]
    have hqpos : 0 < b q.2 := lt_min zero_lt_one (dist_pos.mpr h2.symm)
    linarith

/-- Continuity of `s ↦ ∫ x, ∫ y, G (x, y) d(ν s) d(ν s)` for fixed bounded continuous `G`. -/
theorem continuous_double_integral_fixed
    {ν : ℝ≥0 → Measure (EuclideanSpace ℝ (Fin d))}
    (hfin : ∀ s, IsFiniteMeasure (ν s))
    (hcont : ∀ f : EuclideanSpace ℝ (Fin d) → ℝ, Continuous f → (∃ C, ∀ x, |f x| ≤ C) →
      Continuous (fun s ↦ ∫ x, f x ∂(ν s)))
    {G : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ}
    (hG_cont : Continuous G) (hG_bdd : ∃ C, ∀ p, |G p| ≤ C) :
    Continuous (fun s : ℝ≥0 ↦ ∫ x, (∫ y, G (x, y) ∂(ν s)) ∂(ν s)) := by
  rcases hG_bdd with ⟨C, hC⟩
  let C' : ℝ := max C 1
  have hC' : 0 < C' := lt_of_lt_of_le zero_lt_one (le_max_right C 1)
  have hC_le : ∀ p, |G p| ≤ C' := fun p ↦ (hC p).trans (le_max_left C 1)
  rw [continuous_iff_continuousAt]
  intro s₀
  rw [Metric.continuousAt_iff]
  intro ε hε
  let T : ℝ≥0 := s₀ + 1
  have hmass_cont : Continuous (fun s : ℝ≥0 ↦ (ν s).real Set.univ) := by
    simpa using hcont (fun _ ↦ (1 : ℝ)) continuous_const ⟨1, fun _ ↦ by simp⟩
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc (0 : ℝ≥0) T) hmass_cont.continuousOn
  let M : ℝ := max M₀ 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right M₀ 1)
  have hmass_le : ∀ s ∈ Icc (0 : ℝ≥0) T, (ν s).real Set.univ ≤ M := fun s hs ↦ by
    have h1 : |(ν s).real Set.univ| ≤ M₀ := by
      simpa [Real.norm_eq_abs] using hM₀ s hs
    exact (le_abs_self _).trans (h1.trans (le_max_left M₀ 1))
  let η : ℝ := min (ε / (6 * M ^ 2)) 1
  have hη_pos : 0 < η := lt_min (by positivity) zero_lt_one
  have hη_le1 : η ≤ 1 := min_le_right _ _
  have hη_le : η * M ^ 2 ≤ ε / 6 := by
    calc η * M ^ 2 ≤ (ε / (6 * M ^ 2)) * M ^ 2 :=
          mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg M)
      _ = ε / 6 := by field_simp
  obtain ⟨R, _, hR⟩ := exists_radius_compl_closedBall_lt hfin hcont T
    (ε := ε / (12 * (2 * C' + 1) * M)) (by positivity)
  let K : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :=
    closedBall 0 (R + 1) ×ˢ closedBall 0 (R + 1)
  have hK : IsCompact K := (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  obtain ⟨H, hH_mem, hH_approx⟩ :=
    ContinuousMap.exists_mem_subalgebra_near_continuous_of_isCompact_of_separatesPoints
      (separableBddSubalgebra_separatesPoints d) ⟨G, hG_cont⟩ hK hη_pos
  rcases hH_mem with ⟨n, a, b, ha, hb, hH_eq⟩
  let χ : EuclideanSpace ℝ (Fin d) → ℝ := radialCutoff R
  let H' : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ :=
    fun p ↦ χ p.1 * χ p.2 * H p
  have hH'_eval : ∀ s, ∫ x, (∫ y, H' (x, y) ∂(ν s)) ∂(ν s) =
      ∑ i : Fin n, (∫ x, χ x * a i x ∂(ν s)) * (∫ y, χ y * b i y ∂(ν s)) := by
    intro s
    have : IsFiniteMeasure (ν s) := hfin s
    have hint_a : ∀ i, Integrable (fun x ↦ χ x * a i x) (ν s) := fun i ↦ by
      rcases ha i with ⟨hc, Ca, hCa⟩
      refine Integrable.of_bound ((continuous_radialCutoff R).mul hc).aestronglyMeasurable
        (max Ca 0) (Eventually.of_forall fun x ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (radialCutoff_nonneg R x)]
      exact (mul_le_of_le_one_left (abs_nonneg _) (radialCutoff_le_one R x)).trans
        ((hCa x).trans (le_max_left _ _))
    have hint_b : ∀ i, Integrable (fun y ↦ χ y * b i y) (ν s) := fun i ↦ by
      rcases hb i with ⟨hc, Cb, hCb⟩
      refine Integrable.of_bound ((continuous_radialCutoff R).mul hc).aestronglyMeasurable
        (max Cb 0) (Eventually.of_forall fun y ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (radialCutoff_nonneg R y)]
      exact (mul_le_of_le_one_left (abs_nonneg _) (radialCutoff_le_one R y)).trans
        ((hCb y).trans (le_max_left _ _))
    have hinner : ∀ x, ∫ y, H' (x, y) ∂(ν s) =
        ∑ i : Fin n, (χ x * a i x) * ∫ y, χ y * b i y ∂(ν s) := by
      intro x
      have heq : (fun y ↦ H' (x, y)) = fun y ↦ ∑ i : Fin n, (χ x * a i x) * (χ y * b i y) := by
        ext y; simp only [H', hH_eq, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
      rw [heq, integral_finsetSum _ fun i _ ↦ (hint_b i).const_mul _]
      exact Finset.sum_congr rfl fun i _ ↦ integral_const_mul _ _
    simp_rw [hinner]
    rw [integral_finsetSum _ fun i _ ↦ (hint_a i).mul_const _]
    exact Finset.sum_congr rfl fun i _ ↦ integral_mul_const _ _
  have hH'_cont : Continuous (fun s : ℝ≥0 ↦ ∫ x, (∫ y, H' (x, y) ∂(ν s)) ∂(ν s)) := by
    simp_rw [hH'_eval]
    refine continuous_finsetSum _ fun i _ ↦ Continuous.mul ?_ ?_
    · rcases ha i with ⟨hc, Ca, hCa⟩
      exact hcont _ ((continuous_radialCutoff R).mul hc) ⟨max Ca 0, fun x ↦ by
        rw [abs_mul, abs_of_nonneg (radialCutoff_nonneg R x)]
        exact (mul_le_of_le_one_left (abs_nonneg _) (radialCutoff_le_one R x)).trans
          ((hCa x).trans (le_max_left _ _))⟩
    · rcases hb i with ⟨hc, Cb, hCb⟩
      exact hcont _ ((continuous_radialCutoff R).mul hc) ⟨max Cb 0, fun y ↦ by
        rw [abs_mul, abs_of_nonneg (radialCutoff_nonneg R y)]
        exact (mul_le_of_le_one_left (abs_nonneg _) (radialCutoff_le_one R y)).trans
          ((hCb y).trans (le_max_left _ _))⟩
  have hH'_bdd : ∀ p, |H' p| ≤ C' + 1 := by
    intro ⟨x, y⟩
    by_cases hxy : (x, y) ∈ K
    · have h1 : |H (x, y) - G (x, y)| < η := by
        simpa [Real.norm_eq_abs] using hH_approx (x, y) hxy
      have hH_le : |H (x, y)| ≤ C' + 1 := by
        calc |H (x, y)| = |(H (x, y) - G (x, y)) + G (x, y)| := by ring_nf
          _ ≤ |H (x, y) - G (x, y)| + |G (x, y)| := abs_add_le _ _
          _ ≤ η + C' := add_le_add h1.le (hC_le (x, y))
          _ ≤ C' + 1 := by linarith
      have hχ : 0 ≤ χ x * χ y ∧ χ x * χ y ≤ 1 :=
        ⟨mul_nonneg (radialCutoff_nonneg R x) (radialCutoff_nonneg R y),
          (mul_le_mul (radialCutoff_le_one R x) (radialCutoff_le_one R y)
            (radialCutoff_nonneg R y) zero_le_one).trans_eq (one_mul 1)⟩
      calc |H' (x, y)| = χ x * χ y * |H (x, y)| := by
            simp only [H', abs_mul, abs_of_nonneg hχ.1]
        _ ≤ 1 * (C' + 1) := mul_le_mul hχ.2 hH_le (abs_nonneg _) zero_le_one
        _ = C' + 1 := one_mul _
    · have hzero : χ x * χ y = 0 := by
        simp only [K, Set.mem_prod, mem_closedBall_zero_iff, not_and_or, not_le] at hxy
        simp only [χ]
        rcases hxy with hx | hy
        · rw [radialCutoff_eq_zero_of_le_norm hx.le, zero_mul]
        · rw [radialCutoff_eq_zero_of_le_norm hy.le, mul_zero]
      simp [H', hzero]; linarith
  have happrox_s : ∀ s ∈ Icc (0 : ℝ≥0) T,
      |∫ x, (∫ y, G (x, y) ∂(ν s)) ∂(ν s) - ∫ x, (∫ y, H' (x, y) ∂(ν s)) ∂(ν s)| < ε / 3 := by
    intro s hs
    have : IsFiniteMeasure (ν s) := hfin s
    have hH'_cont_p : Continuous H' :=
      (((continuous_radialCutoff R).comp continuous_fst).mul
        ((continuous_radialCutoff R).comp continuous_snd)).mul H.continuous
    have hG_int : Integrable G ((ν s).prod (ν s)) :=
      Integrable.of_bound hG_cont.aestronglyMeasurable C'
        (Eventually.of_forall fun p ↦ by simpa [Real.norm_eq_abs] using hC_le p)
    have hH'_int : Integrable H' ((ν s).prod (ν s)) :=
      Integrable.of_bound hH'_cont_p.aestronglyMeasurable (C' + 1)
        (Eventually.of_forall fun p ↦ by simpa [Real.norm_eq_abs] using hH'_bdd p)
    rw [← integral_prod G hG_int, ← integral_prod H' hH'_int]
    let B : Set (EuclideanSpace ℝ (Fin d)) := closedBall 0 R
    let BB : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) := B ×ˢ B
    have hBB_meas : MeasurableSet BB :=
      isClosed_closedBall.measurableSet.prod isClosed_closedBall.measurableSet
    refine abs_integral_sub_lt_of_bound_on_set hG_int hH'_int hBB_meas
      (η := η) (K := 2 * C' + 1) (fun ⟨x, y⟩ ⟨hx, hy⟩ ↦ ?_) (fun p ↦ ?_) ?_
    · have hx' : ‖x‖ ≤ R := mem_closedBall_zero_iff.mp hx
      have hy' : ‖y‖ ≤ R := mem_closedBall_zero_iff.mp hy
      have hmemK : (x, y) ∈ K := ⟨mem_closedBall_zero_iff.mpr (by linarith),
        mem_closedBall_zero_iff.mpr (by linarith)⟩
      have hH'eq : H' (x, y) = H (x, y) := by
        simp [H', χ, radialCutoff_eq_one_of_norm_le hx', radialCutoff_eq_one_of_norm_le hy']
      rw [hH'eq, abs_sub_comm]
      simpa [Real.norm_eq_abs] using (hH_approx (x, y) hmemK).le
    · calc |G p - H' p| ≤ |G p| + |H' p| := abs_sub _ _
        _ ≤ C' + (C' + 1) := add_le_add (hC_le p) (hH'_bdd p)
        _ = 2 * C' + 1 := by ring
    · have hBB_le : ((ν s).prod (ν s)).real BB ≤ M ^ 2 := by
        rw [measureReal_def, Measure.prod_prod, ENNReal.toReal_mul, ← measureReal_def, sq]
        exact mul_le_mul ((measureReal_mono (Set.subset_univ B)).trans (hmass_le s hs))
          ((measureReal_mono (Set.subset_univ B)).trans (hmass_le s hs))
          measureReal_nonneg hM_pos.le
      have h1 : η * ((ν s).prod (ν s)).real BB ≤ ε / 6 :=
        (mul_le_mul_of_nonneg_left hBB_le hη_pos.le).trans hη_le
      have h2 : (2 * C' + 1) * ((ν s).prod (ν s)).real BBᶜ < ε / 6 := by
        calc (2 * C' + 1) * ((ν s).prod (ν s)).real BBᶜ
            ≤ (2 * C' + 1) * (2 * (ν s).real Bᶜ * M) :=
              mul_le_mul_of_nonneg_left (prod_compl_prod_real_le B (hmass_le s hs)) (by positivity)
          _ < (2 * C' + 1) * (2 * (ε / (12 * (2 * C' + 1) * M)) * M) := by
              have hpos1 : 0 < (2 * C' + 1) * 2 * M := by positivity
              have := mul_lt_mul_of_pos_left (hR s hs) hpos1
              linarith
          _ = ε / 6 := by field_simp; ring
      linarith
  obtain ⟨δ, hδ, hδ_spec⟩ :=
    Metric.continuousAt_iff.mp hH'_cont.continuousAt (ε / 3) (by positivity)
  refine ⟨min δ 1, lt_min hδ zero_lt_one, fun s hs ↦ ?_⟩
  have hs_δ : dist s s₀ < δ := lt_of_lt_of_le hs (min_le_left _ _)
  have hsT : s ∈ Icc (0 : ℝ≥0) T := by
    refine ⟨bot_le, ?_⟩
    have h1 : (s : ℝ) - (s₀ : ℝ) < 1 :=
      (le_abs_self _).trans_lt (by
        simpa [NNReal.dist_eq] using lt_of_lt_of_le hs (min_le_right _ _))
    exact_mod_cast (show (s : ℝ) ≤ (T : ℝ) by
      simp only [T, NNReal.coe_add, NNReal.coe_one]; linarith)
  have hs₀T : s₀ ∈ Icc (0 : ℝ≥0) T := ⟨bot_le, le_self_add⟩
  have h1 := happrox_s s hsT
  have h2 := happrox_s s₀ hs₀T
  have h3 : |∫ x, (∫ y, H' (x, y) ∂(ν s)) ∂(ν s) -
      ∫ x, (∫ y, H' (x, y) ∂(ν s₀)) ∂(ν s₀)| < ε / 3 := by
    simpa [Real.dist_eq] using hδ_spec hs_δ
  rw [Real.dist_eq]
  have htri : ∀ a b c : ℝ, |a - c| ≤ |a - b| + |b - c| := fun a b c ↦ by
    have : a - c = (a - b) + (b - c) := by ring
    rw [this]; exact abs_add_le _ _
  have hsplit := htri
    (∫ x, (∫ y, G (x, y) ∂(ν s)) ∂(ν s))
    (∫ x, (∫ y, H' (x, y) ∂(ν s)) ∂(ν s))
    (∫ x, (∫ y, G (x, y) ∂(ν s₀)) ∂(ν s₀))
  have hsplit2 := htri
    (∫ x, (∫ y, H' (x, y) ∂(ν s)) ∂(ν s))
    (∫ x, (∫ y, H' (x, y) ∂(ν s₀)) ∂(ν s₀))
    (∫ x, (∫ y, G (x, y) ∂(ν s₀)) ∂(ν s₀))
  rw [abs_sub_comm (∫ x, (∫ y, H' (x, y) ∂(ν s₀)) ∂(ν s₀))] at hsplit2
  linarith

/-- Continuity on `Icc 0 a` of `s ↦ ∫ x, ∫ y, g (x, y) * φ s x * ψ s y ∂(ν s) ∂(ν s)` for
bounded continuous `g` and `φ, ψ` jointly continuous on `Icc (0 : ℝ) a ×ˢ univ`. -/
theorem continuousOn_double_integral_time_dep
    {ν : ℝ≥0 → Measure (EuclideanSpace ℝ (Fin d))}
    (hfin : ∀ s, IsFiniteMeasure (ν s))
    (hcont : ∀ f : EuclideanSpace ℝ (Fin d) → ℝ, Continuous f → (∃ C, ∀ x, |f x| ≤ C) →
      Continuous (fun s ↦ ∫ x, f x ∂(ν s)))
    {g : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ}
    (hg_cont : Continuous g) (hg_bdd : ∃ C, ∀ p, |g p| ≤ C)
    {a : ℝ≥0} {φ ψ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ_cont : ContinuousOn (Function.uncurry φ) (Icc (0 : ℝ) a ×ˢ Set.univ))
    (hφ_bdd : ∃ C, ∀ r ∈ Icc (0 : ℝ) a, ∀ x, |φ r x| ≤ C)
    (hψ_cont : ContinuousOn (Function.uncurry ψ) (Icc (0 : ℝ) a ×ˢ Set.univ))
    (hψ_bdd : ∃ C, ∀ r ∈ Icc (0 : ℝ) a, ∀ x, |ψ r x| ≤ C) :
    ContinuousOn (fun s : ℝ≥0 ↦
      ∫ x, (∫ y, g (x, y) * φ (s : ℝ) x * ψ (s : ℝ) y ∂(ν s)) ∂(ν s)) (Icc 0 a) := by
  rcases hg_bdd with ⟨Cg, hCg⟩
  rcases hφ_bdd with ⟨Cφ, hCφ⟩
  rcases hψ_bdd with ⟨Cψ, hCψ⟩
  let C : ℝ := max (max Cg 1 * max Cφ 1 * max Cψ 1) 1
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let F : ℝ × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) → ℝ :=
    fun q ↦ g q.2 * φ q.1 q.2.1 * ψ q.1 q.2.2
  have hF_cont : ContinuousOn F (Icc (0 : ℝ) a ×ˢ Set.univ) := by
    refine ((hg_cont.comp continuous_snd).continuousOn.mul ?_).mul ?_
    · exact hφ_cont.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd)).continuousOn
        fun q hq ↦ ⟨hq.1, trivial⟩
    · exact hψ_cont.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd)).continuousOn
        fun q hq ↦ ⟨hq.1, trivial⟩
  have hF_bdd : ∀ r ∈ Icc (0 : ℝ) a, ∀ p, |F (r, p)| ≤ C := by
    intro r hr ⟨x, y⟩
    have h1 : |g (x, y)| ≤ max Cg 1 := (hCg (x, y)).trans (le_max_left _ _)
    have h2 : |φ r x| ≤ max Cφ 1 := (hCφ r hr x).trans (le_max_left _ _)
    have h3 : |ψ r y| ≤ max Cψ 1 := (hCψ r hr y).trans (le_max_left _ _)
    have h12 : |g (x, y) * φ r x| ≤ max Cg 1 * max Cφ 1 := by
      rw [abs_mul]; exact mul_le_mul h1 h2 (abs_nonneg _) (le_trans zero_le_one (le_max_right _ _))
    calc |F (r, (x, y))| = |g (x, y) * φ r x| * |ψ r y| := abs_mul _ _
      _ ≤ (max Cg 1 * max Cφ 1) * max Cψ 1 :=
        mul_le_mul h12 h3 (abs_nonneg _) (by positivity)
      _ ≤ C := le_max_left _ _
  have hmass_cont : Continuous (fun s : ℝ≥0 ↦ (ν s).real Set.univ) := by
    simpa using hcont (fun _ ↦ (1 : ℝ)) continuous_const ⟨1, fun _ ↦ by simp⟩
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc (0 : ℝ≥0) a) hmass_cont.continuousOn
  let M : ℝ := max M₀ 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right M₀ 1)
  have hmass_le : ∀ s ∈ Icc (0 : ℝ≥0) a, (ν s).real Set.univ ≤ M := fun s hs ↦ by
    have h1 : |(ν s).real Set.univ| ≤ M₀ := by
      simpa [Real.norm_eq_abs] using hM₀ s hs
    exact (le_abs_self _).trans (h1.trans (le_max_left M₀ 1))
  intro s₀ hs₀
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  obtain ⟨R, _, hR⟩ := exists_radius_compl_closedBall_lt hfin hcont a
    (ε := ε / (16 * C * M)) (by positivity)
  let B : Set (EuclideanSpace ℝ (Fin d)) := closedBall 0 R
  let BB : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) := B ×ˢ B
  have hK : IsCompact ((Icc (0 : ℝ) a) ×ˢ BB) :=
    isCompact_Icc.prod ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _))
  have hunif := hK.uniformContinuousOn_of_continuous
    (hF_cont.mono (Set.prod_mono Subset.rfl (Set.subset_univ _)))
  rw [Metric.uniformContinuousOn_iff] at hunif
  obtain ⟨δ₁, hδ₁, hδ₁_spec⟩ := hunif (ε / (4 * M ^ 2)) (by positivity)
  have hs₀r : (s₀ : ℝ) ∈ Icc (0 : ℝ) a := ⟨s₀.coe_nonneg, by exact_mod_cast hs₀.2⟩
  have hG₀_cont : Continuous (fun p ↦ F ((s₀ : ℝ), p)) :=
    continuousOn_univ.mp
      (hF_cont.comp (continuous_const.prodMk continuous_id).continuousOn
        (fun _ _ ↦ ⟨hs₀r, trivial⟩))
  have hfix := (continuous_double_integral_fixed hfin hcont hG₀_cont
    ⟨C, hF_bdd _ hs₀r⟩).continuousAt (x := s₀)
  obtain ⟨δ₂, hδ₂, hδ₂_spec⟩ := Metric.continuousAt_iff.mp hfix (ε / 2) (by positivity)
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun s hs hdist ↦ ?_⟩
  have hs_r : (s : ℝ) ∈ Icc (0 : ℝ) a := ⟨s.coe_nonneg, by exact_mod_cast hs.2⟩
  have h_fix_est : |∫ x, (∫ y, F ((s₀ : ℝ), (x, y)) ∂(ν s)) ∂(ν s) -
      ∫ x, (∫ y, F ((s₀ : ℝ), (x, y)) ∂(ν s₀)) ∂(ν s₀)| < ε / 2 := by
    simpa [Real.dist_eq] using hδ₂_spec (lt_of_lt_of_le hdist (min_le_right _ _))
  have : IsFiniteMeasure (ν s) := hfin s
  have hFs_cont : Continuous (fun p ↦ F ((s : ℝ), p)) :=
    continuousOn_univ.mp
      (hF_cont.comp (continuous_const.prodMk continuous_id).continuousOn
        (fun _ _ ↦ ⟨hs_r, trivial⟩))
  have hFs_int : Integrable (fun p ↦ F ((s : ℝ), p)) ((ν s).prod (ν s)) :=
    Integrable.of_bound hFs_cont.aestronglyMeasurable C
      (Eventually.of_forall fun p ↦ by simpa [Real.norm_eq_abs] using hF_bdd _ hs_r p)
  have hFs₀_int : Integrable (fun p ↦ F ((s₀ : ℝ), p)) ((ν s).prod (ν s)) :=
    Integrable.of_bound hG₀_cont.aestronglyMeasurable C
      (Eventually.of_forall fun p ↦ by simpa [Real.norm_eq_abs] using hF_bdd _ hs₀r p)
  have h_time_est : |∫ x, (∫ y, F ((s : ℝ), (x, y)) ∂(ν s)) ∂(ν s) -
      ∫ x, (∫ y, F ((s₀ : ℝ), (x, y)) ∂(ν s)) ∂(ν s)| < ε / 2 := by
    rw [← integral_prod _ hFs_int, ← integral_prod _ hFs₀_int]
    have hBB_meas : MeasurableSet BB :=
      isClosed_closedBall.measurableSet.prod isClosed_closedBall.measurableSet
    refine abs_integral_sub_lt_of_bound_on_set hFs_int hFs₀_int hBB_meas
      (η := ε / (4 * M ^ 2)) (K := 2 * C) (fun p hp ↦ ?_) (fun p ↦ ?_) ?_
    · have hd : dist ((s : ℝ), p) ((s₀ : ℝ), p) < δ₁ := by
        rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
        exact lt_of_lt_of_le hdist (min_le_left _ _)
      have hspec := hδ₁_spec ((s : ℝ), p) ⟨hs_r, hp⟩ ((s₀ : ℝ), p) ⟨hs₀r, hp⟩ hd
      rw [Real.dist_eq] at hspec; exact hspec.le
    · calc |F ((s : ℝ), p) - F ((s₀ : ℝ), p)|
          ≤ |F ((s : ℝ), p)| + |F ((s₀ : ℝ), p)| := abs_sub _ _
        _ ≤ C + C := add_le_add (hF_bdd _ hs_r p) (hF_bdd _ hs₀r p)
        _ = 2 * C := by ring
    · have hBB_le : ((ν s).prod (ν s)).real BB ≤ M ^ 2 := by
        rw [measureReal_def, Measure.prod_prod, ENNReal.toReal_mul, ← measureReal_def, sq]
        exact mul_le_mul ((measureReal_mono (Set.subset_univ B)).trans (hmass_le s hs))
          ((measureReal_mono (Set.subset_univ B)).trans (hmass_le s hs))
          measureReal_nonneg hM_pos.le
      have h1 : (ε / (4 * M ^ 2)) * ((ν s).prod (ν s)).real BB ≤ ε / 4 := by
        calc (ε / (4 * M ^ 2)) * ((ν s).prod (ν s)).real BB
            ≤ (ε / (4 * M ^ 2)) * M ^ 2 :=
              mul_le_mul_of_nonneg_left hBB_le (by positivity)
          _ = ε / 4 := by field_simp
      have h2 : (2 * C) * ((ν s).prod (ν s)).real BBᶜ < ε / 4 := by
        calc (2 * C) * ((ν s).prod (ν s)).real BBᶜ
            ≤ (2 * C) * (2 * (ν s).real Bᶜ * M) :=
              mul_le_mul_of_nonneg_left (prod_compl_prod_real_le B (hmass_le s hs)) (by positivity)
          _ < (2 * C) * (2 * (ε / (16 * C * M)) * M) := by
              have hpos1 : 0 < (2 * C) * 2 * M := by positivity
              have := mul_lt_mul_of_pos_left (hR s hs) hpos1
              linarith
          _ = ε / 4 := by field_simp; ring
      linarith
  rw [Real.dist_eq]
  have hsplit := abs_add_le
    (∫ x, (∫ y, F ((s : ℝ), (x, y)) ∂(ν s)) ∂(ν s) -
      ∫ x, (∫ y, F ((s₀ : ℝ), (x, y)) ∂(ν s)) ∂(ν s))
    (∫ x, (∫ y, F ((s₀ : ℝ), (x, y)) ∂(ν s)) ∂(ν s) -
      ∫ x, (∫ y, F ((s₀ : ℝ), (x, y)) ∂(ν s₀)) ∂(ν s₀))
  have heq : (∫ x, (∫ y, F ((s : ℝ), (x, y)) ∂(ν s)) ∂(ν s) -
        ∫ x, (∫ y, F ((s₀ : ℝ), (x, y)) ∂(ν s)) ∂(ν s)) +
      (∫ x, (∫ y, F ((s₀ : ℝ), (x, y)) ∂(ν s)) ∂(ν s) -
        ∫ x, (∫ y, F ((s₀ : ℝ), (x, y)) ∂(ν s₀)) ∂(ν s₀)) =
      ∫ x, (∫ y, g (x, y) * φ (s : ℝ) x * ψ (s : ℝ) y ∂(ν s)) ∂(ν s) -
        ∫ x, (∫ y, g (x, y) * φ (s₀ : ℝ) x * ψ (s₀ : ℝ) y ∂(ν s₀)) ∂(ν s₀) := by
    dsimp only [F]; ring
  rw [heq] at hsplit
  linarith

end TightnessAndContinuity

end ProbabilityTheory
