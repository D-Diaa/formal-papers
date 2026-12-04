module

public import PaperLib.Combinatorics.Grid.BoundaryConnectivity
public import PaperLib.Probability.Concentration.MomentEfronStein
public import PaperLib.Probability.Percolation.UniqueCluster

import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.Topology.Algebra.InfiniteSum.Real
import TauCeti.Probability.Independence.InfinitePi

/-!
# Countable Moment Efron–Stein Inequality and Local Cluster-Pattern Sums

This module extends the Boucheron–Bousquet–Lugosi–Massart moment Efron–Stein inequality to bounded
observables on countable inhomogeneous Bernoulli product spaces and introduces spatial sums of
local observables restricted to the unique infinite open cluster on $\mathbb{Z}^d$, together with
their deterministic single-edge sensitivity bounds:

1. **Countable Bernoulli moment Efron–Stein inequality**: cylinder-martingale extension of
   `ProbabilityTheory.moment_efronStein_posPart_pi` to `ProbabilityTheory.bernoulliProdMeasure` on
   any countable index type $\iota$, with a concrete $L^2$ non-vacuity witness on
   $\mathbb{N} \to \mathrm{Bool}$.
2. **Incident edge finsets and local cluster-pattern sums on $\mathbb{Z}^d$**: incident edge finsets
   `SimpleGraph.intLatticeIncidentEdges` on `SimpleGraph.intLatticeGraph d`, spatial sums
   `SimpleGraph.localClusterPatternSum` of local configuration events on
   `SimpleGraph.uniqueInfBondCluster`, and deterministic single-edge sensitivity decomposing edge
   flips into infinite-cluster attachment inside $B$ plus local support overlap.

## Main declarations

- `ProbabilityTheory.bernoulliProdMeasure_lp_sub_mean_le`,
  `ProbabilityTheory.exists_bernoulliProdMeasure_lp_sub_mean_witness`: countable Bernoulli moment
  Efron–Stein inequality and $L^2$ non-vacuity witness on $\mathbb{N} \to \mathrm{Bool}$.
- `SimpleGraph.intLatticeIncidentEdges`, `SimpleGraph.card_intLatticeIncidentEdges_le`,
  `SimpleGraph.card_intLatticeIncidentEdges_intLInfBall_le`: incident edge finsets and cardinality
  bounds on `intLatticeGraph d`.
- `SimpleGraph.localClusterPatternSum`, `SimpleGraph.measurable_localClusterPatternSum`,
  `SimpleGraph.integral_localClusterPatternSum`,
  `SimpleGraph.abs_localClusterPatternSum_sub_setCoord_le`: local cluster-pattern sum and
  deterministic single-edge sensitivity.
-/

@[expose] public section

/-! ### 1. Countable Bernoulli Moment Efron–Stein Inequality (standard Lean axioms only) -/

namespace ProbabilityTheory

open Filter MeasureTheory Set
open scoped BigOperators ENNReal NNReal Topology

section CountableMomentEfronStein

private noncomputable def natSplice (n : ℕ) (x : Fin n → Bool) (y : ℕ → Bool) : ℕ → Bool :=
  fun k ↦ if hk : k < n then x ⟨k, hk⟩ else y (k - n)

private lemma natSplice_prefix_shift (n : ℕ) (ω : ℕ → Bool) :
    natSplice n (fun i : Fin n ↦ ω i) (fun m : ℕ ↦ ω (n + m)) = ω := by
  ext k; by_cases hk : k < n
  · simp [natSplice, hk]
  · simp [natSplice, hk, Nat.add_sub_of_le (Nat.le_of_not_lt hk)]

private lemma measurable_natSplice (n : ℕ) :
    Measurable (fun z : (Fin n → Bool) × (ℕ → Bool) ↦ natSplice n z.1 z.2) := by
  refine Measurable.of_eval fun k ↦ ?_
  by_cases hk : k < n
  · rw [show (fun z : (Fin n → Bool) × (ℕ → Bool) ↦ natSplice n z.1 z.2 k) =
      fun z ↦ z.1 ⟨k, hk⟩ by ext z; simp [natSplice, hk]]
    exact (measurable_pi_apply (⟨k, hk⟩ : Fin n)).comp measurable_fst
  · rw [show (fun z : (Fin n → Bool) × (ℕ → Bool) ↦ natSplice n z.1 z.2 k) =
      fun z ↦ z.2 (k - n) by ext z; simp [natSplice, hk]]
    exact (measurable_pi_apply (k - n)).comp measurable_snd

private lemma natSplice_update_eq_setCoord (n : ℕ) (x : Fin n → Bool) (i : Fin n) (b : Bool)
    (y : ℕ → Bool) :
    natSplice n (Function.update x i b) y = setCoord (natSplice n x y) i.1 b := by
  ext k; by_cases hki : k = i.1
  · subst hki; simp [natSplice, i.2]
  · rw [setCoord_of_ne _ b hki]; by_cases hk : k < n
    · have hne : (⟨k, hk⟩ : Fin n) ≠ i := fun h ↦ hki (congrArg Fin.val h)
      simp [natSplice, hk, Function.update_of_ne hne]
    · simp [natSplice, hk]

private lemma map_prefix_shift_bernoulliProdMeasure (p : ℕ → unitInterval) (n : ℕ) :
    (bernoulliProdMeasure p).map
        (fun ω : ℕ → Bool ↦ (fun i : Fin n ↦ ω i, fun m : ℕ ↦ ω (n + m))) =
      (bernoulliProdMeasure (fun i : Fin n ↦ p i)).prod
        (bernoulliProdMeasure (fun m : ℕ ↦ p (n + m))) := by
  rw [bernoulliProdMeasure_def, bernoulliProdMeasure_def, bernoulliProdMeasure_def]
  have hdisj : Disjoint (Set.range (fun i : Fin n ↦ (i : ℕ))) (Set.range (fun m : ℕ ↦ n + m)) := by
    rw [Set.disjoint_left]; rintro _ ⟨i, rfl⟩ ⟨m, hm⟩
    exact (lt_of_lt_of_le i.isLt (Nat.le_add_right n m)).ne hm.symm
  rw [TauCeti.Probability.infinitePi_map_pair_comp _ (add_right_injective n) hdisj,
    Measure.map_infinitePi_infinitePi_of_inj Fin.val_injective]

private lemma integrable_natSplice_slice_of_bdd (p : ℕ → unitInterval) (n : ℕ)
    {f : (ℕ → Bool) → ℝ} {M : ℝ} (hf : Measurable f) (hf_bdd : ∀ ω, |f ω| ≤ M)
    (x : Fin n → Bool) :
    Integrable (fun y ↦ f (natSplice n x y)) (bernoulliProdMeasure (fun m ↦ p (n + m))) := by
  have hm : Measurable (fun y ↦ f (natSplice n x y)) :=
    hf.comp ((measurable_natSplice n).comp (measurable_const.prodMk measurable_id))
  exact Integrable.of_bound hm.stronglyMeasurable.aestronglyMeasurable M
    (ae_of_all _ fun _ ↦ by simpa only [Real.norm_eq_abs] using hf_bdd _)

private lemma abs_integral_natSplice_le_of_bdd (p : ℕ → unitInterval) (n : ℕ)
    {f : (ℕ → Bool) → ℝ} {M : ℝ} (hf : Measurable f) (hf_bdd : ∀ ω, |f ω| ≤ M)
    (x : Fin n → Bool) :
    |∫ y, f (natSplice n x y) ∂bernoulliProdMeasure (fun m ↦ p (n + m))| ≤ M := by
  rw [← Real.norm_eq_abs]
  exact (norm_integral_le_integral_norm _).trans <|
    (integral_mono (integrable_natSplice_slice_of_bdd p n hf hf_bdd x).norm
      (integrable_const M) fun _ ↦ by simpa only [Real.norm_eq_abs] using hf_bdd _).trans_eq
      (by simp)

private lemma condExp_natPrefix_ae_eq_of_bdd (p : ℕ → unitInterval) (n : ℕ)
    {f : (ℕ → Bool) → ℝ} {M : ℝ} (hM : 0 ≤ M) (hf : Measurable f) (hf_bdd : ∀ ω, |f ω| ≤ M) :
    (bernoulliProdMeasure p)[f |
      MeasurableSpace.comap (fun ω : ℕ → Bool ↦ fun i : Fin n ↦ ω i) MeasurableSpace.pi] =ᵐ[
        bernoulliProdMeasure p]
      fun ω ↦ ∫ y, f (natSplice n (fun i : Fin n ↦ ω i) y)
        ∂bernoulliProdMeasure (fun m : ℕ ↦ p (n + m)) := by
  let πn : (ℕ → Bool) → (Fin n → Bool) := fun ω i ↦ ω i
  let τn : (ℕ → Bool) → (ℕ → Bool) := fun ω m ↦ ω (n + m)
  have hπn : Measurable πn := Measurable.of_eval fun i ↦ measurable_pi_apply (i : ℕ)
  let μTail := bernoulliProdMeasure (fun m : ℕ ↦ p (n + m))
  let μHead := bernoulliProdMeasure (fun i : Fin n ↦ p i)
  let gHead : (Fin n → Bool) → ℝ := fun x ↦ ∫ y, f (natSplice n x y) ∂μTail
  have hg_meas : StronglyMeasurable[MeasurableSpace.comap πn MeasurableSpace.pi]
      (fun ω ↦ gHead (πn ω)) :=
    (measurable_of_countable gHead).stronglyMeasurable.comp_measurable
      (Measurable.of_comap_le le_rfl)
  have hf_int : Integrable f (bernoulliProdMeasure p) :=
    Integrable.of_bound hf.stronglyMeasurable.aestronglyMeasurable M
      (ae_of_all _ fun ω ↦ by simpa only [Real.norm_eq_abs] using hf_bdd ω)
  have hg_int : Integrable (fun ω ↦ gHead (πn ω)) (bernoulliProdMeasure p) :=
    Integrable.of_bound (hg_meas.mono hπn.comap_le).aestronglyMeasurable M (ae_of_all _ fun ω ↦ by
      simpa only [Real.norm_eq_abs] using abs_integral_natSplice_le_of_bdd p n hf hf_bdd (πn ω))
  refine (ae_eq_condExp_of_forall_setIntegral_eq hπn.comap_le hf_int
    (fun _ _ _ ↦ hg_int.integrableOn) (fun s hs _ ↦ ?_) hg_meas.aestronglyMeasurable).symm
  obtain ⟨S, hS, rfl⟩ := hs
  have hpair_meas : Measurable (fun ω : ℕ → Bool ↦ (πn ω, τn ω)) :=
    hπn.prodMk (Measurable.of_eval fun m ↦ measurable_pi_apply (n + m))
  have hmap_pair : (bernoulliProdMeasure p).map (fun ω ↦ (πn ω, τn ω)) = μHead.prod μTail :=
    map_prefix_shift_bernoulliProdMeasure p n
  have hmap_head : (bernoulliProdMeasure p).map πn = μHead := by
    dsimp only [μHead]; rw [bernoulliProdMeasure_def, bernoulliProdMeasure_def]
    exact Measure.map_infinitePi_infinitePi_of_inj Fin.val_injective
  have hF_meas : Measurable (fun z : (Fin n → Bool) × (ℕ → Bool) ↦
      (S.indicator (1 : (Fin n → Bool) → ℝ) z.1) * f (natSplice n z.1 z.2)) :=
    ((measurable_one.indicator hS).comp measurable_fst).mul (hf.comp (measurable_natSplice n))
  have hF_int : Integrable (fun z : (Fin n → Bool) × (ℕ → Bool) ↦
      (S.indicator (1 : (Fin n → Bool) → ℝ) z.1) * f (natSplice n z.1 z.2))
      (μHead.prod μTail) :=
    Integrable.of_bound hF_meas.stronglyMeasurable.aestronglyMeasurable M (ae_of_all _ fun z ↦ by
      by_cases hz : z.1 ∈ S
      · simp only [Set.indicator_of_mem hz, Pi.one_apply, one_mul, Real.norm_eq_abs]; exact hf_bdd _
      · simp only [Set.indicator_of_notMem hz, zero_mul, norm_zero]; exact hM)
  calc
    ∫ ω in πn ⁻¹' S, gHead (πn ω) ∂bernoulliProdMeasure p
      = ∫ ω, S.indicator gHead (πn ω) ∂bernoulliProdMeasure p := by
        rw [← integral_indicator (hπn hS)]
        exact integral_congr_ae (ae_of_all _ fun ω ↦ by by_cases hω : πn ω ∈ S <;> simp [hω])
    _ = ∫ x, S.indicator gHead x ∂μHead := by
        rw [← hmap_head, integral_map hπn.aemeasurable
          (by rw [hmap_head]; exact Integrable.of_finite.aestronglyMeasurable)]
    _ = ∫ x, ∫ y, S.indicator (1 : (Fin n → Bool) → ℝ) x * f (natSplice n x y) ∂μTail ∂μHead :=
        integral_congr_ae (ae_of_all _ fun x ↦ by by_cases hx : x ∈ S <;> simp [hx, gHead])
    _ = ∫ z, S.indicator (1 : (Fin n → Bool) → ℝ) z.1 * f (natSplice n z.1 z.2)
          ∂μHead.prod μTail := (integral_prod _ hF_int).symm
    _ = ∫ ω, S.indicator (1 : (Fin n → Bool) → ℝ) (πn ω) * f (natSplice n (πn ω) (τn ω))
          ∂bernoulliProdMeasure p := by
        rw [← hmap_pair, integral_map hpair_meas.aemeasurable
          (by rw [hmap_pair]; exact hF_int.aestronglyMeasurable)]
    _ = ∫ ω in πn ⁻¹' S, f ω ∂bernoulliProdMeasure p := by
        rw [← integral_indicator (hπn hS)]; refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
        dsimp only; rw [natSplice_prefix_shift n ω]; by_cases hω : πn ω ∈ S <;> simp [hω]

private lemma abs_rpow_eq_add_posPart_rpow {q : ℝ} (hq : 0 < q) (x : ℝ) :
    |x| ^ q = (max x 0) ^ q + (max (-x) 0) ^ q := by
  rcases le_or_gt 0 x with hx | hx
  · rw [abs_of_nonneg hx, max_eq_left hx, max_eq_right (by linarith), Real.zero_rpow hq.ne',
      add_zero]
  · rw [abs_of_neg hx, max_eq_right hx.le, max_eq_left (by linarith), Real.zero_rpow hq.ne',
      zero_add]

private lemma integrable_of_nonneg_rpow_integrable {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {g : Ω → ℝ} {q : ℝ} (hq : 1 ≤ q)
    (hg_meas : Measurable g) (hg_nn : ∀ ω, 0 ≤ g ω)
    (hg_int : Integrable (fun ω ↦ (g ω) ^ q) μ) :
    Integrable g μ := by
  refine ((integrable_const (1 : ℝ)).add hg_int).mono' hg_meas.aestronglyMeasurable
    (ae_of_all _ fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (hg_nn ω), Pi.add_apply]
  rcases le_or_gt (g ω) 1 with hle | hgt
  · linarith [Real.rpow_nonneg (hg_nn ω) q]
  · linarith [show g ω ≤ (g ω) ^ q by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hgt.le hq]

private lemma finite_prefix_vplus_rpow_le (p : ℕ → unitInterval) (n : ℕ)
    {f : (ℕ → Bool) → ℝ} {M q : ℝ} (hq : 2 ≤ q) (hf : Measurable f) (hf_bdd : ∀ ω, |f ω| ≤ M)
    {D : ℕ → (ℕ → Bool) → ℝ} (hD_meas : ∀ k, Measurable (D k)) (hD_nn : ∀ k ω, 0 ≤ D k ω)
    (hD_dev : ∀ k ω b, |f ω - f (setCoord ω k b)| ≤ D k ω)
    (hD_int : ∀ k, Integrable (fun ω ↦ (D k ω) ^ q) (bernoulliProdMeasure p))
    (hD_sum : Summable (fun k : ℕ ↦ (∫ ω, (D k ω) ^ q ∂bernoulliProdMeasure p) ^ (2 / q))) :
    let ν : Fin n → Measure Bool := fun i ↦ bernoulliMeasure true false (p i)
    let Fn : (Fin n → Bool) → ℝ :=
      fun x ↦ ∫ y, f (natSplice n x y) ∂bernoulliProdMeasure (fun m ↦ p (n + m))
    (∫ x, (Real.sqrt (efronSteinVPlus ν Fn x)) ^ q ∂Measure.pi ν) ^ (1 / q) ≤
        Real.sqrt (∑' k : ℕ, (∫ ω, (D k ω) ^ q ∂bernoulliProdMeasure p) ^ (2 / q)) ∧
      (∫ x, (Real.sqrt (efronSteinVPlus ν (-Fn) x)) ^ q ∂Measure.pi ν) ^ (1 / q) ≤
        Real.sqrt (∑' k : ℕ, (∫ ω, (D k ω) ^ q ∂bernoulliProdMeasure p) ^ (2 / q)) := by
  intro ν Fn
  let μ := bernoulliProdMeasure p
  let μHead := bernoulliProdMeasure (fun i : Fin n ↦ p i)
  let μTail := bernoulliProdMeasure (fun m : ℕ ↦ p (n + m))
  have hpi : μHead = Measure.pi ν := bernoulliProdMeasure_eq_pi (fun i : Fin n ↦ p i)
  have hq0 : 0 < q := by linarith
  have hq1 : 1 ≤ q := by linarith
  let r : ℝ := q / 2
  have hr1 : 1 ≤ r := by dsimp [r]; linarith
  have hr0 : 0 < r := by linarith
  let πn : (ℕ → Bool) → (Fin n → Bool) := fun ω i ↦ ω i
  let τn : (ℕ → Bool) → (ℕ → Bool) := fun ω m ↦ ω (n + m)
  have hpair_meas : Measurable (fun ω : ℕ → Bool ↦ (πn ω, τn ω)) :=
    (Measurable.of_eval fun i : Fin n ↦ measurable_pi_apply (i : ℕ)).prodMk
      (Measurable.of_eval fun m ↦ measurable_pi_apply (n + m))
  have hmap_pair : μ.map (fun ω ↦ (πn ω, τn ω)) = μHead.prod μTail :=
    map_prefix_shift_bernoulliProdMeasure p n
  let gi : Fin n → (Fin n → Bool) → ℝ := fun i x ↦ ∫ y, D i.1 (natSplice n x y) ∂μTail
  have hgi_nn : ∀ i x, 0 ≤ gi i x := fun i x ↦
    integral_nonneg fun y ↦ hD_nn i.1 (natSplice n x y)
  have hprodq_all : ∀ i : Fin n, Integrable
      (fun z : (Fin n → Bool) × (ℕ → Bool) ↦ (D i.1 (natSplice n z.1 z.2)) ^ q)
      (μHead.prod μTail) := fun i ↦ by
    rw [← hmap_pair]
    exact (integrable_map_measure
      (((hD_meas i.1).comp (measurable_natSplice n)).pow_const q).aestronglyMeasurable
      hpair_meas.aemeasurable).mpr <|
      (hD_int i.1).congr (ae_of_all _ fun ω ↦ by
        dsimp [Function.comp]; rw [natSplice_prefix_shift n ω])
  have hae_int : ∀ i : Fin n, ∀ᵐ x ∂μHead,
      Integrable (fun y ↦ D i.1 (natSplice n x y)) μTail ∧
        Integrable (fun y ↦ (D i.1 (natSplice n x y)) ^ q) μTail := fun i ↦ by
    have hD1 : Integrable (D i.1) μ :=
      integrable_of_nonneg_rpow_integrable hq1 (hD_meas i.1) (hD_nn i.1) (hD_int i.1)
    have hprod1 : Integrable (fun z : (Fin n → Bool) × (ℕ → Bool) ↦ D i.1 (natSplice n z.1 z.2))
        (μHead.prod μTail) := by
      rw [← hmap_pair]
      exact (integrable_map_measure
        ((hD_meas i.1).comp (measurable_natSplice n)).aestronglyMeasurable
        hpair_meas.aemeasurable).mpr <|
        hD1.congr (ae_of_all _ fun ω ↦ by dsimp [Function.comp]; rw [natSplice_prefix_shift n ω])
    filter_upwards [hprod1.prod_right_ae, (hprodq_all i).prod_right_ae] with _ h1 h2 using ⟨h1, h2⟩
  have hjensen : ∀ i : Fin n, ∫ x, (gi i x) ^ q ∂μHead ≤ ∫ ω, (D i.1 ω) ^ q ∂μ := fun i ↦ by
    have hae_le : ∀ᵐ x ∂μHead, (gi i x) ^ q ≤ ∫ y, (D i.1 (natSplice n x y)) ^ q ∂μTail := by
      filter_upwards [hae_int i] with x ⟨hx1, hxq⟩
      exact (convexOn_rpow hq1).map_integral_le (Real.continuous_rpow_const hq0.le).continuousOn
        isClosed_Ici (ae_of_all _ fun y ↦ hD_nn i.1 (natSplice n x y)) hx1 hxq
    refine (integral_mono_ae Integrable.of_finite Integrable.of_finite hae_le).trans_eq ?_
    rw [← integral_prod _ (hprodq_all i), ← hmap_pair, integral_map hpair_meas.aemeasurable
      (by rw [hmap_pair]; exact (hprodq_all i).aestronglyMeasurable)]
    exact integral_congr_ae (ae_of_all _ fun ω ↦ by dsimp only; rw [natSplice_prefix_shift n ω])
  have hminkowski : (∫ x, (∑ i : Fin n, (gi i x) ^ 2) ^ r ∂μHead) ^ (1 / r) ≤
      ∑' k : ℕ, (∫ ω, (D k ω) ^ q ∂μ) ^ (2 / q) := by
    let p_enn : ℝ≥0∞ := ENNReal.ofReal r
    have hp0 : p_enn ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr hr0
    have hp1 : 1 ≤ p_enn := ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal hr1
    let u : Fin n → (Fin n → Bool) → ℝ := fun i x ↦ (gi i x) ^ 2
    have hsum_lp := lpNorm_sum_le (s := Finset.univ) (f := u) (p := p_enn) (μ := μHead)
      (fun _ _ ↦ MemLp.of_discrete) hp1
    have htoReal : p_enn.toReal = r := ENNReal.toReal_ofReal hr0.le
    have hL : lpNorm (∑ i : Fin n, u i) p_enn μHead =
        (∫ x, (∑ i : Fin n, (gi i x) ^ 2) ^ r ∂μHead) ^ (1 / r) := by
      rw [lpNorm_eq_integral_norm_rpow_toReal hp0 ENNReal.ofReal_ne_top
        (measurable_of_countable _).aestronglyMeasurable, htoReal, one_div]
      congr 1; refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      dsimp only [u]; rw [Finset.sum_apply,
        Real.norm_of_nonneg (Finset.sum_nonneg fun i _ ↦ sq_nonneg (gi i x))]
    have hR : ∀ i : Fin n, lpNorm (u i) p_enn μHead = (∫ x, (gi i x) ^ q ∂μHead) ^ (2 / q) := by
      intro i
      rw [lpNorm_eq_integral_norm_rpow_toReal hp0 ENNReal.ofReal_ne_top
        (measurable_of_countable _).aestronglyMeasurable, htoReal,
        show r⁻¹ = 2 / q by dsimp [r]; rw [inv_div]]
      congr 1; refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      dsimp only [u]
      rw [Real.norm_of_nonneg (sq_nonneg (gi i x)), ← Real.rpow_natCast (gi i x) 2,
        ← Real.rpow_mul (hgi_nn i x)]
      congr 1; dsimp [r]; ring
    rw [hL, Finset.sum_congr rfl fun i _ ↦ hR i] at hsum_lp
    have hfin_le : ∑ i : Fin n, (∫ ω, (D i.1 ω) ^ q ∂μ) ^ (2 / q) ≤
        ∑' k : ℕ, (∫ ω, (D k ω) ^ q ∂μ) ^ (2 / q) := by
      rw [← Finset.sum_image (f := fun k : ℕ ↦ (∫ ω, (D k ω) ^ q ∂μ) ^ (2 / q))
        (fun _ _ _ _ hij ↦ Fin.ext hij)]
      exact hD_sum.sum_le_tsum _ fun k _ ↦
        Real.rpow_nonneg (integral_nonneg fun ω ↦ Real.rpow_nonneg (hD_nn k ω) q) _
    exact hsum_lp.trans <| (Finset.sum_le_sum fun i _ ↦ Real.rpow_le_rpow
      (integral_nonneg fun x ↦ Real.rpow_nonneg (hgi_nn i x) q) (hjensen i) (by positivity)).trans
      hfin_le
  have hbound_for : ∀ g : (Fin n → Bool) → ℝ,
      (∀ x i b, |g x - g (Function.update x i b)| ≤ |Fn x - Fn (Function.update x i b)|) →
      (∫ x, (Real.sqrt (efronSteinVPlus ν g x)) ^ q ∂Measure.pi ν) ^ (1 / q) ≤
        Real.sqrt (∑' k : ℕ, (∫ ω, (D k ω) ^ q ∂μ) ^ (2 / q)) := by
    intro g hg_diff; rw [← hpi]
    have hv_ae : ∀ᵐ x ∂μHead,
        (Real.sqrt (efronSteinVPlus ν g x)) ^ q ≤ (∑ i : Fin n, (gi i x) ^ 2) ^ r := by
      filter_upwards [ae_all_iff.mpr hae_int] with x hx
      have hv_le : efronSteinVPlus ν g x ≤ ∑ i : Fin n, (gi i x) ^ 2 := by
        rw [efronSteinVPlus_apply]; refine Finset.sum_le_sum fun i _ ↦ ?_
        have hb_le : ∀ b : Bool, (max (g x - g (Function.update x i b)) 0) ^ 2 ≤ (gi i x) ^ 2 := by
          intro b; refine pow_le_pow_left₀ (le_max_right _ _) (max_le ?_ (hgi_nn i x)) 2
          refine (le_abs_self _).trans ((hg_diff x i b).trans ?_)
          have hsub : Fn x - Fn (Function.update x i b) =
              ∫ y, (f (natSplice n x y) - f (setCoord (natSplice n x y) i.1 b)) ∂μTail := by
            dsimp [Fn]
            rw [← integral_sub (integrable_natSplice_slice_of_bdd p n hf hf_bdd x)
              (integrable_natSplice_slice_of_bdd p n hf hf_bdd (Function.update x i b))]
            exact integral_congr_ae (ae_of_all _ fun y ↦ by
              dsimp only; rw [natSplice_update_eq_setCoord])
          have hint_diff : Integrable
              (fun y ↦ f (natSplice n x y) - f (setCoord (natSplice n x y) i.1 b)) μTail :=
            ((integrable_natSplice_slice_of_bdd p n hf hf_bdd x).sub
              (integrable_natSplice_slice_of_bdd p n hf hf_bdd (Function.update x i b))).congr
              (ae_of_all _ fun _ ↦ by dsimp; rw [natSplice_update_eq_setCoord])
          rw [hsub, ← Real.norm_eq_abs]
          exact (norm_integral_le_integral_norm _).trans (integral_mono hint_diff.norm (hx i).1
            fun y ↦ by simpa only [Real.norm_eq_abs] using hD_dev i.1 (natSplice n x y) b)
        exact (integral_mono Integrable.of_finite (integrable_const _) hb_le).trans_eq
          (by rw [integral_const, probReal_univ, one_smul])
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (efronSteinVPlus_nonneg ν g x),
        show 1 / 2 * q = r by dsimp [r]; ring]
      exact Real.rpow_le_rpow (efronSteinVPlus_nonneg ν g x) hv_le hr0.le
    refine (Real.rpow_le_rpow (integral_nonneg fun _ ↦ Real.rpow_nonneg (Real.sqrt_nonneg _) q)
      (integral_mono_ae Integrable.of_finite Integrable.of_finite hv_ae) (by positivity)).trans ?_
    rw [show (∫ x, (∑ i : Fin n, (gi i x) ^ 2) ^ r ∂μHead) ^ (1 / q) =
      ((∫ x, (∑ i : Fin n, (gi i x) ^ 2) ^ r ∂μHead) ^ (1 / r)) ^ (1 / 2 : ℝ) by
        rw [← Real.rpow_mul (integral_nonneg fun x ↦
          Real.rpow_nonneg (Finset.sum_nonneg fun i _ ↦ sq_nonneg (gi i x)) r)]
        congr 1; dsimp [r]; field_simp, Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow (Real.rpow_nonneg (integral_nonneg fun x ↦
      Real.rpow_nonneg (Finset.sum_nonneg fun i _ ↦ sq_nonneg (gi i x)) r) _)
      hminkowski (by positivity)
  refine ⟨hbound_for Fn fun _ _ _ ↦ le_rfl, hbound_for (-Fn) fun x i b ↦ ?_⟩
  simp only [Pi.neg_apply]
  rw [show -Fn x - -Fn (Function.update x i b) = -(Fn x - Fn (Function.update x i b)) by ring,
    abs_neg]

private lemma bernoulliProdMeasure_nat_lp_sub_mean_le (p : ℕ → unitInterval)
    {f : (ℕ → Bool) → ℝ} {M q : ℝ} (hM : 0 ≤ M) (hq : 2 ≤ q)
    (hf : Measurable f) (hf_bdd : ∀ ω, |f ω| ≤ M)
    {D : ℕ → (ℕ → Bool) → ℝ} (hD_meas : ∀ k, Measurable (D k)) (hD_nn : ∀ k ω, 0 ≤ D k ω)
    (hD_dev : ∀ k ω b, |f ω - f (setCoord ω k b)| ≤ D k ω)
    (hD_int : ∀ k, Integrable (fun ω ↦ (D k ω) ^ q) (bernoulliProdMeasure p))
    (hD_sum : Summable (fun k : ℕ ↦ (∫ ω, (D k ω) ^ q ∂bernoulliProdMeasure p) ^ (2 / q))) :
    (∫ ω, |f ω - ∫ ω', f ω' ∂bernoulliProdMeasure p| ^ q ∂bernoulliProdMeasure p) ^ (1 / q) ≤
      2 * Real.sqrt (2 * bblmKappa * q) *
        Real.sqrt (∑' k : ℕ, (∫ ω, (D k ω) ^ q ∂bernoulliProdMeasure p) ^ (2 / q)) := by
  let μ := bernoulliProdMeasure p
  let m : ℝ := ∫ ω', f ω' ∂μ
  have hq0 : 0 < q := by linarith
  have hq1 : 1 ≤ q := by linarith
  have hf_int : Integrable f μ :=
    Integrable.of_bound hf.stronglyMeasurable.aestronglyMeasurable M
      (ae_of_all _ fun ω ↦ by simpa only [Real.norm_eq_abs] using hf_bdd ω)
  have hm_bdd : |m| ≤ M := by
    rw [← Real.norm_eq_abs]
    exact (norm_integral_le_integral_norm f).trans
      ((integral_mono hf_int.norm (integrable_const M) fun ω ↦ by
        simpa only [Real.norm_eq_abs] using hf_bdd ω).trans_eq (by simp))
  let B : ℝ := Real.sqrt (2 * bblmKappa * q) *
    Real.sqrt (∑' k : ℕ, (∫ ω, (D k ω) ^ q ∂μ) ^ (2 / q))
  have hB_nn : 0 ≤ B := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  let πn : ∀ n : ℕ, (ℕ → Bool) → (Fin n → Bool) := fun n ω i ↦ ω i
  let ℱ : Filtration ℕ MeasurableSpace.pi :=
    { seq := fun n ↦ MeasurableSpace.comap (πn n) MeasurableSpace.pi
      mono' := fun k n hkn ↦ by
        change MeasurableSpace.comap (πn k) MeasurableSpace.pi ≤
          MeasurableSpace.comap (πn n) MeasurableSpace.pi
        have hcomp : πn k = (fun (x : Fin n → Bool) (i : Fin k) ↦ x ⟨i.1, lt_of_lt_of_le i.2 hkn⟩)
            ∘ πn n := rfl
        rw [hcomp, ← MeasurableSpace.comap_comp]
        exact MeasurableSpace.comap_mono (Measurable.of_eval fun _ ↦ measurable_pi_apply _).comap_le
      le' := fun n ↦
        (Measurable.of_eval fun i : Fin n ↦ measurable_pi_apply (i : ℕ)).comap_le }
  have hsup_eq : (⨆ n, ℱ n) = MeasurableSpace.pi := by
    refine le_antisymm (iSup_le fun n ↦ ℱ.le n) (iSup_le fun k ↦ ?_)
    have hcomp : (fun ω : ℕ → Bool ↦ ω k) =
        (fun x : Fin (k + 1) → Bool ↦ x ⟨k, Nat.lt_succ_self k⟩) ∘ πn (k + 1) := rfl
    rw [hcomp, ← MeasurableSpace.comap_comp]
    exact (MeasurableSpace.comap_mono (measurable_pi_apply _).comap_le).trans
      (le_iSup (fun n ↦ ℱ n) (k + 1))
  have hftend := hf_int.tendsto_ae_condExp (ℱ := ℱ) (by rw [hsup_eq]; exact hf.stronglyMeasurable)
  let Fn : ∀ n : ℕ, (Fin n → Bool) → ℝ :=
    fun n x ↦ ∫ y, f (natSplice n x y) ∂bernoulliProdMeasure (fun k ↦ p (n + k))
  have hFn_ae : ∀ n, μ[f | ℱ n] =ᵐ[μ] fun ω ↦ Fn n (πn n ω) :=
    fun n ↦ condExp_natPrefix_ae_eq_of_bdd p n hM hf hf_bdd
  have hstep : ∀ n : ℕ, ∫ ω, |Fn n (πn n ω) - m| ^ q ∂μ ≤ (2 * B) ^ q := fun n ↦ by
    let ν : Fin n → Measure Bool := fun i ↦ bernoulliMeasure true false (p i)
    have hπ_meas : Measurable (πn n) := Measurable.of_eval fun i ↦ measurable_pi_apply (i : ℕ)
    have hmap_head : μ.map (πn n) = Measure.pi ν := by
      rw [← bernoulliProdMeasure_eq_pi (fun i : Fin n ↦ p i)]
      dsimp [μ]; rw [bernoulliProdMeasure_def, bernoulliProdMeasure_def]
      exact Measure.map_infinitePi_infinitePi_of_inj Fin.val_injective
    have hm_eq : ∫ x, Fn n x ∂Measure.pi ν = m := by
      rw [← hmap_head, integral_map hπ_meas.aemeasurable
        (by rw [hmap_head]; exact Integrable.of_finite.aestronglyMeasurable),
        ← integral_congr_ae (hFn_ae n), integral_condExp (ℱ.le n)]
    obtain ⟨hv_pos, hv_neg⟩ :=
      finite_prefix_vplus_rpow_le p n hq hf hf_bdd hD_meas hD_nn hD_dev hD_int hD_sum
    have hpos_mes := moment_efronStein_posPart_pi ν hq (measurable_of_countable (Fn n))
      MemLp.of_discrete MemLp.of_discrete
    have hneg_mes := moment_efronStein_posPart_pi ν hq (measurable_of_countable (-Fn n))
      MemLp.of_discrete MemLp.of_discrete
    have hpos_le : (∫ x, (max (Fn n x - m) 0) ^ q ∂Measure.pi ν) ^ (1 / q) ≤ B := by
      rw [hm_eq] at hpos_mes
      exact hpos_mes.trans (mul_le_mul_of_nonneg_left hv_pos (Real.sqrt_nonneg _))
    have hneg_le : (∫ x, (max (-(Fn n x - m)) 0) ^ q ∂Measure.pi ν) ^ (1 / q) ≤ B := by
      have hneg_mean : ∫ y, (-Fn n) y ∂Measure.pi ν = -m := by
        simp only [Pi.neg_apply, integral_neg, hm_eq]
      simp_rw [hneg_mean, show ∀ x, (-Fn n) x - (-m) = -(Fn n x - m) from
        fun x ↦ by simp [Pi.neg_apply]; ring] at hneg_mes
      exact hneg_mes.trans (mul_le_mul_of_nonneg_left hv_neg (Real.sqrt_nonneg _))
    have hpow_of : ∀ {Y : (Fin n → Bool) → ℝ}, (∀ x, 0 ≤ Y x) →
        (∫ x, (Y x) ^ q ∂Measure.pi ν) ^ (1 / q) ≤ B → ∫ x, (Y x) ^ q ∂Measure.pi ν ≤ B ^ q := by
      intro Y hY hle
      have hnn : 0 ≤ ∫ x, (Y x) ^ q ∂Measure.pi ν :=
        integral_nonneg fun x ↦ Real.rpow_nonneg (hY x) q
      simpa only [← Real.rpow_mul hnn, one_div_mul_cancel hq0.ne', Real.rpow_one] using
        Real.rpow_le_rpow (Real.rpow_nonneg hnn _) hle hq0.le
    have h2_le : (2 : ℝ) ≤ (2 : ℝ) ^ q := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (by norm_num) hq1
    have hpush : ∫ ω, |Fn n (πn n ω) - m| ^ q ∂μ =
        ∫ x, |Fn n x - m| ^ q ∂Measure.pi ν := by
      rw [← hmap_head, integral_map hπ_meas.aemeasurable
        (by rw [hmap_head]; exact Integrable.of_finite.aestronglyMeasurable)]
    rw [hpush,
      integral_congr_ae (ae_of_all _ fun x ↦ abs_rpow_eq_add_posPart_rpow hq0 (Fn n x - m)),
      integral_add Integrable.of_finite Integrable.of_finite]
    exact (add_le_add (hpow_of (fun _ ↦ le_max_right _ _) hpos_le)
      (hpow_of (fun _ ↦ le_max_right _ _) hneg_le)).trans <| by
        rw [← two_mul, Real.mul_rpow (by norm_num) hB_nn]
        exact mul_le_mul_of_nonneg_right h2_le (Real.rpow_nonneg hB_nn q)
  have hae_tend : ∀ᵐ ω ∂μ,
      Tendsto (fun n ↦ |Fn n (πn n ω) - m| ^ q) atTop (nhds (|f ω - m| ^ q)) := by
    have hcont : Continuous (fun t : ℝ ↦ |t - m| ^ q) :=
      ((continuous_id.sub continuous_const).abs).rpow_const fun _ ↦ Or.inr hq0.le
    filter_upwards [ae_all_iff.mpr hFn_ae, hftend] with ω hFω hft
    exact (hcont.tendsto (f ω)).comp (hft.congr hFω)
  have hint_tend : Tendsto (fun n ↦ ∫ ω, |Fn n (πn n ω) - m| ^ q ∂μ)
      atTop (nhds (∫ ω, |f ω - m| ^ q ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ (2 * M) ^ q)
      (fun n ↦ ?_) (integrable_const _) (fun n ↦ ae_of_all _ fun ω ↦ ?_) hae_tend
    · have hπ_meas : Measurable (πn n) := Measurable.of_eval fun i ↦ measurable_pi_apply (i : ℕ)
      have hm_n : Measurable (fun ω ↦ |Fn n (πn n ω) - m| ^ q) :=
        (continuous_abs.measurable.comp
          (((measurable_of_countable (Fn n)).comp hπ_meas).sub measurable_const)).pow_const q
      exact hm_n.stronglyMeasurable.aestronglyMeasurable
    · rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) q)]
      refine Real.rpow_le_rpow (abs_nonneg _) ?_ hq0.le
      have hFn_bdd := abs_integral_natSplice_le_of_bdd p n hf hf_bdd (πn n ω)
      have htri := abs_sub (Fn n (πn n ω)) m
      linarith
  have hlim_le : ∫ ω, |f ω - m| ^ q ∂μ ≤ (2 * B) ^ q :=
    le_of_tendsto hint_tend (Eventually.of_forall hstep)
  have hnn : 0 ≤ ∫ ω, |f ω - m| ^ q ∂μ :=
    integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) q
  refine (Real.rpow_le_rpow hnn hlim_le (by positivity)).trans_eq ?_
  rw [← Real.rpow_mul (by positivity), mul_one_div_cancel hq0.ne', Real.rpow_one]
  dsimp [B]; ring

/-- **Countable Bernoulli Moment Efron–Stein Inequality**: for any countable index type $\iota$,
parameter profile $p : \iota \to [0, 1]$, exponent $q \ge 2$, bounded measurable observable
$f : (\iota \to \mathrm{Bool}) \to \mathbb{R}$ ($|f| \le M$), and family of nonnegative measurable
coordinate-difference dominators $D_e$ satisfying $|f(\omega) - f(\omega^{e \leftarrow b})| \le
D_e(\omega)$ with $D_e \in L^q(\mathbb{P}_p)$ and $\sum_{e \in \iota} \|D_e\|_{L^q}^2 < \infty$,
$$\|f - \mathbb{E}_p[f]\|_{L^q(\mathbb{P}_p)} \le 2 \sqrt{2 \kappa q}
  \Bigl(\sum_{e \in \iota} \|D_e\|_{L^q(\mathbb{P}_p)}^2\Bigr)^{1 / 2}.$$ -/
theorem bernoulliProdMeasure_lp_sub_mean_le {ι : Type*} [Countable ι]
    (p : ι → unitInterval) {f : (ι → Bool) → ℝ} {M q : ℝ} (hM : 0 ≤ M) (hq : 2 ≤ q)
    (hf : Measurable f) (hf_bdd : ∀ ω, |f ω| ≤ M)
    {D : ι → (ι → Bool) → ℝ} (hD_meas : ∀ e, Measurable (D e))
    (hD_nn : ∀ e ω, 0 ≤ D e ω)
    (hD_dev : ∀ e ω b, |f ω - f (setCoord ω e b)| ≤ D e ω)
    (hD_int : ∀ e, Integrable (fun ω ↦ (D e ω) ^ q) (bernoulliProdMeasure p))
    (hD_sum : Summable (fun e : ι ↦ (∫ ω, (D e ω) ^ q ∂bernoulliProdMeasure p) ^ (2 / q))) :
    (∫ ω, |f ω - ∫ ω', f ω' ∂bernoulliProdMeasure p| ^ q ∂bernoulliProdMeasure p) ^ (1 / q) ≤
      2 * Real.sqrt (2 * bblmKappa * q) *
        Real.sqrt (∑' e : ι, (∫ ω, (D e ω) ^ q ∂bernoulliProdMeasure p) ^ (2 / q)) := by
  classical
  obtain ⟨φ, hφ⟩ := exists_injective_nat ι
  have hq0 : 0 < q := by linarith
  let pNat : ℕ → unitInterval := Function.extend φ p 0
  have hp_ext : ∀ i : ι, pNat (φ i) = p i := hφ.extend_apply p 0
  let res : (ℕ → Bool) → (ι → Bool) := fun η i ↦ η (φ i)
  have hres_meas : Measurable res := Measurable.of_eval fun i ↦ measurable_pi_apply (φ i)
  have hmap_res : (bernoulliProdMeasure pNat).map res = bernoulliProdMeasure p := by
    rw [bernoulliProdMeasure_def, bernoulliProdMeasure_def]
    simpa only [Function.comp_def, hp_ext] using Measure.map_infinitePi_infinitePi_of_inj
      (P := fun k ↦ bernoulliMeasure true false (pNat k)) hφ
  let D' : ι → (ℕ → Bool) → ℝ := fun i η ↦ D i (res η)
  let DNat : ℕ → (ℕ → Bool) → ℝ := Function.extend φ D' 0
  have hDNat_meas : ∀ k, Measurable (DNat k) := fun k ↦ by
    by_cases hk : ∃ i : ι, φ i = k
    · obtain ⟨i, rfl⟩ := hk; rw [show DNat (φ i) = D' i from hφ.extend_apply D' 0 i]
      exact (hD_meas i).comp hres_meas
    · rw [show DNat k = 0 from Function.extend_apply' _ _ _ hk]; exact measurable_const
  have hDNat_nn : ∀ k η, 0 ≤ DNat k η := fun k η ↦ by
    by_cases hk : ∃ i : ι, φ i = k
    · obtain ⟨i, rfl⟩ := hk; rw [show DNat (φ i) = D' i from hφ.extend_apply D' 0 i]
      exact hD_nn i (res η)
    · rw [show DNat k = 0 from Function.extend_apply' _ _ _ hk]; exact le_rfl
  have hDNat_dev : ∀ k η b, |f (res η) - f (res (setCoord η k b))| ≤ DNat k η := fun k η b ↦ by
    by_cases hk : ∃ i : ι, φ i = k
    · obtain ⟨i, rfl⟩ := hk; rw [show DNat (φ i) = D' i from hφ.extend_apply D' 0 i]
      have hres_upd : res (setCoord η (φ i) b) = setCoord (res η) i b := by
        ext j; by_cases hj : j = i
        · subst hj; simp [res]
        · simp [res, setCoord_of_ne η b (fun h ↦ hj (hφ h)), setCoord_of_ne (res η) b hj]
      rw [hres_upd]; exact hD_dev i (res η) b
    · rw [show DNat k = 0 from Function.extend_apply' _ _ _ hk, Pi.zero_apply,
        show res (setCoord η k b) = res η from funext fun j ↦
          setCoord_of_ne η b (fun h ↦ hk ⟨j, h⟩), sub_self, abs_zero]
  have hDNat_int : ∀ k, Integrable (fun η ↦ (DNat k η) ^ q) (bernoulliProdMeasure pNat) := by
    intro k; by_cases hk : ∃ i : ι, φ i = k
    · obtain ⟨i, rfl⟩ := hk; rw [show DNat (φ i) = D' i from hφ.extend_apply D' 0 i]
      exact (integrable_map_measure ((hD_meas i).pow_const q).aestronglyMeasurable
        hres_meas.aemeasurable).mp (hmap_res.symm ▸ hD_int i)
    · rw [show DNat k = 0 from Function.extend_apply' _ _ _ hk]
      simp only [Pi.zero_apply, Real.zero_rpow hq0.ne']; exact integrable_zero _ _ _
  let a : ι → ℝ := fun e ↦ (∫ ω, (D e ω) ^ q ∂bernoulliProdMeasure p) ^ (2 / q)
  have ha_ext : (fun k : ℕ ↦ (∫ η, (DNat k η) ^ q ∂bernoulliProdMeasure pNat) ^ (2 / q)) =
      Function.extend φ a 0 := by
    ext k; by_cases hk : ∃ i : ι, φ i = k
    · obtain ⟨i, rfl⟩ := hk
      rw [hφ.extend_apply a 0 i, show DNat (φ i) = D' i from hφ.extend_apply D' 0 i]
      dsimp [D', a]; rw [← hmap_res, integral_map hres_meas.aemeasurable
        (by rw [hmap_res]; exact (hD_int i).aestronglyMeasurable)]
    · rw [Function.extend_apply' _ _ _ hk, show DNat k = 0 from Function.extend_apply' _ _ _ hk]
      simp only [Pi.zero_apply, Real.zero_rpow hq0.ne', integral_zero,
        Real.zero_rpow (by positivity : (2 / q) ≠ 0)]
  have hDNat_sum :
      Summable (fun k : ℕ ↦ (∫ η, (DNat k η) ^ q ∂bernoulliProdMeasure pNat) ^ (2 / q)) :=
    ha_ext ▸ (summable_extend_zero hφ).mpr hD_sum
  have hnat := bernoulliProdMeasure_nat_lp_sub_mean_le pNat hM hq (hf.comp hres_meas)
    (fun η ↦ hf_bdd (res η)) hDNat_meas hDNat_nn hDNat_dev hDNat_int hDNat_sum
  have hmean_eq : ∫ η', f (res η') ∂bernoulliProdMeasure pNat =
      ∫ ω', f ω' ∂bernoulliProdMeasure p := by
    rw [← hmap_res, integral_map hres_meas.aemeasurable
      (by rw [hmap_res]; exact hf.aestronglyMeasurable)]
  have hL_eq : ∫ η, |f (res η) - ∫ η', f (res η') ∂bernoulliProdMeasure pNat| ^ q
        ∂bernoulliProdMeasure pNat =
      ∫ ω, |f ω - ∫ ω', f ω' ∂bernoulliProdMeasure p| ^ q ∂bernoulliProdMeasure p := by
    rw [hmean_eq]
    let g : (ι → Bool) → ℝ := fun ω ↦ |f ω - ∫ ω', f ω' ∂bernoulliProdMeasure p| ^ q
    have hg : Measurable g :=
      (continuous_abs.measurable.comp (hf.sub measurable_const)).pow_const q
    change ∫ η, g (res η) ∂bernoulliProdMeasure pNat = ∫ ω, g ω ∂bernoulliProdMeasure p
    rw [← hmap_res, integral_map hres_meas.aemeasurable
      (by rw [hmap_res]; exact hg.aestronglyMeasurable)]
  have hR_eq : ∑' k : ℕ, (∫ η, (DNat k η) ^ q ∂bernoulliProdMeasure pNat) ^ (2 / q) =
      ∑' e : ι, (∫ ω, (D e ω) ^ q ∂bernoulliProdMeasure p) ^ (2 / q) :=
    ha_ext ▸ tsum_extend_zero hφ a
  dsimp only [Function.comp_def] at hnat
  rwa [hL_eq, hR_eq] at hnat

/-- Concrete standard Lean axioms non-vacuity witness on $\mathbb{N} \to \mathrm{Bool}$: at uniform
  density
$p_k = 1 / 2$ and $q = 2$, the two-coordinate sum $f(\omega) = \mathbf{1}_{\omega_0} +
\mathbf{1}_{\omega_1}$ satisfies all hypotheses of `bernoulliProdMeasure_lp_sub_mean_le` with
$M = 2$ and $D_k = \mathbf{1}_{k < 2}$, and achieves strictly positive centered $L^2$ norm
$\|f - \mathbb{E}[f]\|_{L^2} = 1 / \sqrt{2} > 0$. -/
theorem exists_bernoulliProdMeasure_lp_sub_mean_witness :
    ∃ (p : ℕ → unitInterval) (f : (ℕ → Bool) → ℝ) (D : ℕ → (ℕ → Bool) → ℝ),
      Measurable f ∧ (∀ ω, |f ω| ≤ 2) ∧
      (∀ k, Measurable (D k)) ∧ (∀ k ω, 0 ≤ D k ω) ∧
      (∀ k ω b, |f ω - f (setCoord ω k b)| ≤ D k ω) ∧
      (∀ k, Integrable (fun ω ↦ (D k ω) ^ (2 : ℝ)) (bernoulliProdMeasure p)) ∧
      Summable (fun k : ℕ ↦
        (∫ ω, (D k ω) ^ (2 : ℝ) ∂bernoulliProdMeasure p) ^ (2 / (2 : ℝ))) ∧
      0 < (∫ ω, |f ω - ∫ ω', f ω' ∂bernoulliProdMeasure p| ^ (2 : ℝ)
        ∂bernoulliProdMeasure p) ^ (1 / (2 : ℝ)) := by
  let half : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  let p : ℕ → unitInterval := fun _ ↦ half
  let bit : Bool → ℝ := fun b ↦ if b then 1 else 0
  let f : (ℕ → Bool) → ℝ := fun ω ↦ bit (ω 0) + bit (ω 1)
  let D : ℕ → (ℕ → Bool) → ℝ := fun k _ ↦ if k < 2 then 1 else 0
  have hf_meas : Measurable f :=
    ((measurable_of_countable bit).comp (measurable_pi_apply 0)).add
      ((measurable_of_countable bit).comp (measurable_pi_apply 1))
  have hf_bdd : ∀ ω, |f ω| ≤ 2 := fun ω ↦ by
    dsimp [f, bit]; cases ω 0 <;> cases ω 1 <;> norm_num
  have hD_dev : ∀ k ω b, |f ω - f (setCoord ω k b)| ≤ D k ω := fun k ω b ↦ by
    dsimp [f, bit, D]
    by_cases hk0 : k = 0
    · subst hk0; rw [setCoord_same, setCoord_of_ne ω b (by decide : (1 : ℕ) ≠ 0)]
      cases ω 0 <;> cases b <;> norm_num
    · by_cases hk1 : k = 1
      · subst hk1; rw [setCoord_of_ne ω b (by decide : (0 : ℕ) ≠ 1), setCoord_same]
        cases ω 1 <;> cases b <;> norm_num
      · rw [ite_eq_right (by omega : ¬ k < 2), setCoord_of_ne ω b (Ne.symm hk0),
          setCoord_of_ne ω b (Ne.symm hk1), sub_self, abs_zero]
  have hD_sum : Summable (fun k : ℕ ↦
      (∫ ω, (D k ω) ^ (2 : ℝ) ∂bernoulliProdMeasure p) ^ (2 / (2 : ℝ))) := by
    refine summable_of_ne_finset_zero (s := {0, 1}) fun k hk ↦ ?_
    have hnot : ¬ k < 2 := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk; omega
    dsimp [D]; rw [ite_eq_right hnot]; norm_num
  refine ⟨p, f, D, hf_meas, hf_bdd, fun _ ↦ measurable_const,
    fun k _ ↦ by dsimp [D]; split_ifs <;> norm_num, hD_dev,
    fun k ↦ integrable_const ((if k < 2 then (1 : ℝ) else 0) ^ (2 : ℝ)), hD_sum, ?_⟩
  let π2 : (ℕ → Bool) → (Fin 2 → Bool) := fun ω i ↦ ω i
  have hπ2 : Measurable π2 := Measurable.of_eval fun i ↦ measurable_pi_apply (i : ℕ)
  have hmap2 : (bernoulliProdMeasure p).map π2 = bernoulliProdMeasure (fun _ : Fin 2 ↦ half) := by
    dsimp [p]; rw [bernoulliProdMeasure_def, bernoulliProdMeasure_def]
    exact Measure.map_infinitePi_infinitePi_of_inj Fin.val_injective
  let e2 : Bool × Bool ≃ (Fin 2 → Bool) :=
    { toFun := fun q i ↦ if i.1 = 0 then q.1 else q.2
      invFun := fun x ↦ (x 0, x 1)
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun x ↦ funext fun ⟨i, hi⟩ ↦ by
        rcases i with _ | _ | i <;> [rfl; rfl; omega] }
  let f2 : (Fin 2 → Bool) → ℝ := fun x ↦ bit (x 0) + bit (x 1)
  have hmean : ∫ ω', f ω' ∂bernoulliProdMeasure p = 1 := by
    change ∫ ω', f2 (π2 ω') ∂bernoulliProdMeasure p = 1
    rw [← integral_map hπ2.aemeasurable Integrable.of_finite.aestronglyMeasurable, hmap2,
      integral_bernoulliProdMeasure_fintype, tsum_fintype, ← e2.sum_comp, Fintype.sum_prod_type,
      Fintype.sum_bool, Fintype.sum_bool]
    norm_num [e2, f2, bit, half, Fin.prod_univ_two]
  let g2 : (Fin 2 → Bool) → ℝ := fun x ↦ |f2 x - 1| ^ (2 : ℝ)
  have hvar : ∫ ω, |f ω - 1| ^ (2 : ℝ) ∂bernoulliProdMeasure p = 1 / 2 := by
    change ∫ ω, g2 (π2 ω) ∂bernoulliProdMeasure p = 1 / 2
    rw [← integral_map hπ2.aemeasurable Integrable.of_finite.aestronglyMeasurable, hmap2,
      integral_bernoulliProdMeasure_fintype, tsum_fintype, ← e2.sum_comp, Fintype.sum_prod_type,
      Fintype.sum_bool, Fintype.sum_bool]
    norm_num [e2, g2, f2, bit, half, Fin.prod_univ_two, Real.rpow_two]
  rw [hmean, hvar]; exact Real.rpow_pos_of_pos (by norm_num) _

end CountableMomentEfronStein

end ProbabilityTheory

/-! ### 2. Incident Edge Sets and Local Cluster-Pattern Sums on $\mathbb{Z}^d$ (standard Lean axioms
  only) -/

namespace SimpleGraph

open Combinatorics.Grid Filter MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal ProbabilityTheory Topology symmDiff

section IncidentEdgesAndLocalPatternSums

/-- The finite set of edges in `intLatticeGraph d` having at least one endpoint in the finite
vertex set $A \subseteq \mathbb{Z}^d$. -/
noncomputable def intLatticeIncidentEdges (d : ℕ) (A : Finset (Fin d → ℤ)) :
    Finset (intLatticeGraph d).edgeSet := by
  classical
  exact (A.biUnion fun x ↦ (intLatticeNeighbors x).image (s(x, ·))).subtype
    (· ∈ (intLatticeGraph d).edgeSet)

/-- Definitional unfolding of `intLatticeIncidentEdges`. -/
theorem intLatticeIncidentEdges_def (d : ℕ) (A : Finset (Fin d → ℤ)) :
    intLatticeIncidentEdges d A = by
      classical
      exact (A.biUnion fun x ↦ (intLatticeNeighbors x).image (s(x, ·))).subtype
        (· ∈ (intLatticeGraph d).edgeSet) := rfl

/-- An edge $e$ of `intLatticeGraph d` belongs to `intLatticeIncidentEdges d A` iff at least one
endpoint of $e$ lies in $A$. -/
@[simp, grind =]
theorem mem_intLatticeIncidentEdges {d : ℕ} {A : Finset (Fin d → ℤ)}
    {e : (intLatticeGraph d).edgeSet} :
    e ∈ intLatticeIncidentEdges d A ↔ ∃ x ∈ A, x ∈ e.1 := by
  classical
  simp only [intLatticeIncidentEdges, Finset.mem_subtype, Finset.mem_biUnion, Finset.mem_image,
    mem_intLatticeNeighbors]
  refine ⟨fun ⟨x, hxA, y, _, hy⟩ ↦ ⟨x, hxA, hy ▸ Sym2.mem_mk_left x y⟩,
    fun ⟨x, hxA, hxe⟩ ↦ ?_⟩
  rcases e with ⟨e, he⟩; dsimp only at hxe ⊢
  refine Sym2.ind (fun a b hxe' he' ↦ ?_) e hxe he
  rcases Sym2.mem_iff.mp hxe' with rfl | rfl
  · exact ⟨x, hxA, b, (intLatticeGraph d).mem_edgeSet.mp he', rfl⟩
  · exact ⟨x, hxA, a, ((intLatticeGraph d).mem_edgeSet.mp he').symm, Sym2.eq_swap⟩

/-- `intLatticeIncidentEdges` is monotone with respect to vertex-finset inclusion. -/
theorem intLatticeIncidentEdges_mono {d : ℕ} {A B : Finset (Fin d → ℤ)} (h : A ⊆ B) :
    intLatticeIncidentEdges d A ⊆ intLatticeIncidentEdges d B := fun _ he ↦ by
  obtain ⟨x, hxA, hxe⟩ := mem_intLatticeIncidentEdges.mp he
  exact mem_intLatticeIncidentEdges.mpr ⟨x, h hxA, hxe⟩

/-- Every finite vertex set $A \subseteq \mathbb{Z}^d$ has at most $2 d |A|$ incident lattice
edges. -/
theorem card_intLatticeIncidentEdges_le (d : ℕ) (A : Finset (Fin d → ℤ)) :
    (intLatticeIncidentEdges d A).card ≤ 2 * d * A.card := by
  classical
  calc
    (intLatticeIncidentEdges d A).card
      ≤ (A.biUnion fun x ↦ (intLatticeNeighbors x).image (s(x, ·))).card := by
        rw [intLatticeIncidentEdges, Finset.card_subtype]; exact Finset.card_filter_le _ _
    _ ≤ ∑ x ∈ A, ((intLatticeNeighbors x).image (s(x, ·))).card := Finset.card_biUnion_le
    _ ≤ ∑ _x ∈ A, (2 * d) := Finset.sum_le_sum fun x _ ↦
        Finset.card_image_le.trans_eq (card_intLatticeNeighbors x)
    _ = 2 * d * A.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]

/-- The closed $\ell_\infty$ ball $B^\infty_r(z)$ in $\mathbb{Z}^d$ has at most
$2 d (2 r + 1)^d$ incident edges. -/
theorem card_intLatticeIncidentEdges_intLInfBall_le {d : ℕ} (z : Fin d → ℤ) (r : ℕ) :
    (intLatticeIncidentEdges d (intLInfBall z r)).card ≤ 2 * d * (2 * r + 1) ^ d :=
  (card_intLatticeIncidentEdges_le d (intLInfBall z r)).trans_eq (by rw [card_intLInfBall])

/-- Spatial sum over $x \in B \subseteq \mathbb{Z}^d$ of indicators that $x$ belongs to the
infinite open cluster `(intLatticeGraph d).uniqueInfBondCluster ω` and $\omega$ satisfies a
site-indexed configuration event $A_x$. -/
noncomputable def localClusterPatternSum (d : ℕ) (B : Finset (Fin d → ℤ))
    (A : (Fin d → ℤ) → Set (intLatticeGraph d).BondConfig)
    (ω : (intLatticeGraph d).BondConfig) : ℝ := by
  classical
  exact ∑ x ∈ B, if x ∈ (intLatticeGraph d).uniqueInfBondCluster ω ∧ ω ∈ A x then 1 else 0

/-- Definitional unfolding of `localClusterPatternSum`. -/
theorem localClusterPatternSum_def (d : ℕ) (B : Finset (Fin d → ℤ))
    (A : (Fin d → ℤ) → Set (intLatticeGraph d).BondConfig)
    (ω : (intLatticeGraph d).BondConfig) :
    localClusterPatternSum d B A ω = by
      classical
      exact ∑ x ∈ B,
        if x ∈ (intLatticeGraph d).uniqueInfBondCluster ω ∧ ω ∈ A x then 1 else 0 := rfl

/-- When each $A_x$ ($x \in B$) is measurable, `localClusterPatternSum d B A` is measurable. -/
theorem measurable_localClusterPatternSum {d : ℕ} {B : Finset (Fin d → ℤ)}
    {A : (Fin d → ℤ) → Set (intLatticeGraph d).BondConfig}
    (hA : ∀ x ∈ B, MeasurableSet (A x)) :
    Measurable (localClusterPatternSum d B A) := by
  classical
  have hEq : localClusterPatternSum d B A =
      fun ω ↦ ∑ x ∈ B,
        ((intLatticeGraph d).bondInfClusterEvent x ∩ A x).indicator
          (1 : (intLatticeGraph d).BondConfig → ℝ) ω := by
    ext ω; rw [localClusterPatternSum_def]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    by_cases h : ω ∈ (intLatticeGraph d).bondInfClusterEvent x ∩ A x <;>
      { simp only [Set.mem_inter_iff, mem_bondInfClusterEvent] at h
        simp [mem_uniqueInfBondCluster, h] }
  rw [hEq]
  exact Finset.measurable_sum B fun x hx ↦
    measurable_one.indicator (((intLatticeGraph d).measurableSet_bondInfClusterEvent x).inter
      (hA x hx))

/-- `localClusterPatternSum` is pointwise nonnegative. -/
theorem localClusterPatternSum_nonneg (d : ℕ) (B : Finset (Fin d → ℤ))
    (A : (Fin d → ℤ) → Set (intLatticeGraph d).BondConfig)
    (ω : (intLatticeGraph d).BondConfig) :
    0 ≤ localClusterPatternSum d B A ω := by
  classical
  rw [localClusterPatternSum_def]; exact Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num

/-- `localClusterPatternSum d B A` is bounded above everywhere by `B.card`. -/
theorem localClusterPatternSum_le_card (d : ℕ) (B : Finset (Fin d → ℤ))
    (A : (Fin d → ℤ) → Set (intLatticeGraph d).BondConfig)
    (ω : (intLatticeGraph d).BondConfig) :
    localClusterPatternSum d B A ω ≤ (B.card : ℝ) := by
  classical
  rw [localClusterPatternSum_def]
  calc
    (∑ x ∈ B, if x ∈ (intLatticeGraph d).uniqueInfBondCluster ω ∧ ω ∈ A x then (1 : ℝ) else 0)
      ≤ ∑ _x ∈ B, (1 : ℝ) := Finset.sum_le_sum fun _ _ ↦ by split_ifs <;> norm_num
    _ = (B.card : ℝ) := by simp

/-- Under any finite measure $\mu$ on `(intLatticeGraph d).BondConfig`, the integral of
`localClusterPatternSum d B A` is the sum of the event measures
$\mu.\mathrm{real}(\{x \in \mathcal{C}_\infty\} \cap A_x)$. -/
theorem integral_localClusterPatternSum {d : ℕ} {B : Finset (Fin d → ℤ)}
    {A : (Fin d → ℤ) → Set (intLatticeGraph d).BondConfig}
    (hA : ∀ x ∈ B, MeasurableSet (A x))
    (μ : Measure (intLatticeGraph d).BondConfig) [IsFiniteMeasure μ] :
    ∫ ω, localClusterPatternSum d B A ω ∂μ =
      ∑ x ∈ B, μ.real ({ω | x ∈ (intLatticeGraph d).uniqueInfBondCluster ω} ∩ A x) := by
  classical
  let E : (Fin d → ℤ) → Set (intLatticeGraph d).BondConfig :=
    fun x ↦ {ω | x ∈ (intLatticeGraph d).uniqueInfBondCluster ω} ∩ A x
  have hmE : ∀ x ∈ B, MeasurableSet (E x) := fun x hx ↦ by
    have hEq : {ω : (intLatticeGraph d).BondConfig |
        x ∈ (intLatticeGraph d).uniqueInfBondCluster ω} =
        (intLatticeGraph d).bondInfClusterEvent x := by
      ext ω; simp [mem_uniqueInfBondCluster, mem_bondInfClusterEvent]
    dsimp only [E]; rw [hEq]
    exact ((intLatticeGraph d).measurableSet_bondInfClusterEvent x).inter (hA x hx)
  let indE : (Fin d → ℤ) → (intLatticeGraph d).BondConfig → ℝ :=
    fun x ↦ (E x).indicator (fun _ ↦ (1 : ℝ))
  have hfun : ∀ ω, localClusterPatternSum d B A ω = ∑ x ∈ B, indE x ω := fun ω ↦ by
    rw [localClusterPatternSum_def]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    by_cases h : ω ∈ E x
    · dsimp only [indE]; rw [Set.indicator_of_mem h]
      exact ite_eq_left (by simpa only [E, Set.mem_inter_iff, Set.mem_ofPred_eq] using h)
    · dsimp only [indE]; rw [Set.indicator_of_notMem h]
      exact ite_eq_right (by simpa only [E, Set.mem_inter_iff, Set.mem_ofPred_eq] using h)
  simp_rw [hfun]
  rw [integral_finsetSum B fun x hx ↦ (integrable_const (1 : ℝ)).indicator (hmE x hx)]
  exact Finset.sum_congr rfl fun x hx ↦ by
    simpa only [indE, smul_eq_mul, mul_one] using integral_indicator_const (1 : ℝ) (hmE x hx)

/-- **Deterministic single-edge sensitivity of `localClusterPatternSum`**: if $B \subseteq
B^\infty_R(0)$ and each $A_x$ ($x \in B$) is invariant under edge updates outside the incident
edges of $B^\infty_{r_{\mathrm{loc}}}(x)$, then modifying any single bond $e$ changes
`localClusterPatternSum d B A` by at most the infinite-cluster flip count inside $B$ plus
$2 (2 r_{\mathrm{loc}} + 1)^d$ when $e$ is incident to $B^\infty_{R + r_{\mathrm{loc}}}(0)$. -/
theorem abs_localClusterPatternSum_sub_setCoord_le {d R r_loc : ℕ}
    {B : Finset (Fin d → ℤ)} (hB : B ⊆ intLInfBall 0 R)
    {A : (Fin d → ℤ) → Set (intLatticeGraph d).BondConfig}
    (hA_loc : ∀ x ∈ B, ∀ ω e b,
      e ∉ intLatticeIncidentEdges d (intLInfBall x r_loc) →
        (setCoord ω e b ∈ A x ↔ ω ∈ A x))
    (e : (intLatticeGraph d).edgeSet) (ω : (intLatticeGraph d).BondConfig) (b : Bool) :
    |localClusterPatternSum d B A ω - localClusterPatternSum d B A (setCoord ω e b)| ≤
      ((((intLatticeGraph d).uniqueInfBondCluster (setCoord ω e true) \
          (intLatticeGraph d).uniqueInfBondCluster (setCoord ω e false)) ∩
            (B : Set (Fin d → ℤ))).ncard : ℝ) +
        if e ∈ intLatticeIncidentEdges d (intLInfBall 0 (R + r_loc)) then
          (2 * (2 * r_loc + 1) ^ d : ℝ)
        else 0 := by
  classical
  let C1 := (intLatticeGraph d).uniqueInfBondCluster (setCoord ω e true)
  let C0 := (intLatticeGraph d).uniqueInfBondCluster (setCoord ω e false)
  let term : (Fin d → ℤ) → (intLatticeGraph d).BondConfig → ℝ :=
    fun x η ↦ if x ∈ (intLatticeGraph d).uniqueInfBondCluster η ∧ η ∈ A x then 1 else 0
  let B_cl : Finset (Fin d → ℤ) := B.filter fun x ↦ x ∈ C1 \ C0
  let B_loc : Finset (Fin d → ℤ) :=
    B.filter fun x ↦ e ∈ intLatticeIncidentEdges d (intLInfBall x r_loc)
  have hncard_cl : ((C1 \ C0) ∩ (B : Set (Fin d → ℤ))).ncard = B_cl.card := by
    rw [show (C1 \ C0) ∩ (B : Set (Fin d → ℤ)) = (B_cl : Set (Fin d → ℤ)) by
      ext x; simp [B_cl, and_comm], Set.ncard_coe_finset]
  have hterm_le : ∀ x ∈ B,
      |term x ω - term x (setCoord ω e b)| ≤
        (if x ∈ C1 \ C0 then (1 : ℝ) else 0) +
          (if e ∈ intLatticeIncidentEdges d (intLInfBall x r_loc) then (1 : ℝ) else 0) := by
    intro x hx; by_cases hcl : x ∈ C1 \ C0
    · have h1 : |term x ω - term x (setCoord ω e b)| ≤ 1 := by
        dsimp [term]; split_ifs <;> norm_num
      have h2 : 0 ≤ if e ∈ intLatticeIncidentEdges d (intLInfBall x r_loc) then (1 : ℝ) else 0 := by
        split_ifs <;> norm_num
      rw [ite_eq_left hcl]; linarith
    · by_cases hloc : e ∈ intLatticeIncidentEdges d (intLInfBall x r_loc)
      · rw [ite_eq_right hcl, ite_eq_left hloc, zero_add]; dsimp [term]; split_ifs <;> norm_num
      · rw [ite_eq_right hcl, ite_eq_right hloc, add_zero]
        have hA_iff := hA_loc x hx ω e b hloc
        have hC_iff : (x ∈ (intLatticeGraph d).uniqueInfBondCluster ω) ↔
            (x ∈ (intLatticeGraph d).uniqueInfBondCluster (setCoord ω e b)) := by
          have hsub : C0 ⊆ C1 := fun v hv ↦
            hv.mono ((intLatticeGraph d).bondCluster_mono v
              (setCoord_mono_right ω e (Bool.false_le true)))
          nth_rw 1 [← setCoord_self ω e]
          cases ω e <;> cases b
          · rfl
          · exact ⟨fun h0 ↦ hsub h0, fun h1 ↦ by_contra fun h0 ↦ hcl ⟨h1, h0⟩⟩
          · exact ⟨fun h1 ↦ by_contra fun h0 ↦ hcl ⟨h1, h0⟩, fun h0 ↦ hsub h0⟩
          · rfl
        have hterm_eq : term x ω = term x (setCoord ω e b) := by
          dsimp [term]; by_cases h : x ∈ (intLatticeGraph d).uniqueInfBondCluster ω ∧ ω ∈ A x
          · rw [ite_eq_left h, ite_eq_left ⟨hC_iff.mp h.1, hA_iff.mpr h.2⟩]
          · rw [ite_eq_right h, ite_eq_right (fun h' ↦ h ⟨hC_iff.mpr h'.1, hA_iff.mp h'.2⟩)]
        rw [hterm_eq, sub_self, abs_zero]
  have hBloc_bound : (B_loc.card : ℝ) ≤
      if e ∈ intLatticeIncidentEdges d (intLInfBall 0 (R + r_loc)) then
        (2 * (2 * r_loc + 1) ^ d : ℝ)
      else 0 := by
    split_ifs with he_big
    · obtain ⟨u, v, huv⟩ : ∃ u v : Fin d → ℤ, e.1 = s(u, v) :=
        Sym2.ind (fun u v ↦ ⟨u, v, rfl⟩) e.1
      have hsub : B_loc ⊆ intLInfBall u r_loc ∪ intLInfBall v r_loc := fun x hx ↦ by
        obtain ⟨_, he_x⟩ := Finset.mem_filter.mp hx
        obtain ⟨y, hy_ball, hye⟩ := mem_intLatticeIncidentEdges.mp he_x
        rw [huv, Sym2.mem_iff] at hye
        have hxy : intLInfDist y x ≤ r_loc := intLInfDist_comm x y ▸ mem_intLInfBall.mp hy_ball
        rcases hye with rfl | rfl
        · exact Finset.mem_union_left _ (mem_intLInfBall.mpr hxy)
        · exact Finset.mem_union_right _ (mem_intLInfBall.mpr hxy)
      exact_mod_cast (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans_eq
        (by rw [card_intLInfBall, card_intLInfBall]; omega))
    · have hempty : B_loc = ∅ := by
        refine Finset.eq_empty_iff_forall_notMem.mpr fun x hx ↦ he_big ?_
        obtain ⟨hxB, he_x⟩ := Finset.mem_filter.mp hx
        obtain ⟨y, hy_ball, hye⟩ := mem_intLatticeIncidentEdges.mp he_x
        exact mem_intLatticeIncidentEdges.mpr ⟨y, mem_intLInfBall.mpr
          ((intLInfDist_triangle 0 x y).trans
            (Nat.add_le_add (mem_intLInfBall.mp (hB hxB)) (mem_intLInfBall.mp hy_ball))), hye⟩
      simp [hempty]
  rw [localClusterPatternSum_def, localClusterPatternSum_def, ← Finset.sum_sub_distrib, hncard_cl]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hterm_le).trans ?_)
  rw [Finset.sum_add_distrib, Finset.sum_boole, Finset.sum_boole]
  exact add_le_add le_rfl hBloc_bound

end IncidentEdgesAndLocalPatternSums

end SimpleGraph
