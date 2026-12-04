module

public import PaperLib.Dynamics.IteratedFunctionSystem.RandomIteration
public import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Convex
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Ergodic Theory of Average-Contractive Random Iterated Function Systems

This module establishes the quenched Birkhoff ergodic theorem for average-contractive random
iterated function systems (`PaperLib.Dynamics.IteratedFunctionSystem.RandomIteration`) and
instantiates the complete theory on a concrete two-branch dyadic affine system on `[0, 1]`:
1. **Forward random orbits and quenched Birkhoff ergodic theorem**: `Dynamics.iifsRandomOrbit`,
   Poisson's equation for the transfer operator on Lipschitz observables, pairwise orthogonal
   martingale differences in $L^2(p^{\otimes \mathbb{N}})$, Borel–Cantelli concentration along
   square times, and `Dynamics.tendsto_birkhoffAverage_iifsRandomOrbit` for arbitrary continuous
   observables via Moreau–Yosida infimal-convolution approximation.
2. **Concrete dyadic affine system on `[0, 1]`**: `Dynamics.dyadicUnitIFS`,
   `Dynamics.dyadicFairBernoulli`, verification of average contractivity, diameter-diminishing
   property, attractor identification `Dynamics.ajsAttractor_dyadicUnitIFS`, coincidence of the
   Mendivil and Arbieto–Junqueira–Santiago measures, support equality, and ergodic convergence.

## Main declarations

- `Dynamics.iifsRandomOrbit`, `Dynamics.tendsto_birkhoffAverage_iifsRandomOrbit`,
  `Dynamics.tendsto_birkhoffAverage_iifsRandomOrbit_of_lipschitzWith`
- `Dynamics.dyadicUnitIFS`, `Dynamics.dyadicFairBernoulli`,
  `Dynamics.isContractiveOnAverageWith_dyadicUnitIFS`,
  `Dynamics.isDiameterDiminishing_dyadicUnitIFS`, `Dynamics.ajsAttractor_dyadicUnitIFS`,
  `Dynamics.mendivilHutchinsonMeasure_eq_ajsHutchinsonMeasure_dyadicUnitIFS`,
  `Dynamics.support_dyadicUnitHutchinsonMeasure`, `Dynamics.tendsto_birkhoffAverage_dyadicUnitIFS`
-/

noncomputable section

open BoundedContinuousFunction Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace Dynamics

/-! ### Quenched Birkhoff Ergodic Theorem for Average-Contractive Systems -/

section ErgodicTheorem

/-- Forward random orbit $X_0(\gamma, x) = x$, $X_{m+1}(\gamma, x) = \psi_{\gamma_m}(X_m(\gamma,
x))$ along $\gamma : \mathbb{N} \to \Theta$. -/
@[expose] public def iifsRandomOrbit {Θ X : Type*} (ψ : Θ → X → X) (γ : ℕ → Θ) (x : X) : ℕ → X
  | 0 => x
  | m + 1 => ψ (γ m) (iifsRandomOrbit ψ γ x m)

public lemma iifsRandomOrbit_def {Θ X : Type*} (ψ : Θ → X → X) (γ : ℕ → Θ) (x : X) :
    iifsRandomOrbit ψ γ x = Nat.rec x (fun m y ↦ ψ (γ m) y) := by
  ext m
  induction m with
  | zero => rfl
  | succ m ih => simpa [iifsRandomOrbit] using congrArg (ψ (γ m)) ih

@[simp, grind =]
public lemma iifsRandomOrbit_zero {Θ X : Type*} (ψ : Θ → X → X) (γ : ℕ → Θ) (x : X) :
    iifsRandomOrbit ψ γ x 0 = x := rfl

@[simp, grind =]
public lemma iifsRandomOrbit_succ {Θ X : Type*} (ψ : Θ → X → X) (γ : ℕ → Θ) (x : X) (m : ℕ) :
    iifsRandomOrbit ψ γ x (m + 1) = ψ (γ m) (iifsRandomOrbit ψ γ x m) := rfl

private lemma continuous_iifsRandomOrbit {Θ X : Type*} [TopologicalSpace Θ] [TopologicalSpace X]
    {ψ : Θ → X → X} (hcont : Continuous (Function.uncurry ψ)) (x : X) (m : ℕ) :
    Continuous (fun γ : ℕ → Θ ↦ iifsRandomOrbit ψ γ x m) := by
  induction m with
  | zero => exact continuous_const
  | succ m ih => exact hcont.comp ((continuous_apply m).prodMk ih)

private lemma iifsRandomOrbit_eq_of_lt {Θ X : Type*} (ψ : Θ → X → X) {γ γ' : ℕ → Θ} (x : X)
    {m : ℕ} (h : ∀ j < m, γ j = γ' j) :
    iifsRandomOrbit ψ γ x m = iifsRandomOrbit ψ γ' x m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [iifsRandomOrbit_succ, iifsRandomOrbit_succ, h m (Nat.lt_succ_self m),
      ih fun j hj ↦ h j (Nat.lt_succ_of_lt hj)]

private lemma continuous_iterate_iifsTransferOp {Θ X : Type*} [TopologicalSpace Θ]
    [MeasurableSpace Θ] [OpensMeasurableSpace Θ] [MetricSpace X] [CompactSpace X]
    {ψ : Θ → X → X} (hcont : Continuous (Function.uncurry ψ)) (p : ProbabilityMeasure Θ)
    {f : X → ℝ} (hf : Continuous f) (k : ℕ) :
    Continuous ((iifsTransferOp ψ p)^[k] f) := by
  induction k with
  | zero => exact hf
  | succ k ih => exact Function.iterate_succ_apply' _ k f ▸ continuous_iifsTransferOp hcont p ih

private lemma integral_iterate_iifsTransferOp {Θ X : Type*} [TopologicalSpace Θ]
    [MeasurableSpace Θ] [OpensMeasurableSpace Θ] [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] {ψ : Θ → X → X} (hcont : Continuous (Function.uncurry ψ))
    {p : ProbabilityMeasure Θ} {μ : ProbabilityMeasure X}
    (hμ : iifsMarkovOp ψ hcont.measurable p μ = μ) {f : X → ℝ} (hf : Continuous f) (k : ℕ) :
    ∫ y, (iifsTransferOp ψ p)^[k] f y ∂(μ : Measure X) = ∫ y, f y ∂(μ : Measure X) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ← integral_iifsMarkovOp_of_continuous ψ hcont.measurable p μ
      (continuous_iterate_iifsTransferOp hcont p hf k), hμ, ih]

private lemma lipschitzWith_iterate_iifsTransferOp {Θ X : Type*} [TopologicalSpace Θ]
    [CompactSpace Θ] [MeasurableSpace Θ] [OpensMeasurableSpace Θ] [PseudoMetricSpace X]
    {r : ℝ} {ψ : Θ → X → X} (hcont : Continuous (Function.uncurry ψ))
    {p : ProbabilityMeasure Θ} (hc : IsContractiveOnAverageWith r ψ p) {f : X → ℝ}
    (hf : LipschitzWith 1 f) (k : ℕ) :
    LipschitzWith (Real.toNNReal r ^ k) ((iifsTransferOp ψ p)^[k] f) := by
  induction k with
  | zero => simpa using hf
  | succ k ih =>
    rw [Function.iterate_succ_apply', pow_succ, mul_comm]
    exact lipschitzWith_iifsTransferOp hcont hc ih

private lemma norm_iterate_iifsTransferOp_le {Θ X : Type*} [TopologicalSpace Θ] [CompactSpace Θ]
    [MeasurableSpace Θ] [OpensMeasurableSpace Θ] [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] {r : ℝ} {ψ : Θ → X → X}
    (hcont : Continuous (Function.uncurry ψ)) {p : ProbabilityMeasure Θ}
    (hc : IsContractiveOnAverageWith r ψ p) {μ : ProbabilityMeasure X}
    (hμ : iifsMarkovOp ψ hcont.measurable p μ = μ) {g : X → ℝ} (hg : LipschitzWith 1 g)
    (hg0 : ∫ y, g y ∂(μ : Measure X) = 0) (k : ℕ) (y : X) :
    ‖(iifsTransferOp ψ p)^[k] g y‖ ≤ r ^ k * Metric.diam (Set.univ : Set X) := by
  have hint_k : Integrable ((iifsTransferOp ψ p)^[k] g) (μ : Measure X) :=
    (continuous_iterate_iifsTransferOp hcont p hg.continuous k).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  have hint0 : ∫ z, (iifsTransferOp ψ p)^[k] g z ∂(μ : Measure X) = 0 := by
    rw [integral_iterate_iifsTransferOp hcont hμ hg.continuous k, hg0]
  have hsub : (iifsTransferOp ψ p)^[k] g y =
      ∫ z, ((iifsTransferOp ψ p)^[k] g y - (iifsTransferOp ψ p)^[k] g z) ∂(μ : Measure X) := by
    rw [integral_sub (integrable_const _) hint_k, integral_const, hint0]; simp
  rw [Real.norm_eq_abs, hsub]
  refine abs_integral_le_integral_abs.trans ((integral_mono ((integrable_const _).sub hint_k).abs
    (integrable_const (r ^ k * Metric.diam (Set.univ : Set X))) fun z ↦ ?_).trans (by simp))
  have hlip := (lipschitzWith_iterate_iifsTransferOp hcont hc hg k).dist_le_mul y z
  rw [Real.dist_eq, NNReal.coe_pow, Real.coe_toNNReal r hc.nonneg] at hlip
  exact hlip.trans (mul_le_mul_of_nonneg_left (Metric.dist_le_diam_of_mem
    (Bornology.IsBounded.all _) (mem_univ y) (mem_univ z)) (pow_nonneg hc.nonneg k))

private lemma poisson_solution_lipschitz {Θ X : Type*} [TopologicalSpace Θ] [CompactSpace Θ]
    [MeasurableSpace Θ] [OpensMeasurableSpace Θ] [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] {r : ℝ} {ψ : Θ → X → X}
    (hcont : Continuous (Function.uncurry ψ)) {p : ProbabilityMeasure Θ}
    (hc : IsContractiveOnAverageWith r ψ p) {μ : ProbabilityMeasure X}
    (hμ : iifsMarkovOp ψ hcont.measurable p μ = μ) {g : X → ℝ} (hg : LipschitzWith 1 g)
    (hg0 : ∫ y, g y ∂(μ : Measure X) = 0) :
    let u : X → ℝ := fun y ↦ ∑' k : ℕ, (iifsTransferOp ψ p)^[k] g y
    Continuous u ∧ (∀ y : X, |u y| ≤ (∑' k : ℕ, r ^ k * Metric.diam (Set.univ : Set X))) ∧
      (∀ y : X, u y - iifsTransferOp ψ p u y = g y) := by
  let D : ℝ := Metric.diam (Set.univ : Set X)
  let bound : ℕ → ℝ := fun k ↦ r ^ k * D
  have hsum_b : Summable bound := (summable_geometric_of_lt_one hc.nonneg hc.lt_one).mul_right D
  have hnorm : ∀ k y, ‖(iifsTransferOp ψ p)^[k] g y‖ ≤ bound k :=
    norm_iterate_iifsTransferOp_le hcont hc hμ hg hg0
  have hu_cont := continuous_tsum
    (fun k ↦ continuous_iterate_iifsTransferOp hcont p hg.continuous k) hsum_b hnorm
  have hu_bound : ∀ y : X, |∑' k : ℕ, (iifsTransferOp ψ p)^[k] g y| ≤ ∑' k : ℕ, bound k :=
    fun y ↦ (norm_tsum_le_tsum_norm (hsum_b.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      (fun k ↦ hnorm k y))).trans (Summable.tsum_le_tsum (fun k ↦ hnorm k y)
      (hsum_b.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ hnorm k y)) hsum_b)
  refine ⟨hu_cont, hu_bound, fun y ↦ ?_⟩
  have hsum_y := Summable.of_norm_bounded hsum_b (fun k ↦ hnorm k y)
  have hint_k : ∀ k : ℕ, Integrable (fun θ ↦ (iifsTransferOp ψ p)^[k] g (ψ θ y))
      (p : Measure Θ) := fun k ↦
    ((continuous_iterate_iifsTransferOp hcont p hg.continuous k).comp
      (hcont.comp (continuous_id.prodMk continuous_const)))
      |>.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hsum_L : Summable fun k ↦ ∫ θ, ‖(iifsTransferOp ψ p)^[k] g (ψ θ y)‖ ∂(p : Measure Θ) := by
    refine Summable.of_nonneg_of_le (fun k ↦ integral_nonneg fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
      hsum_b
    exact (integral_mono (hint_k k).norm (integrable_const _) (fun θ ↦ hnorm k (ψ θ y))).trans
      (by simp)
  have hL_eq : iifsTransferOp ψ p (fun z ↦ ∑' k : ℕ, (iifsTransferOp ψ p)^[k] g z) y =
      ∑' k : ℕ, (iifsTransferOp ψ p)^[k + 1] g y := by
    rw [iifsTransferOp_apply, ← integral_tsum_of_summable_integral_norm hint_k hsum_L]
    refine tsum_congr fun k ↦ ?_; rw [Function.iterate_succ_apply', iifsTransferOp_apply]
  change (∑' k : ℕ, (iifsTransferOp ψ p)^[k] g y) -
      iifsTransferOp ψ p (fun z ↦ ∑' k : ℕ, (iifsTransferOp ψ p)^[k] g z) y = g y
  rw [hL_eq, hsum_y.tsum_eq_zero_add, Function.iterate_zero_apply]; ring

private lemma integral_martingaleDiff_mul_eq_zero {Θ X : Type*} [TopologicalSpace Θ]
    [CompactSpace Θ] [SecondCountableTopology Θ] [MeasurableSpace Θ] [BorelSpace Θ]
    [MetricSpace X] [CompactSpace X] {ψ : Θ → X → X}
    (hcont : Continuous (Function.uncurry ψ)) (p : ProbabilityMeasure Θ)
    {u : X → ℝ} (hu : Continuous u) (x : X) {m l : ℕ} (hml : m < l) :
    let P : Measure (ℕ → Θ) := Measure.infinitePi (fun _ : ℕ ↦ (p : Measure Θ))
    let D : ℕ → (ℕ → Θ) → ℝ := fun k γ ↦
      u (iifsRandomOrbit ψ γ x (k + 1)) - iifsTransferOp ψ p u (iifsRandomOrbit ψ γ x k)
    ∫ γ, D m γ * D l γ ∂P = 0 := by
  intro P D
  have : Nonempty Θ := p.nonempty
  let θ₀ : Θ := Classical.arbitrary Θ
  have hLu_cont : Continuous (iifsTransferOp ψ p u) := continuous_iifsTransferOp hcont p hu
  let res : (ℕ → Θ) → (Fin (l + 1) → Θ) := fun γ i ↦ γ i
  have hm_res : Measurable res := measurable_pi_iff.2 fun i ↦ measurable_pi_apply (i : ℕ)
  have hres : P.map res = Measure.pi fun _ : Fin (l + 1) ↦ (p : Measure Θ) := by
    refine (Measure.pi_eq fun s hs ↦ ?_).symm
    rw [Measure.map_apply hm_res (.univ_pi hs)]
    let t : ℕ → Set Θ := fun k ↦ if h : k < l + 1 then s ⟨k, h⟩ else Set.univ
    have hpre : res ⁻¹' Set.univ.pi s = Set.pi (Finset.range (l + 1)) t := by
      ext γ; simp only [res, Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left,
        Finset.mem_coe, Finset.mem_range, t]
      exact ⟨fun h k hk ↦ by simp [hk, h ⟨k, hk⟩], fun h i ↦ by simpa [i.2] using h i i.2⟩
    rw [hpre, Measure.infinitePi_pi _ (fun k hk ↦ by
      simp only [Finset.mem_range] at hk; simp only [t, dite_eq_left hk]; exact hs _),
      Finset.prod_range]
    exact Finset.prod_congr rfl fun i _ ↦ by simp only [t, dite_eq_left i.2]
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (l + 1) ↦ Θ) (Fin.last l)
  have he_mp := measurePreserving_piFinSuccAbove
    (fun _ : Fin (l + 1) ↦ (p : Measure Θ)) (Fin.last l)
  let g : Θ × (Fin l → Θ) → (ℕ → Θ) := fun q n ↦
    if h : n < l then q.2 ⟨n, h⟩ else if n = l then q.1 else θ₀
  have hg_cont : Continuous g := by
    refine continuous_pi fun n ↦ ?_
    by_cases hn : n < l
    · simpa only [g, dite_eq_left hn, Function.comp_def] using
        (continuous_apply (⟨n, hn⟩ : Fin l)).comp continuous_snd
    · by_cases hnl : n = l
      · simpa [g, hn, hnl] using continuous_fst
      · simpa [g, hn, hnl] using continuous_const
  have hg_eq : ∀ v : Fin (l + 1) → Θ, ∀ n (hn : n < l + 1), g (e v) n = v ⟨n, hn⟩ := by
    intro v n hn
    rcases lt_or_eq_of_le (Nat.lt_succ_iff.1 hn) with hlt | rfl
    · simp [g, hlt, e, Fin.init]
    · simp [g, e]; rfl
  have hDm_eq : ∀ γ : ℕ → Θ, D m γ = D m (g (e (res γ))) := fun γ ↦ by
    have h1 : ∀ j < m + 1, γ j = g (e (res γ)) j := fun j hj ↦
      (hg_eq (res γ) j (hj.trans_le ((Nat.succ_le_of_lt hml).trans (Nat.le_succ l)))).symm
    have h2 : ∀ j < m, γ j = g (e (res γ)) j := fun j hj ↦ h1 j (hj.trans (Nat.lt_succ_self m))
    simp only [D, iifsRandomOrbit_eq_of_lt ψ x h1, iifsRandomOrbit_eq_of_lt ψ x h2]
  have hDl_eq : ∀ γ : ℕ → Θ, D l γ = u (ψ (e (res γ)).1 (iifsRandomOrbit ψ (g (e (res γ))) x l)) -
      iifsTransferOp ψ p u (iifsRandomOrbit ψ (g (e (res γ))) x l) := fun γ ↦ by
    have h1 : ∀ j < l, γ j = g (e (res γ)) j :=
      fun j hj ↦ (hg_eq (res γ) j (hj.trans (Nat.lt_succ_self l))).symm
    have hX := iifsRandomOrbit_eq_of_lt ψ x h1
    simp only [D, iifsRandomOrbit_succ, hX, e, res]; rfl
  let F : Θ × (Fin l → Θ) → ℝ := fun q ↦
    D m (g q) * (u (ψ q.1 (iifsRandomOrbit ψ (g q) x l)) -
      iifsTransferOp ψ p u (iifsRandomOrbit ψ (g q) x l))
  have hD_cont : ∀ k, Continuous (D k) := fun k ↦
    (hu.comp (continuous_iifsRandomOrbit hcont x (k + 1))).sub
      (hLu_cont.comp (continuous_iifsRandomOrbit hcont x k))
  have hF_cont : Continuous F := ((hD_cont m).comp hg_cont).mul
    ((hu.comp (hcont.comp (continuous_fst.prodMk
      ((continuous_iifsRandomOrbit hcont x l).comp hg_cont)))).sub
      (hLu_cont.comp ((continuous_iifsRandomOrbit hcont x l).comp hg_cont)))
  have hmp_res : MeasurePreserving (e ∘ res) P
      ((p : Measure Θ).prod (Measure.pi fun _ : Fin l ↦ (p : Measure Θ))) :=
    he_mp.comp ⟨hm_res, hres⟩
  have hF_eq : ∫ γ, D m γ * D l γ ∂P =
      ∫ q : Θ × (Fin l → Θ), F q
        ∂((p : Measure Θ).prod (Measure.pi fun _ : Fin l ↦ (p : Measure Θ))) := by
    have hint : ∀ γ, D m γ * D l γ = F (e (res γ)) := fun γ ↦ by rw [hDm_eq γ, hDl_eq γ]
    simp_rw [hint]
    rw [← hmp_res.map_eq, integral_map (e.measurable.comp hm_res).aemeasurable
      hF_cont.measurable.aestronglyMeasurable]; rfl
  rw [hF_eq]
  let Fb : Θ × (Fin l → Θ) →ᵇ ℝ := BoundedContinuousFunction.mkOfCompact ⟨F, hF_cont⟩
  have hf_int : Integrable F
      ((p : Measure Θ).prod (Measure.pi fun _ : Fin l ↦ (p : Measure Θ))) :=
    .of_bound hF_cont.measurable.aestronglyMeasurable ‖Fb‖
      (ae_of_all _ fun q ↦ Fb.norm_coe_le_norm q)
  rw [integral_prod_symm _ hf_int]
  have hzero : ∀ w : Fin l → Θ, ∫ θ : Θ, F (θ, w) ∂(p : Measure Θ) = 0 := by
    intro w
    have hX_const : ∀ θ : Θ, iifsRandomOrbit ψ (g (θ, w)) x l =
        iifsRandomOrbit ψ (g (θ₀, w)) x l :=
      fun θ ↦ iifsRandomOrbit_eq_of_lt ψ x fun j hj ↦ by simp [g, hj]
    have hDm_const : ∀ θ : Θ, D m (g (θ, w)) = D m (g (θ₀, w)) := fun θ ↦ by
      have h1 := iifsRandomOrbit_eq_of_lt ψ x (γ := g (θ, w)) (γ' := g (θ₀, w)) (m := m + 1)
        fun j hj ↦ by simp [g, hj.trans_le hml]
      have h2 := iifsRandomOrbit_eq_of_lt ψ x (γ := g (θ, w)) (γ' := g (θ₀, w)) (m := m)
        fun j hj ↦ by simp [g, hj.trans hml]
      simp only [D, h1, h2]
    let x₀ := iifsRandomOrbit ψ (g (θ₀, w)) x l
    let c := D m (g (θ₀, w))
    have hF_rw : (fun θ : Θ ↦ F (θ, w)) = fun θ ↦ c * (u (ψ θ x₀) - iifsTransferOp ψ p u x₀) := by
      ext θ; simp only [F, hDm_const θ, hX_const θ, c, x₀]
    rw [hF_rw, integral_const_mul]
    have huψ : Integrable (fun θ ↦ u (ψ θ x₀)) (p : Measure Θ) :=
      (hu.comp (hcont.comp (continuous_id.prodMk continuous_const))).integrable_of_hasCompactSupport
        (.of_compactSpace _)
    rw [integral_sub huψ (integrable_const _), integral_const]; simp
  simp [hzero]

private lemma integral_sq_sum_martingaleDiff_le {Θ X : Type*} [TopologicalSpace Θ]
    [CompactSpace Θ] [SecondCountableTopology Θ] [MeasurableSpace Θ] [BorelSpace Θ]
    [MetricSpace X] [CompactSpace X] {ψ : Θ → X → X}
    (hcont : Continuous (Function.uncurry ψ)) (p : ProbabilityMeasure Θ)
    {u : X → ℝ} (hu : Continuous u) {C : ℝ} (hu_b : ∀ y : X, |u y| ≤ C) (x : X)
    (n : ℕ) :
    let P : Measure (ℕ → Θ) := Measure.infinitePi (fun _ : ℕ ↦ (p : Measure Θ))
    let D : ℕ → (ℕ → Θ) → ℝ := fun k γ ↦
      u (iifsRandomOrbit ψ γ x (k + 1)) - iifsTransferOp ψ p u (iifsRandomOrbit ψ γ x k)
    Integrable (fun γ ↦ (∑ m ∈ Finset.range n, D m γ) ^ 2) P ∧
      ∫ γ, (∑ m ∈ Finset.range n, D m γ) ^ 2 ∂P ≤ 4 * C ^ 2 * n := by
  intro P D
  have hLu_cont : Continuous (iifsTransferOp ψ p u) := continuous_iifsTransferOp hcont p hu
  have hLu_b : ∀ y : X, |iifsTransferOp ψ p u y| ≤ C := fun y ↦ by
    have huψ : Integrable (fun θ ↦ u (ψ θ y)) (p : Measure Θ) :=
      (hu.comp (hcont.comp (continuous_id.prodMk continuous_const))).integrable_of_hasCompactSupport
        (.of_compactSpace _)
    rw [iifsTransferOp_apply]
    exact abs_integral_le_integral_abs.trans
      ((integral_mono huψ.abs (integrable_const C) fun θ ↦ hu_b _).trans (by simp))
  have hD_cont : ∀ k, Continuous (D k) := fun k ↦
    (hu.comp (continuous_iifsRandomOrbit hcont x (k + 1))).sub
      (hLu_cont.comp (continuous_iifsRandomOrbit hcont x k))
  have hD_b : ∀ k γ, |D k γ| ≤ 2 * C := fun k γ ↦ by
    have h1 := hu_b (iifsRandomOrbit ψ γ x (k + 1))
    have h2 := hLu_b (iifsRandomOrbit ψ γ x k)
    exact (abs_sub _ _).trans (by linarith)
  have hS_int : Integrable (fun γ ↦ (∑ m ∈ Finset.range n, D m γ) ^ 2) P :=
    ((continuous_finsetSum (Finset.range n) fun k _ ↦ hD_cont k).pow 2)
      |>.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hint_prod : ∀ m l : ℕ, Integrable (fun γ ↦ D m γ * D l γ) P := fun m l ↦
    ((hD_cont m).mul (hD_cont l)).integrable_of_hasCompactSupport (.of_compactSpace _)
  have h_orth : ∀ m l : ℕ, m ≠ l → ∫ γ, D m γ * D l γ ∂P = 0 := fun m l hne ↦ by
    rcases hne.lt_or_gt with hlt | hgt
    · exact integral_martingaleDiff_mul_eq_zero hcont p hu x hlt
    · simpa only [mul_comm (D m _) (D l _)] using
        integral_martingaleDiff_mul_eq_zero hcont p hu x hgt
  refine ⟨hS_int, ?_⟩
  have h_exp : ∀ γ, (∑ m ∈ Finset.range n, D m γ) ^ 2 =
      ∑ m ∈ Finset.range n, ∑ l ∈ Finset.range n, D m γ * D l γ :=
    fun γ ↦ by rw [sq, Finset.sum_mul_sum]
  simp_rw [h_exp]
  rw [integral_finsetSum _ fun m _ ↦ integrable_finsetSum _ fun l _ ↦ hint_prod m l]
  calc ∑ m ∈ Finset.range n, ∫ γ, ∑ l ∈ Finset.range n, D m γ * D l γ ∂P
      = ∑ m ∈ Finset.range n, ∑ l ∈ Finset.range n, ∫ γ, D m γ * D l γ ∂P :=
        Finset.sum_congr rfl fun m _ ↦ integral_finsetSum _ fun l _ ↦ hint_prod m l
    _ = ∑ m ∈ Finset.range n, ∫ γ, D m γ * D m γ ∂P := by
        refine Finset.sum_congr rfl fun m hm ↦ ?_
        rw [Finset.sum_eq_single m (fun l _ hne ↦ h_orth m l hne.symm) (fun hm' ↦ absurd hm hm')]
    _ ≤ ∑ _ ∈ Finset.range n, 4 * C ^ 2 := by
        refine Finset.sum_le_sum fun m _ ↦ ?_
        refine (integral_mono (hint_prod m m) (integrable_const (4 * C ^ 2)) fun γ ↦ ?_).trans
          (by simp)
        have h1 := sq_le_sq' (by linarith [abs_le.1 (hD_b m γ)]) (abs_le.1 (hD_b m γ)).2
        rw [← sq]; linarith
    _ = 4 * C ^ 2 * n := by simp [mul_comm]

private lemma tendsto_birkhoff_of_bounded_sq_ae {Θ : Type*}
    [MeasurableSpace Θ] (p : ProbabilityMeasure Θ) (f : ℕ → (ℕ → Θ) → ℝ)
    {C : ℝ} (hC : 0 ≤ C) (hf_b : ∀ m γ, |f m γ| ≤ C)
    (hsq_int : ∀ n : ℕ, Integrable (fun γ ↦ (∑ m ∈ Finset.range n, f m γ) ^ 2)
      (Measure.infinitePi (fun _ : ℕ ↦ (p : Measure Θ))))
    (hsq_bound : ∀ n : ℕ, ∫ γ, (∑ m ∈ Finset.range n, f m γ) ^ 2
      ∂(Measure.infinitePi (fun _ : ℕ ↦ (p : Measure Θ))) ≤ C ^ 2 * n) :
    ∀ᵐ γ ∂(Measure.infinitePi (fun _ : ℕ ↦ (p : Measure Θ))),
      Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ m ∈ Finset.range n, f m γ) atTop (𝓝 0) := by
  let P : Measure (ℕ → Θ) := Measure.infinitePi (fun _ : ℕ ↦ (p : Measure Θ))
  have h_eps : ∀ j : ℕ, ∀ᵐ γ ∂P, ∀ᶠ k : ℕ in atTop,
      |(((k + 1 : ℕ) ^ 2 : ℝ))⁻¹ * ∑ m ∈ Finset.range ((k + 1) ^ 2), f m γ| < ((j + 1 : ℝ)⁻¹) := by
    intro j
    let ε : ℝ := (j + 1 : ℝ)⁻¹
    have hε : 0 < ε := by positivity
    let E : ℕ → Set (ℕ → Θ) := fun k ↦
      {γ | ε ≤ |(((k + 1 : ℕ) ^ 2 : ℝ))⁻¹ * ∑ m ∈ Finset.range ((k + 1) ^ 2), f m γ|}
    have hE_le : ∀ k : ℕ, P (E k) ≤ ENNReal.ofReal (C ^ 2 / ε ^ 2 * ((k + 1 : ℝ) ^ 2)⁻¹) := by
      intro k
      let N : ℕ := (k + 1) ^ 2
      let T : (ℕ → Θ) → ℝ := fun γ ↦ (N : ℝ)⁻¹ * ∑ m ∈ Finset.range N, f m γ
      have hT_sq : Integrable (fun γ ↦ T γ ^ 2) P := by
        have hm := (hsq_int N).const_mul ((N : ℝ)⁻¹ ^ 2)
        refine hm.congr (ae_of_all _ fun γ ↦ ?_)
        simp only [T, mul_pow]
      have hT_int : ∫ γ, T γ ^ 2 ∂P ≤ C ^ 2 / (k + 1 : ℝ) ^ 2 := by
        have hNpos : (0 : ℝ) < N := by positivity
        have h1 : ∫ γ, T γ ^ 2 ∂P = (N : ℝ)⁻¹ ^ 2 * ∫ γ, (∑ m ∈ Finset.range N, f m γ) ^ 2 ∂P := by
          simp_rw [T, mul_pow]; exact integral_const_mul _ _
        rw [h1]
        calc (N : ℝ)⁻¹ ^ 2 * ∫ γ, (∑ m ∈ Finset.range N, f m γ) ^ 2 ∂P
            ≤ (N : ℝ)⁻¹ ^ 2 * (C ^ 2 * N) := mul_le_mul_of_nonneg_left (hsq_bound N) (by positivity)
          _ = C ^ 2 / N := by field_simp [hNpos.ne']
          _ = C ^ 2 / (k + 1 : ℝ) ^ 2 := by simp [N]
      have hmk := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun γ ↦ sq_nonneg (T γ))
        hT_sq (ε ^ 2)
      have hset : E k = {γ | ε ^ 2 ≤ T γ ^ 2} := by
        ext γ; simp only [E, Set.mem_ofPred_eq]
        have hT_eq : |(((k + 1 : ℕ) ^ 2 : ℝ))⁻¹ * ∑ m ∈ Finset.range ((k + 1) ^ 2), f m γ| =
            |T γ| := by simp [T, N]
        rw [hT_eq, ← sq_abs (T γ)]
        exact (sq_le_sq₀ hε.le (abs_nonneg _)).symm
      rw [hset]
      have hreal : P.real {γ | ε ^ 2 ≤ T γ ^ 2} ≤ C ^ 2 / ε ^ 2 * ((k + 1 : ℝ) ^ 2)⁻¹ := by
        have hpos_sq : 0 < ε ^ 2 := sq_pos_of_pos hε
        have hdiv : P.real {γ | ε ^ 2 ≤ T γ ^ 2} ≤ (C ^ 2 / (k + 1 : ℝ) ^ 2) / ε ^ 2 := by
          rw [le_div_iff₀ hpos_sq, mul_comm]
          exact hmk.trans hT_int
        exact hdiv.trans_eq (by ring)
      calc P {γ | ε ^ 2 ≤ T γ ^ 2}
          = ENNReal.ofReal (P.real {γ | ε ^ 2 ≤ T γ ^ 2}) :=
            (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
        _ ≤ ENNReal.ofReal (C ^ 2 / ε ^ 2 * ((k + 1 : ℝ) ^ 2)⁻¹) := ENNReal.ofReal_le_ofReal hreal
    have hsum : ∑' k : ℕ, P (E k) ≠ ∞ := by
      have h2 : Summable (fun n : ℕ ↦ ((n : ℝ) ^ 2)⁻¹) :=
        (Real.summable_nat_pow_inv (p := 2)).2 (by norm_num)
      have h2' : Summable (fun k : ℕ ↦ ((k + 1 : ℝ) ^ 2)⁻¹) := by
        simpa only [Nat.cast_add, Nat.cast_one] using (summable_nat_add_iff 1).2 h2
      have hnn : Summable (fun k : ℕ ↦ Real.toNNReal (C ^ 2 / ε ^ 2 * ((k + 1 : ℝ) ^ 2)⁻¹)) :=
        (h2'.mul_left (C ^ 2 / ε ^ 2)).toNNReal
      have htop : ∑' k : ℕ, ENNReal.ofReal (C ^ 2 / ε ^ 2 * ((k + 1 : ℝ) ^ 2)⁻¹) ≠ ∞ := by
        simpa only [ENNReal.ofReal] using ENNReal.tsum_coe_ne_top_iff_summable.2 hnn
      exact ne_top_of_le_ne_top htop (tsum_le_tsum hE_le)
    refine (ae_eventually_notMem hsum).mono fun γ hγ ↦ hγ.mono fun k hk ↦ ?_
    exact lt_of_not_ge (by simpa [E] using hk)
  refine (ae_all_iff.2 h_eps).mono fun γ hγ ↦ ?_
  have hsq : Tendsto (fun k : ℕ ↦ (((k + 1 : ℕ) ^ 2 : ℝ))⁻¹ *
      ∑ m ∈ Finset.range ((k + 1) ^ 2), f m γ) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]; intro δ hδ
    obtain ⟨j, hj⟩ := exists_nat_one_div_lt hδ
    obtain ⟨K, hK⟩ := eventually_atTop.1 (hγ j)
    refine ⟨K, fun k hk ↦ ?_⟩
    rw [Real.dist_eq, sub_zero]
    exact (hK k hk).trans (by simpa only [one_div] using hj)
  have hdiff : ∀ n : ℕ, 1 ≤ n → |(n : ℝ)⁻¹ * ∑ m ∈ Finset.range n, f m γ| ≤
      |(((Nat.sqrt n : ℝ) ^ 2))⁻¹ * ∑ m ∈ Finset.range ((Nat.sqrt n) ^ 2), f m γ| +
      (2 : ℝ) * C / (Nat.sqrt n : ℝ) := by
    intro n hn
    set q := Nat.sqrt n
    have hq1 : 1 ≤ q := Nat.sqrt_pos.2 hn
    have hq2 : q ^ 2 ≤ n := Nat.sqrt_le' n
    have hlt : n < (q + 1) ^ 2 := Nat.lt_succ_sqrt' n
    have hsq_eq : (q + 1) ^ 2 = q ^ 2 + 2 * q + 1 := by ring
    have hsub : n - q ^ 2 ≤ 2 * q := by omega
    have hqpos : (0 : ℝ) < q := Nat.cast_pos.2 hq1
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
    have hq2_pos : (0 : ℝ) < (q : ℝ) ^ 2 := by positivity
    have hsplit : ∑ m ∈ Finset.range n, f m γ =
        (∑ m ∈ Finset.range (q ^ 2), f m γ) + (∑ m ∈ Finset.Ico (q ^ 2) n, f m γ) :=
      (Finset.sum_range_add_sum_Ico (fun m ↦ f m γ) hq2).symm
    have htail : |∑ m ∈ Finset.Ico (q ^ 2) n, f m γ| ≤ (2 * q : ℝ) * C :=
      (Finset.abs_sum_le_sum_abs _ _).trans <|
        (Finset.sum_le_sum fun m _ ↦ hf_b m γ).trans <| by
          simpa [Nat.card_Ico] using mul_le_mul_of_nonneg_right (by exact_mod_cast hsub) hC
    have hq2_le_n : ((q : ℝ) ^ 2) ≤ n := by exact_mod_cast hq2
    have hmain : (n : ℝ)⁻¹ * |∑ m ∈ Finset.range (q ^ 2), f m γ| ≤
        ((q : ℝ) ^ 2)⁻¹ * |∑ m ∈ Finset.range (q ^ 2), f m γ| := by gcongr
    have htail_div : (n : ℝ)⁻¹ * |∑ m ∈ Finset.Ico (q ^ 2) n, f m γ| ≤ 2 * C / q :=
      (mul_le_mul_of_nonneg_left htail (inv_nonneg.2 hn_pos.le)).trans
        ((mul_le_mul_of_nonneg_right (inv_anti₀ hq2_pos hq2_le_n)
          (mul_nonneg (by positivity) hC)).trans_eq (by field_simp [hqpos.ne']))
    calc |(n : ℝ)⁻¹ * ∑ m ∈ Finset.range n, f m γ|
        = (n : ℝ)⁻¹ * |∑ m ∈ Finset.range n, f m γ| := by
            rw [abs_mul, abs_of_nonneg (inv_nonneg.2 hn_pos.le)]
      _ ≤ (n : ℝ)⁻¹ * (|∑ m ∈ Finset.range (q ^ 2), f m γ| +
            |∑ m ∈ Finset.Ico (q ^ 2) n, f m γ|) := by
            rw [hsplit]; gcongr; exact abs_add_le _ _
      _ = (n : ℝ)⁻¹ * |∑ m ∈ Finset.range (q ^ 2), f m γ| +
            (n : ℝ)⁻¹ * |∑ m ∈ Finset.Ico (q ^ 2) n, f m γ| := by ring
      _ ≤ ((q : ℝ) ^ 2)⁻¹ * |∑ m ∈ Finset.range (q ^ 2), f m γ| + 2 * C / q :=
            add_le_add hmain htail_div
      _ = |((q : ℝ) ^ 2)⁻¹ * ∑ m ∈ Finset.range (q ^ 2), f m γ| + 2 * C / q := by
            rw [abs_mul, abs_of_nonneg (inv_nonneg.2 hq2_pos.le)]
  have hsqrt_top : Tendsto Nat.sqrt atTop atTop :=
    tendsto_atTop_atTop.2 fun b ↦ ⟨b ^ 2, fun n hn ↦ Nat.le_sqrt'.2 hn⟩
  have hq_shift : Tendsto (fun n : ℕ ↦ |(((Nat.sqrt n : ℝ) ^ 2))⁻¹ *
      ∑ m ∈ Finset.range ((Nat.sqrt n) ^ 2), f m γ|) atTop (𝓝 0) := by
    have h0 := (tendsto_zero_iff_abs_tendsto_zero _).1 hsq
    refine (h0.comp ((tendsto_sub_atTop_nat 1).comp hsqrt_top)).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hq1 : 1 ≤ Nat.sqrt n := Nat.sqrt_pos.2 hn
    simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one, Nat.cast_sub hq1,
      sub_add_cancel, Nat.sub_add_cancel hq1]
  have htail_lim := tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hsqrt_top)
    (a := 2 * C)
  rw [tendsto_zero_iff_abs_tendsto_zero]
  exact squeeze_zero' (Eventually.of_forall fun _ ↦ abs_nonneg _)
    ((eventually_ge_atTop 1).mono fun n hn ↦ hdiff n hn) (by simpa using hq_shift.add htail_lim)

private lemma tendsto_birkhoffAverage_of_lipschitzWith_one {Θ X : Type*} [TopologicalSpace Θ]
    [CompactSpace Θ] [SecondCountableTopology Θ] [MeasurableSpace Θ] [BorelSpace Θ]
    [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    {r : ℝ} {ψ : Θ → X → X} (hcont : Continuous (Function.uncurry ψ))
    {p : ProbabilityMeasure Θ} (hc : IsContractiveOnAverageWith r ψ p)
    {μ : ProbabilityMeasure X} (hμ : iifsMarkovOp ψ hcont.measurable p μ = μ)
    {g : X → ℝ} (hg : LipschitzWith 1 g) (x : X) :
    ∀ᵐ γ ∂(Measure.infinitePi (fun _ : ℕ ↦ (p : Measure Θ))),
      Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ m ∈ Finset.range n, g (iifsRandomOrbit ψ γ x m))
        atTop (𝓝 (∫ y, g y ∂(μ : Measure X))) := by
  let P : Measure (ℕ → Θ) := Measure.infinitePi (fun _ : ℕ ↦ (p : Measure Θ))
  let m₀ : ℝ := ∫ y, g y ∂(μ : Measure X)
  let g₀ : X → ℝ := fun y ↦ g y - m₀
  have hg₀_lip : LipschitzWith 1 g₀ := by
    refine LipschitzWith.of_dist_le_mul fun a b ↦ ?_
    simpa [g₀, Real.dist_eq] using hg.dist_le_mul a b
  have hg₀_int : ∫ y, g₀ y ∂(μ : Measure X) = 0 := by
    rw [integral_sub (hg.continuous.integrable_of_hasCompactSupport (.of_compactSpace _))
      (integrable_const _), integral_const]; simp [m₀]
  obtain ⟨hu_cont, hu_b, hu_poiss⟩ := poisson_solution_lipschitz hcont hc hμ hg₀_lip hg₀_int
  set u : X → ℝ := fun y ↦ ∑' k : ℕ, (iifsTransferOp ψ p)^[k] g₀ y
  set C : ℝ := ∑' k : ℕ, r ^ k * Metric.diam (Set.univ : Set X)
  have hC : 0 ≤ C := tsum_nonneg fun k ↦ mul_nonneg (pow_nonneg hc.nonneg k) Metric.diam_nonneg
  let D : ℕ → (ℕ → Θ) → ℝ := fun k γ ↦
    u (iifsRandomOrbit ψ γ x (k + 1)) - iifsTransferOp ψ p u (iifsRandomOrbit ψ γ x k)
  have hLu_b : ∀ y : X, |iifsTransferOp ψ p u y| ≤ C := fun y ↦ by
    have huψ : Integrable (fun θ ↦ u (ψ θ y)) (p : Measure Θ) :=
      (hu_cont.comp (hcont.comp (continuous_id.prodMk continuous_const)))
        |>.integrable_of_hasCompactSupport (.of_compactSpace _)
    rw [iifsTransferOp_apply]
    exact abs_integral_le_integral_abs.trans
      ((integral_mono huψ.abs (integrable_const C) fun θ ↦ hu_b _).trans (by simp))
  have hD_b : ∀ m γ, |D m γ| ≤ 2 * C := fun m γ ↦ by
    have h1 := hu_b (iifsRandomOrbit ψ γ x (m + 1))
    have h2 := hLu_b (iifsRandomOrbit ψ γ x m)
    exact (abs_sub _ _).trans (by linarith)
  have hsq_all : ∀ n : ℕ,
      Integrable (fun γ ↦ (∑ m ∈ Finset.range n, D m γ) ^ 2) P ∧
        ∫ γ, (∑ m ∈ Finset.range n, D m γ) ^ 2 ∂P ≤ 4 * C ^ 2 * n :=
    fun n ↦ integral_sq_sum_martingaleDiff_le hcont p hu_cont hu_b x n
  have hsq_int : ∀ n : ℕ, Integrable (fun γ ↦ (∑ m ∈ Finset.range n, D m γ) ^ 2) P :=
    fun n ↦ (hsq_all n).1
  have hsq_b' : ∀ n : ℕ, ∫ γ, (∑ m ∈ Finset.range n, D m γ) ^ 2 ∂P ≤ (2 * C) ^ 2 * n :=
    fun n ↦ (hsq_all n).2.trans_eq (by ring)
  refine (tendsto_birkhoff_of_bounded_sq_ae p D (by positivity) hD_b hsq_int hsq_b').mono
    fun γ hγ ↦ ?_
  have htele : ∀ n : ℕ, ∑ m ∈ Finset.range n, g₀ (iifsRandomOrbit ψ γ x m) =
      u x - u (iifsRandomOrbit ψ γ x n) + ∑ m ∈ Finset.range n, D m γ := by
    intro n; induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ, ih]
      have hp := hu_poiss (iifsRandomOrbit ψ γ x n); simp only [D]; linarith
  have hsum_g : ∀ n : ℕ, 1 ≤ n →
      (n : ℝ)⁻¹ * ∑ m ∈ Finset.range n, g (iifsRandomOrbit ψ γ x m) - m₀ =
        (n : ℝ)⁻¹ * (u x - u (iifsRandomOrbit ψ γ x n)) +
        (n : ℝ)⁻¹ * ∑ m ∈ Finset.range n, D m γ := by
    intro n hn; have hn0 : (n : ℝ) ≠ 0 := by positivity
    have hsplit : ∑ m ∈ Finset.range n, g₀ (iifsRandomOrbit ψ γ x m) =
        (∑ m ∈ Finset.range n, g (iifsRandomOrbit ψ γ x m)) - (n : ℝ) * m₀ := by
      simp [g₀, Finset.sum_sub_distrib]
    calc (n : ℝ)⁻¹ * ∑ m ∈ Finset.range n, g (iifsRandomOrbit ψ γ x m) - m₀
        = (n : ℝ)⁻¹ * ((∑ m ∈ Finset.range n, g (iifsRandomOrbit ψ γ x m)) - (n : ℝ) * m₀) := by
            field_simp [hn0]
      _ = (n : ℝ)⁻¹ * ∑ m ∈ Finset.range n, g₀ (iifsRandomOrbit ψ γ x m) := by rw [← hsplit]
      _ = (n : ℝ)⁻¹ * (u x - u (iifsRandomOrbit ψ γ x n)) +
            (n : ℝ)⁻¹ * ∑ m ∈ Finset.range n, D m γ := by rw [htele n, mul_add]
  have hrem_lim : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * (u x - u (iifsRandomOrbit ψ γ x n)))
      atTop (𝓝 0) := by
    rw [tendsto_zero_iff_abs_tendsto_zero]
    refine squeeze_zero (fun _ ↦ abs_nonneg _) (fun n ↦ ?_)
      (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop :
        Tendsto (fun n : ℕ ↦ (2 * C) / (n : ℝ)) atTop (𝓝 0))
    change |(n : ℝ)⁻¹ * (u x - u (iifsRandomOrbit ψ γ x n))| ≤ 2 * C / (n : ℝ)
    rw [abs_mul, abs_of_nonneg (inv_nonneg.2 (Nat.cast_nonneg n)), div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left
      ((abs_sub _ _).trans (by linarith [hu_b x, hu_b (iifsRandomOrbit ψ γ x n)]))
      (inv_nonneg.2 (Nat.cast_nonneg n))
  have hadd_lim : Tendsto (fun n : ℕ ↦
      (n : ℝ)⁻¹ * (u x - u (iifsRandomOrbit ψ γ x n)) +
        (n : ℝ)⁻¹ * ∑ m ∈ Finset.range n, D m γ) atTop (𝓝 0) := by
    simpa only [add_zero] using hrem_lim.add hγ
  have hdiff_lim : Tendsto (fun n : ℕ ↦
      (n : ℝ)⁻¹ * ∑ m ∈ Finset.range n, g (iifsRandomOrbit ψ γ x m) - m₀) atTop (𝓝 0) :=
    hadd_lim.congr' ((eventually_ge_atTop 1).mono fun n hn ↦ (hsum_g n hn).symm)
  simpa only [sub_add_cancel, zero_add] using hdiff_lim.add_const m₀

private lemma tendsto_birkhoffAverage_of_lipschitzWith {Θ X : Type*} [TopologicalSpace Θ]
    [CompactSpace Θ] [SecondCountableTopology Θ] [MeasurableSpace Θ] [BorelSpace Θ]
    [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    {r : ℝ} {ψ : Θ → X → X} (hcont : Continuous (Function.uncurry ψ))
    {p : ProbabilityMeasure Θ} (hc : IsContractiveOnAverageWith r ψ p)
    {μ : ProbabilityMeasure X} (hμ : iifsMarkovOp ψ hcont.measurable p μ = μ)
    {K : ℝ≥0} {g : X → ℝ} (hg : LipschitzWith K g) (x : X) :
    ∀ᵐ γ ∂(Measure.infinitePi (fun _ : ℕ ↦ (p : Measure Θ))),
      Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ m ∈ Finset.range n, g (iifsRandomOrbit ψ γ x m))
        atTop (𝓝 (∫ y, g y ∂(μ : Measure X))) := by
  rcases eq_or_ne K 0 with rfl | hK
  · have hconst : ∀ y : X, g y = g x := fun y ↦ by simpa using hg.dist_le_mul y x
    refine ae_of_all _ fun γ ↦ ?_
    have hint : ∫ y, g y ∂(μ : Measure X) = g x := by simp_rw [hconst]; simp
    rw [hint]
    refine tendsto_const_nhds.congr' ((eventually_ge_atTop 1).mono fun n hn ↦ ?_)
    have hn0 : (n : ℝ) ≠ 0 := by positivity
    simp_rw [hconst]; simp [hn0]
  · have hKpos : 0 < (K : ℝ) := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hK)
    have hg1 : LipschitzWith 1 (fun y ↦ (K : ℝ)⁻¹ * g y) := by
      refine LipschitzWith.of_dist_le_mul fun a b ↦ ?_
      rw [NNReal.coe_one, one_mul, Real.dist_eq, ← mul_sub, abs_mul,
        abs_of_pos (inv_pos.2 hKpos), ← Real.dist_eq]
      exact (mul_le_mul_of_nonneg_left (hg.dist_le_mul a b) (inv_nonneg.2 hKpos.le)).trans_eq
        (inv_mul_cancel_left₀ hKpos.ne' _)
    refine (tendsto_birkhoffAverage_of_lipschitzWith_one hcont hc hμ hg1 x).mono fun γ hγ ↦ ?_
    have hmul := hγ.const_mul (K : ℝ)
    simp_rw [integral_const_mul, mul_inv_cancel_left₀ hKpos.ne'] at hmul
    refine hmul.congr fun n ↦ ?_
    rw [← Finset.mul_sum, ← mul_assoc, mul_comm (K : ℝ) _, mul_assoc,
      mul_inv_cancel_left₀ hKpos.ne']

/-- **Quenched Birkhoff Ergodic Theorem** for average-contractive random iterated function systems
(Elton 1987; Hyong et al. 2005). -/
public theorem tendsto_birkhoffAverage_iifsRandomOrbit {Θ X : Type*} [TopologicalSpace Θ]
    [CompactSpace Θ] [SecondCountableTopology Θ] [MeasurableSpace Θ] [BorelSpace Θ]
    [MetricSpace X] [CompactSpace X] [Nonempty X] [MeasurableSpace X] [BorelSpace X]
    {r : ℝ} {ψ : Θ → X → X} (hcont : Continuous (Function.uncurry ψ))
    {p : ProbabilityMeasure Θ} (hc : IsContractiveOnAverageWith r ψ p)
    {μ : ProbabilityMeasure X} (hμ : iifsMarkovOp ψ hcont.measurable p μ = μ)
    (f : C(X, ℝ)) (x : X) :
    ∀ᵐ γ ∂(Measure.infinitePi (fun _ : ℕ ↦ (p : Measure Θ))),
      Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ m ∈ Finset.range n, f (iifsRandomOrbit ψ γ x m))
        atTop (𝓝 (∫ y, f y ∂(μ : Measure X))) := by
  let g : ℕ → X → ℝ := fun k y ↦ ⨅ z : X, (f z + ((k + 1 : ℕ) : ℝ) * dist y z)
  obtain ⟨M, hM⟩ := isCompact_univ.bddBelow_image f.continuous.continuousOn
  let fb : X →ᵇ ℝ := BoundedContinuousFunction.mkOfCompact f
  have hfb_eq : ∀ w : X, fb w = f w := fun _ ↦ rfl
  have hbdd : ∀ k y, BddBelow (Set.range fun z : X ↦ f z + ((k + 1 : ℕ) : ℝ) * dist y z) :=
    fun k y ↦ ⟨M, by
      rintro _ ⟨z, rfl⟩
      have h1 : M ≤ f z := hM (Set.mem_image_of_mem f (Set.mem_univ z))
      have h2 : (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) * dist y z := by positivity
      linarith⟩
  have hle : ∀ k y, g k y ≤ f y := fun k y ↦ (ciInf_le (hbdd k y) y).trans_eq (by simp)
  have hlip : ∀ k : ℕ, LipschitzWith (k + 1 : ℝ≥0) (g k) := fun k ↦ by
    refine LipschitzWith.of_le_add_mul (k + 1 : ℝ≥0) fun a b ↦ ?_
    rw [← sub_le_iff_le_add]; refine le_ciInf fun z ↦ ?_
    have hz : g k a ≤ f z + ((k + 1 : ℕ) : ℝ) * dist a z := ciInf_le (hbdd k a) z
    have htri := mul_le_mul_of_nonneg_left (dist_triangle a b z)
      (show (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) by positivity)
    have hcast : ((k + 1 : ℝ≥0) : ℝ) = ((k + 1 : ℕ) : ℝ) := by norm_cast
    rw [hcast]; nlinarith
  have happrox : ∀ ε > 0, ∃ k : ℕ, ∀ y : X, |f y - g k y| ≤ ε := fun ε hε ↦ by
    obtain ⟨δ, hδ, hδf⟩ := Metric.uniformContinuous_iff.1
      (CompactSpace.uniformContinuous_of_continuous f.continuous) ε hε
    obtain ⟨k, hk⟩ := exists_nat_gt (2 * ‖fb‖ / δ)
    refine ⟨k, fun y ↦ ?_⟩
    rw [abs_of_nonneg (sub_nonneg.2 (hle k y)), sub_le_iff_le_add]
    have hlower : f y - ε ≤ g k y := by
      refine le_ciInf fun z ↦ ?_
      by_cases hdz : dist y z < δ
      · linarith [(abs_lt.1 (hδf hdz)).2, show (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) * dist y z by positivity]
      · have hdge : δ ≤ dist y z := not_lt.1 hdz
        have hfy := abs_le.1 (by simpa [hfb_eq y] using fb.norm_coe_le_norm y)
        have hfz := abs_le.1 (by simpa [hfb_eq z] using fb.norm_coe_le_norm z)
        have hkpos : 2 * ‖fb‖ < ((k + 1 : ℕ) : ℝ) * δ :=
          (div_lt_iff₀ hδ).1 (hk.trans (by norm_cast; omega))
        have hmul := hkpos.le.trans (mul_le_mul_of_nonneg_left hdge (by positivity))
        linarith
    linarith
  have hae_all : ∀ᵐ γ ∂(Measure.infinitePi (fun _ : ℕ ↦ (p : Measure Θ))), ∀ k : ℕ,
      Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ m ∈ Finset.range n, g k (iifsRandomOrbit ψ γ x m))
        atTop (𝓝 (∫ y, g k y ∂(μ : Measure X))) :=
    ae_all_iff.2 fun k ↦ tendsto_birkhoffAverage_of_lipschitzWith hcont hc hμ (hlip k) x
  refine hae_all.mono fun γ hγ ↦ Metric.tendsto_atTop.2 fun ε hε ↦ ?_
  have hε3 : 0 < ε / 3 := by positivity
  obtain ⟨k, hk⟩ := happrox (ε / 3) hε3
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 (hγ k) (ε / 3) hε3
  refine ⟨max N 1, fun n hn ↦ ?_⟩
  have hn1 : 1 ≤ n := le_trans (le_max_right N 1) hn
  have havg : |(n : ℝ)⁻¹ * ∑ m ∈ Finset.range n, f (iifsRandomOrbit ψ γ x m) -
      (n : ℝ)⁻¹ * ∑ m ∈ Finset.range n, g k (iifsRandomOrbit ψ γ x m)| ≤ ε / 3 := by
    have hn_nonneg : (0 : ℝ) ≤ (n : ℝ)⁻¹ := inv_nonneg.2 (Nat.cast_nonneg n)
    have hn0 : (n : ℝ) ≠ 0 := by positivity
    rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_nonneg hn_nonneg]
    calc (n : ℝ)⁻¹ * |∑ m ∈ Finset.range n,
          (f (iifsRandomOrbit ψ γ x m) - g k (iifsRandomOrbit ψ γ x m))|
        ≤ (n : ℝ)⁻¹ * ∑ m ∈ Finset.range n,
          |f (iifsRandomOrbit ψ γ x m) - g k (iifsRandomOrbit ψ γ x m)| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) hn_nonneg
      _ ≤ (n : ℝ)⁻¹ * ∑ _ ∈ Finset.range n, (ε / 3) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun m _ ↦ hk _) hn_nonneg
      _ = ε / 3 := by simp [hn0]
  have hint_diff : |∫ y, g k y ∂(μ : Measure X) - ∫ y, f y ∂(μ : Measure X)| ≤ ε / 3 := by
    have hf_int : Integrable f (μ : Measure X) :=
      f.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
    have hgk_int : Integrable (g k) (μ : Measure X) :=
      (hlip k).continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
    rw [← integral_sub hgk_int hf_int]
    exact abs_integral_le_integral_abs.trans ((integral_mono (hgk_int.sub hf_int).abs
      (integrable_const (ε / 3)) fun y ↦ by rw [Pi.sub_apply, abs_sub_comm]; exact hk y).trans
      (by simp))
  have hmid := hN n (le_trans (le_max_left N 1) hn)
  rw [Real.dist_eq] at hmid ⊢
  linarith [abs_sub_le ((n : ℝ)⁻¹ * ∑ m ∈ Finset.range n, f (iifsRandomOrbit ψ γ x m))
    ((n : ℝ)⁻¹ * ∑ m ∈ Finset.range n, g k (iifsRandomOrbit ψ γ x m))
    (∫ y, g k y ∂(μ : Measure X)),
    abs_sub_le ((n : ℝ)⁻¹ * ∑ m ∈ Finset.range n, f (iifsRandomOrbit ψ γ x m))
    (∫ y, g k y ∂(μ : Measure X)) (∫ y, f y ∂(μ : Measure X))]

/-- Corollary of `Dynamics.tendsto_birkhoffAverage_iifsRandomOrbit` under branchwise Lipschitz
constants $K(\theta)$ with $\int_\Theta K\,dp < 1$. -/
theorem tendsto_birkhoffAverage_iifsRandomOrbit_of_lipschitzWith {Θ X : Type*}
    [TopologicalSpace Θ] [CompactSpace Θ] [SecondCountableTopology Θ] [MeasurableSpace Θ]
    [BorelSpace Θ] [MetricSpace X] [CompactSpace X] [Nonempty X] [MeasurableSpace X] [BorelSpace X]
    {ψ : Θ → X → X} (hcont : Continuous (Function.uncurry ψ)) {p : ProbabilityMeasure Θ}
    {K : Θ → ℝ≥0} (hK : ∀ θ, LipschitzWith (K θ) (ψ θ))
    (hint : Integrable (fun θ ↦ (K θ : ℝ)) (p : Measure Θ))
    (hlt : (∫ θ, (K θ : ℝ) ∂(p : Measure Θ)) < 1) {μ : ProbabilityMeasure X}
    (hμ : iifsMarkovOp ψ hcont.measurable p μ = μ) (f : C(X, ℝ)) (x : X) :
    ∀ᵐ γ ∂(Measure.infinitePi (fun _ : ℕ ↦ (p : Measure Θ))),
      Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ m ∈ Finset.range n, f (iifsRandomOrbit ψ γ x m))
        atTop (𝓝 (∫ y, f y ∂(μ : Measure X))) :=
  tendsto_birkhoffAverage_iifsRandomOrbit hcont
    (isContractiveOnAverageWith_of_lipschitzWith hcont hK hint hlt) hμ f x

end ErgodicTheorem

/-! ### Part 5: Concrete Dyadic Affine Witness on `[0, 1]` -/

section DyadicWitness

/-- Concrete two-branch dyadic affine IFS on `Set.Icc (0 : ℝ) 1` indexed by `Bool`. -/
def dyadicUnitIFS (b : Bool) (x : Set.Icc (0 : ℝ) 1) : Set.Icc (0 : ℝ) 1 :=
  ⟨(x : ℝ) / 2 + if b then (1 / 2 : ℝ) else 0, by
    have hx := x.2; cases b <;> simp <;> constructor <;> linarith [hx.1, hx.2]⟩

lemma dyadicUnitIFS_def (b : Bool) (x : Set.Icc (0 : ℝ) 1) :
    (dyadicUnitIFS b x : ℝ) = (x : ℝ) / 2 + if b then (1 / 2 : ℝ) else 0 := rfl

@[simp, grind =]
lemma dyadicUnitIFS_false (x : Set.Icc (0 : ℝ) 1) :
    (dyadicUnitIFS false x : ℝ) = (x : ℝ) / 2 := by simp [dyadicUnitIFS_def]

@[simp, grind =]
lemma dyadicUnitIFS_true (x : Set.Icc (0 : ℝ) 1) :
    (dyadicUnitIFS true x : ℝ) = (x : ℝ) / 2 + 1 / 2 := by simp [dyadicUnitIFS_def]

/-- Fair Bernoulli probability measure on `Bool`. -/
def dyadicFairBernoulli : ProbabilityMeasure Bool :=
  ProbabilityMeasure.convexComb (show (1 / 2 : ℝ≥0∞) + 1 / 2 = 1 by rw [ENNReal.add_halves])
    (MeasureTheory.diracProba false) (MeasureTheory.diracProba true)

lemma dyadicFairBernoulli_def :
    dyadicFairBernoulli =
      ProbabilityMeasure.convexComb (show (1 / 2 : ℝ≥0∞) + 1 / 2 = 1 by rw [ENNReal.add_halves])
        (MeasureTheory.diracProba false) (MeasureTheory.diracProba true) := rfl

lemma continuous_uncurry_dyadicUnitIFS : Continuous (Function.uncurry dyadicUnitIFS) := by
  refine Continuous.subtype_mk ?_ _
  have h1 : Continuous (fun q : Bool × Set.Icc (0 : ℝ) 1 ↦ (q.2 : ℝ) / 2) :=
    (continuous_subtype_val.comp continuous_snd).div_const 2
  have h2 : Continuous (fun q : Bool × Set.Icc (0 : ℝ) 1 ↦ if q.1 then (1 / 2 : ℝ) else 0) :=
    (continuous_of_discreteTopology (f := fun b : Bool ↦ if b then (1 / 2 : ℝ) else 0)).comp
      continuous_fst
  exact h1.add h2

instance instIsOpenPosMeasureDyadicFairBernoulli :
    (dyadicFairBernoulli : Measure Bool).IsOpenPosMeasure := by
  refine ⟨fun U _ ⟨b, hb⟩ ↦ ?_⟩
  have hmem : (dyadicFairBernoulli : Measure Bool) {b} = 1 / 2 := by
    rw [dyadicFairBernoulli_def, ProbabilityMeasure.toMeasure_convexComb]; cases b <;> simp
  exact ne_of_gt (lt_of_lt_of_le (by norm_num) (hmem.symm.trans_le
    (measure_mono (Set.singleton_subset_iff.2 hb))))

lemma isHyperbolicIFSWith_dyadicUnitIFS :
    IsHyperbolicIFSWith (1 / 2 : ℝ≥0) dyadicUnitIFS := by
  refine ⟨by norm_num, fun b ↦ LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
  rw [Subtype.dist_eq, Subtype.dist_eq, Real.dist_eq, Real.dist_eq, dyadicUnitIFS_def,
    dyadicUnitIFS_def]
  have heq : ((x : ℝ) / 2 + (if b then (1 / 2 : ℝ) else 0)) -
      ((y : ℝ) / 2 + (if b then (1 / 2 : ℝ) else 0)) = (1 / 2 : ℝ) * ((x : ℝ) - y) := by ring
  rw [heq, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]; norm_num

/-- `Dynamics.dyadicUnitIFS` is contractive on average with factor $1 / 2$ under
`Dynamics.dyadicFairBernoulli`. -/
theorem isContractiveOnAverageWith_dyadicUnitIFS :
    IsContractiveOnAverageWith (1 / 2 : ℝ) dyadicUnitIFS dyadicFairBernoulli := by
  have hK : ∀ b, LipschitzWith (1 / 2 : ℝ≥0) (dyadicUnitIFS b) :=
    isHyperbolicIFSWith_dyadicUnitIFS.lipschitzWith
  have hint_const : (∫ _ : Bool, ((1 / 2 : ℝ≥0) : ℝ) ∂(dyadicFairBernoulli : Measure Bool)) =
      1 / 2 := by
    rw [integral_const, probReal_univ, one_smul]
    norm_num
  have h := isContractiveOnAverageWith_of_lipschitzWith continuous_uncurry_dyadicUnitIFS hK
    (integrable_const _) (by rw [hint_const]; norm_num)
  rwa [hint_const] at h

/-- `Dynamics.dyadicUnitIFS` is diameter-diminishing. -/
theorem isDiameterDiminishing_dyadicUnitIFS : IsDiameterDiminishing dyadicUnitIFS :=
  isHyperbolicIFSWith_dyadicUnitIFS.isDiameterDiminishing

/-- The unique compact attractor of `Dynamics.dyadicUnitIFS` is the entire interval `[0, 1]`. -/
theorem ajsAttractor_dyadicUnitIFS :
    (ajsAttractor dyadicUnitIFS continuous_uncurry_dyadicUnitIFS
      isDiameterDiminishing_dyadicUnitIFS : Set (Set.Icc (0 : ℝ) 1)) = Set.univ := by
  have hU : (⊤ : TopologicalSpace.NonemptyCompacts (Set.Icc (0 : ℝ) 1)) =
      ajsAttractor dyadicUnitIFS continuous_uncurry_dyadicUnitIFS
        isDiameterDiminishing_dyadicUnitIFS := by
    refine eq_ajsAttractor_of_closedHutchinsonOp_eq continuous_uncurry_dyadicUnitIFS
      isDiameterDiminishing_dyadicUnitIFS ?_
    apply TopologicalSpace.NonemptyCompacts.ext
    rw [coe_closedHutchinsonOp]; simp only [TopologicalSpace.NonemptyCompacts.coe_top]
    rw [closure_iUnion_image_eq continuous_uncurry_dyadicUnitIFS isCompact_univ]
    ext x
    simp only [Set.mem_univ, iff_true, Set.mem_iUnion, Set.mem_image]
    by_cases hx : (x : ℝ) ≤ 1 / 2
    · refine ⟨false, ⟨2 * (x : ℝ), mul_nonneg (by norm_num) x.2.1, by linarith⟩, trivial, ?_⟩
      ext; simp
    · have hx' : 1 / 2 < (x : ℝ) := lt_of_not_ge hx
      refine ⟨true, ⟨2 * (x : ℝ) - 1, by linarith, by linarith [x.2.2]⟩, trivial, ?_⟩
      ext; simp; ring
  simpa using congrArg (fun K : TopologicalSpace.NonemptyCompacts (Set.Icc (0 : ℝ) 1) ↦
    (K : Set (Set.Icc (0 : ℝ) 1))) hU.symm

/-- Mendivil's stationary measure and the Arbieto–Junqueira–Santiago Hutchinson measure coincide for
the dyadic affine system on `[0, 1]`. -/
theorem mendivilHutchinsonMeasure_eq_ajsHutchinsonMeasure_dyadicUnitIFS :
    mendivilHutchinsonMeasure continuous_uncurry_dyadicUnitIFS
        isContractiveOnAverageWith_dyadicUnitIFS =
      ajsHutchinsonMeasure dyadicUnitIFS continuous_uncurry_dyadicUnitIFS
        isDiameterDiminishing_dyadicUnitIFS dyadicFairBernoulli :=
  eq_ajsHutchinsonMeasure_of_iifsMarkovOp_eq continuous_uncurry_dyadicUnitIFS
    isDiameterDiminishing_dyadicUnitIFS
    (iifsMarkovOp_mendivilHutchinsonMeasure continuous_uncurry_dyadicUnitIFS
      isContractiveOnAverageWith_dyadicUnitIFS)

/-- The topological support of the stationary dyadic Hutchinson measure equals `[0, 1]`. -/
theorem support_dyadicUnitHutchinsonMeasure :
    ((ajsHutchinsonMeasure dyadicUnitIFS continuous_uncurry_dyadicUnitIFS
        isDiameterDiminishing_dyadicUnitIFS dyadicFairBernoulli :
          ProbabilityMeasure (Set.Icc (0 : ℝ) 1)) : Measure (Set.Icc (0 : ℝ) 1)).support =
      Set.univ := by
  rw [support_ajsHutchinsonMeasure, ajsAttractor_dyadicUnitIFS]

/-- Quenched Birkhoff ergodic convergence for the concrete two-branch dyadic affine system on
`[0, 1]`. -/
theorem tendsto_birkhoffAverage_dyadicUnitIFS (f : C(Set.Icc (0 : ℝ) 1, ℝ))
    (x : Set.Icc (0 : ℝ) 1) :
    ∀ᵐ γ ∂(Measure.infinitePi (fun _ : ℕ ↦ (dyadicFairBernoulli : Measure Bool))),
      Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ m ∈ Finset.range n,
          f (iifsRandomOrbit dyadicUnitIFS γ x m)) atTop
        (𝓝 (∫ y, f y ∂((ajsHutchinsonMeasure dyadicUnitIFS continuous_uncurry_dyadicUnitIFS
          isDiameterDiminishing_dyadicUnitIFS dyadicFairBernoulli :
            ProbabilityMeasure (Set.Icc (0 : ℝ) 1)) : Measure (Set.Icc (0 : ℝ) 1)))) :=
  tendsto_birkhoffAverage_iifsRandomOrbit continuous_uncurry_dyadicUnitIFS
    isContractiveOnAverageWith_dyadicUnitIFS
    (iifsMarkovOp_ajsHutchinsonMeasure continuous_uncurry_dyadicUnitIFS
      isDiameterDiminishing_dyadicUnitIFS dyadicFairBernoulli) f x

end DyadicWitness

end Dynamics
