module

public import PaperLib.Analysis.Approximation.ShallowNetwork.Calculus
public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import TauCeti.Analysis.SpecialFunctions.Hyperbolic

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.OpenPos

/-!
# Linear Independence of Distinct Shallow Ridge Neuron Functions

Establishes linear independence of distinct single-hidden-layer ridge atoms both pointwise on
$\mathbb{R}^d$ (`EuclideanSpace ℝ (Fin d)`) and in $L^2([0, 1]^d)$ (`Lp ℝ 2 (unitCubeVolume d)`),
together with full-measure generic non-degeneracy of neuron parameter tuples:

* `ShallowNetwork.NonDegenNeurons`, `ShallowNetwork.ae_mem_nonDegenNeurons`,
  `ShallowNetwork.nonDegenNeurons_unitNorm_not_proportional`: full Lebesgue measure of
  non-degenerate neuron tuples `(w, θ)` in `(Fin N → EuclideanSpace ℝ (Fin d)) × (Fin N → ℝ)`
  for $d \ge 1$, and non-proportionality for unit-norm directions.
* `ShallowNetwork.linearIndependent_sigmoid_1d`,
  `ShallowNetwork.linearIndependent_ridgeAtom_sigmoid`,
  `ShallowNetwork.linearIndependent_ridgeAtomL2_sigmoid`,
  `ShallowNetwork.linearIndependent_partialWeightL2_sigmoid`: complex-strip analytic continuation
  and pole isolation proving linear independence of distinct `Real.sigmoid` neurons on
  $\mathbb{R}^d$ and in `Lp ℝ 2 (unitCubeVolume d)`.
* `ShallowNetwork.tanh_eq_two_mul_sigmoid_sub_one`,
  `ShallowNetwork.linearIndependent_ridgeAtom_tanh`,
  `ShallowNetwork.linearIndependent_ridgeAtomL2_tanh`,
  `ShallowNetwork.linearIndependent_partialWeightL2_tanh`: affine-scaling reduction transferring
  linear independence to `Real.tanh` neurons on $\mathbb{R}^d$ and in `Lp ℝ 2 (unitCubeVolume d)`.
* `ShallowNetwork.linearIndependent_ridgeAtom_relu`,
  `ShallowNetwork.linearIndependent_ridgeAtomL2_relu_of_inter_openUnitCube`,
  `ShallowNetwork.linearIndependent_partialWeightL2_relu_of_inter_openUnitCube`,
  `ShallowNetwork.witness_relu_not_linearIndependent_unitCube_of_disjoint`: hyperplane
  non-differentiability proving linear independence of pairwise non-proportional `Real.relu`
  neurons on $\mathbb{R}^d$ and in $L^2([0, 1]^d)$ whenever every separating hyperplane intersects
  $(0, 1)^d$, plus a sharpness counterexample when ReLU hyperplanes miss $[0, 1]$.
-/

@[expose] public section
noncomputable section

open Complex Filter MeasureTheory Metric Set Topology
open scoped ENNReal InnerProductSpace

namespace ShallowNetwork

/-! ### Linear Independence of Distinct Shallow Neuron Functions -/

section LinearIndependence

/-- Full-measure non-degenerate neuron parameter set: every direction is nonzero and no two
neurons satisfy `(w_i, θ_i) = ±(w_j, θ_j)` for `i ≠ j`. -/
def NonDegenNeurons (d N : ℕ) :
    Set ((Fin N → EuclideanSpace ℝ (Fin d)) × (Fin N → ℝ)) :=
  {p | (∀ i : Fin N, p.1 i ≠ 0) ∧
    ∀ i j : Fin N, i ≠ j →
      (p.1 i, p.2 i) ≠ (p.1 j, p.2 j) ∧ (p.1 i, p.2 i) ≠ (-p.1 j, -p.2 j)}

/-- Definitional equation for `ShallowNetwork.NonDegenNeurons`. -/
theorem nonDegenNeurons_def (d N : ℕ) :
    NonDegenNeurons d N =
      {p : (Fin N → EuclideanSpace ℝ (Fin d)) × (Fin N → ℝ) |
        (∀ i : Fin N, p.1 i ≠ 0) ∧
        ∀ i j : Fin N, i ≠ j →
          (p.1 i, p.2 i) ≠ (p.1 j, p.2 j) ∧ (p.1 i, p.2 i) ≠ (-p.1 j, -p.2 j)} := rfl

@[simp, grind =] theorem mem_nonDegenNeurons {d N : ℕ}
    {p : (Fin N → EuclideanSpace ℝ (Fin d)) × (Fin N → ℝ)} :
    p ∈ NonDegenNeurons d N ↔ (∀ i : Fin N, p.1 i ≠ 0) ∧
      ∀ i j : Fin N, i ≠ j →
        (p.1 i, p.2 i) ≠ (p.1 j, p.2 j) ∧ (p.1 i, p.2 i) ≠ (-p.1 j, -p.2 j) := Iff.rfl

/-- For `0 < d`, almost every neuron tuple `(w, θ)` belongs to `NonDegenNeurons d N`. -/
theorem ae_mem_nonDegenNeurons {d N : ℕ} (hd : 0 < d) :
    ∀ᵐ p ∂(volume : Measure ((Fin N → EuclideanSpace ℝ (Fin d)) × (Fin N → ℝ))),
      p ∈ NonDegenNeurons d N := by
  have h0_eucl : (volume : Measure (EuclideanSpace ℝ (Fin d))) {0} = 0 := by
    have hpre : ({(0 : EuclideanSpace ℝ (Fin d))}) =
        (@WithLp.ofLp 2 (Fin d → ℝ)) ⁻¹' {(0 : Fin d → ℝ)} := by
      ext x; rw [Set.mem_singleton_iff, Set.mem_preimage, Set.mem_singleton_iff]
      exact WithLp.ext_iff (x := x) (y := 0)
    rw [hpre, (PiLp.volume_preserving_ofLp (Fin d)).measure_preimage
      (MeasurableSet.singleton _).nullMeasurableSet]
    have hbot : (⊥ : Submodule ℝ (Fin d → ℝ)) ≠ ⊤ := fun h ↦ by
      simpa using congrFun (Submodule.eq_top_iff'.mp h 1) ⟨0, hd⟩
    simpa [Submodule.bot_coe] using Measure.addHaar_submodule (volume : Measure (Fin d → ℝ)) ⊥ hbot
  have hw_ae : ∀ i : Fin N,
      ∀ᵐ p ∂(volume : Measure ((Fin N → EuclideanSpace ℝ (Fin d)) × (Fin N → ℝ))),
        p.1 i ≠ 0 := fun i ↦ by
    rw [ae_iff]
    have hset : {p : (Fin N → EuclideanSpace ℝ (Fin d)) × (Fin N → ℝ) | ¬ p.1 i ≠ 0} =
        Set.pi Set.univ (fun j ↦ if j = i then {(0 : EuclideanSpace ℝ (Fin d))} else Set.univ) ×ˢ
          Set.univ := by ext p; simp [Set.mem_pi]
    rw [hset, Measure.volume_eq_prod, Measure.prod_prod, volume_pi_pi,
      Finset.prod_eq_zero (Finset.mem_univ i) (by simp [h0_eucl]), zero_mul]
  have hlin_ae : ∀ (i j : Fin N), i ≠ j → ∀ s : ℝ,
      ∀ᵐ p ∂(volume : Measure ((Fin N → EuclideanSpace ℝ (Fin d)) × (Fin N → ℝ))),
        p.2 i ≠ s * p.2 j := fun i j hij s ↦ by
    rw [ae_iff]
    let L : (Fin N → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj i - s • LinearMap.proj j
    have hker : LinearMap.ker L ≠ ⊤ := fun h ↦ by
      have h1 := LinearMap.mem_ker.mp (Submodule.eq_top_iff'.mp h (Pi.single i 1))
      simp [L, hij.symm] at h1
    have hset : {p : (Fin N → EuclideanSpace ℝ (Fin d)) × (Fin N → ℝ) | ¬ p.2 i ≠ s * p.2 j} =
        Set.univ ×ˢ (LinearMap.ker L : Set (Fin N → ℝ)) := by
      ext p; simp [L, sub_eq_zero, smul_eq_mul]
    rw [hset, Measure.volume_eq_prod, Measure.prod_prod,
      Measure.addHaar_submodule (volume : Measure (Fin N → ℝ)) (LinearMap.ker L) hker, mul_zero]
  refine (eventually_all.mpr hw_ae).and (eventually_all.mpr fun i ↦
    eventually_all.mpr fun j ↦ ?_)
  by_cases hij : i = j
  · exact Eventually.of_forall fun _ h ↦ absurd hij h
  · filter_upwards [hlin_ae i j hij 1, hlin_ae i j hij (-1)] with p h1 h2 _
    exact ⟨fun heq ↦ h1 (by simpa using congrArg Prod.snd heq),
      fun heq ↦ h2 (by simpa using congrArg Prod.snd heq)⟩

/-- Unit-norm non-degenerate neurons are pairwise non-proportional in `ℝ^d × ℝ`. -/
theorem nonDegenNeurons_unitNorm_not_proportional {d N : ℕ}
    {w : Fin N → EuclideanSpace ℝ (Fin d)} {θ : Fin N → ℝ}
    (hp : (w, θ) ∈ NonDegenNeurons d N) (hunit : ∀ i, ‖w i‖ = 1)
    {i j : Fin N} (hij : i ≠ j) (r : ℝ) : (w i, θ i) ≠ (r • w j, r * θ j) := by
  intro heq
  have hr : |r| = 1 := by
    simpa [norm_smul, hunit i, hunit j] using (congrArg (fun x ↦ ‖x.1‖) heq).symm
  rcases eq_or_eq_neg_of_abs_eq hr with rfl | rfl
  · exact (hp.2 i j hij).1 (by simpa using heq)
  · exact (hp.2 i j hij).2 (by simpa using heq)

private noncomputable def momentPoly {d : ℕ} (u : EuclideanSpace ℝ (Fin d)) : Polynomial ℝ :=
  ∑ k : Fin d, Polynomial.C (u k) * Polynomial.X ^ (k : ℕ)

private lemma momentPoly_ne_zero {d : ℕ} {u : EuclideanSpace ℝ (Fin d)} (hu : u ≠ 0) :
    momentPoly u ≠ 0 := by
  have hk : ∃ k : Fin d, u k ≠ 0 := by
    by_contra h; push Not at h; exact hu (by ext k; exact h k)
  obtain ⟨k₀, hk₀⟩ := hk
  intro hz
  have hc : (momentPoly u).coeff k₀ = u k₀ := by
    rw [momentPoly, ← Polynomial.lcoeff_apply, map_sum]
    simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    rw [Finset.sum_eq_single k₀ (fun k _ hk ↦ by simp [Fin.val_injective.ne hk.symm]) (by simp)]
    simp
  rw [hz, Polynomial.coeff_zero] at hc; exact hk₀ hc.symm

private lemma inner_momentCurve {d : ℕ} (u : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    ⟪u, WithLp.toLp 2 (fun k : Fin d ↦ t ^ (k : ℕ))⟫_ℝ = (momentPoly u).eval t := by
  rw [PiLp.inner_apply, momentPoly, ← Polynomial.coe_evalRingHom, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [Polynomial.coe_evalRingHom]; simp [mul_comm _ (t ^ (k : ℕ))]

private lemma exists_inner_ne_zero_and_distinct_pair {d N : ℕ}
    (w : Fin N → EuclideanSpace ℝ (Fin d)) (θ : Fin N → ℝ) (x₀ : EuclideanSpace ℝ (Fin d))
    (hw : ∀ i, w i ≠ 0)
    (hpair : ∀ i j, i ≠ j → (w i, θ i) ≠ (w j, θ j) ∧ (w i, θ i) ≠ (-w j, -θ j)) :
    ∃ v : EuclideanSpace ℝ (Fin d), (∀ i, ⟪w i, v⟫_ℝ ≠ 0) ∧
      (∀ i j, i ≠ j →
        (⟪w i, v⟫_ℝ, ⟪w i, x₀⟫_ℝ + θ i) ≠ (⟪w j, v⟫_ℝ, ⟪w j, x₀⟫_ℝ + θ j) ∧
        (⟪w i, v⟫_ℝ, ⟪w i, x₀⟫_ℝ + θ i) ≠ (-(⟪w j, v⟫_ℝ), -(⟪w j, x₀⟫_ℝ + θ j))) := by
  classical
  let U : Finset (EuclideanSpace ℝ (Fin d)) :=
    (Finset.univ.image w ∪ (Finset.univ.image fun ij : Fin N × Fin N ↦ w ij.1 - w ij.2) ∪
      (Finset.univ.image fun ij : Fin N × Fin N ↦ w ij.1 + w ij.2)).filter (· ≠ 0)
  obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset (U.biUnion fun u ↦ (momentPoly u).roots.toFinset)
  have havoid : ∀ u ∈ U, ⟪u, WithLp.toLp 2 (fun k : Fin d ↦ t ^ (k : ℕ))⟫_ℝ ≠ 0 := by
    intro u hu; rw [inner_momentCurve]; intro hr
    exact ht (Finset.mem_biUnion.mpr ⟨u, hu, Multiset.mem_toFinset.mpr
      ((Polynomial.mem_roots (momentPoly_ne_zero (Finset.mem_filter.mp hu).2)).mpr hr)⟩)
  refine ⟨WithLp.toLp 2 (fun k : Fin d ↦ t ^ (k : ℕ)), fun i ↦ havoid (w i)
    (Finset.mem_filter.mpr ⟨Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_image_of_mem _ (Finset.mem_univ i))), hw i⟩), fun i j hij ↦ ⟨fun heq ↦ ?_,
    fun heq ↦ ?_⟩⟩
  · have hwij : w i = w j := sub_eq_zero.mp (by
      by_contra hne
      apply havoid (w i - w j) (Finset.mem_filter.mpr ⟨Finset.mem_union_left _
        (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(i, j), Finset.mem_univ _, rfl⟩)), hne⟩)
      rw [inner_sub_left, sub_eq_zero]; exact congrArg Prod.fst heq)
    have hθ : θ i = θ j := by
      have h2 : ⟪w i, x₀⟫_ℝ + θ i = ⟪w j, x₀⟫_ℝ + θ j := congrArg Prod.snd heq
      rw [hwij] at h2; linarith
    exact (hpair i j hij).1 (Prod.ext hwij hθ)
  · have hwij : w i = -w j := eq_neg_of_add_eq_zero_left (by
      by_contra hne
      apply havoid (w i + w j) (Finset.mem_filter.mpr ⟨Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨(i, j), Finset.mem_univ _, rfl⟩), hne⟩)
      rw [inner_add_left, add_eq_zero_iff_eq_neg]; exact congrArg Prod.fst heq)
    have hθ : θ i = -θ j := by
      have h2 : ⟪w i, x₀⟫_ℝ + θ i = -(⟪w j, x₀⟫_ℝ + θ j) := congrArg Prod.snd heq
      rw [hwij, inner_neg_left] at h2; linarith
    exact (hpair i j hij).2 (Prod.ext hwij hθ)

/-- One-dimensional linear independence of shifted positive-slope `Real.sigmoid` functions
together with a constant offset on any nonempty open interval `(-ε, ε)`, proved via
complex-strip analytic continuation and pole isolation. -/
theorem linearIndependent_sigmoid_1d {N : ℕ} {C₀ : ℝ} {c a b : Fin N → ℝ} {ε : ℝ}
    (hε : 0 < ε) (ha : ∀ i, 0 < a i) (hinj : Function.Injective fun i ↦ (a i, b i))
    (hsum : ∀ t ∈ Set.Ioo (-ε) ε, C₀ + ∑ i : Fin N, c i * Real.sigmoid (a i * t + b i) = 0) :
    ∀ i, c i = 0 := by
  classical
  by_contra hne; push Not at hne
  let S : Finset (Fin N) := Finset.univ.filter (fun i ↦ c i ≠ 0)
  have hS : S.Nonempty := by obtain ⟨i, hi⟩ := hne; exact ⟨i, Finset.mem_filter.mpr ⟨by simp, hi⟩⟩
  obtain ⟨i₀, hi₀, hmax⟩ := Finset.exists_max_image S a hS
  have ha0 : 0 < a i₀ := ha i₀
  let Strip : Set ℂ := {z | |z.im| < Real.pi / a i₀}
  have hStrip_conv : Convex ℝ Strip := fun z₁ hz₁ z₂ hz₂ u v hu hv huv ↦ by
    change |(u • z₁ + v • z₂).im| < Real.pi / a i₀
    have him : (u • z₁ + v • z₂).im = u * z₁.im + v * z₂.im := by simp
    rw [him]
    rcases eq_or_lt_of_le hu with rfl | hu'
    · rw [show v = 1 by linarith, zero_mul, zero_add, one_mul]; exact hz₂
    · rcases eq_or_lt_of_le hv with rfl | hv'
      · rw [show u = 1 by linarith, zero_mul, add_zero, one_mul]; exact hz₁
      · calc |u * z₁.im + v * z₂.im| ≤ u * |z₁.im| + v * |z₂.im| := by
                simpa [abs_mul, abs_of_nonneg hu, abs_of_nonneg hv] using
                  abs_add_le (u * z₁.im) (v * z₂.im)
          _ < u * (Real.pi / a i₀) + v * (Real.pi / a i₀) :=
              add_lt_add (mul_lt_mul_of_pos_left hz₁ hu') (mul_lt_mul_of_pos_left hz₂ hv')
          _ = Real.pi / a i₀ := by rw [← add_mul, huv, one_mul]
  have hden_strip : ∀ j ∈ S, ∀ z ∈ Strip,
      1 + Complex.exp (-((a j : ℂ) * z + (b j : ℂ))) ≠ 0 := by
    intro j hj z hz hzero
    have hexp : Complex.exp (-((a j : ℂ) * z + (b j : ℂ))) = -1 := eq_neg_of_add_eq_zero_right hzero
    have hre : ((a j : ℂ) * z + (b j : ℂ)).re = 0 := by
      have hnorm : Real.exp (-((a j : ℂ) * z + (b j : ℂ)).re) = 1 := by
        simpa [Complex.norm_exp] using congrArg norm hexp
      linarith [show -((a j : ℂ) * z + (b j : ℂ)).re = 0 by simpa using congrArg Real.log hnorm]
    have him : |((a j : ℂ) * z + (b j : ℂ)).im| < Real.pi := by
      have him_eq : ((a j : ℂ) * z + (b j : ℂ)).im = a j * z.im := by simp
      rw [him_eq, abs_mul, abs_of_pos (ha j)]
      calc a j * |z.im| ≤ a i₀ * |z.im| := mul_le_mul_of_nonneg_right (hmax j hj) (abs_nonneg _)
        _ < a i₀ * (Real.pi / a i₀) := mul_lt_mul_of_pos_left hz ha0
        _ = Real.pi := mul_div_cancel₀ _ ha0.ne'
    let y : ℝ := ((a j : ℂ) * z + (b j : ℂ)).im
    have hw : -((a j : ℂ) * z + (b j : ℂ)) = ((-y : ℝ) : ℂ) * Complex.I := by
      rw [Complex.ext_iff]; constructor
      · rw [Complex.neg_re, hre, neg_zero]; simp
      · simp [y]
    rw [hw, Complex.exp_ofReal_mul_I (-y), Complex.ext_iff] at hexp
    have hcos_eq := hexp.1
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im, Complex.I_re,
      mul_zero, Complex.I_im, mul_one, sub_zero, add_zero, Complex.neg_re, Complex.one_re,
      Real.cos_neg] at hcos_eq
    have hhalf : 0 < Real.cos (y / 2) := Real.cos_pos_of_mem_Ioo ⟨by linarith [(abs_lt.mp him).1],
      by linarith [(abs_lt.mp him).2]⟩
    have hcos2 : Real.cos y = 2 * Real.cos (y / 2) ^ 2 - 1 := by
      simpa [two_mul] using Real.cos_two_mul (y / 2)
    nlinarith [sq_pos_of_pos hhalf]
  let F : ℂ → ℂ := fun z ↦
    (C₀ : ℂ) + ∑ j ∈ S, (c j : ℂ) * (1 + Complex.exp (-((a j : ℂ) * z + (b j : ℂ))))⁻¹
  have hF_an : AnalyticOnNhd ℂ F Strip := fun z hz ↦ AnalyticAt.add analyticAt_const
    (Finset.analyticAt_fun_sum _ fun j hj ↦ AnalyticAt.mul analyticAt_const
      (AnalyticAt.inv (analyticAt_const.add (((analyticAt_const.mul analyticAt_id).add
        analyticAt_const).neg.cexp)) (hden_strip j hj z hz)))
  have hfreq : ∃ᶠ z in 𝓝[≠] (0 : ℂ), F z = 0 := by
    have htend : Tendsto (fun t : ℝ ↦ (t : ℂ)) (𝓝[>] (0 : ℝ)) (𝓝[≠] (0 : ℂ)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (Complex.continuous_ofReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
        (by filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
            exact Complex.ofReal_ne_zero.mpr ht.ne')
    refine htend.frequently (Eventually.frequently ?_)
    filter_upwards [Ioo_mem_nhdsGT hε] with t ht
    have hS_eq : ∑ j ∈ S, c j * Real.sigmoid (a j * t + b j) =
        ∑ j : Fin N, c j * Real.sigmoid (a j * t + b j) :=
      Finset.sum_subset (Finset.subset_univ S) fun j _ hj ↦ by simp_all [S]
    have hre0 : C₀ + ∑ j ∈ S, c j * Real.sigmoid (a j * t + b j) = 0 := by
      rw [hS_eq]; exact hsum t ⟨by linarith [ht.1], ht.2⟩
    simpa [F, Real.sigmoid_def, Complex.ofReal_exp] using congrArg Complex.ofReal hre0
  have hF_zero : Set.EqOn F 0 Strip := hF_an.eqOn_zero_of_preconnected_of_frequently_eq_zero
    hStrip_conv.isPreconnected (by simp [Strip, div_pos Real.pi_pos ha0]) hfreq
  let z₀ : ℂ := (-(b i₀ : ℂ) + Real.pi * Complex.I) / (a i₀ : ℂ)
  let γ : ℝ → ℂ := fun t ↦ z₀ - (t : ℂ) * Complex.I
  have hden_z0 : ∀ j ∈ S.erase i₀, 1 + Complex.exp (-((a j : ℂ) * z₀ + (b j : ℂ))) ≠ 0 := by
    intro j hj hzero
    obtain ⟨hji₀, hjS⟩ := Finset.mem_erase.mp hj
    have hexp : Complex.exp (-((a j : ℂ) * z₀ + (b j : ℂ))) = -1 :=
      eq_neg_of_add_eq_zero_right hzero
    have hre : ((a j : ℂ) * z₀ + (b j : ℂ)).re = 0 := by
      have hnorm : Real.exp (-((a j : ℂ) * z₀ + (b j : ℂ)).re) = 1 := by
        simpa [Complex.norm_exp] using congrArg norm hexp
      linarith [show -((a j : ℂ) * z₀ + (b j : ℂ)).re = 0 by simpa using congrArg Real.log hnorm]
    have hz0_re : z₀.re = -(b i₀) / a i₀ := by simp [z₀, Complex.div_ofReal_re]
    have hz0_im : z₀.im = Real.pi / a i₀ := by simp [z₀, Complex.div_ofReal_im]
    have hre' : -(a j * (b i₀ / a i₀)) + b j = 0 := by
      have h := hre
      simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
        sub_zero] at h
      rw [hz0_re, neg_div] at h; linarith
    have him' : ((a j : ℂ) * z₀ + (b j : ℂ)).im = (a j / a i₀) * Real.pi := by
      have h_im : ((a j : ℂ) * z₀ + (b j : ℂ)).im = a j * z₀.im := by simp
      rw [h_im, hz0_im]; ring
    rcases lt_or_eq_of_le (hmax j hjS) with hlt | heq
    · have hw : -((a j : ℂ) * z₀ + (b j : ℂ)) = ((-((a j / a i₀) * Real.pi) : ℝ) : ℂ) *
          Complex.I := by
        rw [Complex.ext_iff]; constructor
        · rw [Complex.neg_re, hre, neg_zero]; simp
        · rw [Complex.neg_im, him']; simp
      rw [hw, Complex.exp_ofReal_mul_I (-((a j / a i₀) * Real.pi)), Complex.ext_iff] at hexp
      have him_eq := hexp.2
      simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, Complex.I_im,
        mul_one, Complex.I_re, mul_zero, add_zero, zero_add, Complex.neg_im, Complex.one_im,
        neg_zero, Real.sin_neg] at him_eq
      exact (Real.sin_pos_of_pos_of_lt_pi (mul_pos (div_pos (ha j) ha0) Real.pi_pos)
        ((mul_lt_iff_lt_one_left Real.pi_pos).mpr ((div_lt_one ha0).mpr hlt))).ne' (by linarith)
    · have hbj : b j = b i₀ := by rw [heq] at hre'; field_simp [ha0.ne'] at hre'; linarith
      exact hji₀ (hinj (Prod.ext heq hbj))
  have hF_γ : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), (t : ℂ) * F (γ t) = 0 := by
    filter_upwards [Ioo_mem_nhdsGT (div_pos Real.pi_pos ha0)] with t ht
    have hmem : γ t ∈ Strip := by
      change |(z₀ - (t : ℂ) * Complex.I).im| < Real.pi / a i₀
      have him : (z₀ - (t : ℂ) * Complex.I).im = Real.pi / a i₀ - t := by
        simp [z₀, Complex.div_ofReal_im]
      rw [him, abs_of_pos (sub_pos.mpr ht.2)]; linarith [ht.1]
    rw [hF_zero hmem, Pi.zero_apply, mul_zero]
  have hC0 : Tendsto (fun t : ℝ ↦ (t : ℂ) * (C₀ : ℂ)) (𝓝[>] 0) (𝓝 0) := by
    have hc : ContinuousAt (fun t : ℝ ↦ (t : ℂ) * (C₀ : ℂ)) 0 :=
      Complex.continuous_ofReal.continuousAt.mul continuousAt_const
    simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
  have hrest : Tendsto (fun t : ℝ ↦ ∑ j ∈ S.erase i₀, (t : ℂ) * ((c j : ℂ) *
      (1 + Complex.exp (-((a j : ℂ) * γ t + (b j : ℂ))))⁻¹)) (𝓝[>] 0) (𝓝 0) := by
    have hsum_t : ∀ s : Finset (Fin N), (∀ j ∈ s, j ∈ S.erase i₀) →
        Tendsto (fun t : ℝ ↦ ∑ j ∈ s, (t : ℂ) * ((c j : ℂ) *
          (1 + Complex.exp (-((a j : ℂ) * γ t + (b j : ℂ))))⁻¹)) (𝓝[>] 0) (𝓝 0) := by
      intro s
      induction s using Finset.induction_on with
      | empty => intro _; simp
      | @insert j s hjs ih =>
        intro hs
        simp_rw [Finset.sum_insert hjs]
        have hc : ContinuousAt (fun t : ℝ ↦ (t : ℂ) * ((c j : ℂ) *
            (1 + Complex.exp (-((a j : ℂ) * γ t + (b j : ℂ))))⁻¹)) 0 :=
          Complex.continuous_ofReal.continuousAt.mul (continuousAt_const.mul
            (ContinuousAt.inv₀ (by fun_prop) (by simpa [γ] using hden_z0 j (hs j (by simp)))))
        simpa using (hc.tendsto.mono_left nhdsWithin_le_nhds).add
          (ih fun k hk ↦ hs k (Finset.mem_insert_of_mem hk))
    exact hsum_t (S.erase i₀) fun _ hj ↦ hj
  have hlead : Tendsto (fun t : ℝ ↦
      (t : ℂ) * ((c i₀ : ℂ) * (1 + Complex.exp (-((a i₀ : ℂ) * γ t + (b i₀ : ℂ))))⁻¹))
      (𝓝[>] 0) (𝓝 ((c i₀ : ℂ) * (-((a i₀ : ℂ) * Complex.I))⁻¹)) := by
    have hquot : Tendsto (fun t : ℝ ↦
        (1 + Complex.exp (-((a i₀ : ℂ) * γ t + (b i₀ : ℂ)))) / (t : ℂ))
        (𝓝[>] 0) (𝓝 (-((a i₀ : ℂ) * Complex.I))) := by
      have heq : ∀ t : ℝ, (1 + Complex.exp (-((a i₀ : ℂ) * γ t + (b i₀ : ℂ)))) / (t : ℂ) =
          -((Complex.exp ((a i₀ : ℂ) * Complex.I * (t : ℂ)) - 1) / (t : ℂ)) := fun t ↦ by
        have harg : -((a i₀ : ℂ) * γ t + (b i₀ : ℂ)) =
            -(Real.pi * Complex.I) + (a i₀ : ℂ) * Complex.I * (t : ℂ) := by
          simp only [γ, z₀]; field_simp [ha0.ne']; ring
        rw [harg, Complex.exp_add, show Complex.exp (-(Real.pi * Complex.I)) = -1 by
          rw [Complex.exp_neg, Complex.exp_pi_mul_I]; norm_num]
        ring
      simp_rw [heq]
      have hd : HasDerivAt (fun t : ℂ ↦ Complex.exp ((a i₀ : ℂ) * Complex.I * t))
          ((a i₀ : ℂ) * Complex.I) 0 := by
        simpa using ((hasDerivAt_id (0 : ℂ)).const_mul ((a i₀ : ℂ) * Complex.I)).cexp
      have ht0 : Tendsto (fun t : ℝ ↦ (t : ℂ)) (𝓝[>] 0) (𝓝[≠] 0) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          (Complex.continuous_ofReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
          (by filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
              exact Complex.ofReal_ne_zero.mpr ht.ne')
      refine Tendsto.neg (((hasDerivAt_iff_tendsto_slope.mp hd).comp ht0).congr' ?_)
      filter_upwards [self_mem_nhdsWithin] with t (_ : 0 < t)
      simp [slope, vsub_eq_sub, smul_eq_mul, div_eq_inv_mul]
    have hinv : Tendsto (fun t : ℝ ↦
        (t : ℂ) * (1 + Complex.exp (-((a i₀ : ℂ) * γ t + (b i₀ : ℂ))))⁻¹)
        (𝓝[>] 0) (𝓝 (-((a i₀ : ℂ) * Complex.I))⁻¹) := by
      refine (hquot.inv₀ (by simp [ha0.ne', Complex.I_ne_zero])).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t (_ : 0 < t)
      rw [inv_div, div_eq_mul_inv]
    refine ((tendsto_const_nhds (x := (c i₀ : ℂ))).mul hinv).congr' ?_
    filter_upwards with t; ring
  have hsum_t : ∀ᶠ t : ℝ in 𝓝[>] 0,
      (t : ℂ) * (C₀ : ℂ) + (∑ j ∈ S.erase i₀, (t : ℂ) * ((c j : ℂ) *
          (1 + Complex.exp (-((a j : ℂ) * γ t + (b j : ℂ))))⁻¹)) +
        (t : ℂ) * ((c i₀ : ℂ) * (1 + Complex.exp (-((a i₀ : ℂ) * γ t + (b i₀ : ℂ))))⁻¹) = 0 := by
    filter_upwards [hF_γ] with t ht
    have hsplit := Finset.sum_erase_add S
      (fun j ↦ (t : ℂ) * ((c j : ℂ) * (1 + Complex.exp (-((a j : ℂ) * γ t + (b j : ℂ))))⁻¹)) hi₀
    calc _ = (t : ℂ) * F (γ t) := by
            simp only [F, mul_add, Finset.mul_sum, ← hsplit]; ring
      _ = 0 := ht
  have h0eq : (0 : ℂ) + 0 + (c i₀ : ℂ) * (-((a i₀ : ℂ) * Complex.I))⁻¹ = 0 :=
    tendsto_nhds_unique ((hC0.add hrest).add hlead)
      (tendsto_const_nhds.congr' (hsum_t.mono fun _ h ↦ h.symm))
  simp only [add_zero, zero_add, mul_eq_zero, inv_eq_zero, neg_eq_zero, Complex.ofReal_eq_zero,
    Complex.I_ne_zero, or_false] at h0eq
  exact (Finset.mem_filter.mp hi₀).2 (h0eq.resolve_right ha0.ne')

private lemma linearIndependent_sigmoid_signed_1d {N : ℕ} {C₀ : ℝ} {c a b : Fin N → ℝ} {ε : ℝ}
    (hε : 0 < ε) (ha : ∀ i, a i ≠ 0)
    (hpair : ∀ i j, i ≠ j → (a i, b i) ≠ (a j, b j) ∧ (a i, b i) ≠ (-a j, -b j))
    (hsum : ∀ t ∈ Set.Ioo (-ε) ε, C₀ + ∑ i : Fin N, c i * Real.sigmoid (a i * t + b i) = 0) :
    ∀ i, c i = 0 := by
  let sgn : Fin N → ℝ := fun i ↦ if 0 < a i then 1 else -1
  let a' : Fin N → ℝ := fun i ↦ |a i|
  let b' : Fin N → ℝ := fun i ↦ sgn i * b i
  let c' : Fin N → ℝ := fun i ↦ sgn i * c i
  let C₀' : ℝ := C₀ + ∑ i : Fin N, if 0 < a i then 0 else c i
  have hsgn_mul : ∀ i, a i = sgn i * a' i := fun i ↦ by
    by_cases hi : 0 < a i
    · simp [sgn, a', hi, abs_of_pos hi]
    · simp [sgn, a', hi, abs_of_neg (lt_of_le_of_ne (not_lt.mp hi) (ha i))]
  have hinj' : Function.Injective (fun i ↦ (a' i, b' i)) := by
    intro i j heq; by_contra hij
    have ha' : a' i = a' j := congrArg Prod.fst heq
    have hb' : sgn i * b i = sgn j * b j := congrArg Prod.snd heq
    by_cases hs : sgn i = sgn j
    · have h1 : a i = a j := by rw [hsgn_mul i, hsgn_mul j, hs, ha']
      have h2 : b i = b j := by
        have hs0 : sgn i ≠ 0 := by dsimp only [sgn]; split_ifs <;> norm_num
        exact mul_left_cancel₀ hs0 (by rw [hb', hs])
      exact (hpair i j hij).1 (Prod.ext h1 h2)
    · have hsneg : sgn i = -sgn j := by
        by_cases hi : 0 < a i <;> by_cases hj : 0 < a j <;> simp [sgn, hi, hj] at hs ⊢
      have h1 : a i = -a j := by rw [hsgn_mul i, hsgn_mul j, hsneg, ha']; ring
      have h2 : b i = -b j := by
        have hs0 : sgn j ≠ 0 := by dsimp only [sgn]; split_ifs <;> norm_num
        have hadd : sgn j * (b i + b j) = 0 := by rw [hsneg] at hb'; linarith
        exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp hadd).resolve_left hs0)
      exact (hpair i j hij).2 (Prod.ext h1 h2)
  have hsum' : ∀ t ∈ Set.Ioo (-ε) ε,
      C₀' + ∑ i : Fin N, c' i * Real.sigmoid (a' i * t + b' i) = 0 := by
    intro t ht
    have hrew : C₀' + ∑ i : Fin N, c' i * Real.sigmoid (a' i * t + b' i) =
        C₀ + ∑ i : Fin N, c i * Real.sigmoid (a i * t + b i) := by
      rw [add_assoc, ← Finset.sum_add_distrib]
      congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases hi : 0 < a i
      · simp [sgn, a', b', c', hi, abs_of_pos hi]
      · have hneg : a i < 0 := lt_of_le_of_ne (not_lt.mp hi) (ha i)
        simp only [sgn, a', b', c', hi, ite_false, abs_of_neg hneg, neg_one_mul]
        rw [show (-a i) * t + -b i = -(a i * t + b i) by ring, Real.sigmoid_neg]; ring
    rw [hrew, hsum t ht]
  have hc' := linearIndependent_sigmoid_1d hε (fun i ↦ abs_pos.mpr (ha i)) hinj' hsum'
  intro i; have hci := hc' i; dsimp only [c', sgn] at hci; split_ifs at hci <;> linarith

private lemma eq_zero_on_openUnitCube_of_sum_ridgeAtomL2 {σ : ℝ → ℝ} (hσ : Continuous σ)
    {d N : ℕ} {w : Fin N → EuclideanSpace ℝ (Fin d)} {θ c : Fin N → ℝ}
    (hc : ∑ i : Fin N, c i • ridgeAtomL2 σ hσ (w i) (θ i) = 0) :
    ∀ x ∈ openUnitCube d, ∑ i : Fin N, c i * σ (⟪w i, x⟫_ℝ + θ i) = 0 := by
  have h0 : ((unitCubeToLp d (∑ i : Fin N, c i • ridgeAtomC σ hσ (w i) (θ i)) :
      Lp ℝ 2 (unitCubeVolume d)) : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[unitCubeVolume d] 0 := by
    have hmap : unitCubeToLp d (∑ i : Fin N, c i • ridgeAtomC σ hσ (w i) (θ i)) = 0 := by
      rw [map_sum]; simpa [map_smul, unitCubeToLp_ridgeAtomC] using hc
    rw [hmap]; exact Lp.coeFn_zero ℝ 2 (unitCubeVolume d)
  have hae : (fun x ↦ ∑ i : Fin N, c i * ridgeAtom σ (w i) (θ i) x) =ᵐ[unitCubeVolume d] 0 := by
    filter_upwards [h0, unitCubeToLp_ae_on (∑ i : Fin N, c i • ridgeAtomC σ hσ (w i) (θ i))] with
      x hx0 ⟨hx, hval⟩
    rw [← hx0, hval]; simp [ridgeAtomC_apply]
  have hcont : Continuous (fun x ↦ ∑ i : Fin N, c i * ridgeAtom σ (w i) (θ i) x) := by
    convert continuous_eval hσ ⟨c, w, θ⟩ using 1
    ext x; simp [eval_def]
  intro x hx
  simpa [ridgeAtom_def] using
    eq_zero_on_unitCube_of_ae_zero_continuous hcont hae x (openUnitCube_subset_unitCube d hx)

private lemma linearIndependent_sigmoid_of_eq_on_cube {d N : ℕ}
    {w : Fin N → EuclideanSpace ℝ (Fin d)} {θ : Fin N → ℝ} (hw : ∀ i, w i ≠ 0)
    (hpair : ∀ i j, i ≠ j → (w i, θ i) ≠ (w j, θ j) ∧ (w i, θ i) ≠ (-w j, -θ j))
    {c : Fin N → ℝ}
    (hcube : ∀ x ∈ openUnitCube d, ∑ i : Fin N, c i * Real.sigmoid (⟪w i, x⟫_ℝ + θ i) = 0) :
    ∀ i, c i = 0 := by
  let x₀ : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun _ : Fin d ↦ (1 / 2 : ℝ))
  obtain ⟨v, hv0, hvpair⟩ := exists_inner_ne_zero_and_distinct_pair w θ x₀ hw hpair
  obtain ⟨ε, hε, hmem⟩ := Metric.isOpen_iff.mp ((isOpen_openUnitCube d).preimage
    (continuous_const.add (continuous_id.smul continuous_const) :
      Continuous fun t : ℝ ↦ x₀ + t • v)) 0 (by simpa using half_mem_openUnitCube d)
  refine linearIndependent_sigmoid_signed_1d (C₀ := 0)
    (a := fun i ↦ ⟪w i, v⟫_ℝ) (b := fun i ↦ ⟪w i, x₀⟫_ℝ + θ i) hε hv0 hvpair fun t ht ↦ ?_
  have h0 := hcube (x₀ + t • v) (hmem (by simpa [Real.dist_eq, abs_lt] using ht))
  simpa [inner_add_right, inner_smul_right, mul_comm, add_left_comm, add_assoc] using h0

/-- Distinct non-degenerate `Real.sigmoid` neurons are linearly independent as functions on
`ℝ^d`. -/
theorem linearIndependent_ridgeAtom_sigmoid {d N : ℕ}
    {w : Fin N → EuclideanSpace ℝ (Fin d)} {θ : Fin N → ℝ} (hw : ∀ i, w i ≠ 0)
    (hpair : ∀ i j, i ≠ j → (w i, θ i) ≠ (w j, θ j) ∧ (w i, θ i) ≠ (-w j, -θ j)) :
    LinearIndependent ℝ (fun i : Fin N ↦ ridgeAtom Real.sigmoid (w i) (θ i)) :=
  Fintype.linearIndependent_iff.mpr fun _ hc ↦ linearIndependent_sigmoid_of_eq_on_cube hw hpair
    fun x _ ↦ by simpa [Finset.sum_apply, ridgeAtom_def] using congrFun hc x

/-- Distinct non-degenerate `Real.sigmoid` neurons are linearly independent in
`Lp ℝ 2 (unitCubeVolume d)`. -/
theorem linearIndependent_ridgeAtomL2_sigmoid {d N : ℕ}
    {w : Fin N → EuclideanSpace ℝ (Fin d)} {θ : Fin N → ℝ} (hw : ∀ i, w i ≠ 0)
    (hpair : ∀ i j, i ≠ j → (w i, θ i) ≠ (w j, θ j) ∧ (w i, θ i) ≠ (-w j, -θ j)) :
    LinearIndependent ℝ
      (fun i : Fin N ↦ ridgeAtomL2 Real.sigmoid continuous_sigmoid (w i) (θ i)) :=
  Fintype.linearIndependent_iff.mpr fun _ hc ↦ linearIndependent_sigmoid_of_eq_on_cube hw hpair
    (eq_zero_on_openUnitCube_of_sum_ridgeAtomL2 continuous_sigmoid hc)

/-- Under `(P.dirs, P.biases) ∈ NonDegenNeurons d N`, the weight-block `L²([0, 1]^d)` partial
derivatives `partialWeightL2 continuous_sigmoid P` are linearly independent. -/
theorem linearIndependent_partialWeightL2_sigmoid {d N : ℕ} (P : Params d N)
    (hp : (P.dirs, P.biases) ∈ NonDegenNeurons d N) :
    LinearIndependent ℝ (fun s : Fin N ↦ partialWeightL2 continuous_sigmoid P s) := by
  simpa [partialWeightL2_def] using linearIndependent_ridgeAtomL2_sigmoid hp.1 hp.2

/-- Exact identity relating `Real.tanh` and `Real.sigmoid`: `tanh x = 2 * sigmoid (2 * x) - 1`. -/
theorem tanh_eq_two_mul_sigmoid_sub_one (x : ℝ) : Real.tanh x = 2 * Real.sigmoid (2 * x) - 1 := by
  rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq, Real.sigmoid_def,
    div_div_div_cancel_right₀ (by norm_num : (2 : ℝ) ≠ 0)]
  have h1 : Real.exp x + Real.exp (-x) ≠ 0 := (add_pos (Real.exp_pos _) (Real.exp_pos _)).ne'
  have h2 : 1 + Real.exp (-(2 * x)) ≠ 0 := by positivity
  field_simp
  have he : Real.exp (-(x * 2)) = Real.exp (-x) * Real.exp (-x) := by
    rw [show -(x * 2) = -x + -x by ring, Real.exp_add]
  have hp : Real.exp x * Real.exp (-x) = 1 := by rw [← Real.exp_add]; simp
  rw [he]; linear_combination 2 * Real.exp (-x) * hp

private lemma linearIndependent_tanh_of_eq_on_cube {d N : ℕ}
    {w : Fin N → EuclideanSpace ℝ (Fin d)} {θ : Fin N → ℝ} (hw : ∀ i, w i ≠ 0)
    (hpair : ∀ i j, i ≠ j → (w i, θ i) ≠ (w j, θ j) ∧ (w i, θ i) ≠ (-w j, -θ j))
    {c : Fin N → ℝ}
    (hcube : ∀ x ∈ openUnitCube d, ∑ i : Fin N, c i * Real.tanh (⟪w i, x⟫_ℝ + θ i) = 0) :
    ∀ i, c i = 0 := by
  let x₀ : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun _ : Fin d ↦ (1 / 2 : ℝ))
  obtain ⟨v, hv0, hvpair⟩ := exists_inner_ne_zero_and_distinct_pair w θ x₀ hw hpair
  obtain ⟨ε, hε, hmem⟩ := Metric.isOpen_iff.mp ((isOpen_openUnitCube d).preimage
    (continuous_const.add (continuous_id.smul continuous_const) :
      Continuous fun t : ℝ ↦ x₀ + t • v)) 0 (by simpa using half_mem_openUnitCube d)
  have h2c : ∀ i, 2 * c i = 0 := linearIndependent_sigmoid_signed_1d (C₀ := -∑ i, c i)
    (a := fun i ↦ 2 * ⟪w i, v⟫_ℝ) (b := fun i ↦ 2 * (⟪w i, x₀⟫_ℝ + θ i)) hε
    (fun i ↦ mul_ne_zero two_ne_zero (hv0 i))
    (fun i j hij ↦ ⟨fun h ↦ by
        have h1 := congrArg Prod.fst h; have h2 := congrArg Prod.snd h
        dsimp only at h1 h2
        exact (hvpair i j hij).1 (Prod.ext (by linarith) (by linarith)),
      fun h ↦ by
        have h1 := congrArg Prod.fst h; have h2 := congrArg Prod.snd h
        dsimp only at h1 h2
        exact (hvpair i j hij).2 (Prod.ext (by linarith) (by linarith))⟩)
    fun t ht ↦ by
      have h0 := hcube (x₀ + t • v) (hmem (by simpa [Real.dist_eq, abs_lt] using ht))
      have hrew : (-∑ i, c i) + ∑ i, (2 * c i) * Real.sigmoid
          ((2 * ⟪w i, v⟫_ℝ) * t + 2 * (⟪w i, x₀⟫_ℝ + θ i)) =
          ∑ i, c i * Real.tanh (⟪w i, x₀ + t • v⟫_ℝ + θ i) := by
        rw [neg_eq_neg_one_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [inner_add_right, inner_smul_right, tanh_eq_two_mul_sigmoid_sub_one]
        have harg : 2 * (⟪w i, x₀⟫_ℝ + t * ⟪w i, v⟫_ℝ + θ i) =
            (2 * ⟪w i, v⟫_ℝ) * t + 2 * (⟪w i, x₀⟫_ℝ + θ i) := by ring
        rw [harg]; ring
      rw [hrew, h0]
  intro i; linarith [h2c i]

/-- Distinct non-degenerate `Real.tanh` neurons are linearly independent as functions on `ℝ^d`. -/
theorem linearIndependent_ridgeAtom_tanh {d N : ℕ}
    {w : Fin N → EuclideanSpace ℝ (Fin d)} {θ : Fin N → ℝ} (hw : ∀ i, w i ≠ 0)
    (hpair : ∀ i j, i ≠ j → (w i, θ i) ≠ (w j, θ j) ∧ (w i, θ i) ≠ (-w j, -θ j)) :
    LinearIndependent ℝ (fun i : Fin N ↦ ridgeAtom Real.tanh (w i) (θ i)) :=
  Fintype.linearIndependent_iff.mpr fun _ hc ↦ linearIndependent_tanh_of_eq_on_cube hw hpair
    fun x _ ↦ by simpa [Finset.sum_apply, ridgeAtom_def] using congrFun hc x

/-- Distinct non-degenerate `Real.tanh` neurons are linearly independent in
`Lp ℝ 2 (unitCubeVolume d)`. -/
theorem linearIndependent_ridgeAtomL2_tanh {d N : ℕ}
    {w : Fin N → EuclideanSpace ℝ (Fin d)} {θ : Fin N → ℝ} (hw : ∀ i, w i ≠ 0)
    (hpair : ∀ i j, i ≠ j → (w i, θ i) ≠ (w j, θ j) ∧ (w i, θ i) ≠ (-w j, -θ j)) :
    LinearIndependent ℝ
      (fun i : Fin N ↦ ridgeAtomL2 Real.tanh Real.continuous_tanh (w i) (θ i)) :=
  Fintype.linearIndependent_iff.mpr fun _ hc ↦ linearIndependent_tanh_of_eq_on_cube hw hpair
    (eq_zero_on_openUnitCube_of_sum_ridgeAtomL2 Real.continuous_tanh hc)

/-- Under `(P.dirs, P.biases) ∈ NonDegenNeurons d N`, the weight-block `L²([0, 1]^d)` partial
derivatives `partialWeightL2 Real.continuous_tanh P` are linearly independent. -/
theorem linearIndependent_partialWeightL2_tanh {d N : ℕ} (P : Params d N)
    (hp : (P.dirs, P.biases) ∈ NonDegenNeurons d N) :
    LinearIndependent ℝ (fun s : Fin N ↦ partialWeightL2 Real.continuous_tanh P s) := by
  simpa [partialWeightL2_def] using linearIndependent_ridgeAtomL2_tanh hp.1 hp.2

private lemma linearIndependent_ridgeAtom_relu_on_open {d N : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U)
    {w : Fin N → EuclideanSpace ℝ (Fin d)} {θ : Fin N → ℝ} (hw : ∀ i, w i ≠ 0)
    (hpair : ∀ i j : Fin N, i ≠ j → ∀ r : ℝ, (w i, θ i) ≠ (r • w j, r * θ j))
    (hinter : ∀ i, (U ∩ partitionHyperplane (w i) (θ i)).Nonempty) {c : Fin N → ℝ}
    (hsum : ∀ x ∈ U, ∑ i : Fin N, c i * Real.relu (⟪w i, x⟫_ℝ + θ i) = 0) :
    ∀ i, c i = 0 := by
  classical
  intro i₀
  obtain ⟨p₀, hp₀U, hp₀H⟩ := hinter i₀
  have hwnorm : ‖w i₀‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr (hw i₀))
  let J : Finset (Fin N) := Finset.univ.erase i₀
  let r : Fin N → ℝ := fun j ↦ ⟪w j, w i₀⟫_ℝ / ‖w i₀‖ ^ 2
  let u : Fin N → EuclideanSpace ℝ (Fin d) := fun j ↦ w j - r j • w i₀
  let dj : Fin N → ℝ := fun j ↦ ⟪w j, p₀⟫_ℝ + θ j
  have hu_perp : ∀ j, ⟪u j, w i₀⟫_ℝ = 0 := fun j ↦ by
    simp only [u, r, inner_sub_left, inner_smul_left, real_inner_self_eq_norm_sq, conj_trivial]
    rw [div_mul_cancel₀ _ hwnorm]; ring
  have hne_pair : ∀ j ∈ J, u j ≠ 0 ∨ dj j ≠ 0 := fun j hj ↦ by
    by_contra hboth; push Not at hboth
    have hwj : w j = r j • w i₀ := sub_eq_zero.mp hboth.1
    have hθj : θ j = r j * θ i₀ := by
      have hp0 : ⟪w i₀, p₀⟫_ℝ + θ i₀ = 0 := mem_partitionHyperplane.mp hp₀H
      have hd0 : ⟪r j • w i₀, p₀⟫_ℝ + θ j = 0 := by simpa [dj, hwj] using hboth.2
      rw [inner_smul_left, conj_trivial] at hd0
      have hmul : r j * (⟪w i₀, p₀⟫_ℝ + θ i₀) = 0 := by rw [hp0, mul_zero]
      linarith
    exact hpair j i₀ (Finset.ne_of_mem_erase hj) (r j) (Prod.ext hwj hθj)
  let q : Fin N → Polynomial ℝ := fun j ↦
    Polynomial.C (dj j) + ∑ k : Fin d, Polynomial.C ((u j) k) * Polynomial.X ^ (k.val + 1)
  have hq_ne : ∀ j ∈ J, q j ≠ 0 := fun j hj hz ↦ by
    have h0 : (q j).coeff 0 = 0 := by rw [hz, Polynomial.coeff_zero]
    rw [show q j = Polynomial.C (dj j) + _ from rfl, Polynomial.coeff_add, Polynomial.coeff_C_zero,
      ← Polynomial.lcoeff_apply, map_sum] at h0
    simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow] at h0
    rw [Finset.sum_eq_zero (fun k _ ↦ by simp), add_zero] at h0
    have hk : ∀ k : Fin d, (u j) k = 0 := fun k ↦ by
      have hck : (q j).coeff (k.val + 1) = 0 := by rw [hz, Polynomial.coeff_zero]
      rw [show q j = Polynomial.C (dj j) + _ from rfl, Polynomial.coeff_add,
        Polynomial.coeff_C_succ, zero_add, ← Polynomial.lcoeff_apply, map_sum] at hck
      simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow] at hck
      rw [Finset.sum_eq_single k (fun k' _ hk' ↦ by
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd (Fin.ext (by omega)) hk'), mul_zero])
        (by simp)] at hck
      simpa using hck
    rcases hne_pair j hj with hu0 | hd0
    · exact hu0 (by ext k; exact hk k)
    · exact hd0 h0
  obtain ⟨τ₀, hτ₀⟩ := Infinite.exists_notMem_finset (J.biUnion fun j ↦ (q j).roots.toFinset)
  let γ0 : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun k : Fin d ↦ τ₀ ^ (k.val + 1))
  let y : EuclideanSpace ℝ (Fin d) := γ0 - (⟪w i₀, γ0⟫_ℝ / ‖w i₀‖ ^ 2) • w i₀
  have hy_perp : ⟪w i₀, y⟫_ℝ = 0 := by
    simp only [y, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq]
    rw [div_mul_cancel₀ _ hwnorm]; ring
  have hq_eval : ∀ j ∈ J, dj j + ⟪w j, y⟫_ℝ ≠ 0 := fun j hj ↦ by
    have hev : dj j + ⟪w j, y⟫_ℝ = (q j).eval τ₀ := by
      have hwy : ⟪w j, y⟫_ℝ = ⟪u j, γ0⟫_ℝ := by
        calc ⟪w j, y⟫_ℝ = ⟪u j + r j • w i₀, y⟫_ℝ := by simp [u]
          _ = ⟪u j, y⟫_ℝ := by rw [inner_add_left, inner_smul_left, conj_trivial, hy_perp]; ring
          _ = ⟪u j, γ0⟫_ℝ := by
              have hcomm : ⟪u j, w i₀⟫_ℝ = 0 := hu_perp j
              simp only [y, inner_sub_right, inner_smul_right, hcomm, mul_zero, sub_zero]
      rw [hwy, PiLp.inner_apply, show q j = Polynomial.C (dj j) + _ from rfl, Polynomial.eval_add,
        Polynomial.eval_C, ← Polynomial.coe_evalRingHom, map_sum]
      congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [Polynomial.coe_evalRingHom]; simp [γ0, mul_comm _ (τ₀ ^ (k.val + 1))]
    rw [hev]; intro hr
    exact hτ₀ (Finset.mem_biUnion.mpr ⟨j, hj, Multiset.mem_toFinset.mpr
      ((Polynomial.mem_roots (hq_ne j hj)).mpr hr)⟩)
  obtain ⟨δ₀, hδ₀, hU_t⟩ := Metric.isOpen_iff.mp (hU.preimage
    (continuous_const.add (continuous_id.smul continuous_const) :
      Continuous fun t : ℝ ↦ p₀ + t • y)) 0 (by simpa using hp₀U)
  have hfin : (⋃ j ∈ J, {t : ℝ | dj j + t * ⟪w j, y⟫_ℝ = 0}).Finite :=
    J.finite_toSet.biUnion fun j hj ↦ by
      by_cases hy0 : ⟪w j, y⟫_ℝ = 0
      · have hd0 := hq_eval j hj; rw [hy0, add_zero] at hd0; simp [hy0, hd0]
      · refine (Set.finite_singleton (-(dj j) / ⟪w j, y⟫_ℝ)).subset fun t ht ↦ ?_
        simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff] at ht ⊢; field_simp [hy0]; linarith
  obtain ⟨t₀, ht₀Ioo, ht₀_ne⟩ := ((Set.Ioo_infinite hδ₀).sdiff hfin).nonempty
  let xstar : EuclideanSpace ℝ (Fin d) := p₀ + t₀ • y
  have hxstar_U : xstar ∈ U := hU_t (by simpa [Real.dist_eq, abs_of_pos ht₀Ioo.1] using ht₀Ioo.2)
  have hxstar_i0 : ⟪w i₀, xstar⟫_ℝ + θ i₀ = 0 := by
    have hp0 : ⟪w i₀, p₀⟫_ℝ + θ i₀ = 0 := mem_partitionHyperplane.mp hp₀H
    simp only [xstar, inner_add_right, inner_smul_right, hy_perp, mul_zero, add_zero, hp0]
  have hxstar_j : ∀ j ∈ J, ⟪w j, xstar⟫_ℝ + θ j ≠ 0 := fun j hj heq ↦ by
    have hdj : ⟪w j, p₀ + t₀ • y⟫_ℝ + θ j = dj j + t₀ * ⟪w j, y⟫_ℝ := by
      simp [dj, inner_add_right, inner_smul_right]; ring
    exact ht₀_ne (Set.mem_biUnion hj (by change dj j + t₀ * ⟪w j, y⟫_ℝ = 0; linarith [hdj, heq]))
  obtain ⟨η, hη, hU_s⟩ := Metric.isOpen_iff.mp (hU.preimage
    (continuous_const.add (continuous_id.smul continuous_const) :
      Continuous fun s : ℝ ↦ xstar + s • w i₀)) 0 (by simpa using hxstar_U)
  let g : Fin N → ℝ → ℝ := fun j s ↦ c j * Real.relu (⟪w j, xstar + s • w i₀⟫_ℝ + θ j)
  have hf_diff : DifferentiableAt ℝ (fun s ↦ ∑ j : Fin N, g j s) 0 :=
    (differentiableAt_const (0 : ℝ)).congr_of_eventuallyEq (by
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hη] with s hs
      exact hsum (xstar + s • w i₀) (hU_s hs))
  have hJ_diff : DifferentiableAt ℝ (fun s ↦ ∑ j ∈ J, g j s) 0 := by
    refine DifferentiableAt.fun_sum fun j hj ↦ ?_
    let a := ⟪w j, xstar⟫_ℝ + θ j
    let b := ⟪w j, w i₀⟫_ℝ
    have ha : a ≠ 0 := hxstar_j j hj
    have hlin : ContinuousAt (fun s : ℝ ↦ ⟪w j, xstar + s • w i₀⟫_ℝ + θ j) 0 := by fun_prop
    rcases lt_or_gt_of_ne ha with hneg | hpos
    · refine (differentiableAt_const (0 : ℝ)).congr_of_eventuallyEq ?_
      have hlt0 : (fun s : ℝ ↦ ⟪w j, xstar + s • w i₀⟫_ℝ + θ j) 0 < 0 := by simpa [a] using hneg
      filter_upwards [hlin.eventually (gt_mem_nhds hlt0)] with s hs
      simp [g, Real.relu_def, max_eq_left hs.le]
    · refine ((differentiableAt_const (c j)).mul
          ((differentiableAt_const a).add (differentiableAt_id.mul
            (differentiableAt_const b)))).congr_of_eventuallyEq ?_
      have hgt0 : 0 < (fun s : ℝ ↦ ⟪w j, xstar + s • w i₀⟫_ℝ + θ j) 0 := by simpa [a] using hpos
      filter_upwards [hlin.eventually (lt_mem_nhds hgt0)] with s hs
      have hs' : 0 ≤ ⟪w j, xstar⟫_ℝ + s * ⟪w j, w i₀⟫_ℝ + θ j := by
        simpa [inner_add_right, inner_smul_right] using hs.le
      simp only [g, Real.relu_def, inner_add_right, inner_smul_right, max_eq_right hs']
      dsimp only [Pi.mul_apply, Pi.add_apply, id_eq, a, b]; ring
  have hgi0_diff : DifferentiableAt ℝ (g i₀) 0 := by
    have heq : g i₀ = (fun s ↦ ∑ j : Fin N, g j s) - fun s ↦ ∑ j ∈ J, g j s := by
      funext s
      have hadd := Finset.add_sum_erase Finset.univ (fun j ↦ g j s) (Finset.mem_univ i₀)
      change g i₀ s = ∑ j, g j s - ∑ j ∈ J, g j s
      linarith
    rw [heq]; exact hf_diff.sub hJ_diff
  have hg_pos : HasDerivWithinAt (g i₀) (c i₀ * ‖w i₀‖ ^ 2) (Set.Ici 0) 0 := by
    have hlin : HasDerivWithinAt (fun s : ℝ ↦ (c i₀ * ‖w i₀‖ ^ 2) * s) (c i₀ * ‖w i₀‖ ^ 2)
        (Set.Ici 0) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (c i₀ * ‖w i₀‖ ^ 2)).hasDerivWithinAt
    refine hlin.congr (fun s hs ↦ ?_) (by simp [g, Real.relu_def, hxstar_i0])
    have harg : ⟪w i₀, xstar + s • w i₀⟫_ℝ + θ i₀ = s * ‖w i₀‖ ^ 2 := by
      rw [inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq]; linarith
    simp only [g, harg, Real.relu_def, max_eq_right (mul_nonneg (hs : 0 ≤ s) (sq_nonneg _))]
    ring
  have hg_neg : HasDerivWithinAt (g i₀) 0 (Set.Iic 0) 0 := by
    refine (hasDerivWithinAt_const 0 (Set.Iic 0) 0).congr (fun s hs ↦ ?_)
      (by simp [g, Real.relu_def, hxstar_i0])
    have harg : ⟪w i₀, xstar + s • w i₀⟫_ℝ + θ i₀ = s * ‖w i₀‖ ^ 2 := by
      rw [inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq]; linarith
    simp only [g, harg, Real.relu_def,
      max_eq_left (mul_nonpos_of_nonpos_of_nonneg (hs : s ≤ 0) (sq_nonneg _)), mul_zero]
  have h1 : deriv (g i₀) 0 = c i₀ * ‖w i₀‖ ^ 2 :=
    (hgi0_diff.derivWithin (uniqueDiffWithinAt_Ici 0)).symm.trans
      (hg_pos.derivWithin (uniqueDiffWithinAt_Ici 0))
  have h2 : deriv (g i₀) 0 = 0 :=
    (hgi0_diff.derivWithin (uniqueDiffWithinAt_Iic 0)).symm.trans
      (hg_neg.derivWithin (uniqueDiffWithinAt_Iic 0))
  exact (mul_eq_zero.mp (h1.symm.trans h2)).resolve_right hwnorm

/-- Pairwise non-proportional `Real.relu` neurons are linearly independent as functions on `ℝ^d`. -/
theorem linearIndependent_ridgeAtom_relu {d N : ℕ}
    {w : Fin N → EuclideanSpace ℝ (Fin d)} {θ : Fin N → ℝ} (hw : ∀ i, w i ≠ 0)
    (hpair : ∀ i j : Fin N, i ≠ j → ∀ r : ℝ, (w i, θ i) ≠ (r • w j, r * θ j)) :
    LinearIndependent ℝ (fun i : Fin N ↦ ridgeAtom Real.relu (w i) (θ i)) := by
  rw [Fintype.linearIndependent_iff]; intro c hc
  refine linearIndependent_ridgeAtom_relu_on_open isOpen_univ hw hpair (fun i ↦ ?_) ?_
  · refine ⟨-((θ i / ‖w i‖ ^ 2) • w i), Set.mem_univ _, ?_⟩
    have hn : ‖w i‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr (hw i))
    rw [mem_partitionHyperplane, inner_neg_right, inner_smul_right, real_inner_self_eq_norm_sq,
      div_mul_cancel₀ _ hn]; ring
  · intro x _; simpa [Finset.sum_apply, ridgeAtom_def] using congrFun hc x

/-- Pairwise non-proportional `Real.relu` neurons whose separating hyperplanes all intersect
`(0, 1)^d` are linearly independent in `Lp ℝ 2 (unitCubeVolume d)`. -/
theorem linearIndependent_ridgeAtomL2_relu_of_inter_openUnitCube {d N : ℕ}
    {w : Fin N → EuclideanSpace ℝ (Fin d)} {θ : Fin N → ℝ} (hw : ∀ i, w i ≠ 0)
    (hpair : ∀ i j : Fin N, i ≠ j → ∀ r : ℝ, (w i, θ i) ≠ (r • w j, r * θ j))
    (hinter : ∀ i, (openUnitCube d ∩ partitionHyperplane (w i) (θ i)).Nonempty) :
    LinearIndependent ℝ
      (fun i : Fin N ↦ ridgeAtomL2 Real.relu Real.continuous_relu (w i) (θ i)) :=
  Fintype.linearIndependent_iff.mpr fun _ hc ↦
    linearIndependent_ridgeAtom_relu_on_open (isOpen_openUnitCube d) hw hpair hinter
      (eq_zero_on_openUnitCube_of_sum_ridgeAtomL2 Real.continuous_relu hc)

/-- Under non-proportionality and `(0, 1)^d` hyperplane intersection, the weight-block
`L²([0, 1]^d)` partial derivatives `partialWeightL2 Real.continuous_relu P` are linearly
independent. -/
theorem linearIndependent_partialWeightL2_relu_of_inter_openUnitCube {d N : ℕ} (P : Params d N)
    (hw : ∀ i, P.dirs i ≠ 0)
    (hpair : ∀ i j : Fin N, i ≠ j → ∀ r : ℝ,
      (P.dirs i, P.biases i) ≠ (r • P.dirs j, r * P.biases j))
    (hinter : ∀ i, (openUnitCube d ∩ partitionHyperplane (P.dirs i) (P.biases i)).Nonempty) :
    LinearIndependent ℝ (fun s : Fin N ↦ partialWeightL2 Real.continuous_relu P s) := by
  simpa [partialWeightL2_def] using
    linearIndependent_ridgeAtomL2_relu_of_inter_openUnitCube hw hpair hinter

/-- Negative sharpness witness for ReLU on `[0, 1]`: three pairwise non-proportional
`Real.relu` neurons (`d = 1, N = 3`) whose hyperplanes miss `[0, 1]` are linearly dependent in
`Lp ℝ 2 (unitCubeVolume 1)`. -/
theorem witness_relu_not_linearIndependent_unitCube_of_disjoint :
    ∃ (w : Fin 3 → EuclideanSpace ℝ (Fin 1)) (θ : Fin 3 → ℝ),
      (∀ i, w i ≠ 0) ∧ (∀ i j, i ≠ j → ∀ r : ℝ, (w i, θ i) ≠ (r • w j, r * θ j)) ∧
      ¬ LinearIndependent ℝ
          (fun i : Fin 3 ↦ ridgeAtomL2 Real.relu Real.continuous_relu (w i) (θ i)) := by
  let w : Fin 3 → EuclideanSpace ℝ (Fin 1) := fun _ ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ))
  let θ : Fin 3 → ℝ := ![1, 2, 3]
  refine ⟨w, θ, fun i h ↦ ?_, fun i j hij r h ↦ ?_, fun hli ↦ ?_⟩
  · have := congrArg (fun u : EuclideanSpace ℝ (Fin 1) ↦ u 0) h; simp [w] at this
  · have hr : r = 1 := by
      have := (congrArg (fun p ↦ p.1 0) h).symm; simpa [w] using this
    have hθ : θ i = θ j := by
      have := congrArg Prod.snd h; simpa [hr] using this
    fin_cases i <;> fin_cases j <;> simp [θ] at hij hθ
  · let c : Fin 3 → ℝ := ![1, -2, 1]
    have hcC : ∑ i : Fin 3, c i • ridgeAtomC Real.relu Real.continuous_relu (w i) (θ i) = 0 := by
      ext x
      have hx0 : 0 ≤ x.1 0 := (x.2 0).1
      have hi : ∀ i : Fin 3, ⟪w i, x.1⟫_ℝ = x.1 0 := fun _ ↦ by simp [w, PiLp.inner_apply]
      change (∑ i : Fin 3, c i • ridgeAtomC Real.relu Real.continuous_relu (w i) (θ i)) x = 0
      rw [ContinuousMap.coe_sum, Finset.sum_apply]
      have hterm : ∀ i : Fin 3,
          (c i • ridgeAtomC Real.relu Real.continuous_relu (w i) (θ i)) x =
            c i * Real.relu (⟪w i, x.1⟫_ℝ + θ i) := fun i ↦ by
        rw [ContinuousMap.coe_smul, Pi.smul_apply, smul_eq_mul, ridgeAtomC_apply, ridgeAtom_def]
      simp_rw [hterm, hi, Fin.sum_univ_three, c, θ, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Real.relu_def]
      rw [max_eq_right (by linarith), max_eq_right (by linarith), max_eq_right (by linarith)]
      ring
    have h0 : ∑ i : Fin 3, c i • ridgeAtomL2 Real.relu Real.continuous_relu (w i) (θ i) = 0 := by
      calc _ = unitCubeToLp 1 (∑ i : Fin 3, c i • ridgeAtomC Real.relu Real.continuous_relu
            (w i) (θ i)) := by
            rw [map_sum]; exact Finset.sum_congr rfl fun i _ ↦ by
              rw [map_smul, unitCubeToLp_ridgeAtomC]
        _ = 0 := by rw [hcC, map_zero]
    have hc0 := (Fintype.linearIndependent_iff.mp hli c h0) 0
    simp [c] at hc0

end LinearIndependence

end ShallowNetwork
