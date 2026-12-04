/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.FunctionalSpaces.HomogeneousBesov.BonyParaproduct

import PaperLib.Analysis.FunctionalSpaces.HomogeneousBesov.LpEmbedding
import PaperLib.Analysis.FunctionalSpaces.HomogeneousBesov.Product
import TauCeti.Analysis.Distribution.SchwartzSpace.Gaussian
import TauCeti.Analysis.Distribution.TemperedDistribution.Bernstein
import TauCeti.Analysis.Distribution.TemperedDistribution.FourierMultiplier
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Analysis.Normed.Lp.Basic

/-!
# Subcritical Bilinear Product Theorem in Homogeneous Besov Spaces

Building on `PaperLib.Analysis.FunctionalSpaces.HomogeneousBesov.BonyParaproduct`, this module
defines the canonical homogeneous Besov product `homBesovMul` as the weak-* limit of symmetric
dyadic partial-sum products `(P_N u)(P_N v)` and proves its sharp subcritical bilinear estimate
directly on `\mathcal{S}'_h(E; ℂ) ∩ \dot{B}^s_{p,q}(E; ℂ)` without auxiliary global `L^{p₂}`
hypotheses:

1. **Partial-sum and limit products** (`homBesovPartialSumMul`, `homBesovMul`): symmetry,
   linearity, and `Lᵖ`/`L^∞` compatibility (`exists_homBesovPartialSum_lp_top_of_memHomBesov`).
2. **Subcritical bilinear product theorem** (`exists_memHomBesov_homBesovMul_le`): for
   `n = dim_{\mathbb{R}} E ≥ 1`, `1 ≤ p < ∞`, and `s > 0`, `s < n / p`,
   `max 0 (n * (2 / p - 1)) < 2 * s`, there exists `C > 0` independent of `q, u, v` such that
   for all `1 ≤ q ≤ ∞` and `u, v ∈ \mathcal{S}'_h ∩ \dot{B}^s_{p,q}`, `(P_N u)(P_N v)` converges
   pointwise on `𝓢(E, ℂ)` to `homBesovMul φ u v ∈ \mathcal{S}'_h ∩ \dot{B}^{2s - n/p}_{p,q}` with
   `‖homBesovMul φ u v‖_{\dot{B}^{2s - n/p}_{p,q}} ≤ C ‖u‖_{\dot{B}^s_{p,q}} ‖v‖_{\dot{B}^s_{p,q}}`.
3. **Algebraic properties, `L^{p₁} × L^{p₂}` consistency, and Gaussian witness**:
   `homBesovMul_comm`, `homBesovMul_add_left`, `homBesovMul_add_right`, `homBesovMul_smul_left`,
   `homBesovMul_smul_right`, `homBesovMul_eq_mulLp`, `homBesovMul_eq_schwartz_mul`, and
   `exists_memHomBesov_homBesovMul_pos`.

## Main declarations

* `TemperedDistribution.homBesovPartialSumMul`, `TemperedDistribution.homBesovMul`
* `TemperedDistribution.exists_homBesovPartialSum_lp_top_of_memHomBesov`
* `TemperedDistribution.exists_memHomBesov_homBesovMul_le`
* `TemperedDistribution.homBesovMul_comm`, `TemperedDistribution.homBesovMul_add_left`,
  `TemperedDistribution.homBesovMul_add_right`, `TemperedDistribution.homBesovMul_smul_left`,
  `TemperedDistribution.homBesovMul_smul_right`
* `TemperedDistribution.homBesovMul_eq_mulLp`, `TemperedDistribution.homBesovMul_eq_schwartz_mul`
* `TemperedDistribution.exists_memHomBesov_homBesovMul_pos`
-/

@[expose] public section

noncomputable section

open Metric Set MeasureTheory Filter Topology FourierTransform
open scoped ENNReal SchwartzMap LineDeriv

namespace TemperedDistribution

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℂ F]

/-! ### Partial-sum products and canonical homogeneous Besov product -/

section Definitions

private lemma lp_eq_of_td_eq {r : ℝ≥0∞} [Fact (1 ≤ r)]
    {f g : Lp ℂ r (volume : Measure E)} (h : (f : 𝓢'(E, ℂ)) = (g : 𝓢'(E, ℂ))) : f = g :=
  LinearMap.ker_eq_bot.1 Lp.ker_toTemperedDistributionCLM_eq_bot <| by
    simpa only [ContinuousLinearMap.coe_coe, Lp.toTemperedDistributionCLM_apply] using h

private lemma ae_eq_of_td_eq {p₁ p₂ : ℝ≥0∞} [Fact (1 ≤ p₁)] [Fact (1 ≤ p₂)]
    {f : Lp ℂ p₁ (volume : Measure E)} {g : Lp ℂ p₂ (volume : Measure E)}
    (h : (f : 𝓢'(E, ℂ)) = (g : 𝓢'(E, ℂ))) : (f : E → ℂ) =ᵐ[volume] (g : E → ℂ) :=
  Lp.ae_eq_of_toTemperedDistribution_apply_eq f
    ((Lp.memLp g).locallyIntegrable Fact.out) fun ψ ↦ by
      rw [h, Lp.toTemperedDistribution_apply]

private lemma toTemperedDistribution_eq_of_ae_eq {p₁ p₂ : ℝ≥0∞} [Fact (1 ≤ p₁)] [Fact (1 ≤ p₂)]
    (f : Lp ℂ p₁ (volume : Measure E)) (g : Lp ℂ p₂ (volume : Measure E))
    (h : (f : E → ℂ) =ᵐ[volume] (g : E → ℂ)) : (f : 𝓢'(E, ℂ)) = (g : 𝓢'(E, ℂ)) := by
  ext ψ; simp only [Lp.toTemperedDistribution_apply]
  exact integral_congr_ae (h.mono fun x hx ↦ by dsimp only; rw [hx])

private lemma holderTriple_top : ENNReal.HolderTriple ∞ ∞ ∞ := ⟨by simp⟩

private lemma fact_two_mul {p : ℝ≥0∞} [Fact (1 ≤ p)] : Fact (1 ≤ 2 * p) :=
  ⟨one_le_two.trans (by
    calc (2 : ℝ≥0∞) = 2 * 1 := (mul_one 2).symm
      _ ≤ 2 * p := mul_le_mul_of_nonneg_left Fact.out bot_le)⟩

private lemma holderTriple_two_mul (p : ℝ≥0∞) : ENNReal.HolderTriple (2 * p) (2 * p) p := ⟨by
  rw [ENNReal.mul_inv (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top), ← two_mul,
    ← mul_assoc, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]⟩

private def mulLp {p q r : ℝ≥0∞} [ENNReal.HolderTriple p q r]
    (f : Lp ℂ p (volume : Measure E)) (g : Lp ℂ q (volume : Measure E)) :
    Lp ℂ r (volume : Measure E) :=
  ((Lp.memLp f).mul (r := r) (Lp.memLp g)).toLp (fun x ↦ f x * g x)

private lemma coeFn_mulLp {p q r : ℝ≥0∞} [ENNReal.HolderTriple p q r]
    (f : Lp ℂ p (volume : Measure E)) (g : Lp ℂ q (volume : Measure E)) :
    (mulLp (r := r) f g : E → ℂ) =ᵐ[volume] fun x ↦ f x * g x :=
  ((Lp.memLp f).mul (r := r) (Lp.memLp g)).coeFn_toLp

private lemma norm_mulLp_le {p q r : ℝ≥0∞} [ENNReal.HolderTriple p q r]
    (f : Lp ℂ p (volume : Measure E)) (g : Lp ℂ q (volume : Measure E)) :
    ‖mulLp (r := r) f g‖ ≤ ‖f‖ * ‖g‖ := by
  have he := eLpNorm_le_eLpNorm_mul_eLpNorm (μ := (volume : Measure E)) (p := p) (q := q) (r := r)
    (· * ·) 1 continuous_mul (Lp.aestronglyMeasurable f) (Lp.aestronglyMeasurable g)
    (Filter.Eventually.of_forall fun _ ↦ by simp)
  rw [ENNReal.coe_one, one_mul] at he
  rw [mulLp, Lp.norm_toLp, Lp.norm_def, Lp.norm_def, ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono
    (ENNReal.mul_ne_top (Lp.eLpNorm_lt_top f).ne (Lp.eLpNorm_lt_top g).ne) he

private theorem toLp_mul_tendsto {p₁ p₂ r : ℝ≥0∞} [Fact (1 ≤ p₁)] [Fact (1 ≤ p₂)] [Fact (1 ≤ r)]
    [ENNReal.HolderTriple p₁ p₂ r]
    {a : ℕ → Lp ℂ p₁ (volume : Measure E)} {a₀ : Lp ℂ p₁ (volume : Measure E)}
    {b : ℕ → Lp ℂ p₂ (volume : Measure E)} {b₀ : Lp ℂ p₂ (volume : Measure E)}
    (ha : Tendsto a atTop (𝓝 a₀)) (hb : Tendsto b atTop (𝓝 b₀)) :
    Tendsto (fun N : ℕ ↦ mulLp (r := r) (a N) (b N)) atTop (𝓝 (mulLp (r := r) a₀ b₀)) := by
  have hbound (N : ℕ) :
      ‖mulLp (r := r) (a N) (b N) - mulLp (r := r) a₀ b₀‖ ≤
        ‖a N - a₀‖ * ‖b N‖ + ‖a₀‖ * ‖b N - b₀‖ := by
    have hsplit : mulLp (r := r) (a N) (b N) - mulLp (r := r) a₀ b₀ =
        mulLp (r := r) (a N - a₀) (b N) + mulLp (r := r) a₀ (b N - b₀) := by
      refine Lp.ext ?_
      filter_upwards [coeFn_mulLp (r := r) (a N) (b N), coeFn_mulLp (r := r) a₀ b₀,
        coeFn_mulLp (r := r) (a N - a₀) (b N), coeFn_mulLp (r := r) a₀ (b N - b₀),
        Lp.coeFn_sub (mulLp (r := r) (a N) (b N)) (mulLp (r := r) a₀ b₀),
        Lp.coeFn_add (mulLp (r := r) (a N - a₀) (b N)) (mulLp (r := r) a₀ (b N - b₀)),
        Lp.coeFn_sub (a N) a₀, Lp.coeFn_sub (b N) b₀] with x x1 x2 x3 x4 hs ha' sa sb
      rw [hs, ha', Pi.sub_apply, Pi.add_apply, x1, x2, x3, x4, sa, sb, Pi.sub_apply, Pi.sub_apply]
      ring
    exact hsplit ▸ (norm_add_le _ _).trans
      (add_le_add (norm_mulLp_le (a N - a₀) (b N)) (norm_mulLp_le a₀ (b N - b₀)))
  refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ ↦ norm_nonneg _) hbound ?_)
  simpa only [zero_mul, mul_zero, add_zero] using
    ((tendsto_iff_norm_sub_tendsto_zero.1 ha).mul hb.norm).add
      (tendsto_const_nhds.mul (tendsto_iff_norm_sub_tendsto_zero.1 hb))

private lemma mulLp_sum_left {ι : Type*} {p q r : ℝ≥0∞} [ENNReal.HolderTriple p q r]
    (s : Finset ι) (a : ι → Lp ℂ p (volume : Measure E)) (b : Lp ℂ q (volume : Measure E)) :
    mulLp (r := r) (∑ i ∈ s, a i) b = ∑ i ∈ s, mulLp (r := r) (a i) b := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine Lp.ext ?_
    filter_upwards [coeFn_mulLp (r := r) (0 : Lp ℂ p volume) b, Lp.coeFn_zero ℂ p volume,
      Lp.coeFn_zero ℂ r volume] with x h1 h2 h3
    simp only [Finset.sum_empty] at h1 ⊢; rw [h1, h2, h3, Pi.zero_apply, zero_mul]
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    rw [← ih]
    refine Lp.ext ?_
    filter_upwards [coeFn_mulLp (r := r) (a i + ∑ j ∈ s, a j) b,
      Lp.coeFn_add (mulLp (r := r) (a i) b) (mulLp (r := r) (∑ j ∈ s, a j) b),
      coeFn_mulLp (r := r) (a i) b, coeFn_mulLp (r := r) (∑ j ∈ s, a j) b,
      Lp.coeFn_add (a i) (∑ j ∈ s, a j)] with x h0 h1 h2 h3 hadd
    rw [h0, h1, Pi.add_apply, h2, h3, hadd, Pi.add_apply, add_mul]

private lemma mulLp_sum_right {ι : Type*} {p q r : ℝ≥0∞} [ENNReal.HolderTriple p q r]
    (a : Lp ℂ p (volume : Measure E)) (s : Finset ι) (b : ι → Lp ℂ q (volume : Measure E)) :
    mulLp (r := r) a (∑ j ∈ s, b j) = ∑ j ∈ s, mulLp (r := r) a (b j) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine Lp.ext ?_
    filter_upwards [coeFn_mulLp (r := r) a (0 : Lp ℂ q volume), Lp.coeFn_zero ℂ q volume,
      Lp.coeFn_zero ℂ r volume] with x h1 h2 h3
    simp only [Finset.sum_empty] at h1 ⊢; rw [h1, h2, h3, Pi.zero_apply, mul_zero]
  | insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    rw [← ih]
    refine Lp.ext ?_
    filter_upwards [coeFn_mulLp (r := r) a (b j + ∑ k ∈ s, b k),
      Lp.coeFn_add (mulLp (r := r) a (b j)) (mulLp (r := r) a (∑ k ∈ s, b k)),
      coeFn_mulLp (r := r) a (b j), coeFn_mulLp (r := r) a (∑ k ∈ s, b k),
      Lp.coeFn_add (b j) (∑ k ∈ s, b k)] with x h0 h1 h2 h3 hadd
    rw [h0, h1, Pi.add_apply, h2, h3, hadd, Pi.add_apply, mul_add]

private lemma coeFn_finset_sum_lp {ι : Type*} {r : ℝ≥0∞} (t : Finset ι)
    (f : ι → Lp ℂ r (volume : Measure E)) :
    ((∑ i ∈ t, f i : Lp ℂ r (volume : Measure E)) : E → ℂ) =ᵐ[volume]
      fun x ↦ ∑ i ∈ t, f i x := by
  classical
  induction t using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact Lp.coeFn_zero ℂ r volume
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    filter_upwards [Lp.coeFn_add (f a) (∑ i ∈ s, f i), ih] with x hadd hih
    rw [hadd, Pi.add_apply, hih]

private lemma tendsto_finset_sum' {ι α M : Type*} [AddCommMonoid M] [TopologicalSpace M]
    [ContinuousAdd M] {l : Filter α} (s : Finset ι) {f : ι → α → M} {a : ι → M}
    (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (a i))) :
    Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (𝓝 (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- Product `(P_N u)(P_N v)` of the `N`-th symmetric homogeneous dyadic partial sums in
`𝓢'(E, ℂ)`, whenever both `P_N u` and `P_N v` are represented in `L^∞(E, ℂ)` (and `0`
otherwise). -/
def homBesovPartialSumMul (φ : ContDiffBump (0 : E)) (N : ℕ) (u v : 𝓢'(E, ℂ)) : 𝓢'(E, ℂ) :=
  @dite (𝓢'(E, ℂ))
    ((∃ pu : Lp ℂ ∞ (volume : Measure E), homBesovPartialSum ℂ φ N u = (pu : 𝓢'(E, ℂ))) ∧
      (∃ pv : Lp ℂ ∞ (volume : Measure E), homBesovPartialSum ℂ φ N v = (pv : 𝓢'(E, ℂ))))
    (Classical.propDecidable _)
    (fun h ↦ by
      let _ : ENNReal.HolderTriple ∞ ∞ ∞ := ⟨by simp⟩
      exact ((((Lp.memLp h.1.choose).mul (r := ∞) (Lp.memLp h.2.choose)).toLp
        (fun x ↦ h.1.choose x * h.2.choose x) : Lp ℂ ∞ (volume : Measure E)) : 𝓢'(E, ℂ)))
    (fun _ ↦ 0)

/-- Unfolding `TemperedDistribution.homBesovPartialSumMul`. -/
theorem homBesovPartialSumMul_def (φ : ContDiffBump (0 : E)) (N : ℕ) (u v : 𝓢'(E, ℂ)) :
    homBesovPartialSumMul φ N u v =
      @dite (𝓢'(E, ℂ))
        ((∃ pu : Lp ℂ ∞ (volume : Measure E), homBesovPartialSum ℂ φ N u = (pu : 𝓢'(E, ℂ))) ∧
          (∃ pv : Lp ℂ ∞ (volume : Measure E), homBesovPartialSum ℂ φ N v = (pv : 𝓢'(E, ℂ))))
        (Classical.propDecidable _)
        (fun h ↦ by
          let _ : ENNReal.HolderTriple ∞ ∞ ∞ := ⟨by simp⟩
          exact ((((Lp.memLp h.1.choose).mul (r := ∞) (Lp.memLp h.2.choose)).toLp
            (fun x ↦ h.1.choose x * h.2.choose x) : Lp ℂ ∞ (volume : Measure E)) : 𝓢'(E, ℂ)))
        (fun _ ↦ 0) := rfl

/-- Evaluation of `homBesovPartialSumMul` on any `L^{p₁} × L^{p₂} → L^r` pair representing
`P_N u` and `P_N v`, provided both also admit `L^∞` representations. -/
theorem homBesovPartialSumMul_eq_of_lp {φ : ContDiffBump (0 : E)} {N : ℕ} {u v : 𝓢'(E, ℂ)}
    {p₁ p₂ r : ℝ≥0∞} [Fact (1 ≤ p₁)] [Fact (1 ≤ p₂)] [Fact (1 ≤ r)]
    [ENNReal.HolderTriple p₁ p₂ r]
    (hu_inf : ∃ pu₀ : Lp ℂ ∞ (volume : Measure E), homBesovPartialSum ℂ φ N u = (pu₀ : 𝓢'(E, ℂ)))
    (hv_inf : ∃ pv₀ : Lp ℂ ∞ (volume : Measure E), homBesovPartialSum ℂ φ N v = (pv₀ : 𝓢'(E, ℂ)))
    {pu : Lp ℂ p₁ (volume : Measure E)} {pv : Lp ℂ p₂ (volume : Measure E)}
    (hu : homBesovPartialSum ℂ φ N u = (pu : 𝓢'(E, ℂ)))
    (hv : homBesovPartialSum ℂ φ N v = (pv : 𝓢'(E, ℂ))) :
    homBesovPartialSumMul φ N u v =
      (((Lp.memLp pu).mul (r := r) (Lp.memLp pv)).toLp (fun x ↦ pu x * pv x) : 𝓢'(E, ℂ)) := by
  have hex : (∃ pu₀ : Lp ℂ ∞ (volume : Measure E), homBesovPartialSum ℂ φ N u = (pu₀ : 𝓢'(E, ℂ))) ∧
      (∃ pv₀ : Lp ℂ ∞ (volume : Measure E), homBesovPartialSum ℂ φ N v = (pv₀ : 𝓢'(E, ℂ))) :=
    ⟨hu_inf, hv_inf⟩
  rw [homBesovPartialSumMul_def, dite_eq_left_of_eq_true (eq_true hex)]
  let _ : ENNReal.HolderTriple ∞ ∞ ∞ := holderTriple_top
  refine toTemperedDistribution_eq_of_ae_eq _ _ ?_
  have huae : (hex.1.choose : E → ℂ) =ᵐ[volume] (pu : E → ℂ) :=
    ae_eq_of_td_eq (hex.1.choose_spec.symm.trans hu)
  have hvae : (hex.2.choose : E → ℂ) =ᵐ[volume] (pv : E → ℂ) :=
    ae_eq_of_td_eq (hex.2.choose_spec.symm.trans hv)
  filter_upwards [coeFn_mulLp (r := ∞) hex.1.choose hex.2.choose,
    coeFn_mulLp (r := r) pu pv, huae, hvae] with x hx1 hx2 ha hb
  exact hx1.trans (by rw [ha, hb, ← hx2]; rfl)

/-- Commutativity of `TemperedDistribution.homBesovPartialSumMul`. -/
theorem homBesovPartialSumMul_comm (φ : ContDiffBump (0 : E)) (N : ℕ) (u v : 𝓢'(E, ℂ)) :
    homBesovPartialSumMul φ N u v = homBesovPartialSumMul φ N v u := by
  rw [homBesovPartialSumMul_def, homBesovPartialSumMul_def]
  split_ifs with h1 h2 h2
  · let _ : ENNReal.HolderTriple ∞ ∞ ∞ := holderTriple_top
    have hpu : h1.1.choose = h2.2.choose :=
      lp_eq_of_td_eq (h1.1.choose_spec.symm.trans h2.2.choose_spec)
    have hpv : h1.2.choose = h2.1.choose :=
      lp_eq_of_td_eq (h1.2.choose_spec.symm.trans h2.1.choose_spec)
    refine toTemperedDistribution_eq_of_ae_eq _ _ ?_
    filter_upwards [coeFn_mulLp (r := ∞) h1.1.choose h1.2.choose,
      coeFn_mulLp (r := ∞) h2.1.choose h2.2.choose] with x hx1 hx2
    exact hx1.trans (by rw [hpu, hpv, mul_comm, ← hx2]; rfl)
  · exfalso; exact h2 ⟨h1.2, h1.1⟩
  · exfalso; exact h1 ⟨h2.2, h2.1⟩
  · rfl

@[simp]
theorem homBesovPartialSumMul_zero_left (φ : ContDiffBump (0 : E)) (N : ℕ) (v : 𝓢'(E, ℂ)) :
    homBesovPartialSumMul φ N 0 v = 0 := by
  rw [homBesovPartialSumMul_def]
  split_ifs with h
  · have hz : h.1.choose = 0 :=
      lp_eq_of_td_eq (by rw [← h.1.choose_spec, map_zero, Lp.toTemperedDistribution_zero])
    let _ : ENNReal.HolderTriple ∞ ∞ ∞ := holderTriple_top
    rw [toTemperedDistribution_eq_of_ae_eq _ (0 : Lp ℂ ∞ volume) ?_, Lp.toTemperedDistribution_zero]
    filter_upwards [coeFn_mulLp (r := ∞) h.1.choose h.2.choose, Lp.coeFn_zero ℂ ∞ volume,
      show (h.1.choose : E → ℂ) =ᵐ[volume] 0 from hz ▸ Lp.coeFn_zero ℂ ∞ volume] with x x1 x2 x3
    exact x1.trans (by rw [x3, x2, Pi.zero_apply, zero_mul])
  · rfl

@[simp]
theorem homBesovPartialSumMul_zero_right (φ : ContDiffBump (0 : E)) (N : ℕ) (u : 𝓢'(E, ℂ)) :
    homBesovPartialSumMul φ N u 0 = 0 := by
  rw [homBesovPartialSumMul_comm, homBesovPartialSumMul_zero_left]

private lemma homBesovPartialSumMul_add_left_of_lp (φ : ContDiffBump (0 : E)) (N : ℕ)
    {u₁ u₂ v : 𝓢'(E, ℂ)}
    (hu₁ : ∃ pu₁ : Lp ℂ ∞ (volume : Measure E), homBesovPartialSum ℂ φ N u₁ = (pu₁ : 𝓢'(E, ℂ)))
    (hu₂ : ∃ pu₂ : Lp ℂ ∞ (volume : Measure E), homBesovPartialSum ℂ φ N u₂ = (pu₂ : 𝓢'(E, ℂ)))
    (hv : ∃ pv : Lp ℂ ∞ (volume : Measure E), homBesovPartialSum ℂ φ N v = (pv : 𝓢'(E, ℂ))) :
    homBesovPartialSumMul φ N (u₁ + u₂) v =
      homBesovPartialSumMul φ N u₁ v + homBesovPartialSumMul φ N u₂ v := by
  obtain ⟨pu₁, hpu₁⟩ := hu₁; obtain ⟨pu₂, hpu₂⟩ := hu₂; obtain ⟨pv, hpv⟩ := hv
  have hsum : homBesovPartialSum ℂ φ N (u₁ + u₂) = ((pu₁ + pu₂ : Lp ℂ ∞ volume) : 𝓢'(E, ℂ)) := by
    rw [map_add, hpu₁, hpu₂, Lp.toTemperedDistribution_add]
  let _ : ENNReal.HolderTriple ∞ ∞ ∞ := holderTriple_top
  rw [homBesovPartialSumMul_eq_of_lp (r := ∞) ⟨pu₁ + pu₂, hsum⟩ ⟨pv, hpv⟩ hsum hpv,
    homBesovPartialSumMul_eq_of_lp (r := ∞) ⟨pu₁, hpu₁⟩ ⟨pv, hpv⟩ hpu₁ hpv,
    homBesovPartialSumMul_eq_of_lp (r := ∞) ⟨pu₂, hpu₂⟩ ⟨pv, hpv⟩ hpu₂ hpv,
    ← Lp.toTemperedDistribution_add]
  refine toTemperedDistribution_eq_of_ae_eq _ _ ?_
  filter_upwards [coeFn_mulLp (r := ∞) (pu₁ + pu₂) pv,
    Lp.coeFn_add (mulLp (r := ∞) pu₁ pv) (mulLp (r := ∞) pu₂ pv),
    coeFn_mulLp (r := ∞) pu₁ pv, coeFn_mulLp (r := ∞) pu₂ pv, Lp.coeFn_add pu₁ pu₂]
    with x h0 h1 h2 h3 ha
  exact h0.trans (by rw [ha, Pi.add_apply, add_mul, ← h2, ← h3, ← Pi.add_apply, ← h1]; rfl)

private lemma homBesovPartialSumMul_smul_left_of_lp (φ : ContDiffBump (0 : E)) (N : ℕ)
    (c : ℂ) {u v : 𝓢'(E, ℂ)}
    (hu : ∃ pu : Lp ℂ ∞ (volume : Measure E), homBesovPartialSum ℂ φ N u = (pu : 𝓢'(E, ℂ)))
    (hv : ∃ pv : Lp ℂ ∞ (volume : Measure E), homBesovPartialSum ℂ φ N v = (pv : 𝓢'(E, ℂ))) :
    homBesovPartialSumMul φ N (c • u) v = c • homBesovPartialSumMul φ N u v := by
  obtain ⟨pu, hpu⟩ := hu; obtain ⟨pv, hpv⟩ := hv
  have hsm : homBesovPartialSum ℂ φ N (c • u) = ((c • pu : Lp ℂ ∞ volume) : 𝓢'(E, ℂ)) := by
    rw [map_smul, hpu, Lp.toTemperedDistribution_smul]
  let _ : ENNReal.HolderTriple ∞ ∞ ∞ := holderTriple_top
  rw [homBesovPartialSumMul_eq_of_lp (r := ∞) ⟨c • pu, hsm⟩ ⟨pv, hpv⟩ hsm hpv,
    homBesovPartialSumMul_eq_of_lp (r := ∞) ⟨pu, hpu⟩ ⟨pv, hpv⟩ hpu hpv,
    ← Lp.toTemperedDistribution_smul]
  refine toTemperedDistribution_eq_of_ae_eq _ _ ?_
  filter_upwards [coeFn_mulLp (r := ∞) (c • pu) pv,
    Lp.coeFn_smul c (mulLp (r := ∞) pu pv),
    coeFn_mulLp (r := ∞) pu pv, Lp.coeFn_smul c pu] with x h0 h1 h2 ha
  exact h0.trans (by rw [ha, Pi.smul_apply, smul_eq_mul, mul_assoc, ← h2, ← smul_eq_mul,
    ← Pi.smul_apply, ← h1]; rfl)

/-- Canonical homogeneous Besov product `u ·_h v` in `𝓢'(E, ℂ)`, defined as the weak-* limit of
`(P_N u)(P_N v)` in `𝓢'(E, ℂ)` whenever it exists (and `0` otherwise). -/
def homBesovMul (φ : ContDiffBump (0 : E)) (u v : 𝓢'(E, ℂ)) : 𝓢'(E, ℂ) :=
  @dite (𝓢'(E, ℂ))
    (∃ w : 𝓢'(E, ℂ),
      ∀ ψ : 𝓢(E, ℂ), Tendsto (fun N : ℕ ↦ homBesovPartialSumMul φ N u v ψ) atTop (𝓝 (w ψ)))
    (Classical.propDecidable _)
    (fun h ↦ h.choose)
    (fun _ ↦ 0)

/-- Unfolding `TemperedDistribution.homBesovMul`. -/
theorem homBesovMul_def (φ : ContDiffBump (0 : E)) (u v : 𝓢'(E, ℂ)) :
    homBesovMul φ u v =
      @dite (𝓢'(E, ℂ))
        (∃ w : 𝓢'(E, ℂ),
          ∀ ψ : 𝓢(E, ℂ), Tendsto (fun N : ℕ ↦ homBesovPartialSumMul φ N u v ψ) atTop (𝓝 (w ψ)))
        (Classical.propDecidable _)
        (fun h ↦ h.choose)
        (fun _ ↦ 0) := rfl

/-- Characterization of `TemperedDistribution.homBesovMul` via weak-* convergence of
`homBesovPartialSumMul`. -/
theorem homBesovMul_eq_of_tendsto {φ : ContDiffBump (0 : E)} {u v w : 𝓢'(E, ℂ)}
    (hw : ∀ ψ : 𝓢(E, ℂ), Tendsto (fun N : ℕ ↦ homBesovPartialSumMul φ N u v ψ) atTop (𝓝 (w ψ))) :
    homBesovMul φ u v = w := by
  have hex : ∃ w₀ : 𝓢'(E, ℂ), ∀ ψ : 𝓢(E, ℂ),
      Tendsto (fun N : ℕ ↦ homBesovPartialSumMul φ N u v ψ) atTop (𝓝 (w₀ ψ)) := ⟨w, hw⟩
  rw [homBesovMul_def, dite_eq_left_of_eq_true (eq_true hex)]
  ext ψ; exact tendsto_nhds_unique (hex.choose_spec ψ) (hw ψ)

/-- Commutativity of `TemperedDistribution.homBesovMul`. -/
theorem homBesovMul_comm (φ : ContDiffBump (0 : E)) (u v : 𝓢'(E, ℂ)) :
    homBesovMul φ u v = homBesovMul φ v u := by
  rw [homBesovMul_def, homBesovMul_def]
  split_ifs with h1 h2 h2
  · ext ψ
    exact tendsto_nhds_unique (h1.choose_spec ψ)
      ((h2.choose_spec ψ).congr fun N ↦ by rw [homBesovPartialSumMul_comm])
  · exfalso; obtain ⟨w, hw⟩ := h1
    exact h2 ⟨w, fun ψ ↦ (hw ψ).congr fun N ↦ by rw [homBesovPartialSumMul_comm]⟩
  · exfalso; obtain ⟨w, hw⟩ := h2
    exact h1 ⟨w, fun ψ ↦ (hw ψ).congr fun N ↦ by rw [homBesovPartialSumMul_comm]⟩
  · rfl

@[simp]
theorem homBesovMul_zero_left (φ : ContDiffBump (0 : E)) (v : 𝓢'(E, ℂ)) :
    homBesovMul φ 0 v = 0 :=
  homBesovMul_eq_of_tendsto fun _ ↦ by
    simp_rw [homBesovPartialSumMul_zero_left, zero_apply]; exact tendsto_const_nhds

@[simp]
theorem homBesovMul_zero_right (φ : ContDiffBump (0 : E)) (u : 𝓢'(E, ℂ)) :
    homBesovMul φ u 0 = 0 := by
  rw [homBesovMul_comm, homBesovMul_zero_left]

/-- Every distribution in `\dot{B}^s_{p,q}` has `L^p` and `L^∞` dyadic partial sums `P_N u`. -/
theorem exists_homBesovPartialSum_lp_top_of_memHomBesov [CompleteSpace F]
    (φ : ContDiffBump (0 : E)) {s : ℝ} {p q : ℝ≥0∞} [Fact (1 ≤ p)] {u : 𝓢'(E, F)}
    (hu : u.MemHomBesov φ s p q) (N : ℕ) :
    (∃ pup : Lp F p (volume : Measure E), homBesovPartialSum F φ N u = (pup : 𝓢'(E, F))) ∧
      ∃ pu : Lp F ∞ (volume : Measure E), homBesovPartialSum F φ N u = (pu : 𝓢'(E, F)) := by
  obtain ⟨f, hf, _⟩ := memHomBesov_iff.1 hu
  obtain ⟨_, _, hB⟩ := exists_homLittlewoodPaleyBlock_eq_and_norm_le_of_le (F := F) φ
    (p := p) (r := ∞) le_top
  choose g hg _ using fun j : ℤ ↦ hB j u (f j) (hf j)
  refine ⟨⟨∑ j ∈ Finset.Icc (-(N : ℤ)) N, f j, ?_⟩,
    ⟨∑ j ∈ Finset.Icc (-(N : ℤ)) N, g j, ?_⟩⟩ <;>
  · rw [homBesovPartialSum_def, sum_apply, Lp.toTemperedDistribution_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by first | exact hf j | exact hg j

end Definitions

/-! ### Blockwise `Lᵖ` convergence and subcritical bilinear product theorem -/

section SubcriticalProduct

private theorem tendsto_paraproduct_blockLp (φ : ContDiffBump (0 : E)) {s : ℝ}
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hs_sub : s < (Module.finrank ℝ E : ℝ) / p.toReal)
    {q : ℝ≥0∞} [Fact (1 ≤ 2 * p)] [ENNReal.HolderTriple (2 * p) (2 * p) p]
    {u v : 𝓢'(E, ℂ)}
    (hu_r : IsHomRealized φ u) (hu_m : u.MemHomBesov φ s p q)
    (u2p v2p : ℤ → Lp ℂ (2 * p) (volume : Measure E))
    (vp : ℤ → Lp ℂ p (volume : Measure E))
    (hu2p : ∀ ℓ : ℤ, homLittlewoodPaleyBlock ℂ φ ℓ u = (u2p ℓ : 𝓢'(E, ℂ)))
    (hv2p : ∀ k : ℤ, homLittlewoodPaleyBlock ℂ φ k v = (v2p k : 𝓢'(E, ℂ)))
    (hvp : ∀ k : ℤ, homLittlewoodPaleyBlock ℂ φ k v = (vp k : 𝓢'(E, ℂ)))
    (M L₀ : ℕ)
    (hzero : ∀ (N : ℕ) (j k : ℤ), j + (L₀ : ℕ) ≤ k ∨ k + (L₀ : ℕ) ≤ j →
      let S : Finset ℤ := Finset.Icc (-(N : ℤ)) N
      homLittlewoodPaleyBlock ℂ φ j
        (mulLp (r := p) (∑ ℓ ∈ S.filter (· ≤ k - (M : ℤ) - 1), u2p ℓ) (v2p k) :
          𝓢'(E, ℂ)) = 0)
    (j : ℤ) :
    let T : ℕ → Lp ℂ p (volume : Measure E) := fun N ↦ ∑ k ∈ Finset.Icc (-(N : ℤ)) N,
      mulLp (r := p) (∑ ℓ ∈ (Finset.Icc (-(N : ℤ)) N).filter (· ≤ k - (M : ℤ) - 1), u2p ℓ)
        (v2p k)
    ∃ g : Lp ℂ p (volume : Measure E),
      Tendsto (fun N ↦ homLittlewoodPaleyBlockLp ℂ φ j p (T N)) atTop (𝓝 g) := by
  let _ : ENNReal.HolderTriple ∞ p p := ⟨by simp⟩
  have hu_inf : u.MemHomBesov φ s p ∞ := by
    simpa only [ENNReal.toReal_inv, sub_self, mul_zero, add_zero] using
      hu_m.mono_exponent le_rfl le_top
  have hs_lt : s < (Module.finrank ℝ E : ℝ) * p.toReal⁻¹ := by
    simpa only [div_eq_mul_inv] using hs_sub
  obtain ⟨C_S, hC_S, hS⟩ := exists_homLowFreqCutoff_eq_and_norm_top_le (F := ℂ) φ hs_lt (q := ∞)
  set α : ℝ := (Module.finrank ℝ E : ℝ) * p.toReal⁻¹ - s
  have hα : 0 < α := sub_pos.2 hs_lt
  let K_j : Finset ℤ := Finset.Icc (j - (L₀ : ℤ)) (j + (L₀ : ℤ))
  choose S_top hS_top hS_bd using fun a : ℤ ↦ hS hu_r hu_inf a
  have hS_neg_lim : Tendsto (fun N : ℕ ↦ S_top (-(N : ℤ) - 1)) atTop (𝓝 0) := by
    have hpow_lim :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (-α))
        (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.2 hα))).const_mul
        (C_S * (2 : ℝ) ^ (-α) * homBesovSeminorm φ s p ∞ u)
    rw [mul_zero] at hpow_lim
    refine tendsto_iff_norm_sub_tendsto_zero.2
      (squeeze_zero (fun _ ↦ norm_nonneg _) (fun N ↦ ?_) hpow_lim)
    rw [sub_zero]
    have hexp : (2 : ℝ) ^ (α * (-(N : ℤ) - 1 : ℤ)) =
        (2 : ℝ) ^ (-α) * ((2 : ℝ) ^ (-α)) ^ N := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two, ← Real.rpow_add two_pos]
      congr 1; push_cast; ring
    exact (hS_bd (-(N : ℤ) - 1)).trans_eq (by rw [hexp]; ring)
  let U_N : ℕ → ℤ → Lp ℂ (2 * p) (volume : Measure E) := fun N k ↦
    ∑ ℓ ∈ (Finset.Icc (-(N : ℤ)) N).filter (· ≤ k - (M : ℤ) - 1), u2p ℓ
  let term_lim : ℤ → Lp ℂ p (volume : Measure E) := fun k ↦
    homLittlewoodPaleyBlockLp ℂ φ j p (mulLp (r := p) (S_top (k - (M : ℤ) - 1)) (vp k))
  have hterm_lim (k : ℤ) :
      Tendsto (fun N : ℕ ↦ homLittlewoodPaleyBlockLp ℂ φ j p (mulLp (r := p) (U_N N k) (v2p k)))
        atTop (𝓝 (term_lim k)) := by
    have hmul_lim : Tendsto (fun N : ℕ ↦
        mulLp (r := p) (S_top (k - (M : ℤ) - 1) - S_top (-(N : ℤ) - 1)) (vp k))
        atTop (𝓝 (mulLp (r := p) (S_top (k - (M : ℤ) - 1)) (vp k))) :=
      toLp_mul_tendsto (by simpa only [sub_zero] using tendsto_const_nhds.sub hS_neg_lim)
        tendsto_const_nhds
    have hblk_lim := ((homLittlewoodPaleyBlockLp ℂ φ j p).continuous.tendsto _).comp hmul_lim
    refine hblk_lim.congr' (eventually_atTop.2 ⟨(k - (M : ℤ) - 1).natAbs + 1, fun N hN ↦ ?_⟩)
    have hmk_le : -(N : ℤ) - 1 ≤ k - (M : ℤ) - 1 := by omega
    have hIoc : (Finset.Icc (-(N : ℤ)) N).filter (· ≤ k - (M : ℤ) - 1) =
        Finset.Ioc (-(N : ℤ) - 1) (k - (M : ℤ) - 1) := by
      ext ℓ; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]; omega
    have hU_ae : (U_N N k : E → ℂ) =ᵐ[volume]
        ((S_top (k - (M : ℤ) - 1) - S_top (-(N : ℤ) - 1) : Lp ℂ ∞ (volume : Measure E)) :
          E → ℂ) := by
      refine ae_eq_of_td_eq ?_
      dsimp only [U_N]
      rw [hIoc, Lp.toTemperedDistribution_sum, Lp.toTemperedDistribution_sub, ← hS_top, ← hS_top,
        ← sub_apply, ← sum_homLittlewoodPaleyBlock_Ioc (F := ℂ) φ hmk_le, sum_apply]
      exact Finset.sum_congr rfl fun ℓ _ ↦ (hu2p ℓ).symm
    have hlp_eq : mulLp (r := p) (S_top (k - (M : ℤ) - 1) - S_top (-(N : ℤ) - 1)) (vp k) =
        mulLp (r := p) (U_N N k) (v2p k) := Lp.ext <| by
      filter_upwards [coeFn_mulLp (r := p) (S_top (k - (M : ℤ) - 1) - S_top (-(N : ℤ) - 1)) (vp k),
        coeFn_mulLp (r := p) (U_N N k) (v2p k), hU_ae,
        ae_eq_of_td_eq ((hv2p k).symm.trans (hvp k))] with x h1 h2 h3 h4
      rw [h1, h2, h3, h4]
    exact congrArg (homLittlewoodPaleyBlockLp ℂ φ j p) hlp_eq
  refine ⟨∑ k ∈ K_j, term_lim k,
    (tendsto_finset_sum' K_j fun k _ ↦ hterm_lim k).congr'
      (eventually_atTop.2 ⟨(j + (L₀ : ℤ)).natAbs + (j - (L₀ : ℤ)).natAbs, fun N hN ↦ ?_⟩)⟩
  dsimp only; rw [map_sum]
  refine Finset.sum_subset (fun k hk ↦ Finset.mem_Icc.2 (by
    rw [Finset.mem_Icc] at hk; omega)) fun k hk hnk ↦ ?_
  rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hnk
  exact lp_eq_of_td_eq <| (toTemperedDistribution_homLittlewoodPaleyBlockLp φ j p _).trans <|
    (hzero N j k (hnk.elim (fun h ↦ Or.inr (by omega)) (fun h ↦ Or.inl (by omega)))).trans
      Lp.toTemperedDistribution_zero.symm

private theorem tendsto_remainder_blockLp (φ : ContDiffBump (0 : E)) {s : ℝ}
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {q : ℝ≥0∞} [Fact (1 ≤ q)] {u v : 𝓢'(E, ℂ)}
    (hu : u.MemHomBesov φ s p q)
    (u2p v2p : ℤ → Lp ℂ (2 * p) (volume : Measure E))
    (up : ℤ → Lp ℂ p (volume : Measure E))
    (hup : ∀ k : ℤ, homLittlewoodPaleyBlock ℂ φ k u = (up k : 𝓢'(E, ℂ)))
    (M L_R : ℕ) {K α : ℝ} (hK : 0 ≤ K) (hα : 0 < α)
    (hzero : ∀ j k ℓ : ℤ, ℓ ≤ k + (M : ℤ) → k + (L_R : ℕ) ≤ j →
      let _ : Fact (1 ≤ 2 * p) := fact_two_mul
      let _ : ENNReal.HolderTriple (2 * p) (2 * p) p := holderTriple_two_mul p
      homLittlewoodPaleyBlock ℂ φ j (mulLp (r := p) (u2p k) (v2p ℓ) : 𝓢'(E, ℂ)) = 0)
    (hdecay : ∀ (j k ℓ : ℤ) (w : Lp ℂ p (volume : Measure E)),
      k - (M : ℤ) ≤ ℓ → ℓ ≤ k + (M : ℤ) →
      let _ : Fact (1 ≤ 2 * p) := fact_two_mul
      let _ : ENNReal.HolderTriple (2 * p) (2 * p) p := holderTriple_two_mul p
      homLittlewoodPaleyBlock ℂ φ j (mulLp (r := p) (u2p k) (v2p ℓ) : 𝓢'(E, ℂ)) = w →
      (2 : ℝ) ^ ((2 * s - (Module.finrank ℝ E : ℝ) / p.toReal) * j) * ‖w‖ ≤
        K * (2 : ℝ) ^ (α * ((j - k : ℤ) : ℝ)) *
          ((2 : ℝ) ^ (s * k) * ‖up k‖) * homBesovSeminorm φ s p q v)
    (j : ℤ) :
    let _ : Fact (1 ≤ 2 * p) := fact_two_mul
    let _ : ENNReal.HolderTriple (2 * p) (2 * p) p := holderTriple_two_mul p
    let R : ℕ → Lp ℂ p (volume : Measure E) := fun N ↦ ∑ k ∈ Finset.Icc (-(N : ℤ)) N,
      ∑ ℓ ∈ (Finset.Icc (-(N : ℤ)) N).filter (fun ℓ ↦ k - (M : ℤ) ≤ ℓ ∧ ℓ ≤ k + (M : ℤ)),
        mulLp (r := p) (u2p k) (v2p ℓ)
    ∃ g : Lp ℂ p (volume : Measure E),
      Tendsto (fun N ↦ homLittlewoodPaleyBlockLp ℂ φ j p (R N)) atTop (𝓝 g) := by
  dsimp only
  let _ : Fact (1 ≤ 2 * p) := fact_two_mul
  let _ : ENNReal.HolderTriple (2 * p) (2 * p) p := holderTriple_two_mul p
  let w : ℤ → ℤ → Lp ℂ p (volume : Measure E) :=
    fun k ℓ ↦ homLittlewoodPaleyBlockLp ℂ φ j p (mulLp (r := p) (u2p k) (v2p ℓ))
  let R : ℕ → Lp ℂ p (volume : Measure E) := fun N ↦ ∑ k ∈ Finset.Icc (-(N : ℤ)) N,
    ∑ ℓ ∈ (Finset.Icc (-(N : ℤ)) N).filter (fun ℓ ↦ k - (M : ℤ) ≤ ℓ ∧ ℓ ≤ k + (M : ℤ)),
      mulLp (r := p) (u2p k) (v2p ℓ)
  let A : ℕ → Lp ℂ p (volume : Measure E) := fun N ↦ homLittlewoodPaleyBlockLp ℂ φ j p (R N)
  refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff.2 fun ε hε ↦ ?_)
  set s_out : ℝ := 2 * s - (Module.finrank ℝ E : ℝ) / p.toReal
  set C_j : ℝ := (2 : ℝ) ^ (-(s_out * j)) * K * (2 : ℝ) ^ (α * j) *
    homBesovSeminorm φ s p q u * homBesovSeminorm φ s p q v
  have hC_j : 0 ≤ C_j := by
    have := homBesovSeminorm_nonneg (φ := φ) (s := s) (p := p) (q := q) u
    have := homBesovSeminorm_nonneg (φ := φ) (s := s) (p := p) (q := q) v
    positivity
  set r : ℝ := (2 : ℝ) ^ (-α)
  have hr_nn : 0 ≤ r := by positivity
  have hr_lt1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.2 hα)
  set D : ℝ := ((2 * (M : ℝ) + 1) * C_j) / (1 - r)
  have hD : 0 ≤ D := div_nonneg (mul_nonneg (by positivity) hC_j) (sub_nonneg.2 hr_lt1.le)
  have hw_zero : ∀ k ℓ : ℤ, ℓ ≤ k + (M : ℤ) → k ≤ j - (L_R : ℤ) → w k ℓ = 0 :=
    fun k ℓ hℓ hk ↦ lp_eq_of_td_eq <|
      (toTemperedDistribution_homLittlewoodPaleyBlockLp φ j p _).trans <|
      (hzero j k ℓ hℓ (by omega)).trans Lp.toTemperedDistribution_zero.symm
  have hw_bd : ∀ k ℓ : ℤ, 0 ≤ k → k - (M : ℤ) ≤ ℓ → ℓ ≤ k + (M : ℤ) →
      ‖w k ℓ‖ ≤ C_j * r ^ k.toNat := fun k ℓ hk hlo hhi ↦ by
    have hd := hdecay j k ℓ (w k ℓ) hlo hhi
      (toTemperedDistribution_homLittlewoodPaleyBlockLp φ j p _).symm
    have hsu := rpow_mul_norm_block_le_homBesovSeminorm hu (hup k)
    have hsv := homBesovSeminorm_nonneg (φ := φ) (s := s) (p := p) (q := q) v
    have h1 : (2 : ℝ) ^ (s_out * j) * ‖w k ℓ‖ ≤
        K * (2 : ℝ) ^ (α * ((j - k : ℤ) : ℝ)) *
          homBesovSeminorm φ s p q u * homBesovSeminorm φ s p q v :=
      hd.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hsu (by positivity)) hsv)
    have hexp : (2 : ℝ) ^ (-(s_out * j)) * (2 : ℝ) ^ (α * ((j - k : ℤ) : ℝ)) =
        (2 : ℝ) ^ (-(s_out * j)) * (2 : ℝ) ^ (α * j) * r ^ k.toNat := by
      have hcast : ((k.toNat : ℤ) : ℝ) = (k : ℝ) := by
        exact_mod_cast Int.toNat_of_nonneg hk
      rw [show r ^ k.toNat = (2 : ℝ) ^ (-(α * (k : ℝ))) by
          dsimp only [r]
          rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two, neg_mul]
          congr 1; push_cast at hcast ⊢; rw [hcast]]
      rw [← Real.rpow_add two_pos, mul_assoc, ← Real.rpow_add two_pos, ← Real.rpow_add two_pos]
      congr 1; push_cast; ring
    calc ‖w k ℓ‖ = (2 : ℝ) ^ (-(s_out * j)) * ((2 : ℝ) ^ (s_out * j) * ‖w k ℓ‖) := by
          rw [← mul_assoc, ← Real.rpow_add two_pos, neg_add_cancel, Real.rpow_zero, one_mul]
      _ ≤ (2 : ℝ) ^ (-(s_out * j)) * (K * (2 : ℝ) ^ (α * ((j - k : ℤ) : ℝ)) *
            homBesovSeminorm φ s p q u * homBesovSeminorm φ s p q v) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = C_j * r ^ k.toNat := by
          calc _ = K * ((2 : ℝ) ^ (-(s_out * j)) * (2 : ℝ) ^ (α * ((j - k : ℤ) : ℝ))) *
                homBesovSeminorm φ s p q u * homBesovSeminorm φ s p q v := by ring
            _ = K * ((2 : ℝ) ^ (-(s_out * j)) * (2 : ℝ) ^ (α * j) * r ^ k.toNat) *
                  homBesovSeminorm φ s p q u * homBesovSeminorm φ s p q v := by rw [hexp]
            _ = C_j * r ^ k.toNat := by simp only [C_j]; ring
  obtain ⟨K₁, hK₁⟩ := Metric.tendsto_atTop.1
    ((tendsto_pow_atTop_nhds_zero_of_lt_one hr_nn hr_lt1).const_mul (2 * D + 1)) ε hε
  have hK₁_lt : (2 * D + 1) * r ^ K₁ < ε := by
    have h := hK₁ K₁ le_rfl
    rwa [mul_zero, Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h
  let M₀ : ℕ := (j - (L_R : ℤ)).natAbs + M + 1
  let K₀ : ℕ := max M₀ (K₁ + M)
  let A₀ : Lp ℂ p (volume : Measure E) :=
    ∑ k ∈ Finset.Icc (j - (L_R : ℤ) + 1) ((K₀ : ℤ) - M),
      ∑ ℓ ∈ Finset.Icc (k - (M : ℤ)) (k + (M : ℤ)), w k ℓ
  have hbound_tail (N : ℕ) (hN : K₀ ≤ N) : ‖A N - A₀‖ ≤ D * r ^ (K₀ - M) := by
    let S := Finset.Icc (-(N : ℤ)) N
    let J := fun k : ℤ ↦ S.filter (fun ℓ ↦ k - (M : ℤ) ≤ ℓ ∧ ℓ ≤ k + (M : ℤ))
    let B := fun k : ℤ ↦ ∑ ℓ ∈ J k, w k ℓ
    have hAN : A N = ∑ k ∈ S, B k := by
      dsimp only [A, R]; simp_rw [map_sum]; rfl
    have hsplit := (Finset.sum_filter_add_sum_filter_not S (· ≤ (K₀ : ℤ) - M) B).symm
    have hfirst : ∑ k ∈ S.filter (· ≤ (K₀ : ℤ) - M), B k = A₀ := by
      have hsub : Finset.Icc (j - (L_R : ℤ) + 1) ((K₀ : ℤ) - M) ⊆
          S.filter (· ≤ (K₀ : ℤ) - M) := fun k hk ↦ by
        rw [Finset.mem_Icc] at hk
        rw [Finset.mem_filter, Finset.mem_Icc]
        have : M₀ ≤ K₀ := le_max_left _ _
        refine ⟨⟨by omega, by omega⟩, hk.2⟩
      refine (Finset.sum_subset hsub fun k hk hnk ↦ Finset.sum_eq_zero fun ℓ hℓ ↦ ?_).symm.trans
        (Finset.sum_congr rfl fun k hk ↦ Finset.sum_congr (by
          ext ℓ; rw [Finset.mem_Icc] at hk
          simp only [J, S, Finset.mem_filter, Finset.mem_Icc]
          have : M₀ ≤ K₀ := le_max_left _ _
          constructor
          · exact fun h ↦ h.2
          · intro h; refine ⟨⟨by omega, by omega⟩, h⟩) fun _ _ ↦ rfl)
      rw [Finset.mem_filter] at hk; rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hnk
      exact hw_zero k ℓ (Finset.mem_filter.1 hℓ).2.2
        (by rcases hnk with h1 | h2 <;> omega)
    have hdiff : A N - A₀ = ∑ k ∈ S.filter (fun k ↦ ¬k ≤ (K₀ : ℤ) - M), B k := by
      rw [hAN, hsplit, hfirst, add_comm, add_sub_cancel_right]
    rw [hdiff]
    have hB_norm (k : ℤ) (hk : k ∈ S.filter (fun k ↦ ¬k ≤ (K₀ : ℤ) - M)) :
        ‖B k‖ ≤ (2 * (M : ℝ) + 1) * C_j * r ^ k.toNat := by
      rw [Finset.mem_filter] at hk
      have hk_ge : (K₀ : ℤ) - M < k := not_le.1 hk.2
      have : M₀ ≤ K₀ := le_max_left _ _
      have hk_nn : 0 ≤ k := by omega
      have hcard : ((J k).card : ℝ) ≤ 2 * (M : ℝ) + 1 :=
        mod_cast (Finset.card_le_card fun ℓ hℓ ↦ Finset.mem_Icc.2
          (Finset.mem_filter.1 hℓ).2).trans_eq (by rw [Int.card_Icc]; omega)
      calc ‖B k‖ ≤ ∑ ℓ ∈ J k, ‖w k ℓ‖ := norm_sum_le _ _
        _ ≤ ∑ _ℓ ∈ J k, C_j * r ^ k.toNat :=
            Finset.sum_le_sum fun ℓ hℓ ↦
              hw_bd k ℓ hk_nn (Finset.mem_filter.1 hℓ).2.1 (Finset.mem_filter.1 hℓ).2.2
        _ = ((J k).card : ℝ) * (C_j * r ^ k.toNat) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (2 * (M : ℝ) + 1) * (C_j * r ^ k.toNat) :=
            mul_le_mul_of_nonneg_right hcard (mul_nonneg hC_j (pow_nonneg hr_nn _))
        _ = (2 * (M : ℝ) + 1) * C_j * r ^ k.toNat := by ring
    have him : ∑ k ∈ S.filter (fun k ↦ ¬k ≤ (K₀ : ℤ) - M),
        (2 * (M : ℝ) + 1) * C_j * r ^ k.toNat =
        ∑ m ∈ (S.filter (fun k ↦ ¬k ≤ (K₀ : ℤ) - M)).image Int.toNat,
          (2 * (M : ℝ) + 1) * C_j * r ^ m :=
      (Finset.sum_image (s := S.filter (fun k ↦ ¬k ≤ (K₀ : ℤ) - M))
        (g := Int.toNat) (f := fun m : ℕ ↦ (2 * (M : ℝ) + 1) * C_j * r ^ m)
        fun k₁ hk₁ k₂ hk₂ heq ↦ by
          rw [Finset.mem_coe, Finset.mem_filter] at hk₁ hk₂
          have : M₀ ≤ K₀ := le_max_left _ _
          have h1 : 0 ≤ k₁ := by have := not_le.1 hk₁.2; omega
          have h2 : 0 ≤ k₂ := by have := not_le.1 hk₂.2; omega
          omega).symm
    have hsub_nat : (S.filter (fun k ↦ ¬k ≤ (K₀ : ℤ) - M)).image Int.toNat ⊆
        Finset.Icc (K₀ - M) N := fun m hm ↦ by
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hm
      rw [Finset.mem_filter, Finset.mem_Icc] at hk
      have : M₀ ≤ K₀ := le_max_left _ _
      have hk_gt : (K₀ : ℤ) - M < k := not_le.1 hk.2
      rw [Finset.mem_Icc]; omega
    have hgeom : ∑ m ∈ Finset.Icc (K₀ - M) N, r ^ m ≤ (1 - r)⁻¹ * r ^ (K₀ - M) := by
      have hbij : ∑ m ∈ Finset.Icc (K₀ - M) N, r ^ m =
          ∑ n ∈ Finset.range (N - (K₀ - M) + 1), r ^ (K₀ - M + n) :=
        Finset.sum_bij (fun m _ ↦ m - (K₀ - M))
          (fun m hm ↦ by rw [Finset.mem_Icc] at hm; rw [Finset.mem_range]; omega)
          (fun m₁ hm₁ m₂ hm₂ h ↦ by rw [Finset.mem_Icc] at hm₁ hm₂; omega)
          (fun n hn ↦ ⟨(K₀ - M) + n, by rw [Finset.mem_range] at hn; rw [Finset.mem_Icc]; omega,
            by omega⟩)
          fun m hm ↦ by rw [Finset.mem_Icc] at hm; congr 1; omega
      rw [hbij]
      simp_rw [pow_add, ← Finset.mul_sum]
      calc r ^ (K₀ - M) * ∑ n ∈ Finset.range (N - (K₀ - M) + 1), r ^ n
          ≤ r ^ (K₀ - M) * ∑' n : ℕ, r ^ n := by
            gcongr
            exact (summable_geometric_of_lt_one hr_nn hr_lt1).sum_le_tsum _ fun _ _ ↦
              pow_nonneg hr_nn _
        _ = (1 - r)⁻¹ * r ^ (K₀ - M) := by
            rw [tsum_geometric_of_lt_one hr_nn hr_lt1, mul_comm]
    calc ‖∑ k ∈ S.filter (fun k ↦ ¬k ≤ (K₀ : ℤ) - M), B k‖
        ≤ ∑ k ∈ S.filter (fun k ↦ ¬k ≤ (K₀ : ℤ) - M), ‖B k‖ := norm_sum_le _ _
      _ ≤ ∑ k ∈ S.filter (fun k ↦ ¬k ≤ (K₀ : ℤ) - M),
            (2 * (M : ℝ) + 1) * C_j * r ^ k.toNat := Finset.sum_le_sum hB_norm
      _ = ∑ m ∈ (S.filter (fun k ↦ ¬k ≤ (K₀ : ℤ) - M)).image Int.toNat,
            (2 * (M : ℝ) + 1) * C_j * r ^ m := him
      _ ≤ ∑ m ∈ Finset.Icc (K₀ - M) N, (2 * (M : ℝ) + 1) * C_j * r ^ m :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub_nat fun _ _ _ ↦ by
            exact mul_nonneg (mul_nonneg (by positivity) hC_j) (pow_nonneg hr_nn _)
      _ = (2 * (M : ℝ) + 1) * C_j * ∑ m ∈ Finset.Icc (K₀ - M) N, r ^ m := by
          rw [← Finset.mul_sum]
      _ ≤ (2 * (M : ℝ) + 1) * C_j * ((1 - r)⁻¹ * r ^ (K₀ - M)) :=
          mul_le_mul_of_nonneg_left hgeom (mul_nonneg (by positivity) hC_j)
      _ = D * r ^ (K₀ - M) := by simp only [D, div_eq_mul_inv]; ring
  refine ⟨K₀, fun N₁ hN₁ N₂ hN₂ ↦ ?_⟩
  have hpow_le : r ^ (K₀ - M) ≤ r ^ K₁ :=
    pow_le_pow_of_le_one hr_nn hr_lt1.le (by have : K₁ + M ≤ K₀ := le_max_right _ _; omega)
  have hdiff_lt : 2 * D * r ^ (K₀ - M) < ε :=
    (mul_le_mul_of_nonneg_left hpow_le (by positivity)).trans_lt <|
      ((mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hr_nn K₁))).trans_lt hK₁_lt
  rw [dist_eq_norm, show A N₁ - A N₂ = (A N₁ - A₀) - (A N₂ - A₀) by abel]
  exact ((norm_sub_le _ _).trans (add_le_add (hbound_tail N₁ hN₁) (hbound_tail N₂ hN₂))).trans_lt <|
    (by linarith)

/-- **Subcritical bilinear product theorem in `\mathcal{S}'_h(E; ℂ) ∩ \dot{B}^s_{p,q}(E; ℂ)`:**
for `1 ≤ p < ∞`, `0 < s < dim_{\mathbb{R}} E / p`, and `max 0 (dim E * (2 / p - 1)) < 2 * s`,
there exists `C > 0` independent of `q, u, v` such that for every `1 ≤ q ≤ ∞` and all
`u, v ∈ \mathcal{S}'_h ∩ \dot{B}^s_{p,q}`, the partial-sum products `(P_N u)(P_N v)` converge
pointwise on `𝓢(E, ℂ)` to `homBesovMul φ u v ∈ \mathcal{S}'_h ∩ \dot{B}^{2s - dim E / p}_{p,q}`
with `‖homBesovMul φ u v‖_{\dot{B}^{2s - dim E / p}_{p,q}} ≤ C ‖u‖_{\dot{B}^s_{p,q}}
‖v‖_{\dot{B}^s_{p,q}}`. -/
theorem exists_memHomBesov_homBesovMul_le (φ : ContDiffBump (0 : E)) {s : ℝ}
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ∞)
    (hs_pos : 0 < s) (hs_sub : s < (Module.finrank ℝ E : ℝ) / p.toReal)
    (hgap : max 0 ((Module.finrank ℝ E : ℝ) * (2 / p.toReal - 1)) < 2 * s) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {q : ℝ≥0∞} [Fact (1 ≤ q)] {u v : 𝓢'(E, ℂ)},
        IsHomRealized φ u → IsHomRealized φ v →
        u.MemHomBesov φ s p q → v.MemHomBesov φ s p q →
        (∀ ψ : 𝓢(E, ℂ),
          Tendsto (fun N : ℕ ↦ homBesovPartialSumMul φ N u v ψ) atTop
            (𝓝 (homBesovMul φ u v ψ))) ∧
        IsHomRealized φ (homBesovMul φ u v) ∧
        (homBesovMul φ u v).MemHomBesov φ (2 * s - (Module.finrank ℝ E : ℝ) / p.toReal) p q ∧
        homBesovSeminorm φ (2 * s - (Module.finrank ℝ E : ℝ) / p.toReal) p q
            (homBesovMul φ u v) ≤
          C * homBesovSeminorm φ s p q u * homBesovSeminorm φ s p q v := by
  let _ : Fact (1 ≤ 2 * p) := fact_two_mul
  let _ : ENNReal.HolderTriple (2 * p) (2 * p) p := holderTriple_two_mul p
  obtain ⟨M, L₀, C_T, hC_T, hpara⟩ := exists_subcritical_paraproduct_bound φ hp_top hs_sub
  obtain ⟨L_R, C_R, K_R, α_R, hC_R, hK_R, hα_R, hrem⟩ :=
    exists_subcritical_remainder_bound φ hp_top hgap M
  obtain ⟨_, _, hB2p⟩ := exists_homLittlewoodPaleyBlock_eq_and_norm_le_of_le (F := ℂ) φ
    (p := p) (r := 2 * p) (le_mul_of_one_le_left bot_le one_le_two)
  set C : ℝ := 2 * C_T + C_R + 1
  have hC : 0 < C := by positivity
  refine ⟨C, hC, fun {q} _ {u v} hu_r hv_r hu_m hv_m ↦ ?_⟩
  obtain ⟨up, hup, _⟩ := memHomBesov_iff.1 hu_m
  obtain ⟨vp, hvp, _⟩ := memHomBesov_iff.1 hv_m
  choose u2p hu2p _ using fun k : ℤ ↦ hB2p k u (up k) (hup k)
  choose v2p hv2p _ using fun k : ℤ ↦ hB2p k v (vp k) (hvp k)
  let S : ℕ → Finset ℤ := fun N ↦ Finset.Icc (-(N : ℤ)) N
  let P_u : ℕ → Lp ℂ (2 * p) (volume : Measure E) := fun N ↦ ∑ k ∈ S N, u2p k
  let P_v : ℕ → Lp ℂ (2 * p) (volume : Measure E) := fun N ↦ ∑ ℓ ∈ S N, v2p ℓ
  let w_lp : ℕ → Lp ℂ p (volume : Measure E) := fun N ↦ mulLp (r := p) (P_u N) (P_v N)
  have hw_eq (N : ℕ) : homBesovPartialSumMul φ N u v = (w_lp N : 𝓢'(E, ℂ)) := by
    have hPu : homBesovPartialSum ℂ φ N u = (P_u N : 𝓢'(E, ℂ)) := by
      rw [homBesovPartialSum_def, sum_apply, Lp.toTemperedDistribution_sum]
      exact Finset.sum_congr rfl fun k _ ↦ hu2p k
    have hPv : homBesovPartialSum ℂ φ N v = (P_v N : 𝓢'(E, ℂ)) := by
      rw [homBesovPartialSum_def, sum_apply, Lp.toTemperedDistribution_sum]
      exact Finset.sum_congr rfl fun ℓ _ ↦ hv2p ℓ
    exact homBesovPartialSumMul_eq_of_lp
      (exists_homBesovPartialSum_lp_top_of_memHomBesov φ hu_m N).2
      (exists_homBesovPartialSum_lp_top_of_memHomBesov φ hv_m N).2 hPu hPv
  let T₁ : ℕ → Lp ℂ p (volume : Measure E) := fun N ↦ ∑ k ∈ S N,
    mulLp (r := p) (∑ ℓ ∈ (S N).filter (· ≤ k - (M : ℤ) - 1), u2p ℓ) (v2p k)
  let T₂ : ℕ → Lp ℂ p (volume : Measure E) := fun N ↦ ∑ k ∈ S N,
    mulLp (r := p) (∑ ℓ ∈ (S N).filter (· ≤ k - (M : ℤ) - 1), v2p ℓ) (u2p k)
  let R : ℕ → Lp ℂ p (volume : Measure E) := fun N ↦ ∑ k ∈ S N,
    ∑ ℓ ∈ (S N).filter (fun ℓ ↦ k - (M : ℤ) ≤ ℓ ∧ ℓ ≤ k + (M : ℤ)),
      mulLp (r := p) (u2p k) (v2p ℓ)
  have hw_split (N : ℕ) : w_lp N = T₁ N + T₂ N + R N := by
    dsimp only [w_lp, P_u, P_v]
    rw [mulLp_sum_left]
    simp_rw [mulLp_sum_right]
    refine Lp.ext ?_
    filter_upwards [coeFn_finset_sum_lp (S N) (fun k ↦ ∑ ℓ ∈ S N, mulLp (r := p) (u2p k) (v2p ℓ)),
      Lp.coeFn_add (T₁ N + T₂ N) (R N), Lp.coeFn_add (T₁ N) (T₂ N),
      coeFn_finset_sum_lp (S N) (fun k ↦ mulLp (r := p)
        (∑ ℓ ∈ (S N).filter (· ≤ k - (M : ℤ) - 1), u2p ℓ) (v2p k)),
      coeFn_finset_sum_lp (S N) (fun k ↦ mulLp (r := p)
        (∑ ℓ ∈ (S N).filter (· ≤ k - (M : ℤ) - 1), v2p ℓ) (u2p k)),
      coeFn_finset_sum_lp (S N) (fun k ↦
        ∑ ℓ ∈ (S N).filter (fun ℓ ↦ k - (M : ℤ) ≤ ℓ ∧ ℓ ≤ k + (M : ℤ)),
          mulLp (r := p) (u2p k) (v2p ℓ)),
      ae_all_iff.2 fun k : ℤ ↦ ae_all_iff.2 fun ℓ : ℤ ↦
        coeFn_mulLp (r := p) (u2p k) (v2p ℓ),
      ae_all_iff.2 fun k : ℤ ↦
        coeFn_finset_sum_lp (S N) (fun ℓ ↦ mulLp (r := p) (u2p k) (v2p ℓ)),
      ae_all_iff.2 fun k : ℤ ↦ coeFn_mulLp (r := p)
        (∑ ℓ ∈ (S N).filter (· ≤ k - (M : ℤ) - 1), u2p ℓ) (v2p k),
      ae_all_iff.2 fun k : ℤ ↦ coeFn_mulLp (r := p)
        (∑ ℓ ∈ (S N).filter (· ≤ k - (M : ℤ) - 1), v2p ℓ) (u2p k),
      ae_all_iff.2 fun k : ℤ ↦ coeFn_finset_sum_lp ((S N).filter (· ≤ k - (M : ℤ) - 1)) u2p,
      ae_all_iff.2 fun k : ℤ ↦ coeFn_finset_sum_lp ((S N).filter (· ≤ k - (M : ℤ) - 1)) v2p,
      ae_all_iff.2 fun k : ℤ ↦ coeFn_finset_sum_lp
        ((S N).filter (fun ℓ ↦ k - (M : ℤ) ≤ ℓ ∧ ℓ ≤ k + (M : ℤ)))
        (fun ℓ ↦ mulLp (r := p) (u2p k) (v2p ℓ))]
      with x h0 ha1 ha2 hT1 hT2 hR hxmul hsum1 hxT1 hxT2 hsu hsv hxR
    rw [h0, ha1, Pi.add_apply, ha2, Pi.add_apply, hT1, hT2, hR]
    have hlhs : ∑ i ∈ S N, (∑ ℓ ∈ S N, mulLp (r := p) (u2p i) (v2p ℓ)) x =
        ∑ k ∈ S N, ∑ ℓ ∈ S N, u2p k x * v2p ℓ x :=
      Finset.sum_congr rfl fun k _ ↦ by
        rw [hsum1 k]
        exact Finset.sum_congr rfl fun ℓ _ ↦ hxmul k ℓ
    have hr1 : ∑ i ∈ S N, mulLp (r := p)
        (∑ ℓ ∈ (S N).filter (· ≤ i - (M : ℤ) - 1), u2p ℓ) (v2p i) x =
        ∑ ℓ ∈ S N, ∑ k ∈ (S N).filter (· ≤ ℓ - (M : ℤ) - 1), u2p k x * v2p ℓ x := by
      refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
      rw [hxT1 ℓ, hsu ℓ, Finset.sum_mul]
    have hr1' : ∑ ℓ ∈ S N, ∑ k ∈ (S N).filter (· ≤ ℓ - (M : ℤ) - 1), u2p k x * v2p ℓ x =
        ∑ k ∈ S N, ∑ ℓ ∈ S N, if k ≤ ℓ - (M : ℤ) - 1 then u2p k x * v2p ℓ x else 0 := by
      simp_rw [Finset.sum_filter]; exact Finset.sum_comm
    have hr2 : ∑ k ∈ S N, mulLp (r := p)
        (∑ ℓ ∈ (S N).filter (· ≤ k - (M : ℤ) - 1), v2p ℓ) (u2p k) x =
        ∑ k ∈ S N, ∑ ℓ ∈ S N, if ℓ ≤ k - (M : ℤ) - 1 then u2p k x * v2p ℓ x else 0 := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [hxT2 k, hsv k, Finset.sum_mul, Finset.sum_filter]
      exact Finset.sum_congr rfl fun ℓ _ ↦ by split_ifs <;> [exact mul_comm _ _; rfl]
    have hr3 : ∑ i ∈ S N, (∑ ℓ ∈ (S N).filter (fun ℓ ↦ i - (M : ℤ) ≤ ℓ ∧ ℓ ≤ i + (M : ℤ)),
        mulLp (r := p) (u2p i) (v2p ℓ)) x =
        ∑ k ∈ S N, ∑ ℓ ∈ S N,
          if k - (M : ℤ) ≤ ℓ ∧ ℓ ≤ k + (M : ℤ) then u2p k x * v2p ℓ x else 0 := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [hxR k, Finset.sum_filter]
      exact Finset.sum_congr rfl fun ℓ _ ↦ by split_ifs <;> [exact hxmul k ℓ; rfl]
    rw [hlhs, hr1, hr1', hr2, hr3]
    simp_rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun ℓ _ ↦ by
      by_cases h1 : k ≤ ℓ - (M : ℤ) - 1
      · have h2 : ¬ℓ ≤ k - (M : ℤ) - 1 := by omega
        have h3 : ¬(k - (M : ℤ) ≤ ℓ ∧ ℓ ≤ k + (M : ℤ)) := fun h ↦ by omega
        simp only [h1, h2, h3, ↓reduceIte, add_zero]
      · by_cases h2 : ℓ ≤ k - (M : ℤ) - 1
        · have h3 : ¬(k - (M : ℤ) ≤ ℓ ∧ ℓ ≤ k + (M : ℤ)) := fun h ↦ by omega
          simp only [h1, h2, h3, ↓reduceIte, zero_add, add_zero]
        · have h3 : k - (M : ℤ) ≤ ℓ ∧ ℓ ≤ k + (M : ℤ) := ⟨by omega, by omega⟩
          simp only [h1, h2, h3.1, h3.2, ↓reduceIte, zero_add, and_self]
  set s_out : ℝ := 2 * s - (Module.finrank ℝ E : ℝ) / p.toReal
  set B : ℝ := C * homBesovSeminorm φ s p q u * homBesovSeminorm φ s p q v
  have hB : 0 ≤ B := by
    have := homBesovSeminorm_nonneg (φ := φ) (s := s) (p := p) (q := q) u
    have := homBesovSeminorm_nonneg (φ := φ) (s := s) (p := p) (q := q) v
    positivity
  have hw_mem (N : ℕ) : (w_lp N : 𝓢'(E, ℂ)).MemHomBesov φ s_out p q ∧
      homBesovSeminorm φ s_out p q (w_lp N : 𝓢'(E, ℂ)) ≤ B := by
    obtain ⟨_, hT1_m, hT1_s⟩ := hpara N hu_r hu_m hv_m u2p v2p vp hu2p hv2p hvp
    obtain ⟨_, hT2_m, hT2_s⟩ := hpara N hv_r hv_m hu_m v2p u2p up hv2p hu2p hup
    obtain ⟨_, _, hR_m, hR_s⟩ := hrem N hu_m hv_m u2p v2p up vp hu2p hv2p hup hvp
    rw [hw_split N, Lp.toTemperedDistribution_add, Lp.toTemperedDistribution_add]
    refine ⟨(hT1_m.add hT2_m).add hR_m, ((homBesovSeminorm_add_le (hT1_m.add hT2_m) hR_m).trans
      (add_le_add (homBesovSeminorm_add_le hT1_m hT2_m) le_rfl)).trans ?_⟩
    have hsu := homBesovSeminorm_nonneg (φ := φ) (s := s) (p := p) (q := q) u
    have hsv := homBesovSeminorm_nonneg (φ := φ) (s := s) (p := p) (q := q) v
    calc homBesovSeminorm φ s_out p q (T₁ N : 𝓢'(E, ℂ)) +
          homBesovSeminorm φ s_out p q (T₂ N : 𝓢'(E, ℂ)) +
          homBesovSeminorm φ s_out p q (R N : 𝓢'(E, ℂ))
        ≤ C_T * homBesovSeminorm φ s p q u * homBesovSeminorm φ s p q v +
            C_T * homBesovSeminorm φ s p q v * homBesovSeminorm φ s p q u +
            C_R * homBesovSeminorm φ s p q u * homBesovSeminorm φ s p q v :=
          add_le_add (add_le_add hT1_s hT2_s) hR_s
      _ = (2 * C_T + C_R) * homBesovSeminorm φ s p q u * homBesovSeminorm φ s p q v := by ring
      _ ≤ B := by dsimp only [B, C]; nlinarith [mul_nonneg hsu hsv]
  have hlim_block (j : ℤ) : ∃ g : Lp ℂ p (volume : Measure E),
      Tendsto (fun N ↦ homLittlewoodPaleyBlockLp ℂ φ j p (w_lp N)) atTop (𝓝 g) := by
    obtain ⟨g₁, hg₁⟩ := tendsto_paraproduct_blockLp φ hs_sub hu_r hu_m u2p v2p vp
      hu2p hv2p hvp M L₀ (fun N j' k' hjk' ↦ (hpara N hu_r hu_m hv_m u2p v2p vp hu2p hv2p hvp).1
        j' k' hjk') j
    obtain ⟨g₂, hg₂⟩ := tendsto_paraproduct_blockLp φ hs_sub hv_r hv_m v2p u2p up
      hv2p hu2p hup M L₀ (fun N j' k' hjk' ↦ (hpara N hv_r hv_m hu_m v2p u2p up hv2p hu2p hup).1
        j' k' hjk') j
    obtain ⟨gR, hgR⟩ := tendsto_remainder_blockLp φ hu_m u2p v2p up hup M L_R hK_R hα_R
      (hrem 0 hu_m hv_m u2p v2p up vp hu2p hv2p hup hvp).1
      (fun j' k' ℓ' w' hlo' hhi' hw' ↦
        (hrem 0 hu_m hv_m u2p v2p up vp hu2p hv2p hup hvp).2.1 j' k' ℓ' w' hlo' hhi' hw') j
    refine ⟨g₁ + g₂ + gR, ((hg₁.add hg₂).add hgR).congr fun N ↦ ?_⟩
    dsimp only; rw [hw_split N, map_add, map_add]
  choose g hg_lim using hlim_block
  have hs_out : s_out < ((Module.finrank ℝ E : ℝ≥0∞) / p).toReal := by
    rw [ENNReal.toReal_div, ENNReal.toReal_natCast]
    dsimp only [s_out]; linarith
  have hdim_pos : 0 < Module.finrank ℝ E := Nat.pos_of_ne_zero fun h0 ↦ by
    have : s < 0 := by simpa [h0] using hs_sub
    linarith
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) hdim_pos
  obtain ⟨W, hW_r, hW_m, hW_s, hW_pt, -⟩ :=
    exists_isHomRealized_memHomBesov_of_tendsto_homLittlewoodPaleyBlock φ hs_out
      (fun N ↦ IsHomRealized.of_lp hp_top (w_lp N)) (fun N ↦ (hw_mem N).1) hB
      (fun N ↦ (hw_mem N).2)
      (fun N j ↦ (toTemperedDistribution_homLittlewoodPaleyBlockLp φ j p (w_lp N)).symm)
      hg_lim
  have hpt : ∀ ψ : 𝓢(E, ℂ),
      Tendsto (fun N : ℕ ↦ homBesovPartialSumMul φ N u v ψ) atTop (𝓝 (W ψ)) := fun ψ ↦ by
    simpa only [hw_eq] using hW_pt ψ
  have hW_eq : homBesovMul φ u v = W := homBesovMul_eq_of_tendsto hpt
  exact ⟨by simpa only [hW_eq] using hpt, hW_eq ▸ hW_r, hW_eq ▸ hW_m, hW_eq ▸ hW_s⟩

end SubcriticalProduct

/-! ### Bilinearity, `L^{p₁} × L^{p₂}` and Schwartz compatibility, and Gaussian witness -/

section AlgebraicAndCompatibility

/-- **Left additivity of `homBesovMul`:** in the subcritical regime of
`exists_memHomBesov_homBesovMul_le`, `homBesovMul φ (u₁ + u₂) v = homBesovMul φ u₁ v +
homBesovMul φ u₂ v`. -/
theorem homBesovMul_add_left (φ : ContDiffBump (0 : E)) {s : ℝ}
    {p q₁ q₂ q₃ : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp_top : p ≠ ∞) (hs_pos : 0 < s) (hs_sub : s < (Module.finrank ℝ E : ℝ) / p.toReal)
    (hgap : max 0 ((Module.finrank ℝ E : ℝ) * (2 / p.toReal - 1)) < 2 * s)
    {u₁ u₂ v : 𝓢'(E, ℂ)}
    (hu₁_r : IsHomRealized φ u₁) (hu₂_r : IsHomRealized φ u₂) (hv_r : IsHomRealized φ v)
    (hu₁_m : u₁.MemHomBesov φ s p q₁) (hu₂_m : u₂.MemHomBesov φ s p q₂)
    (hv_m : v.MemHomBesov φ s p q₃) :
    homBesovMul φ (u₁ + u₂) v = homBesovMul φ u₁ v + homBesovMul φ u₂ v := by
  have hu₁_inf : u₁.MemHomBesov φ s p ∞ := by
    simpa only [ENNReal.toReal_inv, sub_self, mul_zero, add_zero] using
      hu₁_m.mono_exponent le_rfl le_top
  have hu₂_inf : u₂.MemHomBesov φ s p ∞ := by
    simpa only [ENNReal.toReal_inv, sub_self, mul_zero, add_zero] using
      hu₂_m.mono_exponent le_rfl le_top
  have hv_inf : v.MemHomBesov φ s p ∞ := by
    simpa only [ENNReal.toReal_inv, sub_self, mul_zero, add_zero] using
      hv_m.mono_exponent le_rfl le_top
  obtain ⟨_, _, hmul⟩ := exists_memHomBesov_homBesovMul_le φ hp_top hs_pos hs_sub hgap
  have hlim1 := (hmul hu₁_r hv_r hu₁_inf hv_inf).1
  have hlim2 := (hmul hu₂_r hv_r hu₂_inf hv_inf).1
  refine homBesovMul_eq_of_tendsto fun ψ ↦ ?_
  rw [add_apply]
  refine ((hlim1 ψ).add (hlim2 ψ)).congr fun N ↦ ?_
  rw [← add_apply,
    ← homBesovPartialSumMul_add_left_of_lp φ N
      (exists_homBesovPartialSum_lp_top_of_memHomBesov φ hu₁_inf N).2
      (exists_homBesovPartialSum_lp_top_of_memHomBesov φ hu₂_inf N).2
      (exists_homBesovPartialSum_lp_top_of_memHomBesov φ hv_inf N).2]

/-- **Right additivity of `homBesovMul`:** in the subcritical regime,
`homBesovMul φ u (v₁ + v₂) = homBesovMul φ u v₁ + homBesovMul φ u v₂`. -/
theorem homBesovMul_add_right (φ : ContDiffBump (0 : E)) {s : ℝ}
    {p q₁ q₂ q₃ : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp_top : p ≠ ∞) (hs_pos : 0 < s) (hs_sub : s < (Module.finrank ℝ E : ℝ) / p.toReal)
    (hgap : max 0 ((Module.finrank ℝ E : ℝ) * (2 / p.toReal - 1)) < 2 * s)
    {u v₁ v₂ : 𝓢'(E, ℂ)}
    (hu_r : IsHomRealized φ u) (hv₁_r : IsHomRealized φ v₁) (hv₂_r : IsHomRealized φ v₂)
    (hu_m : u.MemHomBesov φ s p q₁) (hv₁_m : v₁.MemHomBesov φ s p q₂)
    (hv₂_m : v₂.MemHomBesov φ s p q₃) :
    homBesovMul φ u (v₁ + v₂) = homBesovMul φ u v₁ + homBesovMul φ u v₂ := by
  rw [homBesovMul_comm φ u (v₁ + v₂), homBesovMul_comm φ u v₁, homBesovMul_comm φ u v₂]
  exact homBesovMul_add_left φ hp_top hs_pos hs_sub hgap hv₁_r hv₂_r hu_r hv₁_m hv₂_m hu_m

/-- **Left `ℂ`-homogeneity of `homBesovMul`:** in the subcritical regime,
`homBesovMul φ (c • u) v = c • homBesovMul φ u v`. -/
theorem homBesovMul_smul_left (φ : ContDiffBump (0 : E)) {s : ℝ}
    {p q₁ q₂ : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp_top : p ≠ ∞) (hs_pos : 0 < s) (hs_sub : s < (Module.finrank ℝ E : ℝ) / p.toReal)
    (hgap : max 0 ((Module.finrank ℝ E : ℝ) * (2 / p.toReal - 1)) < 2 * s)
    (c : ℂ) {u v : 𝓢'(E, ℂ)}
    (hu_r : IsHomRealized φ u) (hv_r : IsHomRealized φ v)
    (hu_m : u.MemHomBesov φ s p q₁) (hv_m : v.MemHomBesov φ s p q₂) :
    homBesovMul φ (c • u) v = c • homBesovMul φ u v := by
  have hu_inf : u.MemHomBesov φ s p ∞ := by
    simpa only [ENNReal.toReal_inv, sub_self, mul_zero, add_zero] using
      hu_m.mono_exponent le_rfl le_top
  have hv_inf : v.MemHomBesov φ s p ∞ := by
    simpa only [ENNReal.toReal_inv, sub_self, mul_zero, add_zero] using
      hv_m.mono_exponent le_rfl le_top
  obtain ⟨_, _, hmul⟩ := exists_memHomBesov_homBesovMul_le φ hp_top hs_pos hs_sub hgap
  have hlim := (hmul hu_r hv_r hu_inf hv_inf).1
  refine homBesovMul_eq_of_tendsto fun ψ ↦ ?_
  rw [smul_apply]
  refine ((hlim ψ).const_smul c).congr fun N ↦ ?_
  rw [← smul_apply,
    ← homBesovPartialSumMul_smul_left_of_lp φ N c
      (exists_homBesovPartialSum_lp_top_of_memHomBesov φ hu_inf N).2
      (exists_homBesovPartialSum_lp_top_of_memHomBesov φ hv_inf N).2]

/-- **Right `ℂ`-homogeneity of `homBesovMul`:** in the subcritical regime,
`homBesovMul φ u (c • v) = c • homBesovMul φ u v`. -/
theorem homBesovMul_smul_right (φ : ContDiffBump (0 : E)) {s : ℝ}
    {p q₁ q₂ : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp_top : p ≠ ∞) (hs_pos : 0 < s) (hs_sub : s < (Module.finrank ℝ E : ℝ) / p.toReal)
    (hgap : max 0 ((Module.finrank ℝ E : ℝ) * (2 / p.toReal - 1)) < 2 * s)
    (c : ℂ) {u v : 𝓢'(E, ℂ)}
    (hu_r : IsHomRealized φ u) (hv_r : IsHomRealized φ v)
    (hu_m : u.MemHomBesov φ s p q₁) (hv_m : v.MemHomBesov φ s p q₂) :
    homBesovMul φ u (c • v) = c • homBesovMul φ u v := by
  rw [homBesovMul_comm φ u (c • v), homBesovMul_comm φ u v]
  exact homBesovMul_smul_left φ hp_top hs_pos hs_sub hgap c hv_r hu_r hv_m hu_m

/-- **Consistency with classical `L^{p₁} × L^{p₂} → L^r` multiplication:** whenever
`[Nontrivial E]`, `1 < p₁, p₂ < ∞`, `1 ≤ r`, and `HolderTriple p₁ p₂ r`, `homBesovMul φ u v`
agrees with the pointwise `L^r` product `u * v`. -/
theorem homBesovMul_eq_mulLp [Nontrivial E] (φ : ContDiffBump (0 : E))
    {p₁ p₂ r : ℝ≥0∞} (hp₁ : 1 < p₁) (hp₁_top : p₁ ≠ ∞) (hp₂ : 1 < p₂) (hp₂_top : p₂ ≠ ∞)
    [Fact (1 ≤ r)] [ENNReal.HolderTriple p₁ p₂ r]
    (u : Lp ℂ p₁ (volume : Measure E)) (v : Lp ℂ p₂ (volume : Measure E)) :
    let _ : Fact (1 ≤ p₁) := ⟨hp₁.le⟩
    let _ : Fact (1 ≤ p₂) := ⟨hp₂.le⟩
    homBesovMul φ (u : 𝓢'(E, ℂ)) (v : 𝓢'(E, ℂ)) =
      (((Lp.memLp u).mul (r := r) (Lp.memLp v)).toLp (fun x ↦ u x * v x) : 𝓢'(E, ℂ)) := by
  let _ : Fact (1 ≤ p₁) := ⟨hp₁.le⟩
  let _ : Fact (1 ≤ p₂) := ⟨hp₂.le⟩
  obtain ⟨_, _, hB⟩ := exists_homLittlewoodPaleyBlock_eq_and_norm_le (F := ℂ) φ
  obtain ⟨_, _, hI1⟩ := exists_homLittlewoodPaleyBlock_eq_and_norm_le_of_le (F := ℂ) φ
    (p := p₁) (r := ∞) le_top
  obtain ⟨_, _, hI2⟩ := exists_homLittlewoodPaleyBlock_eq_and_norm_le_of_le (F := ℂ) φ
    (p := p₂) (r := ∞) le_top
  choose f₁ hf₁ _ using fun j : ℤ ↦ hB (p := p₁) j u
  choose f₂ hf₂ _ using fun j : ℤ ↦ hB (p := p₂) j v
  choose g₁ hg₁ _ using fun j : ℤ ↦ hI1 j (u : 𝓢'(E, ℂ)) (f₁ j) (hf₁ j)
  choose g₂ hg₂ _ using fun j : ℤ ↦ hI2 j (v : 𝓢'(E, ℂ)) (f₂ j) (hf₂ j)
  let P_u : ℕ → Lp ℂ p₁ (volume : Measure E) := fun N ↦ ∑ j ∈ Finset.Icc (-(N : ℤ)) N, f₁ j
  let P_v : ℕ → Lp ℂ p₂ (volume : Measure E) := fun N ↦ ∑ j ∈ Finset.Icc (-(N : ℤ)) N, f₂ j
  have hPu (N : ℕ) : homBesovPartialSum ℂ φ N (u : 𝓢'(E, ℂ)) = (P_u N : 𝓢'(E, ℂ)) := by
    rw [homBesovPartialSum_def, sum_apply, Lp.toTemperedDistribution_sum]
    exact Finset.sum_congr rfl fun j _ ↦ hf₁ j
  have hPv (N : ℕ) : homBesovPartialSum ℂ φ N (v : 𝓢'(E, ℂ)) = (P_v N : 𝓢'(E, ℂ)) := by
    rw [homBesovPartialSum_def, sum_apply, Lp.toTemperedDistribution_sum]
    exact Finset.sum_congr rfl fun j _ ↦ hf₂ j
  have hPu_inf (N : ℕ) : ∃ pu₀ : Lp ℂ ∞ (volume : Measure E),
      homBesovPartialSum ℂ φ N (u : 𝓢'(E, ℂ)) = (pu₀ : 𝓢'(E, ℂ)) :=
    ⟨∑ j ∈ Finset.Icc (-(N : ℤ)) N, g₁ j, by
      rw [homBesovPartialSum_def, sum_apply, Lp.toTemperedDistribution_sum]
      exact Finset.sum_congr rfl fun j _ ↦ hg₁ j⟩
  have hPv_inf (N : ℕ) : ∃ pv₀ : Lp ℂ ∞ (volume : Measure E),
      homBesovPartialSum ℂ φ N (v : 𝓢'(E, ℂ)) = (pv₀ : 𝓢'(E, ℂ)) :=
    ⟨∑ j ∈ Finset.Icc (-(N : ℤ)) N, g₂ j, by
      rw [homBesovPartialSum_def, sum_apply, Lp.toTemperedDistribution_sum]
      exact Finset.sum_congr rfl fun j _ ↦ hg₂ j⟩
  have hmul_lim : Tendsto (fun N : ℕ ↦ mulLp (r := r) (P_u N) (P_v N)) atTop
      (𝓝 (mulLp (r := r) u v)) :=
    toLp_mul_tendsto
      (tendsto_homBesovPartialSum_lp φ hp₁ hp₁_top u hPu)
      (tendsto_homBesovPartialSum_lp φ hp₂ hp₂_top v hPv)
  have hdist_lim :=
    ((Lp.toTemperedDistributionCLM ℂ (volume : Measure E) r).continuous.tendsto _).comp hmul_lim
  refine homBesovMul_eq_of_tendsto fun ψ ↦ ?_
  exact ((PointwiseConvergenceCLM.tendsto_iff_forall_tendsto.1 hdist_lim) ψ).congr fun N ↦ by
    dsimp only [Function.comp_apply, Lp.toTemperedDistributionCLM_apply]
    exact congrArg (fun T : 𝓢'(E, ℂ) ↦ T ψ)
      (homBesovPartialSumMul_eq_of_lp (hPu_inf N) (hPv_inf N) (hPu N) (hPv N)).symm

/-- **Consistency with pointwise Schwartz multiplication:** when `[Nontrivial E]`,
`homBesovMul φ (u : 𝓢'(E, ℂ)) (v : 𝓢'(E, ℂ))` agrees with the pointwise product `u * v` in
`𝓢(E, ℂ)`. -/
theorem homBesovMul_eq_schwartz_mul [Nontrivial E] (φ : ContDiffBump (0 : E)) (u v : 𝓢(E, ℂ)) :
    homBesovMul φ (u : 𝓢'(E, ℂ)) (v : 𝓢'(E, ℂ)) =
      ((SchwartzMap.pairing (ContinuousLinearMap.lsmul ℂ ℂ) u v : 𝓢(E, ℂ)) : 𝓢'(E, ℂ)) := by
  let _ : ENNReal.HolderTriple (2 : ℝ≥0∞) (2 : ℝ≥0∞) (1 : ℝ≥0∞) := by
    simpa only [mul_one] using holderTriple_two_mul 1
  have h := homBesovMul_eq_mulLp φ (by norm_num : (1 : ℝ≥0∞) < 2) ENNReal.ofNat_ne_top
    (by norm_num : (1 : ℝ≥0∞) < 2) ENNReal.ofNat_ne_top (r := 1)
    (u.toLp 2 (volume : Measure E)) (v.toLp 2 (volume : Measure E))
  dsimp only at h
  rw [Lp.toTemperedDistribution_toLp_eq, Lp.toTemperedDistribution_toLp_eq] at h
  rw [h, ← Lp.toTemperedDistribution_toLp_eq (p := 1)]
  refine toTemperedDistribution_eq_of_ae_eq _ _ ?_
  filter_upwards [coeFn_mulLp (r := 1) (u.toLp 2 volume) (v.toLp 2 volume),
    u.coeFn_toLp 2 volume, v.coeFn_toLp 2 volume,
    (SchwartzMap.pairing (ContinuousLinearMap.lsmul ℂ ℂ) u v).coeFn_toLp 1 volume]
    with x hm hu hv hp
  exact hm.trans (by rw [hu, hv, hp]; simp)

private theorem iteratedLineDerivOp_toTemperedDistributionCLM_eq (f : 𝓢(E, ℂ)) :
    ∀ {k : ℕ} (v : Fin k → E),
      ∂^{v} (f : 𝓢'(E, ℂ)) = ((∂^{v} f : 𝓢(E, ℂ)) : 𝓢'(E, ℂ))
  | 0, _ => by simp [LineDeriv.iteratedLineDerivOp_fin_zero]
  | k + 1, v => by
    simp only [LineDeriv.iteratedLineDerivOp_succ_left]
    rw [iteratedLineDerivOp_toTemperedDistributionCLM_eq f (Fin.tail v),
      lineDerivOp_toTemperedDistributionCLM_eq]

private theorem iteratedLineDerivOp_fourierMultiplierCLM {g : E → ℂ}
    (hg : g.HasTemperateGrowth) :
    ∀ {k : ℕ} (v : Fin k → E) (u : 𝓢'(E, ℂ)),
      ∂^{v} (fourierMultiplierCLM ℂ g u) = fourierMultiplierCLM ℂ g (∂^{v} u)
  | 0, _, _ => by simp [LineDeriv.iteratedLineDerivOp_fin_zero]
  | k + 1, v, u => by
    simp only [LineDeriv.iteratedLineDerivOp_succ_left]
    rw [iteratedLineDerivOp_fourierMultiplierCLM hg (Fin.tail v) u,
      TemperedDistribution.lineDeriv_eq_fourierMultiplierCLM,
      TemperedDistribution.lineDeriv_eq_fourierMultiplierCLM, map_smul,
      fourierMultiplierCLM_fourierMultiplierCLM_apply hg (by fun_prop),
      fourierMultiplierCLM_fourierMultiplierCLM_apply (by fun_prop) hg,
      show (g * fun x : E ↦ (inner ℝ x (v 0) : ℂ)) = (fun x ↦ (inner ℝ x (v 0) : ℂ)) * g
        from funext fun _ ↦ mul_comm _ _]

private theorem memHomBesov_of_schwartz_of_pos (φ : ContDiffBump (0 : E)) {s : ℝ}
    (hs : 0 < s) {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (χ : 𝓢(E, ℂ)) : (χ : 𝓢'(E, ℂ)).MemHomBesov φ s p q := by
  set B := fun j : ℤ ↦
    (SchwartzMap.fourierMultiplierCLM ℂ (fun ξ ↦ (φ.littlewoodPaley j ξ : ℂ)) χ).toLp p volume
  have hB (j : ℤ) : homLittlewoodPaleyBlock ℂ φ j (χ : 𝓢'(E, ℂ)) = B j := by
    rw [homLittlewoodPaleyBlock_apply, fourierMultiplierCLM_toTemperedDistributionCLM_eq
      (φ.hasTemperateGrowth_ofReal_littlewoodPaley j) χ, Lp.toTemperedDistribution_toLp_eq]
  obtain ⟨C₀, _, hLP⟩ := exists_homLittlewoodPaleyBlock_eq_and_norm_le (F := ℂ) φ
  have hB_lo (j : ℤ) : ‖B j‖ ≤ C₀ * ‖χ.toLp p volume‖ := by
    obtain ⟨w, hw, hwn⟩ := hLP (p := p) j (χ.toLp p volume)
    exact (lp_eq_of_td_eq (by rw [← hB j, ← Lp.toTemperedDistribution_toLp_eq (p := p) χ, hw]) :
      B j = w) ▸ hwn
  set k : ℕ := ⌈s⌉₊ + 1
  have hk_gt : s < (k : ℝ) := (Nat.le_ceil s).trans_lt (by exact_mod_cast Nat.lt_succ_self _)
  set b := stdOrthonormalBasis ℝ E; set B_rad := 2 * φ.rOut / φ.rIn
  obtain ⟨C_rev, hC_rev, hrev⟩ :=
    b.exists_norm_le_div_pow_mul_sum_norm_of_iteratedLineDerivOp_eq (F := ℂ) B_rad
  set D : (Fin k → Fin (Module.finrank ℝ E)) → 𝓢(E, ℂ) := fun i ↦ ∂^{⇑b ∘ i} χ
  set C_hi := (C_rev * 2 / φ.rIn) ^ k * ∑ i, C₀ * ‖(D i).toLp p volume‖
  have hB_hi (j : ℤ) : ‖B j‖ ≤ C_hi * (2 : ℝ) ^ (-(k : ℝ) * j) := by
    set R : ℝ := 2 ^ (j - 1) * φ.rIn
    have hvan : Distribution.IsVanishingOn (𝓕 (B j : 𝓢'(E, ℂ)) : 𝓢'(E, ℂ))
        (ball 0 R ∪ (closedBall 0 (B_rad * R))ᶜ) := by
      rw [← hB j, homLittlewoodPaleyBlock_apply]
      refine isVanishingOn_fourier_fourierMultiplierCLM (fun ξ hξ ↦ ?_) (χ : 𝓢'(E, ℂ))
      rcases hξ with hball | hcomp
      · rw [φ.littlewoodPaley_eq_zero_of_norm_le (mem_ball_zero_iff.1 hball).le,
          Complex.ofReal_zero]
      · have hBR : B_rad * R = 2 ^ j * φ.rOut := by
          dsimp only [B_rad, R]; rw [zpow_sub_one₀ (two_ne_zero (α := ℝ))]
          field_simp [φ.rIn_pos.ne']
        rw [hBR, mem_compl_iff, mem_closedBall_zero_iff, not_le] at hcomp
        rw [φ.littlewoodPaley_eq_zero_of_le_norm hcomp.le, Complex.ofReal_zero]
    choose g hg hgn using fun i ↦ @hLP p inferInstance j ((D i).toLp p volume)
    have hderiv (i : Fin k → Fin (Module.finrank ℝ E)) : ∂^{⇑b ∘ i} (B j : 𝓢'(E, ℂ)) = g i := by
      rw [← hB j, homLittlewoodPaleyBlock_apply,
        iteratedLineDerivOp_fourierMultiplierCLM (φ.hasTemperateGrowth_ofReal_littlewoodPaley j),
        iteratedLineDerivOp_toTemperedDistributionCLM_eq,
        ← Lp.toTemperedDistribution_toLp_eq (p := p), ← homLittlewoodPaleyBlock_apply, hg i]
    have hCR : C_rev / R = (C_rev * 2 / φ.rIn) * (2 : ℝ) ^ (-(j : ℝ)) := by
      dsimp only [R]; rw [zpow_sub_one₀ (two_ne_zero (α := ℝ)), Real.rpow_neg zero_le_two,
        Real.rpow_intCast]; field_simp [φ.rIn_pos.ne']
    exact (hrev k (mul_pos (zpow_pos two_pos _) φ.rIn_pos) (B j) g hvan hderiv).trans <|
      (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hgn i)
        (pow_nonneg (div_nonneg hC_rev (mul_pos (zpow_pos two_pos _) φ.rIn_pos).le) _)).trans_eq <|
        by rw [hCR, mul_pow, ← Real.rpow_natCast ((2 : ℝ) ^ _), ← Real.rpow_mul zero_le_two]
           simp only [C_hi]; ring_nf
  have hsum : Summable fun j : ℤ ↦ ‖(2 : ℝ) ^ (s * j) * ‖B j‖‖ := by
    rw [summable_int_iff_summable_nat_and_neg]
    refine ⟨((summable_geometric_of_lt_one (by positivity) (Real.rpow_lt_one_of_one_lt_of_neg
        one_lt_two (sub_neg.2 hk_gt))).mul_left C_hi).of_nonneg_of_le (fun _ ↦ norm_nonneg _)
        fun n ↦ ?_,
      ((summable_geometric_of_lt_one (by positivity) (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two
        (neg_lt_zero.2 hs))).mul_left (C₀ * ‖χ.toLp p volume‖)).of_nonneg_of_le
        (fun _ ↦ norm_nonneg _) fun n ↦ ?_⟩
    · rw [Real.norm_of_nonneg (by positivity)]
      exact (mul_le_mul_of_nonneg_left (hB_hi n) (by positivity)).trans_eq <| by
        rw [mul_left_comm, ← Real.rpow_add two_pos, ← Real.rpow_natCast ((2 : ℝ) ^ _),
          ← Real.rpow_mul zero_le_two]; congr 2; push_cast; ring
    · rw [Real.norm_of_nonneg (by positivity)]
      exact (mul_le_mul_of_nonneg_left (hB_lo _) (by positivity)).trans_eq <| by
        rw [mul_comm (C₀ * _), ← Real.rpow_natCast ((2 : ℝ) ^ (-s)),
          ← Real.rpow_mul zero_le_two]; congr 2; push_cast; ring
  exact memHomBesov_iff.2 ⟨B, hB, ((memℓp_gen_iff (by norm_num : 0 < (1 : ℝ≥0∞).toReal)).2
    (by simpa using hsum)).of_exponent_ge (by exact_mod_cast (Fact.out : 1 ≤ q))⟩

private theorem norm_toLp_pos_of_ne_zero {p : ℝ≥0∞} [Fact (1 ≤ p)] {h : 𝓢(E, ℂ)}
    (hh : h ≠ 0) : 0 < ‖h.toLp p volume‖ := norm_pos_iff.2 fun h0 ↦ hh <| by
  have he : eLpNorm (h : E → ℂ) p volume = 0 := ((ENNReal.toReal_eq_zero_iff _).1 <| by
    rw [← eLpNorm_congr_ae (h.coeFn_toLp p volume), ← Lp.norm_def, h0, norm_zero]).resolve_right
    (h.eLpNorm_lt_top p volume).ne
  ext x; exact congrFun ((h.continuous.ae_eq_iff_eq volume continuous_zero).1
    ((eLpNorm_eq_zero_iff (zero_lt_one.trans_le Fact.out).ne').1 he)) x

private theorem homBesovSeminorm_gaussian_pos [Nontrivial E] (φ : ContDiffBump (0 : E))
    (s : ℝ) {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] {b : ℂ} (hb : 0 < b.re)
    (hmem : ((SchwartzMap.gaussian hb : 𝓢(E, ℂ)) : 𝓢'(E, ℂ)).MemHomBesov φ s p q) :
    0 < homBesovSeminorm φ s p q
      ((SchwartzMap.gaussian hb : 𝓢(E, ℂ)) : 𝓢'(E, ℂ)) := by
  obtain ⟨η, hη⟩ := exists_ne (0 : E)
  obtain ⟨j₀, hj₀⟩ : ∃ j : ℤ, φ.littlewoodPaley j η ≠ 0 := by
    by_contra h; push Not at h
    exact one_ne_zero ((φ.hasSum_littlewoodPaley hη).unique (by simpa only [h] using hasSum_zero))
  set ξ₀ := ((2 : ℝ) ^ j₀)⁻¹ • η
  have hψ₀ : φ.littlewoodPaley 0 ξ₀ ≠ 0 := by rwa [← φ.littlewoodPaley_apply_eq_zero_apply j₀ η]
  set g : 𝓢(E, ℂ) := SchwartzMap.gaussian hb
  set M₀ := SchwartzMap.fourierMultiplierCLM ℂ (fun ξ ↦ (φ.littlewoodPaley 0 ξ : ℂ)) g
  have hM₀_eq : homLittlewoodPaleyBlock ℂ φ 0 (g : 𝓢'(E, ℂ)) = (M₀.toLp p volume : 𝓢'(E, ℂ)) := by
    rw [homLittlewoodPaleyBlock_apply, fourierMultiplierCLM_toTemperedDistributionCLM_eq
      (φ.hasTemperateGrowth_ofReal_littlewoodPaley 0) g, Lp.toTemperedDistribution_toLp_eq]
  have hM₀_ne : M₀ ≠ 0 := fun h0 ↦ by
    have hval := congrArg (fun h : 𝓢(E, ℂ) ↦ h ξ₀)
      (by rw [h0, FourierTransform.fourier_zero] : 𝓕 M₀ = 0)
    simp only [M₀, SchwartzMap.fourierMultiplierCLM_apply, FourierTransform.fourier_fourierInv_eq,
      SchwartzMap.smulLeftCLM_apply_apply (φ.hasTemperateGrowth_ofReal_littlewoodPaley 0),
      zero_apply, smul_eq_mul] at hval
    have hfg : (𝓕 g) ξ₀ ≠ 0 := by
      rw [SchwartzMap.fourier_coe, SchwartzMap.coe_gaussian, fourier_gaussian_innerProductSpace hb]
      exact mul_ne_zero (Complex.cpow_ne_zero_iff.2 <| Or.inl <|
        div_ne_zero (Complex.ofReal_ne_zero.2 Real.pi_ne_zero) fun h ↦ hb.ne' (by simp [h]))
        (Complex.exp_ne_zero _)
    exact (mul_ne_zero (Complex.ofReal_ne_zero.2 hψ₀) hfg) hval
  have hle := rpow_mul_norm_block_le_homBesovSeminorm hmem hM₀_eq
  simp only [Int.cast_zero, mul_zero, Real.rpow_zero, one_mul] at hle
  exact (norm_toLp_pos_of_ne_zero hM₀_ne).trans_le hle

/-- **Gaussian positive non-vacuity witness for the subcritical Besov product:**
for `[Nontrivial E]`, `1 ≤ p < ∞`, `1 ≤ q ≤ ∞`, `0 < s < dim_{\mathbb{R}} E / p`, and
`max 0 (dim E * (2 / p - 1)) < 2 * s`, the Gaussians `u(x) = v(x) = exp (-‖x‖²)` lie in
`\mathcal{S}'_h ∩ \dot{B}^s_{p,q}` and `homBesovMul φ u v = exp (-2 ‖x‖²)` lies in
`\mathcal{S}'_h ∩ \dot{B}^{2s - dim E / p}_{p,q}`, with strictly positive seminorms. -/
theorem exists_memHomBesov_homBesovMul_pos [Nontrivial E] (φ : ContDiffBump (0 : E)) {s : ℝ}
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ∞)
    (hs_pos : 0 < s) (hs_sub : s < (Module.finrank ℝ E : ℝ) / p.toReal)
    (hgap : max 0 ((Module.finrank ℝ E : ℝ) * (2 / p.toReal - 1)) < 2 * s)
    [Fact (1 ≤ q)] :
    ∃ u v : 𝓢'(E, ℂ),
      IsHomRealized φ u ∧ IsHomRealized φ v ∧
      u.MemHomBesov φ s p q ∧ v.MemHomBesov φ s p q ∧
      IsHomRealized φ (homBesovMul φ u v) ∧
      (homBesovMul φ u v).MemHomBesov φ (2 * s - (Module.finrank ℝ E : ℝ) / p.toReal) p q ∧
      0 < homBesovSeminorm φ s p q u ∧
      0 < homBesovSeminorm φ s p q v ∧
      0 < homBesovSeminorm φ (2 * s - (Module.finrank ℝ E : ℝ) / p.toReal) p q
        (homBesovMul φ u v) := by
  set g₁ : 𝓢(E, ℂ) := SchwartzMap.gaussian (V := E) (by norm_num : 0 < (1 : ℂ).re)
  set g₂ : 𝓢(E, ℂ) := SchwartzMap.gaussian (V := E) (by norm_num : 0 < (2 : ℂ).re)
  have hg₁_r : IsHomRealized φ (g₁ : 𝓢'(E, ℂ)) := by
    rw [← Lp.toTemperedDistribution_toLp_eq (p := 2) g₁]
    exact IsHomRealized.of_lp (φ := φ) ENNReal.ofNat_ne_top _
  have hg₁_m : (g₁ : 𝓢'(E, ℂ)).MemHomBesov φ s p q := memHomBesov_of_schwartz_of_pos φ hs_pos g₁
  obtain ⟨_, _, hmul⟩ := exists_memHomBesov_homBesovMul_le φ hp_top hs_pos hs_sub hgap
  obtain ⟨_, hprod_r, hprod_m, _⟩ := hmul hg₁_r hg₁_r hg₁_m hg₁_m
  have hprod_eq : homBesovMul φ (g₁ : 𝓢'(E, ℂ)) (g₁ : 𝓢'(E, ℂ)) = (g₂ : 𝓢'(E, ℂ)) := by
    rw [homBesovMul_eq_schwartz_mul]
    ext ψ; rw [SchwartzMap.coe_apply, SchwartzMap.coe_apply]
    congr 1 with x
    simp only [SchwartzMap.pairing_apply, ContinuousLinearMap.lsmul_apply, smul_eq_mul, g₁, g₂,
      SchwartzMap.gaussian_apply, ← Complex.exp_add]
    congr 2; ring
  have hg₁_pos : 0 < homBesovSeminorm φ s p q (g₁ : 𝓢'(E, ℂ)) :=
    homBesovSeminorm_gaussian_pos φ s (by norm_num : 0 < (1 : ℂ).re) hg₁_m
  have hprod_pos : 0 < homBesovSeminorm φ (2 * s - (Module.finrank ℝ E : ℝ) / p.toReal) p q
      (homBesovMul φ (g₁ : 𝓢'(E, ℂ)) (g₁ : 𝓢'(E, ℂ))) := by
    have hmem2 : (g₂ : 𝓢'(E, ℂ)).MemHomBesov φ (2 * s - (Module.finrank ℝ E : ℝ) / p.toReal) p q :=
      hprod_eq ▸ hprod_m
    rw [hprod_eq]
    exact homBesovSeminorm_gaussian_pos φ (2 * s - (Module.finrank ℝ E : ℝ) / p.toReal)
      (by norm_num : 0 < (2 : ℂ).re) hmem2
  exact ⟨g₁, g₁, hg₁_r, hg₁_r, hg₁_m, hg₁_m, hprod_r, hprod_m, hg₁_pos, hg₁_pos, hprod_pos⟩

end AlgebraicAndCompatibility

end TemperedDistribution
