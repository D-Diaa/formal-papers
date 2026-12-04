module

public import Mathlib.Topology.ContinuousMap.Compact
public import TauCeti.Analysis.Semigroups.Basic
public import TauCeti.Analysis.Semigroups.Resolvent.Basic

import PaperLib.Analysis.LaplaceTransform.LerchLaplaceUniqueness
import PaperLib.Probability.MarkovProcess.CompactFellerTransition
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Data.Rat.Denumerable
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.TietzeExtension
import TauCeti.Analysis.Semigroups.Generator.OrbitDerivative
import TauCeti.Analysis.Semigroups.Resolvent.Identity

/-!
# Trotter–Kato Uniform Ambient Semigroup Convergence

This module proves, unconditionally under standard Lean axioms, a Trotter–Kato convergence theorem
for strongly continuous contraction semigroups on `C(K_n, ℝ)` over compact metric spaces `K_n`
embedded continuously into a compact ambient metric space `Z`: uniform ambient convergence of the
Laplace resolvents implies uniform ambient convergence of the semigroups on every compact time
interval `[0, T]`.

## Main results

- `PaperLib.ProbabilityTheory.feller_semigroup_tendsto_of_resolvent`: Trotter–Kato uniform ambient
  semigroup convergence from uniform ambient resolvent convergence and Hausdorff proximity.
-/

open scoped NNReal Topology
open Filter MeasureTheory ProbabilityTheory

public section

namespace PaperLib.ProbabilityTheory

universe u₁ u₂ u₃

section Helpers

/-- Orbit of `u = S.resolvent 1 one_pos f` is globally `2 ‖f‖`-Lipschitz in time. -/
private lemma norm_sub_resolvent_one_le
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (S : TauCeti.Semigroups.ContractionSemigroup X) (f : X) (t s : ℝ≥0) :
    ‖S t (S.resolvent 1 one_pos f) - S s (S.resolvent 1 one_pos f)‖ ≤
      2 * ‖f‖ * |(t : ℝ) - (s : ℝ)| := by
  let u : X := S.resolvent 1 one_pos f
  have hu_dom : u ∈ S.toStronglyContinuousSemigroup.domain :=
    S.resolvent_mem_domain 1 one_pos f
  let uDom : S.toStronglyContinuousSemigroup.domain := ⟨u, hu_dom⟩
  let Au : X := S.toStronglyContinuousSemigroup.generator
    ⟨u, by rw [S.toStronglyContinuousSemigroup.generator_domain]; exact hu_dom⟩
  have hRight : (1 : ℝ) • u - Au = f := S.resolventRightInv 1 one_pos f
  have hAu_eq : Au = u - f := by
    have h1 : u - Au = f := by simpa [one_smul] using hRight
    rw [← h1]
    abel
  have hu_norm : ‖u‖ ≤ ‖f‖ := by
    have h1 := ContinuousLinearMap.le_opNorm (S.resolvent 1 one_pos) f
    have h2 : ‖S.resolvent 1 one_pos‖ ≤ 1 := by
      simpa using S.resolvent_norm_le 1 one_pos
    exact h1.trans (by nlinarith [norm_nonneg f])
  have hAu_norm : ‖Au‖ ≤ 2 * ‖f‖ := by
    rw [hAu_eq]
    exact (norm_sub_le u f).trans (by linarith)
  have hderiv : ∀ r ∈ Set.Ici (0 : ℝ),
      HasDerivWithinAt (fun x : ℝ ↦ S.toStronglyContinuousSemigroup.realOperator x u)
        (S.toStronglyContinuousSemigroup.realOperator r Au) (Set.Ici (0 : ℝ)) r := by
    intro r hr
    have h := S.toStronglyContinuousSemigroup.realOperator_hasDerivWithinAt_Ici uDom hr
    rwa [S.toStronglyContinuousSemigroup.realOperator_generator_map uDom] at h
  have hbound : ∀ r ∈ Set.Ici (0 : ℝ),
      ‖S.toStronglyContinuousSemigroup.realOperator r Au‖ ≤ 2 * ‖f‖ := by
    intro r _
    have h1 := ContinuousLinearMap.le_opNorm
      (S.toStronglyContinuousSemigroup.realOperator r) Au
    have h2 : ‖S.toStronglyContinuousSemigroup.realOperator r‖ ≤ 1 := S.contracting_real r
    exact h1.trans (by nlinarith [norm_nonneg Au])
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun x : ℝ ↦ S.toStronglyContinuousSemigroup.realOperator x u)
    (f' := fun x : ℝ ↦ S.toStronglyContinuousSemigroup.realOperator x Au)
    (s := Set.Ici (0 : ℝ)) (C := 2 * ‖f‖)
    hderiv hbound (convex_Ici 0) (NNReal.coe_nonneg s) (NNReal.coe_nonneg t)
  have hts : S.toStronglyContinuousSemigroup.realOperator (t : ℝ) u = S t u := by
    rw [S.toStronglyContinuousSemigroup.realOperator_def, S.toStronglyContinuousSemigroup_apply,
      Real.toNNReal_coe]
  have hss : S.toStronglyContinuousSemigroup.realOperator (s : ℝ) u = S s u := by
    rw [S.toStronglyContinuousSemigroup.realOperator_def, S.toStronglyContinuousSemigroup_apply,
      Real.toNNReal_coe]
  rw [hts, hss, Real.norm_eq_abs] at hmvt
  exact hmvt

/-- Tietze extension along a continuous injection from a compact space into a metric space. -/
private lemma exists_continuousMap_comp_eq
    {K : Type u₂} [MetricSpace K] [CompactSpace K]
    {Z : Type u₃} [MetricSpace Z]
    {ι : K → Z} (hι : Continuous ι) (hι_inj : Function.Injective ι)
    (f₀ : C(K, ℝ)) :
    ∃ f : C(Z, ℝ), f.comp ⟨ι, hι⟩ = f₀ := by
  let e : K ≃ₜ Set.range ι :=
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofInjective ι hι_inj)
      (hι.subtype_mk fun x ↦ Set.mem_range_self x)
  have hclosed : IsClosed (Set.range ι) := (isCompact_range hι).isClosed
  let g₀ : C(Set.range ι, ℝ) := f₀.comp ⟨e.symm, e.symm.continuous⟩
  obtain ⟨f, hf⟩ := ContinuousMap.exists_restrict_eq hclosed g₀
  refine ⟨f, ?_⟩
  ext x
  have hx := ContinuousMap.congr_fun hf ⟨ι x, Set.mem_range_self x⟩
  have he : e.symm ⟨ι x, Set.mem_range_self x⟩ = x := e.symm_apply_apply x
  simpa [g₀, he] using hx

/-- Extract a pointwise-convergent subsequence from a uniformly bounded, uniformly Lipschitz
sequence of functions `ℝ≥0 → ℝ`. -/
private lemma exists_subseq_tendsto_of_lipschitz
    {φ : ℕ → ℝ≥0 → ℝ} {B L : ℝ} (hL : 0 ≤ L)
    (hbound : ∀ k t, |φ k t| ≤ B)
    (hlip : ∀ k t s, |φ k t - φ k s| ≤ L * |(t : ℝ) - (s : ℝ)|) :
    ∃ (σ : ℕ → ℕ) (ψ : ℝ≥0 → ℝ),
      StrictMono σ ∧
      (∀ t, |ψ t| ≤ B) ∧
      (∀ t s, |ψ t - ψ s| ≤ L * |(t : ℝ) - (s : ℝ)|) ∧
      ∀ t, Tendsto (fun k ↦ φ (σ k) t) atTop (𝓝 (ψ t)) := by
  let I := Set.Icc (-B) B
  have hI_mem : ∀ k (q : ℚ≥0), φ k (q : ℝ≥0) ∈ I := fun k q ↦
    abs_le.mp (hbound k (q : ℝ≥0))
  have : Countable ℚ≥0 := Function.Injective.countable (f := ((↑) : ℚ≥0 → ℚ)) NNRat.cast_injective
  let seq : ℕ → (ℚ≥0 → I) := fun k q ↦ ⟨φ k (q : ℝ≥0), hI_mem k q⟩
  obtain ⟨g₀, _, σ, hσ_mono, hσ_lim⟩ :=
    isCompact_univ.tendsto_subseq (x := seq) (fun _ ↦ Set.mem_univ _)
  have hlim_rat : ∀ q : ℚ≥0, Tendsto (fun k ↦ φ (σ k) (q : ℝ≥0)) atTop (𝓝 (g₀ q : ℝ)) := by
    intro q
    have hq := (continuous_apply q).continuousAt.tendsto.comp hσ_lim
    exact continuous_subtype_val.continuousAt.tendsto.comp hq
  have hcauchy : ∀ t : ℝ≥0, CauchySeq (fun k ↦ φ (σ k) t) := by
    intro t
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have hδ : 0 < ε / (3 * (L + 1)) := by positivity
    obtain ⟨M, hM⟩ := exists_nat_one_div_lt hδ
    let k : ℕ := ⌊(t : ℝ) * ((M : ℝ) + 1)⌋₊
    let q : ℚ≥0 := (k : ℚ≥0) / ((M : ℚ≥0) + 1)
    have hqt' : |(t : ℝ) - ((q : ℝ≥0) : ℝ)| < ε / (3 * (L + 1)) := by
      have hq_val : ((q : ℝ≥0) : ℝ) = (k : ℝ) / ((M : ℝ) + 1) := by
        simp [q]
      have hMpos : (0 : ℝ) < (M : ℝ) + 1 := by positivity
      have hle : (k : ℝ) ≤ (t : ℝ) * ((M : ℝ) + 1) :=
        Nat.floor_le (mul_nonneg (NNReal.coe_nonneg t) hMpos.le)
      have hlt : (t : ℝ) * ((M : ℝ) + 1) < (k : ℝ) + 1 := Nat.lt_floor_add_one _
      have hdiv_le : (k : ℝ) / ((M : ℝ) + 1) ≤ (t : ℝ) := (div_le_iff₀ hMpos).mpr hle
      have hdiv_lt : (t : ℝ) - (k : ℝ) / ((M : ℝ) + 1) < 1 / ((M : ℝ) + 1) := by
        rw [sub_lt_iff_lt_add', ← add_div, lt_div_iff₀ hMpos]
        linarith
      rw [hq_val, abs_of_nonneg (sub_nonneg.mpr hdiv_le)]
      exact hdiv_lt.trans hM
    have hq_cauchy := (hlim_rat q).cauchySeq
    rw [Metric.cauchySeq_iff] at hq_cauchy
    obtain ⟨N, hN⟩ := hq_cauchy (ε / 3) (by positivity)
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    rw [Real.dist_eq]
    have h1 := hlip (σ m) t (q : ℝ≥0)
    have h2 := hlip (σ n) t (q : ℝ≥0)
    have h3 : |φ (σ m) (q : ℝ≥0) - φ (σ n) (q : ℝ≥0)| < ε / 3 := by
      simpa [Real.dist_eq] using hN m hm n hn
    have hL1 : L * |(t : ℝ) - ((q : ℝ≥0) : ℝ)| < ε / 3 := by
      have hpos : 0 < L + 1 := by linarith
      have hmul : L * (ε / (3 * (L + 1))) < ε / 3 := by
        rw [mul_div_assoc', div_lt_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      exact (mul_le_mul_of_nonneg_left hqt'.le hL).trans_lt hmul
    have htri : |φ (σ m) t - φ (σ n) t| ≤
        |φ (σ m) t - φ (σ m) (q : ℝ≥0)| + |φ (σ m) (q : ℝ≥0) - φ (σ n) (q : ℝ≥0)| +
          |φ (σ n) t - φ (σ n) (q : ℝ≥0)| := by
      calc |φ (σ m) t - φ (σ n) t|
          = |(φ (σ m) t - φ (σ m) (q : ℝ≥0)) + (φ (σ m) (q : ℝ≥0) - φ (σ n) (q : ℝ≥0)) +
              (φ (σ n) (q : ℝ≥0) - φ (σ n) t)| := by ring_nf
        _ ≤ |(φ (σ m) t - φ (σ m) (q : ℝ≥0)) + (φ (σ m) (q : ℝ≥0) - φ (σ n) (q : ℝ≥0))| +
              |φ (σ n) (q : ℝ≥0) - φ (σ n) t| := abs_add_le _ _
        _ ≤ |φ (σ m) t - φ (σ m) (q : ℝ≥0)| + |φ (σ m) (q : ℝ≥0) - φ (σ n) (q : ℝ≥0)| +
              |φ (σ n) (q : ℝ≥0) - φ (σ n) t| := by gcongr; exact abs_add_le _ _
        _ = _ := by rw [abs_sub_comm (φ (σ n) (q : ℝ≥0))]
    linarith
  choose ψ hψ using fun t ↦ cauchySeq_tendsto_of_complete (hcauchy t)
  refine ⟨σ, ψ, hσ_mono, ?_, ?_, hψ⟩
  · intro t
    exact le_of_tendsto ((hψ t).abs) (Eventually.of_forall fun k ↦ hbound (σ k) t)
  · intro t s
    exact le_of_tendsto (((hψ t).sub (hψ s)).abs) (Eventually.of_forall fun k ↦ hlip (σ k) t s)

/-- Uniform ambient convergence on the image of `resolvent 1 one_pos`. -/
private lemma feller_semigroup_tendsto_resolvent_one
    {Kn : ℕ → Type u₁} [∀ n, MetricSpace (Kn n)] [∀ n, CompactSpace (Kn n)]
    {K : Type u₂} [MetricSpace K] [CompactSpace K]
    {Z : Type u₃} [MetricSpace Z] [CompactSpace Z]
    {ιn : ∀ n, Kn n → Z} (hιn : ∀ n, Continuous (ιn n))
    {ι : K → Z} (hι : Continuous ι)
    (Sn : ∀ n, TauCeti.Semigroups.ContractionSemigroup C(Kn n, ℝ))
    (S : TauCeti.Semigroups.ContractionSemigroup C(K, ℝ))
    (hres_conv : ∀ (α : ℝ) (hα : 0 < α) (g : C(Z, ℝ)) (ε : ℝ), 0 < ε →
      ∃ δ > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ (x : Kn n) (y : K),
        dist (ιn n x) (ι y) < δ →
          |(Sn n).resolvent α hα (g.comp ⟨ιn n, hιn n⟩) x -
            S.resolvent α hα (g.comp ⟨ι, hι⟩) y| < ε)
    (f : C(Z, ℝ)) (T : ℝ≥0) (ε : ℝ) (hε : 0 < ε) :
    ∃ δ > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ t ≤ T, ∀ (x : Kn n) (y : K),
      dist (ιn n x) (ι y) < δ →
        |Sn n t ((Sn n).resolvent 1 one_pos (f.comp ⟨ιn n, hιn n⟩)) x -
          S t (S.resolvent 1 one_pos (f.comp ⟨ι, hι⟩)) y| < ε := by
  by_contra hcontra
  push Not at hcontra
  have hex : ∀ k : ℕ, ∃ (n : ℕ) (t : ℝ≥0) (x : Kn n) (y : K),
      k ≤ n ∧ t ≤ T ∧ dist (ιn n x) (ι y) < 1 / ((k : ℝ) + 1) ∧
      ε ≤ |Sn n t ((Sn n).resolvent 1 one_pos (f.comp ⟨ιn n, hιn n⟩)) x -
        S t (S.resolvent 1 one_pos (f.comp ⟨ι, hι⟩)) y| := fun k ↦ by
    rcases hcontra (1 / ((k : ℝ) + 1)) (by positivity) k with ⟨n, hn, t, ht, x, y, hxy, hge⟩
    exact ⟨n, t, x, y, hn, ht, hxy, hge⟩
  choose nSeq tSeq xSeq ySeq hn_ge ht_le hdist hbad using hex
  let pairSeq : ℕ → Set.Icc (0 : ℝ≥0) T × K :=
    fun k ↦ (⟨tSeq k, NNReal.zero_le_coe, ht_le k⟩, ySeq k)
  obtain ⟨⟨⟨t₀, _, ht₀T⟩, y₀⟩, _, σ₁, hσ₁_mono, hσ₁_lim⟩ :=
    isCompact_univ.tendsto_subseq (x := pairSeq) (fun _ ↦ Set.mem_univ _)
  have ht_lim : Tendsto (fun k ↦ tSeq (σ₁ k)) atTop (𝓝 t₀) :=
    continuous_subtype_val.continuousAt.tendsto.comp
      (continuous_fst.continuousAt.tendsto.comp hσ₁_lim)
  have hy_lim : Tendsto (fun k ↦ ySeq (σ₁ k)) atTop (𝓝 y₀) :=
    continuous_snd.continuousAt.tendsto.comp hσ₁_lim
  let un : ∀ n, C(Kn n, ℝ) := fun n ↦ (Sn n).resolvent 1 one_pos (f.comp ⟨ιn n, hιn n⟩)
  let u : C(K, ℝ) := S.resolvent 1 one_pos (f.comp ⟨ι, hι⟩)
  let φ : ℕ → ℝ≥0 → ℝ := fun k s ↦ Sn (nSeq (σ₁ k)) s (un (nSeq (σ₁ k))) (xSeq (σ₁ k))
  let φLim : ℝ≥0 → ℝ := fun s ↦ S s u y₀
  have hfn_norm : ∀ n, ‖f.comp ⟨ιn n, hιn n⟩‖ ≤ ‖f‖ := fun n ↦
    (ContinuousMap.norm_le _ (norm_nonneg f)).mpr fun x ↦
      ContinuousMap.norm_coe_le_norm f (ιn n x)
  have hφ_bound : ∀ k s, |φ k s| ≤ ‖f‖ := by
    intro k s
    have h1 : |φ k s| ≤ ‖Sn (nSeq (σ₁ k)) s (un (nSeq (σ₁ k)))‖ := by
      simpa [φ, Real.norm_eq_abs] using
        ContinuousMap.norm_coe_le_norm (Sn (nSeq (σ₁ k)) s (un (nSeq (σ₁ k)))) (xSeq (σ₁ k))
    have h2 : ‖Sn (nSeq (σ₁ k)) s (un (nSeq (σ₁ k)))‖ ≤ ‖un (nSeq (σ₁ k))‖ := by
      have hle := ContinuousLinearMap.le_opNorm (Sn (nSeq (σ₁ k)) s) (un (nSeq (σ₁ k)))
      have hc : ‖Sn (nSeq (σ₁ k)) s‖ ≤ 1 := (Sn (nSeq (σ₁ k))).contracting s
      exact hle.trans (by nlinarith [norm_nonneg (un (nSeq (σ₁ k)))])
    have h3 : ‖un (nSeq (σ₁ k))‖ ≤ ‖f.comp ⟨ιn (nSeq (σ₁ k)), hιn (nSeq (σ₁ k))⟩‖ := by
      have hle := ContinuousLinearMap.le_opNorm
        ((Sn (nSeq (σ₁ k))).resolvent 1 one_pos) (f.comp ⟨ιn (nSeq (σ₁ k)), hιn (nSeq (σ₁ k))⟩)
      have hr : ‖(Sn (nSeq (σ₁ k))).resolvent 1 one_pos‖ ≤ 1 := by
        simpa using (Sn (nSeq (σ₁ k))).resolvent_norm_le 1 one_pos
      exact hle.trans (by nlinarith [norm_nonneg (f.comp ⟨ιn (nSeq (σ₁ k)), hιn (nSeq (σ₁ k))⟩)])
    exact h1.trans (h2.trans (h3.trans (hfn_norm _)))
  have hφ_lip : ∀ k t s, |φ k t - φ k s| ≤ (2 * ‖f‖) * |(t : ℝ) - (s : ℝ)| := by
    intro k t s
    have h1 : |φ k t - φ k s| ≤
        ‖Sn (nSeq (σ₁ k)) t (un (nSeq (σ₁ k))) - Sn (nSeq (σ₁ k)) s (un (nSeq (σ₁ k)))‖ := by
      simpa [φ, Real.norm_eq_abs] using
        ContinuousMap.norm_coe_le_norm
          (Sn (nSeq (σ₁ k)) t (un (nSeq (σ₁ k))) - Sn (nSeq (σ₁ k)) s (un (nSeq (σ₁ k))))
          (xSeq (σ₁ k))
    have h2 := norm_sub_resolvent_one_le (Sn (nSeq (σ₁ k)))
      (f.comp ⟨ιn (nSeq (σ₁ k)), hιn (nSeq (σ₁ k))⟩) t s
    have h3 := hfn_norm (nSeq (σ₁ k))
    exact h1.trans (h2.trans (by
      gcongr))
  obtain ⟨σ₂, ψ, hσ₂_mono, hψ_bound, hψ_lip, hψ_lim⟩ :=
    exists_subseq_tendsto_of_lipschitz (by positivity) hφ_bound hφ_lip
  let σ : ℕ → ℕ := σ₁ ∘ σ₂
  have hσ_mono : StrictMono σ := hσ₁_mono.comp hσ₂_mono
  have hn_atTop : Tendsto (fun k ↦ nSeq (σ k)) atTop atTop :=
    tendsto_atTop_mono (fun k ↦ (hσ_mono.id_le k).trans (hn_ge (σ k))) tendsto_id
  have hdist_zero : Tendsto (fun k ↦ dist (ιn (nSeq (σ k)) (xSeq (σ k))) (ι y₀)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun k ↦ dist (ιn (nSeq (σ k)) (xSeq (σ k))) (ι (ySeq (σ k))))
        atTop (𝓝 0) := by
      refine squeeze_zero (fun _ ↦ dist_nonneg) (fun k ↦ (hdist (σ k)).le) ?_
      have h0 : Tendsto (fun m : ℕ ↦ (1 : ℝ) / ((m : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      exact h0.comp hσ_mono.tendsto_atTop
    have h2 : Tendsto (fun k ↦ dist (ι (ySeq (σ k))) (ι y₀)) atTop (𝓝 0) := by
      have hy2 : Tendsto (fun k ↦ ι (ySeq (σ k))) atTop (𝓝 (ι y₀)) :=
        hι.continuousAt.tendsto.comp (hy_lim.comp hσ₂_mono.tendsto_atTop)
      simpa using hy2.dist (tendsto_const_nhds (x := ι y₀))
    refine squeeze_zero (fun _ ↦ dist_nonneg)
      (fun k ↦ dist_triangle (ιn (nSeq (σ k)) (xSeq (σ k))) (ι (ySeq (σ k))) (ι y₀)) ?_
    simpa using h1.add h2
  have hres_tendsto : ∀ (α : ℝ) (hα : 0 < α),
      Tendsto (fun k ↦ (Sn (nSeq (σ k))).resolvent α hα
          (f.comp ⟨ιn (nSeq (σ k)), hιn (nSeq (σ k))⟩) (xSeq (σ k)))
        atTop (𝓝 (S.resolvent α hα (f.comp ⟨ι, hι⟩) y₀)) := by
    intro α hα
    rw [Metric.tendsto_atTop]
    intro η hη
    obtain ⟨δ, hδ, N, hN⟩ := hres_conv α hα f η hη
    have hEv1 : ∀ᶠ k in atTop, N ≤ nSeq (σ k) := hn_atTop.eventually (eventually_ge_atTop N)
    have hEv2 : ∀ᶠ k in atTop, dist (ιn (nSeq (σ k)) (xSeq (σ k))) (ι y₀) < δ :=
      hdist_zero.eventually (gt_mem_nhds hδ)
    obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp (hEv1.and hEv2)
    exact ⟨K₀, fun k hk ↦ by
      rw [Real.dist_eq]
      exact hN _ (hK₀ k hk).1 _ y₀ (hK₀ k hk).2⟩
  have hcont_S_u : Continuous (fun s : ℝ≥0 ↦ S s u) := by
    have h1 := (S.toStronglyContinuousSemigroup.continuous_realOperator_apply u).comp
      NNReal.continuous_coe
    refine h1.congr fun s ↦ ?_
    rw [Function.comp_apply, S.toStronglyContinuousSemigroup.realOperator_def,
      S.toStronglyContinuousSemigroup_apply, Real.toNNReal_coe]
  have hlap_eq : ∀ α : ℝ, 2 ≤ α →
      ∫ s in Set.Ioi (0 : ℝ), Real.exp (-(α * s)) * ψ s.toNNReal =
        ∫ s in Set.Ioi (0 : ℝ), Real.exp (-(α * s)) * φLim s.toNNReal := by
    intro α hα2
    have hα : 0 < α := by linarith
    have h1α : 1 - α ≠ 0 := by linarith
    have hlim_rhs : Tendsto
        (fun k ↦ (Sn (nSeq (σ k))).resolvent α hα (un (nSeq (σ k))) (xSeq (σ k)))
        atTop (𝓝 (S.resolvent α hα u y₀)) := by
      have hEq_k : ∀ k, (Sn (nSeq (σ k))).resolvent α hα (un (nSeq (σ k))) (xSeq (σ k)) =
          (1 - α)⁻¹ * ((Sn (nSeq (σ k))).resolvent α hα
            (f.comp ⟨ιn (nSeq (σ k)), hιn (nSeq (σ k))⟩) (xSeq (σ k)) -
            (Sn (nSeq (σ k))).resolvent 1 one_pos
              (f.comp ⟨ιn (nSeq (σ k)), hιn (nSeq (σ k))⟩) (xSeq (σ k))) := by
        intro k
        have hsub := (Sn (nSeq (σ k))).resolvent_sub_resolvent_apply α 1 hα one_pos
          (f.comp ⟨ιn (nSeq (σ k)), hιn (nSeq (σ k))⟩)
        have hpt := ContinuousMap.congr_fun hsub (xSeq (σ k))
        simp only [ContinuousMap.sub_apply, ContinuousMap.smul_apply, smul_eq_mul] at hpt
        change _ = (1 - α)⁻¹ * _
        rw [hpt, inv_mul_cancel_left₀ h1α]
      have hEq_lim : S.resolvent α hα u y₀ =
          (1 - α)⁻¹ * (S.resolvent α hα (f.comp ⟨ι, hι⟩) y₀ -
            S.resolvent 1 one_pos (f.comp ⟨ι, hι⟩) y₀) := by
        have hsub := S.resolvent_sub_resolvent_apply α 1 hα one_pos (f.comp ⟨ι, hι⟩)
        have hpt := ContinuousMap.congr_fun hsub y₀
        simp only [ContinuousMap.sub_apply, ContinuousMap.smul_apply, smul_eq_mul] at hpt
        rw [hpt, inv_mul_cancel_left₀ h1α]
      simp_rw [hEq_k, hEq_lim]
      exact ((hres_tendsto α hα).sub (hres_tendsto 1 one_pos)).const_mul (1 - α)⁻¹
    have hlim_int : Tendsto
        (fun k ↦ ∫ s in Set.Ioi (0 : ℝ), Real.exp (-(α * s)) * φ (σ₂ k) s.toNNReal)
        atTop (𝓝 (∫ s in Set.Ioi (0 : ℝ), Real.exp (-(α * s)) * ψ s.toNNReal)) := by
      refine MeasureTheory.tendsto_integral_of_dominated_convergence
        (bound := fun s : ℝ ↦ Real.exp (-α * s) * ‖f‖) ?_ ?_ ?_ ?_
      · intro k
        have hcont : Continuous (fun s : ℝ ↦ Real.exp (-(α * s)) * φ (σ₂ k) s.toNNReal) := by
          have h1 : Continuous (fun s : ℝ ↦ Real.exp (-(α * s))) := by fun_prop
          have h2 : Continuous (fun s : ℝ ↦ φ (σ₂ k) s.toNNReal) := by
            have heval : Continuous (fun g : C(Kn (nSeq (σ k)), ℝ) ↦ g (xSeq (σ k))) := by
              rw [Metric.continuous_iff]
              intro g₁ η hη
              exact ⟨η, hη, fun g₂ hg ↦ by
                rw [Real.dist_eq]
                have hle : |g₂ (xSeq (σ k)) - g₁ (xSeq (σ k))| ≤ ‖g₂ - g₁‖ := by
                  simpa [Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm (g₂ - g₁) _
                exact hle.trans_lt (by simpa [dist_eq_norm] using hg)⟩
            have hreal : Continuous (fun s : ℝ ↦
                ((Sn (nSeq (σ k))).toStronglyContinuousSemigroup.realOperator s
                  (un (nSeq (σ k)))) (xSeq (σ k))) :=
              heval.comp
                ((Sn (nSeq (σ k))).toStronglyContinuousSemigroup.continuous_realOperator_apply
                  (un (nSeq (σ k))))
            refine (hreal.comp
                (NNReal.continuous_coe.comp continuous_real_toNNReal)).congr fun s ↦ ?_
            simp only [Function.comp_apply,
              (Sn (nSeq (σ k))).toStronglyContinuousSemigroup.realOperator_def,
              (Sn (nSeq (σ k))).toStronglyContinuousSemigroup_apply, Real.toNNReal_coe]
            rfl
          exact h1.mul h2
        exact hcont.aestronglyMeasurable
      · exact (integrableOn_exp_mul_Ioi (by linarith : -α < 0) 0).mul_const ‖f‖
      · intro k
        refine Eventually.of_forall fun s ↦ ?_
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), neg_mul]
        exact mul_le_mul_of_nonneg_left (hφ_bound (σ₂ k) s.toNNReal) (Real.exp_nonneg _)
      · exact Eventually.of_forall fun s ↦ (hψ_lim s.toNNReal).const_mul _
    have hEq_int_k : ∀ k,
        (Sn (nSeq (σ k))).resolvent α hα (un (nSeq (σ k))) (xSeq (σ k)) =
          ∫ s in Set.Ioi (0 : ℝ), Real.exp (-(α * s)) * φ (σ₂ k) s.toNNReal := by
      intro k
      rw [compactFeller_resolvent_eval_eq (Sn (nSeq (σ k))) α hα (un (nSeq (σ k))) (xSeq (σ k))]
      refine setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_
      rw [(Sn (nSeq (σ k))).toStronglyContinuousSemigroup.realOperator_def,
        (Sn (nSeq (σ k))).toStronglyContinuousSemigroup_apply]
      rfl
    have hEq_int_lim : S.resolvent α hα u y₀ =
        ∫ s in Set.Ioi (0 : ℝ), Real.exp (-(α * s)) * φLim s.toNNReal := by
      rw [compactFeller_resolvent_eval_eq S α hα u y₀]
      refine setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_
      rw [S.toStronglyContinuousSemigroup.realOperator_def, S.toStronglyContinuousSemigroup_apply]
    simp_rw [hEq_int_k] at hlim_rhs
    rw [hEq_int_lim] at hlim_rhs
    exact tendsto_nhds_unique hlim_int hlim_rhs
  have hψ_cont : Continuous ψ := by
    rw [Metric.continuous_iff]
    intro t η hη
    refine ⟨η / (2 * ‖f‖ + 1), by positivity, fun s hs ↦ ?_⟩
    rw [Real.dist_eq]
    have h1 := hψ_lip s t
    have h2 : |(s : ℝ) - (t : ℝ)| < η / (2 * ‖f‖ + 1) := by simpa [NNReal.dist_eq] using hs
    have hpos : 0 < 2 * ‖f‖ + 1 := by positivity
    have hmul : 2 * ‖f‖ * (η / (2 * ‖f‖ + 1)) < η := by
      rw [mul_div_assoc', div_lt_iff₀ hpos]
      nlinarith [norm_nonneg f]
    exact h1.trans_lt ((mul_le_mul_of_nonneg_left h2.le (by positivity)).trans_lt hmul)
  have hφLim_cont : Continuous φLim := by
    have heval : Continuous (fun g : C(K, ℝ) ↦ g y₀) := by
      rw [Metric.continuous_iff]
      intro g₁ η hη
      exact ⟨η, hη, fun g₂ hg ↦ by
        rw [Real.dist_eq]
        have hle : |g₂ y₀ - g₁ y₀| ≤ ‖g₂ - g₁‖ := by
          simpa [Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm (g₂ - g₁) y₀
        exact hle.trans_lt (by simpa [dist_eq_norm] using hg)⟩
    exact heval.comp hcont_S_u
  have hψ_eq_Ioi : Set.EqOn (fun s : ℝ ↦ ψ s.toNNReal) (fun s : ℝ ↦ φLim s.toNNReal)
      (Set.Ioi (0 : ℝ)) := by
    refine eq_of_laplace_eq_of_continuousOn (s₀ := 2)
      (hψ_cont.comp continuous_real_toNNReal).continuousOn
      (hφLim_cont.comp continuous_real_toNNReal).continuousOn ?_ ?_ hlap_eq
    · refine ((integrableOn_exp_mul_Ioi (by norm_num : -(2 : ℝ) < 0) 0).mul_const ‖f‖).mono'
        ((Continuous.mul (by fun_prop)
          (hψ_cont.comp continuous_real_toNNReal)).aestronglyMeasurable)
        (Eventually.of_forall fun s ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), neg_mul]
      exact mul_le_mul_of_nonneg_left (hψ_bound s.toNNReal) (Real.exp_nonneg _)
    · refine ((integrableOn_exp_mul_Ioi (by norm_num : -(2 : ℝ) < 0) 0).mul_const ‖u‖).mono'
        ((Continuous.mul (by fun_prop)
          (hφLim_cont.comp continuous_real_toNNReal)).aestronglyMeasurable)
        (Eventually.of_forall fun s ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), neg_mul]
      have hle : |φLim s.toNNReal| ≤ ‖u‖ := by
        have h1 : |φLim s.toNNReal| ≤ ‖S s.toNNReal u‖ := by
          simpa [φLim, Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm (S s.toNNReal u) y₀
        have h2 := ContinuousLinearMap.le_opNorm (S s.toNNReal) u
        have h3 : ‖S s.toNNReal‖ ≤ 1 := S.contracting s.toNNReal
        exact h1.trans (h2.trans (by nlinarith [norm_nonneg u]))
      exact mul_le_mul_of_nonneg_left hle (Real.exp_nonneg _)
  have hψ_eq : ∀ s : ℝ≥0, ψ s = φLim s := by
    intro s
    rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ s) with rfl | hs
    · have hseq : Tendsto (fun m : ℕ ↦ ((1 : ℝ≥0) / ((m : ℝ≥0) + 1))) atTop (𝓝 (0 : ℝ≥0)) := by
        rw [← NNReal.tendsto_coe]
        simpa using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
      have h1 := hψ_cont.continuousAt.tendsto.comp hseq
      have h2 := hφLim_cont.continuousAt.tendsto.comp hseq
      have heq : ∀ m : ℕ, ψ ((1 : ℝ≥0) / ((m : ℝ≥0) + 1)) = φLim ((1 : ℝ≥0) / ((m : ℝ≥0) + 1)) := by
        intro m
        let q : ℝ≥0 := (1 : ℝ≥0) / ((m : ℝ≥0) + 1)
        have hpos : (0 : ℝ) < (q : ℝ) := by positivity
        have h := hψ_eq_Ioi hpos
        simpa only [Real.toNNReal_coe] using h
      exact tendsto_nhds_unique h1 (h2.congr fun m ↦ (heq m).symm)
    · have hpos : (0 : ℝ) < (s : ℝ) := hs
      simpa [Real.toNNReal_coe] using hψ_eq_Ioi hpos
  have hlim_left : Tendsto (fun k ↦ φ (σ₂ k) (tSeq (σ k))) atTop (𝓝 (φLim t₀)) := by
    rw [← hψ_eq t₀, Metric.tendsto_atTop]
    intro η hη
    have ht2 : Tendsto (fun k ↦ tSeq (σ k)) atTop (𝓝 t₀) :=
      ht_lim.comp hσ₂_mono.tendsto_atTop
    have h1 : ∀ᶠ k in atTop, |(tSeq (σ k) : ℝ) - (t₀ : ℝ)| < η / (2 * (2 * ‖f‖ + 1)) := by
      have hcoe := (NNReal.continuous_coe.continuousAt.tendsto.comp ht2)
      rw [Metric.tendsto_atTop] at hcoe
      obtain ⟨N, hN⟩ := hcoe (η / (2 * (2 * ‖f‖ + 1))) (by positivity)
      exact eventually_atTop.mpr ⟨N, fun k hk ↦ by simpa [Real.dist_eq] using hN k hk⟩
    have h2 : ∀ᶠ k in atTop, |φ (σ₂ k) t₀ - ψ t₀| < η / 2 := by
      have h := hψ_lim t₀
      rw [Metric.tendsto_atTop] at h
      obtain ⟨N, hN⟩ := h (η / 2) (by positivity)
      exact eventually_atTop.mpr ⟨N, fun k hk ↦ by simpa [Real.dist_eq] using hN k hk⟩
    obtain ⟨N, hN⟩ := eventually_atTop.mp (h1.and h2)
    refine ⟨N, fun k hk ↦ ?_⟩
    rw [Real.dist_eq]
    have hlip_k := hφ_lip (σ₂ k) (tSeq (σ k)) t₀
    have hpos : 0 < 2 * ‖f‖ + 1 := by positivity
    have hmul : 2 * ‖f‖ * (η / (2 * (2 * ‖f‖ + 1))) < η / 2 := by
      rw [mul_div_assoc', div_lt_div_iff₀ (by positivity) (by positivity)]
      nlinarith [norm_nonneg f]
    have htri : |φ (σ₂ k) (tSeq (σ k)) - ψ t₀| ≤
        |φ (σ₂ k) (tSeq (σ k)) - φ (σ₂ k) t₀| + |φ (σ₂ k) t₀ - ψ t₀| := by
      simpa [sub_add_sub_cancel] using
        abs_add_le (φ (σ₂ k) (tSeq (σ k)) - φ (σ₂ k) t₀) (φ (σ₂ k) t₀ - ψ t₀)
    have hfirst : |φ (σ₂ k) (tSeq (σ k)) - φ (σ₂ k) t₀| < η / 2 :=
      hlip_k.trans_lt ((mul_le_mul_of_nonneg_left (hN k hk).1.le (by positivity)).trans_lt hmul)
    linarith [(hN k hk).2]
  have hlim_right : Tendsto (fun k ↦ S (tSeq (σ k)) u (ySeq (σ k))) atTop (𝓝 (φLim t₀)) := by
    have ht2 : Tendsto (fun k ↦ tSeq (σ k)) atTop (𝓝 t₀) :=
      ht_lim.comp hσ₂_mono.tendsto_atTop
    have hy2 : Tendsto (fun k ↦ ySeq (σ k)) atTop (𝓝 y₀) :=
      hy_lim.comp hσ₂_mono.tendsto_atTop
    rw [Metric.tendsto_atTop]
    intro η hη
    have h1 : ∀ᶠ k in atTop, ‖S (tSeq (σ k)) u - S t₀ u‖ < η / 2 := by
      have h := hcont_S_u.continuousAt.tendsto.comp ht2
      rw [Metric.tendsto_atTop] at h
      obtain ⟨N, hN⟩ := h (η / 2) (by positivity)
      exact eventually_atTop.mpr ⟨N, fun k hk ↦ by simpa [dist_eq_norm] using hN k hk⟩
    have h2 : ∀ᶠ k in atTop, |S t₀ u (ySeq (σ k)) - S t₀ u y₀| < η / 2 := by
      have h := (S t₀ u).continuous.continuousAt.tendsto.comp hy2
      rw [Metric.tendsto_atTop] at h
      obtain ⟨N, hN⟩ := h (η / 2) (by positivity)
      exact eventually_atTop.mpr ⟨N, fun k hk ↦ by simpa [Real.dist_eq] using hN k hk⟩
    obtain ⟨N, hN⟩ := eventually_atTop.mp (h1.and h2)
    refine ⟨N, fun k hk ↦ ?_⟩
    rw [Real.dist_eq]
    have hpt : |S (tSeq (σ k)) u (ySeq (σ k)) - S t₀ u (ySeq (σ k))| ≤
        ‖S (tSeq (σ k)) u - S t₀ u‖ := by
      simpa [Real.norm_eq_abs] using
        ContinuousMap.norm_coe_le_norm (S (tSeq (σ k)) u - S t₀ u) (ySeq (σ k))
    have htri : |S (tSeq (σ k)) u (ySeq (σ k)) - φLim t₀| ≤
        |S (tSeq (σ k)) u (ySeq (σ k)) - S t₀ u (ySeq (σ k))| +
          |S t₀ u (ySeq (σ k)) - S t₀ u y₀| := by
      simpa [φLim, sub_add_sub_cancel] using
        abs_add_le (S (tSeq (σ k)) u (ySeq (σ k)) - S t₀ u (ySeq (σ k)))
          (S t₀ u (ySeq (σ k)) - S t₀ u y₀)
    linarith [(hN k hk).1, (hN k hk).2]
  have hdiff : Tendsto (fun k ↦ |φ (σ₂ k) (tSeq (σ k)) - S (tSeq (σ k)) u (ySeq (σ k))|)
      atTop (𝓝 0) := by
    simpa [sub_self] using (hlim_left.sub hlim_right).abs
  have hge : ε ≤ 0 := ge_of_tendsto hdiff (Eventually.of_forall fun k ↦ hbad (σ k))
  linarith

end Helpers

/-! ### Main Trotter–Kato convergence theorem -/

/-- **Trotter–Kato uniform ambient semigroup convergence**: if contraction semigroups `Sn n` on
`C(Kn n, ℝ)` over compact metric spaces `Kn n` embedded continuously into a compact metric space
`Z` satisfy Hausdorff proximity to a compactly embedded limit space `K ↪ Z` and uniform ambient
resolvent convergence to a contraction semigroup `S` on `C(K, ℝ)`, then `Sn n t` converges
uniformly in the ambient metric to `S t` on every compact time interval `[0, T]`. -/
theorem feller_semigroup_tendsto_of_resolvent
    {Kn : ℕ → Type u₁} [∀ n, MetricSpace (Kn n)] [∀ n, CompactSpace (Kn n)]
    {K : Type u₂} [MetricSpace K] [CompactSpace K]
    {Z : Type u₃} [MetricSpace Z] [CompactSpace Z]
    {ιn : ∀ n, Kn n → Z} (hιn : ∀ n, Continuous (ιn n))
    {ι : K → Z} (hι : Continuous ι) (hι_inj : Function.Injective ι)
    (Sn : ∀ n, TauCeti.Semigroups.ContractionSemigroup C(Kn n, ℝ))
    (S : TauCeti.Semigroups.ContractionSemigroup C(K, ℝ))
    (hprox : ∀ ε > 0, ∀ᶠ n in atTop, ∀ x : Kn n, ∃ y : K, dist (ιn n x) (ι y) < ε)
    (hres_conv : ∀ (α : ℝ) (hα : 0 < α) (g : C(Z, ℝ)) (ε : ℝ), 0 < ε →
      ∃ δ > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ (x : Kn n) (y : K),
        dist (ιn n x) (ι y) < δ →
          |(Sn n).resolvent α hα (g.comp ⟨ιn n, hιn n⟩) x -
            S.resolvent α hα (g.comp ⟨ι, hι⟩) y| < ε) :
    ∀ (g : C(Z, ℝ)) (T : ℝ≥0) (ε : ℝ), 0 < ε →
      ∃ δ > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ t ≤ T, ∀ (x : Kn n) (y : K),
        dist (ιn n x) (ι y) < δ →
          |Sn n t (g.comp ⟨ιn n, hιn n⟩) x - S t (g.comp ⟨ι, hι⟩) y| < ε := by
  intro g T ε hε
  obtain ⟨u₀, hu₀_close, hu₀_dom⟩ :=
    Metric.dense_iff.mp S.toStronglyContinuousSemigroup.dense_domain
      (g.comp ⟨ι, hι⟩) (ε / 6) (by positivity)
  rw [Metric.mem_ball, dist_eq_norm] at hu₀_close
  let f₀ : C(K, ℝ) := (1 : ℝ) • u₀ - S.toStronglyContinuousSemigroup.generator
    ⟨u₀, by rw [S.toStronglyContinuousSemigroup.generator_domain]; exact hu₀_dom⟩
  have hu₀_eq : S.resolvent 1 one_pos f₀ = u₀ :=
    S.resolventLeftInv 1 one_pos ⟨u₀, hu₀_dom⟩
  obtain ⟨f, hf_comp⟩ := exists_continuousMap_comp_eq hι hι_inj f₀
  have hu_close : ‖S.resolvent 1 one_pos (f.comp ⟨ι, hι⟩) - g.comp ⟨ι, hι⟩‖ < ε / 6 := by
    rw [hf_comp, hu₀_eq]
    exact hu₀_close
  obtain ⟨δ₁, hδ₁, N₁, hN₁⟩ := hres_conv 1 one_pos f (ε / 12) (by positivity)
  have hg_uc : UniformContinuous g := CompactSpace.uniformContinuous_of_continuous g.continuous
  obtain ⟨δ₂, hδ₂, hδ₂_uc⟩ := Metric.uniformContinuous_iff.mp hg_uc (ε / 12) (by positivity)
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp (hprox (min δ₁ δ₂) (lt_min hδ₁ hδ₂))
  have hun_close : ∀ n ≥ max N₁ N₂,
      ‖(Sn n).resolvent 1 one_pos (f.comp ⟨ιn n, hιn n⟩) - g.comp ⟨ιn n, hιn n⟩‖ ≤ ε / 3 := by
    intro n hn
    refine (ContinuousMap.norm_le _ (by positivity)).mpr fun x ↦ ?_
    obtain ⟨y, hy⟩ := hN₂ n (le_of_max_le_right hn) x
    have h1 := hN₁ n (le_of_max_le_left hn) x y (lt_of_lt_of_le hy (min_le_left _ _))
    have h2 : |S.resolvent 1 one_pos (f.comp ⟨ι, hι⟩) y - g (ι y)| < ε / 6 := by
      have hpt : |S.resolvent 1 one_pos (f.comp ⟨ι, hι⟩) y - g (ι y)| ≤
          ‖S.resolvent 1 one_pos (f.comp ⟨ι, hι⟩) - g.comp ⟨ι, hι⟩‖ := by
        simpa [Real.norm_eq_abs] using
          ContinuousMap.norm_coe_le_norm
            (S.resolvent 1 one_pos (f.comp ⟨ι, hι⟩) - g.comp ⟨ι, hι⟩) y
      exact hpt.trans_lt hu_close
    have h3 : |g (ιn n x) - g (ι y)| < ε / 12 := by
      simpa [Real.dist_eq] using hδ₂_uc (lt_of_lt_of_le hy (min_le_right _ _))
    rw [ContinuousMap.sub_apply, ContinuousMap.comp_apply, ContinuousMap.coe_mk, Real.norm_eq_abs]
    have htri : |(Sn n).resolvent 1 one_pos (f.comp ⟨ιn n, hιn n⟩) x - g (ιn n x)| ≤
        |(Sn n).resolvent 1 one_pos (f.comp ⟨ιn n, hιn n⟩) x -
            S.resolvent 1 one_pos (f.comp ⟨ι, hι⟩) y| +
          |S.resolvent 1 one_pos (f.comp ⟨ι, hι⟩) y - g (ι y)| +
          |g (ιn n x) - g (ι y)| := by
      calc |(Sn n).resolvent 1 one_pos (f.comp ⟨ιn n, hιn n⟩) x - g (ιn n x)|
          = |((Sn n).resolvent 1 one_pos (f.comp ⟨ιn n, hιn n⟩) x -
              S.resolvent 1 one_pos (f.comp ⟨ι, hι⟩) y) +
            (S.resolvent 1 one_pos (f.comp ⟨ι, hι⟩) y - g (ι y)) +
            (g (ι y) - g (ιn n x))| := by ring_nf
        _ ≤ |((Sn n).resolvent 1 one_pos (f.comp ⟨ιn n, hιn n⟩) x -
              S.resolvent 1 one_pos (f.comp ⟨ι, hι⟩) y) +
            (S.resolvent 1 one_pos (f.comp ⟨ι, hι⟩) y - g (ι y))| +
            |g (ι y) - g (ιn n x)| := abs_add_le _ _
        _ ≤ _ := by
          rw [abs_sub_comm (g (ι y))]
          gcongr
          exact abs_add_le _ _
    change |(Sn n).resolvent 1 one_pos (f.comp ⟨ιn n, hιn n⟩) x - g (ιn n x)| ≤ ε / 3
    linarith
  obtain ⟨δ, hδ, N₃, hN₃⟩ :=
    feller_semigroup_tendsto_resolvent_one hιn hι Sn S hres_conv f T (ε / 3) (by positivity)
  refine ⟨δ, hδ, max (max N₁ N₂) N₃, fun n hn t ht x y hxy ↦ ?_⟩
  have h1 : |Sn n t (g.comp ⟨ιn n, hιn n⟩) x -
      Sn n t ((Sn n).resolvent 1 one_pos (f.comp ⟨ιn n, hιn n⟩)) x| ≤ ε / 3 := by
    have hpt : |Sn n t (g.comp ⟨ιn n, hιn n⟩) x -
        Sn n t ((Sn n).resolvent 1 one_pos (f.comp ⟨ιn n, hιn n⟩)) x| ≤
        ‖Sn n t (g.comp ⟨ιn n, hιn n⟩ -
          (Sn n).resolvent 1 one_pos (f.comp ⟨ιn n, hιn n⟩))‖ := by
      simpa [map_sub, Real.norm_eq_abs] using
        ContinuousMap.norm_coe_le_norm
          (Sn n t (g.comp ⟨ιn n, hιn n⟩ -
            (Sn n).resolvent 1 one_pos (f.comp ⟨ιn n, hιn n⟩))) x
    have hle := ContinuousLinearMap.le_opNorm (Sn n t)
      (g.comp ⟨ιn n, hιn n⟩ - (Sn n).resolvent 1 one_pos (f.comp ⟨ιn n, hιn n⟩))
    have hc : ‖Sn n t‖ ≤ 1 := (Sn n).contracting t
    have hcl := hun_close n (le_of_max_le_left hn)
    rw [norm_sub_rev] at hcl
    have hnn := norm_nonneg
      (g.comp ⟨ιn n, hιn n⟩ - (Sn n).resolvent 1 one_pos (f.comp ⟨ιn n, hιn n⟩))
    exact hpt.trans (hle.trans (by nlinarith))
  have h2 := hN₃ n (le_of_max_le_right hn) t ht x y hxy
  have h3 : |S t (S.resolvent 1 one_pos (f.comp ⟨ι, hι⟩)) y - S t (g.comp ⟨ι, hι⟩) y| < ε / 6 := by
    have hpt : |S t (S.resolvent 1 one_pos (f.comp ⟨ι, hι⟩)) y - S t (g.comp ⟨ι, hι⟩) y| ≤
        ‖S t (S.resolvent 1 one_pos (f.comp ⟨ι, hι⟩) - g.comp ⟨ι, hι⟩)‖ := by
      simpa [map_sub, Real.norm_eq_abs] using
        ContinuousMap.norm_coe_le_norm
          (S t (S.resolvent 1 one_pos (f.comp ⟨ι, hι⟩) - g.comp ⟨ι, hι⟩)) y
    have hle := ContinuousLinearMap.le_opNorm (S t)
      (S.resolvent 1 one_pos (f.comp ⟨ι, hι⟩) - g.comp ⟨ι, hι⟩)
    have hc : ‖S t‖ ≤ 1 := S.contracting t
    have hnn := norm_nonneg (S.resolvent 1 one_pos (f.comp ⟨ι, hι⟩) - g.comp ⟨ι, hι⟩)
    exact hpt.trans_lt (hle.trans_lt (by nlinarith))
  have htri : |Sn n t (g.comp ⟨ιn n, hιn n⟩) x - S t (g.comp ⟨ι, hι⟩) y| ≤
      |Sn n t (g.comp ⟨ιn n, hιn n⟩) x -
          Sn n t ((Sn n).resolvent 1 one_pos (f.comp ⟨ιn n, hιn n⟩)) x| +
        |Sn n t ((Sn n).resolvent 1 one_pos (f.comp ⟨ιn n, hιn n⟩)) x -
          S t (S.resolvent 1 one_pos (f.comp ⟨ι, hι⟩)) y| +
        |S t (S.resolvent 1 one_pos (f.comp ⟨ι, hι⟩)) y - S t (g.comp ⟨ι, hι⟩) y| := by
    calc |Sn n t (g.comp ⟨ιn n, hιn n⟩) x - S t (g.comp ⟨ι, hι⟩) y|
        = |(Sn n t (g.comp ⟨ιn n, hιn n⟩) x -
            Sn n t ((Sn n).resolvent 1 one_pos (f.comp ⟨ιn n, hιn n⟩)) x) +
          (Sn n t ((Sn n).resolvent 1 one_pos (f.comp ⟨ιn n, hιn n⟩)) x -
            S t (S.resolvent 1 one_pos (f.comp ⟨ι, hι⟩)) y) +
          (S t (S.resolvent 1 one_pos (f.comp ⟨ι, hι⟩)) y - S t (g.comp ⟨ι, hι⟩) y)| := by ring_nf
      _ ≤ |(Sn n t (g.comp ⟨ιn n, hιn n⟩) x -
            Sn n t ((Sn n).resolvent 1 one_pos (f.comp ⟨ιn n, hιn n⟩)) x) +
          (Sn n t ((Sn n).resolvent 1 one_pos (f.comp ⟨ιn n, hιn n⟩)) x -
            S t (S.resolvent 1 one_pos (f.comp ⟨ι, hι⟩)) y)| +
          |S t (S.resolvent 1 one_pos (f.comp ⟨ι, hι⟩)) y - S t (g.comp ⟨ι, hι⟩) y| :=
        abs_add_le _ _
      _ ≤ _ := by gcongr; exact abs_add_le _ _
  linarith

/-! ### Non-degenerate witness -/

private noncomputable def dampedIdentitySemigroup
    (K : Type*) [MetricSpace K] [CompactSpace K] (c : ℝ) (hc : 0 ≤ c) :
    TauCeti.Semigroups.ContractionSemigroup C(K, ℝ) where
  toFun t := Real.exp (-c * (t : ℝ)) • ContinuousLinearMap.id ℝ C(K, ℝ)
  map_zero' := by simp
  map_add' t s := by
    ext g x
    simp only [ContinuousLinearMap.comp_apply, FunLike.coe_smul, Pi.smul_apply,
      ContinuousLinearMap.id_apply, ContinuousMap.smul_apply, smul_eq_mul, NNReal.coe_add]
    rw [show -c * ((t : ℝ) + (s : ℝ)) = -c * (t : ℝ) + -c * (s : ℝ) by ring, Real.exp_add]
    ring
  continuousAt_zero' g := by
    have h : Continuous (fun t : ℝ≥0 ↦ Real.exp (-c * (t : ℝ)) • g) :=
      (Real.continuous_exp.comp (continuous_const.mul NNReal.continuous_coe)).smul continuous_const
    simpa using h.continuousAt
  contracting t := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    have h1 : Real.exp (-c * (t : ℝ)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [NNReal.coe_nonneg t])
    exact (mul_le_mul_of_nonneg_left ContinuousLinearMap.norm_id_le (Real.exp_nonneg _)).trans
      (by linarith)

private lemma dampedIdentitySemigroup_resolvent_apply
    {K : Type*} [MetricSpace K] [CompactSpace K]
    (c : ℝ) (hc : 0 ≤ c) (α : ℝ) (hα : 0 < α) (g : C(K, ℝ)) (x : K) :
    (dampedIdentitySemigroup K c hc).resolvent α hα g x = (α + c)⁻¹ * g x := by
  rw [compactFeller_resolvent_eval_eq (dampedIdentitySemigroup K c hc) α hα g x]
  have hcongr : ∀ s ∈ Set.Ioi (0 : ℝ),
      Real.exp (-(α * s)) *
          ((dampedIdentitySemigroup K c hc).toStronglyContinuousSemigroup.realOperator s g) x =
        Real.exp (-(α + c) * s) * g x := by
    intro s hs
    rw [(dampedIdentitySemigroup K c hc).toStronglyContinuousSemigroup.realOperator_def,
      (dampedIdentitySemigroup K c hc).toStronglyContinuousSemigroup_apply]
    change Real.exp (-(α * s)) * (Real.exp (-c * (s.toNNReal : ℝ)) * g x) = _
    rw [Real.coe_toNNReal s (le_of_lt hs), ← mul_assoc, ← Real.exp_add]
    congr 2; ring
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_mul_const,
    integral_exp_mul_Ioi (by linarith : -(α + c) < 0) 0]
  have hne : α + c ≠ 0 := by linarith
  simp only [mul_zero, Real.exp_zero]
  field_simp [hne]

/-- Non-degenerate witness on the compact unit interval `[0, 1]`: damped contraction semigroups
`S_n(t) = e^{-t/(n+1)} I` satisfy `S_n ≠ I` for all `n` and converge uniformly on compact time
intervals to the identity semigroup via `feller_semigroup_tendsto_of_resolvent`. -/
private theorem feller_semigroup_tendsto_of_resolvent_unitInterval_witness :
    let K := Set.Icc (0 : ℝ) 1
    ∃ (Sn : ℕ → TauCeti.Semigroups.ContractionSemigroup C(K, ℝ))
      (S : TauCeti.Semigroups.ContractionSemigroup C(K, ℝ)),
      (∀ n, Sn n ≠ S) ∧
      ∀ (g : C(K, ℝ)) (T : ℝ≥0) (ε : ℝ), 0 < ε →
        ∃ δ > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ t ≤ T, ∀ (x y : K),
          dist x y < δ → |Sn n t g x - S t g y| < ε := by
  intro K
  let Sn : ℕ → TauCeti.Semigroups.ContractionSemigroup C(K, ℝ) :=
    fun n ↦ dampedIdentitySemigroup K (1 / ((n : ℝ) + 1)) (by positivity)
  let S : TauCeti.Semigroups.ContractionSemigroup C(K, ℝ) :=
    dampedIdentitySemigroup K 0 le_rfl
  refine ⟨Sn, S, fun n hEq ↦ ?_, ?_⟩
  · have h1 := ContinuousMap.congr_fun
      (congrArg (fun T : TauCeti.Semigroups.ContractionSemigroup C(K, ℝ) ↦ T 1 1) hEq)
      ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩
    change Real.exp (-(1 / ((n : ℝ) + 1)) * (1 : ℝ)) * 1 = Real.exp (-0 * (1 : ℝ)) * 1 at h1
    simp only [mul_one, neg_zero, Real.exp_zero, Real.exp_eq_one_iff] at h1
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    linarith
  · have hres : ∀ (α : ℝ) (hα : 0 < α) (g : C(K, ℝ)) (ε : ℝ), 0 < ε →
        ∃ δ > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ (x y : K),
          dist x y < δ →
            |(Sn n).resolvent α hα (g.comp ⟨id, continuous_id⟩) x -
              S.resolvent α hα (g.comp ⟨id, continuous_id⟩) y| < ε := by
      intro α hα g ε hε
      have huc := CompactSpace.uniformContinuous_of_continuous g.continuous
      obtain ⟨δ, hδ, hδ_uc⟩ := Metric.uniformContinuous_iff.mp huc (α * ε / 2) (by positivity)
      have hlim : Tendsto (fun n : ℕ ↦ ((α + 1 / ((n : ℝ) + 1))⁻¹ - α⁻¹)) atTop (𝓝 0) := by
        have h1 : Tendsto (fun n : ℕ ↦ α + 1 / ((n : ℝ) + 1)) atTop (𝓝 (α + 0)) :=
          tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat
        have h2 := (h1.inv₀ (by linarith)).sub (tendsto_const_nhds (x := α⁻¹))
        simpa [add_zero, sub_self] using h2
      have hlim_mul :
          Tendsto (fun n : ℕ ↦ |(α + 1 / ((n : ℝ) + 1))⁻¹ - α⁻¹| * ‖g‖) atTop (𝓝 0) := by
        simpa using hlim.abs.mul_const ‖g‖
      obtain ⟨N, hN⟩ :=
        eventually_atTop.mp (hlim_mul.eventually (gt_mem_nhds (by positivity : 0 < ε / 2)))
      refine ⟨δ, hδ, N, fun n hn x y hxy ↦ ?_⟩
      change |(Sn n).resolvent α hα g x - S.resolvent α hα g y| < ε
      rw [dampedIdentitySemigroup_resolvent_apply, dampedIdentitySemigroup_resolvent_apply,
        add_zero]
      have h1 : |((α + 1 / ((n : ℝ) + 1))⁻¹ - α⁻¹) * g x| < ε / 2 := by
        rw [abs_mul]
        have hg : |g x| ≤ ‖g‖ := by
          simpa [Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm g x
        exact (mul_le_mul_of_nonneg_left hg (abs_nonneg _)).trans_lt (hN n hn)
      have h2 : |α⁻¹ * (g x - g y)| < ε / 2 := by
        rw [abs_mul, abs_of_pos (inv_pos.mpr hα)]
        have hxy' : |g x - g y| < α * ε / 2 := by simpa [Real.dist_eq] using hδ_uc hxy
        calc α⁻¹ * |g x - g y| < α⁻¹ * (α * ε / 2) :=
              mul_lt_mul_of_pos_left hxy' (inv_pos.mpr hα)
          _ = ε / 2 := by field_simp
      have htri : |(α + 1 / ((n : ℝ) + 1))⁻¹ * g x - α⁻¹ * g y| ≤
          |((α + 1 / ((n : ℝ) + 1))⁻¹ - α⁻¹) * g x| + |α⁻¹ * (g x - g y)| := by
        simpa [sub_mul, mul_sub] using
          abs_add_le (((α + 1 / ((n : ℝ) + 1))⁻¹ - α⁻¹) * g x) (α⁻¹ * (g x - g y))
      linarith
    have hmain := feller_semigroup_tendsto_of_resolvent
      (Kn := fun _ ↦ K) (K := K) (Z := K)
      (ιn := fun _ ↦ id) (fun _ ↦ continuous_id)
      (ι := id) continuous_id Function.injective_id Sn S
      (fun ε hε ↦ Eventually.of_forall fun _ x ↦ ⟨x, by simpa using hε⟩) hres
    intro g T ε hε
    obtain ⟨δ, hδ, N, hN⟩ := hmain g T ε hε
    have hcomp : g.comp ⟨id, continuous_id⟩ = g := by ext; rfl
    exact ⟨δ, hδ, N, fun n hn t ht x y hxy ↦ by simpa [hcomp] using hN n hn t ht x y hxy⟩

end PaperLib.ProbabilityTheory
