module

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Analysis.Complex.UnitDisc.Basic
public import Mathlib.Analysis.SpecialFunctions.Artanh
public import Mathlib.Topology.CompactOpen
public import Mathlib.Topology.UniformSpace.LocallyUniformConvergence
public import TauCeti.Analysis.Complex.Conformal.Hyperbolic.Distance
public import TauCeti.Analysis.Complex.Conformal.Poincare.MetricSpace
public import TauCeti.Analysis.Complex.Conformal.PseudoHyperbolic
public import TauCeti.Analysis.Normed.Group.LocallyBounded
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.LocallyUniformLimit
import TauCeti.Analysis.Analytic.ZeroCount
import TauCeti.Analysis.Complex.Conformal.Hurwitz
import TauCeti.Analysis.Complex.Conformal.Hyperbolic.Triangle
import TauCeti.Analysis.Complex.Conformal.Montel.Basic
import TauCeti.Analysis.Complex.Conformal.Montel.Precompact
import TauCeti.Analysis.Complex.Conformal.Poincare.Isometry.Classification
import TauCeti.Analysis.Complex.Conformal.Rouche
import TauCeti.Analysis.Complex.Conformal.SchwarzPick.Basic
import TauCeti.Analysis.Complex.Conformal.SchwarzPick.Derivative
import TauCeti.Analysis.Complex.Conformal.SchwarzPick.Isometry
import TauCeti.Analysis.Complex.Conformal.SchwarzPick.Rigidity
import TauCeti.Analysis.Complex.Conformal.UnitDisc.Automorphism.Basic
import TauCeti.Analysis.Complex.Conformal.UnitDisc.Automorphism.Classification
import TauCeti.Analysis.Complex.Conformal.Vitali

/-!
# Normal Families of Holomorphic Maps: Montel, Vitali–Porter, Hurwitz, and Schwarz–Pick

This module establishes a unified API for the four classical pillars of normal families and
hyperbolic contraction in one-variable complex analysis, proved under standard Lean axioms:

1. **Holomorphic normal families and Weierstrass derivative convergence**:
   `IsHolomorphicNormalFamily` defines sequential precompactness in the topology of locally
   uniform convergence on a domain `Ω ⊆ ℂ` for holomorphic maps into a complex normed space `E`,
   together with locally uniform convergence of all iterated complex derivatives
   (`tendstoLocallyUniformlyOn_iteratedDeriv`).
2. **Montel's compactness criterion**:
   `montel_locallyBounded_iff_normal` characterizes holomorphic normal families into a proper
   complex normed space `E` on an open set `Ω ⊆ ℂ` by local boundedness
   (`TauCeti.IsLocallyBoundedOn`), and `isCompact_closure_range_iff_isHolomorphicNormalFamily`
   identifies normality with precompactness in the compact-open topology on `C(Ω, E)`.
3. **Vitali–Porter convergence and uniqueness**:
   `vitaliPorter_uniqueness_convergence` and `vitaliPorter_of_tendsto` deduce full locally
   uniform convergence of a locally bounded holomorphic sequence—and of all its iterated
   derivatives—from pointwise convergence on a subset `A ⊆ Ω` with an accumulation point in a
   preconnected open domain `Ω`, together with uniqueness of the holomorphic limit.
4. **Hurwitz's nonvanishing, zero-persistence, and univalence theorems**:
   `hurwitz_nonvanishing_and_zeroPersistence` combines the classical nonvanishing dichotomy with
   exact Rouché zero-multiplicity persistence on closed discs inside `Ω`, and
   `hurwitz_univalent_dichotomy` gives the injectivity dichotomy for locally uniform limits of
   univalent maps.
5. **Curvature `-1` Poincaré metric and Schwarz–Pick contraction/rigidity**:
   `poincareDistance z w := 2 * TauCeti.hyperbolicDist z w` equips the open unit disc with the
   exact constant-curvature `-1` Poincaré distance `2 artanh |(z - w)/(1 - conj w * z)|`.
   `schwarzPick_poincareDistance_contraction` unites global distance contraction, the
   infinitesimal derivative inequality, and two-point rigidity;
   `holomorphic_poincareDistance_isometry_iff_automorphism` and
   `poincareDistance_isometry_iff_automorphism_or_conj` characterize holomorphic and general
   Poincaré isometries of the unit disc.
-/

open Filter Metric Set Topology

namespace ComplexAnalysis.NormalFamilies

public section

/-! ## Holomorphic Normal Families and Iterated Derivatives -/

/-- A family `F : ι → ℂ → E` is a **holomorphic normal family** on `Ω ⊆ ℂ` if every member is
holomorphic on `Ω` and every sequence `n ↦ F (u n)` extracted from `F` admits a subsequence
converging locally uniformly on `Ω` to a holomorphic map `g : ℂ → E`. -/
def IsHolomorphicNormalFamily {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (F : ι → ℂ → E) (Ω : Set ℂ) : Prop :=
  (∀ i, DifferentiableOn ℂ (F i) Ω) ∧
    ∀ u : ℕ → ι, ∃ (φ : ℕ → ℕ) (g : ℂ → E),
      StrictMono φ ∧ DifferentiableOn ℂ g Ω ∧
        TendstoLocallyUniformlyOn (fun n ↦ F (u (φ n))) g atTop Ω

/-- Definitional unfolding of `IsHolomorphicNormalFamily` for explicit arguments. -/
theorem isHolomorphicNormalFamily_def {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (F : ι → ℂ → E) (Ω : Set ℂ) :
    IsHolomorphicNormalFamily F Ω ↔
      (∀ i, DifferentiableOn ℂ (F i) Ω) ∧
        ∀ u : ℕ → ι, ∃ (φ : ℕ → ℕ) (g : ℂ → E),
          StrictMono φ ∧ DifferentiableOn ℂ g Ω ∧
            TendstoLocallyUniformlyOn (fun n ↦ F (u (φ n))) g atTop Ω :=
  Iff.rfl

/-- Characterization of `IsHolomorphicNormalFamily` in terms of holomorphy and sequential
locally uniform precompactness. -/
theorem isHolomorphicNormalFamily_iff {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {F : ι → ℂ → E} {Ω : Set ℂ} :
    IsHolomorphicNormalFamily F Ω ↔
      (∀ i, DifferentiableOn ℂ (F i) Ω) ∧
        ∀ u : ℕ → ι, ∃ (φ : ℕ → ℕ) (g : ℂ → E),
          StrictMono φ ∧ DifferentiableOn ℂ g Ω ∧
            TendstoLocallyUniformlyOn (fun n ↦ F (u (φ n))) g atTop Ω :=
  Iff.rfl

/-- Every member of a holomorphic normal family on `Ω` is holomorphic on `Ω`. -/
theorem IsHolomorphicNormalFamily.differentiableOn {ι E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {F : ι → ℂ → E} {Ω : Set ℂ}
    (h : IsHolomorphicNormalFamily F Ω) (i : ι) :
    DifferentiableOn ℂ (F i) Ω :=
  h.1 i

/-- Restriction of a holomorphic normal family to a subset remains a holomorphic normal family. -/
theorem IsHolomorphicNormalFamily.mono {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {F : ι → ℂ → E} {Ω U : Set ℂ}
    (h : IsHolomorphicNormalFamily F Ω) (hU : U ⊆ Ω) :
    IsHolomorphicNormalFamily F U := by
  refine ⟨fun i ↦ (h.1 i).mono hU, fun u ↦ ?_⟩
  obtain ⟨φ, g, hφ, hg, hconv⟩ := h.2 u
  exact ⟨φ, g, hφ, hg.mono hU, hconv.mono hU⟩

/-- Reindexing a holomorphic normal family preserves normality. -/
theorem IsHolomorphicNormalFamily.comp {ι κ E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {F : ι → ℂ → E} {Ω : Set ℂ}
    (h : IsHolomorphicNormalFamily F Ω) (σ : κ → ι) :
    IsHolomorphicNormalFamily (fun k ↦ F (σ k)) Ω :=
  ⟨fun k ↦ h.1 (σ k), fun u ↦ h.2 (σ ∘ u)⟩

/-- Every holomorphic normal family on `Ω` is locally bounded on `Ω`. -/
theorem IsHolomorphicNormalFamily.isLocallyBoundedOn {ι E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {F : ι → ℂ → E} {Ω : Set ℂ}
    (h : IsHolomorphicNormalFamily F Ω) :
    TauCeti.IsLocallyBoundedOn F Ω := by
  rw [TauCeti.isLocallyBoundedOn_def]
  intro K hKΩ hK
  by_contra hnot
  push Not at hnot
  have hex : ∀ n : ℕ, ∃ p : ι × ℂ, p.2 ∈ K ∧ (n : ℝ) < ‖F p.1 p.2‖ := fun n ↦ by
    obtain ⟨i, z, hzK, hlt⟩ := hnot (n : ℝ)
    exact ⟨(i, z), hzK, hlt⟩
  choose p hpK hpnorm using hex
  obtain ⟨φ, g, hφ, hg, hconv⟩ := h.2 (fun n ↦ (p n).1)
  have hunif : TendstoUniformlyOn (fun n ↦ F (p (φ n)).1) g atTop K :=
    (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hK).mp (hconv.mono hKΩ)
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn (hg.continuousOn.mono hKΩ)
  have hev : ∀ᶠ n in atTop, ∀ z ∈ K, dist (g z) (F (p (φ n)).1 z) < 1 :=
    Metric.tendstoUniformlyOn_iff.mp hunif 1 one_pos
  obtain ⟨N, hN⟩ := eventually_atTop.mp hev
  obtain ⟨n₀, hn₀⟩ := exists_nat_gt (max M 0 + 1)
  set n := max N n₀
  have hle_n : N ≤ n := le_max_left _ _
  have hlt_φ : max M 0 + 1 < (φ n : ℝ) := by
    have h1 : n₀ ≤ φ n := (le_max_right N n₀).trans (hφ.id_le n)
    exact hn₀.trans_le (Nat.cast_le.mpr h1)
  have hzK : (p (φ n)).2 ∈ K := hpK (φ n)
  have hdist : ‖F (p (φ n)).1 (p (φ n)).2 - g (p (φ n)).2‖ < 1 := by
    simpa only [dist_comm, dist_eq_norm] using hN n hle_n (p (φ n)).2 hzK
  have hbound : ‖F (p (φ n)).1 (p (φ n)).2‖ ≤ max M 0 + 1 := by
    have htri := norm_le_norm_sub_add (F (p (φ n)).1 (p (φ n)).2) (g (p (φ n)).2)
    have hgbound : ‖g (p (φ n)).2‖ ≤ max M 0 := (hM (p (φ n)).2 hzK).trans (le_max_left _ _)
    linarith
  have hgt : (φ n : ℝ) < ‖F (p (φ n)).1 (p (φ n)).2‖ := hpnorm (φ n)
  linarith

private lemma differentiableOn_iteratedDeriv_of_isOpen {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [CompleteSpace E] {f : ℂ → E} {Ω : Set ℂ}
    (hf : DifferentiableOn ℂ f Ω) (hΩ : IsOpen Ω) :
    ∀ k : ℕ, DifferentiableOn ℂ (iteratedDeriv k f) Ω
  | 0 => by simpa only [iteratedDeriv_zero] using hf
  | k + 1 => by
    rw [iteratedDeriv_succ]
    exact (differentiableOn_iteratedDeriv_of_isOpen hf hΩ k).deriv hΩ

/-- **Weierstrass's theorem for higher derivatives.** If a family of functions into a complex
Banach space `E` is eventually holomorphic on an open set `Ω ⊆ ℂ` and converges locally uniformly
on `Ω` to `g`, then for every `k : ℕ` the `k`-th complex derivatives `iteratedDeriv k (F n)`
converge locally uniformly on `Ω` to `iteratedDeriv k g`. -/
theorem tendstoLocallyUniformlyOn_iteratedDeriv {ι E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [CompleteSpace E] {l : Filter ι} {F : ι → ℂ → E} {g : ℂ → E} {Ω : Set ℂ}
    (hconv : TendstoLocallyUniformlyOn F g l Ω)
    (hF : ∀ᶠ n in l, DifferentiableOn ℂ (F n) Ω) (hΩ : IsOpen Ω) :
    ∀ k : ℕ, TendstoLocallyUniformlyOn (fun n ↦ iteratedDeriv k (F n))
      (iteratedDeriv k g) l Ω
  | 0 => by simpa only [iteratedDeriv_zero] using hconv
  | k + 1 => by
    have ih := tendstoLocallyUniformlyOn_iteratedDeriv hconv hF hΩ k
    have hFk : ∀ᶠ n in l, DifferentiableOn ℂ (iteratedDeriv k (F n)) Ω :=
      hF.mono fun n hn ↦ differentiableOn_iteratedDeriv_of_isOpen hn hΩ k
    have hstep := ih.deriv hFk hΩ
    simpa only [Function.comp_def, iteratedDeriv_succ] using hstep

/-- Every sequence drawn from a holomorphic normal family on an open set `Ω ⊆ ℂ` into a complex
Banach space `E` has a subsequence converging locally uniformly on `Ω`, together with all
iterated complex derivatives, to a holomorphic limit. -/
theorem IsHolomorphicNormalFamily.exists_subseq_tendsto_iteratedDeriv {ι E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] {F : ι → ℂ → E} {Ω : Set ℂ}
    (hΩ : IsOpen Ω) (h : IsHolomorphicNormalFamily F Ω) (u : ℕ → ι) :
    ∃ (φ : ℕ → ℕ) (g : ℂ → E),
      StrictMono φ ∧ DifferentiableOn ℂ g Ω ∧
        ∀ k : ℕ, TendstoLocallyUniformlyOn (fun n ↦ iteratedDeriv k (F (u (φ n))))
          (iteratedDeriv k g) atTop Ω := by
  obtain ⟨φ, g, hφ, hg, hconv⟩ := h.2 u
  refine ⟨φ, g, hφ, hg, fun k ↦ ?_⟩
  exact tendstoLocallyUniformlyOn_iteratedDeriv hconv
    (.of_forall fun n ↦ h.1 (u (φ n))) hΩ k

/-! ## Montel's Theorem -/

/-- **Montel's theorem (equivalence form).** A family `F : ι → ℂ → E` of holomorphic maps on an
open set `Ω ⊆ ℂ` into a proper complex normed space `E` is a holomorphic normal family if and only
if it is locally bounded on `Ω`. -/
theorem montel_locallyBounded_iff_normal {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [ProperSpace E] {F : ι → ℂ → E} {Ω : Set ℂ}
    (hΩ : IsOpen Ω) (hF : ∀ i, DifferentiableOn ℂ (F i) Ω) :
    TauCeti.IsLocallyBoundedOn F Ω ↔ IsHolomorphicNormalFamily F Ω := by
  constructor
  · intro hb
    refine ⟨hF, fun u ↦ ?_⟩
    exact TauCeti.montel hΩ (fun n ↦ hF (u n)) (hb.comp u)
  · exact IsHolomorphicNormalFamily.isLocallyBoundedOn

/-- **Compact-open precompactness characterization of normal families.** For a family of
holomorphic maps `F : ι → ℂ → E` on an open set `Ω ⊆ ℂ` into a proper complex normed space `E`,
viewed as continuous maps `f : ι → C(Ω, E)` equipped with the compact-open topology, precompactness
`IsCompact (closure (Set.range f))` is equivalent to `IsHolomorphicNormalFamily F Ω`. -/
theorem isCompact_closure_range_iff_isHolomorphicNormalFamily {ι E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [ProperSpace E] {F : ι → ℂ → E} {Ω : Set ℂ}
    (hΩ : IsOpen Ω) (hF : ∀ i, DifferentiableOn ℂ (F i) Ω)
    {f : ι → C(Ω, E)} (hf : ∀ i, ⇑(f i) = Ω.domRestrict (F i)) :
    IsCompact (closure (Set.range f)) ↔ IsHolomorphicNormalFamily F Ω :=
  (TauCeti.isCompact_closure_range_iff_isLocallyBoundedOn hΩ hF hf).trans
    (montel_locallyBounded_iff_normal hΩ hF)

/-- **Montel's theorem with convergence of all derivatives.** Any locally bounded sequence of
holomorphic maps on an open set `Ω ⊆ ℂ` into a proper complex normed space `E` has a subsequence
converging locally uniformly on `Ω`, together with all iterated derivatives, to a holomorphic
limit. -/
theorem montel_exists_subseq_tendsto_iteratedDeriv {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [ProperSpace E] {F : ℕ → ℂ → E} {Ω : Set ℂ}
    (hΩ : IsOpen Ω) (hF : ∀ n, DifferentiableOn ℂ (F n) Ω)
    (hb : TauCeti.IsLocallyBoundedOn F Ω) :
    ∃ (φ : ℕ → ℕ) (g : ℂ → E),
      StrictMono φ ∧ DifferentiableOn ℂ g Ω ∧
        ∀ k : ℕ, TendstoLocallyUniformlyOn (fun n ↦ iteratedDeriv k (F (φ n)))
          (iteratedDeriv k g) atTop Ω := by
  have hnorm : IsHolomorphicNormalFamily F Ω :=
    (montel_locallyBounded_iff_normal hΩ hF).mp hb
  simpa only [id_eq] using hnorm.exists_subseq_tendsto_iteratedDeriv hΩ id

/-- Positive non-vacuity witness for Montel's theorem: the monomial sequence `F n z = z ^ n` forms
a holomorphic normal family on the open unit disc `ball (0 : ℂ) 1`. -/
theorem isHolomorphicNormalFamily_pow_unitDisc :
    IsHolomorphicNormalFamily (fun (n : ℕ) (z : ℂ) ↦ z ^ n) (Metric.ball (0 : ℂ) 1) := by
  have hF : ∀ n : ℕ, DifferentiableOn ℂ (fun z : ℂ ↦ z ^ n) (Metric.ball (0 : ℂ) 1) :=
    fun n ↦ (differentiable_pow n).differentiableOn
  refine (montel_locallyBounded_iff_normal isOpen_ball hF).mp ?_
  refine TauCeti.isLocallyBoundedOn_of_forall_norm_le (C := 1) fun n z hz ↦ ?_
  have hz1 : ‖z‖ ≤ 1 := (mem_ball_zero_iff.mp hz).le
  simpa only [norm_pow] using pow_le_one₀ (norm_nonneg z) hz1

/-- Negative sharpness witness for Montel's theorem: the unbounded holomorphic sequence
`F n z = (n : ℂ) * z` is not a holomorphic normal family on `ball (0 : ℂ) 1`. -/
theorem not_isHolomorphicNormalFamily_nat_mul_unitDisc :
    ¬ IsHolomorphicNormalFamily (fun (n : ℕ) (z : ℂ) ↦ (n : ℂ) * z) (Metric.ball (0 : ℂ) 1) := by
  intro hnorm
  have hmem : (1 / 2 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, norm_div, norm_one, Complex.norm_ofNat]
    norm_num
  obtain ⟨C, hC⟩ := hnorm.isLocallyBoundedOn.exists_forall_norm_le hmem
  obtain ⟨n, hn⟩ := exists_nat_gt (2 * max C 0)
  have hbound := hC n
  rw [norm_mul, Complex.norm_natCast, norm_div, norm_one, Complex.norm_ofNat] at hbound
  have hC' : C ≤ max C 0 := le_max_left _ _
  linarith

/-! ## Vitali–Porter Convergence and Uniqueness -/

/-- **Vitali–Porter convergence and uniqueness theorem.** Let `Ω ⊆ ℂ` be an open preconnected
domain, and let `F : ℕ → ℂ → E` be a locally bounded sequence of holomorphic maps into a proper
complex normed space `E`. If `F n z` converges pointwise for every `z` in a subset `A ⊆ Ω` having
an accumulation point `z₀ ∈ Ω`, then there exists a holomorphic map `g : ℂ → E` on `Ω` such that:
- `F n → g` locally uniformly on `Ω`,
- `iteratedDeriv k (F n) → iteratedDeriv k g` locally uniformly on `Ω` for every `k : ℕ`, and
- `g` is uniquely determined on `Ω` by its pointwise limit values on `A`. -/
theorem vitaliPorter_uniqueness_convergence {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [ProperSpace E] {F : ℕ → ℂ → E} {Ω A : Set ℂ}
    (hΩ : IsOpen Ω) (hconn : IsPreconnected Ω)
    (hF : ∀ n, DifferentiableOn ℂ (F n) Ω) (hb : TauCeti.IsLocallyBoundedOn F Ω)
    (hAΩ : A ⊆ Ω) {z₀ : ℂ} (hz₀ : z₀ ∈ Ω) (hacc : AccPt z₀ (𝓟 A))
    (hpoint : ∀ z ∈ A, ∃ w, Tendsto (fun n ↦ F n z) atTop (𝓝 w)) :
    ∃ g : ℂ → E,
      DifferentiableOn ℂ g Ω ∧
      TendstoLocallyUniformlyOn F g atTop Ω ∧
      (∀ k : ℕ, TendstoLocallyUniformlyOn (fun n ↦ iteratedDeriv k (F n))
        (iteratedDeriv k g) atTop Ω) ∧
      ∀ g' : ℂ → E, DifferentiableOn ℂ g' Ω →
        (∀ z ∈ A, Tendsto (fun n ↦ F n z) atTop (𝓝 (g' z))) → Set.EqOn g' g Ω := by
  obtain ⟨g, hg, hconv⟩ := TauCeti.vitali hΩ hconn hF hb hAΩ hz₀ hacc hpoint
  refine ⟨g, hg, hconv, fun k ↦
    tendstoLocallyUniformlyOn_iteratedDeriv hconv (.of_forall hF) hΩ k, ?_⟩
  intro g' hg' hpt'
  have hfreq : ∃ᶠ z in 𝓝[≠] z₀, g' z = g z :=
    (accPt_iff_frequently_nhdsNE.mp hacc).mono fun z hz ↦
      tendsto_nhds_unique (hpt' z hz) (hconv.tendsto_at (hAΩ hz))
  exact (hg'.analyticOnNhd hΩ).eqOn_of_preconnected_of_frequently_eq
    (hg.analyticOnNhd hΩ) hconn hz₀ hfreq

/-- **Vitali–Porter theorem with prescribed pointwise limit on `A`.** Under the hypotheses of
`vitaliPorter_uniqueness_convergence`, if `F n z → f z` for every `z ∈ A`, then `F` and all its
iterated derivatives converge locally uniformly on `Ω` to a holomorphic extension `g` of `f|_A`. -/
theorem vitaliPorter_of_tendsto {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [ProperSpace E] {F : ℕ → ℂ → E} {Ω A : Set ℂ}
    (hΩ : IsOpen Ω) (hconn : IsPreconnected Ω)
    (hF : ∀ n, DifferentiableOn ℂ (F n) Ω) (hb : TauCeti.IsLocallyBoundedOn F Ω)
    (hAΩ : A ⊆ Ω) {z₀ : ℂ} (hz₀ : z₀ ∈ Ω) (hacc : AccPt z₀ (𝓟 A))
    {f : ℂ → E} (hpoint : ∀ z ∈ A, Tendsto (fun n ↦ F n z) atTop (𝓝 (f z))) :
    ∃ g : ℂ → E,
      DifferentiableOn ℂ g Ω ∧
      Set.EqOn g f A ∧
      TendstoLocallyUniformlyOn F g atTop Ω ∧
      (∀ k : ℕ, TendstoLocallyUniformlyOn (fun n ↦ iteratedDeriv k (F n))
        (iteratedDeriv k g) atTop Ω) := by
  obtain ⟨g, hg, hconv, hderiv, _⟩ := vitaliPorter_uniqueness_convergence hΩ hconn hF hb hAΩ
    hz₀ hacc fun z hz ↦ ⟨f z, hpoint z hz⟩
  refine ⟨g, hg, fun z hz ↦ ?_, hconv, hderiv⟩
  exact tendsto_nhds_unique (hconv.tendsto_at (hAΩ hz)) (hpoint z hz)

/-- Non-vacuity witness for Vitali–Porter: the monomial sequence `F n z = z ^ n` on `ball 0 1`
converges pointwise to `0` on the discrete sequence `A = {1 / (m + 2) | m ∈ ℕ}` accumulating at
`0`, and hence `F n` and all its iterated derivatives converge locally uniformly to `0` on the
entire open unit disc. -/
theorem vitaliPorter_pow_unitDisc_witness :
    TendstoLocallyUniformlyOn (fun (n : ℕ) (z : ℂ) ↦ z ^ n) (fun _ ↦ (0 : ℂ)) atTop
      (Metric.ball (0 : ℂ) 1) ∧
    ∀ k : ℕ, TendstoLocallyUniformlyOn
      (fun (n : ℕ) ↦ iteratedDeriv k (fun z : ℂ ↦ z ^ n))
      (fun _ ↦ (0 : ℂ)) atTop (Metric.ball (0 : ℂ) 1) := by
  let A : Set ℂ := Set.range fun m : ℕ ↦ (1 / ((m : ℂ) + 2))
  have hAΩ : A ⊆ Metric.ball (0 : ℂ) 1 := by
    rintro _ ⟨m, rfl⟩
    rw [mem_ball_zero_iff, norm_div, norm_one]
    have hm : (1 : ℝ) < ‖(m : ℂ) + 2‖ := by
      have hcast : (m : ℂ) + 2 = ((m + 2 : ℕ) : ℂ) := by push_cast; ring
      rw [hcast, Complex.norm_natCast]
      exact_mod_cast Nat.succ_lt_succ (Nat.succ_pos m)
    exact (div_lt_one (zero_lt_one.trans hm)).mpr hm
  have hacc : AccPt (0 : ℂ) (𝓟 A) := by
    rw [accPt_iff_frequently_nhdsNE, Filter.frequently_iff]
    intro U hU
    rw [Metric.mem_nhdsWithin_iff] at hU
    obtain ⟨ε, hε, hεU⟩ := hU
    obtain ⟨m, hm⟩ := exists_nat_gt (1 / ε)
    refine ⟨1 / ((m : ℂ) + 2), hεU ⟨?_, ?_⟩, ⟨m, rfl⟩⟩
    · rw [mem_ball_zero_iff, norm_div, norm_one]
      have hcast : (m : ℂ) + 2 = ((m + 2 : ℕ) : ℂ) := by push_cast; ring
      rw [hcast, Complex.norm_natCast]
      have hpos : (0 : ℝ) < (m + 2 : ℕ) := by positivity
      rw [div_lt_iff₀ hpos]
      have h1 : 1 / ε < ((m + 2 : ℕ) : ℝ) := hm.trans (by push_cast; linarith)
      have h2 := (div_lt_iff₀ hε).mp h1
      linarith
    · simp only [Set.mem_compl_iff, Set.mem_singleton_iff, one_div, inv_eq_zero]
      have hcast : (m : ℂ) + 2 = ((m + 2 : ℕ) : ℂ) := by push_cast; ring
      rw [hcast]
      exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
  have hF : ∀ n : ℕ, DifferentiableOn ℂ (fun z : ℂ ↦ z ^ n) (Metric.ball (0 : ℂ) 1) :=
    fun n ↦ (differentiable_pow n).differentiableOn
  have hpt : ∀ z ∈ A, Tendsto (fun n : ℕ ↦ z ^ n) atTop (𝓝 (0 : ℂ)) := fun z hz ↦
    tendsto_pow_atTop_nhds_zero_of_norm_lt_one (mem_ball_zero_iff.mp (hAΩ hz))
  obtain ⟨g, hg, hconv, hderiv, huniq⟩ := vitaliPorter_uniqueness_convergence isOpen_ball
    (convex_ball (0 : ℂ) 1).isPreconnected hF
    isHolomorphicNormalFamily_pow_unitDisc.isLocallyBoundedOn
    hAΩ (Metric.mem_ball_self one_pos) hacc (fun z hz ↦ ⟨0, hpt z hz⟩)
  have hg0 : Set.EqOn (fun _ : ℂ ↦ (0 : ℂ)) g (Metric.ball (0 : ℂ) 1) :=
    huniq (fun _ ↦ 0) (differentiableOn_const 0) hpt
  have hconv0 : TendstoLocallyUniformlyOn (fun (n : ℕ) (z : ℂ) ↦ z ^ n) (fun _ ↦ (0 : ℂ))
      atTop (Metric.ball (0 : ℂ) 1) := hconv.congr_right hg0.symm
  refine ⟨hconv0, fun k ↦ ?_⟩
  have h0k : iteratedDeriv k (fun _ : ℂ ↦ (0 : ℂ)) = fun _ ↦ (0 : ℂ) := by
    ext z
    simp only [iteratedDeriv_const, ite_self]
  have hk := tendstoLocallyUniformlyOn_iteratedDeriv hconv0 (.of_forall hF) isOpen_ball k
  simpa only [h0k] using hk

/-! ## Hurwitz's Nonvanishing, Zero-Persistence, and Univalence Theorems -/

/-- **Hurwitz's nonvanishing dichotomy and Rouché zero-multiplicity persistence.** Let `Ω ⊆ ℂ` be
an open preconnected domain, let `l` be a nontrivial filter, and let `F n` be eventually
holomorphic on `Ω` converging locally uniformly to `g` along `l`. Then:
1. If `F n` is nonvanishing on `Ω` frequently along `l`, then `g` is either nowhere zero on `Ω` or
   identically zero on `Ω`.
2. On every closed disc `closedBall c r ⊆ Ω` on whose bounding circle `sphere c r` the limit `g`
   does not vanish, `F n` eventually has the same total zero multiplicity in `ball c r` as `g`. -/
theorem hurwitz_nonvanishing_and_zeroPersistence {ι : Type*} {l : Filter ι} [l.NeBot]
    {F : ι → ℂ → ℂ} {g : ℂ → ℂ} {Ω : Set ℂ}
    (hΩ : IsOpen Ω) (hconn : IsPreconnected Ω)
    (hF : ∀ᶠ n in l, DifferentiableOn ℂ (F n) Ω)
    (hconv : TendstoLocallyUniformlyOn F g l Ω) :
    ((∃ᶠ n in l, ∀ z ∈ Ω, F n z ≠ 0) → (∀ z ∈ Ω, g z ≠ 0) ∨ (∀ z ∈ Ω, g z = 0)) ∧
      ∀ (c : ℂ) (r : ℝ), Metric.closedBall c r ⊆ Ω → (∀ z ∈ Metric.sphere c r, g z ≠ 0) →
        ∀ᶠ n in l, (∑ᶠ z ∈ Metric.ball c r, analyticOrderNatAt (F n) z) =
          ∑ᶠ z ∈ Metric.ball c r, analyticOrderNatAt g z := by
  refine ⟨fun hne ↦ TauCeti.hurwitz hΩ hconn hF hconv hne, fun c r hsub hsph ↦ ?_⟩
  have hg : AnalyticOnNhd ℂ g (Metric.closedBall c r) :=
    ((hconv.differentiableOn hF hΩ).analyticOnNhd hΩ).mono hsub
  have hFA : ∀ᶠ n in l, AnalyticOnNhd ℂ (F n) (Metric.closedBall c r) :=
    hF.mono fun n hn ↦ (hn.analyticOnNhd hΩ).mono hsub
  have hconvS : TendstoUniformlyOn F g l (Metric.sphere c r) :=
    (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact (isCompact_sphere c r)).mp
      (hconv.mono (Metric.sphere_subset_closedBall.trans hsub))
  exact TauCeti.eventually_finsum_analyticOrderNatAt_ball_eq hg hFA hconvS hsph

/-- **Hurwitz's univalence dichotomy.** On a preconnected open domain `Ω ⊆ ℂ`, a locally uniform
limit `g` of eventually holomorphic maps that are injective on `Ω` frequently along `l` is either
injective on `Ω` or constant on `Ω`. -/
theorem hurwitz_univalent_dichotomy {ι : Type*} {l : Filter ι}
    {F : ι → ℂ → ℂ} {g : ℂ → ℂ} {Ω : Set ℂ}
    (hΩ : IsOpen Ω) (hconn : IsPreconnected Ω)
    (hF : ∀ᶠ n in l, DifferentiableOn ℂ (F n) Ω)
    (hconv : TendstoLocallyUniformlyOn F g l Ω)
    (hinj : ∃ᶠ n in l, Set.InjOn (F n) Ω) :
    Set.InjOn g Ω ∨ ∃ v, ∀ z ∈ Ω, g z = v :=
  TauCeti.hurwitz_injOn hΩ hconn hF hconv hinj

private lemma analyticOrderNatAt_sq_zero :
    analyticOrderNatAt (fun w : ℂ ↦ w ^ 2) 0 = 2 := by
  have hid : AnalyticAt ℂ (fun w : ℂ ↦ w) 0 := analyticAt_id
  have hpow : (fun w : ℂ ↦ w ^ 2) = (fun w : ℂ ↦ w) ^ 2 := rfl
  rw [hpow, analyticOrderNatAt_pow hid 2]
  have h1 : analyticOrderNatAt (fun w : ℂ ↦ w) 0 = 1 := by
    have hne : analyticOrderAt (fun w : ℂ ↦ w) 0 ≠ ⊤ := by
      intro htop
      have h0 := analyticOrderAt_eq_top.mp htop
      have h1' : (1 : ℂ) = 0 := by
        obtain ⟨ε, hε, hε0⟩ := Metric.eventually_nhds_iff.mp h0
        have hpt := hε0 (y := ((min (ε / 2) 1 : ℝ) : ℂ)) (by
          rw [dist_zero_right, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
          exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε))
        have hpos : (0 : ℝ) < min (ε / 2) 1 := lt_min (half_pos hε) one_pos
        exact absurd (Complex.ofReal_eq_zero.mp hpt) hpos.ne'
      exact one_ne_zero h1'
    refine (hid.analyticOrderNatAt_eq_iff hne).mpr ⟨fun _ ↦ 1, analyticAt_const, one_ne_zero, ?_⟩
    exact Filter.Eventually.of_forall fun z ↦ by simp only [sub_zero, pow_one, smul_eq_mul, mul_one]
  simp only [h1, smul_eq_mul, mul_one]

/-- Concrete Hurwitz zero-persistence witness: the sequence `F n z = z ^ 2 - 1 / (n + 2)` converges
locally uniformly to `g z = z ^ 2` on `ball 0 2`, and eventually has total zero multiplicity `2` in
`ball 0 1`. -/
theorem hurwitz_zeroPersistence_sq_sub_inv_witness :
    ∀ᶠ n : ℕ in atTop,
      (∑ᶠ z ∈ Metric.ball (0 : ℂ) 1,
        analyticOrderNatAt (fun w : ℂ ↦ w ^ 2 - 1 / ((n : ℂ) + 2)) z) = 2 := by
  have hF : ∀ᶠ n : ℕ in atTop,
      DifferentiableOn ℂ (fun w : ℂ ↦ w ^ 2 - 1 / ((n : ℂ) + 2)) (Metric.ball (0 : ℂ) 2) :=
    Filter.Eventually.of_forall fun n ↦
      ((differentiable_pow 2).sub (differentiable_const _)).differentiableOn
  have hconv : TendstoLocallyUniformlyOn (fun (n : ℕ) (w : ℂ) ↦ w ^ 2 - 1 / ((n : ℂ) + 2))
      (fun w : ℂ ↦ w ^ 2) atTop (Metric.ball (0 : ℂ) 2) := by
    refine TendstoUniformlyOn.tendstoLocallyUniformlyOn ?_
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
    refine Filter.eventually_atTop.mpr ⟨N, fun n hn w _ ↦ ?_⟩
    rw [dist_eq_norm, sub_sub_cancel, norm_div, norm_one]
    have hcast : (n : ℂ) + 2 = ((n + 2 : ℕ) : ℂ) := by push_cast; ring
    rw [hcast, Complex.norm_natCast]
    have hpos : (0 : ℝ) < (n + 2 : ℕ) := by positivity
    rw [div_lt_iff₀ hpos]
    have h1 : 1 / ε < ((n + 2 : ℕ) : ℝ) :=
      hN.trans_le (by exact_mod_cast le_trans hn (Nat.le_add_right n 2))
    have h2 := (div_lt_iff₀ hε).mp h1
    linarith
  have hsub : Metric.closedBall (0 : ℂ) 1 ⊆ Metric.ball (0 : ℂ) 2 :=
    Metric.closedBall_subset_ball (by norm_num)
  have hsph : ∀ z ∈ Metric.sphere (0 : ℂ) 1, (z ^ 2 : ℂ) ≠ 0 := by
    intro z hz
    have hnz : z ≠ 0 := by
      intro h0
      rw [h0, Metric.mem_sphere, dist_self] at hz
      norm_num at hz
    exact pow_ne_zero 2 hnz
  have hev := (hurwitz_nonvanishing_and_zeroPersistence isOpen_ball
    (convex_ball (0 : ℂ) 2).isPreconnected hF hconv).2 0 1 hsub hsph
  have hsum : (∑ᶠ z ∈ Metric.ball (0 : ℂ) 1, analyticOrderNatAt (fun w : ℂ ↦ w ^ 2) z) = 2 := by
    have hsingle : ∀ z : ℂ, z ≠ 0 →
        (∑ᶠ (_ : z ∈ Metric.ball (0 : ℂ) 1), analyticOrderNatAt (fun w : ℂ ↦ w ^ 2) z) = 0 := by
      intro z hz
      have hne : z ^ 2 ≠ 0 := pow_ne_zero 2 hz
      have h0 : analyticOrderAt (fun w : ℂ ↦ w ^ 2) z = 0 :=
        ((differentiable_pow 2).analyticAt z).analyticOrderAt_eq_zero.mpr hne
      have hnat : analyticOrderNatAt (fun w : ℂ ↦ w ^ 2) z = 0 := by
        simp only [analyticOrderNatAt, h0, ENat.toNat_zero]
      simp only [hnat, finsum_zero]
    rw [finsum_eq_single (fun z : ℂ ↦
      ∑ᶠ (_ : z ∈ Metric.ball (0 : ℂ) 1), analyticOrderNatAt (fun w : ℂ ↦ w ^ 2) z)
      (0 : ℂ) hsingle]
    simp only [Metric.mem_ball_self one_pos, finsum_true]
    exact analyticOrderNatAt_sq_zero
  exact hev.mono fun n hn ↦ hn.trans hsum

/-! ## Poincaré Metric (Curvature `-1`) and Schwarz–Pick Contraction & Rigidity -/

/-- The exact curvature `-1` **Poincaré distance** on the open unit disc:
`poincareDistance z w = 2 * artanh |(z - w) / (1 - conj w * z)| = 2 * TauCeti.hyperbolicDist z w`.
Here the factor `2` normalizes the infinitesimal metric to `2 |dz| / (1 - |z|^2)`, which has
constant Gaussian curvature `-1`. -/
noncomputable def poincareDistance (z w : ℂ) : ℝ :=
  2 * TauCeti.hyperbolicDist z w

/-- Definitional formula for `poincareDistance` in terms of `TauCeti.hyperbolicDist`. -/
theorem poincareDistance_def (z w : ℂ) :
    poincareDistance z w = 2 * TauCeti.hyperbolicDist z w := by
  rfl

/-- Explicit `artanh` formula for the curvature `-1` Poincaré distance. -/
theorem poincareDistance_eq_two_mul_artanh (z w : ℂ) :
    poincareDistance z w = 2 * Real.artanh (TauCeti.pseudoHyperbolicExpr z w) := by
  rw [poincareDistance_def, TauCeti.hyperbolicDist_def]

/-- The Poincaré distance is everywhere nonnegative. -/
theorem poincareDistance_nonneg (z w : ℂ) : 0 ≤ poincareDistance z w :=
  mul_nonneg zero_le_two (TauCeti.hyperbolicDist_nonneg z w)

/-- The Poincaré distance from any point to itself vanishes. -/
@[simp]
theorem poincareDistance_self (z : ℂ) : poincareDistance z z = 0 := by
  rw [poincareDistance_def, TauCeti.hyperbolicDist_self, mul_zero]

/-- Symmetry of the Poincaré distance. -/
theorem poincareDistance_comm (z w : ℂ) : poincareDistance z w = poincareDistance w z := by
  rw [poincareDistance_def, poincareDistance_def, TauCeti.hyperbolicDist_comm]

/-- Complex conjugation preserves the Poincaré distance. -/
theorem poincareDistance_conj (z w : ℂ) :
    poincareDistance ((starRingEnd ℂ) z) ((starRingEnd ℂ) w) = poincareDistance z w := by
  rw [poincareDistance_def, poincareDistance_def, TauCeti.hyperbolicDist_conj]

/-- Separation of points: on the open unit disc, `poincareDistance z w = 0` iff `z = w`. -/
theorem poincareDistance_eq_zero_iff {z w : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) (hw : w ∈ Metric.ball (0 : ℂ) 1) :
    poincareDistance z w = 0 ↔ z = w := by
  rw [poincareDistance_def, mul_eq_zero, or_iff_right two_ne_zero]
  exact TauCeti.hyperbolicDist_eq_zero_iff_of_mem_ball hz hw

/-- Distance from a point to the origin in the curvature `-1` Poincaré metric. -/
theorem poincareDistance_zero_right (z : ℂ) :
    poincareDistance z 0 = 2 * Real.artanh ‖z‖ := by
  rw [poincareDistance_def, TauCeti.hyperbolicDist_zero_right]

/-- Triangle inequality for the curvature `-1` Poincaré distance on the open unit disc. -/
theorem poincareDistance_triangle {z w u : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) (hw : w ∈ Metric.ball (0 : ℂ) 1)
    (hu : u ∈ Metric.ball (0 : ℂ) 1) :
    poincareDistance z w ≤ poincareDistance z u + poincareDistance u w := by
  rw [poincareDistance_def, poincareDistance_def, poincareDistance_def, ← mul_add]
  exact mul_le_mul_of_nonneg_left (TauCeti.hyperbolicDist_triangle hz hw hu) zero_le_two

/-- Comparison between `poincareDistance` and the `MetricSpace` distance on `TauCeti.PoincareDisc`
(which uses the unscaled `TauCeti.hyperbolicDist` normalization). -/
theorem poincareDistance_eq_two_mul_poincareDisc_dist (z w : TauCeti.PoincareDisc) :
    poincareDistance (TauCeti.PoincareDisc.toUnitDisc z : ℂ)
      (TauCeti.PoincareDisc.toUnitDisc w : ℂ) = 2 * dist z w := by
  rw [poincareDistance_def, TauCeti.PoincareDisc.dist_eq]

/-- **Schwarz–Pick contraction and rigidity theorem.** Let `f : ℂ → ℂ` be holomorphic on the open
unit disc `ball (0 : ℂ) 1` and map it into itself. Then:
1. `f` is non-expansive for the curvature `-1` Poincaré distance on `ball (0 : ℂ) 1`.
2. `f` satisfies the infinitesimal Schwarz–Pick derivative bound
   `‖deriv f z‖ / (1 - ‖f z‖ ^ 2) ≤ 1 / (1 - ‖z‖ ^ 2)` at every `z ∈ ball (0 : ℂ) 1`.
3. (Rigidity) If `f` preserves the Poincaré distance between a single pair of distinct points
   `z ≠ w` in `ball (0 : ℂ) 1`, then `f` agrees on `ball (0 : ℂ) 1` with a Möbius automorphism
   `ξ ↦ u * (ξ - a) / (1 - conj a * ξ)` for some `u : Circle` and `a : Complex.UnitDisc`. -/
theorem schwarzPick_poincareDistance_contraction {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1))
    (hmaps : Set.MapsTo f (Metric.ball (0 : ℂ) 1) (Metric.ball (0 : ℂ) 1)) :
    (∀ z ∈ Metric.ball (0 : ℂ) 1, ∀ w ∈ Metric.ball (0 : ℂ) 1,
      poincareDistance (f z) (f w) ≤ poincareDistance z w) ∧
    (∀ z ∈ Metric.ball (0 : ℂ) 1,
      ‖deriv f z‖ / (1 - ‖f z‖ ^ 2) ≤ 1 / (1 - ‖z‖ ^ 2)) ∧
    (∀ z ∈ Metric.ball (0 : ℂ) 1, ∀ w ∈ Metric.ball (0 : ℂ) 1, z ≠ w →
      poincareDistance (f z) (f w) = poincareDistance z w →
      ∃ (u : Circle) (a : Complex.UnitDisc),
        Set.EqOn f (fun ξ ↦ (u : ℂ) * ((ξ - (a : ℂ)) / (1 - (starRingEnd ℂ) (a : ℂ) * ξ)))
          (Metric.ball (0 : ℂ) 1)) := by
  refine ⟨fun z hz w hw ↦ ?_, fun z hz ↦ ?_, fun z hz w hw hne heq ↦ ?_⟩
  · rw [poincareDistance_def, poincareDistance_def]
    exact mul_le_mul_of_nonneg_left (TauCeti.hyperbolicDist_map_le hf hmaps hz hw) zero_le_two
  · exact TauCeti.norm_deriv_div_one_sub_norm_sq_le hf hmaps hz
  · have hhd : TauCeti.hyperbolicDist (f z) (f w) = TauCeti.hyperbolicDist z w :=
      mul_left_cancel₀ two_ne_zero heq
    obtain ⟨u, a, hfa⟩ :=
      TauCeti.exists_forall_unitDisc_eq_unitDiscStandardAutomorphismEquiv_of_hyperbolicDist_map_eq
        hf hmaps hz hw hne hhd
    refine ⟨u, a, fun ξ hξ ↦ ?_⟩
    let ζ : Complex.UnitDisc := Complex.UnitDisc.mk ξ (mem_ball_zero_iff.mp hξ)
    have hζ := hfa ζ
    rw [TauCeti.coe_unitDiscStandardAutomorphismEquiv_apply] at hζ
    simpa only [ζ, Complex.UnitDisc.coe_mk] using hζ

private lemma poincareDistance_automorphism_eq (u : Circle) (a : Complex.UnitDisc)
    {z w : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) (hw : w ∈ Metric.ball (0 : ℂ) 1) :
    poincareDistance
      ((u : ℂ) * ((z - (a : ℂ)) / (1 - (starRingEnd ℂ) (a : ℂ) * z)))
      ((u : ℂ) * ((w - (a : ℂ)) / (1 - (starRingEnd ℂ) (a : ℂ) * w))) =
    poincareDistance z w := by
  let z' : Complex.UnitDisc := Complex.UnitDisc.mk z (mem_ball_zero_iff.mp hz)
  let w' : Complex.UnitDisc := Complex.UnitDisc.mk w (mem_ball_zero_iff.mp hw)
  have hhd := TauCeti.hyperbolicDist_unitDiscStandardAutomorphismEquiv u a z' w'
  rw [TauCeti.coe_unitDiscStandardAutomorphismEquiv_apply,
    TauCeti.coe_unitDiscStandardAutomorphismEquiv_apply] at hhd
  rw [poincareDistance_def, poincareDistance_def]
  exact congrArg (2 * ·) hhd

/-- **Characterization of holomorphic Poincaré isometries.** A holomorphic self-map of the open
unit disc `ball (0 : ℂ) 1` preserves `poincareDistance` if and only if it agrees on `ball (0 : ℂ) 1`
with a standard Möbius automorphism `ξ ↦ u * (ξ - a) / (1 - conj a * ξ)`. -/
theorem holomorphic_poincareDistance_isometry_iff_automorphism {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1))
    (hmaps : Set.MapsTo f (Metric.ball (0 : ℂ) 1) (Metric.ball (0 : ℂ) 1)) :
    (∀ z ∈ Metric.ball (0 : ℂ) 1, ∀ w ∈ Metric.ball (0 : ℂ) 1,
      poincareDistance (f z) (f w) = poincareDistance z w) ↔
    ∃ (u : Circle) (a : Complex.UnitDisc),
      Set.EqOn f (fun ξ ↦ (u : ℂ) * ((ξ - (a : ℂ)) / (1 - (starRingEnd ℂ) (a : ℂ) * ξ)))
        (Metric.ball (0 : ℂ) 1) := by
  constructor
  · intro hiso
    have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := Metric.mem_ball_self one_pos
    have hhalf : (1 / 2 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, norm_div, norm_one, Complex.norm_ofNat]
      norm_num
    have hne : (0 : ℂ) ≠ 1 / 2 := by norm_num
    exact (schwarzPick_poincareDistance_contraction hf hmaps).2.2
      0 h0 (1 / 2) hhalf hne (hiso 0 h0 (1 / 2) hhalf)
  · rintro ⟨u, a, hfeq⟩ z hz w hw
    rw [hfeq hz, hfeq hw]
    exact poincareDistance_automorphism_eq u a hz hw

/-- **Classification of all Poincaré isometries of the open unit disc.** Without assuming
holomorphy or surjectivity, a self-map `f` of `ball (0 : ℂ) 1` preserves `poincareDistance` if and
only if it agrees on `ball (0 : ℂ) 1` with either a Möbius automorphism
`ξ ↦ u * (ξ - a) / (1 - conj a * ξ)` or its composition with complex conjugation. -/
theorem poincareDistance_isometry_iff_automorphism_or_conj {f : ℂ → ℂ}
    (hmaps : Set.MapsTo f (Metric.ball (0 : ℂ) 1) (Metric.ball (0 : ℂ) 1)) :
    (∀ z ∈ Metric.ball (0 : ℂ) 1, ∀ w ∈ Metric.ball (0 : ℂ) 1,
      poincareDistance (f z) (f w) = poincareDistance z w) ↔
    ∃ (u : Circle) (a : Complex.UnitDisc),
      Set.EqOn f (fun ξ ↦ (u : ℂ) * ((ξ - (a : ℂ)) / (1 - (starRingEnd ℂ) (a : ℂ) * ξ)))
        (Metric.ball (0 : ℂ) 1) ∨
      Set.EqOn f (fun ξ ↦ (u : ℂ) *
        (((starRingEnd ℂ) ξ - (a : ℂ)) / (1 - (starRingEnd ℂ) (a : ℂ) * (starRingEnd ℂ) ξ)))
        (Metric.ball (0 : ℂ) 1) := by
  constructor
  · intro hiso
    have hhd : ∀ z ∈ Metric.ball (0 : ℂ) 1, ∀ w ∈ Metric.ball (0 : ℂ) 1,
        TauCeti.hyperbolicDist (f z) (f w) = TauCeti.hyperbolicDist z w :=
      fun z hz w hw ↦ mul_left_cancel₀ two_ne_zero (hiso z hz w hw)
    obtain ⟨u, b, hu, hb, hcase⟩ :=
      TauCeti.exists_eqOn_ball_unitDiscStandardAutomorphismFormula_or_conj_of_hyperbolicDist_map_eq
        hmaps hhd
    let u' : Circle := ⟨u, mem_sphere_zero_iff_norm.mpr hu⟩
    let a' : Complex.UnitDisc := Complex.UnitDisc.mk b hb
    exact ⟨u', a', hcase⟩
  · rintro ⟨u, a, hcase⟩ z hz w hw
    rcases hcase with hfeq | hfeq
    · rw [hfeq hz, hfeq hw]
      exact poincareDistance_automorphism_eq u a hz hw
    · rw [hfeq hz, hfeq hw]
      have hcz : (starRingEnd ℂ) z ∈ Metric.ball (0 : ℂ) 1 := by
        simpa only [mem_ball_zero_iff, Complex.norm_conj] using hz
      have hcw : (starRingEnd ℂ) w ∈ Metric.ball (0 : ℂ) 1 := by
        simpa only [mem_ball_zero_iff, Complex.norm_conj] using hw
      rw [poincareDistance_automorphism_eq u a hcz hcw, poincareDistance_conj]

/-- Concrete strict-contraction witness for Schwarz–Pick: the squaring map `z ↦ z ^ 2` strictly
contracts the Poincaré distance between `0` and `1 / 2`. -/
theorem poincareDistance_sq_strict_contraction_witness :
    poincareDistance ((0 : ℂ) ^ 2) ((1 / 2 : ℂ) ^ 2) < poincareDistance (0 : ℂ) (1 / 2 : ℂ) := by
  rw [zero_pow two_ne_zero, poincareDistance_comm 0 ((1 / 2 : ℂ) ^ 2),
    poincareDistance_comm 0 (1 / 2 : ℂ), poincareDistance_zero_right, poincareDistance_zero_right]
  have hnorm1 : ‖(1 / 2 : ℂ) ^ 2‖ = (1 / 4 : ℝ) := by
    rw [norm_pow, norm_div, norm_one, Complex.norm_ofNat]
    norm_num
  have hnorm2 : ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) := by
    rw [norm_div, norm_one, Complex.norm_ofNat]
  rw [hnorm1, hnorm2]
  exact mul_lt_mul_of_pos_left (Real.artanh_lt_artanh (by norm_num) (by norm_num) (by norm_num))
    two_pos

/-- Concrete nontrivial Poincaré isometry witness: the Möbius automorphism
`ξ ↦ (ξ - 1 / 2) / (1 - (1 / 2) * ξ)` maps `0` to `-1 / 2 ≠ 0` and preserves `poincareDistance`
on the entire open unit disc. -/
theorem poincareDistance_mobius_isometry_witness :
    let f : ℂ → ℂ := fun ξ ↦ (ξ - (1 / 2 : ℂ)) / (1 - (1 / 2 : ℂ) * ξ)
    f 0 ≠ 0 ∧ ∀ z ∈ Metric.ball (0 : ℂ) 1, ∀ w ∈ Metric.ball (0 : ℂ) 1,
      poincareDistance (f z) (f w) = poincareDistance z w := by
  intro f
  constructor
  · change ((0 : ℂ) - 1 / 2) / (1 - 1 / 2 * 0) ≠ 0
    norm_num
  · intro z hz w hw
    have ha : ‖(1 / 2 : ℂ)‖ < 1 := by
      rw [norm_div, norm_one, Complex.norm_ofNat]
      norm_num
    let a : Complex.UnitDisc := Complex.UnitDisc.mk (1 / 2 : ℂ) ha
    have hconj : (starRingEnd ℂ) (1 / 2 : ℂ) = (1 / 2 : ℂ) := by
      simp only [map_div₀, map_one, map_ofNat]
    have heq := poincareDistance_automorphism_eq (1 : Circle) a hz hw
    simpa only [f, Circle.coe_one, one_mul, a, Complex.UnitDisc.coe_mk, hconj] using heq

end

end ComplexAnalysis.NormalFamilies
