module

public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.Calculus.DSlope
public import Mathlib.Analysis.Complex.RemovableSingularity
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.NumberTheory.LSeries.Convergence
public import Mathlib.NumberTheory.LSeries.Dirichlet
public import Mathlib.NumberTheory.LSeries.Positivity
public import Mathlib.NumberTheory.LSeries.RiemannZeta

import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.PSeries
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Landau Pole-Zero Cancellation and Edge-Line Nonvanishing on $\mathrm{Re}(s) = 1$

Analytic continuation, removable-singularity cancellation, and nonnegative Dirichlet-series
obstruction theory underlying Jacquet--Shalika's theorem on the nonvanishing of standard
automorphic $L$-functions on the edge line $\mathrm{Re}(s) = 1$ (H. Jacquet and J. A. Shalika,
*Invent. Math.* 38 (1976/77), 1--16, Section 3, E. Landau, *Sitzungsber. Akad. Wiss. Wien* 114
(1905), 587--637, F. Shahidi, *Amer. J. Math.* 103 (1981), 297--355).

Two complementary mechanisms establish $L(1 + i t) \neq 0$ for Euler-product $L$-functions:
1. **Jacquet--Shalika quadruple pole-zero cancellation and Landau's theorem:** when $L$ and its
   contragredient $\widetilde{L}$ are holomorphic on $\{s \in \mathbb{C} \mid \sigma_0 <
   \mathrm{Re}(s)\}$ ($\sigma_0 < 1$) with $\widetilde{L}(1 - i t) = \overline{L(1 + i t)}$, a
   hypothetical zero $L(1 + i t) = 0$ forces $\widetilde{L}(1 - i t) = 0$. Via complex difference
   quotients (`dslope`), these two zeros cancel both simple poles of $Z_1(s)$ and $Z_2(s)$ at
   $s = 1$, extending $\sum_{k \ge 1} A_k k^{-s} = Z_1(s) Z_2(s) L(s + i t) \widetilde{L}(s - i t)$
   holomorphically across $\{s \mid \sigma_0 < \mathrm{Re}(s)\}$ and contradicting Landau's theorem
   at an intermediate divergent exponent $\sigma_c \in (\sigma_0, 1)$.
2. **Hadamard--de la Vallee Poussin--Shahidi $3 + 4 \cos \theta + \cos(2\theta) \ge 0$ method:**
   along $\sigma \to 1^+$, $\|Z(\sigma)\|^3 \|L(\sigma + i t)\|^4 \|L_2(\sigma + 2 i t)\| \ge c > 0$
   forces $L(1 + i t) \neq 0$ via the strict pole-zero inequality $3 < 4$.

## Main declarations

- `Automorphic.EdgeLineNonvanishing.HasAtMostSimplePoleAtOne`,
  `Automorphic.EdgeLineNonvanishing.HasAtMostSimplePoleAtOne.mul_holomorphic`,
  `Automorphic.EdgeLineNonvanishing.HasAtMostSimplePoleAtOne.witness_eqOn_of_lt_one`
- `Automorphic.EdgeLineNonvanishing.eulerFactorAway`,
  `Automorphic.EdgeLineNonvanishing.zetaEulerAway`,
  `Automorphic.EdgeLineNonvanishing.riemannZetaAway`,
  `Automorphic.EdgeLineNonvanishing.hasAtMostSimplePoleAtOne_riemannZetaAway`
- `Automorphic.EdgeLineNonvanishing.quadrupleDslopeExtension`,
  `Automorphic.EdgeLineNonvanishing.exists_holomorphic_quadruple_of_zeros`
- `Automorphic.EdgeLineNonvanishing.summable_real_of_nonneg_taylor_ball`,
  `Automorphic.EdgeLineNonvanishing.summable_real_of_nonneg_lSeries_differentiableOn`,
  `Automorphic.EdgeLineNonvanishing.landau_summable_of_differentiableOn_halfPlane`,
  `Automorphic.EdgeLineNonvanishing.landau_not_differentiableOn_nhds_abscissa`
- `Automorphic.EdgeLineNonvanishing.edge_nonvanishing_of_landau_obstruction`,
  `Automorphic.EdgeLineNonvanishing.edge_nonvanishing_of_quadruple_positivity`,
  `Automorphic.EdgeLineNonvanishing.shahidi_trig_nonneg`,
  `Automorphic.EdgeLineNonvanishing.norm_three_four_one_ge_one`,
  `Automorphic.EdgeLineNonvanishing.edge_nonvanishing_of_three_four_one_ineq`
- `Automorphic.EdgeLineNonvanishing.not_summable_zetaCoeff_neg_one_half`,
  `Automorphic.EdgeLineNonvanishing.tendsto_sub_one_mul_zetaEulerAway_two_three`,
  `Automorphic.EdgeLineNonvanishing.divisorQuadruple_nonvanishing_at_one`,
  `Automorphic.EdgeLineNonvanishing.single_zero_does_not_cancel_double_pole`,
  `Automorphic.EdgeLineNonvanishing.double_pole_not_cancelled_by_two_simple_zeros`,
  `Automorphic.EdgeLineNonvanishing.equal_exponent_four_four_one_allows_zero`
-/

@[expose] public section

open Filter Set Topology

namespace Automorphic.EdgeLineNonvanishing

/-! ### Half-plane simple-pole predicate and algebraic closure -/

/-- A complex-valued function `Z : ℂ → ℂ` has *at most a simple pole at `s = 1`* on the open right
half-plane `{s : ℂ | σ₀ < s.re}` if `(s - 1) * Z s` agrees away from `s = 1` on that half-plane
with a function `G` that is complex differentiable throughout `{s : ℂ | σ₀ < s.re}`. -/
def HasAtMostSimplePoleAtOne (σ₀ : ℝ) (Z : ℂ → ℂ) : Prop :=
  ∃ G : ℂ → ℂ, DifferentiableOn ℂ G {s : ℂ | σ₀ < s.re} ∧
    ∀ s : ℂ, σ₀ < s.re → s ≠ 1 → (s - 1) * Z s = G s

/-- Definitional unfolding of `HasAtMostSimplePoleAtOne`. -/
theorem hasAtMostSimplePoleAtOne_def (σ₀ : ℝ) (Z : ℂ → ℂ) :
    HasAtMostSimplePoleAtOne σ₀ Z = (∃ G : ℂ → ℂ, DifferentiableOn ℂ G {s : ℂ | σ₀ < s.re} ∧
      ∀ s : ℂ, σ₀ < s.re → s ≠ 1 → (s - 1) * Z s = G s) := rfl

/-- Logical equivalence unfolding `HasAtMostSimplePoleAtOne`. -/
@[scoped simp] theorem hasAtMostSimplePoleAtOne_iff {σ₀ : ℝ} {Z : ℂ → ℂ} :
    HasAtMostSimplePoleAtOne σ₀ Z ↔ ∃ G : ℂ → ℂ, DifferentiableOn ℂ G {s : ℂ | σ₀ < s.re} ∧
      ∀ s : ℂ, σ₀ < s.re → s ≠ 1 → (s - 1) * Z s = G s := Iff.rfl

private lemma isOpen_halfPlane (σ₀ : ℝ) : IsOpen {s : ℂ | σ₀ < s.re} :=
  isOpen_lt continuous_const Complex.continuous_re

private lemma halfPlane_mem_nhds_one {σ₀ : ℝ} (hσ₀ : σ₀ < 1) :
    {s : ℂ | σ₀ < s.re} ∈ 𝓝 (1 : ℂ) := by
  refine (isOpen_halfPlane σ₀).mem_nhds ?_
  simpa using hσ₀

/-- Monotonicity of `HasAtMostSimplePoleAtOne` upon shrinking the open right half-plane. -/
theorem HasAtMostSimplePoleAtOne.mono {σ₀ σ₁ : ℝ} {Z : ℂ → ℂ}
    (hZ : HasAtMostSimplePoleAtOne σ₀ Z) (hσ : σ₀ ≤ σ₁) : HasAtMostSimplePoleAtOne σ₁ Z := by
  rcases hZ with ⟨G, hG, hEq⟩
  exact ⟨G, hG.mono fun _ hs ↦ lt_of_le_of_lt hσ hs,
    fun s hs hne ↦ hEq s (lt_of_le_of_lt hσ hs) hne⟩

/-- `HasAtMostSimplePoleAtOne` depends only on the values of `Z` on `{s | σ₀ < s.re ∧ s ≠ 1}`. -/
theorem HasAtMostSimplePoleAtOne.congr_away_one {σ₀ : ℝ} {Z₁ Z₂ : ℂ → ℂ}
    (hZ₁ : HasAtMostSimplePoleAtOne σ₀ Z₁)
    (hcongr : ∀ s : ℂ, σ₀ < s.re → s ≠ 1 → Z₁ s = Z₂ s) : HasAtMostSimplePoleAtOne σ₀ Z₂ := by
  rcases hZ₁ with ⟨G, hG, hEq⟩
  refine ⟨G, hG, fun s hs hne ↦ ?_⟩
  rw [← hcongr s hs hne]
  exact hEq s hs hne

/-- Every function holomorphic on `{s : ℂ | σ₀ < s.re}` has at most a simple pole at `s = 1`. -/
theorem HasAtMostSimplePoleAtOne.of_differentiableOn {σ₀ : ℝ} {Z : ℂ → ℂ}
    (hZ : DifferentiableOn ℂ Z {s : ℂ | σ₀ < s.re}) : HasAtMostSimplePoleAtOne σ₀ Z :=
  ⟨fun s ↦ (s - 1) * Z s, (differentiableOn_id.sub_const (1 : ℂ)).mul hZ, fun _ _ _ ↦ rfl⟩

/-- The identically zero function has at most a simple pole at `s = 1` on any half-plane. -/
theorem HasAtMostSimplePoleAtOne.zero (σ₀ : ℝ) : HasAtMostSimplePoleAtOne σ₀ (0 : ℂ → ℂ) :=
  HasAtMostSimplePoleAtOne.of_differentiableOn (differentiableOn_const 0)

/-- Any constant function has at most a simple pole at `s = 1` on any half-plane. -/
theorem HasAtMostSimplePoleAtOne.const (σ₀ : ℝ) (c : ℂ) :
    HasAtMostSimplePoleAtOne σ₀ (fun _ ↦ c) :=
  HasAtMostSimplePoleAtOne.of_differentiableOn (differentiableOn_const c)

/-- Closure of `HasAtMostSimplePoleAtOne` under negation. -/
theorem HasAtMostSimplePoleAtOne.neg {σ₀ : ℝ} {Z : ℂ → ℂ}
    (hZ : HasAtMostSimplePoleAtOne σ₀ Z) : HasAtMostSimplePoleAtOne σ₀ (fun s ↦ -Z s) := by
  rcases hZ with ⟨G, hG, hEq⟩
  refine ⟨fun s ↦ -G s, hG.neg, fun s hs hne ↦ ?_⟩
  rw [mul_neg, hEq s hs hne]

/-- Closure of `HasAtMostSimplePoleAtOne` under pointwise addition. -/
theorem HasAtMostSimplePoleAtOne.add {σ₀ : ℝ} {Z₁ Z₂ : ℂ → ℂ}
    (hZ₁ : HasAtMostSimplePoleAtOne σ₀ Z₁) (hZ₂ : HasAtMostSimplePoleAtOne σ₀ Z₂) :
    HasAtMostSimplePoleAtOne σ₀ (fun s ↦ Z₁ s + Z₂ s) := by
  rcases hZ₁ with ⟨G₁, hG₁, hEq₁⟩
  rcases hZ₂ with ⟨G₂, hG₂, hEq₂⟩
  refine ⟨fun s ↦ G₁ s + G₂ s, hG₁.add hG₂, fun s hs hne ↦ ?_⟩
  rw [mul_add, hEq₁ s hs hne, hEq₂ s hs hne]

/-- Closure of `HasAtMostSimplePoleAtOne` under pointwise subtraction. -/
theorem HasAtMostSimplePoleAtOne.sub {σ₀ : ℝ} {Z₁ Z₂ : ℂ → ℂ}
    (hZ₁ : HasAtMostSimplePoleAtOne σ₀ Z₁) (hZ₂ : HasAtMostSimplePoleAtOne σ₀ Z₂) :
    HasAtMostSimplePoleAtOne σ₀ (fun s ↦ Z₁ s - Z₂ s) := by
  simpa only [sub_eq_add_neg] using hZ₁.add hZ₂.neg

/-- Closure of `HasAtMostSimplePoleAtOne` under scalar multiplication by a constant. -/
theorem HasAtMostSimplePoleAtOne.const_mul {σ₀ : ℝ} (c : ℂ) {Z : ℂ → ℂ}
    (hZ : HasAtMostSimplePoleAtOne σ₀ Z) : HasAtMostSimplePoleAtOne σ₀ (fun s ↦ c * Z s) := by
  rcases hZ with ⟨G, hG, hEq⟩
  refine ⟨fun s ↦ c * G s, hG.const_mul c, fun s hs hne ↦ ?_⟩
  rw [← mul_assoc, mul_comm (s - 1) c, mul_assoc, hEq s hs hne]

/-- Closure of `HasAtMostSimplePoleAtOne` under left multiplication by a holomorphic factor `M`. -/
theorem HasAtMostSimplePoleAtOne.mul_holomorphic {σ₀ : ℝ} {M Z : ℂ → ℂ}
    (hM : DifferentiableOn ℂ M {s : ℂ | σ₀ < s.re}) (hZ : HasAtMostSimplePoleAtOne σ₀ Z) :
    HasAtMostSimplePoleAtOne σ₀ (fun s ↦ M s * Z s) := by
  rcases hZ with ⟨G, hG, hEq⟩
  refine ⟨fun s ↦ M s * G s, hM.mul hG, fun s hs hne ↦ ?_⟩
  calc
    (s - 1) * (M s * Z s) = M s * ((s - 1) * Z s) := by ring
    _ = M s * G s := by rw [hEq s hs hne]

/-- Closure of `HasAtMostSimplePoleAtOne` under right multiplication by a holomorphic factor `M`. -/
theorem HasAtMostSimplePoleAtOne.holomorphic_mul {σ₀ : ℝ} {Z M : ℂ → ℂ}
    (hZ : HasAtMostSimplePoleAtOne σ₀ Z) (hM : DifferentiableOn ℂ M {s : ℂ | σ₀ < s.re}) :
    HasAtMostSimplePoleAtOne σ₀ (fun s ↦ Z s * M s) :=
  (HasAtMostSimplePoleAtOne.mul_holomorphic hM hZ).congr_away_one fun s _ _ ↦ mul_comm (M s) (Z s)

/-- Any function satisfying `HasAtMostSimplePoleAtOne σ₀ Z` is complex differentiable at every
point `s ≠ 1` in `{s : ℂ | σ₀ < s.re}`. -/
theorem HasAtMostSimplePoleAtOne.differentiableAt_of_ne_one {σ₀ : ℝ} {Z : ℂ → ℂ}
    (hZ : HasAtMostSimplePoleAtOne σ₀ Z) {s : ℂ} (hs : σ₀ < s.re) (hne : s ≠ 1) :
    DifferentiableAt ℂ Z s := by
  rcases hZ with ⟨G, hG, hEq⟩
  have hmem : ({w : ℂ | σ₀ < w.re} ∩ {1}ᶜ) ∈ 𝓝 s :=
    ((isOpen_halfPlane σ₀).inter isOpen_compl_singleton).mem_nhds ⟨hs, hne⟩
  have hG_at : DifferentiableAt ℂ G s := hG.differentiableAt ((isOpen_halfPlane σ₀).mem_nhds hs)
  have hdiv : DifferentiableAt ℂ (fun w ↦ (w - 1)⁻¹ * G w) s :=
    ((differentiableAt_id.sub_const (1 : ℂ)).inv (sub_ne_zero.mpr hne)).mul hG_at
  refine hdiv.congr_of_eventuallyEq ?_
  filter_upwards [hmem] with w hw
  rw [← hEq w hw.1 hw.2, inv_mul_cancel_left₀ (sub_ne_zero.mpr hw.2)]

/-- Any function satisfying `HasAtMostSimplePoleAtOne σ₀ Z` is holomorphic on the punctured
half-plane `{s : ℂ | σ₀ < s.re} \ {1}`. -/
theorem HasAtMostSimplePoleAtOne.differentiableOn_sdiff_one {σ₀ : ℝ} {Z : ℂ → ℂ}
    (hZ : HasAtMostSimplePoleAtOne σ₀ Z) : DifferentiableOn ℂ Z ({s : ℂ | σ₀ < s.re} \ {1}) :=
  fun _ hs ↦ (hZ.differentiableAt_of_ne_one hs.1 hs.2).differentiableWithinAt

/-- When `σ₀ < 1`, any holomorphic witness `G` for `HasAtMostSimplePoleAtOne σ₀ Z` recovers the
canonical residue at `s = 1` as the punctured limit of `(s - 1) * Z s`. -/
theorem HasAtMostSimplePoleAtOne.tendsto_sub_one_mul_witness {σ₀ : ℝ} {Z G : ℂ → ℂ}
    (hσ₀ : σ₀ < 1) (hG : DifferentiableOn ℂ G {s : ℂ | σ₀ < s.re})
    (hEq : ∀ s : ℂ, σ₀ < s.re → s ≠ 1 → (s - 1) * Z s = G s) :
    Tendsto (fun s ↦ (s - 1) * Z s) (𝓝[≠] (1 : ℂ)) (𝓝 (G 1)) := by
  have hcont : ContinuousAt G 1 := (hG.differentiableAt (halfPlane_mem_nhds_one hσ₀)).continuousAt
  refine (hcont.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [mem_nhdsWithin_of_mem_nhds (halfPlane_mem_nhds_one hσ₀),
    self_mem_nhdsWithin] with s hs hne
  exact (hEq s hs hne).symm

/-- Uniqueness of the holomorphic simple-pole witness on `{s : ℂ | σ₀ < s.re}` when `σ₀ < 1`. -/
theorem HasAtMostSimplePoleAtOne.witness_eqOn_of_lt_one {σ₀ : ℝ} {Z G₁ G₂ : ℂ → ℂ}
    (hσ₀ : σ₀ < 1) (hG₁ : DifferentiableOn ℂ G₁ {s : ℂ | σ₀ < s.re})
    (hEq₁ : ∀ s : ℂ, σ₀ < s.re → s ≠ 1 → (s - 1) * Z s = G₁ s)
    (hG₂ : DifferentiableOn ℂ G₂ {s : ℂ | σ₀ < s.re})
    (hEq₂ : ∀ s : ℂ, σ₀ < s.re → s ≠ 1 → (s - 1) * Z s = G₂ s) :
    EqOn G₁ G₂ {s : ℂ | σ₀ < s.re} := by
  intro s hs
  rcases eq_or_ne s 1 with rfl | hne
  · exact tendsto_nhds_unique
      (HasAtMostSimplePoleAtOne.tendsto_sub_one_mul_witness hσ₀ hG₁ hEq₁)
      (HasAtMostSimplePoleAtOne.tendsto_sub_one_mul_witness hσ₀ hG₂ hEq₂)
  · rw [← hEq₁ s hs hne, hEq₂ s hs hne]

/-- Along `σ → 1⁺`, `(σ - 1) * Z σ` is bounded in norm on `(1, 1 + δ)` when `σ₀ < 1`. -/
theorem HasAtMostSimplePoleAtOne.exists_bdd_norm_sub_one_mul {σ₀ : ℝ} {Z : ℂ → ℂ}
    (hσ₀ : σ₀ < 1) (hZ : HasAtMostSimplePoleAtOne σ₀ Z) :
    ∃ δ > 0, ∃ B : ℝ, 0 ≤ B ∧ ∀ σ : ℝ, 1 < σ → σ < 1 + δ → ‖((σ : ℂ) - 1) * Z σ‖ ≤ B := by
  rcases hZ with ⟨G, hG, hEq⟩
  have hcont : ContinuousAt G 1 := (hG.differentiableAt (halfPlane_mem_nhds_one hσ₀)).continuousAt
  have hmem : {s : ℂ | ‖G s‖ < ‖G 1‖ + 1} ∈ 𝓝 (1 : ℂ) :=
    hcont.norm.tendsto.eventually (Iio_mem_nhds (lt_add_one ‖G 1‖))
  rcases Metric.mem_nhds_iff.mp hmem with ⟨δ, hδ, hball⟩
  refine ⟨δ, hδ, ‖G 1‖ + 1, by positivity, fun σ h1 hσδ ↦ ?_⟩
  have hdist : (σ : ℂ) ∈ Metric.ball (1 : ℂ) δ := by
    rw [Metric.mem_ball, Complex.dist_eq, ← Complex.ofReal_one, ← Complex.ofReal_sub,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos (sub_pos.mpr h1)]
    linarith
  rw [hEq (σ : ℂ) (by simpa using lt_trans hσ₀ h1) (by exact_mod_cast h1.ne')]
  exact (hball hdist).le

/-! ### Partial Riemann zeta functions away from finite prime sets -/

/-- Finite product $\prod_{p \in S,\, p \text{ prime}} (1 - p^{-s})$ of inverse Euler factors. -/
noncomputable def eulerFactorAway (S : Finset ℕ) (s : ℂ) : ℂ :=
  ∏ p ∈ S.filter Nat.Prime, (1 - (p : ℂ) ^ (-s))

/-- Partial Riemann zeta function $\zeta^S(s) = \prod_{p \in S,\, p\text{ prime}} (1 - p^{-s})
\zeta(s)$ away from primes in `S`. -/
noncomputable def zetaEulerAway (S : Finset ℕ) (s : ℂ) : ℂ :=
  (∏ p ∈ S.filter Nat.Prime, (1 - (p : ℂ) ^ (-s))) * riemannZeta s

/-- Level-`N` partial Riemann zeta function away from prime divisors of `N`. -/
noncomputable def riemannZetaAway (N : ℕ) (s : ℂ) : ℂ := zetaEulerAway N.primeFactors s

/-- On the empty set of primes, `eulerFactorAway ∅` is identically `1`. -/
@[scoped simp]
theorem eulerFactorAway_empty (s : ℂ) : eulerFactorAway ∅ s = 1 := by simp [eulerFactorAway]

/-- On the empty set of primes, `zetaEulerAway ∅` coincides with `riemannZeta`. -/
@[scoped simp]
theorem zetaEulerAway_empty (s : ℂ) : zetaEulerAway ∅ s = riemannZeta s := by simp [zetaEulerAway]

/-- Factorization `zetaEulerAway S s = eulerFactorAway S s * riemannZeta s`. -/
theorem zetaEulerAway_eq_eulerFactorAway_mul (S : Finset ℕ) (s : ℂ) :
    zetaEulerAway S s = eulerFactorAway S s * riemannZeta s := rfl

private lemma differentiable_one_sub_prime_cpow_neg {p : ℕ} (hp : Nat.Prime p) :
    Differentiable ℂ (fun s : ℂ ↦ 1 - (p : ℂ) ^ (-s)) :=
  (differentiable_const (1 : ℂ)).sub
    (differentiable_id.neg.const_cpow (Or.inl (Nat.cast_ne_zero.mpr hp.ne_zero)))

private lemma differentiable_eulerProd (T : Finset ℕ) (hT : ∀ p ∈ T, Nat.Prime p) :
    Differentiable ℂ (fun s : ℂ ↦ ∏ p ∈ T, (1 - (p : ℂ) ^ (-s))) := by
  induction T using Finset.cons_induction with
  | empty =>
    simpa only [Finset.prod_empty] using differentiable_const (1 : ℂ)
  | cons p R hpR ih =>
    have hp : Nat.Prime p := hT p (Finset.mem_cons_self p R)
    have hR := ih fun q hq ↦ hT q (Finset.mem_cons.mpr (Or.inr hq))
    intro s
    simp only [Finset.prod_cons]
    exact (differentiable_one_sub_prime_cpow_neg hp s).mul (hR s)

/-- For any finite set `S : Finset ℕ`, `eulerFactorAway S` is an entire function on `ℂ`. -/
theorem differentiable_eulerFactorAway (S : Finset ℕ) : Differentiable ℂ (eulerFactorAway S) :=
  differentiable_eulerProd (S.filter Nat.Prime) fun _ hp ↦ (Finset.mem_filter.mp hp).2

/-- Every finite Euler factor `eulerFactorAway S s` is nonzero on `{s : ℂ | 0 < s.re}`. -/
theorem eulerFactorAway_ne_zero_of_pos_re (S : Finset ℕ) {s : ℂ} (hs : 0 < s.re) :
    eulerFactorAway S s ≠ 0 := by
  unfold eulerFactorAway
  refine Finset.prod_ne_zero_iff.mpr fun p hp ↦ ?_
  have hprime : Nat.Prime p := (Finset.mem_filter.mp hp).2
  have hnorm_lt : ‖(p : ℂ) ^ (-s)‖ < 1 := by
    rw [Complex.norm_natCast_cpow_of_pos hprime.pos (-s), Complex.neg_re,
      Real.rpow_neg p.cast_nonneg]
    exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow (Nat.one_lt_cast.mpr hprime.one_lt) hs)
  intro hsub
  rw [(sub_eq_zero.mp hsub).symm, norm_one] at hnorm_lt
  exact lt_irrefl (1 : ℝ) hnorm_lt

/-- At `s = 1`, `eulerFactorAway S 1` is strictly nonzero. -/
theorem eulerFactorAway_one_ne_zero (S : Finset ℕ) : eulerFactorAway S 1 ≠ 0 :=
  eulerFactorAway_ne_zero_of_pos_re S (by simp)

/-- Extending `s ↦ (s - 1) * riemannZeta s` by `1` at `s = 1` yields an entire function on `ℂ`. -/
theorem differentiable_update_sub_one_mul_riemannZeta :
    Differentiable ℂ (Function.update (fun s : ℂ ↦ (s - 1) * riemannZeta s) 1 1) := by
  rw [← differentiableOn_univ]
  refine (Complex.differentiableOn_compl_singleton_and_continuousAt_iff
      (c := (1 : ℂ)) univ_mem).mp ⟨?_, ?_⟩
  · intro s hs
    have hdiff : DifferentiableAt ℂ (fun w : ℂ ↦ (w - 1) * riemannZeta w) s :=
      (differentiableAt_id.sub_const (1 : ℂ)).mul (differentiableAt_riemannZeta hs.2)
    refine (hdiff.congr_of_eventuallyEq ?_).differentiableWithinAt
    filter_upwards [isOpen_ne.mem_nhds hs.2] with w hw
    exact Function.update_of_ne hw 1 (fun z : ℂ ↦ (z - 1) * riemannZeta z)
  · rw [continuousAt_update_same]
    exact riemannZeta_residue_one

/-- `riemannZeta` satisfies `HasAtMostSimplePoleAtOne σ₀ riemannZeta` for every `σ₀ : ℝ`. -/
theorem hasAtMostSimplePoleAtOne_riemannZeta (σ₀ : ℝ) :
    HasAtMostSimplePoleAtOne σ₀ riemannZeta :=
  ⟨Function.update (fun s : ℂ ↦ (s - 1) * riemannZeta s) 1 1,
    differentiable_update_sub_one_mul_riemannZeta.differentiableOn,
    fun _ _ hne ↦ (Function.update_of_ne hne 1 (fun z : ℂ ↦ (z - 1) * riemannZeta z)).symm⟩

/-- For every `S : Finset ℕ` and `σ₀ : ℝ`, `zetaEulerAway S` has at most a simple pole at `1`. -/
theorem hasAtMostSimplePoleAtOne_riemannZetaAway (S : Finset ℕ) (σ₀ : ℝ) :
    HasAtMostSimplePoleAtOne σ₀ (zetaEulerAway S) :=
  HasAtMostSimplePoleAtOne.mul_holomorphic
    (differentiable_eulerFactorAway S).differentiableOn
    (hasAtMostSimplePoleAtOne_riemannZeta σ₀)

/-- Level-`N` specialization: `riemannZetaAway N` has at most a simple pole at `s = 1`. -/
theorem hasAtMostSimplePoleAtOne_riemannZetaAway_nat (N : ℕ) (σ₀ : ℝ) :
    HasAtMostSimplePoleAtOne σ₀ (riemannZetaAway N) :=
  hasAtMostSimplePoleAtOne_riemannZetaAway N.primeFactors σ₀

/-- Residue limit `(s - 1) * zetaEulerAway S s → eulerFactorAway S 1` as `s → 1` (`s ≠ 1`). -/
theorem tendsto_sub_one_mul_zetaEulerAway (S : Finset ℕ) :
    Tendsto (fun s : ℂ ↦ (s - 1) * zetaEulerAway S s)
      (𝓝[≠] (1 : ℂ)) (𝓝 (eulerFactorAway S 1)) := by
  have heul : Tendsto (eulerFactorAway S) (𝓝[≠] (1 : ℂ)) (𝓝 (eulerFactorAway S 1)) :=
    (differentiable_eulerFactorAway S 1).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hmul := heul.mul riemannZeta_residue_one
  rw [mul_one] at hmul
  refine hmul.congr fun s ↦ ?_
  unfold zetaEulerAway eulerFactorAway
  ring

/-! ### Quadruple pole-zero cancellation via complex `dslope` -/

/-- Pairwise pole-zero cancellation: if `(s - 1) * Z s = G s` away from `1` with `G` holomorphic
on `{s | σ₀ < s.re}` (`σ₀ < 1`), and `F` is holomorphic on `{s | σ₀ < s.re}` with `F 1 = 0`, then
`s ↦ G s * dslope F 1 s` is holomorphic on `{s | σ₀ < s.re}` and equals `Z s * F s` for `s ≠ 1`. -/
theorem differentiableOn_mul_dslope_of_zero {σ₀ : ℝ} {Z G F : ℂ → ℂ}
    (hσ₀ : σ₀ < 1) (hG : DifferentiableOn ℂ G {s : ℂ | σ₀ < s.re})
    (hEq : ∀ s : ℂ, σ₀ < s.re → s ≠ 1 → (s - 1) * Z s = G s)
    (hF : DifferentiableOn ℂ F {s : ℂ | σ₀ < s.re}) (hz : F 1 = 0) :
    DifferentiableOn ℂ (fun s ↦ G s * dslope F 1 s) {s : ℂ | σ₀ < s.re} ∧
      ∀ s : ℂ, σ₀ < s.re → s ≠ 1 → G s * dslope F 1 s = Z s * F s := by
  have hdF : DifferentiableOn ℂ (dslope F 1) {s : ℂ | σ₀ < s.re} :=
    (Complex.differentiableOn_dslope (halfPlane_mem_nhds_one hσ₀)).mpr hF
  refine ⟨hG.mul hdF, fun s hs hne ↦ ?_⟩
  have hsubF : (s - 1) * dslope F 1 s = F s := by
    simpa only [smul_eq_mul] using sub_smul_dslope_of_zero hz s
  calc
    G s * dslope F 1 s = ((s - 1) * Z s) * dslope F 1 s := by rw [← hEq s hs hne]
    _ = Z s * ((s - 1) * dslope F 1 s) := by ring
    _ = Z s * F s := by rw [hsubF]

/-- Explicit holomorphic quadruple witness `G₁ s * G₂ s * dslope Fpos 1 s * dslope Fneg 1 s`
cancelling two simple poles against two simple zeros at `s = 1` (Jacquet--Shalika, Section 3). -/
noncomputable def quadrupleDslopeExtension (G₁ G₂ Fpos Fneg : ℂ → ℂ) (s : ℂ) : ℂ :=
  G₁ s * G₂ s * dslope Fpos 1 s * dslope Fneg 1 s

/-- Value of `quadrupleDslopeExtension` at the removable-singularity point `s = 1`. -/
@[scoped simp]
theorem quadrupleDslopeExtension_apply_one (G₁ G₂ Fpos Fneg : ℂ → ℂ) :
    quadrupleDslopeExtension G₁ G₂ Fpos Fneg 1 =
      G₁ 1 * G₂ 1 * deriv Fpos 1 * deriv Fneg 1 := by
  simp [quadrupleDslopeExtension]

/-- Complex differentiability of `quadrupleDslopeExtension` across `{s : ℂ | σ₀ < s.re}` whenever
`σ₀ < 1` and `G₁, G₂, Fpos, Fneg` are complex differentiable on `{s : ℂ | σ₀ < s.re}`. -/
theorem differentiableOn_quadrupleDslopeExtension {σ₀ : ℝ} {G₁ G₂ Fpos Fneg : ℂ → ℂ}
    (hσ₀ : σ₀ < 1) (hG₁ : DifferentiableOn ℂ G₁ {s : ℂ | σ₀ < s.re})
    (hG₂ : DifferentiableOn ℂ G₂ {s : ℂ | σ₀ < s.re})
    (hFpos : DifferentiableOn ℂ Fpos {s : ℂ | σ₀ < s.re})
    (hFneg : DifferentiableOn ℂ Fneg {s : ℂ | σ₀ < s.re}) :
    DifferentiableOn ℂ (quadrupleDslopeExtension G₁ G₂ Fpos Fneg) {s : ℂ | σ₀ < s.re} := by
  have hnhds := halfPlane_mem_nhds_one hσ₀
  exact ((hG₁.mul hG₂).mul ((Complex.differentiableOn_dslope hnhds).mpr hFpos)).mul
    ((Complex.differentiableOn_dslope hnhds).mpr hFneg)

/-- Away from `s = 1` on `{s : ℂ | σ₀ < s.re}`, `quadrupleDslopeExtension G₁ G₂ Fpos Fneg s`
coincides with `Z₁ s * Z₂ s * Fpos s * Fneg s` whenever `Fpos 1 = 0` and `Fneg 1 = 0`. -/
theorem quadrupleDslopeExtension_eq_quadruple_of_ne_one {σ₀ : ℝ}
    {Z₁ Z₂ G₁ G₂ Fpos Fneg : ℂ → ℂ}
    (hEq₁ : ∀ s : ℂ, σ₀ < s.re → s ≠ 1 → (s - 1) * Z₁ s = G₁ s)
    (hEq₂ : ∀ s : ℂ, σ₀ < s.re → s ≠ 1 → (s - 1) * Z₂ s = G₂ s)
    (hzpos : Fpos 1 = 0) (hzneg : Fneg 1 = 0) {s : ℂ} (hs : σ₀ < s.re) (hne : s ≠ 1) :
    quadrupleDslopeExtension G₁ G₂ Fpos Fneg s = Z₁ s * Z₂ s * Fpos s * Fneg s := by
  have hpos : (s - 1) * dslope Fpos 1 s = Fpos s := by
    simpa only [smul_eq_mul] using sub_smul_dslope_of_zero hzpos s
  have hneg : (s - 1) * dslope Fneg 1 s = Fneg s := by
    simpa only [smul_eq_mul] using sub_smul_dslope_of_zero hzneg s
  unfold quadrupleDslopeExtension
  calc
    G₁ s * G₂ s * dslope Fpos 1 s * dslope Fneg 1 s
      = ((s - 1) * Z₁ s) * ((s - 1) * Z₂ s) * dslope Fpos 1 s * dslope Fneg 1 s := by
          rw [← hEq₁ s hs hne, ← hEq₂ s hs hne]
    _ = Z₁ s * Z₂ s * ((s - 1) * dslope Fpos 1 s) * ((s - 1) * dslope Fneg 1 s) := by ring
    _ = Z₁ s * Z₂ s * Fpos s * Fneg s := by rw [hpos, hneg]

/-- **Quadruple Pole-Zero Cancellation Theorem** (Jacquet--Shalika 1976, Section 3): if `Z₁` and
`Z₂` have at most simple poles at `s = 1` on `{s : ℂ | σ₀ < s.re}` (`σ₀ < 1`), and `Fpos, Fneg`
are holomorphic on `{s : ℂ | σ₀ < s.re}` with `Fpos 1 = 0` and `Fneg 1 = 0`, then
`Z₁ s * Z₂ s * Fpos s * Fneg s` extends to a function `H` holomorphic across `{s : ℂ | σ₀ < s.re}`
(and agreeing with the quadruple product for all `1 < s.re`). -/
theorem exists_holomorphic_quadruple_of_zeros {σ₀ : ℝ} {Z₁ Z₂ Fpos Fneg : ℂ → ℂ}
    (hσ₀ : σ₀ < 1) (hZ₁ : HasAtMostSimplePoleAtOne σ₀ Z₁)
    (hZ₂ : HasAtMostSimplePoleAtOne σ₀ Z₂)
    (hFpos : DifferentiableOn ℂ Fpos {s : ℂ | σ₀ < s.re})
    (hFneg : DifferentiableOn ℂ Fneg {s : ℂ | σ₀ < s.re})
    (hzpos : Fpos 1 = 0) (hzneg : Fneg 1 = 0) :
    ∃ H : ℂ → ℂ,
      DifferentiableOn ℂ H {s : ℂ | σ₀ < s.re} ∧
      (∀ s : ℂ, σ₀ < s.re → s ≠ 1 → H s = Z₁ s * Z₂ s * Fpos s * Fneg s) ∧
      (∀ s : ℂ, 1 < s.re → H s = Z₁ s * Z₂ s * Fpos s * Fneg s) := by
  rcases hZ₁ with ⟨G₁, hG₁, hEq₁⟩
  rcases hZ₂ with ⟨G₂, hG₂, hEq₂⟩
  refine ⟨quadrupleDslopeExtension G₁ G₂ Fpos Fneg,
    differentiableOn_quadrupleDslopeExtension hσ₀ hG₁ hG₂ hFpos hFneg, ?_, ?_⟩
  · intro s hs hne
    exact quadrupleDslopeExtension_eq_quadruple_of_ne_one hEq₁ hEq₂ hzpos hzneg hs hne
  · intro s hs1
    have hne : s ≠ 1 := by
      rintro rfl
      simp at hs1
    exact quadrupleDslopeExtension_eq_quadruple_of_ne_one hEq₁ hEq₂ hzpos hzneg
      (lt_trans hσ₀ hs1) hne

/-! ### Landau's theorem for nonnegative Dirichlet series on half-planes -/

private noncomputable def taylorDirichletTerm (A : ℕ → ℝ) (c σ : ℝ) (m k : ℕ) : ℝ :=
  if k = 0 then 0 else (m.factorial : ℝ)⁻¹ * (c - σ) ^ m * (Real.log k) ^ m * A k * (k : ℝ) ^ (-c)

private lemma taylorDirichletTerm_nonneg {A : ℕ → ℝ} (hA : ∀ k : ℕ, 1 ≤ k → 0 ≤ A k)
    {c σ : ℝ} (hσc : σ ≤ c) (m k : ℕ) : 0 ≤ taylorDirichletTerm A c σ m k := by
  unfold taylorDirichletTerm
  split_ifs with hk
  · exact le_rfl
  · have hsub : 0 ≤ c - σ := sub_nonneg.mpr hσc
    have hlog : 0 ≤ Real.log (k : ℝ) := Real.log_natCast_nonneg k
    have hAk : 0 ≤ A k := hA k (Nat.one_le_iff_ne_zero.mpr hk)
    have hrpow : 0 ≤ (k : ℝ) ^ (-c) := Real.rpow_nonneg k.cast_nonneg (-c)
    positivity

private lemma logMul_iter_real_apply (A : ℕ → ℝ) (m k : ℕ) :
    LSeries.logMul^[m] (fun n : ℕ ↦ (A n : ℂ)) k = (((Real.log k) ^ m * A k : ℝ) : ℂ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply', LSeries.logMul, ih, ← Complex.natCast_log, pow_succ']
    push_cast
    ring

private lemma ofReal_taylorDirichletTerm (A : ℕ → ℝ) (c σ : ℝ) (m k : ℕ) :
    ((taylorDirichletTerm A c σ m k : ℝ) : ℂ) =
      (m.factorial : ℂ)⁻¹ * ((σ : ℂ) - (c : ℂ)) ^ m * (-1 : ℂ) ^ m *
        LSeries.term (LSeries.logMul^[m] (fun n : ℕ ↦ (A n : ℂ))) (c : ℂ) k := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp [taylorDirichletTerm]
  · simp only [taylorDirichletTerm, hk, ↓reduceIte]
    have hpow : (k : ℂ) ^ (c : ℂ) = (((k : ℝ) ^ c : ℝ) : ℂ) := by
      rw [← Complex.ofReal_natCast k, Complex.ofReal_cpow k.cast_nonneg c]
    rw [LSeries.term_of_ne_zero hk, logMul_iter_real_apply, hpow, div_eq_mul_inv,
      ← Complex.ofReal_inv, ← Real.rpow_neg k.cast_nonneg c]
    have hneg_pow : ((σ : ℂ) - (c : ℂ)) ^ m * (-1 : ℂ) ^ m = (((c - σ) ^ m : ℝ) : ℂ) := by
      have hbase : ((σ : ℂ) - (c : ℂ)) * (-1 : ℂ) = ((c - σ : ℝ) : ℂ) := by
        push_cast
        ring
      rw [← mul_pow, hbase, Complex.ofReal_pow]
    calc
      (((m.factorial : ℝ)⁻¹ * (c - σ) ^ m * Real.log (k : ℝ) ^ m * A k * (k : ℝ) ^ (-c) : ℝ) : ℂ)
        = (m.factorial : ℂ)⁻¹ * (((c - σ) ^ m : ℝ) : ℂ) *
            (((Real.log (k : ℝ) ^ m * A k : ℝ) : ℂ) * (((k : ℝ) ^ (-c) : ℝ) : ℂ)) := by
            push_cast
            ring
      _ = (m.factorial : ℂ)⁻¹ * ((σ : ℂ) - (c : ℂ)) ^ m * (-1 : ℂ) ^ m *
            (((Real.log (k : ℝ) ^ m * A k : ℝ) : ℂ) * (((k : ℝ) ^ (-c) : ℝ) : ℂ)) := by
            rw [← hneg_pow]
            ring

private lemma tsum_taylorDirichletTerm_over_m (A : ℕ → ℝ) (c σ : ℝ) {k : ℕ} (hk : k ≠ 0) :
    (∑' m : ℕ, taylorDirichletTerm A c σ m k) = A k * (k : ℝ) ^ (-σ) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk)
  have hfun : (fun m : ℕ ↦ taylorDirichletTerm A c σ m k) =
      fun m : ℕ ↦ (((c - σ) * Real.log k) ^ m / (m.factorial : ℝ)) * (A k * (k : ℝ) ^ (-c)) := by
    ext m
    simp only [taylorDirichletTerm, hk, ↓reduceIte, mul_pow, div_eq_inv_mul]
    ring
  rw [hfun, tsum_mul_right]
  have hexp : HasSum (fun m : ℕ ↦ ((c - σ) * Real.log k) ^ m / (m.factorial : ℝ))
      (Real.exp ((c - σ) * Real.log k)) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp ((c - σ) * Real.log k)
  rw [hexp.tsum_eq, show Real.exp ((c - σ) * Real.log k) = (k : ℝ) ^ (c - σ) by
    rw [Real.rpow_def_of_pos hk_pos, mul_comm]]
  calc
    (k : ℝ) ^ (c - σ) * (A k * (k : ℝ) ^ (-c))
      = A k * ((k : ℝ) ^ (c - σ) * (k : ℝ) ^ (-c)) := by ring
    _ = A k * (k : ℝ) ^ ((c - σ) + (-c)) := by rw [← Real.rpow_add hk_pos]
    _ = A k * (k : ℝ) ^ (-σ) := by ring_nf

private lemma ball_subset_halfPlane (c σ₀ : ℝ) :
    Metric.ball (c : ℂ) (c - σ₀) ⊆ {s : ℂ | σ₀ < s.re} := by
  intro z hz
  rw [Metric.mem_ball, Complex.dist_eq] at hz
  have hre_diff : |(z - (c : ℂ)).re| ≤ ‖z - (c : ℂ)‖ := Complex.abs_re_le_norm (z - (c : ℂ))
  have h1 : c - z.re ≤ |(z - (c : ℂ)).re| := by
    rw [Complex.sub_re, Complex.ofReal_re, abs_sub_comm]
    exact le_abs_self (c - z.re)
  have hlt : c - z.re < c - σ₀ := lt_of_le_of_lt (le_trans h1 hre_diff) hz
  change σ₀ < z.re
  linarith

/-- **Core Taylor--Tonelli Ball Lemma**: if `A : ℕ → ℝ` has `0 ≤ A k` for `k ≥ 1`, its `LSeries`
converges absolutely at a real center `c` (`abscissaOfAbsConv < c`) and agrees on a neighborhood
of `(c : ℂ)` with a function `H` holomorphic on `Metric.ball (c : ℂ) r`, then for every real
`σ < c` with `c - σ < r`, the real Dirichlet series `∑ k, A k * k ^ (-σ)` is summable. -/
theorem summable_real_of_nonneg_taylor_ball {A : ℕ → ℝ} {c σ r : ℝ} {H : ℂ → ℂ}
    (hA : ∀ k : ℕ, 1 ≤ k → 0 ≤ A k)
    (hc_conv : LSeries.abscissaOfAbsConv (fun k : ℕ ↦ (A k : ℂ)) < c)
    (hσc : σ < c) (hcr : c - σ < r)
    (hH : DifferentiableOn ℂ H (Metric.ball (c : ℂ) r))
    (heq : H =ᶠ[𝓝 (c : ℂ)] LSeries (fun k : ℕ ↦ (A k : ℂ))) :
    Summable (fun k : ℕ ↦ A k * (k : ℝ) ^ (-σ)) := by
  have hz_mem : (σ : ℂ) ∈ Metric.ball (c : ℂ) r := by
    rw [Metric.mem_ball, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs, abs_of_neg (sub_lt_zero.mpr hσc), neg_sub]
    exact hcr
  have htaylor_H := Complex.hasSum_taylorSeries_on_ball hH hz_mem
  rcases Metric.mem_nhds_iff.mp heq with ⟨ε, hε, hball_eq⟩
  have hEqOn : EqOn H (LSeries (fun k : ℕ ↦ (A k : ℂ))) (Metric.ball (c : ℂ) ε) :=
    fun z hz ↦ hball_eq hz
  have hderiv_eq : ∀ m : ℕ,
      iteratedDeriv m H (c : ℂ) = iteratedDeriv m (LSeries (fun k : ℕ ↦ (A k : ℂ))) (c : ℂ) :=
    fun m ↦ hEqOn.iteratedDeriv_of_isOpen Metric.isOpen_ball m (Metric.mem_ball_self hε)
  have hc_re : LSeries.abscissaOfAbsConv (fun k : ℕ ↦ (A k : ℂ)) < (c : ℂ).re := by
    simpa using hc_conv
  have hrow_hasSum : ∀ m : ℕ,
      HasSum (fun k : ℕ ↦ taylorDirichletTerm A c σ m k)
        (((m.factorial : ℂ)⁻¹ • ((σ : ℂ) - (c : ℂ)) ^ m • iteratedDeriv m H (c : ℂ)).re) := by
    intro m
    have hm_conv : LSeries.abscissaOfAbsConv
        (LSeries.logMul^[m] (fun k : ℕ ↦ (A k : ℂ))) < (c : ℂ).re := by
      simpa only [LSeries.abscissaOfAbsConv_logPowMul] using hc_re
    have hm_sum : LSeriesSummable (LSeries.logMul^[m] (fun k : ℕ ↦ (A k : ℂ))) (c : ℂ) :=
      LSeriesSummable_of_abscissaOfAbsConv_lt_re hm_conv
    have hcmplx : HasSum (fun k : ℕ ↦ ((taylorDirichletTerm A c σ m k : ℝ) : ℂ))
        ((m.factorial : ℂ)⁻¹ * ((σ : ℂ) - (c : ℂ)) ^ m *
          ((-1 : ℂ) ^ m * LSeries (LSeries.logMul^[m] (fun k : ℕ ↦ (A k : ℂ))) (c : ℂ))) := by
      have hmul : HasSum
          (fun k : ℕ ↦ ((m.factorial : ℂ)⁻¹ * ((σ : ℂ) - (c : ℂ)) ^ m * (-1 : ℂ) ^ m) *
            LSeries.term (LSeries.logMul^[m] (fun n : ℕ ↦ (A n : ℂ))) (c : ℂ) k)
          (((m.factorial : ℂ)⁻¹ * ((σ : ℂ) - (c : ℂ)) ^ m * (-1 : ℂ) ^ m) *
            LSeries (LSeries.logMul^[m] (fun n : ℕ ↦ (A n : ℂ))) (c : ℂ)) :=
        hm_sum.LSeriesHasSum.const_smul
          ((m.factorial : ℂ)⁻¹ * ((σ : ℂ) - (c : ℂ)) ^ m * (-1 : ℂ) ^ m)
      have hcongr := hmul.congr_fun fun k ↦ ofReal_taylorDirichletTerm A c σ m k
      simpa only [mul_assoc] using hcongr
    rw [← LSeries_iteratedDeriv m hc_re, ← hderiv_eq m] at hcmplx
    simpa only [Function.comp_def, Complex.reCLM_apply, Complex.ofReal_re, smul_eq_mul,
      mul_assoc] using Complex.reCLM.hasSum hcmplx
  have houter_sum : Summable (fun m : ℕ ↦ ∑' k : ℕ, taylorDirichletTerm A c σ m k) :=
    ((Complex.reCLM.hasSum htaylor_H).summable).congr fun m ↦ (hrow_hasSum m).tsum_eq.symm
  have hB_nonneg : 0 ≤ (fun p : ℕ × ℕ ↦ taylorDirichletTerm A c σ p.1 p.2) :=
    fun p ↦ taylorDirichletTerm_nonneg hA hσc.le p.1 p.2
  have hprod_sum : Summable (fun p : ℕ × ℕ ↦ taylorDirichletTerm A c σ p.1 p.2) :=
    (summable_prod_of_nonneg hB_nonneg).mpr ⟨fun m ↦ (hrow_hasSum m).summable, houter_sum⟩
  have hswap_nonneg : 0 ≤ (fun p : ℕ × ℕ ↦ taylorDirichletTerm A c σ p.2 p.1) :=
    fun p ↦ taylorDirichletTerm_nonneg hA hσc.le p.2 p.1
  have hswap_sum : Summable (fun p : ℕ × ℕ ↦ taylorDirichletTerm A c σ p.2 p.1) :=
    (Equiv.prodComm ℕ ℕ).summable_iff.mpr hprod_sum
  have hcol_tsum : Summable (fun k : ℕ ↦ ∑' m : ℕ, taylorDirichletTerm A c σ m k) :=
    ((summable_prod_of_nonneg hswap_nonneg).mp hswap_sum).2
  rw [← summable_nat_add_iff 1] at hcol_tsum ⊢
  exact hcol_tsum.congr fun k ↦ tsum_taylorDirichletTerm_over_m A c σ (Nat.succ_ne_zero k)

/-- **Landau's Half-Plane Convergence Theorem** (E. Landau 1905): if a Dirichlet series with
nonnegative real coefficients `A k ≥ 0` (`k ≥ 1`) converges absolutely for all real `σ₁ > 1` and
agrees on `{s : ℂ | 1 < s.re}` with a function `H` complex differentiable on `{s : ℂ | σ₀ < s.re}`,
then `∑ k, A k * k ^ (-σ)` converges for every real `σ > σ₀`. -/
theorem summable_real_of_nonneg_lSeries_differentiableOn {A : ℕ → ℝ} {σ₀ σ : ℝ} {H : ℂ → ℂ}
    (hA : ∀ k : ℕ, 1 ≤ k → 0 ≤ A k)
    (hconv : ∀ σ₁ : ℝ, 1 < σ₁ → LSeriesSummable (fun k : ℕ ↦ (A k : ℂ)) σ₁)
    (hH : DifferentiableOn ℂ H {s : ℂ | σ₀ < s.re})
    (heq : ∀ s : ℂ, 1 < s.re → LSeries (fun k : ℕ ↦ (A k : ℂ)) s = H s)
    (hσ : σ₀ < σ) :
    Summable (fun k : ℕ ↦ A k * (k : ℝ) ^ (-σ)) := by
  let c : ℝ := max 2 (σ + 1)
  have habs_le : LSeries.abscissaOfAbsConv (fun k : ℕ ↦ (A k : ℂ)) ≤ (1 : ℝ) :=
    LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable hconv
  have h1c : 1 < c := lt_of_lt_of_le one_lt_two (le_max_left 2 (σ + 1))
  have hc_conv : LSeries.abscissaOfAbsConv (fun k : ℕ ↦ (A k : ℂ)) < c :=
    lt_of_le_of_lt habs_le (mod_cast h1c)
  have hσc : σ < c := lt_of_lt_of_le (lt_add_one σ) (le_max_right 2 (σ + 1))
  have hev : H =ᶠ[𝓝 (c : ℂ)] LSeries (fun k : ℕ ↦ (A k : ℂ)) := by
    filter_upwards [(isOpen_halfPlane 1).mem_nhds (by simpa using h1c)] with z hz
    exact (heq z hz).symm
  exact summable_real_of_nonneg_taylor_ball hA hc_conv hσc (sub_lt_sub_left hσ c)
    (hH.mono (ball_subset_halfPlane c σ₀)) hev

private lemma lSeriesSummable_of_summable_real_neg {A : ℕ → ℝ} {z : ℂ}
    (hA : ∀ k : ℕ, 1 ≤ k → 0 ≤ A k)
    (hsum : Summable (fun k : ℕ ↦ A k * (k : ℝ) ^ (-z.re))) :
    LSeriesSummable (fun k : ℕ ↦ (A k : ℂ)) z := by
  rw [LSeriesSummable, ← summable_norm_iff, ← summable_nat_add_iff 1]
  rw [← summable_nat_add_iff 1] at hsum
  refine hsum.congr fun k ↦ ?_
  have hAk : 0 ≤ A (k + 1) := hA (k + 1) (Nat.succ_le_succ (Nat.zero_le k))
  rw [LSeries.term_of_ne_zero (Nat.succ_ne_zero k), norm_div, Complex.norm_real,
    Real.norm_of_nonneg hAk, Complex.norm_natCast_cpow_of_pos (Nat.succ_pos k),
    div_eq_mul_inv, ← Real.rpow_neg (Nat.cast_nonneg (k + 1))]

/-- **Full Complex Half-Plane Landau Theorem**: under nonnegative coefficients `A k ≥ 0` (`k ≥ 1`)
and holomorphic continuation `H` across `{s : ℂ | σ₀ < s.re}` (`σ₀ < σ₁`), the abscissa of
absolute convergence satisfies `abscissaOfAbsConv ≤ σ₀`, `LSeries` converges absolutely at every
complex `z` with `σ₀ < z.re`, and `LSeries (fun k ↦ (A k : ℂ)) z = H z` holds throughout
`{z : ℂ | σ₀ < z.re}`. -/
theorem landau_summable_of_differentiableOn_halfPlane {A : ℕ → ℝ} {σ₀ σ₁ : ℝ} {H : ℂ → ℂ}
    (hA : ∀ k : ℕ, 1 ≤ k → 0 ≤ A k)
    (hconv : ∀ x : ℝ, σ₁ < x → LSeriesSummable (fun k : ℕ ↦ (A k : ℂ)) x)
    (hσ₀ : σ₀ < σ₁) (hH : DifferentiableOn ℂ H {s : ℂ | σ₀ < s.re})
    (heq : ∀ s : ℂ, σ₁ < s.re → LSeries (fun k : ℕ ↦ (A k : ℂ)) s = H s) :
    LSeries.abscissaOfAbsConv (fun k : ℕ ↦ (A k : ℂ)) ≤ σ₀ ∧
      ∀ z : ℂ, σ₀ < z.re →
        LSeriesSummable (fun k : ℕ ↦ (A k : ℂ)) z ∧
        LSeries (fun k : ℕ ↦ (A k : ℂ)) z = H z := by
  let a : ℕ → ℂ := fun k ↦ (A k : ℂ)
  have habs_σ₁ : LSeries.abscissaOfAbsConv a ≤ (σ₁ : ℝ) :=
    LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable hconv
  have hreal_sum : ∀ σ : ℝ, σ₀ < σ → Summable (fun k : ℕ ↦ A k * (k : ℝ) ^ (-σ)) := by
    intro σ hσ
    let c : ℝ := max (σ₁ + 1) (σ + 1)
    have hσ₁c : σ₁ < c := lt_of_lt_of_le (lt_add_one σ₁) (le_max_left (σ₁ + 1) (σ + 1))
    have hc_conv : LSeries.abscissaOfAbsConv a < c := lt_of_le_of_lt habs_σ₁ (mod_cast hσ₁c)
    have hσc : σ < c := lt_of_lt_of_le (lt_add_one σ) (le_max_right (σ₁ + 1) (σ + 1))
    have hev : H =ᶠ[𝓝 (c : ℂ)] LSeries a := by
      filter_upwards [(isOpen_halfPlane σ₁).mem_nhds (by simpa using hσ₁c)] with z hz
      exact (heq z hz).symm
    exact summable_real_of_nonneg_taylor_ball hA hc_conv hσc (sub_lt_sub_left hσ c)
      (hH.mono (ball_subset_halfPlane c σ₀)) hev
  have hcmplx_sum : ∀ z : ℂ, σ₀ < z.re → LSeriesSummable a z :=
    fun z hz ↦ lSeriesSummable_of_summable_real_neg hA (hreal_sum z.re hz)
  have habs_σ₀ : LSeries.abscissaOfAbsConv a ≤ (σ₀ : ℝ) :=
    LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable fun σ hσ ↦
      hcmplx_sum (σ : ℂ) (by simpa using hσ)
  refine ⟨habs_σ₀, fun z hz ↦ ⟨hcmplx_sum z hz, ?_⟩⟩
  have hU_open : IsOpen {s : ℂ | σ₀ < s.re} := isOpen_halfPlane σ₀
  have hL_ana : AnalyticOnNhd ℂ (LSeries a) {s : ℂ | σ₀ < s.re} :=
    ((LSeries_differentiableOn a).mono fun s hs ↦
      lt_of_le_of_lt habs_σ₀ (mod_cast hs)).analyticOnNhd hU_open
  have hH_ana : AnalyticOnNhd ℂ H {s : ℂ | σ₀ < s.re} := hH.analyticOnNhd hU_open
  have hconv_set : Convex ℝ {s : ℂ | σ₀ < s.re} :=
    convex_halfSpace_gt Complex.reLm.isLinear σ₀
  let z₀ : ℂ := ((σ₁ + 1 : ℝ) : ℂ)
  have hz₀_mem : z₀ ∈ {s : ℂ | σ₀ < s.re} := by
    change σ₀ < σ₁ + 1
    linarith
  have hz₀_gt : σ₁ < z₀.re := by simp [z₀]
  have hz₀_ev : LSeries a =ᶠ[𝓝 z₀] H := by
    filter_upwards [(isOpen_halfPlane σ₁).mem_nhds hz₀_gt] with w hw
    exact heq w hw
  exact hL_ana.eqOn_of_preconnected_of_eventuallyEq hH_ana hconv_set.isPreconnected
    hz₀_mem hz₀_ev hz

/-- **Landau's Local Real-Point Singularity Theorem**: if `A k ≥ 0` (`k ≥ 1`) and the abscissa of
absolute convergence of `LSeries (fun k ↦ (A k : ℂ))` is a finite real number `σc`, then no
function `g` complex differentiable on a neighborhood `U ∈ 𝓝 (σc : ℂ)` can agree with `LSeries`
on `{s ∈ U | σc < s.re}`. -/
theorem landau_not_differentiableOn_nhds_abscissa {A : ℕ → ℝ} {σc : ℝ}
    (hA : ∀ k : ℕ, 1 ≤ k → 0 ≤ A k)
    (habs : LSeries.abscissaOfAbsConv (fun k : ℕ ↦ (A k : ℂ)) = (σc : EReal)) :
    ¬ ∃ (U : Set ℂ) (g : ℂ → ℂ),
        U ∈ 𝓝 (σc : ℂ) ∧ DifferentiableOn ℂ g U ∧
        ∀ s ∈ U, σc < s.re → LSeries (fun k : ℕ ↦ (A k : ℂ)) s = g s := by
  rintro ⟨U, g, hU, hg, heq⟩
  rcases Metric.mem_nhds_iff.mp hU with ⟨ε, hε, hballU⟩
  set c : ℝ := σc + ε / 3 with hc_def
  set r : ℝ := 2 * ε / 3 with hr_def
  set σ : ℝ := σc - ε / 6 with hσ_def
  have hc_gt : σc < c := by linarith [hc_def]
  have hσc_lt : σ < c := by linarith [hc_def, hσ_def]
  have hcr : c - σ < r := by linarith [hc_def, hr_def, hσ_def]
  have hc_conv : LSeries.abscissaOfAbsConv (fun k : ℕ ↦ (A k : ℂ)) < c := by
    rw [habs]
    exact_mod_cast hc_gt
  have hball_sub : Metric.ball (c : ℂ) r ⊆ U := by
    refine Subset.trans (fun z hz ↦ ?_) hballU
    rw [Metric.mem_ball] at hz ⊢
    have hdist_c : dist (c : ℂ) (σc : ℂ) = ε / 3 := by
      rw [Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
        show c - σc = ε / 3 by linarith [hc_def], abs_of_pos (by positivity)]
    linarith [dist_triangle z (c : ℂ) (σc : ℂ), hr_def]
  have hev : g =ᶠ[𝓝 (c : ℂ)] LSeries (fun k : ℕ ↦ (A k : ℂ)) := by
    filter_upwards [Metric.ball_mem_nhds (c : ℂ) (by positivity : 0 < ε / 3)] with z hz
    have hzU : z ∈ U :=
      hball_sub (Metric.ball_subset_ball (by linarith [hr_def]) hz)
    have hzre : σc < z.re :=
      ball_subset_halfPlane c σc (by rwa [show c - σc = ε / 3 by linarith [hc_def]])
    exact (heq z hzU hzre).symm
  have hsum_σ : Summable (fun k : ℕ ↦ A k * (k : ℝ) ^ (-σ)) :=
    summable_real_of_nonneg_taylor_ball hA hc_conv hσc_lt hcr (hg.mono hball_sub) hev
  have hL_σ : LSeriesSummable (fun k : ℕ ↦ (A k : ℂ)) (σ : ℂ) :=
    lSeriesSummable_of_summable_real_neg hA (by simpa using hsum_σ)
  have hle : LSeries.abscissaOfAbsConv (fun k : ℕ ↦ (A k : ℂ)) ≤ (σ : ℝ) := by
    simpa using hL_σ.abscissaOfAbsConv_le
  rw [habs] at hle
  have hσ_le : σc ≤ σ := EReal.coe_le_coe_iff.mp hle
  linarith [hσ_def]

/-- Divergence criterion from polar blowup at `s = 1⁺`: if `A k ≥ 0` (`k ≥ 1`) and
`‖LSeries (fun k ↦ (A k : ℂ)) σ‖ → +∞` as `σ → 1⁺`, then `∑ k, A k * k ^ (-σc)` diverges for
every `σc < 1`. -/
theorem not_summable_of_tendsto_norm_lSeries_atTop {A : ℕ → ℝ} {σc : ℝ}
    (hA : ∀ k : ℕ, 1 ≤ k → 0 ≤ A k) (hσc : σc < 1)
    (htop : Tendsto (fun σ : ℝ ↦ ‖LSeries (fun k : ℕ ↦ (A k : ℂ)) σ‖) (𝓝[>] 1) atTop) :
    ¬ Summable (fun k : ℕ ↦ A k * (k : ℝ) ^ (-σc)) := by
  intro hsum
  have hL_σ : LSeriesSummable (fun k : ℕ ↦ (A k : ℂ)) (σc : ℂ) :=
    lSeriesSummable_of_summable_real_neg hA (by simpa using hsum)
  let M : ℝ := ∑' k : ℕ, ‖LSeries.term (fun n : ℕ ↦ (A n : ℂ)) (σc : ℂ) k‖
  have hbound : ∀ σ : ℝ, 1 < σ → ‖LSeries (fun k : ℕ ↦ (A k : ℂ)) σ‖ ≤ M := by
    intro σ h1
    have hre : (σc : ℂ).re ≤ (σ : ℂ).re := by simpa using (lt_trans hσc h1).le
    have hL_σ' : LSeriesSummable (fun k : ℕ ↦ (A k : ℂ)) (σ : ℂ) := hL_σ.of_re_le_re hre
    exact le_trans (norm_tsum_le_tsum_norm hL_σ'.norm)
      (Summable.tsum_le_tsum
        (LSeries.norm_term_le_of_re_le_re (fun n : ℕ ↦ (A n : ℂ)) hre) hL_σ'.norm hL_σ.norm)
  have hev_gt := htop.eventually_ge_atTop (M + 1)
  have hev_lt : ∀ᶠ σ : ℝ in 𝓝[>] 1, ‖LSeries (fun k : ℕ ↦ (A k : ℂ)) σ‖ ≤ M := by
    filter_upwards [self_mem_nhdsWithin] with σ hσ
    exact hbound σ hσ
  rcases (hev_gt.and hev_lt).exists with ⟨σ, hge, hle⟩
  linarith

/-! ### Master edge-line nonvanishing engine and Shahidi's `3 + 4 cos θ + cos(2θ) ≥ 0` method -/

private lemma differentiableOn_shift_imag {σ₀ : ℝ} {F : ℂ → ℂ} (c : ℝ)
    (hF : DifferentiableOn ℂ F {s : ℂ | σ₀ < s.re}) :
    DifferentiableOn ℂ (fun s : ℂ ↦ F (s + Complex.I * (c : ℂ))) {s : ℂ | σ₀ < s.re} :=
  hF.comp (differentiableOn_id.add (differentiableOn_const (Complex.I * (c : ℂ))))
    fun _ hs ↦ by simpa using hs

/-- **Master Edge-Line Nonvanishing Engine** (Jacquet--Shalika 1976, Section 3): suppose
`σ₀ < σc < 1`, `A : ℕ → ℝ` has `0 ≤ A k`, its Dirichlet series converges absolutely for `σ₁ > 1`
and diverges at `σc`, `Z₁` and `Z₂` have at most simple poles at `s = 1` on `{s | σ₀ < s.re}`,
and `L, Ldual` are holomorphic on `{s | σ₀ < s.re}` with conjugate symmetry
`Ldual (1 - I * t) = conj (L (1 + I * t))`. If on `{s | 1 < s.re}` we have
`LSeries (fun k ↦ (A k : ℂ)) s = Z₁ s * Z₂ s * L (s + I * t) * Ldual (s - I * t)`, then both
`L (1 + I * t) ≠ 0` and `Ldual (1 - I * t) ≠ 0`. -/
theorem edge_nonvanishing_of_landau_obstruction {σ₀ σc t : ℝ} {A : ℕ → ℝ}
    {Z₁ Z₂ L Ldual : ℂ → ℂ}
    (hσ₀ : σ₀ < σc) (hσc : σc < 1) (hA : ∀ k : ℕ, 0 ≤ A k)
    (hconv : ∀ σ₁ : ℝ, 1 < σ₁ → LSeriesSummable (fun k : ℕ ↦ (A k : ℂ)) σ₁)
    (hdiv : ¬ Summable (fun k : ℕ ↦ A k * (k : ℝ) ^ (-σc)))
    (hZ₁ : HasAtMostSimplePoleAtOne σ₀ Z₁) (hZ₂ : HasAtMostSimplePoleAtOne σ₀ Z₂)
    (hL : DifferentiableOn ℂ L {s : ℂ | σ₀ < s.re})
    (hLdual : DifferentiableOn ℂ Ldual {s : ℂ | σ₀ < s.re})
    (hsym : Ldual (1 - Complex.I * (t : ℂ)) = starRingEnd ℂ (L (1 + Complex.I * (t : ℂ))))
    (heq : ∀ s : ℂ, 1 < s.re →
      LSeries (fun k : ℕ ↦ (A k : ℂ)) s =
        Z₁ s * Z₂ s * L (s + Complex.I * (t : ℂ)) * Ldual (s - Complex.I * (t : ℂ))) :
    L (1 + Complex.I * (t : ℂ)) ≠ 0 ∧ Ldual (1 - Complex.I * (t : ℂ)) ≠ 0 := by
  have hL_ne : L (1 + Complex.I * (t : ℂ)) ≠ 0 := by
    intro hzero
    have hdual_zero : Ldual (1 - Complex.I * (t : ℂ)) = 0 := by
      rw [hsym, hzero, map_zero]
    have hFpos := differentiableOn_shift_imag t hL
    have hFneg : DifferentiableOn ℂ (fun s : ℂ ↦ Ldual (s - Complex.I * (t : ℂ)))
        {s : ℂ | σ₀ < s.re} :=
      (differentiableOn_shift_imag (-t) hLdual).congr fun s _ ↦ by
        rw [Complex.ofReal_neg, mul_neg, sub_eq_add_neg]
    rcases exists_holomorphic_quadruple_of_zeros (lt_trans hσ₀ hσc) hZ₁ hZ₂
        hFpos hFneg hzero hdual_zero with ⟨H, hH_diff, _, hH_eq⟩
    exact hdiv (summable_real_of_nonneg_lSeries_differentiableOn
      (fun k _ ↦ hA k) hconv hH_diff (fun s hs ↦ (heq s hs).trans (hH_eq s hs).symm) hσ₀)
  refine ⟨hL_ne, ?_⟩
  rw [hsym]
  exact (map_ne_zero (starRingEnd ℂ)).mpr hL_ne

/-- Abscissa-of-convergence formulation of Jacquet--Shalika edge nonvanishing via `LSeriesHasSum`:
if `σ₀ < abscissaOfAbsConv (fun k ↦ (A k : ℂ))` and `LSeriesHasSum` equates the nonnegative
Dirichlet series to `Z₁ s * Z₂ s * L (s + I * t) * Ldual (s - I * t)` for all `1 < s.re`, then
`L (1 + I * t) ≠ 0` and `Ldual (1 - I * t) ≠ 0`. -/
theorem edge_nonvanishing_of_quadruple_positivity {σ₀ t : ℝ} {A : ℕ → ℝ}
    {Z₁ Z₂ L Ldual : ℂ → ℂ}
    (hA : ∀ k : ℕ, 0 ≤ A k)
    (habs : (σ₀ : EReal) < LSeries.abscissaOfAbsConv (fun k : ℕ ↦ (A k : ℂ)))
    (hZ₁ : HasAtMostSimplePoleAtOne σ₀ Z₁) (hZ₂ : HasAtMostSimplePoleAtOne σ₀ Z₂)
    (hL : DifferentiableOn ℂ L {s : ℂ | σ₀ < s.re})
    (hLdual : DifferentiableOn ℂ Ldual {s : ℂ | σ₀ < s.re})
    (hsym : Ldual (1 - Complex.I * (t : ℂ)) = starRingEnd ℂ (L (1 + Complex.I * (t : ℂ))))
    (hhasSum : ∀ s : ℂ, 1 < s.re →
      LSeriesHasSum (fun k : ℕ ↦ (A k : ℂ)) s
        (Z₁ s * Z₂ s * L (s + Complex.I * (t : ℂ)) * Ldual (s - Complex.I * (t : ℂ)))) :
    L (1 + Complex.I * (t : ℂ)) ≠ 0 ∧ Ldual (1 - Complex.I * (t : ℂ)) ≠ 0 := by
  have hconv : ∀ σ₁ : ℝ, 1 < σ₁ → LSeriesSummable (fun k : ℕ ↦ (A k : ℂ)) σ₁ :=
    fun σ₁ h1 ↦ (hhasSum (σ₁ : ℂ) (by simpa using h1)).LSeriesSummable
  have habs_le_one : LSeries.abscissaOfAbsConv (fun k : ℕ ↦ (A k : ℂ)) ≤ (1 : EReal) :=
    LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable hconv
  obtain ⟨x, hx_gt, hx_lt⟩ := EReal.exists_between_coe_real habs
  have hx_lt_one : x < 1 := EReal.coe_lt_coe_iff.mp (lt_of_lt_of_le hx_lt habs_le_one)
  have hx_gt_σ₀ : σ₀ < x := EReal.coe_lt_coe_iff.mp hx_gt
  have hdiv : ¬ Summable (fun k : ℕ ↦ A k * (k : ℝ) ^ (-x)) := by
    intro hsum
    have hL_x : LSeriesSummable (fun k : ℕ ↦ (A k : ℂ)) (x : ℂ) :=
      lSeriesSummable_of_summable_real_neg (fun k _ ↦ hA k) (by simpa using hsum)
    have hle : LSeries.abscissaOfAbsConv (fun k : ℕ ↦ (A k : ℂ)) ≤ (x : EReal) := by
      simpa using hL_x.abscissaOfAbsConv_le
    exact (lt_of_lt_of_le hx_lt hle).false
  exact edge_nonvanishing_of_landau_obstruction hx_gt_σ₀ hx_lt_one hA hconv hdiv hZ₁ hZ₂
    hL hLdual hsym (fun s hs ↦ (hhasSum s hs).LSeries_eq)

/-- Self-dual / Schwarz-reflection specialization: if `L (1 - I * t) = conj (L (1 + I * t))`,
Landau's half-plane obstruction yields `L (1 + I * t) ≠ 0`. -/
theorem edge_nonvanishing_selfDual_of_landau_obstruction {σ₀ σc t : ℝ} {A : ℕ → ℝ}
    {Z₁ Z₂ L : ℂ → ℂ}
    (hσ₀ : σ₀ < σc) (hσc : σc < 1) (hA : ∀ k : ℕ, 0 ≤ A k)
    (hconv : ∀ σ₁ : ℝ, 1 < σ₁ → LSeriesSummable (fun k : ℕ ↦ (A k : ℂ)) σ₁)
    (hdiv : ¬ Summable (fun k : ℕ ↦ A k * (k : ℝ) ^ (-σc)))
    (hZ₁ : HasAtMostSimplePoleAtOne σ₀ Z₁) (hZ₂ : HasAtMostSimplePoleAtOne σ₀ Z₂)
    (hL : DifferentiableOn ℂ L {s : ℂ | σ₀ < s.re})
    (hrefl : L (1 - Complex.I * (t : ℂ)) = starRingEnd ℂ (L (1 + Complex.I * (t : ℂ))))
    (heq : ∀ s : ℂ, 1 < s.re →
      LSeries (fun k : ℕ ↦ (A k : ℂ)) s =
        Z₁ s * Z₂ s * L (s + Complex.I * (t : ℂ)) * L (s - Complex.I * (t : ℂ))) :
    L (1 + Complex.I * (t : ℂ)) ≠ 0 :=
  (edge_nonvanishing_of_landau_obstruction hσ₀ hσc hA hconv hdiv hZ₁ hZ₂ hL hL hrefl heq).1

/-- The Hadamard--de la Vallee Poussin--Shahidi trigonometric kernel
`3 + 4 * cos θ + cos (2 * θ)`. -/
noncomputable def shahidiTrigKernel (θ : ℝ) : ℝ :=
  3 + 4 * Real.cos θ + Real.cos (2 * θ)

/-- Exact square factorization `3 + 4 * cos θ + cos (2 * θ) = 2 * (1 + cos θ) ^ 2`. -/
theorem shahidi_trig_eq_two_mul_sq (θ : ℝ) :
    3 + 4 * Real.cos θ + Real.cos (2 * θ) = 2 * (1 + Real.cos θ) ^ 2 := by
  rw [Real.cos_two_mul]
  ring

/-- **Shahidi / de la Vallee Poussin Trigonometric Nonnegativity**:
`0 ≤ 3 + 4 * cos θ + cos (2 * θ)` for all `θ : ℝ`. -/
theorem shahidi_trig_nonneg (θ : ℝ) : 0 ≤ 3 + 4 * Real.cos θ + Real.cos (2 * θ) := by
  rw [shahidi_trig_eq_two_mul_sq]
  positivity

/-- Vanishing locus of `3 + 4 * cos θ + cos (2 * θ)`: it equals `0` iff `cos θ = -1`. -/
theorem shahidi_trig_eq_zero_iff (θ : ℝ) :
    3 + 4 * Real.cos θ + Real.cos (2 * θ) = 0 ↔ Real.cos θ = -1 := by
  rw [shahidi_trig_eq_two_mul_sq, mul_eq_zero, sq_eq_zero_iff]
  constructor
  · rintro (h2 | h1)
    · norm_num at h2
    · linarith
  · intro hcos
    right
    linarith

private lemma mul_exp_I_re (r θ : ℝ) :
    ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))).re = r * Real.cos θ := by
  rw [mul_comm Complex.I (θ : ℂ), Complex.exp_mul_I, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, Complex.add_re, Complex.cos_ofReal_re,
    Complex.mul_re, Complex.sin_ofReal_re, Complex.I_re, mul_zero, Complex.sin_ofReal_im,
    Complex.I_im, zero_mul, sub_self, add_zero]

private lemma exp_three_four_one_prod (a b c : ℝ) :
    Real.exp a ^ 3 * Real.exp b ^ 4 * Real.exp c = Real.exp (3 * a + 4 * b + c) := by
  have hp3 : Real.exp a ^ 3 = Real.exp (a + a + a) := by
    simp only [pow_succ, pow_zero, one_mul, ← Real.exp_add, add_assoc]
  have hp4 : Real.exp b ^ 4 = Real.exp (b + b + b + b) := by
    simp only [pow_succ, pow_zero, one_mul, ← Real.exp_add, add_assoc]
  rw [hp3, hp4, ← Real.exp_add, ← Real.exp_add]
  exact congr_arg Real.exp (by ring)

/-- Single-mode complex exponential `3-4-1` norm bound: for any weight `r ≥ 0` and phase `θ : ℝ`,
`‖exp r‖ ^ 3 * ‖exp (r * exp (I * θ))‖ ^ 4 * ‖exp (r * exp (I * (2 * θ)))‖ ≥ 1`. -/
theorem norm_exp_three_four_one_ge_one {r : ℝ} (hr : 0 ≤ r) (θ : ℝ) :
    1 ≤ ‖Complex.exp (r : ℂ)‖ ^ 3 *
      ‖Complex.exp ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖ ^ 4 *
      ‖Complex.exp ((r : ℂ) * Complex.exp (Complex.I * ((2 * θ : ℝ) : ℂ)))‖ := by
  simp only [Complex.norm_exp, Complex.ofReal_re, mul_exp_I_re]
  rw [exp_three_four_one_prod]
  refine Real.one_le_exp ?_
  rw [show 3 * r + 4 * (r * Real.cos θ) + r * Real.cos (2 * θ) =
      r * (3 + 4 * Real.cos θ + Real.cos (2 * θ)) by ring]
  exact mul_nonneg hr (shahidi_trig_nonneg θ)

/-- **Infinite-Series `3-4-1` Norm Inequality**: for any summable nonnegative weight sequence
`r : ℕ → ℝ` (`0 ≤ r k`) and any real phase sequence `θ : ℕ → ℝ`, the product of norms of the
exponential generating series at shifts `0`, `θ`, and `2 * θ` with exponents `(3, 4, 1)` is at
least `1`. -/
theorem norm_three_four_one_ge_one {r : ℕ → ℝ} {θ : ℕ → ℝ}
    (hr : ∀ k : ℕ, 0 ≤ r k) (hsum : Summable r) :
    1 ≤ ‖Complex.exp (∑' k : ℕ, (r k : ℂ))‖ ^ 3 *
      ‖Complex.exp (∑' k : ℕ, (r k : ℂ) * Complex.exp (Complex.I * (θ k : ℂ)))‖ ^ 4 *
      ‖Complex.exp (∑' k : ℕ, (r k : ℂ) * Complex.exp (Complex.I * ((2 * θ k : ℝ) : ℂ)))‖ := by
  have hsum0 : Summable (fun k : ℕ ↦ (r k : ℂ)) := Complex.summable_ofReal.mpr hsum
  have hsum1 : Summable (fun k : ℕ ↦ (r k : ℂ) * Complex.exp (Complex.I * (θ k : ℂ))) := by
    refine Summable.of_norm (hsum.congr fun k ↦ ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hr k), mul_comm Complex.I (θ k : ℂ),
      Complex.norm_exp_ofReal_mul_I, mul_one]
  have hsum2 : Summable (fun k : ℕ ↦ (r k : ℂ) *
      Complex.exp (Complex.I * ((2 * θ k : ℝ) : ℂ))) := by
    refine Summable.of_norm (hsum.congr fun k ↦ ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hr k),
      mul_comm Complex.I ((2 * θ k : ℝ) : ℂ), Complex.norm_exp_ofReal_mul_I, mul_one]
  simp only [Complex.norm_exp]
  rw [exp_three_four_one_prod, Complex.re_tsum hsum0, Complex.re_tsum hsum1,
    Complex.re_tsum hsum2]
  simp_rw [Complex.ofReal_re, mul_exp_I_re]
  have hs1 : Summable (fun k : ℕ ↦ r k * Real.cos (θ k)) :=
    (Complex.reCLM.summable hsum1).congr fun k ↦ mul_exp_I_re (r k) (θ k)
  have hs2 : Summable (fun k : ℕ ↦ r k * Real.cos (2 * θ k)) :=
    (Complex.reCLM.summable hsum2).congr fun k ↦ mul_exp_I_re (r k) (2 * θ k)
  rw [← tsum_mul_left, ← tsum_mul_left, ← (hsum.mul_left 3).tsum_add (hs1.mul_left 4),
    ← ((hsum.mul_left 3).add (hs1.mul_left 4)).tsum_add hs2]
  refine Real.one_le_exp (tsum_nonneg fun k ↦ ?_)
  rw [show 3 * r k + 4 * (r k * Real.cos (θ k)) + r k * Real.cos (2 * θ k) =
      r k * (3 + 4 * Real.cos (θ k) + Real.cos (2 * θ k)) by ring]
  exact mul_nonneg (hr k) (shahidi_trig_nonneg (θ k))

private lemma tendsto_sub_one_nhdsGT_zero :
    Tendsto (fun σ : ℝ ↦ σ - 1) (𝓝[>] (1 : ℝ)) (𝓝 0) := by
  have hc : Continuous (fun σ : ℝ ↦ σ - 1) := continuous_id.sub continuous_const
  simpa only [sub_self] using (hc.tendsto 1).mono_left nhdsWithin_le_nhds

/-- **Pole-Order `3 < 4` Nonvanishing Rule** (Hadamard--de la Vallee Poussin--Shahidi): suppose for
all `σ > 1`, `c ≤ ‖Z σ‖ ^ 3 * ‖L (σ + I * t)‖ ^ 4 * ‖L₂ (σ + 2 * I * t)‖` with `c > 0`, where
`(σ - 1) * Z σ` is bounded in norm on `(1, 1 + δ)`, `L` is complex differentiable at `1 + I * t`,
and `L₂` is continuous at `1 + 2 * I * t`. Then `L (1 + I * t) ≠ 0`. -/
theorem edge_nonvanishing_of_three_four_one_ineq {t c : ℝ} {Z L L₂ : ℂ → ℂ}
    (hc : 0 < c)
    (hbdd : ∃ δ > 0, ∃ B : ℝ, ∀ σ : ℝ, 1 < σ → σ < 1 + δ → ‖((σ : ℂ) - 1) * Z σ‖ ≤ B)
    (hL : DifferentiableAt ℂ L (1 + Complex.I * (t : ℂ)))
    (hL₂ : ContinuousAt L₂ (1 + 2 * Complex.I * (t : ℂ)))
    (hineq : ∀ σ : ℝ, 1 < σ →
      c ≤ ‖Z σ‖ ^ 3 * ‖L ((σ : ℂ) + Complex.I * (t : ℂ))‖ ^ 4 *
        ‖L₂ ((σ : ℂ) + 2 * Complex.I * (t : ℂ))‖) :
    L (1 + Complex.I * (t : ℂ)) ≠ 0 := by
  intro hzero
  rcases hbdd with ⟨δ, hδ, B, hB⟩
  let B' : ℝ := max B 0
  let s₁ : ℝ → ℂ := fun σ ↦ (σ : ℂ) + Complex.I * (t : ℂ)
  let s₂ : ℝ → ℂ := fun σ ↦ (σ : ℂ) + 2 * Complex.I * (t : ℂ)
  have hs₁_tend : Tendsto s₁ (𝓝[>] (1 : ℝ)) (𝓝[≠] (1 + Complex.I * (t : ℂ))) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hcont : Continuous s₁ := Complex.continuous_ofReal.add continuous_const
      simpa [s₁] using (hcont.tendsto 1).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with σ hσ
      rw [mem_compl_singleton_iff]
      intro hEq
      have hre : σ = 1 := by simpa [s₁] using congr_arg Complex.re hEq
      exact hσ.ne' hre
  have hslope : Tendsto (fun σ : ℝ ↦ ‖((σ : ℂ) - 1)⁻¹ * L (s₁ σ)‖)
      (𝓝[>] (1 : ℝ)) (𝓝 ‖deriv L (1 + Complex.I * (t : ℂ))‖) := by
    have hd := (hasDerivAt_iff_tendsto_slope.mp hL.hasDerivAt).comp hs₁_tend
    refine hd.norm.congr fun σ ↦ ?_
    simp only [Function.comp_apply, slope_def_field, hzero, sub_zero, div_eq_inv_mul]
    rw [show s₁ σ - (1 + Complex.I * (t : ℂ)) = (σ : ℂ) - 1 by simp [s₁]]
  have hs₂_tend : Tendsto (fun σ : ℝ ↦ ‖L₂ (s₂ σ)‖)
      (𝓝[>] (1 : ℝ)) (𝓝 ‖L₂ (1 + 2 * Complex.I * (t : ℂ))‖) := by
    have hcont : Continuous s₂ := Complex.continuous_ofReal.add continuous_const
    have ht : Tendsto s₂ (𝓝[>] (1 : ℝ)) (𝓝 (1 + 2 * Complex.I * (t : ℂ))) := by
      simpa [s₂] using (hcont.tendsto 1).mono_left nhdsWithin_le_nhds
    exact (hL₂.tendsto.comp ht).norm
  let U : ℝ → ℝ := fun σ ↦
    (σ - 1) * (B' ^ 3 * ‖((σ : ℂ) - 1)⁻¹ * L (s₁ σ)‖ ^ 4 * ‖L₂ (s₂ σ)‖)
  have hU_zero : Tendsto U (𝓝[>] (1 : ℝ)) (𝓝 0) := by
    have hprod := ((tendsto_const_nhds (x := B' ^ 3)).mul (hslope.pow 4)).mul hs₂_tend
    simpa only [zero_mul] using tendsto_sub_one_nhdsGT_zero.mul hprod
  have hc_le_U : ∀ᶠ σ : ℝ in 𝓝[>] (1 : ℝ), c ≤ U σ := by
    filter_upwards [Ioo_mem_nhdsGT (lt_add_of_pos_right 1 hδ)] with σ hσ
    rcases hσ with ⟨h1, hσδ⟩
    have hpos : 0 < σ - 1 := sub_pos.mpr h1
    have hnorm_sub : ‖(σ : ℂ) - 1‖ = σ - 1 := by
      rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hpos]
    have hZ_pow : (σ - 1) ^ 3 * ‖Z σ‖ ^ 3 ≤ B' ^ 3 := by
      rw [← mul_pow, ← hnorm_sub, ← norm_mul]
      exact pow_le_pow_left₀ (norm_nonneg _) (le_trans (hB σ h1 hσδ) (le_max_left B 0)) 3
    have hL_id : ‖L (s₁ σ)‖ ^ 4 = (σ - 1) ^ 4 * ‖((σ : ℂ) - 1)⁻¹ * L (s₁ σ)‖ ^ 4 := by
      rw [norm_mul, norm_inv, hnorm_sub, mul_pow, ← mul_assoc, ← mul_pow,
        mul_inv_cancel₀ hpos.ne', one_pow, one_mul]
    calc
      c ≤ ‖Z σ‖ ^ 3 * ‖L (s₁ σ)‖ ^ 4 * ‖L₂ (s₂ σ)‖ := hineq σ h1
      _ = (σ - 1) * (((σ - 1) ^ 3 * ‖Z σ‖ ^ 3) *
            ‖((σ : ℂ) - 1)⁻¹ * L (s₁ σ)‖ ^ 4 * ‖L₂ (s₂ σ)‖) := by
          rw [hL_id]
          ring
      _ ≤ U σ := by
          unfold U
          gcongr
  have hc_le_zero : c ≤ 0 := le_of_tendsto_of_tendsto tendsto_const_nhds hU_zero hc_le_U
  linarith

/-- Specialization of `edge_nonvanishing_of_three_four_one_ineq` when `Z` satisfies
`HasAtMostSimplePoleAtOne σ₀ Z` with `σ₀ < 1`. -/
theorem edge_nonvanishing_of_three_four_one_simplePole {σ₀ t c : ℝ} {Z L L₂ : ℂ → ℂ}
    (hσ₀ : σ₀ < 1) (hc : 0 < c) (hZ : HasAtMostSimplePoleAtOne σ₀ Z)
    (hL : DifferentiableAt ℂ L (1 + Complex.I * (t : ℂ)))
    (hL₂ : ContinuousAt L₂ (1 + 2 * Complex.I * (t : ℂ)))
    (hineq : ∀ σ : ℝ, 1 < σ →
      c ≤ ‖Z σ‖ ^ 3 * ‖L ((σ : ℂ) + Complex.I * (t : ℂ))‖ ^ 4 *
        ‖L₂ ((σ : ℂ) + 2 * Complex.I * (t : ℂ))‖) :
    L (1 + Complex.I * (t : ℂ)) ≠ 0 := by
  rcases hZ.exists_bdd_norm_sub_one_mul hσ₀ with ⟨δ, hδ, B, _, hB⟩
  exact edge_nonvanishing_of_three_four_one_ineq hc ⟨δ, hδ, B, hB⟩ hL hL₂ hineq

/-! ### Concrete zeta witnesses and sharpness counterexamples -/

/-- Concrete Witness 1a: `riemannZeta` satisfies `HasAtMostSimplePoleAtOne 0 riemannZeta`. -/
theorem hasAtMostSimplePoleAtOne_zero_riemannZeta :
    HasAtMostSimplePoleAtOne 0 riemannZeta := hasAtMostSimplePoleAtOne_riemannZeta 0

/-- Concrete Witness 1b: the unit Dirichlet coefficients of `riemannZeta` diverge at `1 / 2`. -/
theorem not_summable_zetaCoeff_neg_one_half :
    ¬ Summable (fun k : ℕ ↦ (if k = 0 then (0 : ℝ) else 1) * (k : ℝ) ^ (-(1 / 2 : ℝ))) := by
  have heq : (fun k : ℕ ↦ (if k = 0 then (0 : ℝ) else 1) * (k : ℝ) ^ (-(1 / 2 : ℝ))) =
      fun k : ℕ ↦ (k : ℝ) ^ (-(1 / 2 : ℝ)) := by
    ext k
    rcases eq_or_ne k 0 with rfl | hk
    · simp
    · simp [hk]
  rw [heq, Real.summable_nat_rpow]
  norm_num

/-- Concrete Witness 2a: `zetaEulerAway {2, 3}` satisfies `HasAtMostSimplePoleAtOne (-1)`. -/
theorem hasAtMostSimplePoleAtOne_neg_one_zetaEulerAway_two_three :
    HasAtMostSimplePoleAtOne (-1) (zetaEulerAway {2, 3}) :=
  hasAtMostSimplePoleAtOne_riemannZetaAway {2, 3} (-1)

/-- Explicit evaluation of `eulerFactorAway {2, 3} 1 = 1 / 3`. -/
theorem eulerFactorAway_two_three_one : eulerFactorAway {2, 3} 1 = (1 / 3 : ℂ) := by
  unfold eulerFactorAway
  have hfilt : ({2, 3} : Finset ℕ).filter Nat.Prime = {2, 3} := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, and_iff_left_iff_imp]
    rintro (rfl | rfl)
    · exact Nat.prime_two
    · exact Nat.prime_three
  rw [hfilt, Finset.prod_pair (by decide : (2 : ℕ) ≠ 3), Complex.cpow_neg_one, Complex.cpow_neg_one]
  norm_num

/-- Concrete Witness 2b: `zetaEulerAway {2, 3}` has nonzero residue `1 / 3 ≠ 0` at `s = 1`. -/
theorem tendsto_sub_one_mul_zetaEulerAway_two_three :
    Tendsto (fun s : ℂ ↦ (s - 1) * zetaEulerAway {2, 3} s)
      (𝓝[≠] (1 : ℂ)) (𝓝 (1 / 3 : ℂ)) ∧ (1 / 3 : ℂ) ≠ 0 := by
  refine ⟨?_, by norm_num⟩
  rw [← eulerFactorAway_two_three_one]
  exact tendsto_sub_one_mul_zetaEulerAway {2, 3}

/-- Level-`6` consistency: `riemannZetaAway 6` equals `zetaEulerAway {2, 3}`. -/
theorem riemannZetaAway_six_eq_zetaEulerAway_two_three :
    riemannZetaAway 6 = zetaEulerAway {2, 3} := by
  ext s
  unfold riemannZetaAway
  have hpf : (6 : ℕ).primeFactors = {2, 3} := by
    ext p
    simp only [Nat.mem_primeFactors, ne_eq, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hp, hdvd, -⟩
      have hle : p ≤ 6 := Nat.le_of_dvd (by decide) hdvd
      have hge : 2 ≤ p := hp.two_le
      have hne4 : p ≠ 4 := by
        rintro rfl
        exact (by decide : ¬ Nat.Prime 4) hp
      have hne5 : p ≠ 5 := by
        rintro rfl
        exact (by decide : ¬ (5 ∣ 6)) hdvd
      have hne6 : p ≠ 6 := by
        rintro rfl
        exact (by decide : ¬ Nat.Prime 6) hp
      omega
    · rintro (rfl | rfl)
      · exact ⟨Nat.prime_two, by decide, by decide⟩
      · exact ⟨Nat.prime_three, by decide, by decide⟩
  rw [hpf]

/-- Concrete Witness 3: end-to-end instantiation of `edge_nonvanishing_of_landau_obstruction` for
the divisor quadruple `zetaEulerAway {2} s * zetaEulerAway {2} s * L s * L s = ζ(s)^2` with local
2-Euler factor `L(s) = (1 - 2^{-s})⁻¹` on `{s : ℂ | 1 / 4 < s.re}` (`σc = 1 / 2`, `t = 0`). -/
theorem divisorQuadruple_nonvanishing_at_one :
    ((1 - (2 : ℂ) ^ (-(1 + Complex.I * (0 : ℂ))))⁻¹) ≠ 0 := by
  let A : ℕ → ℝ := fun k ↦ ((LSeries.convolution (1 : ℕ → ℕ) (1 : ℕ → ℕ) k : ℕ) : ℝ)
  let Lloc : ℂ → ℂ := fun s ↦ (1 - ((2 : ℕ) : ℂ) ^ (-s))⁻¹
  have hA_nonneg : ∀ k : ℕ, 0 ≤ A k := fun _ ↦ Nat.cast_nonneg _
  have hcast_A : (fun k : ℕ ↦ (A k : ℂ)) = LSeries.convolution (1 : ℕ → ℂ) (1 : ℕ → ℂ) := by
    ext k
    simp [A, LSeries.convolution_def]
  have hconv : ∀ σ₁ : ℝ, 1 < σ₁ → LSeriesSummable (fun k : ℕ ↦ (A k : ℂ)) σ₁ := by
    intro σ₁ h1
    rw [hcast_A]
    have hs1 : LSeriesSummable (1 : ℕ → ℂ) (σ₁ : ℂ) :=
      LSeriesSummable_one_iff.mpr (by simpa using h1)
    exact (hs1.LSeriesHasSum.convolution hs1.LSeriesHasSum).LSeriesSummable
  have hdiv : ¬ Summable (fun k : ℕ ↦ A k * (k : ℝ) ^ (-(1 / 2 : ℝ))) := by
    intro hsum
    have hle : ∀ k : ℕ, (if k = 0 then (0 : ℝ) else 1) * (k : ℝ) ^ (-(1 / 2 : ℝ)) ≤
        A k * (k : ℝ) ^ (-(1 / 2 : ℝ)) := by
      intro k
      rcases eq_or_ne k 0 with rfl | hk
      · simp [A]
      · simp only [hk, ↓reduceIte]
        have hmem : (1, k) ∈ k.divisorsAntidiagonal :=
          Nat.mem_divisorsAntidiagonal.mpr ⟨one_mul k, hk⟩
        have hnat : 1 ≤ LSeries.convolution (1 : ℕ → ℕ) (1 : ℕ → ℕ) k := by
          simp only [LSeries.convolution_def, Pi.one_apply, mul_one]
          exact Finset.single_le_sum (f := fun _ : ℕ × ℕ ↦ (1 : ℕ)) (fun _ _ ↦ Nat.zero_le _) hmem
        have h1_le : (1 : ℝ) ≤ A k := by
          dsimp only [A]
          exact_mod_cast hnat
        exact mul_le_mul_of_nonneg_right h1_le (Real.rpow_nonneg k.cast_nonneg _)
    have hnonneg : ∀ k : ℕ, 0 ≤ (if k = 0 then (0 : ℝ) else 1) * (k : ℝ) ^ (-(1 / 2 : ℝ)) := by
      intro k
      split_ifs
      · positivity
      · positivity
    exact not_summable_zetaCoeff_neg_one_half (Summable.of_nonneg_of_le hnonneg hle hsum)
  have heul2_eq : ∀ s : ℂ, eulerFactorAway {2} s = 1 - ((2 : ℕ) : ℂ) ^ (-s) := by
    intro s
    unfold eulerFactorAway
    have hfilt : ({2} : Finset ℕ).filter Nat.Prime = {2} := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_singleton, and_iff_left_iff_imp]
      rintro rfl
      exact Nat.prime_two
    rw [hfilt, Finset.prod_singleton]
  have hLloc_diff : DifferentiableOn ℂ Lloc {s : ℂ | (1 / 4 : ℝ) < s.re} := by
    refine (differentiable_one_sub_prime_cpow_neg Nat.prime_two).differentiableOn.inv fun s hs ↦ ?_
    rw [← heul2_eq s]
    exact eulerFactorAway_ne_zero_of_pos_re {2} (by linarith [show (1 / 4 : ℝ) < s.re from hs])
  have hrefl : Lloc (1 - Complex.I * (0 : ℂ)) =
      starRingEnd ℂ (Lloc (1 + Complex.I * (0 : ℂ))) := by
    simp only [Lloc, mul_zero, sub_zero, add_zero, Nat.cast_ofNat, Complex.cpow_neg_one]
    norm_num
    exact (map_ofNat (starRingEnd ℂ) 2).symm
  have heq : ∀ s : ℂ, 1 < s.re →
      LSeries (fun k : ℕ ↦ (A k : ℂ)) s =
        zetaEulerAway {2} s * zetaEulerAway {2} s *
          Lloc (s + Complex.I * (0 : ℂ)) * Lloc (s - Complex.I * (0 : ℂ)) := by
    intro s hs
    rw [hcast_A, ((LSeriesHasSum_one hs).convolution (LSeriesHasSum_one hs)).LSeries_eq]
    simp only [mul_zero, add_zero, sub_zero, zetaEulerAway_eq_eulerFactorAway_mul, heul2_eq]
    have hne : 1 - ((2 : ℕ) : ℂ) ^ (-s) ≠ 0 := by
      rw [← heul2_eq s]
      exact eulerFactorAway_ne_zero_of_pos_re {2} (by linarith)
    unfold Lloc
    calc
      riemannZeta s * riemannZeta s
        = (riemannZeta s * riemannZeta s) *
            ((1 - ((2 : ℕ) : ℂ) ^ (-s)) * (1 - ((2 : ℕ) : ℂ) ^ (-s))⁻¹) *
            ((1 - ((2 : ℕ) : ℂ) ^ (-s)) * (1 - ((2 : ℕ) : ℂ) ^ (-s))⁻¹) := by
          rw [mul_inv_cancel₀ hne, mul_one, mul_one]
      _ = (1 - ((2 : ℕ) : ℂ) ^ (-s)) * riemannZeta s *
            ((1 - ((2 : ℕ) : ℂ) ^ (-s)) * riemannZeta s) *
            (1 - ((2 : ℕ) : ℂ) ^ (-s))⁻¹ * (1 - ((2 : ℕ) : ℂ) ^ (-s))⁻¹ := by ring
  have hres := edge_nonvanishing_selfDual_of_landau_obstruction
    (by norm_num : (1 / 4 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) hA_nonneg hconv hdiv
    (hasAtMostSimplePoleAtOne_riemannZetaAway {2} (1 / 4))
    (hasAtMostSimplePoleAtOne_riemannZetaAway {2} (1 / 4)) hLloc_diff hrefl heq
  simpa only [Lloc, Nat.cast_ofNat, Complex.ofReal_zero] using hres

private lemma norm_ofReal_sub_one_of_gt {σ : ℝ} (h1 : 1 < σ) : ‖(σ : ℂ) - 1‖ = σ - 1 := by
  rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (sub_pos.mpr h1)]

private lemma tendsto_inv_sub_one_nhdsGT_atTop :
    Tendsto (fun σ : ℝ ↦ (σ - 1)⁻¹) (𝓝[>] (1 : ℝ)) atTop := by
  have hsub : Tendsto (fun σ : ℝ ↦ σ - 1) (𝓝[>] (1 : ℝ)) (𝓝[>] (0 : ℝ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_sub_one_nhdsGT_zero, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with σ hσ
    exact sub_pos.mpr hσ
  exact tendsto_inv_nhdsGT_zero.comp hsub

private lemma tendsto_norm_sub_one_mul_riemannZeta_nhdsGT :
    Tendsto (fun σ : ℝ ↦ ‖((σ : ℂ) - 1) * riemannZeta σ‖) (𝓝[>] (1 : ℝ)) (𝓝 1) := by
  have hinj : Tendsto (fun σ : ℝ ↦ (σ : ℂ)) (𝓝[>] (1 : ℝ)) (𝓝[≠] (1 : ℂ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa using (Complex.continuous_ofReal.tendsto 1).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with σ hσ
      rw [mem_compl_singleton_iff]
      exact_mod_cast hσ.ne'
  simpa only [Function.comp_def, norm_one] using (riemannZeta_residue_one.comp hinj).norm

private lemma not_exists_differentiableOn_of_tendsto_norm_atTop {σ₀ : ℝ} {F : ℂ → ℂ}
    (hσ₀ : σ₀ < 1) (hdiv : Tendsto (fun σ : ℝ ↦ ‖F σ‖) (𝓝[>] (1 : ℝ)) atTop) :
    ¬ ∃ H : ℂ → ℂ, DifferentiableOn ℂ H {s : ℂ | σ₀ < s.re} ∧ ∀ s : ℂ, 1 < s.re → H s = F s := by
  rintro ⟨H, hH, heq⟩
  have hcont : ContinuousAt H 1 := (hH.differentiableAt (halfPlane_mem_nhds_one hσ₀)).continuousAt
  have hinj : Tendsto (fun σ : ℝ ↦ (σ : ℂ)) (𝓝[>] (1 : ℝ)) (𝓝 (1 : ℂ)) := by
    simpa using (Complex.continuous_ofReal.tendsto 1).mono_left nhdsWithin_le_nhds
  have hH_lim := (hcont.tendsto.comp hinj).norm
  have hH_top : Tendsto (fun σ : ℝ ↦ ‖H σ‖) (𝓝[>] (1 : ℝ)) atTop := by
    refine hdiv.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with σ h1
    rw [heq (σ : ℂ) (by simpa using h1)]
  exact not_tendsto_nhds_of_tendsto_atTop hH_top ‖H 1‖ hH_lim

/-- `riemannZeta ^ 2` does *not* satisfy `HasAtMostSimplePoleAtOne σ₀` for any `σ₀ < 1`: its pole
at `s = 1` has genuine order `2`. -/
theorem not_hasAtMostSimplePoleAtOne_riemannZeta_sq {σ₀ : ℝ} (hσ₀ : σ₀ < 1) :
    ¬ HasAtMostSimplePoleAtOne σ₀ (fun s : ℂ ↦ riemannZeta s ^ 2) := by
  intro hsq
  rcases hsq.exists_bdd_norm_sub_one_mul hσ₀ with ⟨δ, hδ, B, _, hB⟩
  have hlim1 := tendsto_norm_sub_one_mul_riemannZeta_nhdsGT.pow 2
  rw [one_pow] at hlim1
  have hdiv := Filter.Tendsto.pos_mul_atTop zero_lt_one hlim1 tendsto_inv_sub_one_nhdsGT_atTop
  have hev_gt := hdiv.eventually_ge_atTop (B + 1)
  have hev_le : ∀ᶠ σ : ℝ in 𝓝[>] (1 : ℝ),
      ‖((σ : ℂ) - 1) * riemannZeta σ‖ ^ 2 * (σ - 1)⁻¹ ≤ B := by
    filter_upwards [Ioo_mem_nhdsGT (lt_add_of_pos_right 1 hδ)] with σ hσ
    rcases hσ with ⟨h1, hσδ⟩
    have hpos : 0 < σ - 1 := sub_pos.mpr h1
    have heq_norm : ‖((σ : ℂ) - 1) * riemannZeta σ‖ ^ 2 * (σ - 1)⁻¹ =
        ‖((σ : ℂ) - 1) * (riemannZeta σ ^ 2)‖ := by
      rw [norm_mul, norm_mul, norm_pow, norm_ofReal_sub_one_of_gt h1, mul_pow]
      calc
        (σ - 1) ^ 2 * ‖riemannZeta σ‖ ^ 2 * (σ - 1)⁻¹
          = ((σ - 1) * (σ - 1)⁻¹) * ((σ - 1) * ‖riemannZeta σ‖ ^ 2) := by ring
        _ = (σ - 1) * ‖riemannZeta σ‖ ^ 2 := by rw [mul_inv_cancel₀ hpos.ne', one_mul]
    rw [heq_norm]
    exact hB σ h1 hσδ
  rcases (hev_gt.and hev_le).exists with ⟨σ, hge, hle⟩
  linarith

/-- **Sharpness Counterexample 1 (`single_zero_does_not_cancel_double_pole`)**: if `Fpos(s) = s - 1`
vanishes at `1` while `Fneg(s) = 1` does not, then `riemannZeta s * riemannZeta s * (s - 1) * 1`
diverges in norm to `+∞` as `σ → 1⁺` and admits no holomorphic extension to `{s | σ₀ < s.re}`. -/
theorem single_zero_does_not_cancel_double_pole {σ₀ : ℝ} (hσ₀ : σ₀ < 1) :
    Tendsto (fun σ : ℝ ↦ ‖riemannZeta σ * riemannZeta σ * ((σ : ℂ) - 1) * 1‖)
        (𝓝[>] (1 : ℝ)) atTop ∧
      ¬ ∃ H : ℂ → ℂ, DifferentiableOn ℂ H {s : ℂ | σ₀ < s.re} ∧
          ∀ s : ℂ, 1 < s.re → H s = riemannZeta s * riemannZeta s * (s - 1) * 1 := by
  have hlim1 := tendsto_norm_sub_one_mul_riemannZeta_nhdsGT.pow 2
  rw [one_pow] at hlim1
  have hdiv_aux := Filter.Tendsto.pos_mul_atTop zero_lt_one hlim1 tendsto_inv_sub_one_nhdsGT_atTop
  have hdiv : Tendsto (fun σ : ℝ ↦ ‖riemannZeta σ * riemannZeta σ * ((σ : ℂ) - 1) * 1‖)
      (𝓝[>] (1 : ℝ)) atTop := by
    refine hdiv_aux.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with σ h1
    have hpos : 0 < σ - 1 := sub_pos.mpr h1
    simp only [mul_one, norm_mul, norm_ofReal_sub_one_of_gt h1]
    calc
      ((σ - 1) * ‖riemannZeta σ‖) ^ 2 * (σ - 1)⁻¹
        = ((σ - 1) * (σ - 1)⁻¹) * (‖riemannZeta σ‖ * ‖riemannZeta σ‖ * (σ - 1)) := by ring
      _ = ‖riemannZeta σ‖ * ‖riemannZeta σ‖ * (σ - 1) := by rw [mul_inv_cancel₀ hpos.ne', one_mul]
  exact ⟨hdiv, not_exists_differentiableOn_of_tendsto_norm_atTop hσ₀ hdiv⟩

/-- **Sharpness Counterexample 2 (`double_pole_not_cancelled_by_two_simple_zeros`)**: if `Z₂` has a
double pole (`Z₂ s = riemannZeta s ^ 2`), even when both `Fpos(s) = s - 1` and `Fneg(s) = s - 1`
vanish at `1`, `riemannZeta s * (riemannZeta s ^ 2) * (s - 1) * (s - 1)` diverges to `+∞`. -/
theorem double_pole_not_cancelled_by_two_simple_zeros {σ₀ : ℝ} (hσ₀ : σ₀ < 1) :
    Tendsto (fun σ : ℝ ↦
        ‖riemannZeta σ * (riemannZeta σ ^ 2) * ((σ : ℂ) - 1) * ((σ : ℂ) - 1)‖)
        (𝓝[>] (1 : ℝ)) atTop ∧
      ¬ ∃ H : ℂ → ℂ, DifferentiableOn ℂ H {s : ℂ | σ₀ < s.re} ∧
          ∀ s : ℂ, 1 < s.re →
            H s = riemannZeta s * (riemannZeta s ^ 2) * (s - 1) * (s - 1) := by
  have hlim1 := tendsto_norm_sub_one_mul_riemannZeta_nhdsGT.pow 3
  rw [one_pow] at hlim1
  have hdiv_aux := Filter.Tendsto.pos_mul_atTop zero_lt_one hlim1 tendsto_inv_sub_one_nhdsGT_atTop
  have hdiv : Tendsto (fun σ : ℝ ↦
      ‖riemannZeta σ * (riemannZeta σ ^ 2) * ((σ : ℂ) - 1) * ((σ : ℂ) - 1)‖)
      (𝓝[>] (1 : ℝ)) atTop := by
    refine hdiv_aux.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with σ h1
    have hpos : 0 < σ - 1 := sub_pos.mpr h1
    simp only [norm_mul, norm_pow, norm_ofReal_sub_one_of_gt h1]
    calc
      ((σ - 1) * ‖riemannZeta σ‖) ^ 3 * (σ - 1)⁻¹
        = ((σ - 1) * (σ - 1)⁻¹) *
            (‖riemannZeta σ‖ * ‖riemannZeta σ‖ ^ 2 * (σ - 1) * (σ - 1)) := by ring
      _ = ‖riemannZeta σ‖ * ‖riemannZeta σ‖ ^ 2 * (σ - 1) * (σ - 1) := by
          rw [mul_inv_cancel₀ hpos.ne', one_mul]
  exact ⟨hdiv, not_exists_differentiableOn_of_tendsto_norm_atTop hσ₀ hdiv⟩

/-- **Sharpness Counterexample 3 (`equal_exponent_four_four_one_allows_zero`)**: replacing the
pole-order exponent `3` by `4` in `edge_nonvanishing_of_three_four_one_ineq` fails: for
`Z(s) = (s - 1)⁻¹` (`HasAtMostSimplePoleAtOne 0 Z`), `L(s) = s - 1`, and `L₂(s) = 1`, we have
`1 ≤ ‖Z σ‖ ^ 4 * ‖L σ‖ ^ 4 * ‖L₂ σ‖` for *every* `σ > 1`, `L` is entire, and `L₂` is continuous,
yet `L 1 = 0`. -/
theorem equal_exponent_four_four_one_allows_zero :
    let Z : ℂ → ℂ := fun s ↦ (s - 1)⁻¹
    let L : ℂ → ℂ := fun s ↦ s - 1
    let L₂ : ℂ → ℂ := fun _ ↦ 1
    HasAtMostSimplePoleAtOne 0 Z ∧ Differentiable ℂ L ∧ Continuous L₂ ∧
      (∀ σ : ℝ, 1 < σ → 1 ≤ ‖Z σ‖ ^ 4 * ‖L σ‖ ^ 4 * ‖L₂ σ‖) ∧ L 1 = 0 := by
  dsimp only
  refine ⟨?_, differentiable_id.sub_const (1 : ℂ), continuous_const, ?_, sub_self 1⟩
  · refine ⟨fun _ ↦ 1, differentiableOn_const 1, fun s _ hne ↦ ?_⟩
    exact mul_inv_cancel₀ (sub_ne_zero.mpr hne)
  · intro σ h1
    have hne : (σ : ℂ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast h1.ne')
    rw [norm_inv, norm_one, mul_one, ← mul_pow, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hne),
      one_pow]

end Automorphic.EdgeLineNonvanishing
