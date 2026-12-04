module

public import PaperLib.NumberTheory.Automorphic.IsobaricStrongMultiplicityOne.IsobaricEulerPole
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import TauCeti.NumberTheory.ArithmeticDirichletSeries.DirichletDensity.Negligible
public import TauCeti.NumberTheory.ArithmeticDirichletSeries.Prime.IdealZetaSum

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Topology.Algebra.InfiniteSum.Module
import TauCeti.Analysis.SpecialFunctions.Log.OneDivSub

/-!
# Asymptotic Log-Pole Orthonormality, Density-Zero Tolerance, and Shifted Isobaric Uniqueness

Analytic and algebraic uniqueness theory for isobaric sums of cuspidal automorphic
representations of $\mathrm{GL}_n(\mathbb{A}_F)$ over a number field $F$, proved unconditionally
under standard Lean axioms:

- **Asymptotic log-pole inner product and orthonormality**:
  $\lim_{\sigma \to 1^+} \log |L^S(\sigma, P \times Q^\vee)| / \log |\zeta_F^S(\sigma)| =
  \langle P, Q \rangle$, yielding asymptotic orthonormality of distinct unitary cuspidal classes.
- **Finite-place and density-zero tolerance analysis**:
  finite-place perturbations under the strict Jacquet–Shalika local bound
  $|\alpha| < (\mathrm{N}\mathfrak{p})^{1/2}$ leave real-axis pole orders and log-pole ratios
  invariant; the naive pointwise majorant
  $\sum_{\mathfrak{p} \in E} (\mathrm{N}\mathfrak{p})^{1 - \sigma}$ diverges on every infinite
  set $E$ of prime ideals; by contrast, the Cauchy–Schwarz inequality paired with Dirichlet
  density zero controls any $L^2$-logarithmic perturbation, yielding global uniqueness of isobaric
  decompositions under density-zero analytic perturbations.
- **Jacquet–Shalika shifted isobaric classification**:
  uniqueness of bounded-exponent shifted isobaric sums
  $\boxplus_{(a, z)} (\pi_a \otimes |\det|^z)^{\boxplus m_{a,z}}$ whose unramified Satake
  multisets agree outside any finite set of places, proved by peeling off a maximal-real-part
  shift via pole orders at $s = 1$ and multiset cancellation.

## Literature references

- H. Jacquet and J. A. Shalika, *On Euler products and the classification of automorphic
  representations I & II*, Amer. J. Math. 103 (1981), 499–558 and 777–815.
- C. J. Moreno, *Analytic proof of the strong multiplicity one theorem*,
  Amer. J. Math. 107 (1985), 163–206.
- D. Ramakrishnan, *Refining the strong multiplicity one theorem for $\mathrm{GL}(n)$*,
  Ann. of Math. (2) 152 (2000), 45–111.
-/

public section

namespace PaperLib.AutomorphicForm

open _root_.AutomorphicForm

open Filter Topology NumberField IsDedekindDomain
open scoped BigOperators

section LogPoleInnerProduct

/-- Asymptotic logarithmic pole ratio $\log |L(\sigma)| / \log |Z(\sigma)|$ along the real axis.
-/
noncomputable def logPoleRatio (L Z : ℂ → ℂ) (σ : ℝ) : ℝ :=
  Real.log ‖L (σ : ℂ)‖ / Real.log ‖Z (σ : ℂ)‖

/-- Defining formula for `PaperLib.AutomorphicForm.logPoleRatio`. -/
lemma logPoleRatio_def (L Z : ℂ → ℂ) (σ : ℝ) :
    logPoleRatio L Z σ = Real.log ‖L (σ : ℂ)‖ / Real.log ‖Z (σ : ℂ)‖ := by rfl

/-- Constant function $1$ has zero log-pole ratio. -/
@[simp, grind =]
lemma logPoleRatio_one_left (Z : ℂ → ℂ) (σ : ℝ) :
    logPoleRatio (fun _ ↦ (1 : ℂ)) Z σ = 0 := by simp [logPoleRatio]

/-- Constant function $0$ has zero log-pole ratio. -/
@[simp, grind =]
lemma logPoleRatio_zero_left (Z : ℂ → ℂ) (σ : ℝ) :
    logPoleRatio (fun _ ↦ (0 : ℂ)) Z σ = 0 := by simp [logPoleRatio]

/-- Constant denominator $1$ yields zero log-pole ratio. -/
@[simp, grind =]
lemma logPoleRatio_one_right (L : ℂ → ℂ) (σ : ℝ) :
    logPoleRatio L (fun _ ↦ (1 : ℂ)) σ = 0 := by simp [logPoleRatio]

/-- Inversion in the numerator negates `PaperLib.AutomorphicForm.logPoleRatio`. -/
@[simp]
lemma logPoleRatio_inv_left (L Z : ℂ → ℂ) (σ : ℝ) :
    logPoleRatio (fun s ↦ (L s)⁻¹) Z σ = -logPoleRatio L Z σ := by simp [logPoleRatio, neg_div]

/-- Natural-number powers in the numerator scale `PaperLib.AutomorphicForm.logPoleRatio`. -/
@[simp]
lemma logPoleRatio_pow_left (L Z : ℂ → ℂ) (n : ℕ) (σ : ℝ) :
    logPoleRatio (fun s ↦ (L s) ^ n) Z σ = (n : ℝ) * logPoleRatio L Z σ := by
  simp [logPoleRatio, mul_div_assoc]

/-- Additivity of `PaperLib.AutomorphicForm.logPoleRatio` under multiplication of nonzero values. -/
theorem logPoleRatio_mul_left {L₁ L₂ Z : ℂ → ℂ} {σ : ℝ}
    (h₁ : L₁ (σ : ℂ) ≠ 0) (h₂ : L₂ (σ : ℂ) ≠ 0) :
    logPoleRatio (fun s ↦ L₁ s * L₂ s) Z σ = logPoleRatio L₁ Z σ + logPoleRatio L₂ Z σ := by
  simp only [logPoleRatio, norm_mul,
    Real.log_mul (norm_ne_zero_iff.mpr h₁) (norm_ne_zero_iff.mpr h₂), add_div]

/-- If $L$ has exact real-axis pole order $k \in \mathbb{Z}$ at $s = 1$, then
$\log |L(\sigma)| / \log(1 / (\sigma - 1)) \to k$ as $\sigma \to 1^+$. -/
theorem tendsto_log_norm_div_log_one_div_sub_one_of_hasRealPoleOrderAtOne
    {L : ℂ → ℂ} {k : ℤ} (h : HasRealPoleOrderAtOne L k) :
    Tendsto (fun σ : ℝ ↦ Real.log ‖L (σ : ℂ)‖ / Real.log (1 / (σ - 1)))
      (𝓝[>] (1 : ℝ)) (𝓝 (k : ℝ)) := by
  rw [hasRealPoleOrderAtOne_def] at h
  rcases h with ⟨c, hc, hlim⟩
  have hnorm : Tendsto (fun σ : ℝ ↦ ‖((σ : ℂ) - 1) ^ k * L (σ : ℂ)‖)
      (𝓝[>] (1 : ℝ)) (𝓝 ‖c‖) := hlim.norm
  have hc_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc
  have hlog : Tendsto (fun σ : ℝ ↦ Real.log ‖((σ : ℂ) - 1) ^ k * L (σ : ℂ)‖)
      (𝓝[>] (1 : ℝ)) (𝓝 (Real.log ‖c‖)) :=
    (Real.continuousAt_log hc_pos.ne').tendsto.comp hnorm
  have hlog_top : Tendsto (fun σ : ℝ ↦ Real.log (1 / (σ - 1))) (𝓝[>] (1 : ℝ)) atTop :=
    Real.tendsto_log_one_div_sub_atTop 1
  have hdiv_zero :
      Tendsto (fun σ : ℝ ↦
        Real.log ‖((σ : ℂ) - 1) ^ k * L (σ : ℂ)‖ / Real.log (1 / (σ - 1)))
        (𝓝[>] (1 : ℝ)) (𝓝 0) :=
    hlog.div_atTop hlog_top
  have hsum : Tendsto (fun σ : ℝ ↦
      (k : ℝ) + Real.log ‖((σ : ℂ) - 1) ^ k * L (σ : ℂ)‖ / Real.log (1 / (σ - 1)))
      (𝓝[>] (1 : ℝ)) (𝓝 ((k : ℝ) + 0)) :=
    tendsto_const_nhds.add hdiv_zero
  rw [add_zero] at hsum
  have hev_pos : ∀ᶠ σ : ℝ in 𝓝[>] (1 : ℝ), 0 < ‖((σ : ℂ) - 1) ^ k * L (σ : ℂ)‖ :=
    hnorm.eventually (Ioi_mem_nhds hc_pos)
  have hev_log : ∀ᶠ σ : ℝ in 𝓝[>] (1 : ℝ), 0 < Real.log (1 / (σ - 1)) :=
    hlog_top.eventually (Ioi_mem_atTop 0)
  refine hsum.congr' ?_
  filter_upwards [self_mem_nhdsWithin, hev_pos, hev_log] with σ (hσ : 1 < σ) hprod_pos hlog_pos
  have hsub_pos : 0 < σ - 1 := sub_pos.mpr hσ
  have hsub_norm : ‖((σ : ℂ) - 1)‖ = σ - 1 := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_of_nonneg hsub_pos.le]
  have hL_ne : ‖L (σ : ℂ)‖ ≠ 0 := by
    intro h0
    rw [norm_mul, h0, mul_zero] at hprod_pos
    exact lt_irrefl 0 hprod_pos
  have hzpow_ne : ‖((σ : ℂ) - 1) ^ k‖ ≠ 0 := by
    rw [norm_zpow, hsub_norm]
    exact (zpow_pos hsub_pos k).ne'
  have hlog_eq : Real.log ‖((σ : ℂ) - 1) ^ k * L (σ : ℂ)‖ =
      -(k : ℝ) * Real.log (1 / (σ - 1)) + Real.log ‖L (σ : ℂ)‖ := by
    rw [norm_mul, Real.log_mul hzpow_ne hL_ne, norm_zpow, hsub_norm, Real.log_zpow,
      one_div, Real.log_inv]
    ring
  rw [hlog_eq]
  field_simp [hlog_pos.ne']
  ring

/-- If $L$ has real-axis pole order $k$ and $Z$ has a simple real-axis pole (order $1$) at $s = 1$,
then $\lim_{\sigma \to 1^+} \log |L(\sigma)| / \log |Z(\sigma)| = k$. -/
theorem tendsto_logPoleRatio_of_hasRealPoleOrderAtOne
    {L Z : ℂ → ℂ} {k : ℤ} (hL : HasRealPoleOrderAtOne L k) (hZ : HasRealPoleOrderAtOne Z 1) :
    Tendsto (logPoleRatio L Z) (𝓝[>] (1 : ℝ)) (𝓝 (k : ℝ)) := by
  have h1 := tendsto_log_norm_div_log_one_div_sub_one_of_hasRealPoleOrderAtOne hL
  have h2 := tendsto_log_norm_div_log_one_div_sub_one_of_hasRealPoleOrderAtOne hZ
  have hq : Tendsto
      (fun σ : ℝ ↦ (Real.log ‖L (σ : ℂ)‖ / Real.log (1 / (σ - 1))) /
        (Real.log ‖Z (σ : ℂ)‖ / Real.log (1 / (σ - 1))))
      (𝓝[>] (1 : ℝ)) (𝓝 ((k : ℝ) / ((1 : ℤ) : ℝ))) :=
    h1.div h2 (by norm_num)
  rw [Int.cast_one, div_one] at hq
  have hev_log : ∀ᶠ σ : ℝ in 𝓝[>] (1 : ℝ), Real.log (1 / (σ - 1)) ≠ 0 := by
    filter_upwards [(Real.tendsto_log_one_div_sub_atTop 1).eventually (Ioi_mem_atTop 0)] with σ hσ
    exact hσ.ne'
  refine hq.congr' ?_
  filter_upwards [hev_log] with σ hlog_ne
  rw [div_div_div_cancel_right₀ hlog_ne, logPoleRatio_def]

variable {F : Type*} [Field F] [NumberField F] {ι : Type*}
  {ramified : ι → Finset (HeightOneSpectrum (𝓞 F))}
  {satake : ι → HeightOneSpectrum (𝓞 F) → Multiset ℂ}
  {partialL : Finset (HeightOneSpectrum (𝓞 F)) → ι → ι → ℂ → ℂ}

/-- Asymptotic log-pole inner product formula for partial Rankin–Selberg $L$-functions of unitary
isobaric sums: $\lim_{\sigma \to 1^+} \log |L^S(\sigma, P \times Q^\vee)| /
\log |\zeta_F^S(\sigma)| = \langle P, Q \rangle$. -/
theorem tendsto_logPoleRatio_isobaricPartialL
    (hF : IsRankinSelbergIsobaricFamily ramified satake partialL)
    {S : Finset (HeightOneSpectrum (𝓞 F))} {P Q : IsobaricSum ι}
    (hS : isobaricRamifiedPrimes ramified P ⊆ S) (hS' : isobaricRamifiedPrimes ramified Q ⊆ S) :
    Tendsto (logPoleRatio (isobaricPartialL partialL S P Q) (partialDedekindZeta F S))
      (𝓝[>] (1 : ℝ)) (𝓝 (isobaricInner P Q : ℝ)) := by
  simpa using tendsto_logPoleRatio_of_hasRealPoleOrderAtOne
    (hasRealPoleOrderAtOne_isobaricPartialL hF hS hS')
    (hasRealPoleOrderAtOne_partialDedekindZeta F S)

/-- Asymptotic log-pole orthonormality of distinct unitary cuspidal representations:
$\lim_{\sigma \to 1^+} \log |L^S(\sigma, \pi_a \times \pi_b^\vee)| / \log |\zeta_F^S(\sigma)| =
\delta_{a, b}$. -/
theorem tendsto_logPoleRatio_single
    (hF : IsRankinSelbergIsobaricFamily ramified satake partialL)
    {S : Finset (HeightOneSpectrum (𝓞 F))} {a b : ι}
    (ha : ramified a ⊆ S) (hb : ramified b ⊆ S) :
    Tendsto (logPoleRatio (partialL S a b) (partialDedekindZeta F S))
      (𝓝[>] (1 : ℝ)) (𝓝 (let := Classical.propDecidable; if a = b then (1 : ℝ) else 0)) := by
  classical
  have hpole : HasRealPoleOrderAtOne (partialL S a b)
      (let := Classical.propDecidable; if a = b then (1 : ℤ) else 0) :=
    (hasComplexPoleOrderAtOne_partialL hF ha hb).toReal
  have hlim := tendsto_logPoleRatio_of_hasRealPoleOrderAtOne hpole
    (hasRealPoleOrderAtOne_partialDedekindZeta F S)
  convert hlim using 2
  split_ifs <;> simp

end LogPoleInnerProduct

section FinitePlaceAndDensityZeroTolerance

/-- Satake trace sum $\mathrm{Tr}(A) = \sum_{\alpha \in A} \alpha$ of a finite multiset of complex
Satake parameters. -/
def satakeTraceSum (A : Multiset ℂ) : ℂ :=
  A.sum

/-- Defining formula for `PaperLib.AutomorphicForm.satakeTraceSum`. -/
lemma satakeTraceSum_def (A : Multiset ℂ) :
    satakeTraceSum A = A.sum := by rfl

/-- Empty Satake multiset has trace sum $0$. -/
@[simp, grind =]
lemma satakeTraceSum_zero : satakeTraceSum 0 = 0 := by
  simp [satakeTraceSum]

/-- Additivity of `PaperLib.AutomorphicForm.satakeTraceSum` under multiset union. -/
@[simp, grind =]
lemma satakeTraceSum_add (A B : Multiset ℂ) :
    satakeTraceSum (A + B) = satakeTraceSum A + satakeTraceSum B := by
  simp [satakeTraceSum]

/-- Singleton Satake multiset $\{\alpha\}$ has trace sum $\alpha$. -/
@[simp, grind =]
lemma satakeTraceSum_singleton (α : ℂ) :
    satakeTraceSum {α} = α := by
  simp [satakeTraceSum]

/-- Scaling compatibility of `PaperLib.AutomorphicForm.satakeTraceSum` under multiset
multiplicity. -/
@[simp, grind =]
lemma satakeTraceSum_nsmul (m : ℕ) (A : Multiset ℂ) :
    satakeTraceSum (m • A) = (m : ℂ) * satakeTraceSum A := by
  induction m with
  | zero => simp
  | succ m ih => rw [succ_nsmul, satakeTraceSum_add, ih, Nat.cast_succ]; ring

/-- Triangle inequality bound $|\mathrm{Tr}(A)| \le |A| \cdot B$ whenever every element of $A$
satisfies $|\alpha| < B$. -/
theorem norm_satakeTraceSum_le_of_forall_lt {A : Multiset ℂ} {B : ℝ}
    (h : ∀ α ∈ A, ‖α‖ < B) : ‖satakeTraceSum A‖ ≤ (A.card : ℝ) * B := by
  induction A using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [← Multiset.singleton_add, satakeTraceSum_add, satakeTraceSum_singleton,
      Multiset.card_add, Multiset.card_singleton, Nat.cast_add, Nat.cast_one]
    have ha : ‖a‖ < B := h a (Multiset.mem_cons_self a s)
    have hs : ‖satakeTraceSum s‖ ≤ (s.card : ℝ) * B :=
      ih fun α hα ↦ h α (Multiset.mem_cons_of_mem hα)
    calc ‖a + satakeTraceSum s‖ ≤ ‖a‖ + ‖satakeTraceSum s‖ := norm_add_le _ _
      _ ≤ B + (s.card : ℝ) * B := add_le_add ha.le hs
      _ = (1 + (s.card : ℝ)) * B := by ring

/-- Strict triangle inequality bound $|\mathrm{Tr}(A)| < |A| \cdot B$ for a nonempty Satake
multiset $A$ whose elements satisfy $|\alpha| < B$. -/
theorem norm_satakeTraceSum_lt_of_forall_lt {A : Multiset ℂ} {B : ℝ}
    (hA : 0 < A.card) (h : ∀ α ∈ A, ‖α‖ < B) : ‖satakeTraceSum A‖ < (A.card : ℝ) * B := by
  induction A using Multiset.induction_on with
  | empty => simp at hA
  | cons a s _ =>
    rw [← Multiset.singleton_add, satakeTraceSum_add, satakeTraceSum_singleton,
      Multiset.card_add, Multiset.card_singleton, Nat.cast_add, Nat.cast_one]
    have ha : ‖a‖ < B := h a (Multiset.mem_cons_self a s)
    have hs : ‖satakeTraceSum s‖ ≤ (s.card : ℝ) * B :=
      norm_satakeTraceSum_le_of_forall_lt fun α hα ↦ h α (Multiset.mem_cons_of_mem hα)
    calc ‖a + satakeTraceSum s‖ ≤ ‖a‖ + ‖satakeTraceSum s‖ := norm_add_le _ _
      _ < B + (s.card : ℝ) * B := add_lt_add_of_lt_of_le ha hs
      _ = (1 + (s.card : ℝ)) * B := by ring

variable {F : Type*} [Field F] [NumberField F]

private lemma absNorm_pos_real (v : HeightOneSpectrum (𝓞 F)) :
    (0 : ℝ) < (Ideal.absNorm v.asIdeal : ℝ) := by
  exact_mod_cast Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp v.ne_bot)

private lemma continuousAt_invLocalEulerPoly (M : Multiset ℂ) (X : ℂ) :
    ContinuousAt (invLocalEulerPoly M) X := by
  induction M using Multiset.induction_on with
  | empty =>
    have heq : invLocalEulerPoly 0 = fun _ : ℂ ↦ (1 : ℂ) := funext invLocalEulerPoly_zero
    rw [heq]; exact continuousAt_const
  | cons α s ih =>
    have heq : invLocalEulerPoly (α ::ₘ s) =
        fun Y : ℂ ↦ (1 - α * Y) * invLocalEulerPoly s Y := by
      funext Y
      rw [← Multiset.singleton_add, invLocalEulerPoly_add, invLocalEulerPoly_singleton]
    rw [heq]
    exact (continuousAt_const.sub (continuousAt_const.mul continuousAt_id)).mul ih

/-- A single local inverse Rankin–Selberg factor at a prime $\mathfrak{p}$ whose Satake parameters
satisfy $|\alpha| < (\mathrm{N}\mathfrak{p})^{1/2}$ and $|\beta| < (\mathrm{N}\mathfrak{p})^{1/2}$
is continuous and nonvanishing at $s = 1$, hence has real-axis pole order $0$. -/
theorem hasRealPoleOrderAtOne_invRankinSelbergLocalFactor_zero
    (v : HeightOneSpectrum (𝓞 F)) {A B : Multiset ℂ}
    (hA : ∀ α ∈ A, ‖α‖ < (Ideal.absNorm v.asIdeal : ℝ) ^ (1 / 2 : ℝ))
    (hB : ∀ β ∈ B, ‖β‖ < (Ideal.absNorm v.asIdeal : ℝ) ^ (1 / 2 : ℝ)) :
    HasRealPoleOrderAtOne
      (fun s : ℂ ↦ invRankinSelbergLocalFactor A B ((Ideal.absNorm v.asIdeal : ℂ) ^ (-s))) 0 := by
  have hq_pos : (0 : ℝ) < (Ideal.absNorm v.asIdeal : ℝ) := absNorm_pos_real v
  have hre : (0 : ℝ) < ((Ideal.absNorm v.asIdeal : ℂ)).re := by simpa using hq_pos
  have hcpow_cont : ContinuousAt (fun s : ℂ ↦ (Ideal.absNorm v.asIdeal : ℂ) ^ (-s)) (1 : ℂ) :=
    continuousAt_const.cpow continuousAt_neg (Or.inl hre)
  have hcont : ContinuousAt
      (fun s : ℂ ↦ invRankinSelbergLocalFactor A B ((Ideal.absNorm v.asIdeal : ℂ) ^ (-s)))
      (1 : ℂ) := by
    have heq :
        (fun s : ℂ ↦ invRankinSelbergLocalFactor A B ((Ideal.absNorm v.asIdeal : ℂ) ^ (-s))) =
          (invLocalEulerPoly (rankinSelbergSatakeMultiset A B)) ∘
            (fun s : ℂ ↦ (Ideal.absNorm v.asIdeal : ℂ) ^ (-s)) :=
      funext fun s ↦ invRankinSelbergLocalFactor_def A B _
    rw [heq]
    have hcomp := ContinuousAt.comp
      (g := invLocalEulerPoly (rankinSelbergSatakeMultiset A B))
      (f := fun s : ℂ ↦ (Ideal.absNorm v.asIdeal : ℂ) ^ (-s))
      (continuousAt_invLocalEulerPoly (rankinSelbergSatakeMultiset A B)
        ((Ideal.absNorm v.asIdeal : ℂ) ^ (-1 : ℂ)))
      hcpow_cont
    exact hcomp
  have hne : invRankinSelbergLocalFactor A B ((Ideal.absNorm v.asIdeal : ℂ) ^ (-1 : ℂ)) ≠ 0 := by
    rw [invRankinSelbergLocalFactor_def]
    refine invLocalEulerPoly_ne_zero_of_norm_mul_lt_one fun γ hγ ↦ ?_
    rcases mem_rankinSelbergSatakeMultiset_iff.mp hγ with ⟨α, hα, β, hβ, rfl⟩
    have hX_norm : ‖(Ideal.absNorm v.asIdeal : ℂ) ^ (-1 : ℂ)‖ =
        (Ideal.absNorm v.asIdeal : ℝ)⁻¹ := by
      rw [Complex.cpow_neg_one, norm_inv, Complex.norm_natCast]
    have hmul_lt : ‖α‖ * ‖β‖ < (Ideal.absNorm v.asIdeal : ℝ) := by
      calc ‖α‖ * ‖β‖
          < (Ideal.absNorm v.asIdeal : ℝ) ^ (1 / 2 : ℝ) *
            (Ideal.absNorm v.asIdeal : ℝ) ^ (1 / 2 : ℝ) :=
            mul_lt_mul'' (hA α hα) (hB β hβ) (norm_nonneg α) (norm_nonneg β)
        _ = (Ideal.absNorm v.asIdeal : ℝ) ^ ((1 / 2 : ℝ) + (1 / 2 : ℝ)) :=
            (Real.rpow_add hq_pos _ _).symm
        _ = (Ideal.absNorm v.asIdeal : ℝ) := by norm_num
    rw [norm_mul, hX_norm]
    exact (mul_inv_lt_iff₀ hq_pos).mpr (by simpa using hmul_lt)
  exact hasRealPoleOrderAtOne_zero_of_continuousAt hcont hne

/-- Multiplying $L$ by any finite product of local inverse Rankin–Selberg factors satisfying the
strict Jacquet–Shalika local bound preserves the exact real-axis pole order at $s = 1$. -/
theorem hasRealPoleOrderAtOne_mul_finset_invRankinSelbergLocalFactor
    {L : ℂ → ℂ} {k : ℤ} (hL : HasRealPoleOrderAtOne L k)
    (T : Finset (HeightOneSpectrum (𝓞 F))) (A B : HeightOneSpectrum (𝓞 F) → Multiset ℂ)
    (hA : ∀ v ∈ T, ∀ α ∈ A v, ‖α‖ < (Ideal.absNorm v.asIdeal : ℝ) ^ (1 / 2 : ℝ))
    (hB : ∀ v ∈ T, ∀ β ∈ B v, ‖β‖ < (Ideal.absNorm v.asIdeal : ℝ) ^ (1 / 2 : ℝ)) :
    HasRealPoleOrderAtOne
      (fun s : ℂ ↦ L s * ∏ v ∈ T,
        invRankinSelbergLocalFactor (A v) (B v) ((Ideal.absNorm v.asIdeal : ℂ) ^ (-s))) k := by
  have hprod : HasRealPoleOrderAtOne
      (fun s : ℂ ↦ ∏ v ∈ T,
        invRankinSelbergLocalFactor (A v) (B v) ((Ideal.absNorm v.asIdeal : ℂ) ^ (-s))) 0 := by
    simpa using HasRealPoleOrderAtOne.prod T
      (fun v s ↦ invRankinSelbergLocalFactor (A v) (B v) ((Ideal.absNorm v.asIdeal : ℂ) ^ (-s)))
      (fun _ ↦ 0)
      fun v hv ↦ hasRealPoleOrderAtOne_invRankinSelbergLocalFactor_zero v (hA v hv) (hB v hv)
  simpa using hL.mul hprod

/-- Multiplying $L$ by the inverse of any finite product of local inverse Rankin–Selberg factors
satisfying the strict Jacquet–Shalika local bound preserves the exact real-axis pole order at
$s = 1$. -/
theorem hasRealPoleOrderAtOne_mul_finset_invRankinSelbergLocalFactor_inv
    {L : ℂ → ℂ} {k : ℤ} (hL : HasRealPoleOrderAtOne L k)
    (T : Finset (HeightOneSpectrum (𝓞 F))) (A B : HeightOneSpectrum (𝓞 F) → Multiset ℂ)
    (hA : ∀ v ∈ T, ∀ α ∈ A v, ‖α‖ < (Ideal.absNorm v.asIdeal : ℝ) ^ (1 / 2 : ℝ))
    (hB : ∀ v ∈ T, ∀ β ∈ B v, ‖β‖ < (Ideal.absNorm v.asIdeal : ℝ) ^ (1 / 2 : ℝ)) :
    HasRealPoleOrderAtOne
      (fun s : ℂ ↦ L s * (∏ v ∈ T,
        invRankinSelbergLocalFactor (A v) (B v) ((Ideal.absNorm v.asIdeal : ℂ) ^ (-s)))⁻¹) k := by
  have hprod : HasRealPoleOrderAtOne
      (fun s : ℂ ↦ ∏ v ∈ T,
        invRankinSelbergLocalFactor (A v) (B v) ((Ideal.absNorm v.asIdeal : ℂ) ^ (-s))) 0 := by
    simpa using HasRealPoleOrderAtOne.prod T
      (fun v s ↦ invRankinSelbergLocalFactor (A v) (B v) ((Ideal.absNorm v.asIdeal : ℂ) ^ (-s)))
      (fun _ ↦ 0)
      fun v hv ↦ hasRealPoleOrderAtOne_invRankinSelbergLocalFactor_zero v (hA v hv) (hB v hv)
  simpa using hL.mul hprod.inv

/-- Multiplying $L$ by any finite product of local inverse Rankin–Selberg factors under the strict
Jacquet–Shalika local bound leaves the asymptotic log-pole ratio invariant. -/
theorem tendsto_logPoleRatio_mul_finset_invRankinSelbergLocalFactor
    {L Z : ℂ → ℂ} {k : ℤ} (hL : HasRealPoleOrderAtOne L k) (hZ : HasRealPoleOrderAtOne Z 1)
    (T : Finset (HeightOneSpectrum (𝓞 F))) (A B : HeightOneSpectrum (𝓞 F) → Multiset ℂ)
    (hA : ∀ v ∈ T, ∀ α ∈ A v, ‖α‖ < (Ideal.absNorm v.asIdeal : ℝ) ^ (1 / 2 : ℝ))
    (hB : ∀ v ∈ T, ∀ β ∈ B v, ‖β‖ < (Ideal.absNorm v.asIdeal : ℝ) ^ (1 / 2 : ℝ)) :
    Tendsto
      (logPoleRatio
        (fun s : ℂ ↦ L s * ∏ v ∈ T,
          invRankinSelbergLocalFactor (A v) (B v) ((Ideal.absNorm v.asIdeal : ℂ) ^ (-s))) Z)
      (𝓝[>] (1 : ℝ)) (𝓝 (k : ℝ)) :=
  tendsto_logPoleRatio_of_hasRealPoleOrderAtOne
    (hasRealPoleOrderAtOne_mul_finset_invRankinSelbergLocalFactor hL T A B hA hB) hZ

/-- Multiplying $L$ by the inverse of any finite product of local inverse Rankin–Selberg factors
under the strict Jacquet–Shalika local bound leaves the asymptotic log-pole ratio invariant. -/
theorem tendsto_logPoleRatio_mul_finset_invRankinSelbergLocalFactor_inv
    {L Z : ℂ → ℂ} {k : ℤ} (hL : HasRealPoleOrderAtOne L k) (hZ : HasRealPoleOrderAtOne Z 1)
    (T : Finset (HeightOneSpectrum (𝓞 F))) (A B : HeightOneSpectrum (𝓞 F) → Multiset ℂ)
    (hA : ∀ v ∈ T, ∀ α ∈ A v, ‖α‖ < (Ideal.absNorm v.asIdeal : ℝ) ^ (1 / 2 : ℝ))
    (hB : ∀ v ∈ T, ∀ β ∈ B v, ‖β‖ < (Ideal.absNorm v.asIdeal : ℝ) ^ (1 / 2 : ℝ)) :
    Tendsto
      (logPoleRatio
        (fun s : ℂ ↦ L s * (∏ v ∈ T,
          invRankinSelbergLocalFactor (A v) (B v) ((Ideal.absNorm v.asIdeal : ℂ) ^ (-s)))⁻¹) Z)
      (𝓝[>] (1 : ℝ)) (𝓝 (k : ℝ)) :=
  tendsto_logPoleRatio_of_hasRealPoleOrderAtOne
    (hasRealPoleOrderAtOne_mul_finset_invRankinSelbergLocalFactor_inv hL T A B hA hB) hZ

private lemma tendsto_finset_sum_real {α β : Type*} {l : Filter α} (S : Finset β)
    (f : β → α → ℝ) (g : β → ℝ) (h : ∀ i ∈ S, Tendsto (f i) l (𝓝 (g i))) :
    Tendsto (fun a ↦ ∑ i ∈ S, f i a) l (𝓝 (∑ i ∈ S, g i)) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | insert a s ha ih =>
    simpa [Finset.sum_insert ha] using
      (h a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

/-- On any infinite set $E$ of prime ideals of $F$, the finite partial sums of the naive
Jacquet–Shalika pointwise majorant $\sum_{\mathfrak{p} \in T} (\mathrm{N}\mathfrak{p})^{1 - \sigma}$
eventually exceed any real threshold $M$ as $\sigma \to 1^+$. -/
theorem exists_finset_sum_rpow_one_sub_gt_of_infinite
    {E : Set (HeightOneSpectrum (𝓞 F))} (hE : E.Infinite) (M : ℝ) :
    ∀ᶠ σ : ℝ in 𝓝[>] (1 : ℝ),
      ∃ T : Finset E, M < ∑ v ∈ T, (Ideal.absNorm v.1.asIdeal : ℝ) ^ (1 - σ) := by
  have _ : Infinite E := hE.to_subtype
  obtain ⟨N, hN⟩ := exists_nat_gt M
  obtain ⟨T, hTcard⟩ := Infinite.exists_subset_card_eq E N
  have hlim_each : ∀ v : E,
      Tendsto (fun σ : ℝ ↦ (Ideal.absNorm v.1.asIdeal : ℝ) ^ (1 - σ))
        (𝓝[>] (1 : ℝ)) (𝓝 (1 : ℝ)) := by
    intro v
    have hpos : (0 : ℝ) < (Ideal.absNorm v.1.asIdeal : ℝ) := absNorm_pos_real v.1
    have hcont : ContinuousAt (fun σ : ℝ ↦ (Ideal.absNorm v.1.asIdeal : ℝ) ^ (1 - σ)) 1 :=
      (Real.continuousAt_const_rpow hpos.ne').comp (continuousAt_const.sub continuousAt_id)
    simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
  have hlim_sum :
      Tendsto (fun σ : ℝ ↦ ∑ v ∈ T, (Ideal.absNorm v.1.asIdeal : ℝ) ^ (1 - σ))
        (𝓝[>] (1 : ℝ)) (𝓝 (N : ℝ)) := by
    have hsum := tendsto_finset_sum_real T
      (fun v σ ↦ (Ideal.absNorm v.1.asIdeal : ℝ) ^ (1 - σ)) (fun _ ↦ 1) fun v _ ↦ hlim_each v
    simpa [hTcard] using hsum
  filter_upwards [hlim_sum.eventually (Ioi_mem_nhds hN)] with σ hσ
  exact ⟨T, hσ⟩

/-- Whenever the naive pointwise majorant $\sum_{\mathfrak{p} \in E}
(\mathrm{N}\mathfrak{p})^{1 - \sigma}$ is eventually summable as $\sigma \to 1^+$ on an infinite
set $E$ of prime ideals, it diverges to $+\infty$ as $\sigma \to 1^+$. -/
theorem tendsto_tsum_rpow_one_sub_atTop_of_infinite
    {E : Set (HeightOneSpectrum (𝓞 F))} (hE : E.Infinite)
    (hsum : ∀ᶠ σ : ℝ in 𝓝[>] (1 : ℝ),
      Summable fun v : E ↦ (Ideal.absNorm v.1.asIdeal : ℝ) ^ (1 - σ)) :
    Tendsto (fun σ : ℝ ↦ ∑' v : E, (Ideal.absNorm v.1.asIdeal : ℝ) ^ (1 - σ))
      (𝓝[>] (1 : ℝ)) atTop := by
  rw [tendsto_atTop]
  intro M
  filter_upwards [exists_finset_sum_rpow_one_sub_gt_of_infinite hE M, hsum] with σ hT hS
  rcases hT with ⟨T, hM⟩
  exact le_trans hM.le (hS.sum_le_tsum T fun v _ ↦ Real.rpow_nonneg (absNorm_pos_real v.1).le _)

/-- On any infinite set $E$ of prime ideals where the naive Jacquet–Shalika pointwise majorant is
eventually summable as $\sigma \to 1^+$, it is unbounded above as $\sigma \to 1^+$. -/
theorem not_isBoundedUnder_naive_js_majorant
    {E : Set (HeightOneSpectrum (𝓞 F))} (hE : E.Infinite)
    (hsum : ∀ᶠ σ : ℝ in 𝓝[>] (1 : ℝ),
      Summable fun v : E ↦ (Ideal.absNorm v.1.asIdeal : ℝ) ^ (1 - σ)) :
    ¬ Filter.IsBoundedUnder (· ≤ ·) (𝓝[>] (1 : ℝ))
      (fun σ : ℝ ↦ ∑' v : E, (Ideal.absNorm v.1.asIdeal : ℝ) ^ (1 - σ)) := by
  rintro ⟨M, hM⟩
  rw [Filter.eventually_map] at hM
  have hgt : ∀ᶠ σ : ℝ in 𝓝[>] (1 : ℝ),
      M + 1 ≤ ∑' v : E, (Ideal.absNorm v.1.asIdeal : ℝ) ^ (1 - σ) :=
    (tendsto_tsum_rpow_one_sub_atTop_of_infinite hE hsum).eventually (Ici_mem_atTop (M + 1))
  obtain ⟨σ, hle, hge⟩ := (hM.and hgt).exists
  linarith

/-- Cauchy–Schwarz inequality for prime-ideal Dirichlet sums over any subset $E$ of prime ideals
of $F$: for $\sigma > 1$, $L^2$-summability implies $L^1$-summability with
$\sum_{\mathfrak{p} \in E} \|f(\mathfrak{p})\| (\mathrm{N}\mathfrak{p})^{-\sigma} \le
\sqrt{P_E(\sigma)} \cdot \sqrt{\sum_{\mathfrak{p} \in E} \|f(\mathfrak{p})\|^2
(\mathrm{N}\mathfrak{p})^{-\sigma}}$. -/
theorem tsum_norm_mul_absNorm_rpow_le_sqrt_mul_sqrt
    {E : Set (HeightOneSpectrum (𝓞 F))} {β : Type*} [SeminormedAddCommGroup β]
    (f : E → β) {σ : ℝ} (hσ : 1 < σ)
    (hsq : Summable fun v : E ↦ ‖f v‖ ^ 2 * (Ideal.absNorm v.1.asIdeal : ℝ) ^ (-σ)) :
    Summable (fun v : E ↦ ‖f v‖ * (Ideal.absNorm v.1.asIdeal : ℝ) ^ (-σ)) ∧
      ∑' v : E, ‖f v‖ * (Ideal.absNorm v.1.asIdeal : ℝ) ^ (-σ) ≤
        Real.sqrt (E.primeIdealZetaSum σ) *
          Real.sqrt (∑' v : E, ‖f v‖ ^ 2 * (Ideal.absNorm v.1.asIdeal : ℝ) ^ (-σ)) := by
  have hw_sum : Summable fun v : E ↦ (Ideal.absNorm v.1.asIdeal : ℝ) ^ (-σ) :=
    TauCeti.summable_absNorm_rpow_subtype_of_one_lt E hσ
  have hw_nonneg : ∀ v : E, 0 ≤ (Ideal.absNorm v.1.asIdeal : ℝ) ^ (-σ) := fun v ↦
    Real.rpow_nonneg (absNorm_pos_real v.1).le _
  have h1_sum : Summable fun v : E ↦ ‖f v‖ * (Ideal.absNorm v.1.asIdeal : ℝ) ^ (-σ) := by
    refine Summable.of_nonneg_of_le (fun v ↦ mul_nonneg (norm_nonneg _) (hw_nonneg v)) ?_
      (hw_sum.add hsq)
    intro v
    have hsq_ineq : ‖f v‖ ≤ 1 + ‖f v‖ ^ 2 := by nlinarith [sq_nonneg (‖f v‖ - 1)]
    calc ‖f v‖ * (Ideal.absNorm v.1.asIdeal : ℝ) ^ (-σ)
        ≤ (1 + ‖f v‖ ^ 2) * (Ideal.absNorm v.1.asIdeal : ℝ) ^ (-σ) :=
          mul_le_mul_of_nonneg_right hsq_ineq (hw_nonneg v)
      _ = (Ideal.absNorm v.1.asIdeal : ℝ) ^ (-σ) +
            ‖f v‖ ^ 2 * (Ideal.absNorm v.1.asIdeal : ℝ) ^ (-σ) := by ring
  refine ⟨h1_sum, ?_⟩
  refine le_of_tendsto h1_sum.hasSum (Filter.Eventually.of_forall fun T : Finset E ↦ ?_)
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq T
    (fun v ↦ Real.sqrt ((Ideal.absNorm v.1.asIdeal : ℝ) ^ (-σ)))
    (fun v ↦ ‖f v‖ * Real.sqrt ((Ideal.absNorm v.1.asIdeal : ℝ) ^ (-σ)))
  have hlhs : ∑ v ∈ T,
      Real.sqrt ((Ideal.absNorm v.1.asIdeal : ℝ) ^ (-σ)) *
        (‖f v‖ * Real.sqrt ((Ideal.absNorm v.1.asIdeal : ℝ) ^ (-σ))) =
      ∑ v ∈ T, ‖f v‖ * (Ideal.absNorm v.1.asIdeal : ℝ) ^ (-σ) := by
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [mul_left_comm, Real.mul_self_sqrt (hw_nonneg v)]
  have hrhs1 : ∑ v ∈ T, (Real.sqrt ((Ideal.absNorm v.1.asIdeal : ℝ) ^ (-σ))) ^ 2 =
      ∑ v ∈ T, (Ideal.absNorm v.1.asIdeal : ℝ) ^ (-σ) :=
    Finset.sum_congr rfl fun v _ ↦ Real.sq_sqrt (hw_nonneg v)
  have hrhs2 : ∑ v ∈ T, (‖f v‖ * Real.sqrt ((Ideal.absNorm v.1.asIdeal : ℝ) ^ (-σ))) ^ 2 =
      ∑ v ∈ T, ‖f v‖ ^ 2 * (Ideal.absNorm v.1.asIdeal : ℝ) ^ (-σ) := by
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [mul_pow, Real.sq_sqrt (hw_nonneg v)]
  rw [hlhs, hrhs1, hrhs2] at hcs
  have hbound1 : ∑ v ∈ T, (Ideal.absNorm v.1.asIdeal : ℝ) ^ (-σ) ≤ E.primeIdealZetaSum σ := by
    rw [NumberField.Set.primeIdealZetaSum_def]
    exact hw_sum.sum_le_tsum T fun v _ ↦ hw_nonneg v
  have hbound2 : ∑ v ∈ T, ‖f v‖ ^ 2 * (Ideal.absNorm v.1.asIdeal : ℝ) ^ (-σ) ≤
      ∑' v : E, ‖f v‖ ^ 2 * (Ideal.absNorm v.1.asIdeal : ℝ) ^ (-σ) :=
    hsq.sum_le_tsum T fun v _ ↦ mul_nonneg (sq_nonneg _) (hw_nonneg v)
  have hsq_le : (∑ v ∈ T, ‖f v‖ * (Ideal.absNorm v.1.asIdeal : ℝ) ^ (-σ)) ^ 2 ≤
      E.primeIdealZetaSum σ *
        (∑' v : E, ‖f v‖ ^ 2 * (Ideal.absNorm v.1.asIdeal : ℝ) ^ (-σ)) :=
    hcs.trans (mul_le_mul hbound1 hbound2
      (Finset.sum_nonneg fun v _ ↦ mul_nonneg (sq_nonneg _) (hw_nonneg v))
      (NumberField.Set.primeIdealZetaSum_nonneg E σ))
  have hT_nonneg : 0 ≤ ∑ v ∈ T, ‖f v‖ * (Ideal.absNorm v.1.asIdeal : ℝ) ^ (-σ) :=
    Finset.sum_nonneg fun v _ ↦ mul_nonneg (norm_nonneg _) (hw_nonneg v)
  calc ∑ v ∈ T, ‖f v‖ * (Ideal.absNorm v.1.asIdeal : ℝ) ^ (-σ)
      = Real.sqrt ((∑ v ∈ T, ‖f v‖ * (Ideal.absNorm v.1.asIdeal : ℝ) ^ (-σ)) ^ 2) :=
        (Real.sqrt_sq hT_nonneg).symm
    _ ≤ Real.sqrt (E.primeIdealZetaSum σ *
          (∑' v : E, ‖f v‖ ^ 2 * (Ideal.absNorm v.1.asIdeal : ℝ) ^ (-σ))) :=
        Real.sqrt_le_sqrt hsq_le
    _ = Real.sqrt (E.primeIdealZetaSum σ) *
          Real.sqrt (∑' v : E, ‖f v‖ ^ 2 * (Ideal.absNorm v.1.asIdeal : ℝ) ^ (-σ)) :=
        Real.sqrt_mul (NumberField.Set.primeIdealZetaSum_nonneg E σ) _

/-- Density-zero Cauchy–Schwarz vanishing: on any set $E$ of prime ideals of Dirichlet density $0$,
any coefficient family satisfying the $L^2$-logarithmic Rankin–Selberg bound
$\sum_{\mathfrak{p} \in E} \|f(\mathfrak{p})\|^2 (\mathrm{N}\mathfrak{p})^{-\sigma} \le
C \log(1 / (\sigma - 1))$ has $o(\log(1 / (\sigma - 1)))$ $L^1$-contribution as $\sigma \to 1^+$.
-/
theorem tendsto_density_zero_cauchy_schwarz_div_log_zero
    {E : Set (HeightOneSpectrum (𝓞 F))} (hE : E.HasDirichletDensity 0)
    {β : Type*} [SeminormedAddCommGroup β] (f : E → β) {C : ℝ} (hC : 0 ≤ C)
    (hL2 : ∀ᶠ σ : ℝ in 𝓝[>] (1 : ℝ),
      Summable (fun v : E ↦ ‖f v‖ ^ 2 * (Ideal.absNorm v.1.asIdeal : ℝ) ^ (-σ)) ∧
      ∑' v : E, ‖f v‖ ^ 2 * (Ideal.absNorm v.1.asIdeal : ℝ) ^ (-σ) ≤
        C * Real.log (1 / (σ - 1))) :
    Tendsto
      (fun σ : ℝ ↦
        (∑' v : E, ‖f v‖ * (Ideal.absNorm v.1.asIdeal : ℝ) ^ (-σ)) / Real.log (1 / (σ - 1)))
      (𝓝[>] (1 : ℝ)) (𝓝 0) := by
  have hdens : Tendsto
      (fun σ : ℝ ↦ E.primeIdealZetaSum σ / Real.log (1 / (σ - 1)))
      (𝓝[>] (1 : ℝ)) (𝓝 0) :=
    (NumberField.Set.hasDirichletDensity_iff_tendsto_div_log_one_div_sub_one E 0).mp hE
  have hupper : Tendsto
      (fun σ : ℝ ↦ Real.sqrt (E.primeIdealZetaSum σ / Real.log (1 / (σ - 1))) * Real.sqrt C)
      (𝓝[>] (1 : ℝ)) (𝓝 0) := by
    have h1 := (Real.continuous_sqrt.tendsto 0).comp hdens
    simpa using h1.mul tendsto_const_nhds
  have hev_log : ∀ᶠ σ : ℝ in 𝓝[>] (1 : ℝ), 0 < Real.log (1 / (σ - 1)) :=
    (Real.tendsto_log_one_div_sub_atTop 1).eventually (Ioi_mem_atTop 0)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
  · filter_upwards [hev_log] with σ hlog_pos
    exact div_nonneg
      (tsum_nonneg fun v ↦ mul_nonneg (norm_nonneg _)
        (Real.rpow_nonneg (absNorm_pos_real v.1).le _))
      hlog_pos.le
  · filter_upwards [self_mem_nhdsWithin, hev_log, hL2] with σ (hσ : 1 < σ) hlog_pos ⟨hsq, hbound⟩
    have hcs := (tsum_norm_mul_absNorm_rpow_le_sqrt_mul_sqrt f hσ hsq).2
    have hsqrt_le :
        Real.sqrt (∑' v : E, ‖f v‖ ^ 2 * (Ideal.absNorm v.1.asIdeal : ℝ) ^ (-σ)) ≤
          Real.sqrt C * Real.sqrt (Real.log (1 / (σ - 1))) := by
      rw [← Real.sqrt_mul hC]
      exact Real.sqrt_le_sqrt hbound
    have hnum_le :
        ∑' v : E, ‖f v‖ * (Ideal.absNorm v.1.asIdeal : ℝ) ^ (-σ) ≤
          Real.sqrt (E.primeIdealZetaSum σ) *
            (Real.sqrt C * Real.sqrt (Real.log (1 / (σ - 1)))) :=
      hcs.trans (mul_le_mul_of_nonneg_left hsqrt_le (Real.sqrt_nonneg _))
    have hdiv_eq :
        Real.sqrt (E.primeIdealZetaSum σ) *
            (Real.sqrt C * Real.sqrt (Real.log (1 / (σ - 1)))) / Real.log (1 / (σ - 1)) =
          Real.sqrt (E.primeIdealZetaSum σ / Real.log (1 / (σ - 1))) * Real.sqrt C := by
      rw [Real.sqrt_div (NumberField.Set.primeIdealZetaSum_nonneg E σ)]
      have hsq_log : Real.sqrt (Real.log (1 / (σ - 1))) *
          Real.sqrt (Real.log (1 / (σ - 1))) = Real.log (1 / (σ - 1)) :=
        Real.mul_self_sqrt hlog_pos.le
      have hsqrt_ne : Real.sqrt (Real.log (1 / (σ - 1))) ≠ 0 :=
        (Real.sqrt_pos.mpr hlog_pos).ne'
      calc Real.sqrt (E.primeIdealZetaSum σ) *
              (Real.sqrt C * Real.sqrt (Real.log (1 / (σ - 1)))) / Real.log (1 / (σ - 1))
          = Real.sqrt (E.primeIdealZetaSum σ) *
              (Real.sqrt C * Real.sqrt (Real.log (1 / (σ - 1)))) /
              (Real.sqrt (Real.log (1 / (σ - 1))) * Real.sqrt (Real.log (1 / (σ - 1)))) := by
              rw [hsq_log]
        _ = Real.sqrt (E.primeIdealZetaSum σ) / Real.sqrt (Real.log (1 / (σ - 1))) *
              Real.sqrt C := by
              field_simp [hsqrt_ne]
    exact (div_le_div_of_nonneg_right hnum_le hlog_pos.le).trans_eq hdiv_eq

omit [NumberField F] in
private lemma isobaricRamifiedPrimes_single_subset {ι : Type*}
    {ramified : ι → Finset (HeightOneSpectrum (𝓞 F))}
    {S : Finset (HeightOneSpectrum (𝓞 F))} {a : ι} (ha : ramified a ⊆ S) :
    isobaricRamifiedPrimes ramified (Finsupp.single a 1) ⊆ S := by
  classical
  intro v hv
  rw [isobaricRamifiedPrimes_def, Finset.mem_biUnion] at hv
  rcases hv with ⟨b, hb, hvb⟩
  have hba : b = a := by simpa using hb
  subst hba; exact ha hvb

/-- Global uniqueness of unitary isobaric sums under $o(\log(1 / (\sigma - 1)))$ perturbations of
the logarithmic magnitudes of partial Rankin–Selberg $L$-functions against every cuspidal test
representation. -/
theorem isobaricSum_eq_of_log_norm_diff_isLittleO {ι : Type*}
    {ramified : ι → Finset (HeightOneSpectrum (𝓞 F))}
    {satake : ι → HeightOneSpectrum (𝓞 F) → Multiset ℂ}
    {partialL : Finset (HeightOneSpectrum (𝓞 F)) → ι → ι → ℂ → ℂ}
    (hF : IsRankinSelbergIsobaricFamily ramified satake partialL) {P Q : IsobaricSum ι}
    (hdiff : ∀ a : ι, ∃ S : Finset (HeightOneSpectrum (𝓞 F)),
      isobaricRamifiedPrimes ramified P ⊆ S ∧ isobaricRamifiedPrimes ramified Q ⊆ S ∧
      ramified a ⊆ S ∧
      (fun σ : ℝ ↦
        Real.log ‖isobaricPartialL partialL S P (Finsupp.single a 1) (σ : ℂ)‖ -
          Real.log ‖isobaricPartialL partialL S Q (Finsupp.single a 1) (σ : ℂ)‖)
        =o[𝓝[>] (1 : ℝ)] fun σ : ℝ ↦ Real.log (1 / (σ - 1))) :
    P = Q := by
  refine isobaricSum_eq_of_isobaricInner_single_eq fun a ↦ ?_
  rcases hdiff a with ⟨S, hP, hQ, ha, ho⟩
  have ha' := isobaricRamifiedPrimes_single_subset ha
  have hlimP := tendsto_log_norm_div_log_one_div_sub_one_of_hasRealPoleOrderAtOne
    (hasRealPoleOrderAtOne_isobaricPartialL hF hP ha')
  have hlimQ := tendsto_log_norm_div_log_one_div_sub_one_of_hasRealPoleOrderAtOne
    (hasRealPoleOrderAtOne_isobaricPartialL hF hQ ha')
  have hsub : Tendsto
      (fun σ : ℝ ↦
        (Real.log ‖isobaricPartialL partialL S P (Finsupp.single a 1) (σ : ℂ)‖ -
          Real.log ‖isobaricPartialL partialL S Q (Finsupp.single a 1) (σ : ℂ)‖) /
          Real.log (1 / (σ - 1)))
      (𝓝[>] (1 : ℝ))
      (𝓝 (((isobaricInner P (Finsupp.single a 1) : ℤ) : ℝ) -
        ((isobaricInner Q (Finsupp.single a 1) : ℤ) : ℝ))) := by
    simpa [sub_div] using hlimP.sub hlimQ
  have heq_sub : ((isobaricInner P (Finsupp.single a 1) : ℤ) : ℝ) -
      ((isobaricInner Q (Finsupp.single a 1) : ℤ) : ℝ) = 0 :=
    tendsto_nhds_unique hsub ho.tendsto_div_nhds_zero
  have heq_real : (isobaricInner P (Finsupp.single a 1) : ℝ) =
      (isobaricInner Q (Finsupp.single a 1) : ℝ) := by simpa [sub_eq_zero] using heq_sub
  exact_mod_cast heq_real

/-- **Density-zero perturbation uniqueness for unitary isobaric sums**: if the log-magnitude
difference of partial Rankin–Selberg $L$-functions against every cuspidal test representation is
eventually controlled by a constant plus an $L^2$-logarithmic perturbation over a set $E$ of prime
ideals of Dirichlet density $0$, then $P = Q$ globally. -/
theorem isobaricSum_eq_of_density_zero_perturbation {ι : Type*}
    {ramified : ι → Finset (HeightOneSpectrum (𝓞 F))}
    {satake : ι → HeightOneSpectrum (𝓞 F) → Multiset ℂ}
    {partialL : Finset (HeightOneSpectrum (𝓞 F)) → ι → ι → ℂ → ℂ}
    (hF : IsRankinSelbergIsobaricFamily ramified satake partialL)
    {E : Set (HeightOneSpectrum (𝓞 F))} (hE : E.HasDirichletDensity 0)
    {β : Type*} [SeminormedAddCommGroup β] (f : ι → E → β) {P Q : IsobaricSum ι}
    (hpert : ∀ a : ι, ∃ S : Finset (HeightOneSpectrum (𝓞 F)),
      isobaricRamifiedPrimes ramified P ⊆ S ∧ isobaricRamifiedPrimes ramified Q ⊆ S ∧
      ramified a ⊆ S ∧
      ∃ K C : ℝ, 0 ≤ C ∧
        (∀ᶠ σ : ℝ in 𝓝[>] (1 : ℝ),
          |Real.log ‖isobaricPartialL partialL S P (Finsupp.single a 1) (σ : ℂ)‖ -
            Real.log ‖isobaricPartialL partialL S Q (Finsupp.single a 1) (σ : ℂ)‖| ≤
            K + ∑' v : E, ‖f a v‖ * (Ideal.absNorm v.1.asIdeal : ℝ) ^ (-σ)) ∧
        (∀ᶠ σ : ℝ in 𝓝[>] (1 : ℝ),
          Summable (fun v : E ↦ ‖f a v‖ ^ 2 * (Ideal.absNorm v.1.asIdeal : ℝ) ^ (-σ)) ∧
          ∑' v : E, ‖f a v‖ ^ 2 * (Ideal.absNorm v.1.asIdeal : ℝ) ^ (-σ) ≤
            C * Real.log (1 / (σ - 1)))) :
    P = Q := by
  refine isobaricSum_eq_of_log_norm_diff_isLittleO hF fun a ↦ ?_
  rcases hpert a with ⟨S, hP, hQ, ha, K, C, hC, hbound, hL2⟩
  refine ⟨S, hP, hQ, ha, ?_⟩
  have hlog_top := Real.tendsto_log_one_div_sub_atTop (1 : ℝ)
  have hev_log : ∀ᶠ σ : ℝ in 𝓝[>] (1 : ℝ), 0 < Real.log (1 / (σ - 1)) :=
    hlog_top.eventually (Ioi_mem_atTop 0)
  rw [Asymptotics.isLittleO_iff_tendsto'
    (by filter_upwards [hev_log] with σ hσ h0; exact absurd h0 hσ.ne')]
  have hupper : Tendsto
      (fun σ : ℝ ↦
        (K + ∑' v : E, ‖f a v‖ * (Ideal.absNorm v.1.asIdeal : ℝ) ^ (-σ)) /
          Real.log (1 / (σ - 1))) (𝓝[>] (1 : ℝ)) (𝓝 0) := by
    simpa [add_div] using (tendsto_const_nhds.div_atTop hlog_top).add
      (tendsto_density_zero_cauchy_schwarz_div_log_zero hE (f a) hC hL2)
  have habs_zero : Tendsto
      (fun σ : ℝ ↦
        |Real.log ‖isobaricPartialL partialL S P (Finsupp.single a 1) (σ : ℂ)‖ -
          Real.log ‖isobaricPartialL partialL S Q (Finsupp.single a 1) (σ : ℂ)‖| /
          Real.log (1 / (σ - 1))) (𝓝[>] (1 : ℝ)) (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
    · filter_upwards [hev_log] with σ hlog_pos; exact div_nonneg (abs_nonneg _) hlog_pos.le
    · filter_upwards [hev_log, hbound] with σ hlog_pos hb
      exact div_le_div_of_nonneg_right hb hlog_pos.le
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine habs_zero.congr' ?_
  filter_upwards [hev_log] with σ hlog_pos
  rw [Real.norm_eq_abs, abs_div, abs_of_pos hlog_pos]

/-- **Density-zero perturbation Strong Multiplicity One** for single unitary cuspidal classes:
two unitary cuspidal representations whose partial Rankin–Selberg $L$-functions differ in log
magnitude by a constant plus an $L^2$-logarithmic perturbation over a density-zero set $E$ are
globally identical. -/
theorem cusp_eq_of_density_zero_perturbation {ι : Type*}
    {ramified : ι → Finset (HeightOneSpectrum (𝓞 F))}
    {satake : ι → HeightOneSpectrum (𝓞 F) → Multiset ℂ}
    {partialL : Finset (HeightOneSpectrum (𝓞 F)) → ι → ι → ℂ → ℂ}
    (hF : IsRankinSelbergIsobaricFamily ramified satake partialL)
    {E : Set (HeightOneSpectrum (𝓞 F))} (hE : E.HasDirichletDensity 0)
    {β : Type*} [SeminormedAddCommGroup β] (f : ι → E → β) {a b : ι}
    (hpert : ∀ c : ι, ∃ S : Finset (HeightOneSpectrum (𝓞 F)),
      ramified a ⊆ S ∧ ramified b ⊆ S ∧ ramified c ⊆ S ∧
      ∃ K C : ℝ, 0 ≤ C ∧
        (∀ᶠ σ : ℝ in 𝓝[>] (1 : ℝ),
          |Real.log ‖partialL S a c (σ : ℂ)‖ - Real.log ‖partialL S b c (σ : ℂ)‖| ≤
            K + ∑' v : E, ‖f c v‖ * (Ideal.absNorm v.1.asIdeal : ℝ) ^ (-σ)) ∧
        (∀ᶠ σ : ℝ in 𝓝[>] (1 : ℝ),
          Summable (fun v : E ↦ ‖f c v‖ ^ 2 * (Ideal.absNorm v.1.asIdeal : ℝ) ^ (-σ)) ∧
          ∑' v : E, ‖f c v‖ ^ 2 * (Ideal.absNorm v.1.asIdeal : ℝ) ^ (-σ) ≤
            C * Real.log (1 / (σ - 1)))) :
    a = b := by
  classical
  have hsum : (Finsupp.single a 1 : IsobaricSum ι) = Finsupp.single b 1 := by
    refine isobaricSum_eq_of_density_zero_perturbation hF hE f fun c ↦ ?_
    rcases hpert c with ⟨S, ha, hb, hc, K, C, hC, hbound, hL2⟩
    refine ⟨S, isobaricRamifiedPrimes_single_subset ha, isobaricRamifiedPrimes_single_subset hb,
      hc, K, C, hC, ?_, hL2⟩
    simpa [isobaricPartialL_single] using hbound
  by_contra hab
  have h0 : (Finsupp.single a 1 : IsobaricSum ι) a =
      (Finsupp.single b 1 : IsobaricSum ι) a := congrArg (· a) hsum
  simp [Finsupp.single_eq_of_ne hab] at h0

end FinitePlaceAndDensityZeroTolerance

section ShiftedIsobaricClassification

/-- Formal shifted isobaric sum $\boxplus_{(a, z)} (\pi_a \otimes |\det|^z)^{\boxplus m_{a, z}}$
with complex determinant-twist exponents $z \in \mathbb{C}$, encoded as a finitely supported
multiplicity function $(\iota \times \mathbb{C}) \to_0 \mathbb{N}$. -/
public abbrev ShiftedIsobaricSum (ι : Type*) : Type _ := (ι × ℂ) →₀ ℕ

variable {F : Type*} [Field F] {ι : Type*}

/-- Finite set of primes ramified for at least one shifted cuspidal summand of $P$. -/
noncomputable def shiftedIsobaricRamifiedPrimes
    (ramified : ι → Finset (HeightOneSpectrum (𝓞 F))) (P : ShiftedIsobaricSum ι) :
    Finset (HeightOneSpectrum (𝓞 F)) :=
  let := Classical.decEq (HeightOneSpectrum (𝓞 F))
  P.support.biUnion fun p ↦ ramified p.1

/-- Defining formula for `PaperLib.AutomorphicForm.shiftedIsobaricRamifiedPrimes`. -/
lemma shiftedIsobaricRamifiedPrimes_def
    (ramified : ι → Finset (HeightOneSpectrum (𝓞 F))) (P : ShiftedIsobaricSum ι) :
    shiftedIsobaricRamifiedPrimes ramified P =
      let := Classical.decEq (HeightOneSpectrum (𝓞 F))
      P.support.biUnion fun p ↦ ramified p.1 := by rfl

/-- Containment of ramified primes for each shifted cuspidal summand in the support of $P$. -/
lemma ramified_subset_of_shiftedIsobaricRamifiedPrimes_subset
    {ramified : ι → Finset (HeightOneSpectrum (𝓞 F))}
    {S : Finset (HeightOneSpectrum (𝓞 F))} {P : ShiftedIsobaricSum ι}
    (hS : shiftedIsobaricRamifiedPrimes ramified P ⊆ S) {p : ι × ℂ} (hp : p ∈ P.support) :
    ramified p.1 ⊆ S := by
  classical
  exact (Finset.subset_biUnion_of_mem (fun q : ι × ℂ ↦ ramified q.1) hp).trans hS

/-- Shifted Satake multiset at a prime ideal $v$ attached to a shifted isobaric sum
$P = \boxplus_{(a, z)} (\pi_a \otimes |\det|^z)^{\boxplus m_{a, z}}$, scaling each Satake
parameter of $\pi_a$ by $(\mathrm{N}v)^z$. -/
noncomputable def shiftedSatakeMultiset [NumberField F]
    (satake : ι → HeightOneSpectrum (𝓞 F) → Multiset ℂ)
    (P : ShiftedIsobaricSum ι) (v : HeightOneSpectrum (𝓞 F)) : Multiset ℂ :=
  P.sum fun p m ↦ m • ((satake p.1 v).map fun α ↦ α * (Ideal.absNorm v.asIdeal : ℂ) ^ p.2)

/-- Defining formula for `PaperLib.AutomorphicForm.shiftedSatakeMultiset`. -/
lemma shiftedSatakeMultiset_def [NumberField F]
    (satake : ι → HeightOneSpectrum (𝓞 F) → Multiset ℂ)
    (P : ShiftedIsobaricSum ι) (v : HeightOneSpectrum (𝓞 F)) :
    shiftedSatakeMultiset satake P v =
      P.sum fun p m ↦
        m • ((satake p.1 v).map fun α ↦ α * (Ideal.absNorm v.asIdeal : ℂ) ^ p.2) := by rfl

/-- Zero shifted isobaric sum has empty Satake multiset. -/
@[simp, grind =]
lemma shiftedSatakeMultiset_zero [NumberField F]
    (satake : ι → HeightOneSpectrum (𝓞 F) → Multiset ℂ) (v : HeightOneSpectrum (𝓞 F)) :
    shiftedSatakeMultiset satake (0 : ShiftedIsobaricSum ι) v = 0 := by
  simp [shiftedSatakeMultiset]

/-- Shifted Satake multiset of a single shifted cuspidal summand with multiplicity $m$. -/
@[simp, grind =]
lemma shiftedSatakeMultiset_single [NumberField F]
    (satake : ι → HeightOneSpectrum (𝓞 F) → Multiset ℂ)
    (p : ι × ℂ) (m : ℕ) (v : HeightOneSpectrum (𝓞 F)) :
    shiftedSatakeMultiset satake (Finsupp.single p m) v =
      m • ((satake p.1 v).map fun α ↦ α * (Ideal.absNorm v.asIdeal : ℂ) ^ p.2) := by
  simp [shiftedSatakeMultiset]

/-- Additivity of shifted Satake multisets under shifted isobaric sum. -/
@[simp, grind =]
theorem shiftedSatakeMultiset_add [NumberField F]
    (satake : ι → HeightOneSpectrum (𝓞 F) → Multiset ℂ)
    (P₁ P₂ : ShiftedIsobaricSum ι) (v : HeightOneSpectrum (𝓞 F)) :
    shiftedSatakeMultiset satake (P₁ + P₂) v =
      shiftedSatakeMultiset satake P₁ v + shiftedSatakeMultiset satake P₂ v := by
  simp only [shiftedSatakeMultiset]
  exact Finsupp.sum_add_index' (fun _ ↦ zero_nsmul _) (fun _ _ _ ↦ add_nsmul _ _ _)

/-- Shifted test partial Rankin–Selberg $L$-function
$L^S(s + z_0, P \times \pi_{a_0}^\vee) =
  \prod_{(a, z)} L^S(s + z_0 - z, \pi_a \times \pi_{a_0}^\vee)^{P(a, z)}$. -/
def shiftedTestPartialL
    (partialL : Finset (HeightOneSpectrum (𝓞 F)) → ι → ι → ℂ → ℂ)
    (S : Finset (HeightOneSpectrum (𝓞 F)))
    (P : ShiftedIsobaricSum ι) (a₀ : ι) (z₀ : ℂ) (s : ℂ) : ℂ :=
  ∏ p ∈ P.support, (partialL S p.1 a₀ (s + z₀ - p.2)) ^ (P p)

/-- Defining formula for `PaperLib.AutomorphicForm.shiftedTestPartialL`. -/
lemma shiftedTestPartialL_def
    (partialL : Finset (HeightOneSpectrum (𝓞 F)) → ι → ι → ℂ → ℂ)
    (S : Finset (HeightOneSpectrum (𝓞 F)))
    (P : ShiftedIsobaricSum ι) (a₀ : ι) (z₀ : ℂ) (s : ℂ) :
    shiftedTestPartialL partialL S P a₀ z₀ s =
      ∏ p ∈ P.support, (partialL S p.1 a₀ (s + z₀ - p.2)) ^ (P p) := by rfl

/-- Zero shifted isobaric sum has constant test partial $L$-function $1$. -/
@[simp, grind =]
lemma shiftedTestPartialL_zero
    (partialL : Finset (HeightOneSpectrum (𝓞 F)) → ι → ι → ℂ → ℂ)
    (S : Finset (HeightOneSpectrum (𝓞 F))) (a₀ : ι) (z₀ : ℂ) (s : ℂ) :
    shiftedTestPartialL partialL S 0 a₀ z₀ s = 1 := by
  simp [shiftedTestPartialL]

/-- Single-component evaluation of `PaperLib.AutomorphicForm.shiftedTestPartialL`. -/
@[simp, grind =]
lemma shiftedTestPartialL_single
    (partialL : Finset (HeightOneSpectrum (𝓞 F)) → ι → ι → ℂ → ℂ)
    (S : Finset (HeightOneSpectrum (𝓞 F))) (p : ι × ℂ) (m : ℕ) (a₀ : ι) (z₀ : ℂ) (s : ℂ) :
    shiftedTestPartialL partialL S (Finsupp.single p m) a₀ z₀ s =
      (partialL S p.1 a₀ (s + z₀ - p.2)) ^ m := by
  by_cases hm : m = 0
  · subst hm; simp [shiftedTestPartialL]
  · simp [shiftedTestPartialL, Finsupp.support_single _ hm]

/-- Multiplicativity of `PaperLib.AutomorphicForm.shiftedTestPartialL` under shifted isobaric
sum. -/
theorem shiftedTestPartialL_add
    (partialL : Finset (HeightOneSpectrum (𝓞 F)) → ι → ι → ℂ → ℂ)
    (S : Finset (HeightOneSpectrum (𝓞 F)))
    (P₁ P₂ : ShiftedIsobaricSum ι) (a₀ : ι) (z₀ : ℂ) (s : ℂ) :
    shiftedTestPartialL partialL S (P₁ + P₂) a₀ z₀ s =
      shiftedTestPartialL partialL S P₁ a₀ z₀ s * shiftedTestPartialL partialL S P₂ a₀ z₀ s := by
  classical
  let U := P₁.support ∪ P₂.support
  have h1 : ∀ P : ShiftedIsobaricSum ι, P.support ⊆ U →
      shiftedTestPartialL partialL S P a₀ z₀ s =
        ∏ p ∈ U, (partialL S p.1 a₀ (s + z₀ - p.2)) ^ (P p) := by
    intro P hP
    rw [shiftedTestPartialL]
    exact Finset.prod_subset hP fun p _ hp ↦ by simp [Finsupp.notMem_support_iff.mp hp]
  rw [h1 (P₁ + P₂) Finsupp.support_add, h1 P₁ Finset.subset_union_left,
    h1 P₂ Finset.subset_union_right, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun p _ ↦ ?_
  simp only [Finsupp.add_apply, pow_add]

variable [NumberField F]
  {ramified : ι → Finset (HeightOneSpectrum (𝓞 F))}
  {satake : ι → HeightOneSpectrum (𝓞 F) → Multiset ℂ}
  {partialL : Finset (HeightOneSpectrum (𝓞 F)) → ι → ι → ℂ → ℂ}

private lemma hasProd_finset_prod_shifted {α β : Type*} (S : Finset β)
    (f : β → α → ℂ) (g : β → ℂ) (h : ∀ i ∈ S, HasProd (f i) (g i)) :
    HasProd (fun a ↦ ∏ i ∈ S, f i a) (∏ i ∈ S, g i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simpa [Finset.prod_insert ha] using
      (h a (Finset.mem_insert_self a s)).mul (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

private lemma invRankinSelbergLocalFactor_shifted_sum
    (P : ShiftedIsobaricSum ι) (v : HeightOneSpectrum (𝓞 F)) (B : Multiset ℂ) (X : ℂ) :
    invRankinSelbergLocalFactor (shiftedSatakeMultiset satake P v) B X =
      ∏ p ∈ P.support,
        (invRankinSelbergLocalFactor (satake p.1 v) B
          ((Ideal.absNorm v.asIdeal : ℂ) ^ p.2 * X)) ^ (P p) := by
  classical
  have hsum : ∀ (T : Finset (ι × ℂ)) (g : ι × ℂ → Multiset ℂ),
      invRankinSelbergLocalFactor (∑ p ∈ T, g p) B X =
        ∏ p ∈ T, invRankinSelbergLocalFactor (g p) B X := by
    intro T g
    induction T using Finset.induction_on with
    | empty => simp
    | insert p t hp ih =>
      rw [Finset.sum_insert hp, invRankinSelbergLocalFactor_add_left, ih, Finset.prod_insert hp]
  have hnsmul : ∀ (m : ℕ) (A : Multiset ℂ),
      invRankinSelbergLocalFactor (m • A) B X = (invRankinSelbergLocalFactor A B X) ^ m := by
    intro m A
    induction m with
    | zero => simp
    | succ m ih => rw [succ_nsmul, invRankinSelbergLocalFactor_add_left, ih, pow_succ]
  simp only [shiftedSatakeMultiset, Finsupp.sum]
  rw [hsum]
  refine Finset.prod_congr rfl fun p _ ↦ ?_
  rw [hnsmul, invRankinSelbergLocalFactor_def, rankinSelbergSatakeMultiset_map_mul_left,
    invLocalEulerPoly_map_mul, ← invRankinSelbergLocalFactor_def]

/-- Exact Euler product representation of `PaperLib.AutomorphicForm.shiftedTestPartialL` on
$\mathrm{Re}(s) > 1$ whenever all shifts of $P$ satisfy $\mathrm{Re}(z) \le \mathrm{Re}(z_0)$,
determined solely by the shifted Satake multisets `shiftedSatakeMultiset satake P v` and
`satake a₀ v` outside $S$. -/
theorem hasProd_shiftedTestPartialL
    (hF : IsRankinSelbergIsobaricFamily ramified satake partialL)
    {S : Finset (HeightOneSpectrum (𝓞 F))} {P : ShiftedIsobaricSum ι} {a₀ : ι} {z₀ : ℂ}
    (hmax : ∀ p ∈ P.support, p.2.re ≤ z₀.re)
    (hS : shiftedIsobaricRamifiedPrimes ramified P ⊆ S) (ha₀ : ramified a₀ ⊆ S)
    {s : ℂ} (hs : 1 < s.re) :
    HasProd (fun v : HeightOneSpectrum (𝓞 F) ↦
      let := Classical.propDecidable
      if v ∈ S then (1 : ℂ) else
        (invRankinSelbergLocalFactor (shiftedSatakeMultiset satake P v)
          ((satake a₀ v).map (starRingEnd ℂ))
          ((Ideal.absNorm v.asIdeal : ℂ) ^ (-(s + z₀))))⁻¹)
      (shiftedTestPartialL partialL S P a₀ z₀ s) := by
  classical
  have hF' := (isRankinSelbergIsobaricFamily_iff ramified satake partialL).mp hF
  have hprod :
      HasProd (fun v : HeightOneSpectrum (𝓞 F) ↦
        ∏ p ∈ P.support,
          (let := Classical.propDecidable
          if v ∈ S then (1 : ℂ) else
            (invRankinSelbergLocalFactor (satake p.1 v) ((satake a₀ v).map (starRingEnd ℂ))
              ((Ideal.absNorm v.asIdeal : ℂ) ^ (-(s + z₀ - p.2))))⁻¹) ^ (P p))
        (shiftedTestPartialL partialL S P a₀ z₀ s) := by
    rw [shiftedTestPartialL_def]
    refine hasProd_finset_prod_shifted P.support _ _ fun p hp ↦ ?_
    have hre : 1 < (s + z₀ - p.2).re := by
      simp only [Complex.sub_re, Complex.add_re]
      linarith [hmax p hp]
    exact (hF'.1 S p.1 a₀
      (ramified_subset_of_shiftedIsobaricRamifiedPrimes_subset hS hp) ha₀ hre).pow (P p)
  refine hprod.congr_fun fun v ↦ ?_
  by_cases hv : v ∈ S
  · simp [hv]
  · simp only [hv, ↓reduceIte]
    rw [invRankinSelbergLocalFactor_shifted_sum, ← Finset.prod_inv_distrib]
    refine Finset.prod_congr rfl fun p _ ↦ ?_
    rw [inv_pow]
    congr 2
    have hq_ne : (Ideal.absNorm v.asIdeal : ℂ) ≠ 0 := by
      exact_mod_cast (mt Ideal.absNorm_eq_zero_iff.mp v.ne_bot)
    rw [← Complex.cpow_add _ _ hq_ne]
    congr 1
    ring

/-- Exact complex pole order of `PaperLib.AutomorphicForm.shiftedTestPartialL` at $s = 1$ equals the
multiplicity $P(a_0, z_0)$ whenever $\mathrm{Re}(z) \le \mathrm{Re}(z_0)$ for every $(a, z)$ in
the support of $P$. -/
theorem hasComplexPoleOrderAtOne_shiftedTestPartialL
    (hF : IsRankinSelbergIsobaricFamily ramified satake partialL)
    {S : Finset (HeightOneSpectrum (𝓞 F))} {P : ShiftedIsobaricSum ι} {a₀ : ι} {z₀ : ℂ}
    (hmax : ∀ p ∈ P.support, p.2.re ≤ z₀.re)
    (hS : shiftedIsobaricRamifiedPrimes ramified P ⊆ S) (ha₀ : ramified a₀ ⊆ S) :
    HasComplexPoleOrderAtOne (shiftedTestPartialL partialL S P a₀ z₀) (P (a₀, z₀) : ℤ) := by
  classical
  have hF' := (isRankinSelbergIsobaricFamily_iff ramified satake partialL).mp hF
  have h := HasComplexPoleOrderAtOne.prod P.support
    (fun p s ↦ (partialL S p.1 a₀ (s + z₀ - p.2)) ^ (P p))
    (fun p ↦ if p = (a₀, z₀) then (P p : ℤ) else 0)
    fun p hp ↦ by
      have hp_ram : ramified p.1 ⊆ S :=
        ramified_subset_of_shiftedIsobaricRamifiedPrimes_subset hS hp
      by_cases hpeq : p = (a₀, z₀)
      · subst hpeq
        have hdiag : HasComplexPoleOrderAtOne (partialL S a₀ a₀) 1 := by
          simpa using hasComplexPoleOrderAtOne_partialL hF hp_ram ha₀
        have hfun : (fun s : ℂ ↦ (partialL S a₀ a₀ (s + z₀ - z₀)) ^ (P (a₀, z₀))) =
            fun s : ℂ ↦ (partialL S a₀ a₀ s) ^ (P (a₀, z₀)) := by
          funext s; simp
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), hfun]
        simpa using hdiag.pow (P (a₀, z₀))
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hpeq)]
        let w : ℂ := 1 + z₀ - p.2
        have hw_re : 1 ≤ w.re := by
          simp only [w, Complex.sub_re, Complex.add_re, Complex.one_re]
          linarith [hmax p hp]
        have hor : p.1 ≠ a₀ ∨ w ≠ 1 := by
          by_cases h1 : p.1 = a₀
          · refine Or.inr fun hw ↦ hpeq ?_
            have h2 : p.2 = z₀ := by
              have hw' : 1 + z₀ - p.2 = 1 := hw
              linear_combination -hw'
            exact Prod.ext h1 h2
          · exact Or.inl h1
        have hcont_w := hF'.2.2 S p.1 a₀ hp_ram ha₀ hw_re hor
        have hshift_cont : ContinuousAt (fun s : ℂ ↦ s + z₀ - p.2) (1 : ℂ) :=
          (continuousAt_id.add continuousAt_const).sub continuousAt_const
        have hcomp_cont : ContinuousAt (fun s : ℂ ↦ partialL S p.1 a₀ (s + z₀ - p.2)) (1 : ℂ) :=
          ContinuousAt.comp (f := fun s : ℂ ↦ s + z₀ - p.2) hcont_w.1 hshift_cont
        have hzero : HasComplexPoleOrderAtOne
            (fun s : ℂ ↦ partialL S p.1 a₀ (s + z₀ - p.2)) 0 :=
          hasComplexPoleOrderAtOne_zero_of_continuousAt hcomp_cont hcont_w.2
        simpa using hzero.pow (P p)
  have hexp : (∑ p ∈ P.support, if p = (a₀, z₀) then (P p : ℤ) else 0) = (P (a₀, z₀) : ℤ) := by
    by_cases hmem : (a₀, z₀) ∈ P.support
    · rw [Finset.sum_eq_single (a₀, z₀)]
      · simp
      · intro p _ hpne; simp [hpne]
      · intro h; exact absurd hmem h
    · have h0 : P (a₀, z₀) = 0 := Finsupp.notMem_support_iff.mp hmem
      rw [Finset.sum_eq_zero]
      · simp [h0]
      · intro p hp; simp [show p ≠ (a₀, z₀) from fun heq ↦ hmem (heq ▸ hp)]
  rw [hexp] at h
  exact h

/-- Exact real-axis pole order of `PaperLib.AutomorphicForm.shiftedTestPartialL` along
$\sigma \to 1^+$
equals $P(a_0, z_0)$ whenever $\mathrm{Re}(z) \le \mathrm{Re}(z_0)$ for every $(a, z)$ in the
support of $P$. -/
theorem hasRealPoleOrderAtOne_shiftedTestPartialL
    (hF : IsRankinSelbergIsobaricFamily ramified satake partialL)
    {S : Finset (HeightOneSpectrum (𝓞 F))} {P : ShiftedIsobaricSum ι} {a₀ : ι} {z₀ : ℂ}
    (hmax : ∀ p ∈ P.support, p.2.re ≤ z₀.re)
    (hS : shiftedIsobaricRamifiedPrimes ramified P ⊆ S) (ha₀ : ramified a₀ ⊆ S) :
    HasRealPoleOrderAtOne (shiftedTestPartialL partialL S P a₀ z₀) (P (a₀, z₀) : ℤ) :=
  (hasComplexPoleOrderAtOne_shiftedTestPartialL hF hmax hS ha₀).toReal

/-- **Jacquet–Shalika Shifted Isobaric Classification**: if two bounded-exponent shifted isobaric
sums $P, Q : (\iota \times \mathbb{C}) \to_0 \mathbb{N}$ have identical unramified shifted Satake
multisets outside any finite set $S$ of prime ideals, then $P = Q$ globally. -/
theorem shiftedIsobaricSum_eq_of_satake_eq_outside_finset
    (hF : IsRankinSelbergIsobaricFamily ramified satake partialL)
    {S : Finset (HeightOneSpectrum (𝓞 F))} {P Q : ShiftedIsobaricSum ι}
    (hsat : ∀ v : HeightOneSpectrum (𝓞 F), v ∉ S →
      shiftedSatakeMultiset satake P v = shiftedSatakeMultiset satake Q v) :
    P = Q := by
  classical
  suffices hmain : ∀ n : ℕ, ∀ P Q : ShiftedIsobaricSum ι,
      P.support.card + Q.support.card = n →
      (∀ v : HeightOneSpectrum (𝓞 F), v ∉ S →
        shiftedSatakeMultiset satake P v = shiftedSatakeMultiset satake Q v) →
      P = Q from
    hmain (P.support.card + Q.support.card) P Q rfl hsat
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro P Q hcard hsatPQ
    by_cases hU : (P.support ∪ Q.support).Nonempty
    · obtain ⟨p₀, hp₀_mem, hp₀_max⟩ :=
        Finset.exists_max_image (P.support ∪ Q.support) (fun p : ι × ℂ ↦ p.2.re) hU
      have hmaxP : ∀ p ∈ P.support, p.2.re ≤ p₀.2.re := fun p hp ↦
        hp₀_max p (Finset.mem_union_left _ hp)
      have hmaxQ : ∀ q ∈ Q.support, q.2.re ≤ p₀.2.re := fun q hq ↦
        hp₀_max q (Finset.mem_union_right _ hq)
      let S' : Finset (HeightOneSpectrum (𝓞 F)) :=
        S ∪ shiftedIsobaricRamifiedPrimes ramified P ∪
          shiftedIsobaricRamifiedPrimes ramified Q ∪ ramified p₀.1
      have hS_sub : S ⊆ S' := fun v hv ↦
        Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ hv))
      have hSP : shiftedIsobaricRamifiedPrimes ramified P ⊆ S' := fun v hv ↦
        Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ hv))
      have hSQ : shiftedIsobaricRamifiedPrimes ramified Q ⊆ S' := fun v hv ↦
        Finset.mem_union_left _ (Finset.mem_union_right _ hv)
      have hSa₀ : ramified p₀.1 ⊆ S' := fun v hv ↦ Finset.mem_union_right _ hv
      have hL_eq : ∀ σ : ℝ, 1 < σ →
          shiftedTestPartialL partialL S' P p₀.1 p₀.2 (σ : ℂ) =
            shiftedTestPartialL partialL S' Q p₀.1 p₀.2 (σ : ℂ) := by
        intro σ hσ
        have hσc : (1 : ℝ) < (σ : ℂ).re := by simp [hσ]
        have h1 := hasProd_shiftedTestPartialL hF hmaxP hSP hSa₀ hσc
        have h2 := hasProd_shiftedTestPartialL hF hmaxQ hSQ hSa₀ hσc
        refine h1.unique (h2.congr_fun fun v ↦ ?_)
        by_cases hv : v ∈ S'
        · simp [hv]
        · have hvS : v ∉ S := fun hmem ↦ hv (hS_sub hmem)
          simp [hv, hsatPQ v hvS]
      have hpoleP := hasRealPoleOrderAtOne_shiftedTestPartialL hF hmaxP hSP hSa₀
      have hpoleQ := hasRealPoleOrderAtOne_shiftedTestPartialL hF hmaxQ hSQ hSa₀
      have hmult_eq_int : (P p₀ : ℤ) = (Q p₀ : ℤ) :=
        hpoleP.unique_of_eq_on_Ioi hpoleQ hL_eq
      have hmult_eq : P p₀ = Q p₀ := by exact_mod_cast hmult_eq_int
      have hp₀_ne : P p₀ ≠ 0 := by
        rcases Finset.mem_union.mp hp₀_mem with h1 | h2
        · exact Finsupp.mem_support_iff.mp h1
        · rw [hmult_eq]; exact Finsupp.mem_support_iff.mp h2
      have hp₀_P : p₀ ∈ P.support := Finsupp.mem_support_iff.mpr hp₀_ne
      have hp₀_Q : p₀ ∈ Q.support := Finsupp.mem_support_iff.mpr (hmult_eq ▸ hp₀_ne)
      let P' : ShiftedIsobaricSum ι := P.erase p₀
      let Q' : ShiftedIsobaricSum ι := Q.erase p₀
      have hP_split : P = Finsupp.single p₀ (P p₀) + P' := by
        ext p
        by_cases hp : p = p₀
        · subst hp; simp [P']
        · simp [P', Ne.symm hp, Finsupp.erase_ne hp]
      have hQ_split : Q = Finsupp.single p₀ (P p₀) + Q' := by
        ext p
        by_cases hp : p = p₀
        · subst hp; simp [Q', hmult_eq]
        · simp [Q', Ne.symm hp, Finsupp.erase_ne hp]
      have hsat_peel : ∀ v : HeightOneSpectrum (𝓞 F), v ∉ S →
          shiftedSatakeMultiset satake P' v = shiftedSatakeMultiset satake Q' v := by
        intro v hv
        have hEq := hsatPQ v hv
        rw [hP_split, hQ_split, shiftedSatakeMultiset_add, shiftedSatakeMultiset_add] at hEq
        exact add_left_cancel hEq
      have hcard_lt : P'.support.card + Q'.support.card < n := by
        have h1 : P'.support.card < P.support.card := by
          rw [show P'.support = P.support.erase p₀ from Finsupp.support_erase]
          exact Finset.card_erase_lt_of_mem hp₀_P
        have h2 : Q'.support.card < Q.support.card := by
          rw [show Q'.support = Q.support.erase p₀ from Finsupp.support_erase]
          exact Finset.card_erase_lt_of_mem hp₀_Q
        omega
      have hPQ' : P' = Q' := ih _ hcard_lt P' Q' rfl hsat_peel
      rw [hP_split, hQ_split, hPQ']
    · rw [Finset.not_nonempty_iff_eq_empty, Finset.union_eq_empty] at hU
      have hP0 : P = 0 := Finsupp.support_eq_empty.mp hU.1
      have hQ0 : Q = 0 := Finsupp.support_eq_empty.mp hU.2
      rw [hP0, hQ0]

end ShiftedIsobaricClassification

end PaperLib.AutomorphicForm
