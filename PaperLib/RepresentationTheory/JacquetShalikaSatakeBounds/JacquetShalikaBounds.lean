module

public import PaperLib.RepresentationTheory.JacquetShalikaSatakeBounds.UnitarySatakeBound
public import PaperLib.RepresentationTheory.JacquetShalikaSatakeBounds.UnitLineNonvanishing

import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Complex.CauchyIntegral
import TauCeti.Analysis.Meromorphic.Conj

/-!
# Jacquet--Shalika Satake Bounds and $\mathrm{Re}(s) = 1$ Nonvanishing Synthesis

This module provides the local-to-global synthesis and non-degenerate witness suite completing the
Jacquet--Shalika unitarity Satake-parameter bound $q_v^{-1/2} < |\alpha_i| < q_v^{1/2}$ and
$\mathrm{Re}(s) = 1$ Euler-product nonvanishing theory:

1. **Exact $\mathrm{GL}_n$ Kirillov $L^2$-integrability characterization**:
   `kirillovL2Term_le_localRSCauchyCoeff_mul_pow`,
   `summable_kirillovL2Term_of_forall_mul_lt`, and the sharp equivalence
   `kirillovL2Term_summable_iff_lt_sqrt` / `kirillovL2Term_summable_iff_strict_unitarity`
   for all ranks $n \ge 1$ and $q > 1$.
2. **Local-to-global synthesis**:
   `satake_bound_of_kirillovL2_and_abscissa`,
   `inv_rank_le_abscissaOfAbsConv_le_one_of_differentiableOn`,
   `abscissaOfAbsConv_rank_one_eq_one_of_differentiableOn`,
   `jacquetShalika_satake_and_nonvanishing_package`, and
   `jacquetShalika_standardL_full_package_rat`.
3. **Instantiated non-degenerate witnesses**:
   `exists_nondegenerate_gl3_satake_witness` ($\mathrm{GL}_3$ off-circle Hermitian parameters
   strictly inside $(3^{-1/2}, 3^{1/2})$ with convergent Kirillov $L^2$-series) and
   `exists_nondegenerate_global_isobaric_witness` (nonempty finite place set $S$ over
   $\mathbb{Q}$, rank-$2$ isobaric family $\mathbf{1} \boxplus |\cdot|^{-i}$, abscissa
   sandwich $1/2 \le \sigma_a \le 1$, and nonvanishing on $\mathrm{Re}(s) = 1$).

## Scope notes

Self-contained under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace JacquetShalika

open Complex Finset Filter IsDedekindDomain MvPolynomial NumberField
open scoped BigOperators ComplexOrder NNReal Topology nonZeroDivisors

/-! ### Section 1: Exact $\mathrm{GL}_n$ Kirillov $L^2$-Integrability Equivalence -/

section KirillovEquivalence

/-- Termwise domination of the mirabolic Kirillov $L^2$-series by the local Rankin--Selberg Cauchy
coefficients at $s = 1$: `kirillovL2Term q 1 n α m ≤ localRSCauchyCoeff n α m * (q⁻¹) ^ m`. -/
theorem kirillovL2Term_le_localRSCauchyCoeff_mul_pow {q : ℝ} (hq : 0 < q) (n : ℕ)
    (α : Fin n → ℂ) (m : ℕ) :
    kirillovL2Term q 1 n α m ≤ localRSCauchyCoeff n α m * (q⁻¹) ^ m := by
  rw [kirillovL2Term_def, neg_one_mul, Real.rpow_neg hq.le, Real.rpow_natCast, ← inv_pow]
  refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (inv_nonneg.mpr hq.le) m)
  rw [kirillovLayerCoeff_def, localRSCauchyCoeff_def]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ ↦ sq_nonneg _
  intro μ hμ
  rw [mem_domYoungDiagrams_iff] at hμ ⊢
  exact ⟨hμ.1, hμ.2.trans (Nat.sub_le n 1)⟩

/-- Converse to `satake_bound_of_kirillovL2_summable`: for any rank $n$ and $q > 1$, the pairwise
bound $\|\alpha_i \overline{\alpha_j}\| < q$ implies convergence of the mirabolic Kirillov
$L^2$-series. -/
theorem summable_kirillovL2Term_of_forall_mul_lt {q : ℝ} (hq : 1 < q) {n : ℕ} (α : Fin n → ℂ)
    (hpair : ∀ i j : Fin n, ‖α i * star (α j)‖ < q) :
    Summable (kirillovL2Term q 1 n α) := by
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hq_inv_pos : 0 < q⁻¹ := inv_pos.mpr hq0
  have hb : ∀ i j : Fin n, ‖α i * star (α j)‖ * q⁻¹ < 1 := fun i j ↦ by
    calc ‖α i * star (α j)‖ * q⁻¹ < q * q⁻¹ := mul_lt_mul_of_pos_right (hpair i j) hq_inv_pos
      _ = 1 := mul_inv_cancel₀ hq0.ne'
  have hHasSum := hasSum_localRSCauchyCoeff_mul_pow α hq_inv_pos.le hb
  have hSummC : Summable (fun m : ℕ ↦ (localRSCauchyCoeff n α m : ℂ) * ((q⁻¹ : ℝ) : ℂ) ^ m) :=
    hHasSum.summable
  have hSummR : Summable (fun m : ℕ ↦ localRSCauchyCoeff n α m * (q⁻¹) ^ m) := by
    have hre := Complex.reCLM.summable hSummC
    refine hre.congr fun m ↦ ?_
    rw [Complex.reCLM_apply, ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
  exact hSummR.of_nonneg_of_le (fun m ↦ kirillovL2Term_nonneg hq0.le 1 n α m)
    (kirillovL2Term_le_localRSCauchyCoeff_mul_pow hq0 n α)

/-- Exact rank-$n$ equivalence between mirabolic Kirillov $L^2$-integrability and the upper
Jacquet--Shalika bound $\|\alpha_i\| < q^{1/2}$ for every Hermitian Satake tuple ($n \ge 1$,
$q > 1$). -/
theorem kirillovL2Term_summable_iff_lt_sqrt {q : ℝ} (hq : 1 < q) {n : ℕ} (hn : 1 ≤ n)
    {α : Fin n → ℂ} (hHerm : IsHermitianSatakeTuple α) :
    Summable (kirillovL2Term q 1 n α) ↔ ∀ i : Fin n, ‖α i‖ < q ^ (1 / 2 : ℝ) := by
  have hq0 : 0 < q := zero_lt_one.trans hq
  constructor
  · intro hKir i
    exact ((satake_bound_of_kirillovL2_summable hq hn hHerm hKir).2.1 i).2
  · intro hlt
    refine summable_kirillovL2Term_of_forall_mul_lt hq α fun i j ↦ ?_
    rw [norm_mul, norm_star]
    calc ‖α i‖ * ‖α j‖ < q ^ (1 / 2 : ℝ) * q ^ (1 / 2 : ℝ) :=
          mul_lt_mul' (hlt i).le (hlt j) (norm_nonneg _) (Real.rpow_pos_of_pos hq0 _)
      _ = q := by
          rw [← Real.rpow_add hq0]
          norm_num

/-- Exact rank-$n$ equivalence between mirabolic Kirillov $L^2$-integrability and the strict
two-sided Jacquet--Shalika unitarity bound $q^{-1/2} < \|\alpha_i\| < q^{1/2}$. -/
theorem kirillovL2Term_summable_iff_strict_unitarity {q : ℝ} (hq : 1 < q) {n : ℕ} (hn : 1 ≤ n)
    {α : Fin n → ℂ} (hHerm : IsHermitianSatakeTuple α) :
    Summable (kirillovL2Term q 1 n α) ↔
      ∀ i : Fin n, q ^ (-(1 / 2 : ℝ)) < ‖α i‖ ∧ ‖α i‖ < q ^ (1 / 2 : ℝ) :=
  ⟨fun hKir ↦ (satake_bound_of_kirillovL2_summable hq hn hHerm hKir).2.1,
    fun h ↦ (kirillovL2Term_summable_iff_lt_sqrt hq hn hHerm).mpr fun i ↦ (h i).2⟩

end KirillovEquivalence

/-! ### Section 2: Global-Local Jacquet--Shalika Synthesis -/

section GlobalLocalSynthesis

/-- Local-to-global synthesis from purely local Kirillov $L^2$-integrability and Hermitian
symmetry outside $S$: yields strict local Satake bounds $q_{\mathfrak{p}}^{-1/2} <
\|A(\mathfrak{p})_i\| < q_{\mathfrak{p}}^{1/2}$, local Rankin--Selberg convergence on
$\mathrm{Re}(s) \ge 1$, global abscissa sandwich $1/n \le \sigma_a \le 2$, and global
ideal-term summability for $\mathrm{Re}(s) > 2$. -/
theorem satake_bound_of_kirillovL2_and_abscissa (F : Type*) [Field F] [NumberField F]
    {n : ℕ} (hn : 1 ≤ n) (A : HeightOneSpectrum (𝓞 F) → Fin n → ℂ)
    (S : Finset (HeightOneSpectrum (𝓞 F)))
    (hHerm : ∀ p ∉ S, IsHermitianSatakeTuple (A p))
    (hKir : ∀ p ∉ S, Summable (kirillovL2Term (Ideal.absNorm p.asIdeal : ℝ) 1 n (A p))) :
    (∀ p ∉ S, ∀ i j : Fin n, ‖A p i * star (A p j)‖ < (Ideal.absNorm p.asIdeal : ℝ)) ∧
    (∀ p ∉ S, ∀ i : Fin n,
      (Ideal.absNorm p.asIdeal : ℝ) ^ (-(1 / 2 : ℝ)) < ‖A p i‖ ∧
        ‖A p i‖ < (Ideal.absNorm p.asIdeal : ℝ) ^ (1 / 2 : ℝ)) ∧
    (∀ p ∉ S, ∀ s : ℂ, 1 ≤ s.re →
      HasSum (fun m : ℕ ↦ (localRSCauchyCoeff n (A p) m : ℂ) *
          (Ideal.absNorm p.asIdeal : ℂ) ^ (-s * (m : ℂ)))
        (localRSFactor (A p) ((Ideal.absNorm p.asIdeal : ℂ) ^ (-s)))) ∧
    ((((1 / (n : ℝ)) : ℝ) : EReal) ≤ LSeries.abscissaOfAbsConv (TauCeti.normCoeff F
        (unramifiedRankinEulerData F A (fun p j ↦ star (A p j)) S).toIdealArithmeticFunction) ∧
      LSeries.abscissaOfAbsConv (TauCeti.normCoeff F
        (unramifiedRankinEulerData F A (fun p j ↦ star (A p j)) S).toIdealArithmeticFunction) ≤ 2) ∧
    (∀ s : ℂ, 2 < s.re → Summable (TauCeti.idealTerm F
      (unramifiedRankinEulerData F A (fun p j ↦ star (A p j)) S).toIdealArithmeticFunction s)) := by
  have hloc : ∀ p ∉ S,
      (∀ i j : Fin n, ‖A p i * star (A p j)‖ < (Ideal.absNorm p.asIdeal : ℝ)) ∧
      (∀ i : Fin n,
        (Ideal.absNorm p.asIdeal : ℝ) ^ (-(1 / 2 : ℝ)) < ‖A p i‖ ∧
          ‖A p i‖ < (Ideal.absNorm p.asIdeal : ℝ) ^ (1 / 2 : ℝ)) ∧
      (∀ s : ℂ, 1 ≤ s.re →
        HasSum (fun m : ℕ ↦ (localRSCauchyCoeff n (A p) m : ℂ) *
            (Ideal.absNorm p.asIdeal : ℂ) ^ (-s * (m : ℂ)))
          (localRSFactor (A p) ((Ideal.absNorm p.asIdeal : ℂ) ^ (-s)))) := by
    intro p hp
    have hq : (1 : ℝ) < (Ideal.absNorm p.asIdeal : ℝ) := by
      exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm p
    exact satake_bound_of_kirillovL2_summable hq hn (hHerm p hp) (hKir p hp)
  have hA_bd : ∀ p ∉ S, ∀ i : Fin n,
      ‖A p i‖ ≤ (Ideal.absNorm p.asIdeal : ℝ) ^ (1 / 2 : ℝ) :=
    fun p hp i ↦ ((hloc p hp).2.1 i).2.le
  refine ⟨fun p hp ↦ (hloc p hp).1, fun p hp ↦ (hloc p hp).2.1, fun p hp ↦ (hloc p hp).2.2,
    ⟨inv_rank_le_abscissaOfAbsConv_self_star F hn A S hHerm,
      abscissaOfAbsConv_self_le_two F A S hA_bd⟩,
    fun s hs ↦ summable_idealTerm_self_of_two_lt_re F A S hA_bd hs⟩

/-- Global abscissa sandwich $1/n \le \sigma_a(L^S(s, A \times \overline{A})) \le 1$, half-plane
convergence and equality on $\mathrm{Re}(s) > 1$, and real positivity $L^S(\sigma, A \times
\overline{A}) \ge 1$ whenever $L^S(s, A \times \overline{A})$ extends holomorphically to
$\{\mathrm{Re}(s) > 1\}$. -/
theorem inv_rank_le_abscissaOfAbsConv_le_one_of_differentiableOn
    (F : Type*) [Field F] [NumberField F] {n : ℕ} (hn : 1 ≤ n)
    (A : HeightOneSpectrum (𝓞 F) → Fin n → ℂ)
    (S : Finset (HeightOneSpectrum (𝓞 F)))
    (hHerm : ∀ p ∉ S, IsHermitianSatakeTuple (A p))
    (hA_bd : ∀ p ∉ S, ∀ i : Fin n, ‖A p i‖ ≤ (Ideal.absNorm p.asIdeal : ℝ) ^ (1 / 2 : ℝ))
    {L : ℂ → ℂ} (hL_diff : DifferentiableOn ℂ L {s : ℂ | 1 < s.re})
    (hL_eq : ∀ s : ℂ, 2 < s.re →
      L s = partialRankinDirichlet F A (fun p j ↦ star (A p j)) S s) :
    ((((1 / (n : ℝ)) : ℝ) : EReal) ≤ LSeries.abscissaOfAbsConv (TauCeti.normCoeff F
        (unramifiedRankinEulerData F A (fun p j ↦ star (A p j)) S).toIdealArithmeticFunction) ∧
      LSeries.abscissaOfAbsConv (TauCeti.normCoeff F
        (unramifiedRankinEulerData F A (fun p j ↦ star (A p j)) S).toIdealArithmeticFunction) ≤
          1) ∧
    (∀ s : ℂ, 1 < s.re →
      Summable (TauCeti.idealTerm F
        (unramifiedRankinEulerData F A (fun p j ↦ star (A p j)) S).toIdealArithmeticFunction s) ∧
      L s = partialRankinDirichlet F A (fun p j ↦ star (A p j)) S s) ∧
    (∀ σ : ℝ, 1 < σ → 1 ≤ (L (σ : ℂ)).re ∧ (L (σ : ℂ)).im = 0) := by
  let a := TauCeti.normCoeff F
    (unramifiedRankinEulerData F A (fun p j ↦ star (A p j)) S).toIdealArithmeticFunction
  have hge := inv_rank_le_abscissaOfAbsConv_self_star F hn A S hHerm
  have hle := abscissaOfAbsConv_self_le_one_of_differentiableOn F A S hA_bd hL_diff hL_eq
  have hhalf : ∀ s : ℂ, 1 < s.re →
      Summable (TauCeti.idealTerm F
        (unramifiedRankinEulerData F A (fun p j ↦ star (A p j)) S).toIdealArithmeticFunction s) ∧
      L s = partialRankinDirichlet F A (fun p j ↦ star (A p j)) S s := by
    have hΩ_open : IsOpen ({z : ℂ | (1 : ℝ) < z.re}) :=
      isOpen_lt continuous_const Complex.continuous_re
    have hΩ_conv : Convex ℝ ({z : ℂ | (1 : ℝ) < z.re}) :=
      convex_halfSpace_gt (Complex.reCLM.isLinear) _
    have hdir_diff : DifferentiableOn ℂ
        (partialRankinDirichlet F A (fun p j ↦ star (A p j)) S) {z : ℂ | 1 < z.re} := by
      rw [show partialRankinDirichlet F A (fun p j ↦ star (A p j)) S = LSeries a
        from funext (partialRankinDirichlet_def F A (fun p j ↦ star (A p j)) S)]
      refine (LSeries_differentiableOn a).mono fun z hz ↦ ?_
      exact lt_of_le_of_lt hle (EReal.coe_lt_coe_iff.mpr hz)
    have h3 : (3 : ℂ) ∈ ({z : ℂ | (1 : ℝ) < z.re}) := by norm_num
    have hev3 : L =ᶠ[𝓝 (3 : ℂ)] partialRankinDirichlet F A (fun p j ↦ star (A p j)) S := by
      filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
        (by norm_num : (2 : ℝ) < (3 : ℂ).re)] with z hz
      exact hL_eq z hz
    have heqOn : Set.EqOn L (partialRankinDirichlet F A (fun p j ↦ star (A p j)) S)
        {z : ℂ | 1 < z.re} :=
      (hL_diff.analyticOnNhd hΩ_open).eqOn_of_preconnected_of_eventuallyEq
        (hdir_diff.analyticOnNhd hΩ_open) hΩ_conv.isPreconnected h3 hev3
    intro s hs
    have hLS : LSeriesSummable a s :=
      _root_.LSeriesSummable_of_abscissaOfAbsConv_lt_re
        (lt_of_le_of_lt hle (EReal.coe_lt_coe_iff.mpr (by simpa using hs)))
    have hid := TauCeti.summable_idealTerm_of_nonneg F _
      (unramifiedRankinEulerData_self_star_nonneg F A S) hLS
    exact ⟨hid, heqOn hs⟩
  refine ⟨⟨hge, hle⟩, hhalf, fun σ hσ ↦ ?_⟩
  obtain ⟨hid, heq⟩ := hhalf (σ : ℂ) (by simpa using hσ)
  rw [heq]
  exact partialRankinDirichlet_self_star_ge_one F A S hid

/-- Exact abscissa $\sigma_a(L^S(s, A \times \overline{A})) = 1$ for any rank-$1$ Hermitian
Satake family whose self-dual series extends holomorphically to $\{\mathrm{Re}(s) > 1\}$. -/
theorem abscissaOfAbsConv_rank_one_eq_one_of_differentiableOn
    (F : Type*) [Field F] [NumberField F]
    (A : HeightOneSpectrum (𝓞 F) → Fin 1 → ℂ)
    (S : Finset (HeightOneSpectrum (𝓞 F)))
    (hHerm : ∀ p ∉ S, IsHermitianSatakeTuple (A p))
    (hA_bd : ∀ p ∉ S, ∀ i : Fin 1, ‖A p i‖ ≤ (Ideal.absNorm p.asIdeal : ℝ) ^ (1 / 2 : ℝ))
    {L : ℂ → ℂ} (hL_diff : DifferentiableOn ℂ L {s : ℂ | 1 < s.re})
    (hL_eq : ∀ s : ℂ, 2 < s.re →
      L s = partialRankinDirichlet F A (fun p j ↦ star (A p j)) S s) :
    LSeries.abscissaOfAbsConv (TauCeti.normCoeff F (unramifiedRankinEulerData F A
      (fun p j ↦ star (A p j)) S).toIdealArithmeticFunction) = 1 := by
  have hs := (inv_rank_le_abscissaOfAbsConv_le_one_of_differentiableOn F le_rfl A S hHerm hA_bd
    hL_diff hL_eq).1
  have h1 : (((1 / ((1 : ℕ) : ℝ)) : ℝ) : EReal) = 1 := by norm_num
  rw [h1] at hs
  exact le_antisymm hs.2 hs.1

/-- **End-to-End Local-to-Global Jacquet--Shalika Package**: for two Hermitian Satake families
$A_1, A_2$ of ranks $n_1, n_2 \ge 1$ satisfying local Kirillov $L^2$-integrability outside $S$ and
Rankin--Selberg meromorphic continuation past $\sigma_0 < 1/(n_1+n_2)$:
1. Both families satisfy strict local Satake bounds
   $q_{\mathfrak{p}}^{-1/2} < \|A_k(\mathfrak{p})_i\| < q_{\mathfrak{p}}^{1/2}$ outside $S$;
2. The mixed Rankin--Selberg series $L^S(s, A_1 \times \overline{A}_2)$ converges absolutely
   and equals $L_{12}(s)$ on $\{\mathrm{Re}(s) > 1\}$, while each self-dual continuation satisfies
   $L_{kk}(\sigma) \in \mathbb{R}$ and $L_{kk}(\sigma) \ge 1$ for real $\sigma > 1$;
3. For every $t \in \mathbb{R}$, $L_{12}(1 + it) \ne 0$. -/
theorem jacquetShalika_satake_and_nonvanishing_package (F : Type*) [Field F] [NumberField F]
    {n₁ n₂ : ℕ} (hn₁ : 1 ≤ n₁) (hn₂ : 1 ≤ n₂)
    (A₁ : HeightOneSpectrum (𝓞 F) → Fin n₁ → ℂ)
    (A₂ : HeightOneSpectrum (𝓞 F) → Fin n₂ → ℂ)
    (S : Finset (HeightOneSpectrum (𝓞 F))) (t : ℝ)
    (hHerm₁ : ∀ p ∉ S, IsHermitianSatakeTuple (A₁ p))
    (hHerm₂ : ∀ p ∉ S, IsHermitianSatakeTuple (A₂ p))
    (hKir₁ : ∀ p ∉ S, Summable (kirillovL2Term (Ideal.absNorm p.asIdeal : ℝ) 1 n₁ (A₁ p)))
    (hKir₂ : ∀ p ∉ S, Summable (kirillovL2Term (Ideal.absNorm p.asIdeal : ℝ) 1 n₂ (A₂ p)))
    {σ₀ : ℝ} (hσ₀ : σ₀ < 1 / ((n₁ + n₂ : ℕ) : ℝ))
    {L₁₁ L₂₂ L₁₂ : ℂ → ℂ}
    (hL₁₁_diff : DifferentiableOn ℂ L₁₁ {s : ℂ | 1 < s.re})
    (hL₁₁_an : ∀ x : ℝ, σ₀ < x → x < 1 → AnalyticAt ℂ L₁₁ (x : ℂ))
    (hL₁₁_pole : ∃ F₁ : ℂ → ℂ, AnalyticAt ℂ F₁ 1 ∧ ∀ᶠ s in 𝓝[≠] 1, (s - 1) * L₁₁ s = F₁ s)
    (hL₁₁_eq : ∀ s : ℂ, 2 < s.re →
      L₁₁ s = partialRankinDirichlet F A₁ (fun p i ↦ star (A₁ p i)) S s)
    (hL₂₂_diff : DifferentiableOn ℂ L₂₂ {s : ℂ | 1 < s.re})
    (hL₂₂_an : ∀ x : ℝ, σ₀ < x → x < 1 → AnalyticAt ℂ L₂₂ (x : ℂ))
    (hL₂₂_pole : ∃ F₂ : ℂ → ℂ, AnalyticAt ℂ F₂ 1 ∧ ∀ᶠ s in 𝓝[≠] 1, (s - 1) * L₂₂ s = F₂ s)
    (hL₂₂_eq : ∀ s : ℂ, 2 < s.re →
      L₂₂ s = partialRankinDirichlet F A₂ (fun p j ↦ star (A₂ p j)) S s)
    (hL₁₂_diff : DifferentiableOn ℂ L₁₂ {s : ℂ | 1 < s.re})
    (hL₁₂_an : ∀ x : ℝ, σ₀ < x → x ≤ 1 → AnalyticAt ℂ L₁₂ ((x : ℂ) + (t : ℂ) * Complex.I))
    (hL₁₂_eq : ∀ s : ℂ, 2 < s.re →
      L₁₂ s = partialRankinDirichlet F A₁ (fun p j ↦ star (A₂ p j)) S s) :
    (∀ p ∉ S, ∀ i : Fin n₁,
      (Ideal.absNorm p.asIdeal : ℝ) ^ (-(1 / 2 : ℝ)) < ‖A₁ p i‖ ∧
        ‖A₁ p i‖ < (Ideal.absNorm p.asIdeal : ℝ) ^ (1 / 2 : ℝ)) ∧
    (∀ p ∉ S, ∀ j : Fin n₂,
      (Ideal.absNorm p.asIdeal : ℝ) ^ (-(1 / 2 : ℝ)) < ‖A₂ p j‖ ∧
        ‖A₂ p j‖ < (Ideal.absNorm p.asIdeal : ℝ) ^ (1 / 2 : ℝ)) ∧
    (∀ s : ℂ, 1 < s.re →
      Summable (TauCeti.idealTerm F
        (unramifiedRankinEulerData F A₁ (fun p j ↦ star (A₂ p j)) S).toIdealArithmeticFunction s) ∧
      L₁₂ s = partialRankinDirichlet F A₁ (fun p j ↦ star (A₂ p j)) S s) ∧
    (∀ σ : ℝ, 1 < σ →
      (1 ≤ (L₁₁ (σ : ℂ)).re ∧ (L₁₁ (σ : ℂ)).im = 0) ∧
      (1 ≤ (L₂₂ (σ : ℂ)).re ∧ (L₂₂ (σ : ℂ)).im = 0)) ∧
    L₁₂ (1 + (t : ℂ) * Complex.I) ≠ 0 := by
  have hS₁ := satake_bound_of_kirillovL2_and_abscissa F hn₁ A₁ S hHerm₁ hKir₁
  have hS₂ := satake_bound_of_kirillovL2_and_abscissa F hn₂ A₂ S hHerm₂ hKir₂
  have hA₁_bd : ∀ p ∉ S, ∀ i : Fin n₁,
      ‖A₁ p i‖ ≤ (Ideal.absNorm p.asIdeal : ℝ) ^ (1 / 2 : ℝ) :=
    fun p hp i ↦ (hS₁.2.1 p hp i).2.le
  have hA₂_bd : ∀ p ∉ S, ∀ j : Fin n₂,
      ‖A₂ p j‖ ≤ (Ideal.absNorm p.asIdeal : ℝ) ^ (1 / 2 : ℝ) :=
    fun p hp j ↦ (hS₂.2.1 p hp j).2.le
  have hI₁ := inv_rank_le_abscissaOfAbsConv_le_one_of_differentiableOn F hn₁ A₁ S hHerm₁ hA₁_bd
    hL₁₁_diff hL₁₁_eq
  have hI₂ := inv_rank_le_abscissaOfAbsConv_le_one_of_differentiableOn F hn₂ A₂ S hHerm₂ hA₂_bd
    hL₂₂_diff hL₂₂_eq
  have hA₂bar_bd : ∀ p ∉ S, ∀ j : Fin n₂,
      ‖star (A₂ p j)‖ ≤ (Ideal.absNorm p.asIdeal : ℝ) ^ (1 / 2 : ℝ) := by
    intro p hp j
    rw [norm_star]
    exact hA₂_bd p hp j
  have hL₂₂_bar_eq : ∀ s : ℂ, 2 < s.re →
      L₂₂ s = partialRankinDirichlet F (fun p j ↦ star (A₂ p j))
        (fun p j ↦ star (star (A₂ p j))) S s := by
    intro s hs
    have hss : (fun p (j : Fin n₂) ↦ star (star (A₂ p j))) = A₂ := by ext p j; simp
    have hcomm : partialRankinDirichlet F (fun p j ↦ star (A₂ p j)) A₂ S s =
        partialRankinDirichlet F A₂ (fun p j ↦ star (A₂ p j)) S s := by
      rw [partialRankinDirichlet_def, partialRankinDirichlet_def]
      congr 1
      ext m
      simp only [TauCeti.normCoeff_eq_sum_normFiber]
      refine Finset.sum_congr rfl fun I _ ↦ ?_
      rw [unramifiedRankinEulerData_apply, unramifiedRankinEulerData_apply]
      by_cases hI : Ideal.IsPrimeTo (I : Ideal (𝓞 F)) (S : Set (HeightOneSpectrum (𝓞 F)))
      · rw [ite_eq_left hI, ite_eq_left hI, unramifiedRSCoeff_eq_sum_schur,
          unramifiedRSCoeff_eq_sum_schur]
        exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
      · rw [ite_eq_right hI, ite_eq_right hI]
    rw [hss, hcomm]
    exact hL₂₂_eq s hs
  have hmix : ∀ s : ℂ, 1 < s.re →
      Summable (TauCeti.idealTerm F
        (unramifiedRankinEulerData F A₁ (fun p j ↦ star (A₂ p j)) S).toIdealArithmeticFunction s) ∧
      L₁₂ s = partialRankinDirichlet F A₁ (fun p j ↦ star (A₂ p j)) S s := by
    have hΩ_open : IsOpen ({z : ℂ | (1 : ℝ) < z.re}) :=
      isOpen_lt continuous_const Complex.continuous_re
    have hΩ_conv : Convex ℝ ({z : ℂ | (1 : ℝ) < z.re}) :=
      convex_halfSpace_gt (Complex.reCLM.isLinear) _
    have hdir_diff : DifferentiableOn ℂ
        (partialRankinDirichlet F A₁ (fun p j ↦ star (A₂ p j)) S) {z : ℂ | 1 < z.re} := by
      have hab1 : LSeries.abscissaOfAbsConv (TauCeti.normCoeff F (unramifiedRankinEulerData F A₁
          (fun p j ↦ star (A₂ p j)) S).toIdealArithmeticFunction) ≤ 1 :=
        LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable fun y hy ↦
          (summable_unramifiedRankin_of_one_lt_re F A₁ (fun p j ↦ star (A₂ p j)) S
            hA₁_bd hA₂bar_bd hL₁₁_diff hL₁₁_eq hL₂₂_diff hL₂₂_bar_eq
            (by simpa using hy)).2.1
      rw [show partialRankinDirichlet F A₁ (fun p j ↦ star (A₂ p j)) S =
          LSeries (TauCeti.normCoeff F (unramifiedRankinEulerData F A₁
            (fun p j ↦ star (A₂ p j)) S).toIdealArithmeticFunction)
          from funext (partialRankinDirichlet_def F A₁ (fun p j ↦ star (A₂ p j)) S)]
      exact (LSeries_differentiableOn _).mono fun z hz ↦
        lt_of_le_of_lt hab1 (EReal.coe_lt_coe_iff.mpr hz)
    have h3 : (3 : ℂ) ∈ ({z : ℂ | (1 : ℝ) < z.re}) := by norm_num
    have hev3 : L₁₂ =ᶠ[𝓝 (3 : ℂ)] partialRankinDirichlet F A₁ (fun p j ↦ star (A₂ p j)) S := by
      filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
        (by norm_num : (2 : ℝ) < (3 : ℂ).re)] with z hz
      exact hL₁₂_eq z hz
    have heqOn : Set.EqOn L₁₂ (partialRankinDirichlet F A₁ (fun p j ↦ star (A₂ p j)) S)
        {z : ℂ | 1 < z.re} :=
      (hL₁₂_diff.analyticOnNhd hΩ_open).eqOn_of_preconnected_of_eventuallyEq
        (hdir_diff.analyticOnNhd hΩ_open) hΩ_conv.isPreconnected h3 hev3
    intro s hs
    exact ⟨(summable_unramifiedRankin_of_one_lt_re F A₁ (fun p j ↦ star (A₂ p j)) S
        hA₁_bd hA₂bar_bd hL₁₁_diff hL₁₁_eq hL₂₂_diff hL₂₂_bar_eq hs).1, heqOn hs⟩
  have hne : L₁₂ (1 + (t : ℂ) * Complex.I) ≠ 0 :=
    jacquetShalika_rankinSelbergL_ne_zero_on_line_one F (by omega : 0 < n₁ + n₂) A₁ A₂ S t
      hHerm₁ hHerm₂ hA₁_bd hA₂_bd hσ₀ hL₁₁_diff hL₁₁_an hL₁₁_pole hL₁₁_eq
      hL₂₂_diff hL₂₂_an hL₂₂_pole hL₂₂_eq hL₁₂_diff hL₁₂_an hL₁₂_eq
  exact ⟨hS₁.2.1, hS₂.2.1, hmix, fun σ hσ ↦ ⟨hI₁.2.2 σ hσ, hI₂.2.2 σ hσ⟩, hne⟩

/-- Complete unconditional synthesis over $\mathbb{Q}$ for a rank-$n$ ($n \ge 1$) Hermitian
Satake family satisfying local Kirillov $L^2$-integrability outside $S$, meromorphic continuation of
$L^S(s, A \times \overline{A})$ across $(0, 1]$ with at most a simple pole at $s = 1$, and
holomorphic continuation of $L^S(s, A)$ across $(0, 1] + it$. -/
theorem jacquetShalika_standardL_full_package_rat {n : ℕ} (hn : 1 ≤ n)
    (A : HeightOneSpectrum (𝓞 ℚ) → Fin n → ℂ)
    (S : Finset (HeightOneSpectrum (𝓞 ℚ))) (t : ℝ)
    (hHerm : ∀ p ∉ S, IsHermitianSatakeTuple (A p))
    (hKir : ∀ p ∉ S, Summable (kirillovL2Term (Ideal.absNorm p.asIdeal : ℝ) 1 n (A p)))
    {L₁ LA : ℂ → ℂ}
    (hLA_diff : DifferentiableOn ℂ LA {s : ℂ | 1 < s.re})
    (hLA_an : ∀ x : ℝ, 0 < x → x < 1 → AnalyticAt ℂ LA (x : ℂ))
    (hLA_pole : ∃ FA : ℂ → ℂ, AnalyticAt ℂ FA 1 ∧ ∀ᶠ s in 𝓝[≠] 1, (s - 1) * LA s = FA s)
    (hLA_eq : ∀ s : ℂ, 2 < s.re →
      LA s = partialRankinDirichlet ℚ A (fun p i ↦ star (A p i)) S s)
    (hL₁_diff : DifferentiableOn ℂ L₁ {s : ℂ | 1 < s.re})
    (hL₁_an : ∀ x : ℝ, 0 < x → x ≤ 1 → AnalyticAt ℂ L₁ ((x : ℂ) + (t : ℂ) * Complex.I))
    (hL₁_eq : ∀ s : ℂ, 2 < s.re →
      L₁ s = partialRankinDirichlet ℚ A (fun _ (_ : Fin 1) ↦ (1 : ℂ)) S s) :
    (∀ p ∉ S, ∀ i : Fin n,
      (Ideal.absNorm p.asIdeal : ℝ) ^ (-(1 / 2 : ℝ)) < ‖A p i‖ ∧
        ‖A p i‖ < (Ideal.absNorm p.asIdeal : ℝ) ^ (1 / 2 : ℝ)) ∧
    ((((1 / (n : ℝ)) : ℝ) : EReal) ≤ LSeries.abscissaOfAbsConv (TauCeti.normCoeff ℚ
        (unramifiedRankinEulerData ℚ A (fun p j ↦ star (A p j)) S).toIdealArithmeticFunction) ∧
      LSeries.abscissaOfAbsConv (TauCeti.normCoeff ℚ
        (unramifiedRankinEulerData ℚ A (fun p j ↦ star (A p j)) S).toIdealArithmeticFunction) ≤
          1) ∧
    (∀ σ : ℝ, 1 < σ → 1 ≤ (LA (σ : ℂ)).re ∧ (LA (σ : ℂ)).im = 0) ∧
    L₁ (1 + (t : ℂ) * Complex.I) ≠ 0 ∧
    partialDedekindZetaRat S (1 + (t : ℂ) * Complex.I) ≠ 0 := by
  have hS := satake_bound_of_kirillovL2_and_abscissa ℚ hn A S hHerm hKir
  have hA_bd : ∀ p ∉ S, ∀ i : Fin n,
      ‖A p i‖ ≤ (Ideal.absNorm p.asIdeal : ℝ) ^ (1 / 2 : ℝ) :=
    fun p hp i ↦ (hS.2.1 p hp i).2.le
  have hI := inv_rank_le_abscissaOfAbsConv_le_one_of_differentiableOn ℚ hn A S hHerm hA_bd
    hLA_diff hLA_eq
  have hne : L₁ (1 + (t : ℂ) * Complex.I) ≠ 0 :=
    jacquetShalika_standardL_ne_zero_on_line_one_rat A S t hHerm hA_bd
      hLA_diff hLA_an hLA_pole hLA_eq hL₁_diff hL₁_an hL₁_eq
  have hzeta : partialDedekindZetaRat S (1 + (t : ℂ) * Complex.I) ≠ 0 :=
    partialDedekindZetaRat_ne_zero_of_one_le_re S (by simp)
  exact ⟨hS.2.1, hI.1, hI.2.2, hne, hzeta⟩

end GlobalLocalSynthesis

/-! ### Section 3: Non-Degenerate Instantiated Witness Suite -/

section NonDegenerateWitnesses

/-- Concrete $\mathrm{GL}_3$ non-tempered Hermitian Satake witness at $q = 3$ with parameters
$(1, 3^{1/4}, 3^{-1/4})$: genuinely off the Ramanujan circle ($\|\alpha_1\| \ne 1$), Hermitian,
Kirillov $L^2$-integrable by `kirillovL2Term_summable_iff_lt_sqrt`, and strictly within
$(3^{-1/2}, 3^{1/2})$. -/
theorem exists_nondegenerate_gl3_satake_witness :
    let α : Fin 3 → ℂ :=
      ![(1 : ℂ), ((3 ^ (1 / 4 : ℝ) : ℝ) : ℂ), ((3 ^ (-(1 / 4 : ℝ) : ℝ) : ℝ) : ℂ)]
    IsHermitianSatakeTuple α ∧
      Summable (kirillovL2Term 3 1 3 α) ∧
      ‖α 1‖ ≠ 1 ∧
      (∀ i : Fin 3, (3 : ℝ) ^ (-(1 / 2 : ℝ)) < ‖α i‖ ∧ ‖α i‖ < (3 : ℝ) ^ (1 / 2 : ℝ)) ∧
      (∀ k : ℕ, 1 ≤ localRSCauchyCoeff 3 α (3 * k)) := by
  let α : Fin 3 → ℂ :=
    ![(1 : ℂ), ((3 ^ (1 / 4 : ℝ) : ℝ) : ℂ), ((3 ^ (-(1 / 4 : ℝ) : ℝ) : ℝ) : ℂ)]
  have hα_app : α = Fin.append ![(1 : ℂ)]
      ![((3 ^ (1 / 4 : ℝ) : ℝ) : ℂ), ((3 ^ (-(1 / 4 : ℝ) : ℝ) : ℝ) : ℂ)] := by
    ext i
    fin_cases i <;> rfl
  have hHerm1 : IsHermitianSatakeTuple ![(1 : ℂ)] :=
    isHermitianSatakeTuple_of_norm_eq_one fun _ ↦ by simp
  have hHerm2 : IsHermitianSatakeTuple
      ![((3 ^ (1 / 4 : ℝ) : ℝ) : ℂ), ((3 ^ (-(1 / 4 : ℝ) : ℝ) : ℝ) : ℂ)] :=
    isHermitianSatakeTuple_gl2_complementary (by positivity : (0 : ℝ) < 3) (1 / 4)
  have hHerm : IsHermitianSatakeTuple α := hα_app ▸ hHerm1.append hHerm2
  have h3 : (1 : ℝ) < 3 := by norm_num
  have hlt : ∀ i : Fin 3, ‖α i‖ < (3 : ℝ) ^ (1 / 2 : ℝ) := by
    intro i
    fin_cases i
    · have h1 : (1 : ℝ) < (3 : ℝ) ^ (1 / 2 : ℝ) := Real.one_lt_rpow h3 (by norm_num)
      simpa [α] using h1
    · have hnn : 0 ≤ (3 : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_nonneg (by positivity) _
      change ‖((3 ^ (1 / 4 : ℝ) : ℝ) : ℂ)‖ < (3 : ℝ) ^ (1 / 2 : ℝ)
      rw [Complex.norm_real, Real.norm_of_nonneg hnn]
      exact (Real.rpow_lt_rpow_left_iff h3).mpr (by norm_num)
    · have hnn : 0 ≤ (3 : ℝ) ^ (-(1 / 4 : ℝ)) := Real.rpow_nonneg (by positivity) _
      change ‖((3 ^ (-(1 / 4 : ℝ) : ℝ) : ℝ) : ℂ)‖ < (3 : ℝ) ^ (1 / 2 : ℝ)
      rw [Complex.norm_real, Real.norm_of_nonneg hnn]
      exact (Real.rpow_lt_rpow_left_iff h3).mpr (by norm_num)
  have hKir : Summable (kirillovL2Term 3 1 3 α) :=
    (kirillovL2Term_summable_iff_lt_sqrt h3 (by omega) hHerm).mpr hlt
  have hbd := (kirillovL2Term_summable_iff_strict_unitarity h3 (by omega) hHerm).mp hKir
  have hne1 : ‖α 1‖ ≠ 1 := by
    have hnn : 0 ≤ (3 : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_nonneg (by positivity) _
    have hgt : (1 : ℝ) < (3 : ℝ) ^ (1 / 4 : ℝ) := Real.one_lt_rpow h3 (by norm_num)
    simp only [α, Matrix.cons_val_one, Matrix.cons_val_zero, Complex.norm_real,
      Real.norm_of_nonneg hnn]
    exact hgt.ne'
  have hcauchy : ∀ k : ℕ, 1 ≤ localRSCauchyCoeff 3 α (3 * k) :=
    fun k ↦ one_le_localRSCauchyCoeff_mul (by omega) hHerm.norm_prod_eq_one k
  exact ⟨hHerm, hKir, hne1, hbd, hcauchy⟩

/-- Concrete global non-degenerate witness over $\mathbb{Q}$ with a nonempty finite set of excluded
places $S \ne \emptyset$: instantiates the rank-$2$ unitary isobaric family
$\Sigma = \mathbf{1} \boxplus |\cdot|^{-i}$ at $t = 1$, verifying Hermitian symmetry away from
$S$, the global abscissa sandwich $1/2 \le \sigma_a \le 1$, $\mathrm{Re}(s) = 1$ nonvanishing
via `jacquetShalika_standardL_ne_zero_on_line_one_rat`, and positivity
$L^S(2, \Sigma \times \overline{\Sigma}) \ge 1$. -/
theorem exists_nondegenerate_global_isobaric_witness :
    ∃ S : Finset (HeightOneSpectrum (𝓞 ℚ)), S.Nonempty ∧
      let A1 : HeightOneSpectrum (𝓞 ℚ) → Fin 1 → ℂ := fun _ _ ↦ 1
      let d : Fin 2 → ℕ := Fin.cases 1 (fun _ ↦ 1)
      let A' : ∀ j : Fin 2, HeightOneSpectrum (𝓞 ℚ) → Fin (d j) → ℂ :=
        Fin.cases A1 (fun _ ↦ satakeTwist ℚ A1 (-Complex.I))
      let Sfam := isobaricSatake A'
      (∀ p ∉ S, IsHermitianSatakeTuple (Sfam p)) ∧
      ((1 / (2 : ℝ) : ℝ) : EReal) ≤ LSeries.abscissaOfAbsConv (TauCeti.normCoeff ℚ
        (unramifiedRankinEulerData ℚ Sfam
          (fun p i ↦ star (Sfam p i)) S).toIdealArithmeticFunction) ∧
      LSeries.abscissaOfAbsConv (TauCeti.normCoeff ℚ
        (unramifiedRankinEulerData ℚ Sfam
          (fun p i ↦ star (Sfam p i)) S).toIdealArithmeticFunction) ≤ 1 ∧
      partialDedekindZetaHalfPlane ℚ S (1 + Complex.I) ≠ 0 ∧
      partialDedekindZetaRat S (1 + Complex.I) ≠ 0 ∧
      (1 : ℝ) ≤ (partialRankinDirichlet ℚ Sfam (fun p i ↦ star (Sfam p i)) S 2).re := by
  have hne_P : Nonempty (HeightOneSpectrum (𝓞 ℚ)) := by
    by_contra hemp
    rw [not_nonempty_iff] at hemp
    exact not_summable_inv_absNorm_all_primes ℚ summable_empty
  obtain ⟨p₀⟩ := hne_P
  let S : Finset (HeightOneSpectrum (𝓞 ℚ)) := {p₀}
  refine ⟨S, Finset.singleton_nonempty p₀, ?_⟩
  let A1 : HeightOneSpectrum (𝓞 ℚ) → Fin 1 → ℂ := fun _ _ ↦ 1
  let d : Fin 2 → ℕ := Fin.cases 1 (fun _ ↦ 1)
  let A' : ∀ j : Fin 2, HeightOneSpectrum (𝓞 ℚ) → Fin (d j) → ℂ :=
    Fin.cases A1 (fun _ ↦ satakeTwist ℚ A1 (-Complex.I))
  let Sfam := isobaricSatake A'
  have hHerm1 : ∀ p, IsHermitianSatakeTuple (A1 p) :=
    fun p ↦ isHermitianSatakeTuple_of_norm_eq_one fun _ ↦ by simp [A1]
  have hHermS : ∀ p ∉ S, IsHermitianSatakeTuple (Sfam p) := fun p _ ↦ by
    refine isHermitianSatakeTuple_isobaric fun j ↦ ?_
    induction j using Fin.cases with
    | zero => exact hHerm1 p
    | succ j =>
      have hj0 : j = 0 := Subsingleton.elim j 0
      subst hj0
      exact isHermitianSatakeTuple_twist ℚ (hHerm1 p) (by simp)
  have hsum_d : ∑ j : Fin 2, d j = 2 := rfl
  have hge_half : ((1 / (2 : ℝ) : ℝ) : EReal) ≤ LSeries.abscissaOfAbsConv (TauCeti.normCoeff ℚ
      (unramifiedRankinEulerData ℚ Sfam
        (fun p i ↦ star (Sfam p i)) S).toIdealArithmeticFunction) := by
    have hge := inv_rank_le_abscissaOfAbsConv_self_star ℚ (by decide : 0 < ∑ j : Fin 2, d j)
      Sfam S hHermS
    simpa [hsum_d] using hge
  let Z := partialDedekindZetaHalfPlane ℚ S
  have hfr : (1 - 1 / (Module.finrank ℚ ℚ : ℝ) : ℝ) = 0 := by simp
  have hZ_diff : DifferentiableOn ℂ Z {s : ℂ | 1 < s.re} := by
    refine (differentiableOn_partialDedekindZetaHalfPlane_compl ℚ S).mono fun z hz ↦ ?_
    have hzre : (1 : ℝ) < z.re := hz
    exact ⟨by simp only [Set.mem_ofPred_eq, hfr]; linarith,
      fun hz1 ↦ by rw [hz1, Complex.one_re] at hzre; exact lt_irrefl 1 hzre⟩
  have hZ_diff_open : DifferentiableOn ℂ Z ({z : ℂ | (0 : ℝ) < z.re} \ {1}) := by
    simpa only [hfr] using differentiableOn_partialDedekindZetaHalfPlane_compl ℚ S
  have hZ_open : IsOpen ({z : ℂ | (0 : ℝ) < z.re} \ {1}) :=
    (isOpen_lt continuous_const Complex.continuous_re).sdiff isClosed_singleton
  have hZ_an_pt : ∀ z : ℂ, 0 < z.re → z ≠ 1 → AnalyticAt ℂ Z z := fun z hz0 hz1 ↦
    hZ_diff_open.analyticAt (hZ_open.mem_nhds ⟨hz0, hz1⟩)
  have hA'_bd : ∀ j p, p ∉ S → ∀ i : Fin (d j),
      ‖A' j p i‖ ≤ (Ideal.absNorm p.asIdeal : ℝ) ^ (1 / 2 : ℝ) := by
    intro j
    induction j using Fin.cases with
    | zero =>
      change ∀ p ∉ S, ∀ i : Fin 1, ‖A1 p i‖ ≤ _
      intro p _ _
      have hp1 : (1 : ℝ) ≤ (Ideal.absNorm p.asIdeal : ℝ) := by
        exact_mod_cast (NumberField.HeightOneSpectrum.one_lt_absNorm p).le
      simpa [A1] using Real.one_le_rpow hp1 (by norm_num : (0 : ℝ) ≤ 1 / 2)
    | succ j =>
      have hj0 : j = 0 := Subsingleton.elim j 0
      subst hj0
      change ∀ p ∉ S, ∀ i : Fin 1, ‖satakeTwist ℚ A1 (-Complex.I) p i‖ ≤ _
      intro p _ _
      rw [norm_satakeTwist]
      have hp1 : (1 : ℝ) ≤ (Ideal.absNorm p.asIdeal : ℝ) := by
        exact_mod_cast (NumberField.HeightOneSpectrum.one_lt_absNorm p).le
      simpa [A1] using Real.one_le_rpow hp1 (by norm_num : (0 : ℝ) ≤ 1 / 2)
  let Zp : ℂ → ℂ := fun s ↦ Z (s + Complex.I)
  let Zm : ℂ → ℂ := fun s ↦ star (Z (starRingEnd ℂ s + Complex.I))
  let Lmat : Fin 2 → Fin 2 → ℂ → ℂ :=
    Fin.cases (Fin.cases Z (fun _ ↦ Zp)) (fun _ ↦ Fin.cases Zm (fun _ ↦ Z))
  have hL_diff : ∀ j₁ j₂ : Fin 2, DifferentiableOn ℂ (Lmat j₁ j₂) {s : ℂ | 1 < s.re} := by
    have hZp_diff : DifferentiableOn ℂ Zp {s : ℂ | 1 < s.re} := fun s hs ↦
      (hZ_diff.comp (differentiable_id.add_const _).differentiableOn
        (fun z hz ↦ by simpa using hz)) s hs
    have hZm_diff : DifferentiableOn ℂ Zm {s : ℂ | 1 < s.re} := fun s hs ↦ by
      have hw : starRingEnd ℂ s + Complex.I ∈ {z : ℂ | (0 : ℝ) < z.re} \ {1} := by
        refine ⟨by simpa using (lt_trans zero_lt_one (hs : (1 : ℝ) < s.re)), ?_⟩
        intro heq
        have hre := congrArg Complex.re (Set.mem_singleton_iff.mp heq)
        simp only [Complex.add_re, Complex.conj_re, Complex.I_re, add_zero, Complex.one_re] at hre
        have h1s : (1 : ℝ) < s.re := hs
        rw [hre] at h1s
        exact lt_irrefl 1 h1s
      have han : AnalyticAt ℂ Z (starRingEnd ℂ s + Complex.I) := hZ_diff_open.analyticAt
        (hZ_open.mem_nhds hw)
      have hconj := _root_.AnalyticAt.conj_conj han
      have hpt : starRingEnd ℂ (starRingEnd ℂ s + Complex.I) = s - Complex.I := by
        simp [map_add, sub_eq_add_neg]
      rw [hpt] at hconj
      have hsub : AnalyticAt ℂ (fun z : ℂ ↦ z - Complex.I) s :=
        analyticAt_id.sub analyticAt_const
      have hcomp := AnalyticAt.comp (f := fun z : ℂ ↦ z - Complex.I) (x := s) hconj hsub
      have han' : AnalyticAt ℂ Zm s := hcomp.congr (Eventually.of_forall fun z ↦ by
        simp [Zm, sub_eq_add_neg, RCLike.star_def])
      exact han'.differentiableAt.differentiableWithinAt
    intro j₁ j₂
    fin_cases j₁ <;> fin_cases j₂
    · exact hZ_diff
    · exact hZp_diff
    · exact hZm_diff
    · exact hZ_diff
  have hstarA1 : (fun p (l : Fin 1) ↦ star (A1 p l)) = A1 := by ext p l; simp [A1]
  have hstarTwist : (fun p (l : Fin 1) ↦ star (satakeTwist ℚ A1 (-Complex.I) p l)) =
      satakeTwist ℚ A1 Complex.I := by
    ext p l
    rw [satakeTwist_def, satakeTwist_def, show A1 p l = 1 from rfl, one_mul, one_mul,
      RCLike.star_def, neg_neg]
    have hp_pos : (0 : ℝ) < (Ideal.absNorm p.asIdeal : ℝ) :=
      Nat.cast_pos.mpr (lt_trans Nat.zero_lt_one (NumberField.HeightOneSpectrum.one_lt_absNorm p))
    have harg : ((Ideal.absNorm p.asIdeal : ℝ) : ℂ).arg ≠ Real.pi := by
      rw [Complex.arg_ofReal_of_nonneg hp_pos.le]
      exact Real.pi_ne_zero.symm
    have h := (Complex.cpow_conj ((Ideal.absNorm p.asIdeal : ℝ) : ℂ) Complex.I harg).symm
    simp only [Complex.conj_ofReal, Complex.conj_I] at h
    rw [← Complex.ofReal_natCast]
    exact h
  have hL_eq : ∀ j₁ j₂ : Fin 2, ∀ s : ℂ, 2 < s.re →
      Lmat j₁ j₂ s = partialRankinDirichlet ℚ (A' j₁) (fun p l ↦ star (A' j₂ p l)) S s := by
    intro j₁ j₂ s hs
    fin_cases j₁ <;> fin_cases j₂
    · change Z s = partialRankinDirichlet ℚ A1 (fun p (l : Fin 1) ↦ star (A1 p l)) S s
      rw [hstarA1]
      exact partialDedekindZetaHalfPlane_eq_partialRankinDirichlet_one ℚ S (lt_trans one_lt_two hs)
    · change Z (s + Complex.I) =
        partialRankinDirichlet ℚ A1 (fun p (l : Fin 1) ↦ star (satakeTwist ℚ A1 (-Complex.I) p l))
          S s
      rw [hstarTwist, partialRankinDirichlet_twist_right]
      exact partialDedekindZetaHalfPlane_eq_partialRankinDirichlet_one ℚ S
        (lt_trans one_lt_two (by simpa using hs))
    · change star (Z (starRingEnd ℂ s + Complex.I)) =
        partialRankinDirichlet ℚ (satakeTwist ℚ A1 (-Complex.I))
          (fun p (l : Fin 1) ↦ star (A1 p l)) S s
      have hre : 1 < (starRingEnd ℂ s + Complex.I).re := lt_trans one_lt_two (by simpa using hs)
      dsimp only [Z]
      rw [hstarA1, partialRankinDirichlet_twist_left,
        partialDedekindZetaHalfPlane_eq_partialRankinDirichlet_one ℚ S hre,
        ← partialRankinDirichlet_star, hstarA1]
      congr 1
      simp [map_add]
    · change Z s = partialRankinDirichlet ℚ (satakeTwist ℚ A1 (-Complex.I))
        (fun p (l : Fin 1) ↦ star (satakeTwist ℚ A1 (-Complex.I) p l)) S s
      rw [hstarTwist, partialRankinDirichlet_twist_left, partialRankinDirichlet_twist_right]
      have harg : s + -Complex.I + Complex.I = s := by ring
      rw [harg]
      exact partialDedekindZetaHalfPlane_eq_partialRankinDirichlet_one ℚ S (lt_trans one_lt_two hs)
  have hiso := partialRankinDirichlet_isobaric_of_differentiableOn ℚ A' S hA'_bd Lmat hL_diff hL_eq
  obtain ⟨GZ, _, hGZ_an, hZ_hev, _, _, _⟩ := meromorphicAt_partialDedekindZetaHalfPlane_one ℚ S
  have hZ_pole : ∃ FZ : ℂ → ℂ, AnalyticAt ℂ FZ 1 ∧ ∀ᶠ s in 𝓝[≠] 1, (s - 1) * Z s = FZ s := by
    refine ⟨fun s ↦ (partialDedekindZetaResidue ℚ S : ℂ) + (s - 1) * GZ s,
      analyticAt_const.add ((analyticAt_id.sub analyticAt_const).mul hGZ_an), ?_⟩
    filter_upwards [hZ_hev, self_mem_nhdsWithin] with s hs hs1
    change (s - 1) * partialDedekindZetaHalfPlane ℚ S s = _
    rw [hs, mul_add, mul_div_cancel₀ _ (sub_ne_zero.mpr hs1)]
  have hneZ : Z (1 + Complex.I) ≠ 0 := by
    have h1 := jacquetShalika_standardL_ne_zero_on_line_one_rat A1 S 1
      (fun p _ ↦ hHerm1 p) (fun p _ _ ↦ by
        have hp1 : (1 : ℝ) ≤ (Ideal.absNorm p.asIdeal : ℝ) := by
          exact_mod_cast (NumberField.HeightOneSpectrum.one_lt_absNorm p).le
        simpa [A1] using Real.one_le_rpow hp1 (by norm_num : (0 : ℝ) ≤ 1 / 2))
      hZ_diff (fun x hx0 hx1 ↦ hZ_an_pt x (by simpa using hx0) (Complex.ofReal_ne_one.mpr hx1.ne))
      hZ_pole (fun s hs ↦ by
        rw [hstarA1]
        exact partialDedekindZetaHalfPlane_eq_partialRankinDirichlet_one ℚ S
          (lt_trans one_lt_two hs))
      hZ_diff (fun x hx0 _ ↦ hZ_an_pt ((x : ℂ) + (1 : ℝ) * Complex.I) (by simpa using hx0)
        fun h ↦ by simpa using congrArg Complex.im h)
      (fun s hs ↦ partialDedekindZetaHalfPlane_eq_partialRankinDirichlet_one ℚ S
        (lt_trans one_lt_two hs))
    simpa using h1
  have hrat : partialDedekindZetaRat S (1 + Complex.I) ≠ 0 :=
    partialDedekindZetaRat_ne_zero_of_one_le_re S (by simp)
  have hpos2 : (1 : ℝ) ≤ (partialRankinDirichlet ℚ Sfam (fun p i ↦ star (Sfam p i)) S 2).re :=
    (partialRankinDirichlet_self_star_ge_one ℚ Sfam S
      ((hiso.2.1 2 (by norm_num : (1 : ℝ) < (2 : ℂ).re)).1)).1
  exact ⟨hHermS, hge_half, hiso.1, hneZ, hrat, hpos2⟩

end NonDegenerateWitnesses

end JacquetShalika
