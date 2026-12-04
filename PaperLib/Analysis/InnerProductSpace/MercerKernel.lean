module

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.InnerProductSpace.Reproducing
public import Mathlib.MeasureTheory.Function.L2Space
public import PaperLib.Analysis.Approximation.SamplingWidths

import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.Data.Nat.Log
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Mercer Expansions of Reproducing Kernel Hilbert Spaces and Gelfand Width Bounds

This module develops the spectral theory of Mercer expansions of reproducing kernel Hilbert spaces
(RKHS) in $L_2(\mu)$, their finite-dimensional subspace projections and residual diagonal kernels,
the dyadic Christoffel tail estimate, and the Osipenko–Parfenov / Cobos–Kühn–Sickel Gelfand-width
lower bound under standard Lean axioms.

## Main definitions

* `PaperLib.InnerProductSpace.MercerExpansion`: spectral Mercer data realizing an RKHS `H` on `D`
  with an $L_2(\mu)$-orthonormal system `(b_k)` and non-increasing square-summable singular values
  `(σ_k)` such that `{e_k = σ_k b_k : σ_k > 0}` forms a `HilbertBasis` of `H`.
* `PaperLib.InnerProductSpace.MercerSeries`: canonical Mercer series
  $K(x,y) = \sum_k \sigma_k^2 b_k(x)\overline{b_k(y)}$ building a canonical RKHS
  `MercerSeries.Space` and its `MercerExpansion` from `(b_k)` and `(σ_k)` with pointwise
  square-summability.
* `PaperLib.InnerProductSpace.MercerExpansion.basisSubspace`,
  `PaperLib.InnerProductSpace.MercerExpansion.truncProj`,
  `PaperLib.InnerProductSpace.MercerExpansion.eResidualDiag`,
  `PaperLib.InnerProductSpace.MercerExpansion.eResidualDiagNorm`,
  `PaperLib.InnerProductSpace.MercerExpansion.eSupResidualDiagNorm`: finite-dimensional basis
  subspaces $V_m$, orthogonal projections $P_m : H \to H$, and residual kernel diagonal norms.

## Main results

* `PaperLib.InnerProductSpace.tsum_dyadic_le_two_mul_tsum_div`: dyadic condensation inequality
  bounding $\sum_{\ell \ge \lfloor \log_2 m \rfloor} a_{2^\ell} L_{2^{\ell+1}}$ by
  $2 \sum_{k > \lfloor m/4 \rfloor} a_k L_{4k} / k$ for antitone `a` and monotone `L`.
* `PaperLib.InnerProductSpace.MercerExpansion.eLpNorm_sub_le_residual_add_christoffel` and
  `PaperLib.InnerProductSpace.MercerExpansion.iSup_enorm_sub_le_residual_add_christoffel`:
  $L_2$-to-$L_\infty$ (and strong supremum) lifting inequalities for $V_m$-valued operators on an
  RKHS, together with `eResidualDiagNorm_le_two_mul_tsum`.
* `PaperLib.InnerProductSpace.MercerSeries.mercerExpansion` and
  `PaperLib.InnerProductSpace.not_mercerExpansion_of_zero_basisFun`: positive and negative
  sharpness characterizations of `MercerExpansion`.

## References

* I. Steinwart and C. Scovel, *Mercer's theorem on general domains: on the interaction between
  measures, kernels, and RKHSs*, Constr. Approx. **35** (2012), 363–417,
  `doi:10.1007/s00365-012-9153-3`.
-/

public section

noncomputable section

open MeasureTheory Filter Set PaperLib.Approximation
open scoped ENNReal NNReal Topology ComplexConjugate InnerProductSpace

namespace PaperLib.InnerProductSpace

private lemma lp_coeFn_sum {D ι E : Type*} [MeasurableSpace D] [NormedAddCommGroup E]
    {p : ℝ≥0∞} {μ : Measure D} (s : Finset ι) (f : ι → Lp E p μ) :
    ((∑ i ∈ s, f i : Lp E p μ) : D → E) =ᵐ[μ] fun x ↦ ∑ i ∈ s, (f i : D → E) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    filter_upwards [Lp.coeFn_zero E p μ] with x hx
    simpa using hx
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    filter_upwards [Lp.coeFn_add (f a) (∑ i ∈ s, f i), ih] with x hx1 hx2
    rw [hx1, Pi.add_apply, hx2, Finset.sum_insert ha]

private lemma orthonormal_norm_sum_smul_sq {ι E : Type*} [Fintype ι]
    [SeminormedAddCommGroup E] [InnerProductSpace ℂ E] {v : ι → E}
    (hv : Orthonormal ℂ v) (c : ι → ℂ) :
    ‖∑ i : ι, c i • v i‖ ^ 2 = ∑ i : ι, ‖c i‖ ^ 2 := by
  have h := congrArg RCLike.re (hv.inner_sum c c Finset.univ)
  rw [inner_self_eq_norm_sq, map_sum] at h
  refine h.trans (Finset.sum_congr rfl fun i _ ↦ ?_)
  simp [RCLike.conj_mul, ← Complex.ofReal_pow]

private lemma ofReal_eq_eNorm_of_nonneg {r : ℝ} (hr : 0 ≤ r) : ENNReal.ofReal r = ‖r‖ₑ := by
  rw [← ofReal_norm r, Real.norm_of_nonneg hr]

/-! ### 1. Dyadic condensation inequality -/

section Dyadic

private def dyadicBlock (m n : ℕ) : Finset ℕ :=
  let ℓ := Nat.log 2 m + n
  if ℓ = 0 then {0} else Finset.Ico (2 ^ (ℓ - 1)) (2 ^ ℓ)

private lemma dyadicBlock_pairwiseDisjoint (m : ℕ) :
    Pairwise fun n₁ n₂ : ℕ ↦ Disjoint (dyadicBlock m n₁) (dyadicBlock m n₂) := by
  intro n₁ n₂ hne
  wlog hlt : n₁ < n₂ generalizing n₁ n₂
  · exact (this hne.symm (lt_of_le_of_ne (not_lt.mp hlt) hne.symm)).symm
  rw [Finset.disjoint_left]
  intro q hq₁ hq₂
  dsimp only [dyadicBlock] at hq₁ hq₂
  set ℓ₁ := Nat.log 2 m + n₁
  set ℓ₂ := Nat.log 2 m + n₂
  have hℓ_lt : ℓ₁ < ℓ₂ := Nat.add_lt_add_left hlt _
  have hℓ₂_pos : 0 < ℓ₂ := Nat.zero_lt_of_lt hℓ_lt
  have hℓ₂_ne : ℓ₂ ≠ 0 := hℓ₂_pos.ne'
  simp only [hℓ₂_ne, ↓reduceIte, Finset.mem_Ico] at hq₂
  by_cases hℓ₁ : ℓ₁ = 0
  · simp only [hℓ₁, ↓reduceIte, Finset.mem_singleton] at hq₁
    have h1 : 1 ≤ 2 ^ (ℓ₂ - 1) := Nat.one_le_two_pow
    omega
  · simp only [hℓ₁, ↓reduceIte, Finset.mem_Ico] at hq₁
    have hle : 2 ^ ℓ₁ ≤ 2 ^ (ℓ₂ - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega

private lemma div_four_le_of_mem_dyadicBlock {m n q : ℕ} (hm : 0 < m)
    (hq : q ∈ dyadicBlock m n) : m / 4 ≤ q := by
  dsimp only [dyadicBlock] at hq
  set ℓ := Nat.log 2 m + n
  by_cases hℓ : ℓ = 0
  · have hlog : Nat.log 2 m = 0 := by omega
    have hm_lt : m < 2 := (Nat.log_eq_zero_iff.mp hlog).resolve_right (by norm_num)
    simp only [hℓ, ↓reduceIte, Finset.mem_singleton] at hq
    omega
  · simp only [hℓ, ↓reduceIte, Finset.mem_Ico] at hq
    have hm_lt : m < 2 ^ (Nat.log 2 m + 1) := Nat.lt_pow_succ_log_self (by norm_num) m
    have hpow_le : 2 ^ (Nat.log 2 m + 1) ≤ 2 ^ (ℓ + 1) :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
    have hmul : 2 ^ (ℓ + 1) = 4 * 2 ^ (ℓ - 1) := by
      have hsplit : ℓ + 1 = (ℓ - 1) + 2 := by omega
      rw [hsplit, pow_add]
      ring
    have hdiv : m / 4 < 2 ^ (ℓ - 1) := Nat.div_lt_of_lt_mul (by linarith)
    omega

/-- **Dyadic condensation inequality**: for any antitone `a : ℕ → ℝ≥0∞`, monotone
`L : ℕ → ℝ≥0∞`, and `m ≥ 1`,
`∑' n, a (2 ^ (⌊log_2 m⌋ + n) - 1) * L (2 ^ (⌊log_2 m⌋ + n + 1))` is at most
`2 * ∑' j, a (m / 4 + j) * L (4 * (m / 4 + j + 1)) / (m / 4 + j + 1)`. -/
theorem tsum_dyadic_le_two_mul_tsum_div {a L : ℕ → ℝ≥0∞} (ha : Antitone a) (hL : Monotone L)
    {m : ℕ} (hm : 0 < m) :
    (∑' n : ℕ, a (2 ^ (Nat.log 2 m + n) - 1) * L (2 ^ (Nat.log 2 m + n + 1))) ≤
      2 * ∑' j : ℕ,
        a (m / 4 + j) * L (4 * (m / 4 + j + 1)) / ((m / 4 + j + 1 : ℕ) : ℝ≥0∞) := by
  set g : ℕ → ℝ≥0∞ := fun q ↦ 2 * (a q * L (4 * (q + 1)) / ((q + 1 : ℕ) : ℝ≥0∞))
  have hblock : ∀ n : ℕ,
      a (2 ^ (Nat.log 2 m + n) - 1) * L (2 ^ (Nat.log 2 m + n + 1)) ≤
        ∑ q ∈ dyadicBlock m n, g q := by
    intro n
    set ℓ := Nat.log 2 m + n
    have hlog_n : Nat.log 2 m + n = ℓ := rfl
    change a (2 ^ ℓ - 1) * L (2 ^ (ℓ + 1)) ≤ ∑ q ∈ dyadicBlock m n, g q
    by_cases hℓ : ℓ = 0
    · have hmem : dyadicBlock m n = {0} := by simp [dyadicBlock, hlog_n, hℓ]
      rw [hmem, Finset.sum_singleton]
      simp only [hℓ, pow_zero, Nat.sub_self, zero_add, pow_one, g, Nat.cast_one, div_one]
      calc
        a 0 * L 2 = 1 * (a 0 * L 2) := (one_mul _).symm
        _ ≤ 2 * (a 0 * L 4) := by
          gcongr
          · norm_num
          · exact hL (by norm_num)
    · have hℓ_pos : 1 ≤ ℓ := Nat.pos_of_ne_zero hℓ
      have hmem : dyadicBlock m n = Finset.Ico (2 ^ (ℓ - 1)) (2 ^ ℓ) := by
        simp [dyadicBlock, hlog_n, hℓ]
      rw [hmem]
      have h2 : 2 ^ ℓ = 2 ^ (ℓ - 1) + 2 ^ (ℓ - 1) := by
        calc
          2 ^ ℓ = 2 ^ ((ℓ - 1) + 1) := by congr 1; omega
          _ = 2 ^ (ℓ - 1) + 2 ^ (ℓ - 1) := by rw [pow_succ]; ring
      have hcard : (Finset.Ico (2 ^ (ℓ - 1)) (2 ^ ℓ)).card = 2 ^ (ℓ - 1) := by
        rw [Nat.card_Ico, h2, Nat.add_sub_cancel]
      have hpos_card : ((2 ^ (ℓ - 1) : ℕ) : ℝ≥0∞) ≠ 0 := by positivity
      have htop_card : ((2 ^ (ℓ - 1) : ℕ) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
      have hterm : ∀ q ∈ Finset.Ico (2 ^ (ℓ - 1)) (2 ^ ℓ),
          a (2 ^ ℓ - 1) * L (2 ^ (ℓ + 1)) / ((2 ^ (ℓ - 1) : ℕ) : ℝ≥0∞) ≤ g q := by
        intro q hq
        rw [Finset.mem_Ico] at hq
        have ha_le : a (2 ^ ℓ - 1) ≤ a q := ha (by omega)
        have hL_le : L (2 ^ (ℓ + 1)) ≤ L (4 * (q + 1)) := by
          apply hL
          have hsplit : ℓ + 1 = (ℓ - 1) + 2 := by omega
          rw [hsplit, pow_add]
          omega
        have hq_le : (q + 1 : ℕ) ≤ 2 * 2 ^ (ℓ - 1) := by
          have hp : 2 ^ ℓ = 2 * 2 ^ (ℓ - 1) := by
            calc
              2 ^ ℓ = 2 ^ ((ℓ - 1) + 1) := by congr 1; omega
              _ = 2 * 2 ^ (ℓ - 1) := by rw [pow_succ']
          omega
        have hcast_le : ((q + 1 : ℕ) : ℝ≥0∞) ≤ 2 * ((2 ^ (ℓ - 1) : ℕ) : ℝ≥0∞) := by
          exact_mod_cast hq_le
        calc
          a (2 ^ ℓ - 1) * L (2 ^ (ℓ + 1)) / ((2 ^ (ℓ - 1) : ℕ) : ℝ≥0∞)
              = 2 * (a (2 ^ ℓ - 1) * L (2 ^ (ℓ + 1))) / (2 * ((2 ^ (ℓ - 1) : ℕ) : ℝ≥0∞)) := by
            rw [ENNReal.mul_div_mul_left _ _ (by norm_num) (by norm_num)]
          _ ≤ 2 * (a q * L (4 * (q + 1))) / ((q + 1 : ℕ) : ℝ≥0∞) := by
            refine ENNReal.div_le_div ?_ hcast_le
            gcongr
          _ = g q := by
            dsimp only [g]
            rw [mul_div_assoc]
      calc
        a (2 ^ ℓ - 1) * L (2 ^ (ℓ + 1))
            = ((Finset.Ico (2 ^ (ℓ - 1)) (2 ^ ℓ)).card : ℝ≥0∞) *
                (a (2 ^ ℓ - 1) * L (2 ^ (ℓ + 1)) / ((2 ^ (ℓ - 1) : ℕ) : ℝ≥0∞)) := by
          rw [hcard, mul_comm ((2 ^ (ℓ - 1) : ℕ) : ℝ≥0∞),
            ENNReal.div_mul_cancel hpos_card htop_card]
        _ = ∑ _q ∈ Finset.Ico (2 ^ (ℓ - 1)) (2 ^ ℓ),
              a (2 ^ ℓ - 1) * L (2 ^ (ℓ + 1)) / ((2 ^ (ℓ - 1) : ℕ) : ℝ≥0∞) := by
          rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ q ∈ Finset.Ico (2 ^ (ℓ - 1)) (2 ^ ℓ), g q := Finset.sum_le_sum hterm
  rw [← ENNReal.tsum_mul_left]
  refine (tsum_le_tsum hblock).trans ?_
  rw [ENNReal.tsum_eq_iSup_nat]
  refine iSup_le fun N ↦ ?_
  have hdisj : ((Finset.range N : Set ℕ)).PairwiseDisjoint (dyadicBlock m) :=
    fun _ _ _ _ hne ↦ dyadicBlock_pairwiseDisjoint m hne
  rw [← Finset.sum_biUnion hdisj]
  let S := (Finset.range N).biUnion (dyadicBlock m)
  let T : Finset ℕ := S.image (fun q ↦ q - m / 4)
  have hbij : ∑ q ∈ S, g q = ∑ j ∈ T, g (m / 4 + j) := by
    refine Finset.sum_bij (fun q _ ↦ q - m / 4)
      (fun q hq ↦ Finset.mem_image_of_mem _ hq)
      (fun q₁ hq₁ q₂ hq₂ heq ↦ ?_)
      (fun j hj ↦ ?_)
      (fun q hq ↦ ?_)
    · rw [Finset.mem_biUnion] at hq₁ hq₂
      obtain ⟨n₁, _, h₁⟩ := hq₁
      obtain ⟨n₂, _, h₂⟩ := hq₂
      have hle₁ := div_four_le_of_mem_dyadicBlock hm h₁
      have hle₂ := div_four_le_of_mem_dyadicBlock hm h₂
      omega
    · rw [Finset.mem_image] at hj
      obtain ⟨q, hq, rfl⟩ := hj
      exact ⟨q, hq, rfl⟩
    · rw [Finset.mem_biUnion] at hq
      obtain ⟨n, _, hn⟩ := hq
      have hle := div_four_le_of_mem_dyadicBlock hm hn
      rw [Nat.add_sub_of_le hle]
  rw [hbij]
  exact sum_le_tsum T

/-- Splitting of non-negative dyadic tail blocks: for any sequence `u : ℕ → ℝ≥0∞` and `m ≥ 1`,
`∑' k, u (m + k) ≤
  ∑' n, ∑ k ∈ Finset.Ioc (2 ^ (⌊log_2 m⌋ + n)) (2 ^ (⌊log_2 m⌋ + n + 1)), u (k - 1)`. -/
theorem tsum_tail_le_tsum_dyadic_Ioc (u : ℕ → ℝ≥0∞) {m : ℕ} (hm : 0 < m) :
    (∑' k : ℕ, u (m + k)) ≤
      ∑' n : ℕ,
        ∑ k ∈ Finset.Ioc (2 ^ (Nat.log 2 m + n)) (2 ^ (Nat.log 2 m + n + 1)), u (k - 1) := by
  rw [ENNReal.tsum_eq_iSup_nat]
  refine iSup_le fun N ↦ ?_
  set ℓ₀ := Nat.log 2 m
  have h2le : 2 ^ ℓ₀ ≤ m := Nat.pow_log_le_self 2 hm.ne'
  let M := Nat.log 2 (m + N) + 1
  have hsub : (Finset.range N).image (fun k ↦ m + k + 1) ⊆
      (Finset.range M).biUnion (fun n ↦ Finset.Ioc (2 ^ (ℓ₀ + n)) (2 ^ (ℓ₀ + n + 1))) := by
    intro r hr
    rw [Finset.mem_image] at hr
    obtain ⟨k, hk, rfl⟩ := hr
    rw [Finset.mem_range] at hk
    have hr_gt : 2 ^ ℓ₀ < m + k + 1 := by omega
    let r' := m + k
    have hr'_ge : 2 ^ ℓ₀ ≤ r' := by omega
    let L := Nat.log 2 r'
    have hL_ge : ℓ₀ ≤ L := Nat.le_log_of_pow_le (by norm_num) hr'_ge
    let n := L - ℓ₀
    have hn_lt : n < M := by
      have hL_le : L ≤ Nat.log 2 (m + N) := Nat.log_mono_right (by omega)
      omega
    rw [Finset.mem_biUnion]
    refine ⟨n, Finset.mem_range.mpr hn_lt, ?_⟩
    have hℓ_eq : ℓ₀ + n = L := by omega
    rw [hℓ_eq, Finset.mem_Ioc]
    have h1 : 2 ^ L ≤ r' := Nat.pow_log_le_self 2 (by omega)
    have h2 : r' < 2 ^ (L + 1) := Nat.lt_pow_succ_log_self (by norm_num) r'
    omega
  have himg : ∑ k ∈ Finset.range N, u (m + k) =
      ∑ r ∈ (Finset.range N).image (fun k ↦ m + k + 1), u (r - 1) := by
    rw [Finset.sum_image (fun a _ b _ h ↦ by omega)]
    rfl
  rw [himg]
  calc
    ∑ r ∈ (Finset.range N).image (fun k ↦ m + k + 1), u (r - 1)
        ≤ ∑ r ∈ (Finset.range M).biUnion
            (fun n ↦ Finset.Ioc (2 ^ (ℓ₀ + n)) (2 ^ (ℓ₀ + n + 1))), u (r - 1) :=
      Finset.sum_le_sum_of_subset hsub
    _ = ∑ n ∈ Finset.range M,
          ∑ r ∈ Finset.Ioc (2 ^ (ℓ₀ + n)) (2 ^ (ℓ₀ + n + 1)), u (r - 1) := by
      refine Finset.sum_biUnion fun n₁ _ n₂ _ hne ↦ ?_
      change Disjoint (Finset.Ioc (2 ^ (ℓ₀ + n₁)) (2 ^ (ℓ₀ + n₁ + 1)))
        (Finset.Ioc (2 ^ (ℓ₀ + n₂)) (2 ^ (ℓ₀ + n₂ + 1)))
      have hdisj_lt : ∀ {a b : ℕ}, a < b →
          Disjoint (Finset.Ioc (2 ^ (ℓ₀ + a)) (2 ^ (ℓ₀ + a + 1)))
            (Finset.Ioc (2 ^ (ℓ₀ + b)) (2 ^ (ℓ₀ + b + 1))) := fun {a b} hab ↦ by
        rw [Finset.disjoint_left]
        intro r hr₁ hr₂
        rw [Finset.mem_Ioc] at hr₁ hr₂
        have hpow : 2 ^ (ℓ₀ + a + 1) ≤ 2 ^ (ℓ₀ + b) :=
          Nat.pow_le_pow_right (by norm_num) (by omega)
        omega
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact hdisj_lt hlt
      · exact (hdisj_lt hgt).symm
    _ ≤ ∑' n : ℕ,
          ∑ r ∈ Finset.Ioc (2 ^ (ℓ₀ + n)) (2 ^ (ℓ₀ + n + 1)), u (r - 1) :=
      sum_le_tsum (Finset.range M)

end Dyadic

/-! ### 2. Mercer expansions and canonical Mercer RKHS construction -/

section MercerExpansion

variable {D : Type*} [MeasurableSpace D]

/-- **Mercer expansion** of a complex reproducing kernel Hilbert space `H` on `(D, μ)`:
an $L_2(\mu)$-orthonormal sequence `basisFun` and a non-increasing square-summable singular-value
sequence `singularVal` whose positive modes `e_k(x) = σ_k b_k(x)` form a `HilbertBasis` of `H`. -/
structure MercerExpansion (μ : Measure D) (H : Type*)
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [RKHS ℂ H D ℂ] where
  /-- Pointwise $L_2(\mu)$-orthonormal system `(b_k)_{k ∈ ℕ}` on `D`. -/
  basisFun : ℕ → D → ℂ
  /-- Non-increasing sequence `(σ_k)_{k ∈ ℕ}` of singular values. -/
  singularVal : ℕ → ℝ
  /-- Nonnegativity `0 ≤ σ_k` for all `k`. -/
  singularVal_nonneg : ∀ k : ℕ, 0 ≤ singularVal k
  /-- Non-increasing order `σ_0 ≥ σ_1 ≥ …`. -/
  singularVal_antitone : Antitone singularVal
  /-- Square-summability `∑_k σ_k^2 < ∞`. -/
  summable_singularVal_sq : Summable fun k : ℕ ↦ singularVal k ^ 2
  /-- Membership of each `b_k` in $L_2(\mu)$. -/
  memLp_basisFun : ∀ k : ℕ, MemLp (basisFun k) 2 μ
  /-- Orthonormality of `(b_k)` in $L_2(\mu)$. -/
  orthonormal_basisFun :
    Orthonormal ℂ fun k : ℕ ↦ (memLp_basisFun k).toLp (basisFun k)
  /-- Complete orthonormal basis of `H` indexed by the active modes `{k : ℕ // 0 < σ_k}`. -/
  hilbertBasis : HilbertBasis {k : ℕ // 0 < singularVal k} ℂ H
  /-- Pointwise identity `e_k(x) = σ_k b_k(x)` for every active mode `k` and `x ∈ D`. -/
  coe_hilbertBasis : ∀ (k : {k : ℕ // 0 < singularVal k}) (x : D),
    (hilbertBasis k : D → ℂ) x = (singularVal k.1 : ℂ) * basisFun k.1 x

/-- Negative sharpness check: no `MercerExpansion` can have `basisFun 0 = 0`, since `(b_k)` must
be orthonormal in $L_2(\mu)$. -/
theorem not_mercerExpansion_of_zero_basisFun {μ : Measure D} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [RKHS ℂ H D ℂ]
    (M : MercerExpansion μ H) (h0 : M.basisFun 0 = 0) : False := by
  have hnorm : ‖(M.memLp_basisFun 0).toLp (M.basisFun 0)‖ = 1 := M.orthonormal_basisFun.1 0
  have hzero : (M.memLp_basisFun 0).toLp (M.basisFun 0) = 0 := by
    apply Lp.ext
    filter_upwards [(M.memLp_basisFun 0).coeFn_toLp, Lp.coeFn_zero ℂ 2 μ] with x hx1 hx2
    rw [hx1, hx2, h0, Pi.zero_apply]
  rw [hzero, norm_zero] at hnorm
  norm_num at hnorm

/-- Convergent Mercer series $K(x,y) = \sum_{k=0}^\infty \sigma_k^2 b_k(x)
\overline{b_k(y)}$ with pointwise square-summability at every $x \in D$. -/
structure MercerSeries (μ : Measure D) where
  /-- Pointwise $L_2(\mu)$-orthonormal system `(b_k)_{k ∈ ℕ}`. -/
  basisFun : ℕ → D → ℂ
  /-- Non-increasing sequence `(σ_k)_{k ∈ ℕ}` of singular values. -/
  singularVal : ℕ → ℝ
  /-- Nonnegativity `0 ≤ σ_k`. -/
  singularVal_nonneg : ∀ k : ℕ, 0 ≤ singularVal k
  /-- Non-increasing order of `singularVal`. -/
  singularVal_antitone : Antitone singularVal
  /-- Square-summability `∑_k σ_k^2 < ∞`. -/
  summable_singularVal_sq : Summable fun k : ℕ ↦ singularVal k ^ 2
  /-- Membership of each `b_k` in $L_2(\mu)$. -/
  memLp_basisFun : ∀ k : ℕ, MemLp (basisFun k) 2 μ
  /-- Orthonormality of `(b_k)` in $L_2(\mu)$. -/
  orthonormal_basisFun :
    Orthonormal ℂ fun k : ℕ ↦ (memLp_basisFun k).toLp (basisFun k)
  /-- Pointwise convergence of the Mercer diagonal
  $\sum_{k=0}^\infty \sigma_k^2 |b_k(x)|^2 < \infty$ at every $x \in D$. -/
  summable_pointwise : ∀ x : D, Summable fun k : ℕ ↦ (singularVal k * ‖basisFun k x‖) ^ 2

namespace MercerSeries

/-- Canonical Hilbert space $\ell_2(\{k \in \mathbb{N} : \sigma_k > 0\})$ realizing the RKHS of
`K : MercerSeries μ`. -/
@[ext]
structure Space {μ : Measure D} (K : MercerSeries μ) where
  /-- Underlying $\ell_2$ sequence of expansion coefficients. -/
  toLp : lp (fun _ : {k : ℕ // 0 < K.singularVal k} ↦ ℂ) 2

section SpaceInstances

variable {μ : Measure D} (K : MercerSeries μ)

instance instAddCommGroupSpace : AddCommGroup K.Space where
  zero := ⟨0⟩; add u v := ⟨u.toLp + v.toLp⟩; neg u := ⟨-u.toLp⟩; sub u v := ⟨u.toLp - v.toLp⟩
  nsmul n u := ⟨n • u.toLp⟩; zsmul n u := ⟨n • u.toLp⟩
  add_assoc _ _ _ := Space.ext (add_assoc _ _ _); zero_add _ := Space.ext (zero_add _)
  add_zero _ := Space.ext (add_zero _); neg_add_cancel _ := Space.ext (neg_add_cancel _)
  add_comm _ _ := Space.ext (add_comm _ _); sub_eq_add_neg _ _ := Space.ext (sub_eq_add_neg _ _)
  nsmul_zero _ := Space.ext (zero_smul _ _); nsmul_succ n u := Space.ext (succ_nsmul u.toLp n)
  zsmul_zero' _ := Space.ext (zero_smul _ _)
  zsmul_succ' n u := Space.ext (SubNegMonoid.zsmul_succ' n u.toLp)
  zsmul_neg' n u := Space.ext (SubNegMonoid.zsmul_neg' n u.toLp)

instance instModuleSpace : Module ℂ K.Space where
  smul c u := ⟨c • u.toLp⟩; one_smul _ := Space.ext (one_smul _ _)
  mul_smul _ _ _ := Space.ext (mul_smul _ _ _); smul_zero _ := Space.ext (smul_zero _)
  smul_add _ _ _ := Space.ext (smul_add _ _ _); add_smul _ _ _ := Space.ext (add_smul _ _ _)
  zero_smul _ := Space.ext (zero_smul _ _)

instance instNormedAddCommGroupSpace : NormedAddCommGroup K.Space :=
  NormedAddCommGroup.induced K.Space (lp (fun _ : {k : ℕ // 0 < K.singularVal k} ↦ ℂ) 2)
    ({ toFun := Space.toLp, map_zero' := rfl, map_add' := fun _ _ ↦ rfl } : K.Space →+ _)
    (fun _ _ h ↦ Space.ext h)

instance instInnerProductSpace : InnerProductSpace ℂ K.Space where
  inner u v := ⟪u.toLp, v.toLp⟫_ℂ
  norm_sq_eq_re_inner u := norm_sq_eq_re_inner u.toLp
  conj_inner_symm u v := inner_conj_symm u.toLp v.toLp
  add_left u v w := inner_add_left u.toLp v.toLp w.toLp
  smul_left u v c := inner_smul_left u.toLp v.toLp c
  norm_smul_le c u := norm_smul_le c u.toLp

/-- Linear isometric equivalence between `K.Space` and `lp (fun _ ↦ ℂ) 2`. -/
def toLpEquiv : K.Space ≃ₗᵢ[ℂ] lp (fun _ : {k : ℕ // 0 < K.singularVal k} ↦ ℂ) 2 where
  toFun := Space.toLp; invFun x := ⟨x⟩; left_inv _ := rfl; right_inv _ := rfl
  map_add' _ _ := rfl; map_smul' _ _ := rfl; norm_map' _ := rfl

instance instCompleteSpace : CompleteSpace K.Space :=
  (K.toLpEquiv.isometry.isUniformInducing.completeSpace_congr
    K.toLpEquiv.surjective).mpr inferInstance

/-- Feature vector $(\sigma_k \overline{b_k(x)})_{\sigma_k > 0} \in \ell_2$ representing point
evaluation at `x : D` on `K.Space`. -/
@[expose]
def evalFeature (x : D) : lp (fun _ : {k : ℕ // 0 < K.singularVal k} ↦ ℂ) 2 :=
  ⟨fun k ↦ (K.singularVal k.1 : ℂ) * conj (K.basisFun k.1 x), by
    refine memℓp_gen ?_
    have hsub := (K.summable_pointwise x).comp_injective
      (Subtype.val_injective (p := fun k ↦ 0 < K.singularVal k))
    refine hsub.congr fun k ↦ ?_
    simp only [Function.comp_apply, ENNReal.toReal_ofNat, Real.rpow_two, norm_mul,
      Complex.norm_real, RCLike.norm_conj, Real.norm_of_nonneg (K.singularVal_nonneg k.1),
      mul_pow]⟩

private lemma integrable_dominator (c : lp (fun _ : {k : ℕ // 0 < K.singularVal k} ↦ ℂ) 2)
    (k₀ : {k : ℕ // 0 < K.singularVal k}) :
    Integrable (fun x ↦
      (‖c‖ * Real.sqrt (∑' k : ℕ, (K.singularVal k * ‖K.basisFun k x‖) ^ 2)) *
        ‖K.basisFun k₀.1 x‖) μ := by
  have hnorm_b : ∀ k : ℕ, ∫⁻ x, ‖K.basisFun k x‖ₑ ^ (2 : ℝ) ∂μ = 1 := by
    intro k
    have hk1 : ‖(K.memLp_basisFun k).toLp (K.basisFun k)‖ = 1 := K.orthonormal_basisFun.1 k
    have he1 : eLpNorm (K.basisFun k) 2 μ = 1 := by
      rw [← Lp.eNorm_toLp (K.memLp_basisFun k), ← ofReal_norm, hk1, ENNReal.ofReal_one]
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
      (K.memLp_basisFun k).aestronglyMeasurable] at he1
    have hpow := congrArg (fun z : ℝ≥0∞ ↦ z ^ (2 : ℝ)) he1
    simp only [ENNReal.toReal_ofNat, one_div] at hpow
    rwa [← ENNReal.rpow_mul, inv_mul_cancel₀ (by norm_num), ENNReal.rpow_one,
      ENNReal.one_rpow] at hpow
  let S : D → ℝ := fun x ↦ ∑' k : ℕ, (K.singularVal k * ‖K.basisFun k x‖) ^ 2
  have hS_meas : AEStronglyMeasurable S μ := by
    refine aestronglyMeasurable_of_tendsto_ae (u := atTop)
      (f := fun (N : ℕ) (x : D) ↦
        ∑ k ∈ Finset.range N, (K.singularVal k * ‖K.basisFun k x‖) ^ 2)
      (fun N ↦ ?_)
      (Eventually.of_forall fun x ↦ (K.summable_pointwise x).hasSum.tendsto_sum_nat)
    have hsum_fn : (fun x : D ↦ ∑ k ∈ Finset.range N, (K.singularVal k * ‖K.basisFun k x‖) ^ 2) =
        ∑ k ∈ Finset.range N, fun x : D ↦ (K.singularVal k * ‖K.basisFun k x‖) ^ 2 := by
      ext x; simp
    rw [hsum_fn]
    exact Finset.aestronglyMeasurable_sum _ fun k _ ↦
      ((K.memLp_basisFun k).aestronglyMeasurable.norm.const_mul (K.singularVal k)).pow 2
  have hS_lint : ∫⁻ x, ENNReal.ofReal (S x) ∂μ < ⊤ := by
    have heq : ∀ x : D, ENNReal.ofReal (S x) =
        ∑' k : ℕ, ENNReal.ofReal (K.singularVal k ^ 2) * ‖K.basisFun k x‖ₑ ^ (2 : ℝ) := by
      intro x
      rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) (K.summable_pointwise x)]
      refine tsum_congr fun k ↦ ?_
      rw [mul_pow, ENNReal.ofReal_mul (sq_nonneg _)]
      congr 1
      rw [← Real.rpow_two, ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) zero_le_two,
        ofReal_norm]
    simp_rw [heq]
    rw [lintegral_tsum (fun k ↦
      ((K.memLp_basisFun k).aestronglyMeasurable.eNorm.pow_const (2 : ℝ)).const_mul _)]
    have hterm_lint : ∀ k : ℕ,
        ∫⁻ x, ENNReal.ofReal (K.singularVal k ^ 2) * ‖K.basisFun k x‖ₑ ^ (2 : ℝ) ∂μ =
          ENNReal.ofReal (K.singularVal k ^ 2) := fun k ↦ by
      rw [lintegral_const_mul'' _
        ((K.memLp_basisFun k).aestronglyMeasurable.eNorm.pow_const (2 : ℝ)), hnorm_b k, mul_one]
    simp_rw [hterm_lint]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) K.summable_singularVal_sq]
    exact ENNReal.ofReal_lt_top
  have hsqrt_meas : AEStronglyMeasurable (fun x ↦ Real.sqrt (S x)) μ :=
    Real.continuous_sqrt.comp_aestronglyMeasurable hS_meas
  have hsqrt_mem : MemLp (fun x ↦ Real.sqrt (S x)) 2 μ := by
    rw [memLp_two_iff_integrable_sq hsqrt_meas]
    refine ⟨hsqrt_meas.pow 2, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ ↦ sq_nonneg _)]
    refine lt_of_le_of_lt (lintegral_mono fun x ↦ ?_) hS_lint
    rw [Real.sq_sqrt (tsum_nonneg fun _ ↦ sq_nonneg _)]
  have hdom1 : MemLp (fun x ↦ ‖c‖ * Real.sqrt (S x)) 2 μ := hsqrt_mem.const_mul ‖c‖
  have hdom2 : MemLp (fun x ↦ ‖K.basisFun k₀.1 x‖) 2 μ := (K.memLp_basisFun k₀.1).norm
  exact hdom2.integrable_mul hdom1 |>.congr (Eventually.of_forall fun x ↦ mul_comm _ _)

private lemma eq_zero_of_inner_evalFeature_eq_zero
    {c : lp (fun _ : {k : ℕ // 0 < K.singularVal k} ↦ ℂ) 2}
    (h0 : ∀ x : D, ⟪evalFeature K x, c⟫_ℂ = 0) : c = 0 := by
  ext k₀
  simp only [lp.coeFn_zero, Pi.zero_apply]
  let S_set : ℕ → Finset {k : ℕ // 0 < K.singularVal k} :=
    fun n ↦ (Finset.range n).subtype (fun k ↦ 0 < K.singularVal k)
  let F : ℕ → D → ℂ := fun n x ↦
    ∑ k ∈ S_set n, conj (evalFeature K x k) * c k * conj (K.basisFun k₀.1 x)
  have hF_meas : ∀ n : ℕ, AEStronglyMeasurable (F n) μ := by
    intro n
    have hFn_eq : F n = ∑ k ∈ S_set n,
        fun x ↦ conj (evalFeature K x k) * c k * conj (K.basisFun k₀.1 x) := by
      ext x; simp [F]
    rw [hFn_eq]
    refine Finset.aestronglyMeasurable_sum (S_set n) fun k _ ↦ ?_
    have h1 : AEStronglyMeasurable (fun x ↦ K.basisFun k.1 x) μ :=
      (K.memLp_basisFun k.1).aestronglyMeasurable
    have h2 : AEStronglyMeasurable (fun x ↦ conj (K.basisFun k₀.1 x)) μ :=
      Complex.continuous_conj.comp_aestronglyMeasurable
        (K.memLp_basisFun k₀.1).aestronglyMeasurable
    exact (((h1.const_mul (K.singularVal k.1 : ℂ)).mul_const (c k)).mul h2).congr
      (Eventually.of_forall fun x ↦ by
        simp [evalFeature, Pi.mul_apply, mul_assoc])
  have hF_bound : ∀ n : ℕ, ∀ᵐ x ∂μ,
      ‖F n x‖ ≤ (‖c‖ * Real.sqrt (∑' k : ℕ, (K.singularVal k * ‖K.basisFun k x‖) ^ 2)) *
        ‖K.basisFun k₀.1 x‖ := by
    intro n
    refine Filter.Eventually.of_forall fun x ↦ ?_
    have hsum_eq : F n x =
        (∑ k ∈ S_set n, conj (evalFeature K x k) * c k) * conj (K.basisFun k₀.1 x) := by
      simp [F, Finset.sum_mul]
    rw [hsum_eq, norm_mul, RCLike.norm_conj]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    have hcs_sq : ‖∑ k ∈ S_set n, conj (evalFeature K x k) * c k‖ ^ 2 ≤
        (∑ k ∈ S_set n, ‖c k‖ ^ 2) * (∑ k ∈ S_set n, ‖evalFeature K x k‖ ^ 2) := by
      calc
        ‖∑ k ∈ S_set n, conj (evalFeature K x k) * c k‖ ^ 2
            ≤ (∑ k ∈ S_set n, ‖conj (evalFeature K x k) * c k‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
        _ = (∑ k ∈ S_set n, ‖c k‖ * ‖evalFeature K x k‖) ^ 2 := by
          congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [norm_mul, RCLike.norm_conj, mul_comm]
        _ ≤ (∑ k ∈ S_set n, ‖c k‖ ^ 2) * (∑ k ∈ S_set n, ‖evalFeature K x k‖ ^ 2) :=
          Finset.sum_mul_sq_le_sq_mul_sq _ _ _
    have hc_le : ∑ k ∈ S_set n, ‖c k‖ ^ 2 ≤ ‖c‖ ^ 2 := by
      have htsum := lp.hasSum_norm (by norm_num : 0 < (2 : ℝ≥0∞).toReal) c
      simp only [ENNReal.toReal_ofNat, Real.rpow_two] at htsum
      rw [← htsum.tsum_eq]
      exact htsum.summable.sum_le_tsum (S_set n) (fun _ _ ↦ sq_nonneg _)
    have heval_le : ∑ k ∈ S_set n, ‖evalFeature K x k‖ ^ 2 ≤
        ∑' k : ℕ, (K.singularVal k * ‖K.basisFun k x‖) ^ 2 := by
      have himg : ∑ k ∈ S_set n, ‖evalFeature K x k‖ ^ 2 ≤
          ∑ k ∈ Finset.range n, (K.singularVal k * ‖K.basisFun k x‖) ^ 2 := by
        have heq_term : ∀ k : {k : ℕ // 0 < K.singularVal k},
            ‖evalFeature K x k‖ ^ 2 = (K.singularVal k.1 * ‖K.basisFun k.1 x‖) ^ 2 := fun k ↦ by
          dsimp only [evalFeature]
          rw [norm_mul, Complex.norm_real, RCLike.norm_conj,
            Real.norm_of_nonneg (K.singularVal_nonneg k.1)]
        simp_rw [heq_term]
        have hmap_eq : ∑ k ∈ S_set n, (K.singularVal k.1 * ‖K.basisFun k.1 x‖) ^ 2 =
            ∑ m ∈ (S_set n).map ⟨Subtype.val, Subtype.val_injective⟩,
              (K.singularVal m * ‖K.basisFun m x‖) ^ 2 :=
          (Finset.sum_map (S_set n) ⟨Subtype.val, Subtype.val_injective⟩
            (fun m : ℕ ↦ (K.singularVal m * ‖K.basisFun m x‖) ^ 2)).symm
        rw [hmap_eq]
        have hsub_map : (S_set n).map ⟨Subtype.val, Subtype.val_injective⟩ ⊆ Finset.range n := by
          intro m hm
          obtain ⟨k, hk, rfl⟩ := Finset.mem_map.mp hm
          exact Finset.mem_subtype.mp hk
        exact Finset.sum_le_sum_of_subset_of_nonneg hsub_map (fun _ _ _ ↦ sq_nonneg _)
      exact himg.trans ((K.summable_pointwise x).sum_le_tsum _ (fun _ _ ↦ sq_nonneg _))
    have htot : ‖∑ k ∈ S_set n, conj (evalFeature K x k) * c k‖ ^ 2 ≤
        ‖c‖ ^ 2 * ∑' k : ℕ, (K.singularVal k * ‖K.basisFun k x‖) ^ 2 :=
      hcs_sq.trans (mul_le_mul hc_le heval_le
        (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (sq_nonneg _))
    have hsqrt := Real.le_sqrt_of_sq_le htot
    rwa [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)] at hsqrt
  have hF_lim : ∀ᵐ x ∂μ, Tendsto (fun n ↦ F n x) atTop (𝓝 0) := by
    refine Filter.Eventually.of_forall fun x ↦ ?_
    have hhas : HasSum (fun k ↦ conj (evalFeature K x k) * c k) ⟪evalFeature K x, c⟫_ℂ := by
      have h := lp.hasSum_inner (𝕜 := ℂ) (evalFeature K x) c
      exact h.congr fun s ↦ Finset.sum_congr rfl fun k _ ↦ by simp [mul_comm]
    rw [h0 x] at hhas
    have htend_sets : Tendsto S_set atTop atTop := by
      rw [tendsto_atTop_atTop]
      intro s
      let m_max := s.sup Subtype.val + 1
      refine ⟨m_max, fun n hn k hk ↦ ?_⟩
      rw [Finset.mem_subtype, Finset.mem_range]
      have hle : k.1 ≤ s.sup Subtype.val := Finset.le_sup (f := Subtype.val) hk
      omega
    have htend_sum : Tendsto (fun n ↦ ∑ k ∈ S_set n, conj (evalFeature K x k) * c k)
        atTop (𝓝 0) := hhas.comp htend_sets
    simpa [F, Finset.sum_mul] using htend_sum.mul_const (conj (K.basisFun k₀.1 x))
  have hint_lim := MeasureTheory.tendsto_integral_of_dominated_convergence
    (fun x ↦ (‖c‖ * Real.sqrt (∑' k : ℕ, (K.singularVal k * ‖K.basisFun k x‖) ^ 2)) *
      ‖K.basisFun k₀.1 x‖)
    hF_meas (integrable_dominator K c k₀) hF_bound hF_lim
  simp only [integral_zero] at hint_lim
  have hint_ev : ∀ᶠ n in atTop, ∫ x, F n x ∂μ = (K.singularVal k₀.1 : ℂ) * c k₀ := by
    filter_upwards [Filter.eventually_gt_atTop k₀.1] with n hn
    have hk₀_mem : k₀ ∈ S_set n := by
      rw [Finset.mem_subtype, Finset.mem_range]
      exact hn
    have hterm_int : ∀ k ∈ S_set n,
        Integrable (fun x ↦ conj (evalFeature K x k) * c k * conj (K.basisFun k₀.1 x)) μ := by
      intro k _
      have h_eq : (fun x ↦ conj (evalFeature K x k) * c k * conj (K.basisFun k₀.1 x)) =
          fun x ↦ ((K.singularVal k.1 : ℂ) * c k) *
            ⟪(K.basisFun k₀.1 x), (K.basisFun k.1 x)⟫_ℂ := by
        ext x
        simp [evalFeature, mul_assoc, mul_left_comm, mul_comm]
      rw [h_eq]
      have hinner_int : Integrable
          (fun x ↦ ⟪(K.memLp_basisFun k₀.1).toLp (K.basisFun k₀.1) x,
            (K.memLp_basisFun k.1).toLp (K.basisFun k.1) x⟫_ℂ) μ :=
        L2.integrable_inner ((K.memLp_basisFun k₀.1).toLp _) ((K.memLp_basisFun k.1).toLp _)
      refine (hinner_int.congr ?_).const_mul _
      filter_upwards [(K.memLp_basisFun k₀.1).coeFn_toLp,
        (K.memLp_basisFun k.1).coeFn_toLp] with x hx₀ hx
      rw [hx₀, hx]
    rw [integral_finsetSum (S_set n) hterm_int]
    have heval_term : ∀ k ∈ S_set n,
        ∫ x, conj (evalFeature K x k) * c k * conj (K.basisFun k₀.1 x) ∂μ =
          if k = k₀ then (K.singularVal k₀.1 : ℂ) * c k₀ else 0 := by
      intro k _
      have h_eq : (fun x ↦ conj (evalFeature K x k) * c k * conj (K.basisFun k₀.1 x)) =ᵐ[μ]
          fun x ↦ ((K.singularVal k.1 : ℂ) * c k) *
            ⟪(K.memLp_basisFun k₀.1).toLp (K.basisFun k₀.1) x,
              (K.memLp_basisFun k.1).toLp (K.basisFun k.1) x⟫_ℂ := by
        filter_upwards [(K.memLp_basisFun k₀.1).coeFn_toLp,
          (K.memLp_basisFun k.1).coeFn_toLp] with x hx₀ hx
        rw [hx₀, hx]
        simp [evalFeature, mul_assoc, mul_left_comm, mul_comm]
      rw [integral_congr_ae h_eq, integral_const_mul, ← L2.inner_def]
      by_cases hkk : k = k₀
      · subst hkk
        have hself : ⟪(K.memLp_basisFun k.1).toLp (K.basisFun k.1),
            (K.memLp_basisFun k.1).toLp (K.basisFun k.1)⟫_ℂ = 1 :=
          orthonormal_iff_ite.mp K.orthonormal_basisFun k.1 k.1
            |>.trans (by simp)
        rw [hself, mul_one]; simp
      · have hne_val : k₀.1 ≠ k.1 := fun hv ↦ hkk (Subtype.ext hv.symm)
        have horth : ⟪(K.memLp_basisFun k₀.1).toLp (K.basisFun k₀.1),
            (K.memLp_basisFun k.1).toLp (K.basisFun k.1)⟫_ℂ = 0 :=
          K.orthonormal_basisFun.2 hne_val
        simp [hkk, horth]
    rw [Finset.sum_congr rfl heval_term, Finset.sum_ite_eq' (S_set n) k₀]
    simp [hk₀_mem]
  have hconst_lim : Tendsto (fun _ : ℕ ↦ (K.singularVal k₀.1 : ℂ) * c k₀) atTop (𝓝 0) :=
    hint_lim.congr' hint_ev
  have hprod_zero : (K.singularVal k₀.1 : ℂ) * c k₀ = 0 :=
    tendsto_const_nhds_iff.mp hconst_lim
  have hσ_ne : (K.singularVal k₀.1 : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr k₀.2.ne'
  exact (mul_eq_zero.mp hprod_zero).resolve_left hσ_ne

instance instRKHSSpace : RKHS ℂ K.Space D ℂ where
  coeCLM := ContinuousLinearMap.pi fun x ↦
    (innerSL ℂ (evalFeature K x)).comp K.toLpEquiv.toContinuousLinearEquiv.toContinuousLinearMap
  coeCLM_injective u₁ u₂ h := by
    refine sub_eq_zero.mp (Space.ext (eq_zero_of_inner_evalFeature_eq_zero K fun x ↦ ?_))
    have hx : ⟪evalFeature K x, u₁.toLp⟫_ℂ = ⟪evalFeature K x, u₂.toLp⟫_ℂ := congrFun h x
    change ⟪evalFeature K x, u₁.toLp - u₂.toLp⟫_ℂ = 0
    rw [inner_sub_right, sub_eq_zero]
    exact hx

/-- Canonical `MercerExpansion` associated with `K : MercerSeries μ` on `K.Space`. -/
@[expose]
def mercerExpansion : MercerExpansion μ K.Space where
  basisFun := K.basisFun
  singularVal := K.singularVal
  singularVal_nonneg := K.singularVal_nonneg
  singularVal_antitone := K.singularVal_antitone
  summable_singularVal_sq := K.summable_singularVal_sq
  memLp_basisFun := K.memLp_basisFun
  orthonormal_basisFun := K.orthonormal_basisFun
  hilbertBasis := HilbertBasis.ofRepr K.toLpEquiv
  coe_hilbertBasis k x := by
    classical
    have hcoe : ((HilbertBasis.ofRepr K.toLpEquiv k : K.Space) : D → ℂ) x =
        ⟪evalFeature K x, (HilbertBasis.ofRepr K.toLpEquiv k).toLp⟫_ℂ := rfl
    have hsingle : (HilbertBasis.ofRepr K.toLpEquiv k).toLp = lp.single 2 k (1 : ℂ) :=
      HilbertBasis.repr_self (HilbertBasis.ofRepr K.toLpEquiv) k
    rw [hcoe, hsingle, lp.inner_single_right k (1 : ℂ) (evalFeature K x)]
    simp [evalFeature]

/-- The orthonormal basis functions of `K.mercerExpansion` are `K.basisFun`. -/
@[simp]
theorem mercerExpansion_basisFun : K.mercerExpansion.basisFun = K.basisFun := rfl

/-- The singular values of `K.mercerExpansion` are `K.singularVal`. -/
@[simp]
theorem mercerExpansion_singularVal : K.mercerExpansion.singularVal = K.singularVal := rfl

end SpaceInstances

end MercerSeries

/-! ### 3. Subspace projections, residual diagonal kernel, and $L_2$-to-$L_\infty$ lifting -/

namespace MercerExpansion

variable {μ : Measure D} {H : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [RKHS ℂ H D ℂ]
  (M : MercerExpansion μ H)

omit [MeasurableSpace D] [CompleteSpace H] in
private lemma rkhs_coe_sum {ι : Type*} (s : Finset ι) (g : ι → H) (x : D) :
    ((∑ i ∈ s, g i : H) : D → ℂ) x = ∑ i ∈ s, (g i : D → ℂ) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => simp [Finset.sum_insert ha, ih]

/-- Finite-dimensional subspace $V_m = \mathrm{span}_{\mathbb{C}}\{b_0, \dots, b_{m-1}\} \subseteq
(D \to \mathbb{C})$. -/
@[expose]
def basisSubspace (m : ℕ) : Submodule ℂ (D → ℂ) :=
  Submodule.span ℂ (Set.range fun i : Fin m ↦ M.basisFun i.1)

/-- Finite set of active Mercer indices strictly below `m`. -/
@[expose]
def activeFinset (m : ℕ) : Finset {k : ℕ // 0 < M.singularVal k} :=
  (Finset.range m).subtype (fun k ↦ 0 < M.singularVal k)

/-- Orthogonal projection $P_m \colon H \toL[\mathbb{C}] H$ onto the active Mercer modes below `m`:
$P_m f = \sum_{k < m, \, \sigma_k > 0} \langle e_k, f \rangle_H e_k$. -/
@[expose]
def truncProj (m : ℕ) : H →L[ℂ] H :=
  ∑ k ∈ M.activeFinset m, (innerSL ℂ (M.hilbertBasis k)).smulRight (M.hilbertBasis k)

/-- Extended-real residual Mercer diagonal $K_m(x, x) = \sum_{k=m}^\infty \sigma_k^2 |b_k(x)|^2$ at
$x \in D$. -/
@[expose]
def eResidualDiag (m : ℕ) (x : D) : ℝ≥0∞ :=
  ∑' k : ℕ, ENNReal.ofReal ((M.singularVal (m + k) * ‖M.basisFun (m + k) x‖) ^ 2)

/-- Essential-supremum residual diagonal norm
$\|K_m\|_\infty = \mu\text{-}\mathrm{ess\,sup}_{x \in D} K_m(x, x)$. -/
@[expose]
def eResidualDiagNorm (m : ℕ) : ℝ≥0∞ :=
  essSup (M.eResidualDiag m) μ

/-- Pointwise-supremum residual diagonal norm $\sup_{x \in D} K_m(x, x)$. -/
@[expose]
def eSupResidualDiagNorm (m : ℕ) : ℝ≥0∞ :=
  ⨆ x : D, M.eResidualDiag m x

/-- At cutoff `m = 0`, `M.basisSubspace 0` is the trivial subspace `⊥`. -/
@[simp]
theorem basisSubspace_zero : M.basisSubspace 0 = ⊥ := by
  rw [basisSubspace, Set.range_eq_empty, Submodule.span_empty]

/-- The complex dimension of `M.basisSubspace m` is at most `m`. -/
theorem finrank_basisSubspace_le (m : ℕ) : Module.finrank ℂ (M.basisSubspace m) ≤ m := by
  classical
  have himg : M.basisSubspace m = Submodule.span ℂ
      ((Finset.univ.image (fun i : Fin m ↦ M.basisFun i.1) : Finset (D → ℂ)) : Set (D → ℂ)) := by
    rw [basisSubspace, Finset.coe_image, Finset.coe_univ, Set.image_univ]
  rw [himg]
  exact (finrank_span_finset_le_card _).trans (Finset.card_image_le.trans_eq (Fintype.card_fin m))

/-- Every function in `M.basisSubspace m` is a finite linear combination of
`M.basisFun 0, …, M.basisFun (m - 1)`. -/
theorem exists_eq_sum_of_mem_basisSubspace {m : ℕ} {g : D → ℂ} (hg : g ∈ M.basisSubspace m) :
    ∃ c : Fin m → ℂ, g = fun x ↦ ∑ i : Fin m, c i * M.basisFun i.1 x := by
  rw [basisSubspace, Finsupp.mem_span_range_iff_exists_finsupp] at hg
  obtain ⟨c, rfl⟩ := hg
  refine ⟨fun i ↦ c i, ?_⟩
  rw [Finsupp.sum_fintype c (fun i a ↦ a • M.basisFun i.1) (fun _ ↦ zero_smul _ _)]
  ext x; simp [Finset.sum_apply]

/-- Squared Christoffel constant of `M.basisSubspace m`. -/
theorem eChristoffel_basisSubspace_sq_eq (m : ℕ) :
    eChristoffel (M.basisSubspace m) μ ^ 2 =
      eLpNorm (fun x ↦ ∑ i : Fin m, ‖M.basisFun i.1 x‖ ^ 2) ⊤ μ :=
  eChristoffel_sq_eq_eLpNorm_sum_norm_sq (fun i : Fin m ↦ M.memLp_basisFun i.1)
    (M.orthonormal_basisFun.comp (fun i : Fin m ↦ i.1) (fun _ _ h ↦ Fin.ext h))

/-- An active mode `k` belongs to `M.activeFinset m` if and only if `k.1 < m`. -/
@[simp]
theorem mem_activeFinset_iff (m : ℕ) (k : {k : ℕ // 0 < M.singularVal k}) :
    k ∈ M.activeFinset m ↔ k.1 < m := by
  simp [activeFinset]

/-- At cutoff `m = 0`, the truncated Mercer projection vanishes. -/
@[simp]
theorem truncProj_zero : M.truncProj 0 = 0 := by
  refine ContinuousLinearMap.ext fun f ↦ ?_
  have hemp : M.activeFinset 0 = ∅ := by
    ext k; simp [activeFinset]
  simp [truncProj, hemp]

/-- Expansion of `M.truncProj m f` along the active Hilbert basis modes below `m`. -/
theorem truncProj_eq_sum (m : ℕ) (f : H) :
    M.truncProj m f = ∑ k ∈ M.activeFinset m, ⟪M.hilbertBasis k, f⟫_ℂ • M.hilbertBasis k := by
  simp [truncProj]

/-- Essential-supremum upper bound criterion for `M.eResidualDiagNorm m`. -/
theorem eResidualDiagNorm_le_of_ae_le {m : ℕ} {B : ℝ≥0∞}
    (h : ∀ᵐ x ∂μ, M.eResidualDiag m x ≤ B) : M.eResidualDiagNorm m ≤ B :=
  essSup_le_of_ae_le B h

private lemma memLp_of_mem_basisSubspace {m : ℕ} {g : D → ℂ} (hg : g ∈ M.basisSubspace m) :
    MemLp g 2 μ := by
  obtain ⟨c, rfl⟩ := M.exists_eq_sum_of_mem_basisSubspace hg
  exact memLp_finsetSum Finset.univ fun i _ ↦ (M.memLp_basisFun i.1).const_mul (c i)

/-- Every projected function `M.truncProj m f` belongs to `M.basisSubspace m`. -/
theorem coe_truncProj_mem_basisSubspace (m : ℕ) (f : H) :
    (M.truncProj m f : D → ℂ) ∈ M.basisSubspace m := by
  rw [M.truncProj_eq_sum]
  have hcoe : ((∑ k ∈ M.activeFinset m, ⟪M.hilbertBasis k, f⟫_ℂ • M.hilbertBasis k : H) : D → ℂ) =
      ∑ k ∈ M.activeFinset m, ⟪M.hilbertBasis k, f⟫_ℂ • (M.hilbertBasis k : D → ℂ) := by
    ext x; rw [rkhs_coe_sum, Finset.sum_apply]; simp [RKHS.coe_smul]
  rw [hcoe]
  refine Submodule.sum_mem _ fun k hk ↦ ?_
  rw [M.mem_activeFinset_iff] at hk
  have hek : (M.hilbertBasis k : D → ℂ) = (M.singularVal k.1 : ℂ) • M.basisFun k.1 :=
    funext (M.coe_hilbertBasis k)
  rw [hek, smul_smul]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨k.1, hk⟩, rfl⟩)

/-- Pointwise kernel identity: for every $x \in D$, the Mercer diagonal series
$\sum_{k=0}^\infty (\sigma_k \|b_k(x)\|)^2$ converges to `‖RKHS.kerFun H x 1‖ ^ 2`. -/
theorem summable_pointwise_mul_sq (x : D) :
    Summable fun k : ℕ ↦ (M.singularVal k * ‖M.basisFun k x‖) ^ 2 := by
  have hker := lp.hasSum_norm (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
    (M.hilbertBasis.repr (RKHS.kerFun H x 1))
  simp only [ENNReal.toReal_ofNat, Real.rpow_two] at hker
  have hact : Summable fun k : {k : ℕ // 0 < M.singularVal k} ↦
      (M.singularVal k.1 * ‖M.basisFun k.1 x‖) ^ 2 := by
    refine hker.summable.congr fun k ↦ ?_
    rw [HilbertBasis.repr_apply_apply, RKHS.inner_kerFun, M.coe_hilbertBasis]
    simp [Complex.norm_real, Real.norm_of_nonneg (M.singularVal_nonneg k.1)]
  have hind := (summable_subtype_iff_indicator (s := {k : ℕ | 0 < M.singularVal k})
    (f := fun k : ℕ ↦ (M.singularVal k * ‖M.basisFun k x‖) ^ 2)).mp hact
  refine hind.congr fun k ↦ ?_
  by_cases hk : 0 < M.singularVal k
  · exact Set.indicator_of_mem hk _
  · rw [Set.indicator_of_notMem hk]
    have h0 : M.singularVal k = 0 := le_antisymm (not_lt.mp hk) (M.singularVal_nonneg k)
    simp [h0]

/-- Real-series representation of `M.eResidualDiag m x`. -/
theorem eResidualDiag_eq_ofReal_tsum (m : ℕ) (x : D) :
    M.eResidualDiag m x =
      ENNReal.ofReal (∑' k : ℕ, (M.singularVal (m + k) * ‖M.basisFun (m + k) x‖) ^ 2) := by
  rw [eResidualDiag, ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _)
    ((M.summable_pointwise_mul_sq x).comp_injective (add_right_injective m))]

/-- Pointwise residual estimate $|(f - P_m f)(x)| \le \|f - P_m f\|_H \cdot K_m(x, x)^{1/2}$. -/
theorem enorm_sub_truncProj_apply_le (m : ℕ) (f : H) (x : D) :
    ‖(f - M.truncProj m f) x‖ₑ ≤
      ‖f - M.truncProj m f‖ₑ * M.eResidualDiag m x ^ (1 / 2 : ℝ) := by
  set r := f - M.truncProj m f
  have hrepr : ∀ k : {k : ℕ // 0 < M.singularVal k},
      M.hilbertBasis.repr r k =
        if k ∈ M.activeFinset m then 0 else M.hilbertBasis.repr f k := by
    intro k
    dsimp only [r]
    rw [map_sub, lp.coeFn_sub, Pi.sub_apply, HilbertBasis.repr_apply_apply,
      HilbertBasis.repr_apply_apply]
    have hproj : M.truncProj m f =
        ∑ j ∈ M.activeFinset m, ⟪M.hilbertBasis j, f⟫_ℂ • M.hilbertBasis j := by
      simp [truncProj]
    rw [hproj, inner_sum]
    simp only [inner_smul_right]
    have horth : ∀ j ∈ M.activeFinset m,
        ⟪M.hilbertBasis k, M.hilbertBasis j⟫_ℂ = if k = j then 1 else 0 :=
      fun j _ ↦ orthonormal_iff_ite.mp M.hilbertBasis.orthonormal k j
    rw [Finset.sum_congr rfl fun j hj ↦ by rw [horth j hj, mul_ite, mul_one, mul_zero]]
    by_cases hk : k ∈ M.activeFinset m
    · simp [hk]
    · simp [hk]
  have hhas_r := M.hilbertBasis.hasSum_repr r
  have hhas_pt : HasSum (fun k : {k : ℕ // 0 < M.singularVal k} ↦
      M.hilbertBasis.repr r k * (M.singularVal k.1 : ℂ) * M.basisFun k.1 x) (r x) := by
    have heval := (RKHS.eval H x).hasSum hhas_r
    simpa [RKHS.eval_apply, M.coe_hilbertBasis, mul_assoc] using heval
  have hnorm_r := lp.hasSum_norm (by norm_num : 0 < (2 : ℝ≥0∞).toReal) (M.hilbertBasis.repr r)
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, M.hilbertBasis.repr.norm_map r] at hnorm_r
  have hdiag_sum : Summable fun k : ℕ ↦ (M.singularVal (m + k) * ‖M.basisFun (m + k) x‖) ^ 2 :=
    (M.summable_pointwise_mul_sq x).comp_injective (add_right_injective m)
  -- Bound finite partial sums by Cauchy-Schwarz
  have hfin_le : ∀ s : Finset {k : ℕ // 0 < M.singularVal k},
      ‖∑ k ∈ s, M.hilbertBasis.repr r k * (M.singularVal k.1 : ℂ) * M.basisFun k.1 x‖ ≤
        ‖r‖ * Real.sqrt (∑' k : ℕ, (M.singularVal (m + k) * ‖M.basisFun (m + k) x‖) ^ 2) := by
    intro s
    let s' := s.filter (fun k ↦ k ∉ M.activeFinset m)
    have hsum_eq : ∑ k ∈ s, M.hilbertBasis.repr r k * (M.singularVal k.1 : ℂ) * M.basisFun k.1 x =
        ∑ k ∈ s', M.hilbertBasis.repr r k * (M.singularVal k.1 : ℂ) * M.basisFun k.1 x := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      by_cases hk : k ∈ M.activeFinset m
      · rw [hrepr k]; simp [hk]
      · simp [hk]
    rw [hsum_eq]
    have hcs_sq : ‖∑ k ∈ s',
      M.hilbertBasis.repr r k * (M.singularVal k.1 : ℂ) * M.basisFun k.1 x‖ ^ 2 ≤
        (∑ k ∈ s', ‖M.hilbertBasis.repr r k‖ ^ 2) *
          (∑ k ∈ s', (M.singularVal k.1 * ‖M.basisFun k.1 x‖) ^ 2) := by
      calc
        ‖∑ k ∈ s', M.hilbertBasis.repr r k * (M.singularVal k.1 : ℂ) * M.basisFun k.1 x‖ ^ 2
            ≤ (∑ k ∈ s',
                ‖M.hilbertBasis.repr r k * (M.singularVal k.1 : ℂ) * M.basisFun k.1 x‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
        _ = (∑ k ∈ s',
          ‖M.hilbertBasis.repr r k‖ * (M.singularVal k.1 * ‖M.basisFun k.1 x‖)) ^ 2 := by
          congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
          simp [Complex.norm_real, Real.norm_of_nonneg (M.singularVal_nonneg k.1), mul_assoc]
        _ ≤ _ := Finset.sum_mul_sq_le_sq_mul_sq _ _ _
    have h1 : ∑ k ∈ s', ‖M.hilbertBasis.repr r k‖ ^ 2 ≤ ‖r‖ ^ 2 := by
      rw [← hnorm_r.tsum_eq]
      exact hnorm_r.summable.sum_le_tsum s' (fun _ _ ↦ sq_nonneg _)
    have h2 : ∑ k ∈ s', (M.singularVal k.1 * ‖M.basisFun k.1 x‖) ^ 2 ≤
        ∑' k : ℕ, (M.singularVal (m + k) * ‖M.basisFun (m + k) x‖) ^ 2 := by
      let T : Finset ℕ := s'.image (fun k ↦ k.1 - m)
      have hbij : ∑ k ∈ s', (M.singularVal k.1 * ‖M.basisFun k.1 x‖) ^ 2 =
          ∑ j ∈ T, (M.singularVal (m + j) * ‖M.basisFun (m + j) x‖) ^ 2 := by
        refine Finset.sum_bij (fun k _ ↦ k.1 - m)
          (fun k hk ↦ Finset.mem_image_of_mem _ hk)
          (fun k₁ hk₁ k₂ hk₂ heq ↦ ?_)
          (fun j hj ↦ ?_)
          (fun k hk ↦ ?_)
        · rw [Finset.mem_filter] at hk₁ hk₂
          have hge₁ : m ≤ k₁.1 := by
            by_contra hlt
            exact hk₁.2 (Finset.mem_subtype.mpr (Finset.mem_range.mpr (not_le.mp hlt)))
          have hge₂ : m ≤ k₂.1 := by
            by_contra hlt
            exact hk₂.2 (Finset.mem_subtype.mpr (Finset.mem_range.mpr (not_le.mp hlt)))
          exact Subtype.ext (by omega)
        · rw [Finset.mem_image] at hj
          obtain ⟨k, hk, rfl⟩ := hj
          exact ⟨k, hk, rfl⟩
        · rw [Finset.mem_filter] at hk
          have hge : m ≤ k.1 := by
            by_contra hlt
            exact hk.2 (Finset.mem_subtype.mpr (Finset.mem_range.mpr (not_le.mp hlt)))
          rw [Nat.add_sub_of_le hge]
      rw [hbij]
      exact hdiag_sum.sum_le_tsum T (fun _ _ ↦ sq_nonneg _)
    have htot := hcs_sq.trans
      (mul_le_mul h1 h2 (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (sq_nonneg _))
    have hsqrt := Real.le_sqrt_of_sq_le htot
    rwa [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)] at hsqrt
  have hr_norm_le : ‖r x‖ ≤
      ‖r‖ * Real.sqrt (∑' k : ℕ, (M.singularVal (m + k) * ‖M.basisFun (m + k) x‖) ^ 2) :=
    le_of_tendsto hhas_pt.norm (Filter.Eventually.of_forall hfin_le)
  have hediag : M.eResidualDiag m x =
      ENNReal.ofReal (∑' k : ℕ, (M.singularVal (m + k) * ‖M.basisFun (m + k) x‖) ^ 2) := by
    rw [eResidualDiag, ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) hdiag_sum]
  calc
    ‖r x‖ₑ = ENNReal.ofReal ‖r x‖ := (ofReal_norm _).symm
    _ ≤ ENNReal.ofReal (‖r‖ *
          Real.sqrt (∑' k : ℕ, (M.singularVal (m + k) * ‖M.basisFun (m + k) x‖) ^ 2)) :=
      ENNReal.ofReal_le_ofReal hr_norm_le
    _ = ENNReal.ofReal ‖r‖ *
          ENNReal.ofReal
            (Real.sqrt (∑' k : ℕ, (M.singularVal (m + k) * ‖M.basisFun (m + k) x‖) ^ 2)) :=
      ENNReal.ofReal_mul (norm_nonneg _)
    _ = ‖r‖ₑ * M.eResidualDiag m x ^ (1 / 2 : ℝ) := by
      rw [ofReal_norm, hediag, Real.sqrt_eq_rpow,
        ← ENNReal.ofReal_rpow_of_nonneg (tsum_nonneg fun _ ↦ sq_nonneg _) (by positivity)]

private def multLpVec (c : lp (fun _ : {k : ℕ // 0 < M.singularVal k} ↦ ℂ) 2) :
    lp (fun _ : {k : ℕ // 0 < M.singularVal k} ↦ ℂ) 2 :=
  ⟨fun k ↦ (M.singularVal k.1 : ℂ) * c k, by
    refine memℓp_gen ?_
    have hc := (memℓp_gen_iff (by norm_num)).mp (lp.memℓp c)
    simp only [ENNReal.toReal_ofNat, Real.rpow_two] at hc ⊢
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_)
      (hc.mul_left (M.singularVal 0 ^ 2))
    simp only [norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (M.singularVal_nonneg k.1), mul_pow]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (M.singularVal_nonneg k.1)
        (M.singularVal_antitone (Nat.zero_le k.1)) 2) (sq_nonneg _)⟩

private def multLp : lp (fun _ : {k : ℕ // 0 < M.singularVal k} ↦ ℂ) 2 →L[ℂ]
    lp (fun _ : {k : ℕ // 0 < M.singularVal k} ↦ ℂ) 2 :=
  LinearMap.mkContinuous
    { toFun := M.multLpVec
      map_add' := fun c₁ c₂ ↦ by
        ext k
        change (M.singularVal k.1 : ℂ) * (c₁ k + c₂ k) =
          (M.singularVal k.1 : ℂ) * c₁ k + (M.singularVal k.1 : ℂ) * c₂ k
        exact mul_add _ _ _
      map_smul' := fun r c ↦ by
        ext k
        change (M.singularVal k.1 : ℂ) * (r * c k) = r * ((M.singularVal k.1 : ℂ) * c k)
        exact mul_left_comm _ _ _ }
    (|M.singularVal 0|)
    (fun c ↦ by
      change ‖M.multLpVec c‖ ≤ |M.singularVal 0| * ‖c‖
      have hmc := lp.hasSum_norm (by norm_num : 0 < (2 : ℝ≥0∞).toReal) (M.multLpVec c)
      have hc := lp.hasSum_norm (by norm_num : 0 < (2 : ℝ≥0∞).toReal) c
      simp only [ENNReal.toReal_ofNat, Real.rpow_two] at hmc hc
      have hsq : ‖M.multLpVec c‖ ^ 2 ≤ (|M.singularVal 0| * ‖c‖) ^ 2 := by
        rw [mul_pow, sq_abs, ← hmc.tsum_eq, ← hc.tsum_eq, ← tsum_mul_left]
        refine hmc.summable.tsum_le_tsum (fun k ↦ ?_) (hc.summable.mul_left _)
        change ‖(M.singularVal k.1 : ℂ) * c k‖ ^ 2 ≤ M.singularVal 0 ^ 2 * ‖c k‖ ^ 2
        simp only [norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (M.singularVal_nonneg k.1), mul_pow]
        exact mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (M.singularVal_nonneg k.1)
            (M.singularVal_antitone (Nat.zero_le k.1)) 2) (sq_nonneg _)
      nlinarith [norm_nonneg (M.multLpVec c),
        mul_nonneg (abs_nonneg (M.singularVal 0)) (norm_nonneg c)])

/-- Continuous linear embedding `H →L[ℂ] Lp ℂ 2 μ` induced by a `MercerExpansion`. -/
def toL2CLM : H →L[ℂ] Lp ℂ 2 μ :=
  let V : {k : ℕ // 0 < M.singularVal k} → (ℂ →ₗᵢ[ℂ] Lp ℂ 2 μ) :=
    fun k ↦ LinearIsometry.toSpanSingleton ℂ (Lp ℂ 2 μ) (M.orthonormal_basisFun.1 k.1)
  have horth : OrthogonalFamily ℂ (fun _ : {k : ℕ // 0 < M.singularVal k} ↦ ℂ) V := by
    intro i j hij c₁ c₂
    simp only [V, LinearIsometry.toSpanSingleton_apply, inner_smul_left, inner_smul_right]
    have hne : i.1 ≠ j.1 := fun h ↦ hij (Subtype.ext h)
    rw [M.orthonormal_basisFun.2 hne, mul_zero, mul_zero]
  let iso : lp (fun _ : {k : ℕ // 0 < M.singularVal k} ↦ ℂ) 2 →L[ℂ] Lp ℂ 2 μ :=
    horth.linearIsometry.toContinuousLinearMap
  iso.comp (M.multLp.comp M.hilbertBasis.repr.toContinuousLinearEquiv.toContinuousLinearMap)

/-- Action of `M.toL2CLM` on each basis vector `M.hilbertBasis k`. -/
theorem toL2CLM_hilbertBasis (k : {k : ℕ // 0 < M.singularVal k}) :
    M.toL2CLM (M.hilbertBasis k) =
      (M.singularVal k.1 : ℂ) • (M.memLp_basisFun k.1).toLp (M.basisFun k.1) := by
  let V : {j : ℕ // 0 < M.singularVal j} → (ℂ →ₗᵢ[ℂ] Lp ℂ 2 μ) :=
    fun j ↦ LinearIsometry.toSpanSingleton ℂ (Lp ℂ 2 μ) (M.orthonormal_basisFun.1 j.1)
  have horth : OrthogonalFamily ℂ (fun _ : {j : ℕ // 0 < M.singularVal j} ↦ ℂ) V := by
    intro i j hij c₁ c₂
    simp only [V, LinearIsometry.toSpanSingleton_apply, inner_smul_left, inner_smul_right]
    rw [M.orthonormal_basisFun.2 (fun h ↦ hij (Subtype.ext h)), mul_zero, mul_zero]
  have hrepr : M.hilbertBasis.repr (M.hilbertBasis k) = lp.single 2 k (1 : ℂ) :=
    HilbertBasis.repr_self M.hilbertBasis k
  change horth.linearIsometry (M.multLpVec (M.hilbertBasis.repr (M.hilbertBasis k))) = _
  have hmult : M.multLpVec (M.hilbertBasis.repr (M.hilbertBasis k)) =
      lp.single 2 k (M.singularVal k.1 : ℂ) := by
    ext j
    change (M.singularVal j.1 : ℂ) * M.hilbertBasis.repr (M.hilbertBasis k) j =
      (lp.single 2 k (M.singularVal k.1 : ℂ) :
        lp (fun _ : {j : ℕ // 0 < M.singularVal j} ↦ ℂ) 2) j
    rw [hrepr]
    by_cases hjk : j = k
    · subst hjk; simp
    · simp [lp.single_apply, hjk]
  rw [hmult, OrthogonalFamily.linearIsometry_apply_single]
  rfl

/-- Every `f : H` belongs to $L_2(\mu)$ and agrees $\mu$-almost everywhere with `M.toL2CLM f`. -/
theorem coeFn_toL2CLM (f : H) : (M.toL2CLM f : D → ℂ) =ᵐ[μ] (f : D → ℂ) := by
  have htend_H : Tendsto (fun n : ℕ ↦ M.truncProj n f) atTop (𝓝 f) := by
    have hhas := M.hilbertBasis.hasSum_repr f
    have htend_sets : Tendsto M.activeFinset atTop atTop := by
      rw [tendsto_atTop_atTop]
      intro s
      refine ⟨s.sup Subtype.val + 1, fun n hn k hk ↦ ?_⟩
      rw [activeFinset, Finset.mem_subtype, Finset.mem_range]
      have hle : k.1 ≤ s.sup Subtype.val := Finset.le_sup (f := Subtype.val) hk
      omega
    refine (hhas.comp htend_sets).congr fun n ↦ ?_
    simp [truncProj, HilbertBasis.repr_apply_apply]
  have htrunc_eq : ∀ (n : ℕ) (x : D),
      (M.truncProj n f : D → ℂ) x =
        ∑ k ∈ M.activeFinset n,
          ⟪M.hilbertBasis k, f⟫_ℂ * ((M.singularVal k.1 : ℂ) * M.basisFun k.1 x) := by
    intro n x
    have hproj : M.truncProj n f =
        ∑ k ∈ M.activeFinset n, ⟪M.hilbertBasis k, f⟫_ℂ • M.hilbertBasis k := by
      simp [truncProj]
    rw [hproj, rkhs_coe_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [RKHS.coe_smul, Pi.smul_apply, M.coe_hilbertBasis, smul_eq_mul]
  have htrunc_meas : ∀ n : ℕ, AEStronglyMeasurable (M.truncProj n f : D → ℂ) μ := by
    intro n
    have hcoe : (M.truncProj n f : D → ℂ) =
        ∑ k ∈ M.activeFinset n, fun x ↦
          ⟪M.hilbertBasis k, f⟫_ℂ * ((M.singularVal k.1 : ℂ) * M.basisFun k.1 x) := by
      ext x; rw [htrunc_eq, Finset.sum_apply]
    rw [hcoe]
    refine Finset.aestronglyMeasurable_sum _ fun k _ ↦ ?_
    exact ((M.memLp_basisFun k.1).aestronglyMeasurable.const_mul _).const_mul _
  have htend_pt : ∀ x : D, Tendsto (fun n : ℕ ↦ (M.truncProj n f : D → ℂ) x) atTop (𝓝 (f x)) :=
    fun x ↦ (RKHS.continuous_eval_const (H := H) x).tendsto f |>.comp htend_H
  have hf_meas : AEStronglyMeasurable (f : D → ℂ) μ :=
    aestronglyMeasurable_of_tendsto_ae atTop htrunc_meas
      (Filter.Eventually.of_forall htend_pt)
  have htrunc_L2 : ∀ n : ℕ,
      (M.toL2CLM (M.truncProj n f) : D → ℂ) =ᵐ[μ] (M.truncProj n f : D → ℂ) := by
    intro n
    have hmap : M.toL2CLM (M.truncProj n f) =
        ∑ k ∈ M.activeFinset n,
          (⟪M.hilbertBasis k, f⟫_ℂ * (M.singularVal k.1 : ℂ)) •
            (M.memLp_basisFun k.1).toLp (M.basisFun k.1) := by
      have hproj : M.truncProj n f =
          ∑ k ∈ M.activeFinset n, ⟪M.hilbertBasis k, f⟫_ℂ • M.hilbertBasis k := by
        simp [truncProj]
      rw [hproj, map_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [map_smul, M.toL2CLM_hilbertBasis, smul_smul]
    rw [hmap]
    have hsum := lp_coeFn_sum (M.activeFinset n) fun k ↦
      (⟪M.hilbertBasis k, f⟫_ℂ * (M.singularVal k.1 : ℂ)) •
        (M.memLp_basisFun k.1).toLp (M.basisFun k.1)
    have hterm : ∀ᵐ x ∂μ, ∀ k ∈ M.activeFinset n,
        (((⟪M.hilbertBasis k, f⟫_ℂ * (M.singularVal k.1 : ℂ)) •
          (M.memLp_basisFun k.1).toLp (M.basisFun k.1) : Lp ℂ 2 μ) : D → ℂ) x =
          ⟪M.hilbertBasis k, f⟫_ℂ * ((M.singularVal k.1 : ℂ) * M.basisFun k.1 x) := by
      rw [eventually_all_finset]
      intro k _
      filter_upwards [Lp.coeFn_smul (⟪M.hilbertBasis k, f⟫_ℂ * (M.singularVal k.1 : ℂ))
        ((M.memLp_basisFun k.1).toLp (M.basisFun k.1)),
        (M.memLp_basisFun k.1).coeFn_toLp] with x hx1 hx2
      rw [hx1, Pi.smul_apply, hx2, smul_eq_mul, mul_assoc]
    filter_upwards [hsum, hterm] with x hx1 hx2
    rw [hx1, Finset.sum_congr rfl hx2, ← htrunc_eq]
  have htend_L2 : Tendsto (fun n : ℕ ↦ ‖M.toL2CLM f - M.toL2CLM (M.truncProj n f)‖ₑ ^ (2 : ℝ))
      atTop (𝓝 0) := by
    have hcont : Tendsto (fun n : ℕ ↦ M.toL2CLM (M.truncProj n f)) atTop (𝓝 (M.toL2CLM f)) :=
      M.toL2CLM.continuous.tendsto f |>.comp htend_H
    have hnorm0 : Tendsto (fun n : ℕ ↦ ‖M.toL2CLM f - M.toL2CLM (M.truncProj n f)‖)
        atTop (𝓝 0) := by
      simpa [dist_eq_norm] using tendsto_iff_dist_tendsto_zero.mp hcont |>.congr fun _ ↦
        dist_comm _ _
    have hpow0 : Tendsto (fun n : ℕ ↦ ‖M.toL2CLM f - M.toL2CLM (M.truncProj n f)‖ ^ 2)
        atTop (𝓝 0) := by
      simpa using hnorm0.pow 2
    have hsq0 : Tendsto (fun n : ℕ ↦ ENNReal.ofReal
        (‖M.toL2CLM f - M.toL2CLM (M.truncProj n f)‖ ^ 2)) atTop (𝓝 0) := by
      simpa using ENNReal.tendsto_ofReal hpow0
    refine hsq0.congr fun n ↦ ?_
    rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm, ← ENNReal.rpow_natCast]
    norm_num
  have hlint_eq : ∀ n : ℕ,
      ∫⁻ x, ‖(M.toL2CLM f : D → ℂ) x - (M.truncProj n f : D → ℂ) x‖ₑ ^ (2 : ℝ) ∂μ =
        ‖M.toL2CLM f - M.toL2CLM (M.truncProj n f)‖ₑ ^ (2 : ℝ) := by
    intro n
    have hae_sub : (fun x ↦ (M.toL2CLM f : D → ℂ) x - (M.truncProj n f : D → ℂ) x) =ᵐ[μ]
        ((M.toL2CLM f - M.toL2CLM (M.truncProj n f) : Lp ℂ 2 μ) : D → ℂ) := by
      filter_upwards [Lp.coeFn_sub (M.toL2CLM f) (M.toL2CLM (M.truncProj n f)),
        htrunc_L2 n] with x hx1 hx2
      rw [hx1, Pi.sub_apply, hx2]
    have hmeas_sub : AEStronglyMeasurable
        (fun x ↦ (M.toL2CLM f : D → ℂ) x - (M.truncProj n f : D → ℂ) x) μ :=
      (Lp.aestronglyMeasurable (M.toL2CLM f)).sub (htrunc_meas n)
    have heLp := eLpNorm_congr_ae (p := 2) hae_sub
    rw [← Lp.eNorm_def,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hmeas_sub] at heLp
    have hpow := congrArg (fun z : ℝ≥0∞ ↦ z ^ (2 : ℝ)) heLp
    simp only [ENNReal.toReal_ofNat, one_div] at hpow
    rwa [← ENNReal.rpow_mul, inv_mul_cancel₀ (by norm_num), ENNReal.rpow_one] at hpow
  have hfatou : ∫⁻ x, ‖(M.toL2CLM f : D → ℂ) x - f x‖ₑ ^ (2 : ℝ) ∂μ ≤ 0 := by
    have hpt_lim : ∀ x : D,
        liminf (fun n : ℕ ↦ ‖(M.toL2CLM f : D → ℂ) x - (M.truncProj n f : D → ℂ) x‖ₑ ^ (2 : ℝ))
          atTop = ‖(M.toL2CLM f : D → ℂ) x - f x‖ₑ ^ (2 : ℝ) := by
      intro x
      refine Tendsto.liminf_eq ?_
      have hsub : Tendsto (fun n : ℕ ↦ (M.toL2CLM f : D → ℂ) x - (M.truncProj n f : D → ℂ) x)
          atTop (𝓝 ((M.toL2CLM f : D → ℂ) x - f x)) :=
        tendsto_const_nhds.sub (htend_pt x)
      exact (Continuous.tendsto (by fun_prop : Continuous fun z : ℂ ↦ ‖z‖ₑ ^ (2 : ℝ)) _).comp hsub
    simp_rw [← hpt_lim]
    refine (MeasureTheory.lintegral_liminf_le' fun n ↦ ?_).trans ?_
    · have hmeas_sub : AEStronglyMeasurable
          (fun x ↦ (M.toL2CLM f : D → ℂ) x - (M.truncProj n f : D → ℂ) x) μ :=
        (Lp.aestronglyMeasurable (M.toL2CLM f)).sub (htrunc_meas n)
      exact hmeas_sub.eNorm.pow_const (2 : ℝ)
    · have heq_fn : (fun n ↦ ∫⁻ x,
          ‖(M.toL2CLM f : D → ℂ) x - (M.truncProj n f : D → ℂ) x‖ₑ ^ (2 : ℝ) ∂μ) =
          fun n ↦ ‖M.toL2CLM f - M.toL2CLM (M.truncProj n f)‖ₑ ^ (2 : ℝ) :=
        funext hlint_eq
      rw [heq_fn]
      exact le_of_eq htend_L2.liminf_eq
  have heLp0 : eLpNorm (fun x ↦ (M.toL2CLM f : D → ℂ) x - f x) 2 μ = 0 := by
    have hmeas_diff : AEStronglyMeasurable (fun x ↦ (M.toL2CLM f : D → ℂ) x - f x) μ :=
      (Lp.aestronglyMeasurable (M.toL2CLM f)).sub hf_meas
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hmeas_diff]
    simp only [ENNReal.toReal_ofNat]
    have hz : ∫⁻ x, ‖(M.toL2CLM f : D → ℂ) x - f x‖ₑ ^ (2 : ℝ) ∂μ = 0 :=
      le_antisymm hfatou (by positivity)
    rw [hz]
    norm_num
  have hae0 := (eLpNorm_eq_zero_iff (by norm_num)).mp heLp0
  filter_upwards [hae0] with x hx
  exact sub_eq_zero.mp hx

/-- Every `f : H` satisfies `MemLp f 2 μ`. -/
theorem memLp_two (M : MercerExpansion μ H) (f : H) : MemLp (f : D → ℂ) 2 μ :=
  (Lp.memLp (M.toL2CLM f)).ae_eq (M.coeFn_toL2CLM f)

/-- Orthogonal residual property in $L_2(\mu)$: for any $f \in H$ and any $g \in V_m$,
`eLpNorm (fun x ↦ (M.truncProj m f) x - g x) 2 μ ≤ eLpNorm (fun x ↦ f x - g x) 2 μ`. -/
theorem eLpNorm_truncProj_sub_le (m : ℕ) (f : H) {g : D → ℂ} (hg : g ∈ M.basisSubspace m) :
    eLpNorm (fun x ↦ (M.truncProj m f) x - g x) 2 μ ≤
      eLpNorm (fun x ↦ f x - g x) 2 μ := by
  have hg_mem : MemLp g 2 μ := M.memLp_of_mem_basisSubspace hg
  let r_H : H := f - M.truncProj m f
  let d_fn : D → ℂ := fun x ↦ (M.truncProj m f) x - g x
  have hd_V : d_fn ∈ M.basisSubspace m :=
    Submodule.sub_mem _ (M.coe_truncProj_mem_basisSubspace m f) hg
  have hd_mem : MemLp d_fn 2 μ := (M.memLp_two (M.truncProj m f)).sub hg_mem
  have horth_basis : ∀ i : Fin m,
      ⟪M.toL2CLM r_H, (M.memLp_basisFun i.1).toLp (M.basisFun i.1)⟫_ℂ = 0 := by
    intro i
    have hL2_has := M.toL2CLM.hasSum (M.hilbertBasis.hasSum_repr r_H)
    have hinner_tend : Tendsto (fun s : Finset {k : ℕ // 0 < M.singularVal k} ↦
        ⟪∑ k ∈ s, M.toL2CLM (M.hilbertBasis.repr r_H k • M.hilbertBasis k),
          (M.memLp_basisFun i.1).toLp (M.basisFun i.1)⟫_ℂ) atTop
        (𝓝 ⟪M.toL2CLM r_H, (M.memLp_basisFun i.1).toLp (M.basisFun i.1)⟫_ℂ) :=
      ((Continuous.inner continuous_id continuous_const).tendsto _).comp hL2_has
    suffices hzero : ∀ k : {k : ℕ // 0 < M.singularVal k},
        ⟪M.toL2CLM (M.hilbertBasis.repr r_H k • M.hilbertBasis k),
          (M.memLp_basisFun i.1).toLp (M.basisFun i.1)⟫_ℂ = 0 by
      have h0_ev : (fun s : Finset {k : ℕ // 0 < M.singularVal k} ↦
          ⟪∑ k ∈ s, M.toL2CLM (M.hilbertBasis.repr r_H k • M.hilbertBasis k),
            (M.memLp_basisFun i.1).toLp (M.basisFun i.1)⟫_ℂ) = fun _ ↦ 0 := by
        ext s; rw [sum_inner]; exact Finset.sum_eq_zero fun k _ ↦ hzero k
      rw [h0_ev] at hinner_tend
      exact tendsto_nhds_unique hinner_tend tendsto_const_nhds
    intro k
    rw [map_smul, M.toL2CLM_hilbertBasis, inner_smul_left, inner_smul_left]
    by_cases hki : k.1 = i.1
    · have hk_act : k ∈ M.activeFinset m := M.mem_activeFinset_iff m k |>.mpr (hki ▸ i.2)
      have hrepr0 : M.hilbertBasis.repr r_H k = 0 := by
        rw [map_sub, lp.coeFn_sub, Pi.sub_apply, HilbertBasis.repr_apply_apply,
          HilbertBasis.repr_apply_apply, M.truncProj_eq_sum, inner_sum]
        simp only [inner_smul_right]
        have horth : ∀ j ∈ M.activeFinset m,
            ⟪M.hilbertBasis k, M.hilbertBasis j⟫_ℂ = if k = j then 1 else 0 :=
          fun j _ ↦ orthonormal_iff_ite.mp M.hilbertBasis.orthonormal k j
        rw [Finset.sum_congr rfl fun j hj ↦ by rw [horth j hj, mul_ite, mul_one, mul_zero]]
        simp [hk_act]
      simp [hrepr0]
    · rw [M.orthonormal_basisFun.2 hki, mul_zero, mul_zero]
  have horth_d : ⟪M.toL2CLM r_H, hd_mem.toLp d_fn⟫_ℂ = 0 := by
    obtain ⟨c, hc_sum⟩ := M.exists_eq_sum_of_mem_basisSubspace hd_V
    have htoLp : hd_mem.toLp d_fn =
        ∑ i : Fin m, c i • (M.memLp_basisFun i.1).toLp (M.basisFun i.1) := by
      apply Lp.ext
      have h2 := lp_coeFn_sum Finset.univ fun i : Fin m ↦
        c i • (M.memLp_basisFun i.1).toLp (M.basisFun i.1)
      have h3 : ∀ᵐ x ∂μ, ∀ i : Fin m,
          ((c i • (M.memLp_basisFun i.1).toLp (M.basisFun i.1) : Lp ℂ 2 μ) : D → ℂ) x =
            c i * M.basisFun i.1 x :=
        eventually_all.mpr fun i ↦ by
          filter_upwards [Lp.coeFn_smul (c i) ((M.memLp_basisFun i.1).toLp (M.basisFun i.1)),
            (M.memLp_basisFun i.1).coeFn_toLp] with x hx1 hx2
          rw [hx1, Pi.smul_apply, hx2, smul_eq_mul]
      filter_upwards [hd_mem.coeFn_toLp, h2, h3] with x hx1 hx2 hx3
      rw [hx1, hc_sum, hx2]
      exact Finset.sum_congr rfl fun i _ ↦ (hx3 i).symm
    rw [htoLp, inner_sum]
    exact Finset.sum_eq_zero fun i _ ↦ by rw [inner_smul_right, horth_basis i, mul_zero]
  have hpyth : ‖hd_mem.toLp d_fn‖ ≤ ‖M.toL2CLM r_H + hd_mem.toLp d_fn‖ := by
    have hsq := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth_d
    nlinarith [norm_nonneg (M.toL2CLM r_H), norm_nonneg (hd_mem.toLp d_fn),
      norm_nonneg (M.toL2CLM r_H + hd_mem.toLp d_fn)]
  have hae_sum : ((M.toL2CLM r_H + hd_mem.toLp d_fn : Lp ℂ 2 μ) : D → ℂ) =ᵐ[μ]
      fun x ↦ f x - g x := by
    filter_upwards [Lp.coeFn_add (M.toL2CLM r_H) (hd_mem.toLp d_fn), M.coeFn_toL2CLM r_H,
      hd_mem.coeFn_toLp] with x hx1 hx2 hx3
    rw [hx1, Pi.add_apply, hx2, hx3]; simp [r_H, d_fn]
  rw [← Lp.eNorm_toLp hd_mem, ← eLpNorm_congr_ae hae_sum, ← Lp.eNorm_def,
    ← ofReal_norm, ← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal hpyth

/-- **$L_2$-to-$L_\infty$ RKHS lifting inequality**: for any operator `A : H → (D → ℂ)` mapping
into $V_m = \mathrm{span}\{b_0, \dots, b_{m-1}\}$ and every $f \in H$,
`eLpNorm (f - A f) ⊤ μ ≤ ‖K_m‖_∞^{1/2} * ‖f - P_m f‖_H + Λ_m * eLpNorm (f - A f) 2 μ`. -/
theorem eLpNorm_sub_le_residual_add_christoffel (m : ℕ) (A : H → (D → ℂ))
    (hA : ∀ h : H, A h ∈ M.basisSubspace m) (f : H) :
    eLpNorm (fun x ↦ f x - A f x) ⊤ μ ≤
      M.eResidualDiagNorm m ^ (1 / 2 : ℝ) * ‖f - M.truncProj m f‖ₑ +
        eChristoffel (M.basisSubspace m) μ * eLpNorm (fun x ↦ f x - A f x) 2 μ := by
  have hsplit : (fun x ↦ f x - A f x) =
      (fun x ↦ (f - M.truncProj m f) x) + (fun x ↦ (M.truncProj m f) x - A f x) := by
    ext x; simp [sub_add_sub_cancel]
  conv_lhs => rw [hsplit]
  refine (eLpNorm_add_le le_top).trans ?_
  gcongr
  · rw [eLpNorm_exponent_top (M.memLp_two (f - M.truncProj m f)).aestronglyMeasurable,
      eLpNormEssSup, mul_comm]
    refine essSup_le_of_ae_le _ ?_
    filter_upwards [ae_le_essSup (f := M.eResidualDiag m)] with x hx
    exact (M.enorm_sub_truncProj_apply_le m f x).trans
      (mul_le_mul' le_rfl (ENNReal.rpow_le_rpow hx (by positivity)))
  · have hd_V : (fun x ↦ (M.truncProj m f) x - A f x) ∈ M.basisSubspace m :=
      Submodule.sub_mem _ (M.coe_truncProj_mem_basisSubspace m f) (hA f)
    have hd_2 : eLpNorm (fun x ↦ (M.truncProj m f) x - A f x) 2 μ ≠ ⊤ :=
      (M.memLp_of_mem_basisSubspace hd_V).eLpNorm_lt_top.ne
    exact (eLpNorm_top_le_eChristoffel_mul_eLpNorm_two hd_V hd_2).trans
      (by gcongr; exact M.eLpNorm_truncProj_sub_le m f (hA f))

/-- Strong pointwise-supremum RKHS lifting inequality: for any `A : H → (D → ℂ)` mapping into
$V_m$ and every $f \in H$,
`⨆ x, ‖f x - A f x‖ₑ ≤ (⨆ x, K_m(x,x))^{1/2} * ‖f - P_m f‖_H + Λ_sup(V_m) * ‖f - A f‖_2`. -/
theorem iSup_enorm_sub_le_residual_add_christoffel (m : ℕ) (A : H → (D → ℂ))
    (hA : ∀ h : H, A h ∈ M.basisSubspace m) (f : H) :
    (⨆ x : D, ‖f x - A f x‖ₑ) ≤
      M.eSupResidualDiagNorm m ^ (1 / 2 : ℝ) * ‖f - M.truncProj m f‖ₑ +
        eSupChristoffel (M.basisSubspace m) μ * eLpNorm (fun x ↦ f x - A f x) 2 μ := by
  refine iSup_le fun x ↦ ?_
  have htri : ‖f x - A f x‖ₑ ≤
      ‖(f - M.truncProj m f) x‖ₑ + ‖(M.truncProj m f) x - A f x‖ₑ := by
    have hsplit : f x - A f x = (f - M.truncProj m f) x + ((M.truncProj m f) x - A f x) := by
      simp [sub_add_sub_cancel]
    rw [hsplit]
    exact eNorm_add_le ((f - M.truncProj m f) x) ((M.truncProj m f) x - A f x)
  refine htri.trans (add_le_add ?_ ?_)
  · rw [mul_comm]
    refine (M.enorm_sub_truncProj_apply_le m f x).trans ?_
    gcongr
    exact le_iSup (M.eResidualDiag m) x
  · set d : D → ℂ := fun y ↦ (M.truncProj m f) y - A f y
    have hd_V : d ∈ M.basisSubspace m :=
      Submodule.sub_mem _ (M.coe_truncProj_mem_basisSubspace m f) (hA f)
    have hd_mem : MemLp d 2 μ := M.memLp_of_mem_basisSubspace hd_V
    rcases eq_or_ne (eLpNorm d 2 μ) 0 with hd0 | hdnz
    · obtain ⟨c, hc_sum⟩ := M.exists_eq_sum_of_mem_basisSubspace hd_V
      have hc_zero : ∀ i : Fin m, c i = 0 := by
        have htoLp : hd_mem.toLp d =
            ∑ i : Fin m, c i • (M.memLp_basisFun i.1).toLp (M.basisFun i.1) := by
          apply Lp.ext
          have h2 := lp_coeFn_sum Finset.univ fun i : Fin m ↦
            c i • (M.memLp_basisFun i.1).toLp (M.basisFun i.1)
          have h3 : ∀ᵐ y ∂μ, ∀ i : Fin m,
              ((c i • (M.memLp_basisFun i.1).toLp (M.basisFun i.1) : Lp ℂ 2 μ) : D → ℂ) y =
                c i * M.basisFun i.1 y :=
            eventually_all.mpr fun i ↦ by
              filter_upwards [Lp.coeFn_smul (c i) ((M.memLp_basisFun i.1).toLp (M.basisFun i.1)),
                (M.memLp_basisFun i.1).coeFn_toLp] with y hy1 hy2
              rw [hy1, Pi.smul_apply, hy2, smul_eq_mul]
          filter_upwards [hd_mem.coeFn_toLp, h2, h3] with y hy1 hy2 hy3
          rw [hy1, hc_sum, hy2]
          exact Finset.sum_congr rfl fun i _ ↦ (hy3 i).symm
        have horth_fin : Orthonormal ℂ fun i : Fin m ↦
            (M.memLp_basisFun i.1).toLp (M.basisFun i.1) :=
          M.orthonormal_basisFun.comp (fun i : Fin m ↦ i.1) (fun _ _ h ↦ Fin.ext h)
        have hnorm0 : ‖hd_mem.toLp d‖ ^ 2 = 0 := by
          have hen : ‖hd_mem.toLp d‖ₑ = 0 := by rwa [Lp.eNorm_toLp]
          simp [eNorm_eq_zero.mp hen]
        rw [htoLp, orthonormal_norm_sum_smul_sq horth_fin] at hnorm0
        have hall0 := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)).mp hnorm0
        exact fun i ↦ norm_eq_zero.mp (sq_eq_zero_iff.mp (hall0 i (Finset.mem_univ i)))
      have hdx0 : d x = 0 := by rw [hc_sum]; simp [hc_zero]
      change ‖d x‖ₑ ≤ _
      rw [hdx0, eNorm_zero]; positivity
    · have hsup_le : (⨆ y : D, ‖d y‖ₑ) / eLpNorm d 2 μ ≤ eSupChristoffel (M.basisSubspace m) μ :=
        div_eLpNorm_two_le_eSupChristoffel hd_V hdnz
      calc
        ‖d x‖ₑ ≤ ⨆ y : D, ‖d y‖ₑ := le_iSup (fun y : D ↦ ‖d y‖ₑ) x
        _ = ((⨆ y : D, ‖d y‖ₑ) / eLpNorm d 2 μ) * eLpNorm d 2 μ :=
          (ENNReal.div_mul_cancel hdnz hd_mem.eLpNorm_lt_top.ne).symm
        _ ≤ eSupChristoffel (M.basisSubspace m) μ * eLpNorm d 2 μ := by gcongr
        _ ≤ eSupChristoffel (M.basisSubspace m) μ * eLpNorm (fun y ↦ f y - A f y) 2 μ := by
          gcongr
          exact M.eLpNorm_truncProj_sub_le m f (hA f)

/-- **Residual Mercer diagonal bound**: for every $m \ge 1$,
`eResidualDiagNorm M m ≤
  2 * ∑' j, Λ(V_{4(⌊m/4⌋ + j + 1)})^2 * σ_{⌊m/4⌋ + j}^2 / (⌊m/4⌋ + j + 1)`. -/
theorem eResidualDiagNorm_le_two_mul_tsum {m : ℕ} (hm : 0 < m) :
    M.eResidualDiagNorm m ≤
      2 * ∑' j : ℕ,
        eChristoffel (M.basisSubspace (4 * (m / 4 + j + 1))) μ ^ 2 *
          ENNReal.ofReal (M.singularVal (m / 4 + j) ^ 2) /
          ((m / 4 + j + 1 : ℕ) : ℝ≥0∞) := by
  set a : ℕ → ℝ≥0∞ := fun k ↦ ENNReal.ofReal (M.singularVal k ^ 2)
  set L : ℕ → ℝ≥0∞ := fun n ↦ eChristoffel (M.basisSubspace n) μ ^ 2
  have ha : Antitone a := fun i j hij ↦ ENNReal.ofReal_le_ofReal
    (pow_le_pow_left₀ (M.singularVal_nonneg j) (M.singularVal_antitone hij) 2)
  have hL : Monotone L := fun i j hij ↦ by
    refine pow_le_pow_left' (eChristoffel_mono ?_ μ) 2
    refine Submodule.span_mono ?_
    rintro _ ⟨⟨k, hk⟩, rfl⟩
    exact ⟨⟨k, lt_of_lt_of_le hk hij⟩, rfl⟩
  -- For each dyadic level `n`, `∑_{2^ℓ < k ≤ 2^{ℓ+1}} |b_{k-1}(x)|^2 ≤ L (2^{ℓ+1})` μ-a.e.
  have hblock_ae : ∀ n : ℕ, ∀ᵐ x ∂μ,
      (∑ k ∈ Finset.Ioc (2 ^ (Nat.log 2 m + n)) (2 ^ (Nat.log 2 m + n + 1)),
        ENNReal.ofReal ((M.singularVal (k - 1) * ‖M.basisFun (k - 1) x‖) ^ 2)) ≤
        a (2 ^ (Nat.log 2 m + n) - 1) * L (2 ^ (Nat.log 2 m + n + 1)) := by
    intro n
    set N := 2 ^ (Nat.log 2 m + n + 1)
    have horth_N : Orthonormal ℂ fun i : Fin N ↦ (M.memLp_basisFun i.1).toLp (M.basisFun i.1) :=
      M.orthonormal_basisFun.comp (fun i : Fin N ↦ i.1) (fun _ _ h ↦ Fin.ext h)
    have hL_eq : L N = eLpNorm (fun x ↦ ∑ i : Fin N, ‖M.basisFun i.1 x‖ ^ 2) ⊤ μ :=
      eChristoffel_sq_eq_eLpNorm_sum_norm_sq (fun i : Fin N ↦ M.memLp_basisFun i.1) horth_N
    have hsum_meas : AEStronglyMeasurable (fun x ↦ ∑ i : Fin N, ‖M.basisFun i.1 x‖ ^ 2) μ := by
      have heq : (fun x ↦ ∑ i : Fin N, ‖M.basisFun i.1 x‖ ^ 2) =
          ∑ i : Fin N, fun x ↦ ‖M.basisFun i.1 x‖ ^ 2 := by
        ext x; simp
      rw [heq]
      exact Finset.aestronglyMeasurable_sum Finset.univ fun i _ ↦
        (M.memLp_basisFun i.1).aestronglyMeasurable.norm.pow 2
    rw [eLpNorm_exponent_top hsum_meas] at hL_eq
    filter_upwards [eNorm_ae_le_eLpNormEssSup
      (fun x ↦ ∑ i : Fin N, ‖M.basisFun i.1 x‖ ^ 2) μ] with x hx
    calc
      ∑ k ∈ Finset.Ioc (2 ^ (Nat.log 2 m + n)) N,
          ENNReal.ofReal ((M.singularVal (k - 1) * ‖M.basisFun (k - 1) x‖) ^ 2)
          ≤ ∑ k ∈ Finset.Ioc (2 ^ (Nat.log 2 m + n)) N,
              a (2 ^ (Nat.log 2 m + n) - 1) * ENNReal.ofReal (‖M.basisFun (k - 1) x‖ ^ 2) := by
        refine Finset.sum_le_sum fun k hk ↦ ?_
        rw [Finset.mem_Ioc] at hk
        rw [mul_pow, ENNReal.ofReal_mul (sq_nonneg _)]
        gcongr
        exact ha (by omega)
      _ = a (2 ^ (Nat.log 2 m + n) - 1) *
            ∑ k ∈ Finset.Ioc (2 ^ (Nat.log 2 m + n)) N,
              ENNReal.ofReal (‖M.basisFun (k - 1) x‖ ^ 2) := by
        rw [← Finset.mul_sum]
      _ ≤ a (2 ^ (Nat.log 2 m + n) - 1) * L N := by
        gcongr
        rw [hL_eq, ← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ sq_nonneg _)]
        have hsub_sum : ∑ k ∈ Finset.Ioc (2 ^ (Nat.log 2 m + n)) N, ‖M.basisFun (k - 1) x‖ ^ 2 ≤
            ∑ i : Fin N, ‖M.basisFun i.1 x‖ ^ 2 := by
          let emb : {k : ℕ // k ∈ Finset.Ioc (2 ^ (Nat.log 2 m + n)) N} ↪ Fin N :=
            ⟨fun k ↦ ⟨k.1 - 1, by have := Finset.mem_Ioc.mp k.2; omega⟩, fun k₁ k₂ h ↦ by
              have h₁ := Finset.mem_Ioc.mp k₁.2
              have h₂ := Finset.mem_Ioc.mp k₂.2
              have hv := Fin.mk.inj h
              exact Subtype.ext (by omega)⟩
          rw [← Finset.sum_attach]
          refine (Finset.sum_map Finset.univ emb
            (fun i : Fin N ↦ ‖M.basisFun i.1 x‖ ^ 2)).symm.trans_le ?_
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            (fun _ _ _ ↦ sq_nonneg _)
        have hnn : 0 ≤ ∑ i : Fin N, ‖M.basisFun i.1 x‖ ^ 2 :=
          Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
        refine (ENNReal.ofReal_le_ofReal hsub_sum).trans ?_
        rwa [ofReal_eq_eNorm_of_nonneg hnn]
  have hall_ae : ∀ᵐ x ∂μ, ∀ n : ℕ,
      (∑ k ∈ Finset.Ioc (2 ^ (Nat.log 2 m + n)) (2 ^ (Nat.log 2 m + n + 1)),
        ENNReal.ofReal ((M.singularVal (k - 1) * ‖M.basisFun (k - 1) x‖) ^ 2)) ≤
        a (2 ^ (Nat.log 2 m + n) - 1) * L (2 ^ (Nat.log 2 m + n + 1)) :=
    eventually_countable_forall.mpr hblock_ae
  rw [eResidualDiagNorm]
  refine essSup_le_of_ae_le _ ?_
  filter_upwards [hall_ae] with x hx
  calc
    M.eResidualDiag m x
        ≤ ∑' n : ℕ,
            ∑ k ∈ Finset.Ioc (2 ^ (Nat.log 2 m + n)) (2 ^ (Nat.log 2 m + n + 1)),
              ENNReal.ofReal ((M.singularVal (k - 1) * ‖M.basisFun (k - 1) x‖) ^ 2) :=
      tsum_tail_le_tsum_dyadic_Ioc
        (fun r ↦ ENNReal.ofReal ((M.singularVal r * ‖M.basisFun r x‖) ^ 2)) hm
    _ ≤ ∑' n : ℕ, a (2 ^ (Nat.log 2 m + n) - 1) * L (2 ^ (Nat.log 2 m + n + 1)) :=
      tsum_le_tsum hx
    _ ≤ 2 * ∑' j : ℕ,
          a (m / 4 + j) * L (4 * (m / 4 + j + 1)) / ((m / 4 + j + 1 : ℕ) : ℝ≥0∞) :=
      tsum_dyadic_le_two_mul_tsum_div ha hL hm
    _ = 2 * ∑' j : ℕ,
          L (4 * (m / 4 + j + 1)) * a (m / 4 + j) / ((m / 4 + j + 1 : ℕ) : ℝ≥0∞) := by
      congr 1; refine tsum_congr fun j ↦ by rw [mul_comm (a _) (L _)]

end MercerExpansion

end MercerExpansion

end PaperLib.InnerProductSpace


