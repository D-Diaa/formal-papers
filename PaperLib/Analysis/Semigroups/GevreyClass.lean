module

public import PaperLib.Analysis.SectorialCalculus.Generation
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import TauCeti.Analysis.Semigroups.BoundedGenerator.Basic
public import TauCeti.Analysis.Semigroups.Generation.LumerPhillips
public import TauCeti.Analysis.Semigroups.Resolvent.Complex

import PaperLib.Analysis.SectorialCalculus.ParabolicSmoothing
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Topology.Algebra.Order.Floor
import TauCeti.Analysis.Normed.Operator.Resolvent.NeumannSeries
import TauCeti.Analysis.Semigroups.Generator.OrbitDerivative
import TauCeti.Topology.Algebra.Module.LinearPMap.Resolvent.RestrictScalars

/-!
# Gevrey-Class Strongly Continuous Semigroups, Derivative Bootstrap, and Witnesses

Gevrey-class strongly continuous operator semigroups (`StronglyContinuousSemigroup`) on real and
complex Banach and Hilbert spaces: zero-resolvent Lumer–Phillips generation criteria, Gevrey
regularity classes (`IsGevreySemigroupAfter`, `IsGevreySemigroup`) and their calculus, the
operator-norm derivative bootstrap for smoothing semigroups, Gevrey inclusion of bounded-generator
and analytic semigroups, and separating positive and negative benchmark witnesses.

## Main declarations

* `LinearPMap`: `isMDissipative_of_isDissipative_of_zero_mem_resolventSet`,
  `exists_contractionSemigroup_of_isDissipative_of_zero_mem_resolventSet`,
  `exists_contractionSemigroup_complexGenerator_eq_of_re_inner_nonpos`
* `TauCeti.Semigroups.StronglyContinuousSemigroup`: `IsGevreySemigroupAfter`,
  `isGevreySemigroupAfter_def`, `isGevreySemigroupAfter_iff`, `IsGevreySemigroup`,
  `isGevreySemigroup_def`, `isGevreySemigroup_iff`, `IsGevreySemigroupAfter.mono_order`,
  `IsGevreySemigroupAfter.mono_time`, `IsGevreySemigroup.mono`, `IsGevreySemigroupAfter.expShift`,
  `IsGevreySemigroup.expShift`, `isGevreySemigroup_ofBounded`,
  `contDiffOn_and_iteratedDeriv_comp_of_generatorOp`,
  `isGevreySemigroup_of_iteratedDeriv_pow_bound`,
  `IsBoundedAnalyticSemigroup.isGevreySemigroup`, `IsAnalyticSemigroup.isGevreySemigroup`,
  `isGevreySemigroup_diagDecaySemigroup`, `isGevreySemigroup_unitaryPhaseSemigroup`,
  `hilbertPhaseLadderSemigroup`, `hilbertPhaseLadderSemigroup_apply`,
  `not_isGevreySemigroup_hilbertPhaseLadderSemigroup`
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal InnerProductSpace Interval NNReal Real

namespace LinearPMap

/-- A dissipative operator `B` on a real Banach space with `0 ∈ B.resolventSet` is maximally
dissipative via Neumann-series stability around `0`. -/
theorem isMDissipative_of_isDissipative_of_zero_mem_resolventSet
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (B : X →ₗ.[ℝ] X) (hB : TauCeti.Semigroups.IsDissipative B)
    (h0 : (0 : ℝ) ∈ B.resolventSet) : TauCeti.Semigroups.IsMDissipative B := by
  let lam : ℝ := 1 / (2 * (‖B.resolvent 0‖ + 1))
  have hlam : 0 < lam := by dsimp only [lam]; positivity
  have hlt : ‖lam - 0‖ * ‖B.resolvent 0‖ < 1 := by
    rw [sub_zero, Real.norm_of_nonneg hlam.le, div_mul_eq_mul_div, one_mul,
      div_lt_one (by positivity)]; linarith [norm_nonneg (B.resolvent 0)]
  exact hB.isMDissipative hlam (((LinearPMap.isResolventAt_iff_surjective_and_apply_smul_sub).mp
    (LinearPMap.isResolventAt_resolvent
      (TauCeti.LinearPMap.mem_resolventSet_of_norm_mul_lt_one h0 hlt))).1)

/-- Zero-resolvent Lumer–Phillips generation on a real Banach space: if `B` is densely defined,
dissipative, and `0 ∈ B.resolventSet`, then `B` generates a contraction semigroup on `X`. -/
theorem exists_contractionSemigroup_of_isDissipative_of_zero_mem_resolventSet
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (B : X →ₗ.[ℝ] X) (hdense : Dense (B.domain : Set X))
    (hB : TauCeti.Semigroups.IsDissipative B) (h0 : (0 : ℝ) ∈ B.resolventSet) :
    ∃ S : TauCeti.Semigroups.ContractionSemigroup X,
      S.toStronglyContinuousSemigroup.generator = B :=
  (B.isMDissipative_of_isDissipative_of_zero_mem_resolventSet hB
    h0).exists_contractionSemigroup_generator_eq hdense

/-- Zero-resolvent Lumer–Phillips generation on a complex Hilbert space: if `B : H →ₗ.[ℂ] H` is
densely defined, `Re ⟪B x, x⟫_ℂ ≤ 0` on `B.domain`, and `(0 : ℂ) ∈ B.resolventSet`, then `B` is
the complex generator of a complex-linear contraction semigroup on `H`. -/
theorem exists_contractionSemigroup_complexGenerator_eq_of_re_inner_nonpos
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (B : H →ₗ.[ℂ] H) (hdense : Dense (B.domain : Set H))
    (hdiss : ∀ x : B.domain, (⟪B x, (x : H)⟫_ℂ).re ≤ 0) (h0 : (0 : ℂ) ∈ B.resolventSet) :
    ∃ (S : TauCeti.Semigroups.ContractionSemigroup H)
      (hS : S.toStronglyContinuousSemigroup.IsComplexLinear),
      S.toStronglyContinuousSemigroup.complexGenerator hS = B := by
  let B₀ : H →ₗ.[ℝ] H := B.restrictScalars ℝ
  have hdense₀ : Dense (B₀.domain : Set H) := by
    rwa [show (B₀.domain : Set H) = (B.domain : Set H) from
      Set.ext fun _ ↦ LinearPMap.mem_restrictScalars_domain ℝ B]
  have hdiss₀ : TauCeti.Semigroups.IsDissipative B₀ := by
    rw [TauCeti.Semigroups.isDissipative_iff]; intro lam hlam x
    let xB : B.domain := ⟨(x : H), (LinearPMap.mem_restrictScalars_domain ℝ B).mp x.property⟩
    refine le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) ?_
    have hsub := @norm_sub_sq ℂ H _ _ _ (lam • (x : H)) (B₀ x)
    rw [RCLike.re_to_complex, norm_smul, Real.norm_of_nonneg hlam.le] at hsub
    have hre : (⟪lam • (x : H), B₀ x⟫_ℂ).re = lam * (⟪B xB, (x : H)⟫_ℂ).re := by
      have hBx : B₀ x = B xB := LinearPMap.restrictScalars_apply ℝ B x
      have hsymm : (⟪(x : H), B xB⟫_ℂ).re = (⟪B xB, (x : H)⟫_ℂ).re := by
        rw [← Complex.conj_re, inner_conj_symm]
      rw [hBx, RCLike.real_smul_eq_coe_smul (K := ℂ) lam (x : H), inner_smul_left]
      simp [hsymm]
    rw [hsub, hre]; nlinarith [hdiss xB, sq_nonneg ‖B₀ x‖]
  have h0_r : (0 : ℝ) ∈ B₀.resolventSet := by
    dsimp only [B₀]; rw [LinearPMap.mem_resolventSet_restrictScalars_iff]; simpa using h0
  obtain ⟨S, hgen⟩ :=
    B₀.exists_contractionSemigroup_of_isDissipative_of_zero_mem_resolventSet hdense₀ hdiss₀ h0_r
  exact ⟨S, S.toStronglyContinuousSemigroup.isComplexLinear_of_generator_eq_restrictScalars hgen,
    S.toStronglyContinuousSemigroup.complexGenerator_eq_of_generator_eq_restrictScalars _ hgen⟩

end LinearPMap

namespace TauCeti.Semigroups.StronglyContinuousSemigroup

section GevreyDefsAndCalculus

open scoped ContDiff

/-- A strongly continuous semigroup `S` on a real normed space `X` is of **Gevrey class `s` after
time `t₀`** if `0 ≤ t₀`, `1 < s`, `S.realOperator` is $C^\infty$ on `(t₀, ∞)`, and on each compact
`K ⊆ (t₀, ∞)` and `μ > 0` there exists `C > 0` such that
`‖iteratedDeriv n S.realOperator t‖ ≤ C * μ ^ n * (n!) ^ s` for all `t ∈ K` and `n : ℕ`. -/
def IsGevreySemigroupAfter {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (S : TauCeti.Semigroups.StronglyContinuousSemigroup X) (s t₀ : ℝ) : Prop :=
  0 ≤ t₀ ∧ 1 < s ∧ ContDiffOn ℝ ∞ S.realOperator (Set.Ioi t₀) ∧
    ∀ K : Set ℝ, IsCompact K → K ⊆ Set.Ioi t₀ → ∀ μ : ℝ, 0 < μ →
      ∃ C : ℝ, 0 < C ∧ ∀ t ∈ K, ∀ n : ℕ,
        ‖iteratedDeriv n S.realOperator t‖ ≤ C * μ ^ n * (n.factorial : ℝ) ^ s

/-- Definitional unfolding equation for `IsGevreySemigroupAfter`. -/
theorem isGevreySemigroupAfter_def {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (S : TauCeti.Semigroups.StronglyContinuousSemigroup X) (s t₀ : ℝ) :
    S.IsGevreySemigroupAfter s t₀ =
      (0 ≤ t₀ ∧ 1 < s ∧ ContDiffOn ℝ ∞ S.realOperator (Set.Ioi t₀) ∧
        ∀ K : Set ℝ, IsCompact K → K ⊆ Set.Ioi t₀ → ∀ μ : ℝ, 0 < μ →
          ∃ C : ℝ, 0 < C ∧ ∀ t ∈ K, ∀ n : ℕ,
            ‖iteratedDeriv n S.realOperator t‖ ≤ C * μ ^ n * (n.factorial : ℝ) ^ s) := by
  rw [IsGevreySemigroupAfter]

/-- Equivalence characterization of `IsGevreySemigroupAfter`. -/
@[simp, grind =]
theorem isGevreySemigroupAfter_iff {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (S : TauCeti.Semigroups.StronglyContinuousSemigroup X) (s t₀ : ℝ) :
    S.IsGevreySemigroupAfter s t₀ ↔
      0 ≤ t₀ ∧ 1 < s ∧ ContDiffOn ℝ ∞ S.realOperator (Set.Ioi t₀) ∧
        ∀ K : Set ℝ, IsCompact K → K ⊆ Set.Ioi t₀ → ∀ μ : ℝ, 0 < μ →
          ∃ C : ℝ, 0 < C ∧ ∀ t ∈ K, ∀ n : ℕ,
            ‖iteratedDeriv n S.realOperator t‖ ≤ C * μ ^ n * (n.factorial : ℝ) ^ s := by
  rw [isGevreySemigroupAfter_def]

/-- A strongly continuous semigroup `S` is of **Gevrey class `s`** if
`S.IsGevreySemigroupAfter s 0`. -/
def IsGevreySemigroup {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (S : TauCeti.Semigroups.StronglyContinuousSemigroup X) (s : ℝ) : Prop :=
  S.IsGevreySemigroupAfter s 0

/-- Definitional unfolding equation for `IsGevreySemigroup`. -/
theorem isGevreySemigroup_def {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (S : TauCeti.Semigroups.StronglyContinuousSemigroup X) (s : ℝ) :
    S.IsGevreySemigroup s = S.IsGevreySemigroupAfter s 0 := by rw [IsGevreySemigroup]

/-- Equivalence characterization of `IsGevreySemigroup` via `IsGevreySemigroupAfter s 0`. -/
@[simp, grind =]
theorem isGevreySemigroup_iff {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (S : TauCeti.Semigroups.StronglyContinuousSemigroup X) (s : ℝ) :
    S.IsGevreySemigroup s ↔ S.IsGevreySemigroupAfter s 0 := by rw [isGevreySemigroup_def]

/-- Upward monotonicity of `IsGevreySemigroupAfter` in the Gevrey exponent `s`. -/
theorem IsGevreySemigroupAfter.mono_order {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {S : TauCeti.Semigroups.StronglyContinuousSemigroup X} {s₁ s₂ t₀ : ℝ}
    (hs : s₁ ≤ s₂) (h : S.IsGevreySemigroupAfter s₁ t₀) : S.IsGevreySemigroupAfter s₂ t₀ := by
  rw [isGevreySemigroupAfter_iff] at h ⊢; obtain ⟨ht₀, hs₁, hsm, hbd⟩ := h
  refine ⟨ht₀, hs₁.trans_le hs, hsm, fun K hK hKs μ hμ ↦ ?_⟩
  obtain ⟨C, hCpos, hC⟩ := hbd K hK hKs μ hμ
  exact ⟨C, hCpos, fun t ht n ↦ (hC t ht n).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr (Nat.factorial_pos n)) hs)
    (by positivity))⟩

/-- Upward monotonicity of `IsGevreySemigroupAfter` in the onset time `t₀`. -/
theorem IsGevreySemigroupAfter.mono_time {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {S : TauCeti.Semigroups.StronglyContinuousSemigroup X} {s t₀ t₁ : ℝ}
    (ht : t₀ ≤ t₁) (h : S.IsGevreySemigroupAfter s t₀) : S.IsGevreySemigroupAfter s t₁ := by
  rw [isGevreySemigroupAfter_iff] at h ⊢; obtain ⟨ht₀, hs, hsm, hbd⟩ := h
  exact ⟨ht₀.trans ht, hs, hsm.mono (Set.Ioi_subset_Ioi ht),
    fun K hK hKs μ hμ ↦ hbd K hK (hKs.trans (Set.Ioi_subset_Ioi ht)) μ hμ⟩

/-- Upward monotonicity of `IsGevreySemigroup` in the Gevrey exponent `s`. -/
theorem IsGevreySemigroup.mono {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {S : TauCeti.Semigroups.StronglyContinuousSemigroup X} {s₁ s₂ : ℝ}
    (hs : s₁ ≤ s₂) (h : S.IsGevreySemigroup s₁) : S.IsGevreySemigroup s₂ :=
  IsGevreySemigroupAfter.mono_order hs h

private lemma exists_pow_le_mul_pow_factorial_rpow {a μ r : ℝ} (ha : 0 ≤ a) (hμ : 0 < μ)
    (hr : 1 ≤ r) : ∃ B : ℝ, 0 < B ∧ ∀ m : ℕ, a ^ m ≤ B * μ ^ m * (m.factorial : ℝ) ^ r := by
  obtain ⟨N, hN⟩ :=
    Metric.tendsto_atTop.mp (FloorSemiring.tendsto_pow_div_factorial_atTop (a / μ)) 1 zero_lt_one
  let term : ℕ → ℝ := fun k ↦ (a / μ) ^ k / (k.factorial : ℝ)
  have hnn : ∀ k : ℕ, 0 ≤ term k := fun k ↦ by dsimp only [term]; positivity
  let B : ℝ := 1 + ∑ k ∈ Finset.range N, term k
  refine ⟨B, add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun k _ ↦ hnn k), fun m ↦ ?_⟩
  have hle_B : term m ≤ B := by
    by_cases hm : m < N
    · exact (Finset.single_le_sum (fun k _ ↦ hnn k) (Finset.mem_range.mpr hm)).trans
        (by dsimp only [B]; linarith)
    · have hlt := hN m (not_lt.mp hm); rw [Real.dist_eq, sub_zero, abs_of_nonneg (hnn m)] at hlt
      dsimp only [B]; linarith [Finset.sum_nonneg fun k (_ : k ∈ Finset.range N) ↦ hnn k]
  have h1 : a ^ m ≤ B * (m.factorial : ℝ) * μ ^ m := by
    have := (div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos m))).mp hle_B
    rwa [div_pow, div_le_iff₀ (pow_pos hμ m)] at this
  have hfac : (m.factorial : ℝ) ≤ (m.factorial : ℝ) ^ r := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr (Nat.factorial_pos m)) hr
  exact (show a ^ m ≤ B * μ ^ m * (m.factorial : ℝ) by linarith).trans
    (mul_le_mul_of_nonneg_left hfac (by positivity))

private lemma iteratedDeriv_exp_neg_mul_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {U : Set ℝ} (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) (r : ℝ)
    (n : ℕ) {t : ℝ} (ht : t ∈ U) :
    iteratedDeriv n (fun u : ℝ ↦ Real.exp (-(r * u)) • f u) t = ∑ k ∈ Finset.range (n + 1),
      ((n.choose k : ℝ) * (-r) ^ k * Real.exp (-(r * t))) • iteratedDeriv (n - k) f t := by
  have hexp : ContDiff ℝ ∞ (fun u : ℝ ↦ Real.exp (-r * u)) := by fun_prop
  rw [show (fun u : ℝ ↦ Real.exp (-(r * u)) • f u) = ((fun u : ℝ ↦ Real.exp (-r * u)) • f) by
      ext u; simp [neg_mul],
    ← iteratedDerivWithin_univ, iteratedDerivWithin_smul (Set.mem_univ t) uniqueDiffOn_univ
      ((hexp.contDiffAt.of_le (by simp)).contDiffWithinAt)
      (((hf.contDiffAt (hU.mem_nhds ht)).of_le (by simp)).contDiffWithinAt)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [iteratedDerivWithin_univ, iteratedDerivWithin_univ,
    congrFun (iteratedDeriv_exp_const_mul k (-r)) t, neg_mul,
    ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, mul_assoc]

/-- Exponential shifting preserves `IsGevreySemigroupAfter s t₀` for every real shift `r : ℝ`. -/
theorem IsGevreySemigroupAfter.expShift {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {S : TauCeti.Semigroups.StronglyContinuousSemigroup X} {s t₀ : ℝ}
    (h : S.IsGevreySemigroupAfter s t₀) (r : ℝ) : (S.expShift r).IsGevreySemigroupAfter s t₀ := by
  rw [isGevreySemigroupAfter_iff] at h ⊢; obtain ⟨ht₀, hs, hsmooth, hbound⟩ := h
  let g : ℝ → X →L[ℝ] X := fun u ↦ Real.exp (-(r * u)) • S.realOperator u
  have heq_on : Set.EqOn (S.expShift r).realOperator g (Set.Ioi t₀) := fun u hu ↦
    S.expShift_realOperator_of_nonneg r u (ht₀.trans (Set.mem_Ioi.mp hu).le)
  refine ⟨ht₀, hs, ((by fun_prop : ContDiff ℝ ∞ fun u : ℝ ↦ Real.exp (-(r * u))).contDiffOn.smul
    hsmooth).congr heq_on, fun K hK hKsub μ hμ ↦ ?_⟩
  rcases K.eq_empty_or_nonempty with rfl | hK_ne
  · exact ⟨1, zero_lt_one, fun _ ht _ ↦ False.elim (Set.notMem_empty _ ht)⟩
  · obtain ⟨C₀, hC₀_pos, hC₀⟩ := hbound K hK hKsub (μ / 2) (half_pos hμ)
    obtain ⟨t_max, -, ht_max⟩ := hK.exists_isMaxOn hK_ne
      (by fun_prop : Continuous fun u : ℝ ↦ Real.exp (-(r * u))).continuousOn
    let M_exp : ℝ := Real.exp (-(r * t_max)); have hM_pos : 0 < M_exp := Real.exp_pos _
    obtain ⟨B, hB_pos, hB⟩ :=
      exists_pow_le_mul_pow_factorial_rpow (abs_nonneg r) (half_pos hμ) hs.le
    refine ⟨M_exp * C₀ * B, by positivity, fun t ht n ↦ ?_⟩
    rw [(Filter.eventuallyEq_of_mem (isOpen_Ioi.mem_nhds (hKsub ht)) heq_on).iteratedDeriv_eq n,
      iteratedDeriv_exp_neg_mul_smul isOpen_Ioi hsmooth r n (hKsub ht)]
    calc ‖∑ k ∈ Finset.range (n + 1),
            ((n.choose k : ℝ) * (-r) ^ k * Real.exp (-(r * t))) •
              iteratedDeriv (n - k) S.realOperator t‖
        ≤ ∑ k ∈ Finset.range (n + 1),
            ‖((n.choose k : ℝ) * (-r) ^ k * Real.exp (-(r * t))) •
              iteratedDeriv (n - k) S.realOperator t‖ := norm_sum_le _ _
      _ ≤ ∑ k ∈ Finset.range (n + 1),
            (M_exp * C₀ * B) * ((n.choose k : ℝ) * (μ / 2) ^ k * (μ / 2) ^ (n - k)) *
              (n.factorial : ℝ) ^ s := by
          refine Finset.sum_le_sum fun k hk ↦ ?_
          have hk_le : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
          rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _),
            abs_pow, abs_neg, abs_of_pos (Real.exp_pos _)]
          have hfac :
              (k.factorial : ℝ) ^ s * ((n - k).factorial : ℝ) ^ s ≤ (n.factorial : ℝ) ^ s := by
            rw [← Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
            have hnat : k.factorial * (n - k).factorial ≤ n.factorial :=
              (Nat.le_mul_of_pos_left _ (Nat.choose_pos hk_le)).trans_eq
                (by rw [← mul_assoc]; exact Nat.choose_mul_factorial_mul_factorial hk_le)
            exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast hnat) (by linarith)
          have h1 : Real.exp (-(r * t)) ≤ M_exp := ht_max ht
          have h2 := hB k; have h3 := hC₀ t ht (n - k)
          calc (n.choose k : ℝ) * |r| ^ k * Real.exp (-(r * t)) *
                  ‖iteratedDeriv (n - k) S.realOperator t‖
              ≤ (n.choose k : ℝ) * (B * (μ / 2) ^ k * (k.factorial : ℝ) ^ s) * M_exp *
                  (C₀ * (μ / 2) ^ (n - k) * ((n - k).factorial : ℝ) ^ s) := by gcongr
            _ = (M_exp * C₀ * B) * ((n.choose k : ℝ) * (μ / 2) ^ k * (μ / 2) ^ (n - k)) *
                  ((k.factorial : ℝ) ^ s * ((n - k).factorial : ℝ) ^ s) := by ring
            _ ≤ (M_exp * C₀ * B) * ((n.choose k : ℝ) * (μ / 2) ^ k * (μ / 2) ^ (n - k)) *
                  (n.factorial : ℝ) ^ s := mul_le_mul_of_nonneg_left hfac (by positivity)
      _ = M_exp * C₀ * B * μ ^ n * (n.factorial : ℝ) ^ s := by
          simp_rw [mul_assoc ((M_exp * C₀ * B) : ℝ), ← Finset.mul_sum, ← Finset.sum_mul]
          have h1 := add_pow (μ / 2) (μ / 2) n; rw [add_halves] at h1
          rw [show (∑ k ∈ Finset.range (n + 1),
              (n.choose k : ℝ) * (μ / 2) ^ k * (μ / 2) ^ (n - k)) = μ ^ n by
            rw [h1]; exact Finset.sum_congr rfl fun _ _ ↦ by ring, mul_assoc]

/-- Exponential shifting preserves `IsGevreySemigroup s` for every real shift `r : ℝ`. -/
theorem IsGevreySemigroup.expShift {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {S : TauCeti.Semigroups.StronglyContinuousSemigroup X} {s : ℝ}
    (h : S.IsGevreySemigroup s) (r : ℝ) : (S.expShift r).IsGevreySemigroup s :=
  IsGevreySemigroupAfter.expShift h r

private lemma contDiff_and_iteratedDeriv_exp_smul {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [CompleteSpace X] (A : X →L[ℝ] X) :
    ContDiff ℝ ∞ (fun t : ℝ ↦ NormedSpace.exp (t • A)) ∧
      ∀ (n : ℕ) (t : ℝ), iteratedDeriv n (fun u : ℝ ↦ NormedSpace.exp (u • A)) t =
        NormedSpace.exp (t • A) * A ^ n := by
  have hdp : ∀ (k : ℕ) (t : ℝ), HasDerivAt (fun u : ℝ ↦ NormedSpace.exp (u • A) * A ^ k)
      (NormedSpace.exp (t • A) * A ^ (k + 1)) t := fun k t ↦
    ((hasDerivAt_exp_smul_const A t).mul_const (A ^ k)).congr_deriv (by rw [mul_assoc, pow_succ'])
  have hcd : ∀ (m k : ℕ), ContDiff ℝ (m : WithTop ℕ∞)
      (fun t : ℝ ↦ NormedSpace.exp (t • A) * A ^ k) := fun m ↦ by
    induction m with
    | zero => intro k; rw [Nat.cast_zero, contDiff_zero]
              exact (differentiable_exp_smul_const ℝ A).continuous.mul continuous_const
    | succ m ihm =>
      intro k; rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_deriv]
      refine ⟨fun t ↦ (hdp k t).differentiableAt, by simp, ?_⟩
      simpa only [show deriv (fun t : ℝ ↦ NormedSpace.exp (t • A) * A ^ k) =
        fun t ↦ NormedSpace.exp (t • A) * A ^ (k + 1) from funext fun t ↦ (hdp k t).deriv] using
        ihm (k + 1)
  refine ⟨contDiff_infty.mpr fun m ↦ by simpa using hcd m 0, fun n ↦ ?_⟩
  induction n with
  | zero => intro t; simp
  | succ n ih => intro t; rw [iteratedDeriv_succ, funext ih]; exact (hdp n t).deriv

/-- Every uniformly continuous semigroup `ofBounded A` generated by a bounded operator
`A : X →L[ℝ] X` on a real Banach space `X` is of Gevrey class `s` for every `1 < s`. -/
theorem isGevreySemigroup_ofBounded {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] (A : X →L[ℝ] X) {s : ℝ} (hs : 1 < s) :
    (ofBounded A).IsGevreySemigroup s := by
  rw [isGevreySemigroup_iff, isGevreySemigroupAfter_iff]
  obtain ⟨hcd, hiter⟩ := contDiff_and_iteratedDeriv_exp_smul A
  have heq_on : Set.EqOn (ofBounded A).realOperator (fun t : ℝ ↦ NormedSpace.exp (t • A))
      (Set.Ioi 0) := fun t ht ↦ ofBounded_realOperator_of_nonneg A (Set.mem_Ioi.mp ht).le
  refine ⟨le_rfl, hs, hcd.contDiffOn.congr heq_on, fun K hK hKsub μ hμ ↦ ?_⟩
  rcases K.eq_empty_or_nonempty with rfl | hK_ne
  · exact ⟨1, zero_lt_one, fun _ ht _ ↦ False.elim (Set.notMem_empty _ ht)⟩
  · obtain ⟨B, hB_pos, hB⟩ := exists_pow_le_mul_pow_factorial_rpow (norm_nonneg A) hμ hs.le
    let C₁ : ℝ := max 1 ‖(1 : X →L[ℝ] X)‖
    obtain ⟨t_max, -, ht_max⟩ := hK.exists_isMaxOn hK_ne
      ((differentiable_exp_smul_const ℝ A).continuous.norm.continuousOn)
    let M_K : ℝ := ‖NormedSpace.exp (t_max • A)‖ + 1
    have hMK_pos : 0 < M_K := by dsimp only [M_K]; positivity
    have hC₁_pos : 0 < C₁ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    refine ⟨M_K * C₁ * B, by positivity, fun t ht n ↦ ?_⟩
    rw [(Filter.eventuallyEq_of_mem (isOpen_Ioi.mem_nhds (hKsub ht)) heq_on).iteratedDeriv_eq n,
      hiter n t]
    have hexp_le : ‖NormedSpace.exp (t • A)‖ ≤ M_K := by
      have h1 : ‖NormedSpace.exp (t • A)‖ ≤ ‖NormedSpace.exp (t_max • A)‖ := ht_max ht
      dsimp only [M_K]; linarith
    have hpow_le : ‖A ^ n‖ ≤ C₁ * ‖A‖ ^ n := by
      rcases eq_or_ne n 0 with rfl | hn
      · simp [C₁]
      · exact (norm_pow_le' A (Nat.pos_of_ne_zero hn)).trans
          ((one_mul _).symm.trans_le
            (mul_le_mul_of_nonneg_right (le_max_left 1 _) (by positivity)))
    have hBn := hB n
    have hstep : M_K * (C₁ * ‖A‖ ^ n) ≤ M_K * (C₁ * (B * μ ^ n * (n.factorial : ℝ) ^ s)) := by
      gcongr
    exact ((norm_mul_le _ _).trans (mul_le_mul hexp_le hpow_le (norm_nonneg _) hMK_pos.le)).trans
      (hstep.trans_eq (by ring))

end GevreyDefsAndCalculus

section OperatorNormSmoothnessEngine

open scoped ContDiff

private lemma clm_norm_pow_le {𝕜 X : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] (A : X →L[𝕜] X) (n : ℕ) : ‖A ^ n‖ ≤ ‖A‖ ^ n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simpa only [_root_.pow_zero, ContinuousLinearMap.one_def] using
      (ContinuousLinearMap.norm_id_le (𝕜 := 𝕜) (E := X))
  · exact norm_pow_le' A (Nat.pos_of_ne_zero hn)

/-- Operator-norm smoothness and iterated-derivative composition bootstrap for a uniformly bounded
strongly continuous semigroup `S` on a real Banach space `X`: if `S(t)` maps `X` into `S.domain`
for every `t > 0` and `S.generator (S(t) x) = B₁ t x` for a family of bounded linear operators
`B₁ t : X →L[ℝ] X`, then `S.realOperator` is $C^\infty$ in operator norm on `(0, ∞)` with first
derivative `B₁ t` and satisfies the derivative semigroup law
`iteratedDeriv (a + b) S.realOperator (u + v) =
  (iteratedDeriv a S.realOperator u).comp (iteratedDeriv b S.realOperator v)`
for all `u > 0`, `v > 0`, and `a, b : ℕ`. -/
theorem contDiffOn_and_iteratedDeriv_comp_of_generatorOp
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    {S : StronglyContinuousSemigroup X} {M : ℝ} (hb : S.HasGrowthBound 0 M) (B₁ : ℝ → X →L[ℝ] X)
    (hdom : ∀ {t : ℝ}, 0 < t → ∀ x : X, S.realOperator t x ∈ S.domain)
    (hB₁ : ∀ {t : ℝ} (ht : 0 < t) (x : X),
      S.generator ⟨S.realOperator t x, by rw [S.generator_domain]; exact hdom ht x⟩ = B₁ t x) :
    ContDiffOn ℝ ∞ S.realOperator (Set.Ioi 0) ∧
      (∀ {t : ℝ}, 0 < t → HasDerivAt S.realOperator (B₁ t) t) ∧
      (∀ (a b : ℕ) {u v : ℝ}, 0 < u → 0 < v →
        iteratedDeriv (a + b) S.realOperator (u + v) =
          (iteratedDeriv a S.realOperator u).comp (iteratedDeriv b S.realOperator v)) := by
  have hM_nn : 0 ≤ M := le_trans zero_le_one hb.one_le
  have hadd_op : ∀ {u v : ℝ}, 0 ≤ u → 0 ≤ v → ∀ x : X,
      S.realOperator (u + v) x = S.realOperator u (S.realOperator v x) := fun hu hv x ↦ by
    rw [S.realOperator_def, S.realOperator_def, S.realOperator_def, Real.toNNReal_add hu hv,
      S.map_add_apply]
  have hB₁_comp : ∀ {u v : ℝ}, 0 ≤ u → 0 < v → B₁ (u + v) = (S.realOperator u).comp (B₁ v) := by
    intro u v hu hv; ext x
    rw [ContinuousLinearMap.comp_apply, ← hB₁ hv x,
      ← S.realOperator_generator_map (s := u) ⟨S.realOperator v x, hdom hv x⟩,
      ← hB₁ (by linarith : 0 < u + v) x]
    exact congrArg S.generator (Subtype.ext (hadd_op hu hv.le x))
  have hderiv : ∀ {t : ℝ}, 0 < t → HasDerivAt S.realOperator (B₁ t) t := fun {t} ht ↦ by
    let δ : ℝ := t / 3; have hδ : 0 < δ := by dsimp only [δ]; positivity
    let t₁ : ℝ := t - 2 * δ; have ht₁ : 0 < t₁ := by dsimp only [t₁, δ]; linarith
    have hB₁_t : B₁ t = (S.realOperator (t - δ)).comp (B₁ δ) := by
      have := hB₁_comp (u := t - δ) (by dsimp only [δ]; linarith) hδ; rwa [sub_add_cancel] at this
    rw [hasDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]; intro ε hε
    let K : ℝ := M * ‖B₁ δ‖ ^ 2 + 1; have hK_pos : 0 < K := by dsimp only [K]; positivity
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (lt_min (half_pos ht₁) (div_pos hε hK_pos))]
      with h hh
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hh
    have hh_t₁ : |h| < t₁ / 2 := hh.trans_le (min_le_left _ _)
    have hh_ε : |h| ≤ ε / K := hh.le.trans (min_le_right _ _)
    have hrem : ‖S.realOperator (t + h) - S.realOperator t - h • B₁ t‖ ≤
        |h| ^ 2 * (M * ‖B₁ δ‖ ^ 2) := by
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_
      let y : X := B₁ δ x; let z : X := S.realOperator (2 * δ) x
      have hz_dom : z ∈ S.domain := hdom (by positivity) x
      have hy_dom : S.realOperator δ y ∈ S.domain := hdom hδ y
      have hAz : S.generator ⟨z, by rw [S.generator_domain]; exact hz_dom⟩ =
          S.realOperator δ y := by
        rw [hB₁ (by positivity) x, show (2 : ℝ) * δ = δ + δ by ring, hB₁_comp hδ.le hδ,
          ContinuousLinearMap.comp_apply]
      have hφ_d : ∀ {u : ℝ}, 0 < u → HasDerivAt (fun w : ℝ ↦ S.realOperator w z)
          (S.realOperator u (S.realOperator δ y)) u := fun hu ↦ by
        have hd := (S.realOperator_hasDerivWithinAt_Ici ⟨z, hz_dom⟩ hu.le).hasDerivAt
          (Ici_mem_nhds hu)
        rwa [S.realOperator_generator_map ⟨z, hz_dom⟩, hAz] at hd
      have hψ_d : ∀ {u : ℝ}, 0 < u →
          HasDerivAt (fun w : ℝ ↦ S.realOperator w (S.realOperator δ y))
            (S.realOperator u (B₁ δ y)) u := fun hu ↦ by
        have hd := (S.realOperator_hasDerivWithinAt_Ici ⟨S.realOperator δ y, hy_dom⟩
          hu.le).hasDerivAt (Ici_mem_nhds hu)
        rwa [S.realOperator_generator_map ⟨S.realOperator δ y, hy_dom⟩, hB₁ hδ y] at hd
      have h_id : (S.realOperator (t + h) - S.realOperator t - h • B₁ t) x =
          S.realOperator (t₁ + h) z - S.realOperator t₁ z -
            h • S.realOperator t₁ (S.realOperator δ y) := by
        simp only [sub_apply, smul_apply]
        rw [show S.realOperator (t + h) x = S.realOperator ((t₁ + h) + 2 * δ) x by
            congr 2; dsimp [t₁]; ring,
          hadd_op (by linarith [(abs_lt.mp hh_t₁).1]) (by positivity) x,
          show S.realOperator t x = S.realOperator (t₁ + 2 * δ) x by congr 2; dsimp [t₁]; ring,
          hadd_op ht₁.le (by positivity) x, hB₁_t, ContinuousLinearMap.comp_apply,
          show S.realOperator (t - δ) y = S.realOperator (t₁ + δ) y by congr 2; dsimp [t₁]; ring,
          hadd_op ht₁.le hδ.le y]
      have hu_pos : ∀ u ∈ uIcc t₁ (t₁ + h), 0 < u := fun u hu ↦ by
        rcases le_or_gt 0 h with hh0 | hh0
        · rw [uIcc_of_le (by linarith)] at hu; linarith [hu.1]
        · rw [uIcc_of_ge (by linarith)] at hu; linarith [hu.1, (abs_lt.mp hh_t₁).1]
      have hint1 : IntervalIntegrable
          (fun u : ℝ ↦ S.realOperator u (S.realOperator δ y)) volume t₁ (t₁ + h) :=
        ((S.realOperator_continuousOn_Ici _).mono fun u hu ↦ (hu_pos u hu).le).intervalIntegrable
      rw [h_id,
        (intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun u hu ↦ hφ_d (hu_pos u hu)) hint1).symm,
        show h • S.realOperator t₁ (S.realOperator δ y) =
          ∫ _ in t₁..(t₁ + h), S.realOperator t₁ (S.realOperator δ y) by
          rw [intervalIntegral.integral_const, add_sub_cancel_left],
        ← intervalIntegral.integral_sub hint1 intervalIntegrable_const]
      have hB2 : ‖B₁ δ y‖ ≤ ‖B₁ δ‖ ^ 2 * ‖x‖ :=
        (((B₁ δ).le_opNorm _).trans
          (mul_le_mul_of_nonneg_left ((B₁ δ).le_opNorm x) (norm_nonneg _))).trans_eq (by ring)
      have hpt : ∀ u ∈ uIoc t₁ (t₁ + h),
          ‖S.realOperator u (S.realOperator δ y) - S.realOperator t₁ (S.realOperator δ y)‖ ≤
            |h| * (M * ‖B₁ δ‖ ^ 2 * ‖x‖) := fun u hu ↦ by
        have hu_cc := uIoc_subset_uIcc hu
        have hv_pos : ∀ v ∈ uIcc t₁ u, 0 < v :=
          fun v hv ↦ hu_pos v (uIcc_subset_uIcc_left hu_cc hv)
        have hv_bd : ∀ v ∈ uIoc t₁ u, ‖S.realOperator v (B₁ δ y)‖ ≤ M * ‖B₁ δ‖ ^ 2 * ‖x‖ :=
          fun v hv ↦ (((S.realOperator v).le_opNorm _).trans (mul_le_mul
            (by simpa [zero_mul] using hb.bound v (hv_pos v (uIoc_subset_uIcc hv)).le) hB2
            (norm_nonneg _) hM_nn)).trans_eq (by ring)
        have hut₁ : |u - t₁| ≤ |h| := by
          rcases le_or_gt 0 h with hh0 | hh0
          · rw [uIcc_of_le (by linarith)] at hu_cc
            rw [abs_of_nonneg (by linarith [hu_cc.1]), abs_of_nonneg hh0]; linarith [hu_cc.2]
          · rw [uIcc_of_ge (by linarith)] at hu_cc
            rw [abs_of_nonpos (by linarith [hu_cc.2]), abs_of_neg hh0]; linarith [hu_cc.1]
        rw [(intervalIntegral.integral_eq_sub_of_hasDerivAt (fun v hv ↦ hψ_d (hv_pos v hv))
          (((S.realOperator_continuousOn_Ici _).mono
            fun v hv ↦ (hv_pos v hv).le).intervalIntegrable)).symm]
        exact (intervalIntegral.norm_integral_le_of_norm_le_const hv_bd).trans
          ((mul_le_mul_of_nonneg_left hut₁ (by positivity)).trans_eq (by ring))
      have hout := intervalIntegral.norm_integral_le_of_norm_le_const hpt
      rw [add_sub_cancel_left] at hout; linarith
    rw [Real.norm_eq_abs]
    exact hrem.trans ((show |h| ^ 2 * (M * ‖B₁ δ‖ ^ 2) ≤ |h| * (|h| * K) by
        dsimp only [K]; nlinarith [sq_nonneg |h|]).trans
      ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hh_ε hK_pos.le)
        (abs_nonneg h)).trans_eq (by field_simp [hK_pos.ne'])))
  let postCompCLM : (X →L[ℝ] X) → (X →L[ℝ] X) →L[ℝ] (X →L[ℝ] X) := fun R ↦
    LinearMap.mkContinuous
      { toFun := fun L ↦ L.comp R, map_add' := fun L₁ L₂ ↦ ContinuousLinearMap.add_comp L₁ L₂ R,
        map_smul' := fun c L ↦ ContinuousLinearMap.smul_comp c L R }
      ‖R‖ fun L ↦ (ContinuousLinearMap.opNorm_comp_le L R).trans_eq (mul_comm _ _)
  have hsmooth : ContDiffOn ℝ ∞ S.realOperator (Set.Ioi 0) := by
    refine contDiffOn_infty.mpr fun k ↦ ?_; induction k with
    | zero => rw [Nat.cast_zero, contDiffOn_zero]
              exact fun t ht ↦ (hderiv ht).continuousAt.continuousWithinAt
    | succ k ih =>
      intro t₀ ht₀; let δ : ℝ := t₀ / 2; have hδ : 0 < δ := half_pos ht₀
      have hcd : ContDiffOn ℝ ((k + 1 : ℕ) : WithTop ℕ∞) S.realOperator (Set.Ioi δ) := by
        rw [Nat.cast_add, Nat.cast_one, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
        refine ⟨fun t ht ↦ (hderiv (hδ.trans ht)).differentiableAt.differentiableWithinAt,
          by simp, ((postCompCLM (B₁ δ)).contDiff.comp_contDiffOn (ih.comp
            (contDiff_id.sub contDiff_const).contDiffOn
              fun t ht ↦ Set.mem_Ioi.mpr (sub_pos.mpr ht))).congr fun t ht ↦ ?_⟩
        rw [(hderiv (hδ.trans ht)).deriv]; have h1 := hB₁_comp (sub_pos.mpr ht).le hδ
        rwa [sub_add_cancel] at h1
      exact (hcd.contDiffAt (isOpen_Ioi.mem_nhds (half_lt_self ht₀))).contDiffWithinAt
  have hiter_diff : ∀ (a : ℕ) {u : ℝ}, 0 < u →
      DifferentiableAt ℝ (iteratedDeriv a S.realOperator) u := fun a {u} hu ↦ by
    have hdiffOn := hsmooth.differentiableOn_iteratedDerivWithin
      (WithTop.coe_lt_coe.mpr (WithTop.coe_lt_top a)) isOpen_Ioi.uniqueDiffOn
    have hev : iteratedDerivWithin a S.realOperator (Set.Ioi 0) =ᶠ[𝓝 u]
        iteratedDeriv a S.realOperator := by
      filter_upwards [isOpen_Ioi.mem_nhds hu] with w hw
      exact iteratedDerivWithin_of_isOpen isOpen_Ioi hw
    exact ((hdiffOn u hu).differentiableAt
      (isOpen_Ioi.mem_nhds hu)).congr_of_eventuallyEq hev.symm
  have hiter_post : ∀ (a : ℕ) (R : X →L[ℝ] X) {u : ℝ}, 0 < u →
      iteratedDeriv a (fun w : ℝ ↦ (S.realOperator w).comp R) u =
        (iteratedDeriv a S.realOperator u).comp R := fun a R ↦ by
    induction a with
    | zero => intro _ _; rfl
    | succ a iha =>
      intro u hu; rw [iteratedDeriv_succ, iteratedDeriv_succ]
      have hev : iteratedDeriv a (fun w : ℝ ↦ (S.realOperator w).comp R) =ᶠ[𝓝 u]
          fun w : ℝ ↦ postCompCLM R (iteratedDeriv a S.realOperator w) := by
        filter_upwards [isOpen_Ioi.mem_nhds hu] with w hw; exact iha hw
      rw [hev.deriv_eq]
      exact ((postCompCLM R).hasFDerivAt.comp_hasDerivAt u (hiter_diff a hu).hasDerivAt).deriv
  have hiter_shift : ∀ (a : ℕ) {u v : ℝ}, 0 < u → 0 ≤ v →
      iteratedDeriv a S.realOperator (u + v) =
        (iteratedDeriv a S.realOperator u).comp (S.realOperator v) := fun a {u v} hu hv ↦ by
    have hev : (fun w : ℝ ↦ S.realOperator (w + v)) =ᶠ[𝓝 u]
        fun w : ℝ ↦ (S.realOperator w).comp (S.realOperator v) := by
      filter_upwards [isOpen_Ioi.mem_nhds hu] with w hw
      ext x; exact hadd_op (Set.mem_Ioi.mp hw).le hv x
    rw [← congrFun (iteratedDeriv_comp_add_const a S.realOperator v) u, hev.iteratedDeriv_eq a,
      hiter_post a (S.realOperator v) hu]
  have hstep_B₁ : ∀ (a : ℕ) {u δ : ℝ}, 0 < u → 0 < δ →
      iteratedDeriv (a + 1) S.realOperator (u + δ) =
        (iteratedDeriv a S.realOperator u).comp (B₁ δ) := fun a {u δ} hu hδ ↦ by
    rw [iteratedDeriv_succ']
    have hev : deriv S.realOperator =ᶠ[𝓝 (u + δ)]
        fun w : ℝ ↦ (S.realOperator (w - δ)).comp (B₁ δ) := by
      filter_upwards [isOpen_Ioi.mem_nhds (show δ < u + δ by linarith)] with w hw
      rw [(hderiv (hδ.trans hw)).deriv]; have hc := hB₁_comp (sub_pos.mpr hw).le hδ
      rwa [sub_add_cancel] at hc
    rw [hev.iteratedDeriv_eq a]
    have htr := congrFun
      (iteratedDeriv_comp_sub_const a (fun z : ℝ ↦ (S.realOperator z).comp (B₁ δ)) δ) (u + δ)
    rw [add_sub_cancel_right] at htr; rw [htr, hiter_post a (B₁ δ) hu]
  refine ⟨hsmooth, hderiv, fun a b ↦ ?_⟩
  induction b generalizing a with
  | zero => intro u v hu hv; simpa [Nat.add_zero] using hiter_shift a hu hv.le
  | succ b ihb =>
    intro u v hu hv; have hv2 : 0 < v / 2 := half_pos hv
    rw [show a + (b + 1) = (a + 1) + b by omega, show u + v = (u + v / 2) + v / 2 by ring,
      ihb (a + 1) (by positivity) hv2, hstep_B₁ a hu hv2, ContinuousLinearMap.comp_assoc]
    congr 1; have hrhs := ihb 1 hv2 hv2
    rw [show 1 + b = b + 1 by omega, add_halves, iteratedDeriv_one, (hderiv hv2).deriv] at hrhs
    exact hrhs.symm

/-- Gevrey bootstrap from short-time power bounds on `S'` and `S^{(q)}`: if a uniformly bounded
strongly continuous semigroup `S` on a real Banach space `X` maps `X` into `S.domain` for `t > 0`
with bounded operator `B₁ t = A S(t)` satisfying `‖B₁ t‖ ≤ D₁ * t ^ (-k₁)` and its `q`-th operator
derivative (`1 ≤ q ≤ k`) satisfies `‖iteratedDeriv q S.realOperator t‖ ≤ Dq * t ^ (-k)` for all
`t > 0`, then `S` is of Gevrey class `s` for every `s > k / q`. -/
theorem isGevreySemigroup_of_iteratedDeriv_pow_bound
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    {S : StronglyContinuousSemigroup X} {M D₁ Dq s : ℝ} {q k k₁ : ℕ}
    (hb : S.HasGrowthBound 0 M) (hD₁ : 0 < D₁) (hDq : 0 < Dq)
    (hq : 1 ≤ q) (hqk : q ≤ k) (hp_lt : (k : ℝ) / (q : ℝ) < s) (B₁ : ℝ → X →L[ℝ] X)
    (hdom : ∀ {t : ℝ}, 0 < t → ∀ x : X, S.realOperator t x ∈ S.domain)
    (hB₁ : ∀ {t : ℝ} (ht : 0 < t) (x : X),
      S.generator ⟨S.realOperator t x, by rw [S.generator_domain]; exact hdom ht x⟩ = B₁ t x)
    (hB₁_bound : ∀ {t : ℝ}, 0 < t → ‖B₁ t‖ ≤ D₁ * t ^ (-(k₁ : ℝ)))
    (hq_bound : ∀ {t : ℝ}, 0 < t → ‖iteratedDeriv q S.realOperator t‖ ≤ Dq * t ^ (-(k : ℝ))) :
    S.IsGevreySemigroup s := by
  obtain ⟨hsmooth, hderiv, hcomp⟩ :=
    contDiffOn_and_iteratedDeriv_comp_of_generatorOp hb B₁ hdom hB₁
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero (by omega))
  set p : ℝ := (k : ℝ) / (q : ℝ)
  have hp1 : 1 ≤ p := (one_le_div hq_pos).mpr (by exact_mod_cast hqk)
  have hM_pos : 0 < M := zero_lt_one.trans_le hb.one_le
  have hiter_r : ∀ (r : ℕ) {h : ℝ}, 0 < h →
      ‖iteratedDeriv r S.realOperator ((r + 1 : ℕ) * h)‖ ≤
        M * D₁ ^ r * h ^ (-((r * k₁ : ℕ) : ℝ)) := fun r {h} hh0 ↦ by
    have hdec : ∀ j : ℕ, iteratedDeriv j S.realOperator ((j + 1 : ℕ) * h) =
        (S.realOperator h).comp (B₁ h ^ j) := by
      intro j; induction j with
      | zero => simp [ContinuousLinearMap.one_def]
      | succ j ihj =>
        have h1 := hcomp j 1 (u := (j + 1 : ℕ) * h) (v := h) (by positivity) hh0
        rw [show ((j + 1 : ℕ) : ℝ) * h + h = ((j + 1 + 1 : ℕ) : ℝ) * h by push_cast; ring, ihj,
          iteratedDeriv_one, (hderiv hh0).deriv, ContinuousLinearMap.comp_assoc,
          ← ContinuousLinearMap.mul_def (B₁ h ^ j) (B₁ h), ← pow_succ] at h1; exact h1
    rw [hdec r]
    have hpow : ‖B₁ h ^ r‖ ≤ D₁ ^ r * h ^ (-((r * k₁ : ℕ) : ℝ)) :=
      ((clm_norm_pow_le _ _).trans (pow_le_pow_left₀ (norm_nonneg _) (hB₁_bound hh0) r)).trans_eq
        (by rw [mul_pow, ← Real.rpow_natCast (h ^ (-(k₁ : ℝ))) r, ← Real.rpow_mul hh0.le]
            congr 2; push_cast; ring)
    exact ((ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul (by simpa [zero_mul] using hb.bound h hh0.le) hpow (norm_nonneg _)
        hM_pos.le)).trans_eq (by ring)
  have hiter_mq : ∀ (r m : ℕ) {u h : ℝ}, 0 < u → 0 < h →
      iteratedDeriv (r + m * q) S.realOperator (u + (m : ℝ) * h) =
        (iteratedDeriv r S.realOperator u).comp (iteratedDeriv q S.realOperator h ^ m) := by
    intro r m; induction m with
    | zero => intro _ _ _ _; simp [ContinuousLinearMap.one_def]
    | succ m ihm =>
      intro u h hu hh
      have h1 := hcomp (r + m * q) q (u := u + (m : ℝ) * h) (v := h) (by positivity) hh
      rw [show r + m * q + q = r + (m + 1) * q by ring,
        show u + (m : ℝ) * h + h = u + ((m + 1 : ℕ) : ℝ) * h by push_cast; ring, ihm hu hh,
        ContinuousLinearMap.comp_assoc,
        ← ContinuousLinearMap.mul_def (iteratedDeriv q S.realOperator h ^ m), ← pow_succ] at h1
      exact h1
  rw [isGevreySemigroup_iff, isGevreySemigroupAfter_iff]
  refine ⟨le_rfl, lt_of_le_of_lt hp1 hp_lt, hsmooth, fun K hK hKsub μ hμ ↦ ?_⟩
  rcases K.eq_empty_or_nonempty with rfl | hK_ne
  · exact ⟨1, zero_lt_one, fun _ ht _ ↦ False.elim (Set.notMem_empty _ ht)⟩
  · obtain ⟨t_min, ht_min_mem, ht_min_le⟩ := hK.exists_isMinOn hK_ne continuousOn_id
    have ht_min_pos : 0 < t_min := hKsub ht_min_mem
    let E₀ : ℝ := max 1 D₁; let U₀ : ℝ := max 1 (t_min⁻¹)
    let α : ℝ := max 1 (Dq * t_min ^ (-(k : ℝ)))
    let R_pre : ℝ := M * E₀ ^ q * U₀ ^ (q * k₁) * ((q : ℝ) + 1) ^ (q * k₁)
    let A_base : ℝ := α * Real.exp (p + (k : ℝ)) * (2 : ℝ) ^ (q * k₁) * (2 : ℝ) ^ k
    let ε : ℝ := s - p; have hε_pos : 0 < ε := sub_pos.mpr hp_lt
    have hE₀_ge1 : 1 ≤ E₀ := le_max_left _ _; have hU₀_ge1 : 1 ≤ U₀ := le_max_left _ _
    have hα_ge1 : 1 ≤ α := le_max_left _ _
    have hAbase_pos : 0 < A_base := by dsimp only [A_base]; positivity
    obtain ⟨B_abs, hBabs_pos, hBabs⟩ := exists_pow_le_mul_pow_factorial_rpow
      (Real.rpow_nonneg hAbase_pos.le (1 / ε)) (Real.rpow_pos_of_pos hμ (1 / ε)) le_rfl
    let C_out : ℝ := R_pre * Real.exp (k : ℝ) * B_abs ^ ε
    refine ⟨C_out, by dsimp only [C_out, R_pre]; positivity, fun t ht n ↦ ?_⟩
    have ht_ge : t_min ≤ t := ht_min_le ht; have ht_pos : 0 < t := ht_min_pos.trans_le ht_ge
    let m : ℕ := n / q; let r : ℕ := n % q; have hr_lt : r < q := Nat.mod_lt n (by omega)
    have hn_eq : r + m * q = n := by
      dsimp only [m, r]; rw [add_comm, mul_comm]; exact Nat.div_add_mod n q
    have hmq_le_n : m * q ≤ n := by linarith [Nat.zero_le r, hn_eq]
    let N_den : ℕ := r + 1 + m
    have hN_ge1 : 1 ≤ N_den := by dsimp only [N_den]; linarith [Nat.zero_le r, Nat.zero_le m]
    have hN_pos : (0 : ℝ) < (N_den : ℝ) := by
      exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hN_ge1
    let h : ℝ := t / (N_den : ℝ); have hh_pos : 0 < h := div_pos ht_pos hN_pos
    have hsplit_n : iteratedDeriv n S.realOperator t =
        (iteratedDeriv r S.realOperator ((r + 1 : ℕ) * h)).comp
          (iteratedDeriv q S.realOperator h ^ m) := by
      rw [← hn_eq, ← (show ((r + 1 : ℕ) : ℝ) * h + (m : ℝ) * h = t by
        dsimp only [h, N_den]
        field_simp [show ((r + 1 + m : ℕ) : ℝ) ≠ 0 by positivity]; push_cast; ring)]
      exact hiter_mq r m (by positivity) hh_pos
    have hN_le : (N_den : ℝ) ≤ ((q : ℝ) + 1) * ((m + 1 : ℕ) : ℝ) := by
      dsimp only [N_den]; have : (r : ℝ) ≤ (q : ℝ) := by exact_mod_cast hr_lt.le
      push_cast; nlinarith
    have hinv_h : h⁻¹ ≤ U₀ * (N_den : ℝ) := by
      dsimp only [h]; rw [inv_div, div_eq_inv_mul]
      exact (mul_le_mul_of_nonneg_right (inv_anti₀ ht_min_pos ht_ge) hN_pos.le).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) hN_pos.le)
    have hr_bound :
        ‖iteratedDeriv r S.realOperator ((r + 1 : ℕ) * h)‖ ≤
          R_pre * ((2 : ℝ) ^ (q * k₁)) ^ m := by
      have hE_pow : D₁ ^ r ≤ E₀ ^ q :=
        (pow_le_pow_left₀ hD₁.le (le_max_right _ _) r).trans (pow_le_pow_right₀ hE₀_ge1 hr_lt.le)
      have h_neg : h ^ (-((r * k₁ : ℕ) : ℝ)) ≤ (U₀ * (N_den : ℝ)) ^ (q * k₁) := by
        rw [Real.rpow_neg hh_pos.le, Real.rpow_natCast, ← inv_pow]
        have hN1 : (1 : ℝ) ≤ (N_den : ℝ) := by exact_mod_cast hN_ge1
        exact (pow_le_pow_left₀ (by positivity) hinv_h _).trans
          (pow_le_pow_right₀ (by nlinarith) (Nat.mul_le_mul_right k₁ hr_lt.le))
      have hm1_le : ((m + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ m := by
        exact_mod_cast (show m + 1 ≤ 2 ^ m by
          clear * -; induction m with | zero => norm_num | succ j ih => rw [pow_succ]; omega)
      calc ‖iteratedDeriv r S.realOperator ((r + 1 : ℕ) * h)‖
          ≤ M * D₁ ^ r * h ^ (-((r * k₁ : ℕ) : ℝ)) := hiter_r r hh_pos
        _ ≤ M * E₀ ^ q * (U₀ * (((q : ℝ) + 1) * ((m + 1 : ℕ) : ℝ))) ^ (q * k₁) := by
            have h_neg' : h ^ (-((r * k₁ : ℕ) : ℝ)) ≤
                (U₀ * (((q : ℝ) + 1) * ((m + 1 : ℕ) : ℝ))) ^ (q * k₁) :=
              h_neg.trans (pow_le_pow_left₀ (by positivity)
                (mul_le_mul_of_nonneg_left hN_le (by positivity)) _)
            exact mul_le_mul (mul_le_mul_of_nonneg_left hE_pow hM_pos.le) h_neg'
              (by positivity) (by positivity)
        _ = R_pre * ((m + 1 : ℕ) : ℝ) ^ (q * k₁) := by
            dsimp only [R_pre]; rw [mul_pow, mul_pow]; ring
        _ ≤ R_pre * ((2 : ℝ) ^ m) ^ (q * k₁) := by gcongr
        _ = R_pre * ((2 : ℝ) ^ (q * k₁)) ^ m := by rw [← pow_mul, mul_comm m, pow_mul]
    have hq_pow_bound : ‖iteratedDeriv q S.realOperator h ^ m‖ ≤
        Real.exp (k : ℝ) * (α * Real.exp (p + (k : ℝ)) * (2 : ℝ) ^ k) ^ m *
          (n.factorial : ℝ) ^ p := by
      have hstep : ‖iteratedDeriv q S.realOperator h‖ ≤ α * (N_den : ℝ) ^ k := by
        have hh_rp : h ^ (-(k : ℝ)) ≤ t_min ^ (-(k : ℝ)) * (N_den : ℝ) ^ k := by
          rw [Real.rpow_neg hh_pos.le, Real.rpow_neg ht_min_pos.le, Real.rpow_natCast,
            Real.rpow_natCast, ← inv_pow, ← inv_pow, ← mul_pow]
          refine pow_le_pow_left₀ (by positivity) ?_ k
          dsimp only [h]; rw [inv_div, div_eq_inv_mul]
          exact mul_le_mul_of_nonneg_right (inv_anti₀ ht_min_pos ht_ge) hN_pos.le
        exact ((hq_bound hh_pos).trans (mul_le_mul_of_nonneg_left hh_rp hDq.le)).trans
          (by rw [← mul_assoc]
              exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
      have hN_pow : ((N_den : ℝ) ^ k) ^ m ≤
          Real.exp (k : ℝ) * (Real.exp (p + (k : ℝ)) * (2 : ℝ) ^ k) ^ m *
            (n.factorial : ℝ) ^ p := by
        rcases eq_or_ne m 0 with hm0 | hm_ne
        · rw [hm0, _root_.pow_zero, _root_.pow_zero, mul_one]
          exact one_mul (1 : ℝ) ▸ mul_le_mul (Real.one_le_exp (by positivity))
            (Real.one_le_rpow (Nat.one_le_cast.mpr (Nat.factorial_pos n)) (by linarith))
            zero_le_one (Real.exp_nonneg _)
        · have hN_le_mq : (N_den : ℝ) ≤ (2 : ℝ) * ((m * q : ℕ) : ℝ) := by
            have := Nat.le_mul_of_pos_left q (Nat.pos_of_ne_zero hm_ne)
            have := Nat.le_mul_of_pos_right m hq
            exact_mod_cast (show N_den ≤ 2 * (m * q) by dsimp only [N_den]; omega)
          have hmq_st :
              ((m * q : ℕ) : ℝ) ^ (m * q) ≤ Real.exp ((m * q : ℕ) : ℝ) * (n.factorial : ℝ) :=
            ((div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos (m * q)))).mp
              (Real.pow_div_factorial_le_exp ((m * q : ℕ) : ℝ) (by positivity) (m * q))).trans
              (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.factorial_le hmq_le_n))
                (Real.exp_nonneg _))
          have hmq_rp : (((m * q : ℕ) : ℝ) ^ k) ^ m ≤
              (Real.exp (k : ℝ)) ^ m * (n.factorial : ℝ) ^ p := by
            rw [show (((m * q : ℕ) : ℝ) ^ k) ^ m = (((m * q : ℕ) : ℝ) ^ (m * q)) ^ p by
                rw [← pow_mul, ← Real.rpow_natCast, ← Real.rpow_natCast ((m * q : ℕ) : ℝ),
                  ← Real.rpow_mul (by positivity)]
                congr 1; dsimp only [p]; push_cast; field_simp [hq_pos.ne'],
              show (Real.exp (k : ℝ)) ^ m = (Real.exp ((m * q : ℕ) : ℝ)) ^ p by
                rw [← Real.exp_nat_mul, ← Real.exp_mul]; congr 1
                dsimp only [p]; push_cast; field_simp [hq_pos.ne'],
              ← Real.mul_rpow (Real.exp_nonneg _) (Nat.cast_nonneg _)]
            exact Real.rpow_le_rpow (by positivity) hmq_st (by positivity)
          have h2_le :
              ((N_den : ℝ) ^ k) ^ m ≤ ((2 : ℝ) ^ k) ^ m * (((m * q : ℕ) : ℝ) ^ k) ^ m := by
            rw [← mul_pow, ← mul_pow]
            exact pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ hN_pos.le hN_le_mq k) m
          have hexp_mon :
              (Real.exp (k : ℝ)) ^ m ≤ Real.exp (k : ℝ) * (Real.exp (p + (k : ℝ))) ^ m :=
            (one_mul _).symm.trans_le (mul_le_mul (Real.one_le_exp (by positivity))
              (pow_le_pow_left₀ (Real.exp_nonneg _) (Real.exp_le_exp.mpr (by linarith)) m)
              (by positivity) (Real.exp_nonneg _))
          calc ((N_den : ℝ) ^ k) ^ m
              ≤ ((2 : ℝ) ^ k) ^ m * ((Real.exp (k : ℝ)) ^ m * (n.factorial : ℝ) ^ p) :=
                h2_le.trans (mul_le_mul_of_nonneg_left hmq_rp (by positivity))
            _ = (Real.exp (k : ℝ)) ^ m * ((2 : ℝ) ^ k) ^ m * (n.factorial : ℝ) ^ p := by ring
            _ ≤ (Real.exp (k : ℝ) * (Real.exp (p + (k : ℝ))) ^ m) * ((2 : ℝ) ^ k) ^ m *
                  (n.factorial : ℝ) ^ p := by gcongr
            _ = Real.exp (k : ℝ) * (Real.exp (p + (k : ℝ)) * (2 : ℝ) ^ k) ^ m *
                  (n.factorial : ℝ) ^ p := by rw [mul_pow]; ring
      have hpow_m : ‖iteratedDeriv q S.realOperator h ^ m‖ ≤ α ^ m * ((N_den : ℝ) ^ k) ^ m := by
        rw [← mul_pow]
        exact (clm_norm_pow_le _ _).trans (pow_le_pow_left₀ (norm_nonneg _) hstep m)
      exact (hpow_m.trans (mul_le_mul_of_nonneg_left hN_pow (by positivity))).trans_eq
        (by rw [mul_pow, mul_pow]; ring)
    have hA_ge1 : 1 ≤ A_base := by
      have h1 : (1 : ℝ) ≤ α * Real.exp (p + (k : ℝ)) :=
        one_mul (1 : ℝ) ▸ mul_le_mul hα_ge1 (Real.one_le_exp (by positivity)) zero_le_one
          (by positivity)
      have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ (q * k₁) * (2 : ℝ) ^ k :=
        one_mul (1 : ℝ) ▸ mul_le_mul (one_le_pow₀ (by norm_num)) (one_le_pow₀ (by norm_num))
          zero_le_one (by positivity)
      dsimp only [A_base]; nlinarith
    have hB_step : A_base ^ m ≤ B_abs ^ ε * μ ^ n * (n.factorial : ℝ) ^ ε := by
      have hrp := Real.rpow_le_rpow (by positivity) (hBabs n) hε_pos.le
      have hpow_id : ∀ {x : ℝ}, 0 < x → ((x ^ (1 / ε)) ^ n) ^ ε = x ^ n := fun {x} hx ↦ by
        rw [← Real.rpow_natCast (x ^ (1 / ε)) n, ← Real.rpow_mul hx.le, ← Real.rpow_mul hx.le,
          div_mul_eq_mul_div, one_mul, div_mul_cancel₀ _ hε_pos.ne', Real.rpow_natCast]
      rw [hpow_id hAbase_pos, Real.mul_rpow (by positivity) (by positivity),
        Real.mul_rpow hBabs_pos.le (by positivity), hpow_id hμ, Real.rpow_one] at hrp
      exact (pow_le_pow_right₀ hA_ge1 (Nat.div_le_self n q)).trans hrp
    rw [hsplit_n]
    calc ‖(iteratedDeriv r S.realOperator ((r + 1 : ℕ) * h)).comp
            (iteratedDeriv q S.realOperator h ^ m)‖
        ≤ R_pre * Real.exp (k : ℝ) * A_base ^ m * (n.factorial : ℝ) ^ p :=
          ((ContinuousLinearMap.opNorm_comp_le _ _).trans
            (mul_le_mul hr_bound hq_pow_bound (norm_nonneg _) (by positivity))).trans_eq
            (by dsimp only [A_base]; rw [mul_pow, mul_pow, mul_pow]; ring)
      _ ≤ R_pre * Real.exp (k : ℝ) * (B_abs ^ ε * μ ^ n * (n.factorial : ℝ) ^ ε) *
            (n.factorial : ℝ) ^ p := by gcongr
      _ = C_out * μ ^ n * (n.factorial : ℝ) ^ s := by
          dsimp only [C_out, ε]
          rw [show R_pre * Real.exp (k : ℝ) * (B_abs ^ (s - p) * μ ^ n *
                (n.factorial : ℝ) ^ (s - p)) * (n.factorial : ℝ) ^ p =
              R_pre * Real.exp (k : ℝ) * B_abs ^ (s - p) * μ ^ n *
                ((n.factorial : ℝ) ^ p * (n.factorial : ℝ) ^ (s - p)) by ring,
            ← Real.rpow_add (Nat.cast_pos.mpr (Nat.factorial_pos n)), add_sub_cancel]

/-- Every bounded analytic $C_0$-semigroup on a complex Banach space is of Gevrey class `s` for
every `s > 1`. -/
theorem IsBoundedAnalyticSemigroup.isGevreySemigroup
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    {S : StronglyContinuousSemigroup X} {hS : S.IsComplexLinear}
    (hba : S.IsBoundedAnalyticSemigroup hS) {s : ℝ} (hs : 1 < s) : S.IsGevreySemigroup s := by
  obtain ⟨M, -, hb⟩ := hba.exists_hasGrowthBound_zero
  obtain ⟨M₁, hM₁_pos, hpara⟩ := hba.exists_parabolicSmoothing
  let B₁ : ℝ → X →L[ℝ] X := fun t ↦
    if ht : 0 < t then (hba.generatorCompRealOperator ht).restrictScalars ℝ else 0
  have hdom : ∀ {t : ℝ}, 0 < t → ∀ x : X, S.realOperator t x ∈ S.domain := fun ht x ↦ by
    have hmem := hba.realOperator_mem_complexDomain ht x
    rwa [S.complexGenerator_domain hS, S.mem_complexDomain_iff hS] at hmem
  have hB₁ : ∀ {t : ℝ} (ht : 0 < t) (x : X),
      S.generator ⟨S.realOperator t x, by rw [S.generator_domain]; exact hdom ht x⟩ = B₁ t x :=
    fun {t} ht x ↦ by
      simp only [B₁, ht, ↓reduceDIte, ContinuousLinearMap.coe_restrictScalars',
        hba.generatorCompRealOperator_apply ht x, S.complexGenerator_apply hS]
  have hB₁_bd : ∀ {t : ℝ}, 0 < t → ‖B₁ t‖ ≤ M₁ * t ^ (-(1 : ℕ) : ℝ) := fun {t} ht ↦ by
    simp only [B₁, ht, ↓reduceDIte, ContinuousLinearMap.norm_restrictScalars, Nat.cast_one,
      Real.rpow_neg_one, ← div_eq_mul_inv]
    exact (le_div_iff₀' ht).mpr (hpara ht)
  obtain ⟨_, hderiv, _⟩ := contDiffOn_and_iteratedDeriv_comp_of_generatorOp hb B₁ hdom hB₁
  exact isGevreySemigroup_of_iteratedDeriv_pow_bound (q := 1) (k := 1) (k₁ := 1) hb hM₁_pos
    hM₁_pos le_rfl le_rfl (by simpa using hs) B₁ hdom hB₁ hB₁_bd
    (fun ht ↦ by rw [iteratedDeriv_one, (hderiv ht).deriv]; exact hB₁_bd ht)

/-- Every analytic $C_0$-semigroup on a complex Banach space is of Gevrey class `s` for every
`s > 1`. -/
theorem IsAnalyticSemigroup.isGevreySemigroup
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    {S : StronglyContinuousSemigroup X} {hS : S.IsComplexLinear}
    (ha : S.IsAnalyticSemigroup hS) {s : ℝ} (hs : 1 < s) : S.IsGevreySemigroup s := by
  obtain ⟨r, hr⟩ := (isAnalyticSemigroup_iff S hS).mp ha
  simpa only [expShift_expShift, add_neg_cancel, expShift_zero] using
    (hr.isGevreySemigroup hs).expShift (-r)

end OperatorNormSmoothnessEngine

section BenchmarkWitnesses

/-- Positive benchmark witness: the bounded analytic contraction semigroup `diagDecaySemigroup` on
`EuclideanSpace ℂ (Fin 2)` is of Gevrey class `s` for every `1 < s`. -/
theorem isGevreySemigroup_diagDecaySemigroup {s : ℝ} (hs : 1 < s) :
    diagDecaySemigroup.IsGevreySemigroup s :=
  isBoundedAnalyticSemigroup_diagDecaySemigroup.isGevreySemigroup hs

/-- Separating finite-dimensional benchmark witness: `unitaryPhaseSemigroup` (`t ↦ e^{i t}` on
`ℂ`) fails to be a bounded analytic semigroup
(`not_isBoundedAnalyticSemigroup_unitaryPhaseSemigroup`), yet is of Gevrey class `s` for every
`1 < s` because its generator on `ℂ` is bounded. -/
theorem isGevreySemigroup_unitaryPhaseSemigroup {s : ℝ} (hs : 1 < s) :
    unitaryPhaseSemigroup.IsGevreySemigroup s := by
  let A₀ : ℂ →L[ℝ] ℂ := (Complex.I • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ
  have hderiv_at_zero : ∀ x : ℂ,
      HasDerivWithinAt (fun t : ℝ ↦ unitaryPhaseSemigroup.realOperator t x)
        (A₀ x) (Set.Ici 0) 0 := fun x ↦ by
    have h1 :
        HasDerivAt (fun t : ℝ ↦ Complex.exp ((t : ℂ) * Complex.I) * x) (Complex.I * x) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).ofReal_comp.mul_const Complex.I).cexp.mul_const x
    refine h1.hasDerivWithinAt.congr
      (fun t ht ↦ by rw [unitaryPhaseSemigroup.realOperator_def, unitaryPhaseSemigroup_apply,
        Real.coe_toNNReal t ht])
      (by rw [unitaryPhaseSemigroup.realOperator_def, Real.toNNReal_zero,
        unitaryPhaseSemigroup_apply, NNReal.coe_zero, Complex.ofReal_zero, zero_mul,
        Complex.exp_zero, one_mul])
  have hdom_top : unitaryPhaseSemigroup.domain = ⊤ := eq_top_iff.mpr fun x _ ↦
    ((unitaryPhaseSemigroup.realOperator_hasDerivWithinAt_zero_iff x (A₀ x)).mp
      (hderiv_at_zero x)).1
  rw [eq_ofBounded_of_generator_eq A₀ <| LinearPMap.ext
    (by rw [unitaryPhaseSemigroup.generator_domain, hdom_top]; rfl)
    fun x _ _ ↦ ((unitaryPhaseSemigroup.realOperator_hasDerivWithinAt_zero_iff x (A₀ x)).mp
      (hderiv_at_zero x)).2]
  exact isGevreySemigroup_ofBounded A₀ hs

private lemma norm_exp_I_nat_mul (n : ℕ) (t : ℝ) :
    ‖Complex.exp (Complex.I * (n : ℂ) * (t : ℂ))‖ = 1 := by
  rw [show Complex.I * (n : ℂ) * (t : ℂ) = (((n : ℝ) * t : ℝ) : ℂ) * Complex.I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

private def hilbertPhaseOp (t : ℝ) : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℂ) 2 :=
  LinearMap.mkContinuous
    { toFun := fun x ↦
        ⟨fun n : ℕ ↦ Complex.exp (Complex.I * (n : ℂ) * (t : ℂ)) * x n, by
          change Memℓp (fun n : ℕ ↦ Complex.exp (Complex.I * (n : ℂ) * (t : ℂ)) * x n) 2
          rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
          refine ((memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).mp
            (lp.memℓp x)).congr fun n ↦ ?_
          simp only [ENNReal.toReal_ofNat, norm_mul, norm_exp_I_nat_mul, one_mul]⟩
      map_add' := fun x y ↦ by ext n; exact mul_add _ (x n) (y n)
      map_smul' := fun c x ↦ by
        ext n; change Complex.exp _ * ((c : ℂ) * x n) = (c : ℂ) * (Complex.exp _ * x n); ring }
    1 fun x ↦ by
      rw [one_mul, lp.norm_eq_tsum_rpow (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal),
        lp.norm_eq_tsum_rpow (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
      refine le_of_eq <|
        congrArg (fun s : ℝ ↦ s ^ (1 / (2 : ℝ≥0∞).toReal)) <| tsum_congr fun n ↦ ?_
      change ‖Complex.exp (Complex.I * (n : ℂ) * (t : ℂ)) * x n‖ ^ (2 : ℝ≥0∞).toReal = _
      rw [norm_mul, norm_exp_I_nat_mul, one_mul]

/-- Negative benchmark witness on the complex Hilbert space `lp (fun _ : ℕ ↦ ℂ) 2`: the unitary
phase-ladder $C_0$-semigroup `(U(t) x)_n = e^{i n t} x_n`. -/
def hilbertPhaseLadderSemigroup : StronglyContinuousSemigroup (lp (fun _ : ℕ ↦ ℂ) 2) where
  toFun t := hilbertPhaseOp (t : ℝ)
  map_zero' := by ext x n; change Complex.exp _ * x n = x n; simp
  map_add' s t := by
    ext x n
    change Complex.exp (Complex.I * (n : ℂ) * (((s + t : ℝ≥0) : ℝ) : ℂ)) * x n =
      Complex.exp (Complex.I * (n : ℂ) * ((s : ℝ) : ℂ)) *
        (Complex.exp (Complex.I * (n : ℂ) * ((t : ℝ) : ℂ)) * x n)
    rw [← mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring
  continuousAt_zero' x := by
    have h0 : hilbertPhaseOp ((0 : ℝ≥0) : ℝ) x = x := by
      ext n; change Complex.exp _ * x n = x n; simp
    rw [ContinuousAt, h0, tendsto_iff_norm_sub_tendsto_zero]
    have hx : Summable (fun n : ℕ ↦ ‖x n‖ ^ (2 : ℝ)) := by
      simpa using (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).mp (lp.memℓp x)
    have hlim : Tendsto (fun t : ℝ≥0 ↦ ∑' n : ℕ,
        ‖Complex.exp (Complex.I * (n : ℂ) * ((t : ℝ) : ℂ)) - 1‖ ^ (2 : ℝ) * ‖x n‖ ^ (2 : ℝ))
        (𝓝 0) (𝓝 0) := by
      simpa only [tsum_zero] using tendsto_tsum_of_dominated_convergence (hx.mul_left 4)
        (f := fun (t : ℝ≥0) (n : ℕ) ↦
          ‖Complex.exp (Complex.I * (n : ℂ) * ((t : ℝ) : ℂ)) - 1‖ ^ (2 : ℝ) * ‖x n‖ ^ (2 : ℝ))
        (g := fun _ : ℕ ↦ (0 : ℝ))
        (fun n ↦ by
          simpa using ((by fun_prop : Continuous fun t : ℝ≥0 ↦
            ‖Complex.exp (Complex.I * (n : ℂ) * ((t : ℝ) : ℂ)) - 1‖ ^ (2 : ℝ) *
              ‖x n‖ ^ (2 : ℝ)).continuousAt (x := (0 : ℝ≥0))).tendsto)
        (Filter.Eventually.of_forall fun t n ↦ by
          rw [Real.norm_of_nonneg (by positivity)]
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          have h2 : ‖Complex.exp (Complex.I * (n : ℂ) * ((t : ℝ) : ℂ)) - 1‖ ≤ 2 := by
            calc ‖Complex.exp (Complex.I * (n : ℂ) * ((t : ℝ) : ℂ)) - 1‖
                ≤ ‖Complex.exp (Complex.I * (n : ℂ) * ((t : ℝ) : ℂ))‖ + ‖(1 : ℂ)‖ :=
                  norm_sub_le _ _
              _ = 2 := by rw [norm_exp_I_nat_mul, norm_one]; norm_num
          simpa only [Real.rpow_two] using
            (show ‖Complex.exp (Complex.I * (n : ℂ) * ((t : ℝ) : ℂ)) - 1‖ ^ 2 ≤ 4 by
              nlinarith [norm_nonneg (Complex.exp (Complex.I * (n : ℂ) * ((t : ℝ) : ℂ)) - 1)]))
    have hnorm_eq : ∀ t : ℝ≥0, ‖hilbertPhaseOp (t : ℝ) x - x‖ = (∑' n : ℕ,
        ‖Complex.exp (Complex.I * (n : ℂ) * ((t : ℝ) : ℂ)) - 1‖ ^ (2 : ℝ) * ‖x n‖ ^ (2 : ℝ)) ^
          (1 / 2 : ℝ) := fun t ↦ by
      rw [lp.norm_eq_tsum_rpow (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
      simp only [ENNReal.toReal_ofNat]; congr 1; refine tsum_congr fun n ↦ ?_
      change ‖Complex.exp (Complex.I * (n : ℂ) * ((t : ℝ) : ℂ)) * x n - x n‖ ^ (2 : ℝ) = _
      rw [← sub_one_mul, norm_mul, Real.mul_rpow (norm_nonneg _) (norm_nonneg _)]
    simp_rw [hnorm_eq]
    simpa only [Function.comp_def, Real.zero_rpow (by norm_num : (1 / 2 : ℝ) ≠ 0)] using
      (Real.continuousAt_rpow_const 0 (1 / 2 : ℝ) (Or.inr (by positivity))).tendsto.comp hlim

/-- Coordinate evaluation of `hilbertPhaseLadderSemigroup`. -/
@[simp, grind =]
theorem hilbertPhaseLadderSemigroup_apply (t : ℝ≥0) (x : lp (fun _ : ℕ ↦ ℂ) 2) (n : ℕ) :
    hilbertPhaseLadderSemigroup t x n =
      Complex.exp (Complex.I * (n : ℂ) * ((t : ℝ) : ℂ)) * x n := by
  rw [hilbertPhaseLadderSemigroup]; rfl

/-- The unitary phase-ladder semigroup `hilbertPhaseLadderSemigroup` on `ℓ²(ℕ; ℂ)` is not of
Gevrey class `s` for any `s : ℝ`: operator-norm differentiability at `t = 1 > 0` would bound
`‖d/dt|_{t = 1} (e^{i n t} e_n)‖ = n` uniformly across all basis vectors `e_n`. -/
theorem not_isGevreySemigroup_hilbertPhaseLadderSemigroup (s : ℝ) :
    ¬ hilbertPhaseLadderSemigroup.IsGevreySemigroup s := by
  open scoped ContDiff in
  intro hg; rw [isGevreySemigroup_iff, isGevreySemigroupAfter_iff] at hg
  obtain ⟨-, -, hsmooth, -⟩ := hg
  have hdiff : DifferentiableAt ℝ hilbertPhaseLadderSemigroup.realOperator 1 :=
    (hsmooth.contDiffAt (isOpen_Ioi.mem_nhds zero_lt_one)).differentiableAt (by simp)
  let D : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℂ) 2 :=
    deriv hilbertPhaseLadderSemigroup.realOperator 1
  obtain ⟨n, hn⟩ := exists_nat_gt ‖D‖
  let e : lp (fun _ : ℕ ↦ ℂ) 2 := lp.single 2 n (1 : ℂ)
  have he_norm : ‖e‖ = 1 := by rw [lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2), norm_one]
  have h_eval1 :
      HasDerivAt (fun t : ℝ ↦ hilbertPhaseLadderSemigroup.realOperator t e) (D e) 1 := by
    simpa using hdiff.hasDerivAt.clm_apply (hasDerivAt_const (1 : ℝ) e)
  have h_eval2 : HasDerivAt (fun t : ℝ ↦ hilbertPhaseLadderSemigroup.realOperator t e)
      ((Complex.I * (n : ℂ) * Complex.exp (Complex.I * (n : ℂ) * (1 : ℂ))) • e) 1 := by
    refine ((show HasDerivAt (fun t : ℝ ↦ Complex.exp (Complex.I * (n : ℂ) * (t : ℂ)))
        (Complex.I * (n : ℂ) * Complex.exp (Complex.I * (n : ℂ) * (1 : ℂ))) 1 by
      simpa [mul_comm] using
        ((hasDerivAt_id (1 : ℝ)).ofReal_comp.const_mul (Complex.I * (n : ℂ))).cexp).smul_const
      e).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioi.mem_nhds zero_lt_one] with t ht
    ext k
    rw [hilbertPhaseLadderSemigroup.realOperator_def, hilbertPhaseLadderSemigroup_apply,
      Real.coe_toNNReal t (Set.mem_Ioi.mp ht).le, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
    by_cases hkn : k = n
    · subst hkn; rfl
    · simp [e, lp.single_apply, hkn]
  have hDe_norm : ‖D e‖ = (n : ℝ) := by
    rw [h_eval1.unique h_eval2, norm_smul, he_norm, mul_one, norm_mul, norm_mul, Complex.norm_I,
      one_mul, Complex.norm_natCast, show (1 : ℂ) = ((1 : ℝ) : ℂ) by norm_num, norm_exp_I_nat_mul,
      mul_one]
  have hle : ‖D e‖ ≤ ‖D‖ := by simpa only [he_norm, mul_one] using D.le_opNorm e
  linarith

end BenchmarkWitnesses

end TauCeti.Semigroups.StronglyContinuousSemigroup

end
