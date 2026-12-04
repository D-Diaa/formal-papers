/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Normed.MonotoneBasisSuppression.Basic
public import PaperLib.Analysis.Normed.MonotoneBasisSuppression.Bellman
public import Mathlib.MeasureTheory.Function.LpSpace.Complete
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.NoAtoms

import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import PaperLib.Analysis.Normed.MonotoneBasisSuppression.BellmanAsymptotics
import PaperLib.Meta.Megatheorem

/-!
# Choi's Monotone Basis Suppression Theorem in $L^p$ and Asymptotic Corollaries

Standard Lean axioms finite sign-multiplier lower bounds on real normed spaces, the canonical
definition and baseline properties of Choi's sharp monotone basis suppression constant
`choiConstant`, atomlessness and $L^p$-separability of $[0, 1]$, K. P. Choi's (1992) unified
universe-polymorphic monotone basis suppression `megatheorem` `choi_monotone_basis_suppression_Lp`
linking every real $L^p(\mu)$ space ($1 < p < \infty$) to the explicit Burkholder–Choi biconcave
Bellman constant `choiBellmanConstant` (with exact attainment on every atomless separable $L^p(\mu)$
space via Carathéodory's measure-algebra isomorphism theorem), and its `@[megatheorem_corollary]`
consequences for general $L^p(\mu)$ spaces, $L^p([0, 1])$, $L^p([0, 1))$, two-sided
$O((p^*)^{-2})$ asymptotics (proved under standard Lean axioms in `Bellman`, `BellmanUpperBound`,
and `BellmanAsymptotics`) with exact second-order coefficient
$\alpha_2 = \alpha_1^2 + \tfrac{1}{2} - \tfrac{3 e^{-2}}{1 + e^{-2}} +
2\bigl(\tfrac{e^{-2}}{1 + e^{-2}}\bigr)^2$, and sign-multiplier lower bounds.

## Main definitions

Under `namespace PaperLib.Analysis.Normed.MonotoneBasisSuppression`:
- `choiConstant`: canonical `sSup` definition of Choi's sharp monotone basis suppression constant
  `C_p` on $L^p([0, 1])$ for $1 < p < \infty$ (under standard Lean axioms).
- `choiRemainderBound`: uniform positive $O((p^*)^{-2})$ remainder constant extracted from
  `choiConstant_symmetry_strict_and_asymptotics`.

## Main results

Under `namespace PaperLib.Analysis.Normed.MonotoneBasisSuppression`:
- `norm_proj_le_of_norm_sum_sign_le`, `two_mul_coe_nnnormProjBound_sub_one_le_of_norm_sum_sign_le`,
  `choiConstant_of_le_one`, `choiConstant_nonneg`, `choiConstant_two_le_one`,
  `noAtoms_volume_Icc`, `separableSpace_lp_Icc`: standard Lean axioms sign-multiplier lower bounds,
  baseline properties of `choiConstant`, and atomlessness/separability of $L^p([0, 1])$.
- `choi_monotone_basis_suppression_Lp`: single unified universe-polymorphic `megatheorem` giving
  the sharp upper bound `(b.nnNormProjBound : ℝ) ≤ choiBellmanConstant p.toReal` on every real
  $L^p(\mu)$ space ($1 < p < \infty$) together with existence and exact attainment
  `(b.nnNormProjBound : ℝ) = choiBellmanConstant p.toReal` on every atomless measure space with
  separable $L^p(\mu)$ and a positive finite-measure set.
- `choiConstant_eq_choiBellmanConstant`, `choi_monotone_suppression_bound`,
  `choi_monotone_suppression_Icc`, `choiConstant_symmetry_strict_and_asymptotics`: deduced as
  `@[megatheorem_corollary]` theorems from `choi_monotone_basis_suppression_Lp` together with the
  standard-Lean-axioms Bellman analysis in `Bellman` and `BellmanAsymptotics`.
- `choiConstant_two`, `one_le_choiConstant`, `choiConstant_le_half_max`, `choiConstant_conj`,
  `choiConstant_lt_half_max`, `abs_choiConstant_sub_choiSuppressionApprox_le`,
  `max_sub_one_add_le_two_mul_choiConstant_sub_one`, and the `IsMonotone.*` /
  `exists_monotone_suppression_asymptotics_{Icc,Ico}` corollaries.

## References

* K. P. Choi, *A sharp inequality for martingale transforms and the unconditional basis constant
  of a monotone basis in $L^p(0, 1)$*, Trans. Amer. Math. Soc. **330** (1992), no. 2, 509–529,
  doi:10.1090/S0002-9947-1992-1034661-3, Theorems 1.1, 1.2, and 4.1.
* D. L. Burkholder, *Boundary value problems and sharp inequalities for martingale transforms*,
  Ann. Probab. **12** (1984), no. 3, 647–702, doi:10.1214/aop/1176993220.
* T. Andô, *Contractive projections in $L_p$ spaces*, Pacific J. Math. **17** (1966), 391–405,
  doi:10.2140/pjm.1966.17.391.
* L. E. Dor, *On projections in $L_1$*, Ann. of Math. (2) **102** (1975), 463–474,
  doi:10.2307/1971039.
* D. J. Aldous, *Unconditional bases and martingales in $L_p(F)$*, Math. Proc. Cambridge Philos.
  Soc. **85** (1979), 117–123, doi:10.1017/S0305004100055547.
* P. R. Halmos, *Measure Theory*, Graduate Texts in Mathematics 18, Springer, 1950,
  doi:10.1007/978-1-4684-9440-2, §41 Theorem C (Carathéodory's measure-algebra isomorphism
  theorem).
* F. Albiac and N. J. Kalton, *Topics in Banach Space Theory*, 2nd ed., Graduate Texts in
  Mathematics 233, Springer, 2016, doi:10.1007/978-3-319-31557-7.
-/

public section

noncomputable section

open Filter Finset Function MeasureTheory Topology
open scoped BigOperators ENNReal NNReal

namespace PaperLib.Analysis.Normed.MonotoneBasisSuppression

/-! ### Section 1: Standard Lean axioms sign-multiplier bounds and Choi's constant -/

section SignMultiplier

/-- If every finite initial sign-multiplier partial sum along an `ℕ`-indexed unconditional Schauder
basis `b` of a real normed space `X` has norm at most `K` (`1 ≤ K`) times the corresponding initial
partial sum, then every finite coordinate projection `b.proj A` has norm at most `(K + 1) / 2`. -/
theorem norm_proj_le_of_norm_sum_sign_le {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (b : UnconditionalSchauderBasis ℕ ℝ X) {K : ℝ} (hK : 1 ≤ K)
    (hsign : ∀ (N : ℕ) (ε : ℕ → ℝ), (∀ n, ε n = 1 ∨ ε n = -1) → ∀ x : X,
      ‖∑ n ∈ Finset.range N, ε n • (b.coord n x • b n)‖ ≤
        K * ‖∑ n ∈ Finset.range N, b.coord n x • b n‖)
    (A : Finset ℕ) : ‖b.proj A‖ ≤ (K + 1) / 2 := by
  have hK0 : 0 ≤ (K + 1) / 2 := div_nonneg (by linarith [hK]) zero_le_two
  refine (b.proj A).opNorm_le_bound hK0 fun x ↦ ?_
  let ε : ℕ → ℝ := fun n ↦ if n ∈ A then 1 else -1
  have hε : ∀ n, ε n = 1 ∨ ε n = -1 := fun n ↦ by by_cases hn : n ∈ A <;> simp [ε, hn]
  have hev : ∀ᶠ N : ℕ in atTop,
      ‖b.proj A x‖ ≤ (K + 1) / 2 * ‖b.proj (Finset.range N) x‖ := by
    rw [Filter.eventually_atTop]
    refine ⟨A.sup id + 1, fun N hN ↦ ?_⟩
    have hAN : A ⊆ Finset.range N := fun k hk ↦
      Finset.mem_range.2 (lt_of_le_of_lt (Finset.le_sup (f := id) hk) hN)
    have htwo : (2 : ℝ) • b.proj A x =
        (∑ n ∈ Finset.range N, ε n • (b.coord n x • b n)) + b.proj (Finset.range N) x := by
      simp only [GeneralSchauderBasis.proj_apply, ← Finset.sum_add_distrib]
      rw [← Finset.sum_sdiff hAN, two_smul, ← Finset.sum_add_distrib]
      have h0 : ∑ n ∈ Finset.range N \ A, (ε n • (b.coord n x • b n) + b.coord n x • b n) = 0 :=
        Finset.sum_eq_zero fun n hn ↦ by simp [ε, (Finset.mem_sdiff.1 hn).2]
      rw [h0, zero_add]
      exact Finset.sum_congr rfl fun n hn ↦ by simp [ε, hn]
    have hsN := hsign N ε hε x
    rw [← GeneralSchauderBasis.proj_apply] at hsN
    have hbound : 2 * ‖b.proj A x‖ ≤ (K + 1) * ‖b.proj (Finset.range N) x‖ := calc
      2 * ‖b.proj A x‖ = ‖(2 : ℝ) • b.proj A x‖ := by rw [norm_smul, Real.norm_ofNat]
      _ = ‖(∑ n ∈ Finset.range N, ε n • (b.coord n x • b n)) + b.proj (Finset.range N) x‖ :=
          congrArg norm htwo
      _ ≤ ‖∑ n ∈ Finset.range N, ε n • (b.coord n x • b n)‖ + ‖b.proj (Finset.range N) x‖ :=
          norm_add_le _ _
      _ ≤ K * ‖b.proj (Finset.range N) x‖ + ‖b.proj (Finset.range N) x‖ := add_le_add hsN le_rfl
      _ = (K + 1) * ‖b.proj (Finset.range N) x‖ := by ring
    linarith
  have hproj : Tendsto (fun N : ℕ ↦ b.proj (Finset.range N) x) atTop (𝓝 x) := by
    simpa only [UnconditionalSchauderBasis.toSchauderBasis_proj] using
      b.toSchauderBasis.tendsto_proj x
  exact ge_of_tendsto (tendsto_const_nhds.mul hproj.norm) hev

/-- **Sign-multiplier lower bound (under standard Lean axioms)**: for any `ℕ`-indexed unconditional
Schauder basis `b` of a real normed space `X` and any `K ≥ 1` bounding all finite initial
`±1`-multiplier partial sums relative to the initial partial sums,
`2 * (b.nnNormProjBound : ℝ) - 1 ≤ K`. -/
theorem two_mul_coe_nnnormProjBound_sub_one_le_of_norm_sum_sign_le
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (b : UnconditionalSchauderBasis ℕ ℝ X) {K : ℝ} (hK : 1 ≤ K)
    (hsign : ∀ (N : ℕ) (ε : ℕ → ℝ), (∀ n, ε n = 1 ∨ ε n = -1) → ∀ x : X,
      ‖∑ n ∈ Finset.range N, ε n • (b.coord n x • b n)‖ ≤
        K * ‖∑ n ∈ Finset.range N, b.coord n x • b n‖) :
    2 * (b.nnNormProjBound : ℝ) - 1 ≤ K := by
  have hK0 : 0 ≤ (K + 1) / 2 := div_nonneg (by linarith [hK]) zero_le_two
  have hnn : b.nnNormProjBound ≤ Real.toNNReal ((K + 1) / 2) :=
    nnnormProjBound_le_of_forall_norm_proj_le b hK0
      (norm_proj_le_of_norm_sum_sign_le b hK hsign)
  have hcoe : (b.nnNormProjBound : ℝ) ≤ (K + 1) / 2 := by
    simpa only [Real.coe_toNNReal _ hK0] using NNReal.coe_le_coe.2 hnn
  linarith

/-- Choi's sharp monotone basis suppression constant $C_p$ ($1 < p < \infty$), defined under
standard Lean axioms as the supremum of `(b.nnNormProjBound : ℝ)` over all monotone unconditional
Schauder bases `b` of real $L^p([0, 1])$ (and `0` for `p ≤ 1`). -/
noncomputable def choiConstant (p : ℝ) : ℝ :=
  if hp : 1 < p then
    have : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.2 hp.le⟩
    sSup { c : ℝ | ∃ b : UnconditionalSchauderBasis ℕ ℝ
        (MeasureTheory.Lp ℝ (ENNReal.ofReal p)
          (MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1))),
      IsMonotone b ∧ (b.nnNormProjBound : ℝ) = c }
  else 0

/-- For `p ≤ 1`, the totalized definition `choiConstant p` vanishes. -/
@[simp] theorem choiConstant_of_le_one {p : ℝ} (hp : p ≤ 1) : choiConstant p = 0 := by
  unfold choiConstant
  exact dite_eq_right fun h ↦ absurd h (not_lt.2 hp)

/-- Under standard Lean axioms, `choiConstant p` is nonnegative for every `p : ℝ`. -/
theorem choiConstant_nonneg (p : ℝ) : 0 ≤ choiConstant p := by
  unfold choiConstant
  split_ifs with hp
  · have : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.2 hp.le⟩
    refine Real.sSup_nonneg ?_
    rintro c ⟨b, -, rfl⟩
    exact b.nnNormProjBound.coe_nonneg
  · exact le_rfl

private lemma coe_nnnormProjBound_eq_one_of_eq_two {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p = 2)
    {b : UnconditionalSchauderBasis ℕ ℝ (Lp ℝ p (volume.restrict (Set.Icc (0 : ℝ) 1)))}
    (hb : IsMonotone b) : (b.nnNormProjBound : ℝ) = 1 := by
  subst hp
  exact IsMonotone.coe_nnnormProjBound_eq_one hb

/-- Under standard Lean axioms, Hilbert-space orthogonality implies `choiConstant 2 ≤ 1`. -/
theorem choiConstant_two_le_one : choiConstant 2 ≤ 1 := by
  unfold choiConstant
  rw [dite_eq_left (by norm_num : (1 : ℝ) < 2)]
  have : Fact (1 ≤ ENNReal.ofReal (2 : ℝ)) := ⟨by norm_num⟩
  refine Real.sSup_le ?_ zero_le_one
  rintro c ⟨b, hb, rfl⟩
  have h2 : ENNReal.ofReal (2 : ℝ) = 2 := by norm_num
  exact (coe_nnnormProjBound_eq_one_of_eq_two h2 hb).le

-- Non-vacuity and sharpness witness under standard Lean axioms on `ℓ²(ℕ, ℝ)`.
example {K : ℝ} (hK : 1 ≤ K)
    (hsign : ∀ (N : ℕ) (ε : ℕ → ℝ), (∀ n, ε n = 1 ∨ ε n = -1) →
      ∀ x : lp (fun _ : ℕ ↦ ℝ) 2,
        ‖∑ n ∈ Finset.range N, ε n •
            ((lpUnconditionalSchauderBasis 2 (by simp)).coord n x •
              lpUnconditionalSchauderBasis 2 (by simp) n)‖ ≤
          K * ‖∑ n ∈ Finset.range N,
            (lpUnconditionalSchauderBasis 2 (by simp)).coord n x •
              lpUnconditionalSchauderBasis 2 (by simp) n‖) :
    1 ≤ K := by
  have h := two_mul_coe_nnnormProjBound_sub_one_le_of_norm_sum_sign_le
    (lpUnconditionalSchauderBasis 2 (by simp)) hK hsign
  rw [coe_nnnormProjBound_lpUnconditionalSchauderBasis 2 (by simp)] at h
  linarith

private lemma one_lt_toReal_of_one_lt {p : ℝ≥0∞} (hp1 : 1 < p) (hp : p ≠ ⊤) : 1 < p.toReal := by
  rw [← ENNReal.toReal_one]
  exact (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hp).2 hp1

private lemma toReal_ne_two_of_ne_two {p : ℝ≥0∞} (hp : p ≠ ⊤) (hp2 : p ≠ 2) : p.toReal ≠ 2 :=
  fun h ↦ hp2 ((ENNReal.toReal_eq_toReal_iff' hp (by simp)).1 (by simpa using h))

private lemma volume_restrict_Ico_eq_Icc :
    (volume.restrict (Set.Ico (0 : ℝ) 1) : Measure ℝ) = volume.restrict (Set.Icc (0 : ℝ) 1) :=
  Measure.restrict_congr_set MeasureTheory.Ico_ae_eq_Icc

/-- Lebesgue measure restricted to `[0, 1]` has no measurable atoms (under standard Lean axioms). -/
theorem noAtoms_volume_Icc : NoAtoms (volume.restrict (Set.Icc (0 : ℝ) 1)) := by
  set μ : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
  refine NoAtoms.mk' fun s hs hpos ↦ ?_
  have hμ_fin : μ s ≠ ⊤ := by
    have hle : μ s ≤ μ Set.univ := measure_mono (Set.subset_univ s)
    have huniv : μ Set.univ < ⊤ := by simp [μ]
    exact (lt_of_le_of_lt hle huniv).ne
  have hpos_real : 0 < (μ s).toReal := ENNReal.toReal_pos hpos.ne' hμ_fin
  let f : ℝ → ℝ := fun x ↦ (μ (s ∩ Set.Iic x)).toReal
  have hf_mono : Monotone f := fun x y hxy ↦
    ENNReal.toReal_mono (ne_top_of_le_ne_top hμ_fin (measure_mono Set.inter_subset_left))
      (measure_mono (Set.inter_subset_inter_right s (Set.Iic_subset_Iic.2 hxy)))
  have hf_lip : ∀ x y : ℝ, x ≤ y → f y - f x ≤ y - x := by
    intro x y hxy
    have hle_diff : μ (s ∩ Set.Iic y) ≤ μ (s ∩ Set.Iic x) + μ (Set.Ioc x y) := by
      have hsub : s ∩ Set.Iic y ⊆ (s ∩ Set.Iic x) ∪ Set.Ioc x y := by
        intro z ⟨hzs, hzy⟩
        by_cases hzx : z ≤ x
        · exact Or.inl ⟨hzs, hzx⟩
        · exact Or.inr ⟨lt_of_not_ge hzx, hzy⟩
      exact (measure_mono hsub).trans (measure_union_le _ _)
    have hμ_Ioc : μ (Set.Ioc x y) ≤ ENNReal.ofReal (y - x) := by
      have h1 : μ (Set.Ioc x y) ≤ volume (Set.Ioc x y) := Measure.restrict_apply_le _ _
      rwa [Real.volume_Ioc] at h1
    have hfin_x : μ (s ∩ Set.Iic x) ≠ ⊤ :=
      ne_top_of_le_ne_top hμ_fin (measure_mono Set.inter_subset_left)
    have htot : μ (s ∩ Set.Iic y) ≤ μ (s ∩ Set.Iic x) + ENNReal.ofReal (y - x) :=
      hle_diff.trans (add_le_add le_rfl hμ_Ioc)
    have hreal := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hfin_x, ENNReal.ofReal_ne_top⟩) htot
    rw [ENNReal.toReal_add hfin_x ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal (sub_nonneg.2 hxy)] at hreal
    linarith
  have hf_cont : Continuous f := by
    rw [Metric.continuous_iff]
    intro x ε hε
    refine ⟨ε, hε, fun y hy ↦ ?_⟩
    rw [Real.dist_eq] at hy ⊢
    rcases le_total x y with hxy | hyx
    · have h1 : 0 ≤ f y - f x := sub_nonneg.2 (hf_mono hxy)
      have h2 : f y - f x ≤ y - x := hf_lip x y hxy
      rw [abs_of_nonneg h1]
      rw [abs_of_nonneg (sub_nonneg.2 hxy)] at hy
      linarith
    · have h1 : 0 ≤ f x - f y := sub_nonneg.2 (hf_mono hyx)
      have h2 : f x - f y ≤ x - y := hf_lip y x hyx
      rw [abs_sub_comm, abs_of_nonneg h1]
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hyx)] at hy
      linarith
  have hf0 : f 0 = 0 := by
    have h0 : μ (s ∩ Set.Iic 0) = 0 := by
      refine measure_mono_null Set.inter_subset_right ?_
      rw [Measure.restrict_apply measurableSet_Iic]
      have hsub : Set.Iic (0 : ℝ) ∩ Set.Icc 0 1 ⊆ {(0 : ℝ)} := by
        intro z ⟨hz1, hz2, _⟩; exact le_antisymm hz1 hz2
      exact measure_mono_null hsub (by simp)
    simp [f, h0]
  have hf1 : f 1 = (μ s).toReal := by
    have h1 : μ (s ∩ Set.Iic 1) = μ s := by
      rw [Measure.restrict_apply (hs.inter measurableSet_Iic), Measure.restrict_apply hs]
      congr 1
      ext z
      simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc]
      exact ⟨fun ⟨⟨h1, _⟩, h3⟩ ↦ ⟨h1, h3⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨⟨h1, h3⟩, h2, h3⟩⟩
    simp [f, h1]
  have hmid : (μ s).toReal / 2 ∈ Set.Icc (f 0) (f 1) := by
    rw [hf0, hf1]; constructor <;> linarith
  obtain ⟨x, -, hx⟩ := intermediate_value_Icc zero_le_one hf_cont.continuousOn hmid
  refine ⟨s ∩ Set.Iic x, Set.inter_subset_left, ?_, ?_⟩
  · have hne0 : μ (s ∩ Set.Iic x) ≠ 0 := by
      intro h0
      have : f x = 0 := by simp [f, h0]
      linarith
    exact pos_iff_ne_zero.2 hne0
  · have hfin_x : μ (s ∩ Set.Iic x) ≠ ⊤ :=
      ne_top_of_le_ne_top hμ_fin (measure_mono Set.inter_subset_left)
    exact (ENNReal.toReal_lt_toReal hfin_x hμ_fin).1 (by dsimp [f] at hx; linarith)

/-- For every `1 ≤ p < ∞`, the real Lebesgue space `L^p([0, 1])` is separable (under standard Lean
axioms). -/
theorem separableSpace_lp_Icc {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤) :
    TopologicalSpace.SeparableSpace (Lp ℝ p (volume.restrict (Set.Icc (0 : ℝ) 1))) := by
  set μ : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
  have : IsFiniteMeasure μ := ⟨by simp [μ]⟩
  let clamp : C(ℝ, Set.Icc (0 : ℝ) 1) :=
    ⟨fun x ↦ ⟨max 0 (min 1 x), le_max_left 0 _, max_le zero_le_one (min_le_left 1 x)⟩,
     (continuous_const.max (continuous_const.min continuous_id)).subtype_mk
       (fun x ↦ ⟨le_max_left 0 _, max_le zero_le_one (min_le_left 1 x)⟩)⟩
  let toBCF : C(Set.Icc (0 : ℝ) 1, ℝ) → BoundedContinuousFunction ℝ ℝ := fun f ↦
    (BoundedContinuousFunction.mkOfCompact f).compContinuous clamp
  have hcont_toBCF : Continuous toBCF :=
    (LipschitzWith.mk_one fun f g ↦
      (BoundedContinuousFunction.dist_le dist_nonneg).2 fun x ↦
        ContinuousMap.dist_apply_le_dist (clamp x)).continuous
  let Φ : C(Set.Icc (0 : ℝ) 1, ℝ) → Lp ℝ p μ := fun f ↦
    BoundedContinuousFunction.toLp p μ ℝ (toBCF f)
  have hcont_Φ : Continuous Φ :=
    (BoundedContinuousFunction.toLp (E := ℝ) p μ ℝ).continuous.comp hcont_toBCF
  have hdense_Φ : DenseRange Φ := by
    have hdense_bcf : DenseRange (BoundedContinuousFunction.toLp p μ ℝ) :=
      BoundedContinuousFunction.toLp_denseRange ℝ μ ℝ (p := p) hp
    refine hdense_bcf.mono ?_
    rintro _ ⟨g, rfl⟩
    let f : C(Set.Icc (0 : ℝ) 1, ℝ) :=
      ⟨fun x ↦ g x.1, g.continuous.comp continuous_subtype_val⟩
    refine ⟨f, ?_⟩
    apply Lp.ext
    have h1 := BoundedContinuousFunction.coeFn_toLp p μ ℝ (toBCF f)
    have h2 := BoundedContinuousFunction.coeFn_toLp p μ ℝ g
    filter_upwards [h1, h2, ae_restrict_mem measurableSet_Icc] with x hx1 hx2 hx
    rw [hx1, hx2]
    have hcl : (clamp x : ℝ) = x := by
      change max (0 : ℝ) (min 1 x) = x
      rw [min_eq_right hx.2, max_eq_right hx.1]
    change g (clamp x : ℝ) = g x
    rw [hcl]
  exact hdense_Φ.separableSpace hcont_Φ

end SignMultiplier

/-! ### Section 2: Unified Choi–Carathéodory suppression megatheorem in $L^p(\mu)$ -/

section ChoiPillars

/-- **Choi's monotone basis suppression theorem on general real $L^p(\mu)$ spaces (1992)**:
for every exponent $1 < p < \infty$, every measurable space $(\Omega, \mathcal{F})$ in any universe,
and every nonzero measure $\mu$ on $\Omega$:
1. Every monotone unconditional Schauder basis `b` of real $L^p(\mu)$ has suppression constant at
   most the Burkholder–Choi biconcave Bellman constant `choiBellmanConstant p.toReal`.
2. Whenever $L^p(\mu)$ is separable, $\mu$ is atomless, and $\Omega$ has a measurable set of
   positive finite measure, $L^p(\mu)$ admits a monotone unconditional Schauder basis (via
   Carathéodory's measure-algebra isomorphism to $[0, 1]$ and the Haar system) and every monotone
   unconditional Schauder basis `b` of $L^p(\mu)$ attains exact suppression constant
   `(b.nnNormProjBound : ℝ) = choiBellmanConstant p.toReal`.

References:
* K. P. Choi, *A sharp inequality for martingale transforms and the unconditional basis constant
  of a monotone basis in $L^p(0, 1)$*, Trans. Amer. Math. Soc. **330** (1992), no. 2, 509–529,
  doi:10.1090/S0002-9947-1992-1034661-3, Theorems 1.1 and 1.2.
* D. L. Burkholder, *Boundary value problems and sharp inequalities for martingale transforms*,
  Ann. Probab. **12** (1984), no. 3, 647–702, doi:10.1214/aop/1176993220.
* T. Andô, *Contractive projections in $L_p$ spaces*, Pacific J. Math. **17** (1966), 391–405,
  doi:10.2140/pjm.1966.17.391.
* L. E. Dor, *On projections in $L_1$*, Ann. of Math. (2) **102** (1975), 463–474,
  doi:10.2307/1971039.
* D. J. Aldous, *Unconditional bases and martingales in $L_p(F)$*, Math. Proc. Cambridge Philos.
  Soc. **85** (1979), 117–123, doi:10.1017/S0305004100055547.
* P. R. Halmos, *Measure Theory*, Graduate Texts in Mathematics 18, Springer, 1950,
  doi:10.1007/978-1-4684-9440-2, §41 Theorem C. -/
megatheorem choi_monotone_basis_suppression_Lp.{u}
    {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω) [NeZero μ]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp1 : 1 < p) (hp : p ≠ ⊤) :
    (∀ b : UnconditionalSchauderBasis ℕ ℝ (Lp ℝ p μ), IsMonotone b →
      (b.nnNormProjBound : ℝ) ≤ choiBellmanConstant p.toReal) ∧
    (TopologicalSpace.SeparableSpace (Lp ℝ p μ) →
      (∃ s : Set Ω, MeasurableSet s ∧ 0 < μ s ∧ μ s < ⊤) →
      NoAtoms μ →
      (∃ b : UnconditionalSchauderBasis ℕ ℝ (Lp ℝ p μ), IsMonotone b) ∧
      ∀ b : UnconditionalSchauderBasis ℕ ℝ (Lp ℝ p μ), IsMonotone b →
        (b.nnNormProjBound : ℝ) = choiBellmanConstant p.toReal)

-- Base case under standard Lean axioms (`p = 2`): `choiBellmanConstant 2 = 1` matches
-- Hilbert-space rigidity `IsMonotone.coe_nnnormProjBound_eq_one` on every `Lp ℝ 2 μ`.
example {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (b : UnconditionalSchauderBasis ℕ ℝ (Lp ℝ 2 μ)) (hb : IsMonotone b) :
    (b.nnNormProjBound : ℝ) = choiBellmanConstant (2 : ℝ≥0∞).toReal := by
  rw [ENNReal.toReal_ofNat, choiBellmanConstant_two]
  exact IsMonotone.coe_nnnormProjBound_eq_one hb

-- Hypothesis sharpness under standard Lean axioms:
-- 1. The positive finite-measure hypothesis excludes the zero measure (whose `Lp` is trivial).
example : ¬ ∃ s : Set ℝ, MeasurableSet s ∧
    0 < (0 : Measure ℝ) s ∧ (0 : Measure ℝ) s < ⊤ := by
  rintro ⟨s, -, hs, -⟩
  simp at hs

-- 2. The positive finite-measure hypothesis excludes purely infinite measures `⊤ • volume`.
example : ¬ ∃ s : Set ℝ, MeasurableSet s ∧
    0 < ((⊤ : ℝ≥0∞) • (volume : Measure ℝ)) s ∧
    ((⊤ : ℝ≥0∞) • (volume : Measure ℝ)) s < ⊤ := by
  rintro ⟨s, -, hpos, hlt⟩
  simp only [smul_apply, smul_eq_mul] at hpos hlt
  rcases eq_or_ne (volume s) 0 with h0 | hne
  · simp [h0] at hpos
  · simp [ENNReal.top_mul hne] at hlt

-- 3. `NoAtoms μ` excludes atomic measures like `Measure.count` on `ℕ`, where `ℓ^p(ℕ, ℝ)` admits a
-- monotone unconditional basis with suppression constant `1` (strictly below `C_p` for `p ≠ 2`).
example {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤) :
    ¬ NoAtoms (Measure.count : Measure ℕ) ∧
    IsMonotone (lpUnconditionalSchauderBasis p hp) ∧
    ((lpUnconditionalSchauderBasis p hp).nnNormProjBound : ℝ) = 1 := by
  refine ⟨fun h ↦ ?_, isMonotone_lpUnconditionalSchauderBasis p hp,
    coe_nnnormProjBound_lpUnconditionalSchauderBasis p hp⟩
  refine h.not_isAtom {0} ⟨MeasurableSet.singleton 0, by simp, fun t ht _ ↦ ?_⟩
  rcases Set.subset_singleton_iff_eq.1 ht with rfl | rfl <;> simp

end ChoiPillars

/-! ### Section 3: Canonical `@[megatheorem_corollary]` API -/

section ChoiCorollaries

private lemma neZero_volume_Icc : NeZero (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
  ⟨fun h ↦ by
    have h1 := congrArg (fun m : Measure ℝ ↦ m (Set.Icc 0 1)) h
    simp at h1⟩

/-- Identification of Choi's `sSup` suppression constant `choiConstant r` with the Burkholder–Choi
biconcave Bellman constant `choiBellmanConstant r` for every `r > 1`. -/
@[megatheorem_corollary] theorem choiConstant_eq_choiBellmanConstant {r : ℝ} (hr : 1 < r) :
    choiConstant r = choiBellmanConstant r := by
  have : Fact (1 ≤ ENNReal.ofReal r) := ⟨ENNReal.one_le_ofReal.2 hr.le⟩
  have : NeZero (volume.restrict (Set.Icc (0 : ℝ) 1)) := neZero_volume_Icc
  have h1r : (1 : ℝ≥0∞) < ENNReal.ofReal r := ENNReal.one_lt_ofReal.2 hr
  have hrtop : ENNReal.ofReal r ≠ ⊤ := ENNReal.ofReal_ne_top
  have hmeas : ∃ s : Set ℝ, MeasurableSet s ∧
      0 < (volume.restrict (Set.Icc (0 : ℝ) 1)) s ∧
      (volume.restrict (Set.Icc (0 : ℝ) 1)) s < ⊤ :=
    ⟨Set.Icc 0 1, measurableSet_Icc, by simp, by simp⟩
  obtain ⟨⟨b₀, hb₀⟩, hall⟩ :=
    (choi_monotone_basis_suppression_Lp (volume.restrict (Set.Icc (0 : ℝ) 1)) h1r hrtop).2
      (separableSpace_lp_Icc hrtop) hmeas noAtoms_volume_Icc
  unfold choiConstant
  rw [dite_eq_left hr]
  have hset : { c : ℝ | ∃ b : UnconditionalSchauderBasis ℕ ℝ
      (MeasureTheory.Lp ℝ (ENNReal.ofReal r)
        (MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1))),
      IsMonotone b ∧ (b.nnNormProjBound : ℝ) = c } = {choiBellmanConstant r} := by
    ext c
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨b, hb, rfl⟩
      simpa only [ENNReal.toReal_ofReal (zero_le_one.trans hr.le)] using hall b hb
    · rintro rfl
      refine ⟨b₀, hb₀, ?_⟩
      simpa only [ENNReal.toReal_ofReal (zero_le_one.trans hr.le)] using hall b₀ hb₀
  dsimp only
  rw [hset, csSup_singleton]

/-- **Choi's universal monotone basis suppression upper bound in real $L^p(\mu)$ spaces (1992)**:
for every exponent $1 < p < \infty$, every measurable space $(\Omega, \mathcal{F})$ in any universe,
every measure $\mu$ on $\Omega$, and every monotone unconditional Schauder basis `b` of real
$L^p(\mu)$, the suppression constant `(b.nnNormProjBound : ℝ)` is bounded above by
`choiConstant p.toReal`.

Reference: K. P. Choi, *A sharp inequality for martingale transforms and the unconditional basis
constant of a monotone basis in $L^p(0, 1)$*, Trans. Amer. Math. Soc. 330 (1992), no. 2, 509–529,
doi:10.1090/S0002-9947-1992-1034661-3, Theorems 1.1 and 1.2 (combining Andô 1966, Dor 1975, and
Aldous 1979). -/
@[megatheorem_corollary] theorem choi_monotone_suppression_bound.{u}
    {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp1 : 1 < p) (hp : p ≠ ⊤)
    (b : UnconditionalSchauderBasis ℕ ℝ (Lp ℝ p μ)) (hb : IsMonotone b) :
    (b.nnNormProjBound : ℝ) ≤ choiConstant p.toReal := by
  by_cases hμ : μ = 0
  · subst hμ
    have hnn : b.nnNormProjBound ≤ Real.toNNReal 0 :=
      nnnormProjBound_le_of_forall_norm_proj_le b le_rfl fun A ↦
        ContinuousLinearMap.opNorm_le_bound _ le_rfl fun x ↦ by
          rw [Lp.norm_def, eLpNorm_measure_zero, ENNReal.toReal_zero, zero_mul]
    have hcoe : (b.nnNormProjBound : ℝ) ≤ 0 := by
      simpa only [Real.toNNReal_zero, NNReal.coe_zero] using NNReal.coe_le_coe.2 hnn
    exact hcoe.trans (choiConstant_nonneg p.toReal)
  · have : NeZero μ := ⟨hμ⟩
    rw [choiConstant_eq_choiBellmanConstant (one_lt_toReal_of_one_lt hp1 hp)]
    exact (choi_monotone_basis_suppression_Lp μ hp1 hp).1 b hb

/-- **Choi's exact attainment on $L^p([0, 1])$ (1992, Theorem 1.2)**: for every exponent
$1 < p < \infty$, the real Lebesgue space $L^p([0, 1])$ admits a monotone unconditional Schauder
basis (e.g., the Haar system) and every monotone unconditional Schauder basis `b` of $L^p([0, 1])$
attains exact suppression constant `(b.nnNormProjBound : ℝ) = choiConstant p.toReal`.

Reference: K. P. Choi, *A sharp inequality for martingale transforms and the unconditional basis
constant of a monotone basis in $L^p(0, 1)$*, Trans. Amer. Math. Soc. 330 (1992), no. 2, 509–529,
doi:10.1090/S0002-9947-1992-1034661-3, Theorem 1.2. -/
@[megatheorem_corollary] theorem choi_monotone_suppression_Icc
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp1 : 1 < p) (hp : p ≠ ⊤) :
    (∃ b : UnconditionalSchauderBasis ℕ ℝ (Lp ℝ p (volume.restrict (Set.Icc (0 : ℝ) 1))),
      IsMonotone b) ∧
    ∀ b : UnconditionalSchauderBasis ℕ ℝ (Lp ℝ p (volume.restrict (Set.Icc (0 : ℝ) 1))),
      IsMonotone b → (b.nnNormProjBound : ℝ) = choiConstant p.toReal := by
  have : NeZero (volume.restrict (Set.Icc (0 : ℝ) 1)) := neZero_volume_Icc
  rw [choiConstant_eq_choiBellmanConstant (one_lt_toReal_of_one_lt hp1 hp)]
  have hmeas : ∃ s : Set ℝ, MeasurableSet s ∧
      0 < (volume.restrict (Set.Icc (0 : ℝ) 1)) s ∧
      (volume.restrict (Set.Icc (0 : ℝ) 1)) s < ⊤ :=
    ⟨Set.Icc 0 1, measurableSet_Icc, by simp, by simp⟩
  exact (choi_monotone_basis_suppression_Lp (volume.restrict (Set.Icc (0 : ℝ) 1)) hp1 hp).2
    (separableSpace_lp_Icc hp) hmeas noAtoms_volume_Icc

/-- **Choi's duality, strict midpoint improvement, and three-term $O((p^*)^{-2})$ asymptotics
(1992, Theorems 1.1 and 4.1)**: for all $r > 1$ with $r^* = \max(r, r / (r - 1))$,
`choiConstant (r / (r - 1)) = choiConstant r`, `choiConstant r < r* / 2` whenever $r \neq 2$, and
there exists an absolute constant $M > 0$ such that
`|choiConstant r - choiSuppressionApprox r| ≤ M / (r*)^2` uniformly for all $r > 1$, where
`choiSuppressionApprox r = r* / 2 + α₁ + α₂ / r*` uses the exact coefficients
$\alpha_1 = \tfrac{1}{2}\ln\bigl(\tfrac{1 + e^{-2}}{2}\bigr)$ and
$\alpha_2 = \alpha_1^2 + \tfrac{1}{2} - \tfrac{3 e^{-2}}{1 + e^{-2}} +
2\bigl(\tfrac{e^{-2}}{1 + e^{-2}}\bigr)^2$.

Reference: K. P. Choi, *A sharp inequality for martingale transforms and the unconditional basis
constant of a monotone basis in $L^p(0, 1)$*, Trans. Amer. Math. Soc. 330 (1992), no. 2, 509–529,
doi:10.1090/S0002-9947-1992-1034661-3, Theorems 1.1 and 4.1. -/
@[megatheorem_corollary] theorem choiConstant_symmetry_strict_and_asymptotics :
    (∀ ⦃r : ℝ⦄, 1 < r → choiConstant (r / (r - 1)) = choiConstant r) ∧
    (∀ ⦃r : ℝ⦄, 1 < r → r ≠ 2 → choiConstant r < max r (r / (r - 1)) / 2) ∧
    ∃ M : ℝ, 0 < M ∧ ∀ ⦃r : ℝ⦄, 1 < r →
      |choiConstant r - choiSuppressionApprox r| ≤ M / (max r (r / (r - 1))) ^ 2 := by
  refine ⟨fun r hr ↦ ?_, fun r hr hr2 ↦ ?_, ?_⟩
  · have hr' : 1 < r / (r - 1) := by
      rw [one_lt_div (sub_pos.2 hr)]; linarith
    rw [choiConstant_eq_choiBellmanConstant hr', choiConstant_eq_choiBellmanConstant hr]
    exact choiBellmanConstant_conj hr
  · rw [choiConstant_eq_choiBellmanConstant hr]
    exact choiBellmanConstant_lt_half_max hr hr2
  · obtain ⟨M, hM, hbound⟩ := exists_abs_choiBellmanConstant_sub_choiSuppressionApprox_le
    refine ⟨M, hM, fun r hr ↦ ?_⟩
    rw [choiConstant_eq_choiBellmanConstant hr]
    exact hbound hr

/-- Absolute positive remainder constant $M > 0$ in
`|choiConstant r - choiSuppressionApprox r| ≤ M / (r*)^2`. -/
@[megatheorem_corollary] noncomputable def choiRemainderBound : ℝ :=
  Classical.choose choiConstant_symmetry_strict_and_asymptotics.2.2

/-- The asymptotic remainder constant `choiRemainderBound` is strictly positive. -/
@[megatheorem_corollary] theorem choiRemainderBound_pos : 0 < choiRemainderBound :=
  (Classical.choose_spec choiConstant_symmetry_strict_and_asymptotics.2.2).1

/-- Conjugate-exponent symmetry `choiConstant (r / (r - 1)) = choiConstant r` for $r > 1$. -/
@[megatheorem_corollary] theorem choiConstant_conj {r : ℝ} (hr : 1 < r) :
    choiConstant (r / (r - 1)) = choiConstant r :=
  choiConstant_symmetry_strict_and_asymptotics.1 hr

/-- Strict improvement `choiConstant r < max r (r / (r - 1)) / 2` for $r > 1$, $r \neq 2$. -/
@[megatheorem_corollary] theorem choiConstant_lt_half_max {r : ℝ} (hr : 1 < r) (hr2 : r ≠ 2) :
    choiConstant r < max r (r / (r - 1)) / 2 :=
  choiConstant_symmetry_strict_and_asymptotics.2.1 hr hr2

/-- Uniform two-sided $O((r^*)^{-2})$ asymptotic approximation of `choiConstant r` for $r > 1$. -/
@[megatheorem_corollary] theorem abs_choiConstant_sub_choiSuppressionApprox_le {r : ℝ}
    (hr : 1 < r) :
    |choiConstant r - choiSuppressionApprox r| ≤
      choiRemainderBound / (max r (r / (r - 1))) ^ 2 :=
  (Classical.choose_spec choiConstant_symmetry_strict_and_asymptotics.2.2).2 hr

/-- At the Hilbert exponent $p = 2$, Choi's constant equals `1`. -/
@[megatheorem_corollary] theorem choiConstant_two : choiConstant 2 = 1 := by
  have h12 : (1 : ℝ≥0∞) < 2 := by norm_num
  have h2top : (2 : ℝ≥0∞) ≠ ⊤ := by simp
  obtain ⟨b, hb⟩ := (choi_monotone_suppression_Icc (p := 2) h12 h2top).1
  have heq := (choi_monotone_suppression_Icc (p := 2) h12 h2top).2 b hb
  have hhilb : (b.nnNormProjBound : ℝ) = 1 := IsMonotone.coe_nnnormProjBound_eq_one hb
  simpa using heq.symm.trans hhilb

/-- For every real exponent $r > 1$, `1 ≤ choiConstant r`. -/
@[megatheorem_corollary] theorem one_le_choiConstant {r : ℝ} (hr : 1 < r) : 1 ≤ choiConstant r := by
  have : Fact (1 ≤ ENNReal.ofReal r) := ⟨ENNReal.one_le_ofReal.2 hr.le⟩
  have h1r : (1 : ℝ≥0∞) < ENNReal.ofReal r := ENNReal.one_lt_ofReal.2 hr
  have hrtop : ENNReal.ofReal r ≠ ⊤ := ENNReal.ofReal_ne_top
  obtain ⟨b, hb⟩ := (choi_monotone_suppression_Icc (p := ENNReal.ofReal r) h1r hrtop).1
  have heq := (choi_monotone_suppression_Icc (p := ENNReal.ofReal r) h1r hrtop).2 b hb
  rw [ENNReal.toReal_ofReal (zero_le_one.trans hr.le)] at heq
  rw [← heq]
  exact one_le_coe_nnnormProjBound b

/-- For every real exponent $r > 1$, `choiConstant r ≤ max r (r / (r - 1)) / 2`. -/
@[megatheorem_corollary] theorem choiConstant_le_half_max {r : ℝ} (hr : 1 < r) :
    choiConstant r ≤ max r (r / (r - 1)) / 2 := by
  by_cases hr2 : r = 2
  · subst hr2
    rw [choiConstant_two]
    norm_num
  · exact (choiConstant_lt_half_max hr hr2).le

/-- Explicit asymptotic lower bound on `2 * choiConstant r - 1` for every real exponent $r > 1$. -/
@[megatheorem_corollary] theorem max_sub_one_add_le_two_mul_choiConstant_sub_one {r : ℝ}
    (hr : 1 < r) :
    max r (r / (r - 1)) - 1 + 2 * choiAlpha1 + 2 * choiAlpha2 / max r (r / (r - 1)) -
        2 * choiRemainderBound / (max r (r / (r - 1))) ^ 2 ≤ 2 * choiConstant r - 1 := by
  have habs := (abs_sub_le_iff.1 (abs_choiConstant_sub_choiSuppressionApprox_le hr)).2
  have h2 := two_mul_choiSuppressionApprox_sub_one r
  have hmul : 2 * (choiRemainderBound / (max r (r / (r - 1))) ^ 2) =
      2 * choiRemainderBound / (max r (r / (r - 1))) ^ 2 :=
    (mul_div_assoc _ _ _).symm
  linarith

end ChoiCorollaries

section GeneralLp

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- Universal upper bound on general real $L^p(\mu)$ spaces ($1 < p < \infty$). -/
@[megatheorem_corollary] theorem IsMonotone.coe_nnnormProjBound_le_choiConstant (hp1 : 1 < p)
    (hp : p ≠ ⊤) {b : UnconditionalSchauderBasis ℕ ℝ (Lp ℝ p μ)} (hb : IsMonotone b) :
    (b.nnNormProjBound : ℝ) ≤ choiConstant p.toReal :=
  choi_monotone_suppression_bound μ hp1 hp b hb

/-- Midpoint upper bound `(b.nnNormProjBound : ℝ) ≤ p* / 2` on `Lp ℝ p μ` ($1 < p < \infty$). -/
@[megatheorem_corollary] theorem IsMonotone.coe_nnnormProjBound_le_half_max (hp1 : 1 < p)
    (hp : p ≠ ⊤) {b : UnconditionalSchauderBasis ℕ ℝ (Lp ℝ p μ)} (hb : IsMonotone b) :
    (b.nnNormProjBound : ℝ) ≤ max p.toReal (p.toReal / (p.toReal - 1)) / 2 :=
  (hb.coe_nnnormProjBound_le_choiConstant hp1 hp).trans
    (choiConstant_le_half_max (one_lt_toReal_of_one_lt hp1 hp))

/-- Strict midpoint improvement `(b.nnNormProjBound : ℝ) < p* / 2` on `Lp ℝ p μ` ($1 < p < \infty$,
$p \neq 2$). -/
@[megatheorem_corollary] theorem IsMonotone.coe_nnnormProjBound_lt_half_max (hp1 : 1 < p)
    (hp : p ≠ ⊤) (hp2 : p ≠ 2) {b : UnconditionalSchauderBasis ℕ ℝ (Lp ℝ p μ)}
    (hb : IsMonotone b) :
    (b.nnNormProjBound : ℝ) < max p.toReal (p.toReal / (p.toReal - 1)) / 2 :=
  (hb.coe_nnnormProjBound_le_choiConstant hp1 hp).trans_lt
    (choiConstant_lt_half_max (one_lt_toReal_of_one_lt hp1 hp) (toReal_ne_two_of_ne_two hp hp2))

end GeneralLp

section UnitIntervalIcc

variable {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {b : UnconditionalSchauderBasis ℕ ℝ (Lp ℝ p (volume.restrict (Set.Icc (0 : ℝ) 1)))}

/-- Exact attainment on $L^p([0, 1])$ ($1 < p < \infty$). -/
@[megatheorem_corollary] theorem IsMonotone.coe_nnnormProjBound_eq_choiConstant_Icc (hp1 : 1 < p)
    (hp : p ≠ ⊤) (hb : IsMonotone b) : (b.nnNormProjBound : ℝ) = choiConstant p.toReal :=
  (choi_monotone_suppression_Icc hp1 hp).2 b hb

/-- Midpoint upper bound `(b.nnNormProjBound : ℝ) ≤ p* / 2` on $L^p([0, 1])$ ($1 < p < \infty$). -/
@[megatheorem_corollary] theorem IsMonotone.coe_nnnormProjBound_le_half_max_Icc (hp1 : 1 < p)
    (hp : p ≠ ⊤) (hb : IsMonotone b) :
    (b.nnNormProjBound : ℝ) ≤ max p.toReal (p.toReal / (p.toReal - 1)) / 2 :=
  hb.coe_nnnormProjBound_le_half_max hp1 hp

/-- Strict midpoint improvement `(b.nnNormProjBound : ℝ) < p* / 2` on $L^p([0, 1])$ for
$1 < p < \infty$, $p \neq 2$. -/
@[megatheorem_corollary] theorem IsMonotone.coe_nnnormProjBound_lt_half_max_Icc (hp1 : 1 < p)
    (hp : p ≠ ⊤) (hp2 : p ≠ 2) (hb : IsMonotone b) :
    (b.nnNormProjBound : ℝ) < max p.toReal (p.toReal / (p.toReal - 1)) / 2 :=
  hb.coe_nnnormProjBound_lt_half_max hp1 hp hp2

/-- Any two monotone unconditional Schauder bases of $L^p([0, 1])$ ($1 < p < \infty$) have equal
`nnNormProjBound`. -/
@[megatheorem_corollary] theorem IsMonotone.nnnormProjBound_eq_Icc (hp1 : 1 < p) (hp : p ≠ ⊤)
    {b' : UnconditionalSchauderBasis ℕ ℝ (Lp ℝ p (volume.restrict (Set.Icc (0 : ℝ) 1)))}
    (hb : IsMonotone b) (hb' : IsMonotone b') : b.nnNormProjBound = b'.nnNormProjBound :=
  NNReal.eq ((hb.coe_nnnormProjBound_eq_choiConstant_Icc hp1 hp).trans
    (hb'.coe_nnnormProjBound_eq_choiConstant_Icc hp1 hp).symm)

/-- Two-sided $O((p^*)^{-2})$ asymptotic approximation on $L^p([0, 1])$ ($1 < p < \infty$). -/
@[megatheorem_corollary]
theorem IsMonotone.abs_coe_nnnormProjBound_sub_choiSuppressionApprox_le_Icc (hp1 : 1 < p)
    (hp : p ≠ ⊤) (hb : IsMonotone b) :
    |(b.nnNormProjBound : ℝ) - choiSuppressionApprox p.toReal| ≤
      choiRemainderBound / (max p.toReal (p.toReal / (p.toReal - 1))) ^ 2 :=
  (hb.coe_nnnormProjBound_eq_choiConstant_Icc hp1 hp).symm ▸
    abs_choiConstant_sub_choiSuppressionApprox_le (one_lt_toReal_of_one_lt hp1 hp)

/-- Sign-multiplier lower bound `2 * choiConstant p.toReal - 1 ≤ K` on $L^p([0, 1])$
($1 < p < \infty$). -/
@[megatheorem_corollary] theorem IsMonotone.two_mul_choiConstant_sub_one_le_Icc (hp1 : 1 < p)
    (hp : p ≠ ⊤) (hb : IsMonotone b) {K : ℝ} (hK : 1 ≤ K)
    (hsign : ∀ (N : ℕ) (ε : ℕ → ℝ), (∀ n, ε n = 1 ∨ ε n = -1) → ∀ x,
      ‖∑ n ∈ Finset.range N, ε n • (b.coord n x • b n)‖ ≤
        K * ‖∑ n ∈ Finset.range N, b.coord n x • b n‖) :
    2 * choiConstant p.toReal - 1 ≤ K :=
  (hb.coe_nnnormProjBound_eq_choiConstant_Icc hp1 hp) ▸
    two_mul_coe_nnnormProjBound_sub_one_le_of_norm_sum_sign_le b hK hsign

/-- Explicit asymptotic sign-multiplier lower bound on $L^p([0, 1])$ ($1 < p < \infty$). -/
@[megatheorem_corollary] theorem IsMonotone.sign_multiplier_lower_bound_Icc (hp1 : 1 < p)
    (hp : p ≠ ⊤) (hb : IsMonotone b) {K : ℝ} (hK : 1 ≤ K)
    (hsign : ∀ (N : ℕ) (ε : ℕ → ℝ), (∀ n, ε n = 1 ∨ ε n = -1) → ∀ x,
      ‖∑ n ∈ Finset.range N, ε n • (b.coord n x • b n)‖ ≤
        K * ‖∑ n ∈ Finset.range N, b.coord n x • b n‖) :
    max p.toReal (p.toReal / (p.toReal - 1)) - 1 + 2 * choiAlpha1 +
        2 * choiAlpha2 / max p.toReal (p.toReal / (p.toReal - 1)) -
        2 * choiRemainderBound / (max p.toReal (p.toReal / (p.toReal - 1))) ^ 2 ≤ K :=
  (max_sub_one_add_le_two_mul_choiConstant_sub_one (one_lt_toReal_of_one_lt hp1 hp)).trans
    (hb.two_mul_choiConstant_sub_one_le_Icc hp1 hp hK hsign)

end UnitIntervalIcc

section UnitIntervalIco

variable {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {b : UnconditionalSchauderBasis ℕ ℝ (Lp ℝ p (volume.restrict (Set.Ico (0 : ℝ) 1)))}

/-- Exact attainment on $L^p([0, 1))$ ($1 < p < \infty$), deduced from $L^p([0, 1])$ via
`volume.restrict (Set.Ico 0 1) = volume.restrict (Set.Icc 0 1)`. -/
@[megatheorem_corollary] theorem IsMonotone.coe_nnnormProjBound_eq_choiConstant_Ico (hp1 : 1 < p)
    (hp : p ≠ ⊤) (hb : IsMonotone b) : (b.nnNormProjBound : ℝ) = choiConstant p.toReal := by
  have hmeas := volume_restrict_Ico_eq_Icc
  revert b hb
  rw [hmeas]
  intro b hb
  exact hb.coe_nnnormProjBound_eq_choiConstant_Icc hp1 hp

/-- Midpoint upper bound `(b.nnNormProjBound : ℝ) ≤ p* / 2` on $L^p([0, 1))$ ($1 < p < \infty$). -/
@[megatheorem_corollary] theorem IsMonotone.coe_nnnormProjBound_le_half_max_Ico (hp1 : 1 < p)
    (hp : p ≠ ⊤) (hb : IsMonotone b) :
    (b.nnNormProjBound : ℝ) ≤ max p.toReal (p.toReal / (p.toReal - 1)) / 2 :=
  hb.coe_nnnormProjBound_le_half_max hp1 hp

/-- Strict midpoint improvement `(b.nnNormProjBound : ℝ) < p* / 2` on $L^p([0, 1))$ for
$1 < p < \infty$, $p \neq 2$. -/
@[megatheorem_corollary] theorem IsMonotone.coe_nnnormProjBound_lt_half_max_Ico (hp1 : 1 < p)
    (hp : p ≠ ⊤) (hp2 : p ≠ 2) (hb : IsMonotone b) :
    (b.nnNormProjBound : ℝ) < max p.toReal (p.toReal / (p.toReal - 1)) / 2 :=
  hb.coe_nnnormProjBound_lt_half_max hp1 hp hp2

/-- Any two monotone unconditional Schauder bases of $L^p([0, 1))$ ($1 < p < \infty$) have equal
`nnNormProjBound`. -/
@[megatheorem_corollary] theorem IsMonotone.nnnormProjBound_eq_Ico (hp1 : 1 < p) (hp : p ≠ ⊤)
    {b' : UnconditionalSchauderBasis ℕ ℝ (Lp ℝ p (volume.restrict (Set.Ico (0 : ℝ) 1)))}
    (hb : IsMonotone b) (hb' : IsMonotone b') : b.nnNormProjBound = b'.nnNormProjBound :=
  NNReal.eq ((hb.coe_nnnormProjBound_eq_choiConstant_Ico hp1 hp).trans
    (hb'.coe_nnnormProjBound_eq_choiConstant_Ico hp1 hp).symm)

/-- Two-sided $O((p^*)^{-2})$ asymptotic approximation on $L^p([0, 1))$ ($1 < p < \infty$). -/
@[megatheorem_corollary]
theorem IsMonotone.abs_coe_nnnormProjBound_sub_choiSuppressionApprox_le_Ico (hp1 : 1 < p)
    (hp : p ≠ ⊤) (hb : IsMonotone b) :
    |(b.nnNormProjBound : ℝ) - choiSuppressionApprox p.toReal| ≤
      choiRemainderBound / (max p.toReal (p.toReal / (p.toReal - 1))) ^ 2 :=
  (hb.coe_nnnormProjBound_eq_choiConstant_Ico hp1 hp).symm ▸
    abs_choiConstant_sub_choiSuppressionApprox_le (one_lt_toReal_of_one_lt hp1 hp)

/-- Sign-multiplier lower bound `2 * choiConstant p.toReal - 1 ≤ K` on $L^p([0, 1))$
($1 < p < \infty$). -/
@[megatheorem_corollary] theorem IsMonotone.two_mul_choiConstant_sub_one_le_Ico (hp1 : 1 < p)
    (hp : p ≠ ⊤) (hb : IsMonotone b) {K : ℝ} (hK : 1 ≤ K)
    (hsign : ∀ (N : ℕ) (ε : ℕ → ℝ), (∀ n, ε n = 1 ∨ ε n = -1) → ∀ x,
      ‖∑ n ∈ Finset.range N, ε n • (b.coord n x • b n)‖ ≤
        K * ‖∑ n ∈ Finset.range N, b.coord n x • b n‖) :
    2 * choiConstant p.toReal - 1 ≤ K :=
  (hb.coe_nnnormProjBound_eq_choiConstant_Ico hp1 hp) ▸
    two_mul_coe_nnnormProjBound_sub_one_le_of_norm_sum_sign_le b hK hsign

/-- Explicit asymptotic sign-multiplier lower bound on $L^p([0, 1))$ ($1 < p < \infty$). -/
@[megatheorem_corollary] theorem IsMonotone.sign_multiplier_lower_bound_Ico (hp1 : 1 < p)
    (hp : p ≠ ⊤) (hb : IsMonotone b) {K : ℝ} (hK : 1 ≤ K)
    (hsign : ∀ (N : ℕ) (ε : ℕ → ℝ), (∀ n, ε n = 1 ∨ ε n = -1) → ∀ x,
      ‖∑ n ∈ Finset.range N, ε n • (b.coord n x • b n)‖ ≤
        K * ‖∑ n ∈ Finset.range N, b.coord n x • b n‖) :
    max p.toReal (p.toReal / (p.toReal - 1)) - 1 + 2 * choiAlpha1 +
        2 * choiAlpha2 / max p.toReal (p.toReal / (p.toReal - 1)) -
        2 * choiRemainderBound / (max p.toReal (p.toReal / (p.toReal - 1))) ^ 2 ≤ K :=
  (max_sub_one_add_le_two_mul_choiConstant_sub_one (one_lt_toReal_of_one_lt hp1 hp)).trans
    (hb.two_mul_choiConstant_sub_one_le_Ico hp1 hp hK hsign)

end UnitIntervalIco

section RealExponent

variable {r : ℝ} [Fact (1 ≤ ENNReal.ofReal r)]

/-- Real-exponent universal upper bound on `Lp ℝ (ENNReal.ofReal r) μ` for `r > 1`. -/
@[megatheorem_corollary] theorem IsMonotone.coe_nnnormProjBound_le_choiConstant_ofReal
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} (hr : 1 < r)
    {b : UnconditionalSchauderBasis ℕ ℝ (Lp ℝ (ENNReal.ofReal r) μ)} (hb : IsMonotone b) :
    (b.nnNormProjBound : ℝ) ≤ choiConstant r := by
  simpa only [ENNReal.toReal_ofReal (zero_le_one.trans hr.le)] using
    hb.coe_nnnormProjBound_le_choiConstant (ENNReal.one_lt_ofReal.2 hr) ENNReal.ofReal_ne_top

/-- Real-exponent exact attainment on $L^r([0, 1])$ ($r > 1$). -/
@[megatheorem_corollary] theorem IsMonotone.coe_nnnormProjBound_eq_choiConstant_Icc_ofReal
    (hr : 1 < r) {b : UnconditionalSchauderBasis ℕ ℝ
      (Lp ℝ (ENNReal.ofReal r) (volume.restrict (Set.Icc (0 : ℝ) 1)))}
    (hb : IsMonotone b) : (b.nnNormProjBound : ℝ) = choiConstant r := by
  simpa only [ENNReal.toReal_ofReal (zero_le_one.trans hr.le)] using
    hb.coe_nnnormProjBound_eq_choiConstant_Icc (ENNReal.one_lt_ofReal.2 hr) ENNReal.ofReal_ne_top

/-- Real-exponent exact attainment on $L^r([0, 1))$ ($r > 1$). -/
@[megatheorem_corollary] theorem IsMonotone.coe_nnnormProjBound_eq_choiConstant_Ico_ofReal
    (hr : 1 < r) {b : UnconditionalSchauderBasis ℕ ℝ
      (Lp ℝ (ENNReal.ofReal r) (volume.restrict (Set.Ico (0 : ℝ) 1)))}
    (hb : IsMonotone b) : (b.nnNormProjBound : ℝ) = choiConstant r := by
  simpa only [ENNReal.toReal_ofReal (zero_le_one.trans hr.le)] using
    hb.coe_nnnormProjBound_eq_choiConstant_Ico (ENNReal.one_lt_ofReal.2 hr) ENNReal.ofReal_ne_top

end RealExponent

section ExistentialAsymptotics

/-- Constant-free two-sided asymptotics, strict midpoint improvement, and basis invariance for
monotone unconditional Schauder bases of $L^p([0, 1])$ ($1 < p < \infty$). -/
@[megatheorem_corollary] theorem exists_monotone_suppression_asymptotics_Icc :
    ∃ M : ℝ, 0 < M ∧ ∀ (p : ℝ≥0∞) [Fact (1 ≤ p)], 1 < p → p ≠ ⊤ →
      ∀ (b : UnconditionalSchauderBasis ℕ ℝ (Lp ℝ p (volume.restrict (Set.Icc (0 : ℝ) 1)))),
        IsMonotone b → 1 ≤ (b.nnNormProjBound : ℝ) ∧
          (b.nnNormProjBound : ℝ) ≤ max p.toReal (p.toReal / (p.toReal - 1)) / 2 ∧
          (p = 2 → (b.nnNormProjBound : ℝ) = 1) ∧
          (p ≠ 2 → (b.nnNormProjBound : ℝ) < max p.toReal (p.toReal / (p.toReal - 1)) / 2) ∧
          (∀ b' : UnconditionalSchauderBasis ℕ ℝ (Lp ℝ p (volume.restrict (Set.Icc (0 : ℝ) 1))),
            IsMonotone b' → b.nnNormProjBound = b'.nnNormProjBound) ∧
          |(b.nnNormProjBound : ℝ) - choiSuppressionApprox p.toReal| ≤
            M / (max p.toReal (p.toReal / (p.toReal - 1))) ^ 2 :=
  ⟨choiRemainderBound, choiRemainderBound_pos, fun _ _ hp1 hp b hb ↦
    ⟨one_le_coe_nnnormProjBound b, hb.coe_nnnormProjBound_le_half_max_Icc hp1 hp,
     fun hp2 ↦ by rw [hb.coe_nnnormProjBound_eq_choiConstant_Icc hp1 hp, hp2,
       ENNReal.toReal_ofNat, choiConstant_two],
     fun hp2 ↦ hb.coe_nnnormProjBound_lt_half_max_Icc hp1 hp hp2,
     fun _ hb' ↦ hb.nnnormProjBound_eq_Icc hp1 hp hb',
     hb.abs_coe_nnnormProjBound_sub_choiSuppressionApprox_le_Icc hp1 hp⟩⟩

/-- Constant-free two-sided asymptotics, strict midpoint improvement, and basis invariance for
monotone unconditional Schauder bases of $L^p([0, 1))$ ($1 < p < \infty$). -/
@[megatheorem_corollary] theorem exists_monotone_suppression_asymptotics_Ico :
    ∃ M : ℝ, 0 < M ∧ ∀ (p : ℝ≥0∞) [Fact (1 ≤ p)], 1 < p → p ≠ ⊤ →
      ∀ (b : UnconditionalSchauderBasis ℕ ℝ (Lp ℝ p (volume.restrict (Set.Ico (0 : ℝ) 1)))),
        IsMonotone b → 1 ≤ (b.nnNormProjBound : ℝ) ∧
          (b.nnNormProjBound : ℝ) ≤ max p.toReal (p.toReal / (p.toReal - 1)) / 2 ∧
          (p = 2 → (b.nnNormProjBound : ℝ) = 1) ∧
          (p ≠ 2 → (b.nnNormProjBound : ℝ) < max p.toReal (p.toReal / (p.toReal - 1)) / 2) ∧
          (∀ b' : UnconditionalSchauderBasis ℕ ℝ (Lp ℝ p (volume.restrict (Set.Ico (0 : ℝ) 1))),
            IsMonotone b' → b.nnNormProjBound = b'.nnNormProjBound) ∧
          |(b.nnNormProjBound : ℝ) - choiSuppressionApprox p.toReal| ≤
            M / (max p.toReal (p.toReal / (p.toReal - 1))) ^ 2 :=
  ⟨choiRemainderBound, choiRemainderBound_pos, fun _ _ hp1 hp b hb ↦
    ⟨one_le_coe_nnnormProjBound b, hb.coe_nnnormProjBound_le_half_max_Ico hp1 hp,
     fun hp2 ↦ by rw [hb.coe_nnnormProjBound_eq_choiConstant_Ico hp1 hp, hp2,
       ENNReal.toReal_ofNat, choiConstant_two],
     fun hp2 ↦ hb.coe_nnnormProjBound_lt_half_max_Ico hp1 hp hp2,
     fun _ hb' ↦ hb.nnnormProjBound_eq_Ico hp1 hp hb',
     hb.abs_coe_nnnormProjBound_sub_choiSuppressionApprox_le_Ico hp1 hp⟩⟩

end ExistentialAsymptotics

end PaperLib.Analysis.Normed.MonotoneBasisSuppression
