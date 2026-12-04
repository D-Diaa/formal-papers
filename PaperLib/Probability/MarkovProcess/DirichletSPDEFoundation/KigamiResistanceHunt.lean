/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.MarkovProcess.DirichletHunt.HuntMarkovProperties
public import PaperLib.Probability.MarkovProcess.DirichletHunt.RationalTransition
public import PaperLib.Probability.MarkovProcess.DirichletSPDEFoundation.CompactResistanceFeller

import PaperLib.Probability.MarkovProcess.DirichletHunt.CadlagFiltration
import PaperLib.Probability.MarkovProcess.DirichletHunt.CadlagRegularization
import PaperLib.Probability.MarkovProcess.DirichletHunt.OnePointTopology
import PaperLib.Probability.MarkovProcess.DirichletHunt.RegularCoreNest
import PaperLib.Probability.MarkovProcess.DirichletHunt.SemigroupRegularity
import PaperLib.Probability.MarkovProcess.DirichletSPDEFoundation.HuntMarkovExtension
import PaperLib.Probability.SkorokhodSpace.Eval
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Measure.GiryMonad

/-!
# Existence of the Resistance Hunt Process on Compact Kigami Resistance Spaces

Constructs the canonical strong-Markov Hunt process family `P : K → Measure (SkorokhodSpace K)`
associated with a compact Kigami resistance metric space `(K, d)` and finite full-support Borel
measure `μ` unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`), proving `PaperLib.Analysis.exists_isResistanceHuntFamily` (and thereby verifying
the Kigami–Fukushima existence theorem without auxiliary axioms):

1. **Resolvent form identity and continuous `α G_α u` approximants**: relates
   `kigamiDirichletForm.form` on continuous resolvents to `kigamiResistanceENNReal` and passes
   `lam • ℰ.resolvent hlam u` for arbitrary `u ∈ ℰ.domain` to uniform continuous representatives
   via Sobolev oscillation bounds and completeness of `C(K, ℝ)`.
2. **Uniform positive singleton capacity and absence of nonempty polar sets**: combines the uniform
   `L∞` domination `‖w_n‖_∞² ≤ C₁ ℰ₁(u, u)` with strong resolvent continuity `lam R_lam u → u` in
   `L²(μ)` to prove `c₀ ≤ ℰ.cap {x}` uniformly over `x : K` for a positive constant `c₀ > 0`, so
   every polar set is empty and every `RegularCoreNest` eventually vanishes (`nest k₀ = ∅`).
3. **Laplace-resolvent identification, conservativity, and strong Markov transfer**: matches the
   Feller-Dirichlet Hunt transition Laplace transform to `kigamiResolventMap`, deduces zero
   cemetery mass `huntTransition rts t (OnePoint.some x) {OnePoint.infty} = 0` for all `t ≥ 0`
   (hence almost-sure absorption avoidance on `CadlagAbsorbedPath K`), projects paths continuously
   onto `SkorokhodSpace K`, and transfers `huntProb_strong_markov_finDimRect` via
   `ext_measure_skorokhodSpace_of_finDimRect` to establish `IsResistanceHuntFamily μ P`.

## Main results

- `PaperLib.Analysis.kigamiDirichletForm_resolvent_form_self`: form-energy equality on
  resolvent functions without unfolding `kigamiDirichletForm`.
- `PaperLib.Analysis.exists_continuous_smul_resolvent_of_domain`: continuous finite-energy
  representatives for `lam • ℰ.resolvent hlam u` (`u ∈ ℰ.domain`).
- `PaperLib.Analysis.exists_pos_le_cap_singleton_kigamiDirichletForm`: uniform strictly positive
  lower capacity bound on singletons.
- `PaperLib.Analysis.isEmpty_of_isPolarZero_kigamiDirichletForm`: every polar set is empty.
- `PaperLib.Analysis.huntTransition_laplace_eq_kigamiResolventMap`: exact pointwise Laplace
  transform identity for all `g : C(K, ℝ)` and all real `α > 0`.
- `PaperLib.Analysis.huntTransition_infty_eq_zero_of_kigami`: conservativity of the Hunt process.
- `PaperLib.Analysis.exists_isResistanceHuntFamily`: unconditional existence of an
  `IsResistanceHuntFamily μ P` under standard Lean axioms.

## References

- J. Kigami, *Resistance Forms, Quasisymmetric Maps and Heat Kernel Estimates*, Mem. Amer. Math.
  Soc. **216** (2012), No. 1015, §6, Corollary 6.4, DOI `10.1090/S0065-9266-2011-00632-5`.
- M. Fukushima, Y. Oshima, and M. Takeda, *Dirichlet Forms and Symmetric Markov Processes*,
  2nd ed., De Gruyter Studies in Mathematics 19, 2011, Theorem 7.2.1,
  DOI `10.1515/9783110218091`.
-/

public section

noncomputable section

open Analysis Filter MeasureTheory Metric PaperLib ProbabilityTheory
open ProbabilityTheory.SkorokhodSpace ProbabilityTheory.SymmetricDirichletForm
open Set Topology
open scoped BigOperators CompactlySupported ENNReal InnerProductSpace NNReal Topology
open scoped ZeroAtInfty

namespace PaperLib.Analysis

/-! ### 1. Resolvent Energy Identity and Continuous Approximants on `ℰ.domain` -/

section ResolventEnergyAndApproximation

private lemma l2_inner_continuousMap {K : Type*} [TopologicalSpace K] [CompactSpace K]
    [MeasurableSpace K] [BorelSpace K] (μ : Measure K) [IsFiniteMeasure μ]
    (a b : C(K, ℝ)) :
    ⟪ContinuousMap.toLp 2 μ ℝ a, ContinuousMap.toLp 2 μ ℝ b⟫_ℝ = ∫ x, a x * b x ∂μ := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) μ a,
    ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) μ b] with x ha hb
  simp only [RCLike.inner_apply, conj_trivial, ha, hb, mul_comm]

private lemma integrable_continuous_compact {K : Type*} [TopologicalSpace K] [CompactSpace K]
    [MeasurableSpace K] [OpensMeasurableSpace K] {μ : Measure K} [IsFiniteMeasure μ]
    {f : K → ℝ} (hf : Continuous f) :
    Integrable f μ :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private lemma lp_norm_sq_continuousMap {K : Type*} [TopologicalSpace K] [CompactSpace K]
    [MeasurableSpace K] [BorelSpace K] (μ : Measure K) [IsFiniteMeasure μ]
    (f : C(K, ℝ)) :
    ‖ContinuousMap.toLp 2 μ ℝ f‖ ^ 2 = ∫ x, (f x) ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, l2_inner_continuousMap]
  congr 1; ext x; ring

/-- Equality between the abstract Dirichlet form energy `(kigamiDirichletForm μ hd).form`
evaluated on a continuous resolvent and the supremum trace resistance energy
`kigamiResistanceENNReal` of `kigamiResolventMap μ hd hα g`. -/
theorem kigamiDirichletForm_resolvent_form_self
    {K : Type*} [MetricSpace K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
    (μ : Measure K) [IsFiniteMeasure μ] [μ.IsOpenPosMeasure]
    (hd : IsKigamiResistanceMetric (dist : K → K → ℝ))
    {α : ℝ} (hα : 0 < α) (g : C(K, ℝ)) :
    (kigamiDirichletForm μ hd).form
        ((kigamiDirichletForm μ hd).resolvent hα (ContinuousMap.toLp 2 μ ℝ g))
        ((kigamiDirichletForm μ hd).resolvent hα (ContinuousMap.toLp 2 μ ℝ g)) =
      (kigamiResistanceENNReal (dist : K → K → ℝ) (kigamiResolventMap μ hd hα g)).toReal := by
  let ℰ := kigamiDirichletForm μ hd
  let gLp : Lp ℝ 2 μ := ContinuousMap.toLp 2 μ ℝ g
  let u : ℰ.domain := ℰ.resolvent hα gLp
  let rg : C(K, ℝ) := kigamiResolventMap μ hd hα g
  have hu_eq : (u : Lp ℝ 2 μ) = ContinuousMap.toLp 2 μ ℝ rg :=
    (kigamiResolventMap_toLp_eq μ hd hα g).symm
  have h1 := ℰ.resolvent_inner_eq hα gLp u
  rw [hu_eq, l2_inner_continuousMap, l2_inner_continuousMap] at h1
  have h2 := kigamiResolventMap_eulerLagrange μ hd hα g (kigamiResolventMap_energy_lt_top μ hd hα g)
  rw [kigamiPolarizedEnergy_self] at h2
  linarith

private lemma form_smul_resolvent_eq_inner {E : Type*} [MeasurableSpace E] {m : Measure E}
    (ℰ : SymmetricDirichletForm m) {lam : ℝ} (hlam : 0 < lam) (f : Lp ℝ 2 m) :
    ℰ.form (lam • ℰ.resolvent hlam f) (lam • ℰ.resolvent hlam f) =
      lam * ⟪f, ((lam • ℰ.resolvent hlam f : ℰ.domain) : Lp ℝ 2 m)⟫_ℝ -
        lam * ‖((lam • ℰ.resolvent hlam f : ℰ.domain) : Lp ℝ 2 m)‖ ^ 2 := by
  have h1 := ℰ.resolvent_inner_eq hlam f (lam • ℰ.resolvent hlam f)
  have hsym : ℰ.form (ℰ.resolvent hlam f) (lam • ℰ.resolvent hlam f) =
      lam * ℰ.form (ℰ.resolvent hlam f) (ℰ.resolvent hlam f) := by
    rw [map_smul, smul_eq_mul]
  have hform : ℰ.form (lam • ℰ.resolvent hlam f) (lam • ℰ.resolvent hlam f) =
      lam * (lam * ℰ.form (ℰ.resolvent hlam f) (ℰ.resolvent hlam f)) := by
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
  have hinner1 : ⟪(ℰ.resolvent hlam f : Lp ℝ 2 m),
        ((lam • ℰ.resolvent hlam f : ℰ.domain) : Lp ℝ 2 m)⟫_ℝ =
      lam * ‖(ℰ.resolvent hlam f : Lp ℝ 2 m)‖ ^ 2 := by
    rw [SetLike.val_smul, real_inner_smul_right, real_inner_self_eq_norm_sq]
  have hnorm : ‖((lam • ℰ.resolvent hlam f : ℰ.domain) : Lp ℝ 2 m)‖ ^ 2 =
      lam ^ 2 * ‖(ℰ.resolvent hlam f : Lp ℝ 2 m)‖ ^ 2 := by
    rw [SetLike.val_smul, norm_smul, Real.norm_eq_abs, abs_of_pos hlam, mul_pow]
  have hinner2 : ⟪f, ((lam • ℰ.resolvent hlam f : ℰ.domain) : Lp ℝ 2 m)⟫_ℝ =
      lam * ⟪f, (ℰ.resolvent hlam f : Lp ℝ 2 m)⟫_ℝ := by
    rw [SetLike.val_smul, real_inner_smul_right]
  nlinarith

private lemma form_smul_resolvent_le_mul_norm_sq {E : Type*} [MeasurableSpace E] {m : Measure E}
    (ℰ : SymmetricDirichletForm m) {lam : ℝ} (hlam : 0 < lam) (f : Lp ℝ 2 m) :
    ℰ.form (lam • ℰ.resolvent hlam f) (lam • ℰ.resolvent hlam f) ≤ lam * ‖f‖ ^ 2 := by
  rw [form_smul_resolvent_eq_inner ℰ hlam f]
  have hnorm_le : ‖((lam • ℰ.resolvent hlam f : ℰ.domain) : Lp ℝ 2 m)‖ ≤ ‖f‖ := by
    rw [SetLike.val_smul, norm_smul, Real.norm_eq_abs, abs_of_pos hlam]
    exact ℰ.norm_resolvent_le hlam f
  have hcs := abs_real_inner_le_norm f ((lam • ℰ.resolvent hlam f : ℰ.domain) : Lp ℝ 2 m)
  have h1 : ⟪f, ((lam • ℰ.resolvent hlam f : ℰ.domain) : Lp ℝ 2 m)⟫_ℝ ≤ ‖f‖ ^ 2 :=
    (le_abs_self _).trans (hcs.trans (by
      rw [sq]; exact mul_le_mul_of_nonneg_left hnorm_le (norm_nonneg _)))
  have h2 : 0 ≤ lam * ‖((lam • ℰ.resolvent hlam f : ℰ.domain) : Lp ℝ 2 m)‖ ^ 2 :=
    mul_nonneg hlam.le (sq_nonneg _)
  nlinarith

/-- For every `u ∈ (kigamiDirichletForm μ hd).domain` and every `lam > 0`, the scaled `L²`
resolvent `lam • ℰ.resolvent hlam u` admits a continuous representative `w ∈ C(K, ℝ)` whose
Kigami resistance energy is bounded by `ℰ.form u u` and whose `L²` norm is bounded by `‖u‖`. -/
theorem exists_continuous_smul_resolvent_of_domain
    {K : Type*} [MetricSpace K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
    (μ : Measure K) [IsFiniteMeasure μ] [μ.IsOpenPosMeasure]
    (hd : IsKigamiResistanceMetric (dist : K → K → ℝ))
    (u : (kigamiDirichletForm μ hd).domain) {lam : ℝ} (hlam : 0 < lam) :
    ∃ w : C(K, ℝ),
      ((w : K → ℝ) =ᵐ[μ]
        (((lam • (kigamiDirichletForm μ hd).resolvent hlam
          (u : Lp ℝ 2 μ) : (kigamiDirichletForm μ hd).domain) : Lp ℝ 2 μ))) ∧
      kigamiResistanceENNReal (dist : K → K → ℝ) w < ⊤ ∧
      (kigamiResistanceENNReal (dist : K → K → ℝ) w).toReal ≤
        (kigamiDirichletForm μ hd).form u u ∧
      ‖ContinuousMap.toLp 2 μ ℝ w‖ ^ 2 ≤ ‖(u : Lp ℝ 2 μ)‖ ^ 2 := by
  let ℰ := kigamiDirichletForm μ hd
  rcases isEmpty_or_nonempty K with hE | hNE
  · refine ⟨0, ae_of_all _ (fun x ↦ False.elim (hE.false x)), ?_, ?_, ?_⟩
    · rw [ContinuousMap.coe_zero, show (0 : K → ℝ) = fun _ ↦ 0 from rfl,
        kigamiResistanceENNReal_const]
      exact ENNReal.zero_lt_top
    · rw [ContinuousMap.coe_zero, show (0 : K → ℝ) = fun _ ↦ 0 from rfl,
        kigamiResistanceENNReal_const, ENNReal.toReal_zero]
      exact ℰ.isBeurlingDeny.nonneg u
    · simp only [map_zero, norm_zero, zero_pow two_ne_zero]; exact sq_nonneg _
  · have hReg := (SymmetricDirichletForm.isRegular_iff ℰ).mp (kigamiDirichletForm_isRegular μ hd)
    have hex : ∀ n : ℕ, ∃ (v : ℰ.domain) (g : C_c(K, ℝ)),
        (v : K → ℝ) =ᵐ[μ] (g : K → ℝ) ∧ ℰ.innerOne (v - u) (v - u) < ((n : ℝ) + 1)⁻¹ :=
      fun n ↦ hReg.1 u ((n : ℝ) + 1)⁻¹ (by positivity)
    choose v_seq g_seq hv_ae hv_en using hex
    let f_seq : ℕ → C(K, ℝ) := fun n ↦ (g_seq n).toContinuousMap
    have hf_toLp : ∀ n : ℕ, ContinuousMap.toLp 2 μ ℝ (f_seq n) = (v_seq n : Lp ℝ 2 μ) :=
      fun n ↦ Lp.ext ((ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) μ _).trans (hv_ae n).symm)
    have hf_tend : Tendsto (fun n ↦ ContinuousMap.toLp 2 μ ℝ (f_seq n)) atTop
        (𝓝 (u : Lp ℝ 2 μ)) := by
      rw [tendsto_iff_norm_sub_tendsto_zero, Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt (mul_pos hε hε)
      refine ⟨N, fun n hn ↦ ?_⟩
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _), hf_toLp n]
      have hsq : ‖(v_seq n : Lp ℝ 2 μ) - (u : Lp ℝ 2 μ)‖ ^ 2 < ε ^ 2 := by
        calc ‖(v_seq n : Lp ℝ 2 μ) - (u : Lp ℝ 2 μ)‖ ^ 2
            = ‖((v_seq n - u : ℰ.domain) : Lp ℝ 2 μ)‖ ^ 2 := rfl
          _ ≤ ℰ.innerOne (v_seq n - u) (v_seq n - u) := ℰ.lp_norm_sq_le_innerOne _
          _ < ((n : ℝ) + 1)⁻¹ := hv_en n
          _ ≤ 1 / ((N : ℝ) + 1) := by
              rw [one_div]; exact inv_anti₀ (by positivity) (by exact_mod_cast Nat.succ_le_succ hn)
          _ < ε * ε := hN
          _ = ε ^ 2 := (sq ε).symm
      exact (sq_lt_sq₀ (norm_nonneg _) hε.le).mp hsq
    let w_seq : ℕ → C(K, ℝ) := fun n ↦ lam • kigamiResolventMap μ hd hlam (f_seq n)
    have hw_toLp : ∀ n : ℕ, ContinuousMap.toLp 2 μ ℝ (w_seq n) =
        ((lam • ℰ.resolvent hlam (ContinuousMap.toLp 2 μ ℝ (f_seq n)) : ℰ.domain) :
          Lp ℝ 2 μ) := fun n ↦ by
      rw [show w_seq n = lam • kigamiResolventMap μ hd hlam (f_seq n) from rfl, map_smul,
        kigamiResolventMap_toLp_eq μ hd hlam (f_seq n), SetLike.val_smul]
    have hw_en : ∀ n : ℕ, kigamiResistanceENNReal (dist : K → K → ℝ) (w_seq n) =
        ENNReal.ofReal (ℰ.form (lam • ℰ.resolvent hlam (ContinuousMap.toLp 2 μ ℝ (f_seq n)))
          (lam • ℰ.resolvent hlam (ContinuousMap.toLp 2 μ ℝ (f_seq n)))) := fun n ↦ by
      have hfin_r : kigamiResistanceENNReal (dist : K → K → ℝ)
          (kigamiResolventMap μ hd hlam (f_seq n)) < ⊤ :=
        kigamiResolventMap_energy_lt_top μ hd hlam (f_seq n)
      have hfin_w : kigamiResistanceENNReal (dist : K → K → ℝ) (w_seq n) < ⊤ := by
        dsimp only [w_seq]
        rw [ContinuousMap.coe_smul, kigamiResistanceENNReal_smul]
        exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin_r
      rw [← ENNReal.ofReal_toReal hfin_w.ne]
      congr 1
      have hform_smul :
          ℰ.form (lam • ℰ.resolvent hlam (ContinuousMap.toLp 2 μ ℝ (f_seq n)))
              (lam • ℰ.resolvent hlam (ContinuousMap.toLp 2 μ ℝ (f_seq n))) =
            lam ^ 2 * ℰ.form (ℰ.resolvent hlam (ContinuousMap.toLp 2 μ ℝ (f_seq n)))
              (ℰ.resolvent hlam (ContinuousMap.toLp 2 μ ℝ (f_seq n))) := by
        simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
        ring
      dsimp only [w_seq]
      rw [ContinuousMap.coe_smul, kigamiResistanceENNReal_smul,
        ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg lam),
        ← kigamiDirichletForm_resolvent_form_self μ hd hlam (f_seq n), hform_smul]
    have hw_diff : ∀ m n : ℕ,
        w_seq m - w_seq n = lam • kigamiResolventMap μ hd hlam (f_seq m - f_seq n) := fun m n ↦ by
      dsimp only [w_seq]
      rw [kigamiResolventMap_sub, smul_sub]
    have hw_diff_fin : ∀ m n : ℕ,
        kigamiResistanceENNReal (dist : K → K → ℝ) (w_seq m - w_seq n) < ⊤ := fun m n ↦ by
      have hcoe : (w_seq m : K → ℝ) - (w_seq n : K → ℝ) =
          lam • (kigamiResolventMap μ hd hlam (f_seq m - f_seq n) : K → ℝ) := by
        rw [← ContinuousMap.coe_sub, hw_diff m n, ContinuousMap.coe_smul]
      rw [hcoe, kigamiResistanceENNReal_smul]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        (kigamiResolventMap_energy_lt_top μ hd hlam (f_seq m - f_seq n))
    have hw_diff_en : ∀ m n : ℕ,
        (kigamiResistanceENNReal (dist : K → K → ℝ) (w_seq m - w_seq n)).toReal ≤
          lam * ‖ContinuousMap.toLp 2 μ ℝ (f_seq m) - ContinuousMap.toLp 2 μ ℝ (f_seq n)‖ ^ 2 :=
      fun m n ↦ by
        have hcoe : (w_seq m : K → ℝ) - (w_seq n : K → ℝ) =
            lam • (kigamiResolventMap μ hd hlam (f_seq m - f_seq n) : K → ℝ) := by
          rw [← ContinuousMap.coe_sub, hw_diff m n, ContinuousMap.coe_smul]
        have hform_smul :
            ℰ.form (lam • ℰ.resolvent hlam (ContinuousMap.toLp 2 μ ℝ (f_seq m - f_seq n)))
                (lam • ℰ.resolvent hlam (ContinuousMap.toLp 2 μ ℝ (f_seq m - f_seq n))) =
              lam ^ 2 * ℰ.form (ℰ.resolvent hlam (ContinuousMap.toLp 2 μ ℝ (f_seq m - f_seq n)))
                (ℰ.resolvent hlam (ContinuousMap.toLp 2 μ ℝ (f_seq m - f_seq n))) := by
          simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
          ring
        rw [hcoe, kigamiResistanceENNReal_smul, ENNReal.toReal_mul,
          ENNReal.toReal_ofReal (sq_nonneg lam),
          ← kigamiDirichletForm_resolvent_form_self μ hd hlam (f_seq m - f_seq n),
          ← hform_smul, map_sub]
        exact form_smul_resolvent_le_mul_norm_sq ℰ hlam _
    have hw_diff_lp : ∀ m n : ℕ,
        ‖ContinuousMap.toLp 2 μ ℝ (w_seq m - w_seq n)‖ ^ 2 ≤
          ‖ContinuousMap.toLp 2 μ ℝ (f_seq m) - ContinuousMap.toLp 2 μ ℝ (f_seq n)‖ ^ 2 :=
      fun m n ↦ by
        rw [map_sub, hw_toLp m, hw_toLp n, ← Submodule.coe_sub, ← smul_sub, ← map_sub,
          SetLike.val_smul, norm_smul, Real.norm_eq_abs, abs_of_pos hlam]
        have hle := ℰ.norm_resolvent_le hlam
          (ContinuousMap.toLp 2 μ ℝ (f_seq m) - ContinuousMap.toLp 2 μ ℝ (f_seq n))
        exact pow_le_pow_left₀ (by positivity) hle 2
    obtain ⟨D, hD0, hD⟩ :=
      (Metric.isBounded_iff_exists_ge (0 : ℝ)).mp
        (isCompact_univ : IsCompact (univ : Set K)).isBounded
    have hμ_pos : 0 < μ.real Set.univ :=
      ENNReal.toReal_pos (isOpen_univ.measure_pos μ Set.univ_nonempty).ne'
        (measure_ne_top μ Set.univ)
    let C₀ : ℝ := max (2 * D) (2 / μ.real Set.univ)
    have hC₀ : 0 < C₀ := lt_of_lt_of_le (div_pos two_pos hμ_pos) (le_max_right _ _)
    have hpt_bound : ∀ m n : ℕ, ∀ x : K,
        (w_seq m x - w_seq n x) ^ 2 ≤
          C₀ * (‖ContinuousMap.toLp 2 μ ℝ (w_seq m - w_seq n)‖ ^ 2 +
            (kigamiResistanceENNReal (dist : K → K → ℝ) (w_seq m - w_seq n)).toReal) := by
      intro m n x
      have hosc : ∀ y : K,
          (w_seq m x - w_seq n x) ^ 2 ≤
            2 * D * (kigamiResistanceENNReal (dist : K → K → ℝ) (w_seq m - w_seq n)).toReal +
              2 * (w_seq m y - w_seq n y) ^ 2 := fun y ↦ by
        have h1 := IsKigamiResistanceMetric.sq_sub_le_mul_resistance hd (hw_diff_fin m n) x y
        have h2 : dist x y *
            (kigamiResistanceENNReal (dist : K → K → ℝ) (w_seq m - w_seq n)).toReal ≤
            D * (kigamiResistanceENNReal (dist : K → K → ℝ) (w_seq m - w_seq n)).toReal :=
          mul_le_mul_of_nonneg_right (hD (mem_univ x) (mem_univ y)) ENNReal.toReal_nonneg
        change ((w_seq m - w_seq n) x - (w_seq m - w_seq n) y) ^ 2 ≤ _ at h1
        have h1' := h1.trans h2
        have hsq : ((w_seq m - w_seq n) x) ^ 2 ≤
            2 * ((w_seq m - w_seq n) x - (w_seq m - w_seq n) y) ^ 2 +
              2 * ((w_seq m - w_seq n) y) ^ 2 := by
          nlinarith [sq_nonneg (((w_seq m - w_seq n) x - (w_seq m - w_seq n) y) -
            (w_seq m - w_seq n) y)]
        simp only [ContinuousMap.sub_apply] at hsq h1' ⊢
        nlinarith
      have hint_mono := integral_mono (μ := μ) (integrable_const _)
        (integrable_continuous_compact (by fun_prop : Continuous fun y : K ↦
          2 * D * (kigamiResistanceENNReal (dist : K → K → ℝ) (w_seq m - w_seq n)).toReal +
            2 * (w_seq m y - w_seq n y) ^ 2)) hosc
      have hint_L : ∫ _ : K, (w_seq m x - w_seq n x) ^ 2 ∂μ =
          μ.real Set.univ * (w_seq m x - w_seq n x) ^ 2 := by
        rw [integral_const, smul_eq_mul]
      have hint_R :
          (∫ y : K,
              2 * D * (kigamiResistanceENNReal (dist : K → K → ℝ) (w_seq m - w_seq n)).toReal +
                2 * (w_seq m y - w_seq n y) ^ 2 ∂μ) =
            μ.real Set.univ *
              (2 * D *
                (kigamiResistanceENNReal (dist : K → K → ℝ) (w_seq m - w_seq n)).toReal) +
              2 * ‖ContinuousMap.toLp 2 μ ℝ (w_seq m - w_seq n)‖ ^ 2 := by
        rw [integral_add (integrable_const _ (μ := μ))
            (integrable_continuous_compact (by fun_prop : Continuous fun y : K ↦
              2 * (w_seq m y - w_seq n y) ^ 2)),
          integral_const, smul_eq_mul, integral_const_mul]
        simp_rw [← ContinuousMap.sub_apply, lp_norm_sq_continuousMap]
      rw [hint_L, hint_R] at hint_mono
      have hdiv := mul_le_mul_of_nonneg_left hint_mono (inv_nonneg.mpr hμ_pos.le)
      rw [← mul_assoc, inv_mul_cancel₀ hμ_pos.ne', one_mul, mul_add,
        ← mul_assoc _ (μ.real Set.univ) _, inv_mul_cancel₀ hμ_pos.ne', one_mul] at hdiv
      have hK_nn : 0 ≤ (kigamiResistanceENNReal (dist : K → K → ℝ) (w_seq m - w_seq n)).toReal :=
        ENNReal.toReal_nonneg
      have hL_nn : 0 ≤ ‖ContinuousMap.toLp 2 μ ℝ (w_seq m - w_seq n)‖ ^ 2 := sq_nonneg _
      have hdiv2 : (w_seq m x - w_seq n x) ^ 2 ≤
          2 * D * (kigamiResistanceENNReal (dist : K → K → ℝ) (w_seq m - w_seq n)).toReal +
            2 / μ.real Set.univ * ‖ContinuousMap.toLp 2 μ ℝ (w_seq m - w_seq n)‖ ^ 2 := by
        linarith [show (μ.real Set.univ)⁻¹ *
            (2 * ‖ContinuousMap.toLp 2 μ ℝ (w_seq m - w_seq n)‖ ^ 2) =
          2 / μ.real Set.univ * ‖ContinuousMap.toLp 2 μ ℝ (w_seq m - w_seq n)‖ ^ 2 by ring]
      nlinarith [le_max_left (2 * D) (2 / μ.real Set.univ),
        le_max_right (2 * D) (2 / μ.real Set.univ)]
    have hw_cauchy : CauchySeq w_seq := by
      rw [Metric.cauchySeq_iff]
      intro ε hε
      have hfc := Metric.cauchySeq_iff.mp hf_tend.cauchySeq
      let δ : ℝ := Real.sqrt (ε ^ 2 / (C₀ * (1 + lam)))
      have hδ : 0 < δ := Real.sqrt_pos.mpr (div_pos (sq_pos_of_pos hε) (by positivity))
      obtain ⟨N, hN⟩ := hfc δ hδ
      refine ⟨N, fun m hm n hn ↦ ?_⟩
      rw [dist_eq_norm, ContinuousMap.norm_lt_iff _ hε]
      intro x
      have hdist : ‖ContinuousMap.toLp 2 μ ℝ (f_seq m) - ContinuousMap.toLp 2 μ ℝ (f_seq n)‖ ^ 2 <
          ε ^ 2 / (C₀ * (1 + lam)) := by
        have hlt := hN m hm n hn
        rw [dist_eq_norm] at hlt
        have hsq := pow_lt_pow_left₀ hlt (norm_nonneg _) two_ne_zero
        rwa [Real.sq_sqrt (div_nonneg (sq_nonneg ε) (by positivity))] at hsq
      have h1 : (w_seq m x - w_seq n x) ^ 2 < ε ^ 2 := by
        calc (w_seq m x - w_seq n x) ^ 2
            ≤ C₀ * (‖ContinuousMap.toLp 2 μ ℝ (w_seq m - w_seq n)‖ ^ 2 +
                (kigamiResistanceENNReal (dist : K → K → ℝ) (w_seq m - w_seq n)).toReal) :=
              hpt_bound m n x
          _ ≤ C₀ * (‖ContinuousMap.toLp 2 μ ℝ (f_seq m) -
                  ContinuousMap.toLp 2 μ ℝ (f_seq n)‖ ^ 2 +
                lam * ‖ContinuousMap.toLp 2 μ ℝ (f_seq m) -
                  ContinuousMap.toLp 2 μ ℝ (f_seq n)‖ ^ 2) :=
              mul_le_mul_of_nonneg_left (add_le_add (hw_diff_lp m n) (hw_diff_en m n)) hC₀.le
          _ = C₀ * (1 + lam) *
                ‖ContinuousMap.toLp 2 μ ℝ (f_seq m) - ContinuousMap.toLp 2 μ ℝ (f_seq n)‖ ^ 2 := by
              ring
          _ < C₀ * (1 + lam) * (ε ^ 2 / (C₀ * (1 + lam))) :=
              mul_lt_mul_of_pos_left hdist (by positivity)
          _ = ε ^ 2 := mul_div_cancel₀ _ (by positivity)
      simpa only [Real.norm_eq_abs, ContinuousMap.sub_apply] using
        (sq_lt_sq₀ (abs_nonneg _) hε.le).mp (by rwa [sq_abs])
    obtain ⟨w, hw_tend⟩ := cauchySeq_tendsto_of_complete hw_cauchy
    have hw_toLp_tend : Tendsto (fun n ↦ ContinuousMap.toLp 2 μ ℝ (w_seq n)) atTop
        (𝓝 (ContinuousMap.toLp 2 μ ℝ w)) :=
      (ContinuousMap.toLp 2 μ ℝ).continuous.continuousAt.tendsto.comp hw_tend
    have hr_cont : Continuous (fun f : Lp ℝ 2 μ ↦
        ((lam • ℰ.resolvent hlam f : ℰ.domain) : Lp ℝ 2 μ)) := by
      have heq : (fun f : Lp ℝ 2 μ ↦ ((lam • ℰ.resolvent hlam f : ℰ.domain) : Lp ℝ 2 μ)) =
          fun f ↦ lam • ((ℰ.resolvent hlam f : ℰ.domain) : Lp ℝ 2 μ) := funext fun f ↦ rfl
      rw [heq]
      exact ((Submodule.subtypeL ℰ.domain).comp (ℰ.resolvent hlam)).continuous.const_smul lam
    have hw_lp_rhs_tend : Tendsto
        (fun n ↦ ((lam • ℰ.resolvent hlam (ContinuousMap.toLp 2 μ ℝ (f_seq n)) :
          ℰ.domain) : Lp ℝ 2 μ))
        atTop (𝓝 (((lam • ℰ.resolvent hlam (u : Lp ℝ 2 μ) : ℰ.domain) : Lp ℝ 2 μ))) :=
      hr_cont.continuousAt.tendsto.comp hf_tend
    have hw_lp_eq : ContinuousMap.toLp 2 μ ℝ w =
        ((lam • ℰ.resolvent hlam (u : Lp ℝ 2 μ) : ℰ.domain) : Lp ℝ 2 μ) :=
      tendsto_nhds_unique hw_toLp_tend (hw_lp_rhs_tend.congr fun n ↦ (hw_toLp n).symm)
    have hw_ae : (w : K → ℝ) =ᵐ[μ]
        (((lam • ℰ.resolvent hlam (u : Lp ℝ 2 μ) : ℰ.domain) : Lp ℝ 2 μ) : K → ℝ) :=
      (ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) μ w).symm.trans
        (by rw [hw_lp_eq])
    have hw_pt : ∀ x : K, Tendsto (fun n ↦ w_seq n x) atTop (𝓝 (w x)) := fun x ↦
      (ContinuousMap.tendsto_iff_tendstoUniformly.mp hw_tend).tendsto_at x
    have hliminf : kigamiResistanceENNReal (dist : K → K → ℝ) w ≤
        atTop.liminf (fun n ↦ kigamiResistanceENNReal (dist : K → K → ℝ) (w_seq n)) :=
      kigamiResistanceENNReal_liminf_le (dist : K → K → ℝ) hw_pt
    have hE_tend : Tendsto
        (fun n ↦ ℰ.form (lam • ℰ.resolvent hlam (ContinuousMap.toLp 2 μ ℝ (f_seq n)))
          (lam • ℰ.resolvent hlam (ContinuousMap.toLp 2 μ ℝ (f_seq n))))
        atTop
        (𝓝 (ℰ.form (lam • ℰ.resolvent hlam (u : Lp ℝ 2 μ))
          (lam • ℰ.resolvent hlam (u : Lp ℝ 2 μ)))) := by
      simp_rw [form_smul_resolvent_eq_inner ℰ hlam]
      have h1 : Tendsto (fun n ↦ lam * ⟪ContinuousMap.toLp 2 μ ℝ (f_seq n),
            ((lam • ℰ.resolvent hlam (ContinuousMap.toLp 2 μ ℝ (f_seq n)) :
              ℰ.domain) : Lp ℝ 2 μ)⟫_ℝ)
          atTop
          (𝓝 (lam * ⟪(u : Lp ℝ 2 μ),
            ((lam • ℰ.resolvent hlam (u : Lp ℝ 2 μ) : ℰ.domain) : Lp ℝ 2 μ)⟫_ℝ)) :=
        tendsto_const_nhds.mul (hf_tend.inner hw_lp_rhs_tend)
      have h2 : Tendsto (fun n ↦ lam * ‖((lam • ℰ.resolvent hlam
            (ContinuousMap.toLp 2 μ ℝ (f_seq n)) : ℰ.domain) : Lp ℝ 2 μ)‖ ^ 2)
          atTop
          (𝓝 (lam * ‖((lam • ℰ.resolvent hlam (u : Lp ℝ 2 μ) :
            ℰ.domain) : Lp ℝ 2 μ)‖ ^ 2)) :=
        tendsto_const_nhds.mul ((hw_lp_rhs_tend.norm).pow 2)
      exact h1.sub h2
    have hle_eps : ∀ ε : ℝ, 0 < ε →
        kigamiResistanceENNReal (dist : K → K → ℝ) w ≤ ENNReal.ofReal (ℰ.form u u + ε) := by
      intro ε hε
      refine hliminf.trans (Filter.liminf_le_of_le (by isBoundedDefault) ?_)
      intro a ha
      obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp ha
      obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp hE_tend ε hε
      let m := max N₁ N₂
      refine (hN₁ m (le_max_left _ _)).trans ?_
      rw [hw_en m]
      refine ENNReal.ofReal_le_ofReal ?_
      have hdist := Real.dist_eq _ _ ▸ hN₂ m (le_max_right _ _)
      linarith [(abs_lt.mp hdist).2, form_smul_resolvent_le ℰ hlam u]
    have hw_fin : kigamiResistanceENNReal (dist : K → K → ℝ) w < ⊤ :=
      (hle_eps 1 zero_lt_one).trans_lt ENNReal.ofReal_lt_top
    have hw_en_le : (kigamiResistanceENNReal (dist : K → K → ℝ) w).toReal ≤ ℰ.form u u := by
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      have h0 : 0 ≤ ℰ.form u u + ε := add_nonneg (ℰ.isBeurlingDeny.nonneg u) hε.le
      exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hle_eps ε hε)).trans_eq
        (ENNReal.toReal_ofReal h0)
    have hw_norm_le : ‖ContinuousMap.toLp 2 μ ℝ w‖ ^ 2 ≤ ‖(u : Lp ℝ 2 μ)‖ ^ 2 := by
      rw [hw_lp_eq, SetLike.val_smul, norm_smul, Real.norm_eq_abs, abs_of_pos hlam]
      exact pow_le_pow_left₀ (by positivity) (ℰ.norm_resolvent_le hlam (u : Lp ℝ 2 μ)) 2
    exact ⟨w, hw_ae, hw_fin, hw_en_le, hw_norm_le⟩

end ResolventEnergyAndApproximation

/-! ### 2. Uniform Positive Singleton Capacity and Absence of Polar Sets -/

section SingletonCapacity

/-- **Uniform positive singleton capacity**: on any compact Kigami resistance metric space `(K, d)`
with a finite full-support Borel measure `μ`, there exists a constant `c₀ > 0` such that
`c₀ ≤ (kigamiDirichletForm μ hd).cap {x}` for every `x : K`. -/
theorem exists_pos_le_cap_singleton_kigamiDirichletForm
    {K : Type*} [MetricSpace K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
    (μ : Measure K) [IsFiniteMeasure μ] [μ.IsOpenPosMeasure]
    (hd : IsKigamiResistanceMetric (dist : K → K → ℝ)) :
    ∃ c₀ : ℝ≥0∞, 0 < c₀ ∧ ∀ x : K, c₀ ≤ (kigamiDirichletForm μ hd).cap {x} := by
  let ℰ := kigamiDirichletForm μ hd
  rcases isEmpty_or_nonempty K with hE | hNE
  · exact ⟨1, zero_lt_one, fun x ↦ False.elim (hE.false x)⟩
  · obtain ⟨D, hD0, hD⟩ :=
      (Metric.isBounded_iff_exists_ge (0 : ℝ)).mp
        (isCompact_univ : IsCompact (univ : Set K)).isBounded
    have hμ_pos : 0 < μ.real Set.univ :=
      ENNReal.toReal_pos (isOpen_univ.measure_pos μ Set.univ_nonempty).ne'
        (measure_ne_top μ Set.univ)
    let C₁ : ℝ := 2 / μ.real Set.univ + 2 * D
    have hC₁ : 0 < C₁ := by positivity
    let c₀ : ℝ≥0∞ := ENNReal.ofReal C₁⁻¹
    have hc₀ : 0 < c₀ := ENNReal.ofReal_pos.mpr (inv_pos.mpr hC₁)
    refine ⟨c₀, hc₀, fun x ↦ ?_⟩
    rw [ℰ.cap_apply]
    refine le_iInf₂ fun U hU ↦ ?_
    have hU_open : IsOpen U := hU.1
    have hU_ne : U.Nonempty := ⟨x, hU.2 rfl⟩
    rw [ℰ.openCap_apply]
    refine le_iInf₂ fun u hu ↦ ENNReal.ofReal_le_ofReal ?_
    have hex_w : ∀ n : ℕ, ∃ w : C(K, ℝ),
        ((w : K → ℝ) =ᵐ[μ]
          ((( ((n : ℝ) + 1) • ℰ.resolvent (by positivity : (0 : ℝ) < (n : ℝ) + 1)
            (u : Lp ℝ 2 μ) : ℰ.domain) : Lp ℝ 2 μ))) ∧
        kigamiResistanceENNReal (dist : K → K → ℝ) w < ⊤ ∧
        (kigamiResistanceENNReal (dist : K → K → ℝ) w).toReal ≤ ℰ.form u u ∧
        ‖ContinuousMap.toLp 2 μ ℝ w‖ ^ 2 ≤ ‖(u : Lp ℝ 2 μ)‖ ^ 2 := fun n ↦
      exists_continuous_smul_resolvent_of_domain μ hd u (by positivity)
    choose w_seq hw_ae hw_fin hw_en hw_norm using hex_w
    have hw_unif : ∀ n : ℕ, ∀ y : K, (w_seq n y) ^ 2 ≤ C₁ * ℰ.innerOne u u := by
      intro n y
      have hosc : ∀ z : K, (w_seq n y) ^ 2 ≤ 2 * (w_seq n z) ^ 2 + 2 * D * ℰ.form u u := by
        intro z
        have h1 := IsKigamiResistanceMetric.sq_sub_le_mul_resistance hd (hw_fin n) y z
        have h2 : dist y z * (kigamiResistanceENNReal (dist : K → K → ℝ) (w_seq n)).toReal ≤
            D * ℰ.form u u :=
          mul_le_mul (hD (mem_univ y) (mem_univ z)) (hw_en n) ENNReal.toReal_nonneg hD0
        have hsq : (w_seq n y) ^ 2 ≤ 2 * (w_seq n y - w_seq n z) ^ 2 + 2 * (w_seq n z) ^ 2 := by
          nlinarith [sq_nonneg ((w_seq n y - w_seq n z) - w_seq n z)]
        nlinarith [h1.trans h2]
      have hint := integral_mono (μ := μ) (integrable_const _)
        (integrable_continuous_compact (by fun_prop : Continuous fun z : K ↦
          2 * (w_seq n z) ^ 2 + 2 * D * ℰ.form u u)) hosc
      have hint_L : ∫ _ : K, (w_seq n y) ^ 2 ∂μ = μ.real Set.univ * (w_seq n y) ^ 2 := by
        rw [integral_const, smul_eq_mul]
      have hint_R : ∫ z : K, 2 * (w_seq n z) ^ 2 + 2 * D * ℰ.form u u ∂μ =
          2 * ‖ContinuousMap.toLp 2 μ ℝ (w_seq n)‖ ^ 2 +
            μ.real Set.univ * (2 * D * ℰ.form u u) := by
        rw [integral_add
            (integrable_continuous_compact (by fun_prop : Continuous fun z : K ↦
              2 * (w_seq n z) ^ 2))
            (integrable_const _ (μ := μ)),
          integral_const_mul, integral_const, smul_eq_mul, lp_norm_sq_continuousMap]
      rw [hint_L, hint_R] at hint
      have hdiv := mul_le_mul_of_nonneg_left hint (inv_nonneg.mpr hμ_pos.le)
      rw [← mul_assoc, inv_mul_cancel₀ hμ_pos.ne', one_mul, mul_add,
        ← mul_assoc _ (μ.real Set.univ) _, inv_mul_cancel₀ hμ_pos.ne', one_mul] at hdiv
      have hinner_eq : ℰ.innerOne u u = ℰ.form u u + ‖(u : Lp ℝ 2 μ)‖ ^ 2 := by
        rw [ℰ.innerOne_apply, real_inner_self_eq_norm_sq]
      have h_lp_le : ‖ContinuousMap.toLp 2 μ ℝ (w_seq n)‖ ^ 2 ≤ ℰ.innerOne u u :=
        (hw_norm n).trans (ℰ.lp_norm_sq_le_innerOne u)
      have h_form_le : ℰ.form u u ≤ ℰ.innerOne u u := ℰ.form_le_innerOne u
      calc (w_seq n y) ^ 2
          ≤ (μ.real Set.univ)⁻¹ * (2 * ‖ContinuousMap.toLp 2 μ ℝ (w_seq n)‖ ^ 2) +
              2 * D * ℰ.form u u := hdiv
        _ = (2 / μ.real Set.univ) * ‖ContinuousMap.toLp 2 μ ℝ (w_seq n)‖ ^ 2 +
              (2 * D) * ℰ.form u u := by ring
        _ ≤ (2 / μ.real Set.univ) * ℰ.innerOne u u + (2 * D) * ℰ.innerOne u u :=
            add_le_add (mul_le_mul_of_nonneg_left h_lp_le (by positivity))
              (mul_le_mul_of_nonneg_left h_form_le (by positivity))
        _ = C₁ * ℰ.innerOne u u := by dsimp only [C₁]; ring
    have hsc := ℰ.resolvent_strongCont (u : Lp ℝ 2 μ)
    have hsc_nat : Tendsto
        (fun n : ℕ ↦ (( ((n : ℝ) + 1) • ℰ.resolvent (by positivity : (0 : ℝ) < (n : ℝ) + 1)
          (u : Lp ℝ 2 μ) : ℰ.domain) : Lp ℝ 2 μ))
        atTop (𝓝 (u : Lp ℝ 2 μ)) := by
      have hlim : Tendsto
          (fun n : ℕ ↦ if hα : (0 : ℝ) < (n : ℝ) + 1 then
            ((n : ℝ) + 1) • ((ℰ.resolvent hα (u : Lp ℝ 2 μ) : ℰ.domain) : Lp ℝ 2 μ) else 0)
          atTop (𝓝 (u : Lp ℝ 2 μ)) :=
        hsc.comp ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add
          (tendsto_const_nhds (x := (1 : ℝ))))
      refine hlim.congr fun n ↦ ?_
      have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      simp only [hpos, ↓reduceDIte]
      rfl
    have : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
    obtain ⟨ns, _, hns_ae⟩ := (tendstoInMeasure_of_tendsto_Lp hsc_nat).exists_seq_tendsto_ae
    have h_ae_both : ∀ᵐ y ∂μ, (y ∈ U → 1 ≤ ((u : Lp ℝ 2 μ) : K → ℝ) y) ∧
        Tendsto (fun k ↦ w_seq (ns k) y) atTop (𝓝 (((u : Lp ℝ 2 μ) : K → ℝ) y)) := by
      filter_upwards [hu, hns_ae, ae_all_iff.mpr hw_ae] with y hyU hy_lim hy_ae
      refine ⟨hyU, hy_lim.congr fun k ↦ (hy_ae (ns k)).symm⟩
    have h_ex_pt : ∃ y ∈ U, 1 ≤ ((u : Lp ℝ 2 μ) : K → ℝ) y ∧
        Tendsto (fun k ↦ w_seq (ns k) y) atTop (𝓝 (((u : Lp ℝ 2 μ) : K → ℝ) y)) := by
      by_contra h_none
      push Not at h_none
      have hnull : μ U = 0 := by
        refine measure_mono_null (fun y hy ↦ ?_) (ae_iff.mp h_ae_both)
        intro ⟨h1, h2⟩
        exact absurd h2 (h_none y hy (h1 hy))
      exact (hU_open.measure_pos μ hU_ne).ne' hnull
    obtain ⟨y, _, hy1, hy_tend⟩ := h_ex_pt
    have hsq_tend : Tendsto (fun k ↦ (w_seq (ns k) y) ^ 2) atTop
        (𝓝 ((((u : Lp ℝ 2 μ) : K → ℝ) y) ^ 2)) := hy_tend.pow 2
    have h_sq_le : (((u : Lp ℝ 2 μ) : K → ℝ) y) ^ 2 ≤ C₁ * ℰ.innerOne u u :=
      le_of_tendsto hsq_tend (Eventually.of_forall fun k ↦ hw_unif (ns k) y)
    have h_one_le : (1 : ℝ) ≤ C₁ * ℰ.innerOne u u := by
      have h1 : (1 : ℝ) ≤ (((u : Lp ℝ 2 μ) : K → ℝ) y) ^ 2 := by nlinarith
      exact h1.trans h_sq_le
    exact (inv_le_iff_one_le_mul₀' hC₁).mpr h_one_le

/-- On a compact Kigami resistance metric space `(K, d, μ)`, every `kigamiDirichletForm μ hd`-polar
set is empty. -/
theorem isEmpty_of_isPolarZero_kigamiDirichletForm
    {K : Type*} [MetricSpace K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
    (μ : Measure K) [IsFiniteMeasure μ] [μ.IsOpenPosMeasure]
    (hd : IsKigamiResistanceMetric (dist : K → K → ℝ))
    {A : Set K} (hA : (kigamiDirichletForm μ hd).IsPolarZero A) :
    A = ∅ := by
  obtain ⟨c₀, hc₀, hcap⟩ := exists_pos_le_cap_singleton_kigamiDirichletForm μ hd
  rw [Set.eq_empty_iff_forall_notMem]
  intro x hxA
  have hle : c₀ ≤ (kigamiDirichletForm μ hd).cap A :=
    (hcap x).trans ((kigamiDirichletForm μ hd).cap_mono (Set.singleton_subset_iff.mpr hxA))
  rw [((kigamiDirichletForm μ hd).isPolarZero_iff A).mp hA] at hle
  exact (not_le_of_gt hc₀) hle

end SingletonCapacity

/-! ### 3. Laplace Resolvent Identification and Conservativity -/

section LaplaceAndConservativity

private lemma integrableOn_exp_neg_mul_Ioi {α : ℝ} (hα : 0 < α) :
    IntegrableOn (fun t : ℝ ↦ Real.exp (-α * t)) (Set.Ioi 0) ∧
      ∫ t in Set.Ioi (0 : ℝ), Real.exp (-α * t) = α⁻¹ := by
  have hderiv : ∀ t ∈ Set.Ici (0 : ℝ),
      HasDerivAt (fun s : ℝ ↦ -α⁻¹ * Real.exp (-α * s)) (Real.exp (-α * t)) t := fun t _ ↦ by
    have hd := (((hasDerivAt_id t).const_mul (-α)).exp).const_mul (-α⁻¹)
    exact (show -α⁻¹ * (Real.exp (-α * t) * (-α * 1)) = Real.exp (-α * t) by
      field_simp [hα.ne']) ▸ hd
  have hlim : Tendsto (fun s : ℝ ↦ -α⁻¹ * Real.exp (-α * s)) atTop (𝓝 0) := by
    have hneg : Tendsto (fun s : ℝ ↦ -α * s) atTop atBot := by
      simpa only [Function.comp_def, id_eq, neg_mul] using
        tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop hα)
    simpa using (Real.tendsto_exp_atBot.comp hneg).const_mul (-α⁻¹)
  have hi_Ioi : IntegrableOn (fun t : ℝ ↦ Real.exp (-α * t)) (Set.Ioi 0) :=
    integrableOn_Ioi_deriv_of_nonneg
      (hderiv 0 (Set.mem_Ici.mpr le_rfl)).continuousAt.continuousWithinAt
      (fun t ht ↦ hderiv t (Set.mem_Ici.mpr ht.le)) (fun _ _ ↦ (Real.exp_pos _).le) hlim
  refine ⟨hi_Ioi, ?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hi_Ioi hlim]
  simp

private lemma rts_empty_nest_and_exc
    {K : Type*} [MetricSpace K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
    (μ : Measure K) [IsFiniteMeasure μ] [μ.IsOpenPosMeasure]
    (hd : IsKigamiResistanceMetric (dist : K → K → ℝ))
    (rts : RationalTransitionSemigroup (kigamiDirichletForm μ hd)) :
    rts.exc = ∅ ∧ ∃ k₀ : ℕ, rts.rcn.nest k₀ = ∅ := by
  have hexc : rts.exc = ∅ := isEmpty_of_isPolarZero_kigamiDirichletForm μ hd rts.exc_polar
  obtain ⟨c₀, hc₀, hcap⟩ := exists_pos_le_cap_singleton_kigamiDirichletForm μ hd
  have hpow : Tendsto (fun k : ℕ ↦ (8 : ℝ≥0∞)⁻¹ ^ k) atTop (𝓝 0) :=
    ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
  obtain ⟨k₀, hk₀⟩ := (ENNReal.tendsto_atTop_zero.mp hpow) c₀ hc₀
  have hnest : rts.rcn.nest k₀ = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    intro x hx
    have h1 : c₀ ≤ (kigamiDirichletForm μ hd).cap (rts.rcn.nest k₀) :=
      (hcap x).trans
        ((kigamiDirichletForm μ hd).cap_mono (Set.singleton_subset_iff.mpr hx))
    have h2 : (kigamiDirichletForm μ hd).cap (rts.rcn.nest k₀) < c₀ :=
      (rts.rcn.cap_nest_lt k₀).trans_le (hk₀ k₀ le_rfl)
    exact (not_lt_of_ge h1) h2
  exact ⟨hexc, k₀, hnest⟩

private lemma exists_rat_seq_gt_real {α : ℝ} (hα : 0 < α) :
    ∃ αSeq : ℕ → {q : ℚ // 0 < q},
      (∀ n : ℕ, α < (αSeq n).1) ∧ Tendsto (fun n ↦ ((αSeq n).1 : ℝ)) atTop (𝓝 α) := by
  have hrat : ∀ n : ℕ, ∃ q : ℚ, α < (q : ℝ) ∧ (q : ℝ) < α + 1 / ((n : ℝ) + 1) := fun n ↦
    exists_rat_btwn (lt_add_of_pos_right α (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1)))
  choose q hq_gt hq_lt using hrat
  refine ⟨fun n ↦ ⟨q n, Rat.cast_pos.mp (hα.trans (hq_gt n))⟩, hq_gt, ?_⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa only [add_zero] using
      tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat :
        Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0)))
    (fun n ↦ (hq_gt n).le) (fun n ↦ (hq_lt n).le)

/-- **Pointwise Laplace transform identification**: for every rational transition semigroup `rts`
of `kigamiDirichletForm μ hd`, every real `α > 0`, every `g : C(K, ℝ)`, and every `x : K`,
the Laplace transform of `huntTransition rts` applied to `g` equals
`kigamiResolventMap μ hd hα g x`. -/
theorem huntTransition_laplace_eq_kigamiResolventMap
    {K : Type*} [MetricSpace K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
    (μ : Measure K) [IsFiniteMeasure μ] [μ.IsOpenPosMeasure]
    (hd : IsKigamiResistanceMetric (dist : K → K → ℝ))
    (rts : RationalTransitionSemigroup (kigamiDirichletForm μ hd))
    {α : ℝ} (hα : 0 < α) (g : C(K, ℝ)) (x : K) :
    ∫ t in Set.Ioi (0 : ℝ), Real.exp (-α * t) *
        ∫ y : OnePoint K, Option.elim y 0 (g : K → ℝ)
          ∂(huntTransition rts t.toNNReal (OnePoint.some x)) =
      kigamiResolventMap μ hd hα g x := by
  let _ := borel (OnePoint K)
  have _ : BorelSpace (OnePoint K) := ⟨rfl⟩
  obtain ⟨hexc, k₀, hnest⟩ := rts_empty_nest_and_exc μ hd rts
  have h_rat_core : ∀ (q : {q : ℚ // 0 < q}) (f : rts.core),
      ∫ t in Set.Ioi (0 : ℝ), Real.exp (-(q.1 : ℝ) * t) *
          ∫ y : OnePoint K, Option.elim y 0 (f.1 : K → ℝ)
            ∂(huntTransition rts t.toNNReal (OnePoint.some x)) =
        kigamiResolventMap μ hd (Rat.cast_pos.mpr q.2) f.1.toContinuousMap x := by
    intro q f
    have hx_compl : OnePoint.some x ∈ (OnePoint.some '' rts.exc)ᶜ := by
      rw [hexc, Set.image_empty, Set.compl_empty]
      exact Set.mem_univ _
    have hlap := huntTransition_laplace_core rts q f hx_compl
    have hx_not : x ∉ rts.exc := by rw [hexc]; exact Set.notMem_empty x
    have hres_eq : rts.resBorel q f x = rts.rcn.resMod q f x :=
      rts.resBorel_eq_on_compl q f x hx_not
    have hcompl_univ : (OnePoint.some '' rts.rcn.nest k₀)ᶜ = Set.univ := by
      rw [hnest, Set.image_empty, Set.compl_empty]
    have hcont_one : Continuous (fun y : OnePoint K ↦ Option.elim y 0 (rts.rcn.resMod q f)) := by
      rw [← continuousOn_univ, ← hcompl_univ]
      exact rts.rcn.continuousOn_resMod k₀ q f
    have hcont_mod : Continuous (rts.rcn.resMod q f) :=
      hcont_one.comp OnePoint.continuous_coe
    have htoLp_eq : (memLp_two_of_cc (m := μ) f.1).toLp (f.1 : K → ℝ) =
        ContinuousMap.toLp 2 μ ℝ f.1.toContinuousMap :=
      Lp.ext (((memLp_two_of_cc (m := μ) f.1).coeFn_toLp).trans
        (ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) μ f.1.toContinuousMap).symm)
    have hae_eq : rts.rcn.resMod q f =ᵐ[μ]
        (kigamiResolventMap μ hd (Rat.cast_pos.mpr q.2) f.1.toContinuousMap : K → ℝ) := by
      have hae1 := rts.rcn.resMod_ae q f
      rw [htoLp_eq] at hae1
      exact hae1.trans (kigamiResolventMap_ae_eq_dirichletResolvent μ hd
        (Rat.cast_pos.mpr q.2) f.1.toContinuousMap).symm
    have hfun_eq : rts.rcn.resMod q f =
        (kigamiResolventMap μ hd (Rat.cast_pos.mpr q.2) f.1.toContinuousMap : K → ℝ) :=
      μ.eq_of_ae_eq hae_eq hcont_mod
        (kigamiResolventMap μ hd (Rat.cast_pos.mpr q.2) f.1.toContinuousMap).continuous
    rw [hlap]
    change rts.resBorel q f x = _
    rw [hres_eq, hfun_eq]
  have h_integrand_int : ∀ (β : ℝ), 0 < β → ∀ (φ : C(K, ℝ)),
      IntegrableOn (fun t : ℝ ↦ Real.exp (-β * t) *
        ∫ y : OnePoint K, Option.elim y 0 (φ : K → ℝ)
          ∂(huntTransition rts t.toNNReal (OnePoint.some x))) (Set.Ioi 0) := by
    intro β hβ φ
    let φ_cc : C_c(K, ℝ) := ⟨φ, HasCompactSupport.of_compactSpace _⟩
    have hrc := isRightContinuous_huntTransition_integral_cc rts φ_cc (OnePoint.some x)
    have hmeas : Measurable (fun t : ℝ ↦
        ∫ y : OnePoint K, Option.elim y 0 (φ : K → ℝ)
          ∂(huntTransition rts t.toNNReal (OnePoint.some x))) :=
      hrc.measurable.comp continuous_real_toNNReal.measurable
    refine Integrable.mono' ((integrableOn_exp_neg_mul_Ioi hβ).1.const_mul ‖φ‖)
      (((Real.measurable_exp.comp (measurable_const.mul measurable_id)).mul
        hmeas).aestronglyMeasurable.restrict) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
    have _ : IsProbabilityMeasure (huntTransition rts t.toNNReal (OnePoint.some x)) :=
      (isMarkovKernel_huntTransition rts t.toNNReal).isProbabilityMeasure _
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), mul_comm]
    have hpt : ∀ y : OnePoint K, ‖Option.elim y 0 (φ : K → ℝ)‖ ≤ ‖φ‖ := fun y ↦ by
      cases y with
      | infty => change ‖(0 : ℝ)‖ ≤ ‖φ‖; rw [norm_zero]; exact norm_nonneg φ
      | coe z => change ‖φ z‖ ≤ ‖φ‖; exact ContinuousMap.norm_coe_le_norm φ z
    have hnorm_int : |∫ y : OnePoint K, Option.elim y 0 (φ : K → ℝ)
        ∂(huntTransition rts t.toNNReal (OnePoint.some x))| ≤ ‖φ‖ := by
      rw [← Real.norm_eq_abs]
      exact (norm_integral_le_of_norm_le_const (Eventually.of_forall hpt)).trans_eq (by simp)
    exact mul_le_mul_of_nonneg_right hnorm_int (Real.exp_pos _).le
  have h_rat : ∀ q : {q : ℚ // 0 < q},
      ∫ t in Set.Ioi (0 : ℝ), Real.exp (-(q.1 : ℝ) * t) *
          ∫ y : OnePoint K, Option.elim y 0 (g : K → ℝ)
            ∂(huntTransition rts t.toNNReal (OnePoint.some x)) =
        kigamiResolventMap μ hd (Rat.cast_pos.mpr q.2) g x := by
    intro q
    have hq_pos : (0 : ℝ) < (q.1 : ℝ) := Rat.cast_pos.mpr q.2
    let g_cc : C_c(K, ℝ) := ⟨g, HasCompactSupport.of_compactSpace _⟩
    refine eq_of_forall_dist_le fun ε hε ↦ ?_
    let δ : ℝ := ε / (2 * ((q.1 : ℝ)⁻¹ + 1))
    have hδ : 0 < δ := by positivity
    obtain ⟨f, hf_core, hf_close⟩ := rts.core_dense g_cc δ hδ
    let fc : rts.core := ⟨f, hf_core⟩
    have hfn_norm : ‖fc.1.toContinuousMap - g‖ ≤ δ := by
      rw [ContinuousMap.norm_le _ hδ.le]
      intro z
      exact (hf_close z).le
    have hL_diff :
        |(∫ t in Set.Ioi (0 : ℝ), Real.exp (-(q.1 : ℝ) * t) *
            ∫ y : OnePoint K, Option.elim y 0 (g : K → ℝ)
              ∂(huntTransition rts t.toNNReal (OnePoint.some x))) -
          (∫ t in Set.Ioi (0 : ℝ), Real.exp (-(q.1 : ℝ) * t) *
            ∫ y : OnePoint K, Option.elim y 0 (fc.1 : K → ℝ)
              ∂(huntTransition rts t.toNNReal (OnePoint.some x)))| ≤
          (q.1 : ℝ)⁻¹ * δ := by
      have hi1 := h_integrand_int (q.1 : ℝ) hq_pos g
      have hi2 : IntegrableOn (fun t : ℝ ↦ Real.exp (-(q.1 : ℝ) * t) *
          ∫ y : OnePoint K, Option.elim y 0 (fc.1 : K → ℝ)
            ∂(huntTransition rts t.toNNReal (OnePoint.some x))) (Set.Ioi 0) :=
        h_integrand_int (q.1 : ℝ) hq_pos fc.1.toContinuousMap
      have hsub_int :
          (∫ t in Set.Ioi (0 : ℝ), Real.exp (-(q.1 : ℝ) * t) *
              ∫ y : OnePoint K, Option.elim y 0 (g : K → ℝ)
                ∂(huntTransition rts t.toNNReal (OnePoint.some x))) -
            (∫ t in Set.Ioi (0 : ℝ), Real.exp (-(q.1 : ℝ) * t) *
              ∫ y : OnePoint K, Option.elim y 0 (fc.1 : K → ℝ)
                ∂(huntTransition rts t.toNNReal (OnePoint.some x))) =
            ∫ t in Set.Ioi (0 : ℝ),
              (Real.exp (-(q.1 : ℝ) * t) *
                ∫ y : OnePoint K, Option.elim y 0 (g : K → ℝ)
                  ∂(huntTransition rts t.toNNReal (OnePoint.some x))) -
              (Real.exp (-(q.1 : ℝ) * t) *
                ∫ y : OnePoint K, Option.elim y 0 (fc.1 : K → ℝ)
                  ∂(huntTransition rts t.toNNReal (OnePoint.some x))) :=
        (integral_sub hi1 hi2).symm
      have hnorm : ‖∫ t in Set.Ioi (0 : ℝ),
          (Real.exp (-(q.1 : ℝ) * t) *
            ∫ y : OnePoint K, Option.elim y 0 (g : K → ℝ)
              ∂(huntTransition rts t.toNNReal (OnePoint.some x))) -
          (Real.exp (-(q.1 : ℝ) * t) *
            ∫ y : OnePoint K, Option.elim y 0 (fc.1 : K → ℝ)
              ∂(huntTransition rts t.toNNReal (OnePoint.some x)))‖ ≤
          ∫ t in Set.Ioi (0 : ℝ), Real.exp (-(q.1 : ℝ) * t) * δ := by
        refine norm_integral_le_of_norm_le
          ((integrableOn_exp_neg_mul_Ioi hq_pos).1.mul_const δ) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
        have _ : IsProbabilityMeasure (huntTransition rts t.toNNReal (OnePoint.some x)) :=
          (isMarkovKernel_huntTransition rts t.toNNReal).isProbabilityMeasure _
        rw [← mul_sub, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
        refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
        have hint_g : Integrable (fun y : OnePoint K ↦ Option.elim y 0 (g : K → ℝ))
            (huntTransition rts t.toNNReal (OnePoint.some x)) := by
          let g0 := onePointExtendCc g_cc
          have hg0 : (fun y : OnePoint K ↦ Option.elim y 0 (g : K → ℝ)) = (g0 : OnePoint K → ℝ) :=
            funext fun y ↦ (onePointExtendCc_eq_option_elim g_cc y).symm
          rw [hg0]
          exact g0.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
        have hint_f : Integrable (fun y : OnePoint K ↦ Option.elim y 0 (fc.1 : K → ℝ))
            (huntTransition rts t.toNNReal (OnePoint.some x)) := by
          let f0 := onePointExtendCc fc.1
          have hf0 : (fun y : OnePoint K ↦ Option.elim y 0 (fc.1 : K → ℝ)) =
              (f0 : OnePoint K → ℝ) :=
            funext fun y ↦ (onePointExtendCc_eq_option_elim fc.1 y).symm
          rw [hf0]
          exact f0.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
        have hpt : ∀ y : OnePoint K,
            ‖Option.elim y 0 (g : K → ℝ) - Option.elim y 0 (fc.1 : K → ℝ)‖ ≤ δ := fun y ↦ by
          cases y with
          | infty => change ‖(0 : ℝ) - 0‖ ≤ δ; simpa using hδ.le
          | coe z =>
            change ‖g z - fc.1 z‖ ≤ δ
            rw [Real.norm_eq_abs, abs_sub_comm]
            exact (hf_close z).le
        rw [← integral_sub hint_g hint_f, ← Real.norm_eq_abs]
        exact (norm_integral_le_of_norm_le_const (Eventually.of_forall hpt)).trans_eq (by simp)
      have hint_const : ∫ t in Set.Ioi (0 : ℝ), Real.exp (-(q.1 : ℝ) * t) * δ =
          (q.1 : ℝ)⁻¹ * δ := by
        rw [integral_mul_const, (integrableOn_exp_neg_mul_Ioi hq_pos).2]
      exact (le_of_eq ((Real.norm_eq_abs _).symm.trans (congrArg norm hsub_int))).trans
        (hnorm.trans_eq hint_const)
    have hR_diff :
        |kigamiResolventMap μ hd hq_pos fc.1.toContinuousMap x -
          kigamiResolventMap μ hd hq_pos g x| ≤ (q.1 : ℝ)⁻¹ * δ := by
      have hsub := congrArg (fun φ : C(K, ℝ) ↦ φ x) (kigamiResolventMap_sub μ hd hq_pos
        fc.1.toContinuousMap g)
      rw [ContinuousMap.sub_apply] at hsub
      rw [← hsub]
      exact (Real.norm_eq_abs _ ▸ ContinuousMap.norm_coe_le_norm _ x).trans
        ((norm_kigamiResolventMap_le μ hd hq_pos _).trans
          (mul_le_mul_of_nonneg_left hfn_norm (inv_nonneg.mpr hq_pos.le)))
    have hcore :
        ∫ t in Set.Ioi (0 : ℝ), Real.exp (-(q.1 : ℝ) * t) *
            ∫ y : OnePoint K, Option.elim y 0 (fc.1 : K → ℝ)
              ∂(huntTransition rts t.toNNReal (OnePoint.some x)) =
          kigamiResolventMap μ hd hq_pos fc.1.toContinuousMap x :=
      h_rat_core q fc
    have h_tri := abs_sub_le
      (∫ t in Set.Ioi (0 : ℝ), Real.exp (-(q.1 : ℝ) * t) *
        ∫ y : OnePoint K, Option.elim y 0 (g : K → ℝ)
          ∂(huntTransition rts t.toNNReal (OnePoint.some x)))
      (∫ t in Set.Ioi (0 : ℝ), Real.exp (-(q.1 : ℝ) * t) *
        ∫ y : OnePoint K, Option.elim y 0 (fc.1 : K → ℝ)
          ∂(huntTransition rts t.toNNReal (OnePoint.some x)))
      (kigamiResolventMap μ hd hq_pos g x)
    rw [hcore] at hL_diff h_tri
    have hpos_eq : kigamiResolventMap μ hd hq_pos g x =
        kigamiResolventMap μ hd (Rat.cast_pos.mpr q.2) g x := rfl
    rw [hpos_eq] at hR_diff h_tri
    have hmul_le : 2 * ((q.1 : ℝ)⁻¹ * δ) ≤ (2 * ((q.1 : ℝ)⁻¹ + 1)) * δ := by nlinarith
    have heps : (2 * ((q.1 : ℝ)⁻¹ + 1)) * δ = ε := by
      dsimp only [δ]
      have hden : 2 * ((q.1 : ℝ)⁻¹ + 1) ≠ 0 := by positivity
      field_simp [hden]
    rw [Real.dist_eq]
    linarith [h_tri, hL_diff, hR_diff, hmul_le, heps]
  obtain ⟨αSeq, hα_gt, hα_tend⟩ := exists_rat_seq_gt_real hα
  let g_cc : C_c(K, ℝ) := ⟨g, HasCompactSupport.of_compactSpace _⟩
  have hlhs_tend : Tendsto (fun n : ℕ ↦
      ∫ t in Set.Ioi (0 : ℝ), Real.exp (-((αSeq n).1 : ℝ) * t) *
        ∫ y : OnePoint K, Option.elim y 0 (g : K → ℝ)
          ∂(huntTransition rts t.toNNReal (OnePoint.some x)))
      atTop
      (𝓝 (∫ t in Set.Ioi (0 : ℝ), Real.exp (-α * t) *
        ∫ y : OnePoint K, Option.elim y 0 (g : K → ℝ)
          ∂(huntTransition rts t.toNNReal (OnePoint.some x)))) := by
    refine tendsto_integral_of_dominated_convergence (fun t : ℝ ↦ Real.exp (-α * t) * ‖g‖)
      (fun n ↦ ?_) ((integrableOn_exp_neg_mul_Ioi hα).1.mul_const ‖g‖) (fun n ↦ ?_) ?_
    · have hrc := isRightContinuous_huntTransition_integral_cc rts g_cc (OnePoint.some x)
      exact (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).measurable).mul
        (hrc.measurable.comp continuous_real_toNNReal.measurable)).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
      have _ : IsProbabilityMeasure (huntTransition rts t.toNNReal (OnePoint.some x)) :=
        (isMarkovKernel_huntTransition rts t.toNNReal).isProbabilityMeasure _
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      have hpt : ∀ y : OnePoint K, ‖Option.elim y 0 (g : K → ℝ)‖ ≤ ‖g‖ := fun y ↦ by
        cases y with
        | infty => change ‖(0 : ℝ)‖ ≤ ‖g‖; rw [norm_zero]; exact norm_nonneg g
        | coe z => change ‖g z‖ ≤ ‖g‖; exact ContinuousMap.norm_coe_le_norm g z
      have hnorm_int : |∫ y : OnePoint K, Option.elim y 0 (g : K → ℝ)
          ∂(huntTransition rts t.toNNReal (OnePoint.some x))| ≤ ‖g‖ := by
        rw [← Real.norm_eq_abs]
        exact (norm_integral_le_of_norm_le_const (Eventually.of_forall hpt)).trans_eq (by simp)
      exact mul_le_mul (Real.exp_le_exp.mpr (by nlinarith [hα_gt n])) hnorm_int
        (abs_nonneg _) (Real.exp_pos _).le
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
      exact ((Real.continuous_exp.tendsto _).comp
        (hα_tend.neg.mul tendsto_const_nhds)).mul tendsto_const_nhds
  have hrhs_tend : Tendsto
      (fun n : ℕ ↦ kigamiResolventMap μ hd (Rat.cast_pos.mpr (αSeq n).2) g x)
      atTop (𝓝 (kigamiResolventMap μ hd hα g x)) := by
    let g0 : C₀(K, ℝ) := ContinuousMap.liftZeroAtInftyLinearIsometryEquiv K ℝ ℝ g
    have hid_norm : ∀ n : ℕ,
        |kigamiResolventMap μ hd (Rat.cast_pos.mpr (αSeq n).2) g x -
          kigamiResolventMap μ hd hα g x| ≤
          |α - ((αSeq n).1 : ℝ)| * α⁻¹ * α⁻¹ * ‖g‖ := fun n ↦ by
      have hqn : (0 : ℝ) < (αSeq n).1 := Rat.cast_pos.mpr (αSeq n).2
      have hg0 : g0.toContinuousMap = g := by
        ext z; simp [g0]
      have h_id := congrArg (fun T : C₀(K, ℝ) →L[ℝ] C₀(K, ℝ) ↦ (T g0) x)
        (kigamiResolventCLM_identity μ hd hqn hα)
      have hsub_pt : kigamiResolventMap μ hd hqn g x - kigamiResolventMap μ hd hα g x =
          (α - ((αSeq n).1 : ℝ)) *
            ((kigamiResolventCLM μ hd hqn ∘L kigamiResolventCLM μ hd hα) g0 x) := by
        calc kigamiResolventMap μ hd hqn g x - kigamiResolventMap μ hd hα g x
            = kigamiResolventCLM μ hd hqn g0 x - kigamiResolventCLM μ hd hα g0 x := by
                rw [kigamiResolventCLM_apply, kigamiResolventCLM_apply, hg0]
          _ = ((kigamiResolventCLM μ hd hqn - kigamiResolventCLM μ hd hα) g0) x := rfl
          _ = (((α - ((αSeq n).1 : ℝ)) •
                (kigamiResolventCLM μ hd hqn ∘L kigamiResolventCLM μ hd hα)) g0) x := by
                simpa only [← hg0] using h_id
          _ = (α - ((αSeq n).1 : ℝ)) *
                ((kigamiResolventCLM μ hd hqn ∘L kigamiResolventCLM μ hd hα) g0 x) := rfl
      have hnorm_id := ContinuousMap.norm_coe_le_norm
        ((kigamiResolventCLM μ hd hqn ∘L kigamiResolventCLM μ hd hα) g0).toContinuousMap x
      have hle_op := ((kigamiResolventCLM μ hd hqn).comp (kigamiResolventCLM μ hd hα)).le_opNorm g0
      have hcomp_norm : ‖(kigamiResolventCLM μ hd hqn).comp (kigamiResolventCLM μ hd hα)‖ ≤
          ((αSeq n).1 : ℝ)⁻¹ * α⁻¹ :=
        (ContinuousLinearMap.opNorm_comp_le _ _).trans
          (mul_le_mul (norm_kigamiResolventCLM_le μ hd hqn)
            (norm_kigamiResolventCLM_le μ hd hα) (norm_nonneg _) (by positivity))
      have hqn_inv : ((αSeq n).1 : ℝ)⁻¹ ≤ α⁻¹ := inv_anti₀ hα (hα_gt n).le
      have h0 : |((kigamiResolventCLM μ hd hqn ∘L kigamiResolventCLM μ hd hα) g0 x)| ≤
          α⁻¹ * α⁻¹ * ‖g‖ := by
        refine (Real.norm_eq_abs _ ▸ hnorm_id).trans ?_
        calc ‖(kigamiResolventCLM μ hd hqn ∘L kigamiResolventCLM μ hd hα) g0‖
            ≤ ‖(kigamiResolventCLM μ hd hqn).comp (kigamiResolventCLM μ hd hα)‖ * ‖g0‖ :=
              hle_op
          _ ≤ (((αSeq n).1 : ℝ)⁻¹ * α⁻¹) * ‖g0‖ :=
              mul_le_mul_of_nonneg_right hcomp_norm (norm_nonneg _)
          _ ≤ (α⁻¹ * α⁻¹) * ‖g‖ := by
              rw [show ‖g0‖ = ‖g‖ from
                (ContinuousMap.liftZeroAtInftyLinearIsometryEquiv K ℝ ℝ).norm_map g]
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right hqn_inv (inv_nonneg.mpr hα.le)) (norm_nonneg _)
      rw [hsub_pt, abs_mul]
      calc |α - ((αSeq n).1 : ℝ)| *
              |(kigamiResolventCLM μ hd hqn ∘L kigamiResolventCLM μ hd hα) g0 x|
          ≤ |α - ((αSeq n).1 : ℝ)| * (α⁻¹ * α⁻¹ * ‖g‖) :=
            mul_le_mul_of_nonneg_left h0 (abs_nonneg _)
        _ = |α - ((αSeq n).1 : ℝ)| * α⁻¹ * α⁻¹ * ‖g‖ := by ring
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hlim0 : Tendsto (fun n : ℕ ↦ |α - ((αSeq n).1 : ℝ)| * α⁻¹ * α⁻¹ * ‖g‖) atTop (𝓝 0) := by
      simpa only [sub_self, abs_zero, zero_mul] using
        ((((tendsto_const_nhds (x := α)).sub hα_tend).abs).mul_const α⁻¹).mul_const
          α⁻¹ |>.mul_const ‖g‖
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hlim0 ε hε
    refine ⟨N, fun n hn ↦ ?_⟩
    have hlt := hN n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hlt
    rw [Real.dist_eq]
    exact (hid_norm n).trans_lt hlt
  exact tendsto_nhds_unique hlhs_tend (hrhs_tend.congr fun n ↦ (h_rat (αSeq n)).symm)

/-- **Conservativity of the resistance Hunt transition**: starting from any `x : K`, the Hunt
process assigns zero probability mass to the cemetery point `OnePoint.infty` at every time
`t : ℝ≥0`. -/
theorem huntTransition_infty_eq_zero_of_kigami
    {K : Type*} [MetricSpace K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
    (μ : Measure K) [IsFiniteMeasure μ] [μ.IsOpenPosMeasure]
    (hd : IsKigamiResistanceMetric (dist : K → K → ℝ))
    (rts : RationalTransitionSemigroup (kigamiDirichletForm μ hd))
    (x : K) (t : ℝ≥0) :
    huntTransition rts t (OnePoint.some x) {OnePoint.infty} = 0 := by
  let _ := borel (OnePoint K)
  have _ : BorelSpace (OnePoint K) := ⟨rfl⟩
  let F : ℝ≥0 → ℝ := fun s ↦
    ∫ y : OnePoint K, Option.elim y 0 ((1 : C(K, ℝ)) : K → ℝ)
      ∂(huntTransition rts s (OnePoint.some x))
  let G : ℝ≥0 → ℝ := fun _ ↦ 1
  let one_cc : C_c(K, ℝ) := ⟨1, HasCompactSupport.of_compactSpace _⟩
  have hF_rc : IsRightContinuous F :=
    isRightContinuous_huntTransition_integral_cc rts one_cc (OnePoint.some x)
  have hG_rc : IsRightContinuous G := fun _ ↦ continuousWithinAt_const
  have hF_bdd : ∀ s : ℝ≥0, |F s| ≤ 1 := fun s ↦ by
    have _ : IsProbabilityMeasure (huntTransition rts s (OnePoint.some x)) :=
      (isMarkovKernel_huntTransition rts s).isProbabilityMeasure _
    have hpt : ∀ y : OnePoint K, ‖Option.elim y 0 ((1 : C(K, ℝ)) : K → ℝ)‖ ≤ (1 : ℝ) := fun y ↦ by
      cases y with
      | infty => change ‖(0 : ℝ)‖ ≤ 1; simp
      | coe _ => change ‖((1 : C(K, ℝ)) _ : ℝ)‖ ≤ 1; simp
    rw [← Real.norm_eq_abs]
    exact (norm_integral_le_of_norm_le_const (Eventually.of_forall hpt)).trans_eq (by simp)
  have hG_bdd : ∀ s : ℝ≥0, |G s| ≤ 1 := fun _ ↦ by norm_num [G]
  have hlap : ∀ n : ℕ,
      ∫ s in Set.Ioi (0 : ℝ), Real.exp (-(((n : ℝ) + 1) * s)) * F s.toNNReal =
        ∫ s in Set.Ioi (0 : ℝ), Real.exp (-(((n : ℝ) + 1) * s)) * G s.toNNReal := by
    intro n
    have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hL := huntTransition_laplace_eq_kigamiResolventMap μ hd rts hn (1 : C(K, ℝ)) x
    rw [kigamiResolventMap_one] at hL
    have hL' : ∫ s in Set.Ioi (0 : ℝ), Real.exp (-(((n : ℝ) + 1) * s)) * F s.toNNReal =
        ((n : ℝ) + 1)⁻¹ := by
      simp_rw [← neg_mul]
      simpa only [neg_mul, ContinuousMap.smul_apply, ContinuousMap.one_apply, smul_eq_mul,
        mul_one] using hL
    have hR : ∫ s in Set.Ioi (0 : ℝ), Real.exp (-(((n : ℝ) + 1) * s)) * G s.toNNReal =
        ((n : ℝ) + 1)⁻¹ := by
      simp_rw [← neg_mul]
      simpa only [G, mul_one] using (integrableOn_exp_neg_mul_Ioi hn).2
    exact hL'.trans hR.symm
  have hFG : F = G := eq_of_laplace_eq_nat_of_isRightContinuous hF_rc hG_rc hF_bdd hG_bdd hlap
  have hFt : F t = 1 := congrFun hFG t
  have _ : IsProbabilityMeasure (huntTransition rts t (OnePoint.some x)) :=
    (isMarkovKernel_huntTransition rts t).isProbabilityMeasure _
  have h_ind : (fun y : OnePoint K ↦ Option.elim y 0 ((1 : C(K, ℝ)) : K → ℝ)) =
      ({OnePoint.infty}ᶜ : Set (OnePoint K)).indicator (1 : OnePoint K → ℝ) := by
    ext y
    cases y with
    | infty =>
      change (0 : ℝ) = ({OnePoint.infty}ᶜ : Set (OnePoint K)).indicator (1 : OnePoint K → ℝ)
        OnePoint.infty
      rw [Set.indicator_of_notMem (by simp)]
    | coe z =>
      change (1 : ℝ) = ({OnePoint.infty}ᶜ : Set (OnePoint K)).indicator (1 : OnePoint K → ℝ)
        (OnePoint.some z)
      rw [Set.indicator_of_mem (by simp), Pi.one_apply]
  have hcompl_real : (huntTransition rts t (OnePoint.some x)).real {OnePoint.infty}ᶜ = 1 := by
    dsimp only [F] at hFt
    rwa [h_ind, integral_indicator_one ((measurableSet_singleton _).compl)] at hFt
  have hcompl_eq : huntTransition rts t (OnePoint.some x) {OnePoint.infty}ᶜ = 1 := by
    have hne : huntTransition rts t (OnePoint.some x) {OnePoint.infty}ᶜ ≠ ⊤ :=
      measure_ne_top _ _
    rw [← ENNReal.ofReal_toReal hne]
    change ENNReal.ofReal ((huntTransition rts t (OnePoint.some x)).real {OnePoint.infty}ᶜ) = 1
    rw [hcompl_real, ENNReal.ofReal_one]
  have hmc := measure_compl (measurableSet_singleton (OnePoint.infty : OnePoint K)).compl
    (measure_ne_top (huntTransition rts t (OnePoint.some x)) _)
  rw [compl_compl, hcompl_eq, measure_univ, tsub_self] at hmc
  exact hmc

end LaplaceAndConservativity

/-! ### 4. Strong Markov Projection onto `SkorokhodSpace K` and Existence Theorem -/

section ResistanceHuntExistence

private def onePointProj {K : Type*} (x₀ : K) (y : OnePoint K) : K :=
  Option.elim y x₀ id

private lemma continuous_onePointProj {K : Type*} [TopologicalSpace K] [CompactSpace K]
    [T2Space K] (x₀ : K) :
    Continuous (onePointProj x₀) := by
  have hclosed_range : IsClosed (Set.range (OnePoint.some : K → OnePoint K)) := by
    simpa only [Set.image_univ] using (isCompact_univ.image OnePoint.continuous_coe).isClosed
  have hrange_eq :
      Set.range (OnePoint.some : K → OnePoint K) = ({OnePoint.infty} : Set (OnePoint K))ᶜ := by
    ext y; cases y <;> simp
  have hopen_infty : IsOpen ({OnePoint.infty} : Set (OnePoint K)) := by
    rw [← compl_compl ({OnePoint.infty} : Set (OnePoint K)), ← hrange_eq]
    exact hclosed_range.isOpen_compl
  rw [continuous_def]
  intro U hU
  by_cases hx₀ : x₀ ∈ U
  · have hpre : onePointProj x₀ ⁻¹' U = (OnePoint.some '' U) ∪ {OnePoint.infty} := by
      ext y
      cases y with
      | infty => change x₀ ∈ U ↔ _; simp [hx₀]
      | coe z => change z ∈ U ↔ _; simp
    rw [hpre]
    exact (OnePoint.isOpenEmbedding_coe.isOpenMap U hU).union hopen_infty
  · have hpre : onePointProj x₀ ⁻¹' U = OnePoint.some '' U := by
      ext y
      cases y with
      | infty => change x₀ ∈ U ↔ _; simp [hx₀]
      | coe z => change z ∈ U ↔ _; simp
    rw [hpre]
    exact OnePoint.isOpenEmbedding_coe.isOpenMap U hU

private def toSkorokhod {K : Type*} [TopologicalSpace K] [CompactSpace K] [T2Space K]
    (x₀ : K) (γ : CadlagAbsorbedPath K) : SkorokhodSpace K :=
  ⟨fun t ↦ onePointProj x₀ (cadlagEval t γ),
    (isCadlag_cadlagEval γ).continuous_comp (continuous_onePointProj x₀)⟩

private def ofSkorokhod {K : Type*} [TopologicalSpace K]
    (ω : SkorokhodSpace K) : CadlagAbsorbedPath K :=
  ⟨fun t ↦ OnePoint.some (ω t), ω.isCadlag.continuous_comp OnePoint.continuous_coe,
    fun _ _ _ h ↦ absurd h (OnePoint.coe_ne_infty _)⟩

private lemma toSkorokhod_ofSkorokhod {K : Type*} [TopologicalSpace K] [CompactSpace K]
    [T2Space K] (x₀ : K) (ω : SkorokhodSpace K) :
    toSkorokhod x₀ (ofSkorokhod ω) = ω := by
  ext t
  change Option.elim (cadlagEval t (ofSkorokhod ω)) x₀ id = ω t
  rw [cadlagEval_apply]
  rfl

private lemma measurable_toSkorokhod {K : Type*} [MetricSpace K] [CompactSpace K]
    [MeasurableSpace K] [BorelSpace K] (x₀ : K) :
    @Measurable (CadlagAbsorbedPath K) (SkorokhodSpace K)
      (cadlagMeasurableSpace K) _ (toSkorokhod x₀) := by
  let _ := cadlagMeasurableSpace K; let _ := borel (OnePoint K)
  have _ : BorelSpace (OnePoint K) := ⟨rfl⟩
  rw [measurable_toSkorokhodSpace_iff]
  exact fun t ↦ (continuous_onePointProj x₀).measurable.comp (cadlagEval_measurable t)

private lemma measurable_toSkorokhod_natFilt {K : Type*} [MetricSpace K] [CompactSpace K]
    [MeasurableSpace K] [BorelSpace K] (x₀ : K) (u : ℝ≥0) :
    @Measurable (CadlagAbsorbedPath K) (SkorokhodSpace K)
      (cadlagNatFilt K u) (skorokhodFiltration u) (toSkorokhod x₀) := by
  let _ := borel (OnePoint K); have _ : BorelSpace (OnePoint K) := ⟨rfl⟩
  rw [measurable_iff_comap_le, skorokhodFiltration_def]
  simp_rw [MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp]
  refine iSup₂_le fun s hs ↦ ?_
  rw [← measurable_iff_comap_le]
  exact (continuous_onePointProj x₀).measurable.comp (measurable_cadlagEval_of_le hs)

private lemma measurable_ofSkorokhod {K : Type*} [MetricSpace K] [CompactSpace K]
    [MeasurableSpace K] [BorelSpace K] :
    @Measurable (SkorokhodSpace K) (CadlagAbsorbedPath K)
      _ (cadlagMeasurableSpace K) ofSkorokhod := by
  let _ := borel (OnePoint K)
  have _ : BorelSpace (OnePoint K) := ⟨rfl⟩
  rw [measurable_iff_comap_le, cadlagMeasurableSpace_def, MeasurableSpace.comap_iSup]
  refine iSup_le fun t ↦ ?_
  rw [MeasurableSpace.comap_comp, ← measurable_iff_comap_le]
  have hcomp : cadlagEval t ∘ ofSkorokhod = OnePoint.some ∘ (fun ω : SkorokhodSpace K ↦ ω t) := by
    ext ω; exact cadlagEval_apply t (ofSkorokhod ω)
  rw [hcomp]
  exact (@measurable_onePoint_some K _ _ _).comp
    (SkorokhodSpace.measurable_eval_of_secondCountable t)

private lemma skorokhodFiltration_le_borel {K : Type*} [MetricSpace K] [CompactSpace K]
    [MeasurableSpace K] [BorelSpace K] (u : ℝ≥0) :
    skorokhodFiltration (K := K) u ≤
      (SkorokhodSpace.instMeasurableSpace : MeasurableSpace (SkorokhodSpace K)) := by
  rw [borel_skorokhodSpace_eq_cylindrical K, skorokhodFiltration_def]
  exact iSup₂_le fun s _ ↦ le_iSup
    (fun r : ℝ≥0 ↦ MeasurableSpace.comap (fun ω : SkorokhodSpace K ↦ ω r) inferInstance) s

private lemma isStoppedPreEvent_measurableSet {K : Type*} [MetricSpace K] [CompactSpace K]
    [MeasurableSpace K] [BorelSpace K] {τ : SkorokhodSpace K → ℝ≥0} {A : Set (SkorokhodSpace K)}
    (hA : IsStoppedPreEvent τ A) :
    MeasurableSet A := by
  have hA_eq : A = ⋃ n : ℕ, (A ∩ {ω : SkorokhodSpace K | τ ω ≤ (n : ℝ≥0)}) := by
    ext ω; simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq]
    exact ⟨fun h ↦ let ⟨n, hn⟩ := exists_nat_ge (τ ω : ℝ); ⟨n, h, by exact_mod_cast hn⟩,
      fun ⟨_, h, _⟩ ↦ h⟩
  rw [hA_eq]
  exact MeasurableSet.iUnion fun n ↦ skorokhodFiltration_le_borel ((n : ℝ≥0) + 1) _
    ((isStoppedPreEvent_def τ A).mp hA n ((n : ℝ≥0) + 1) (lt_add_one (n : ℝ≥0)))

/-- **Existence of the resistance Hunt process family (Kigami–Fukushima theorem)**: every
nonempty compact metric space `(K, d)` whose metric is a Kigami resistance metric, equipped with a
finite Borel measure `μ` of full support (`[μ.IsOpenPosMeasure]`), admits an associated
`IsResistanceHuntFamily μ P` proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`). -/
theorem exists_isResistanceHuntFamily (K : Type*) [MetricSpace K] [CompactSpace K]
    [Nonempty K] [MeasurableSpace K] [BorelSpace K]
    (hd : IsKigamiResistanceMetric (dist : K → K → ℝ))
    (μ : Measure K) [IsFiniteMeasure μ] [μ.IsOpenPosMeasure] :
    ∃ P : K → Measure (SkorokhodSpace K), IsResistanceHuntFamily μ P := by
  let _ := borel (OnePoint K); have _ : BorelSpace (OnePoint K) := ⟨rfl⟩
  let _ := cadlagMeasurableSpace K; let ℰ := kigamiDirichletForm μ hd
  obtain ⟨rts⟩ := exists_rationalTransitionSemigroup ℰ (kigamiDirichletForm_isRegular μ hd)
  let x₀ : K := Classical.arbitrary K
  let φ : CadlagAbsorbedPath K → SkorokhodSpace K := toSkorokhod x₀
  have hφ_meas : Measurable φ := measurable_toSkorokhod x₀
  let P : K → Measure (SkorokhodSpace K) := fun x ↦ (huntProb rts (OnePoint.some x)).map φ
  have hP_prob : ∀ x : K, IsProbabilityMeasure (P x) := fun x ↦ by
    have _ := isProbabilityMeasure_huntProb rts (OnePoint.some x)
    exact ⟨by rw [Measure.map_apply hφ_meas MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hP_start : ∀ x : K, P x {ω : SkorokhodSpace K | ω 0 = x} = 1 := fun x ↦ by
    have _ := hP_prob x
    have h0_meas : MeasurableSet {ω : SkorokhodSpace K | ω 0 = x} :=
      (measurableSet_singleton x).preimage (SkorokhodSpace.measurable_eval_of_secondCountable 0)
    have h_pre_sub : φ ⁻¹' {ω : SkorokhodSpace K | ω 0 = x}ᶜ ⊆
        {γ : CadlagAbsorbedPath K | cadlagEval 0 γ ≠ OnePoint.some x} := fun γ hγ h0 ↦
      hγ (by
        change onePointProj x₀ (cadlagEval 0 γ) = x
        rw [h0]
        dsimp only [onePointProj]
        exact Option.elim_some x₀ id x)
    have h_ae0 : huntProb rts (OnePoint.some x)
        {γ : CadlagAbsorbedPath K | cadlagEval 0 γ ≠ OnePoint.some x} = 0 :=
      ae_iff.mp (huntProb_start_ae rts (OnePoint.some x))
    have h_compl : P x {ω : SkorokhodSpace K | ω 0 = x}ᶜ = 0 := by
      rw [Measure.map_apply hφ_meas h0_meas.compl]
      exact measure_mono_null h_pre_sub h_ae0
    have hmc := measure_compl h0_meas.compl (measure_ne_top (P x) _)
    rw [compl_compl, h_compl, measure_univ, tsub_zero] at hmc
    exact hmc
  have hP_meas_set : ∀ B : Set (SkorokhodSpace K), MeasurableSet B →
      Measurable (fun x : K ↦ P x B) := fun B hB ↦ by
    have h_eq : (fun x : K ↦ P x B) =
        fun x : K ↦ huntProb rts (OnePoint.some x) (φ ⁻¹' B) :=
      funext fun x ↦ Measure.map_apply hφ_meas hB
    rw [h_eq]
    exact (measurable_huntProb_apply rts (hφ_meas hB)).comp measurable_onePoint_some
  have hP_meas_map : Measurable P :=
    Measure.measurable_of_measurable_coe P hP_meas_set
  have hae_never_infty : ∀ x : K,
      ∀ᵐ γ ∂(huntProb rts (OnePoint.some x)), ∀ t : ℝ≥0, cadlagEval t γ ≠ OnePoint.infty := by
    intro x
    have hnull_N : ∀ N : ℕ,
        huntProb rts (OnePoint.some x) {γ | cadlagEval (N : ℝ≥0) γ = OnePoint.infty} = 0 := by
      intro N
      have hpre : {γ : CadlagAbsorbedPath K | cadlagEval (N : ℝ≥0) γ = OnePoint.infty} =
          (cadlagEval (N : ℝ≥0)) ⁻¹' {OnePoint.infty} := rfl
      rw [hpre, ← Measure.map_apply (cadlagEval_measurable _) (measurableSet_singleton _),
        ← huntTransition_apply]
      exact huntTransition_infty_eq_zero_of_kigami μ hd rts x (N : ℝ≥0)
    have hsub : {γ : CadlagAbsorbedPath K | ∃ t : ℝ≥0, cadlagEval t γ = OnePoint.infty} ⊆
        ⋃ N : ℕ, {γ : CadlagAbsorbedPath K | cadlagEval (N : ℝ≥0) γ = OnePoint.infty} := by
      rintro γ ⟨t, ht⟩
      obtain ⟨N, hN⟩ := exists_nat_ge (t : ℝ)
      exact Set.mem_iUnion.mpr
        ⟨N, cadlagEval_cemetery_absorbed γ (by exact_mod_cast hN) ht⟩
    have hzero : huntProb rts (OnePoint.some x)
        {γ : CadlagAbsorbedPath K | ∃ t : ℝ≥0, cadlagEval t γ = OnePoint.infty} = 0 :=
      measure_mono_null hsub (measure_iUnion_null hnull_N)
    simpa only [ae_iff, not_forall, not_not] using hzero
  have hP_strong : ∀ (x : K) (τ : SkorokhodSpace K → ℝ≥0) (A B : Set (SkorokhodSpace K)),
      IsSkorokhodStoppingTime τ → IsStoppedPreEvent τ A → MeasurableSet B →
        P x (A ∩ {ω : SkorokhodSpace K | skorokhodShift (τ ω) ω ∈ B}) =
          ∫⁻ ω in A, P (ω (τ ω)) B ∂(P x) := by
    intro x τ A B hτ hA hB
    have hA_meas : MeasurableSet A := isStoppedPreEvent_measurableSet hA
    let τ_cad : CadlagAbsorbedPath K → WithTop ℝ≥0 := fun γ ↦ (τ (φ γ) : WithTop ℝ≥0)
    have hτ_cad : IsStoppingTime (cadlagRightContFilt K) τ_cad := fun r ↦ by
      rw [cadlagRightContFilt_apply, MeasurableSpace.measurableSet_iInf]
      intro u
      rw [MeasurableSpace.measurableSet_iInf]
      intro hru
      have hpre : {γ : CadlagAbsorbedPath K | τ_cad γ ≤ (r : WithTop ℝ≥0)} =
          φ ⁻¹' {ω : SkorokhodSpace K | τ ω ≤ r} := by
        ext γ
        simp only [Set.mem_ofPred_eq, Set.mem_preimage, τ_cad, WithTop.coe_le_coe]
      rw [hpre]
      exact measurable_toSkorokhod_natFilt x₀ u ((isSkorokhodStoppingTime_def τ).mp hτ r u hru)
    let A_cad : Set (CadlagAbsorbedPath K) := φ ⁻¹' A
    have hA_cad : MeasurableSet[hτ_cad.measurableSpace] A_cad := by
      rw [IsStoppingTime.measurableSet, iSup_cadlagRightContFilt_eq]
      refine ⟨hφ_meas hA_meas, fun r ↦ ?_⟩
      rw [cadlagRightContFilt_apply, MeasurableSpace.measurableSet_iInf]
      intro u
      rw [MeasurableSpace.measurableSet_iInf]
      intro hru
      have hpre : A_cad ∩ {γ : CadlagAbsorbedPath K | τ_cad γ ≤ (r : WithTop ℝ≥0)} =
          φ ⁻¹' (A ∩ {ω : SkorokhodSpace K | τ ω ≤ r}) := by
        ext γ
        simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq, A_cad, τ_cad,
          WithTop.coe_le_coe]
      rw [hpre]
      exact measurable_toSkorokhod_natFilt x₀ u ((isStoppedPreEvent_def τ A).mp hA r u hru)
    have h_eval_shift_meas : ∀ t : ℝ≥0,
        Measurable (fun ω : SkorokhodSpace K ↦ ω (τ ω + t)) := fun t ↦ by
      have hcomp : (fun ω : SkorokhodSpace K ↦ ω (τ ω + t)) =
          fun ω ↦ onePointProj x₀
            (cadlagEval ((τ_cad (ofSkorokhod ω)).untopD 0 + t) (ofSkorokhod ω)) := by
        ext ω
        have hEq : τ_cad (ofSkorokhod ω) = (τ ω : WithTop ℝ≥0) := by
          dsimp only [τ_cad, φ]
          rw [toSkorokhod_ofSkorokhod]
        rw [hEq, WithTop.untopD_coe, cadlagEval_apply]
        dsimp only [ofSkorokhod, onePointProj]
        exact (Option.elim_some x₀ id (ω (τ ω + t))).symm
      rw [hcomp]
      exact (continuous_onePointProj x₀).measurable.comp
        ((measurable_cadlagEval_stoppingTime_add hτ_cad t).comp measurable_ofSkorokhod)
    have h_shift_meas : Measurable (fun ω : SkorokhodSpace K ↦ skorokhodShift (τ ω) ω) := by
      rw [measurable_toSkorokhodSpace_iff]
      intro t
      simpa only [skorokhodShift_apply] using h_eval_shift_meas t
    have h_eval_tau_meas : Measurable (fun ω : SkorokhodSpace K ↦ ω (τ ω)) := by
      simpa only [add_zero] using h_eval_shift_meas 0
    have hrect_eq : ∀ (m : ℕ) (t : Fin m → ℝ≥0) (E : Fin m → Set K),
        Monotone t → (∀ i, MeasurableSet (E i)) →
          P x (A ∩ {ω : SkorokhodSpace K |
              skorokhodShift (τ ω) ω ∈ ⋂ i : Fin m, {η | η (t i) ∈ E i}}) =
            ∫⁻ ω in A, P (ω (τ ω)) (⋂ i : Fin m, {η | η (t i) ∈ E i}) ∂(P x) := by
      intro m t E ht hE
      let B_rect : Set (SkorokhodSpace K) := ⋂ i : Fin m, {η | η (t i) ∈ E i}
      have hB_rect : MeasurableSet B_rect := MeasurableSet.iInter fun i ↦
        (hE i).preimage (SkorokhodSpace.measurable_eval_of_secondCountable (t i))
      have hpre_lhs :
          φ ⁻¹' (A ∩ {ω : SkorokhodSpace K | skorokhodShift (τ ω) ω ∈ B_rect}) =
            A_cad ∩ {γ : CadlagAbsorbedPath K | τ_cad γ < ⊤} ∩
              ⋂ i : Fin m,
                {γ | cadlagEval ((τ_cad γ).untopD 0 + t i) γ ∈ onePointProj x₀ ⁻¹' E i} := by
        ext γ
        simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iInter,
          B_rect, A_cad, τ_cad, WithTop.coe_lt_top, and_true, WithTop.untopD_coe,
          skorokhodShift_apply]
        rfl
      have hsm := huntProb_strong_markov_finDimRect rts (OnePoint.some x) hτ_cad hA_cad m t ht
        (fun i ↦ onePointProj x₀ ⁻¹' E i)
        (fun i ↦ (continuous_onePointProj x₀).measurable (hE i))
      have hlt_univ : {γ : CadlagAbsorbedPath K | τ_cad γ < ⊤} = Set.univ :=
        eq_univ_of_forall fun _ ↦ WithTop.coe_lt_top _
      have hL : P x (A ∩ {ω : SkorokhodSpace K | skorokhodShift (τ ω) ω ∈ B_rect}) =
          huntProb rts (OnePoint.some x)
            (A_cad ∩ {γ | τ_cad γ < ⊤} ∩ ⋂ i : Fin m,
              {γ | cadlagEval ((τ_cad γ).untopD 0 + t i) γ ∈ onePointProj x₀ ⁻¹' E i}) := by
        exact (Measure.map_apply hφ_meas
          (hA_meas.inter (h_shift_meas hB_rect))).trans (congrArg _ hpre_lhs)
      have hR_ae :
          (fun γ : CadlagAbsorbedPath K ↦
              huntProb rts (cadlagEval ((τ_cad γ).untopD 0) γ)
                (⋂ i : Fin m, {η | cadlagEval (t i) η ∈ onePointProj x₀ ⁻¹' E i})) =ᵐ[
              huntProb rts (OnePoint.some x)]
            fun γ ↦ P (φ γ (τ (φ γ))) B_rect := by
        filter_upwards [hae_never_infty x] with γ hγ
        have hnot_inf : cadlagEval (τ (φ γ)) γ ≠ OnePoint.infty := hγ (τ (φ γ))
        have hsome : OnePoint.some (φ γ (τ (φ γ))) = cadlagEval ((τ_cad γ).untopD 0) γ := by
          dsimp only [τ_cad]
          rw [WithTop.untopD_coe]
          change OnePoint.some (onePointProj x₀ (cadlagEval (τ (φ γ)) γ)) = _
          cases hce : cadlagEval (τ (φ γ)) γ with
          | infty => exact absurd hce hnot_inf
          | coe z => change OnePoint.some (Option.elim (OnePoint.some z) x₀ id) = _; rfl
        rw [← hsome]
        change _ = P (φ γ (τ (φ γ))) B_rect
        dsimp only [P]
        rw [Measure.map_apply hφ_meas hB_rect]
        congr 1
        ext η
        simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_ofPred_eq, B_rect]
        rfl
      have hR_congr :
          ∫⁻ γ in A_cad ∩ {γ | τ_cad γ < ⊤},
              huntProb rts (cadlagEval ((τ_cad γ).untopD 0) γ)
                (⋂ i : Fin m, {η | cadlagEval (t i) η ∈ onePointProj x₀ ⁻¹' E i})
              ∂(huntProb rts (OnePoint.some x)) =
            ∫⁻ γ in A_cad, P (φ γ (τ (φ γ))) B_rect ∂(huntProb rts (OnePoint.some x)) := by
        rw [hlt_univ, Set.inter_univ, ← lintegral_indicator (hφ_meas hA_meas),
          ← lintegral_indicator (hφ_meas hA_meas)]
        refine lintegral_congr_ae ?_
        filter_upwards [hR_ae] with γ hγ
        by_cases hAγ : γ ∈ A_cad
        · rw [Set.indicator_of_mem hAγ, Set.indicator_of_mem hAγ, hγ]
        · rw [Set.indicator_of_notMem hAγ, Set.indicator_of_notMem hAγ]
      have hR_map :
          ∫⁻ γ in A_cad, P (φ γ (τ (φ γ))) B_rect ∂(huntProb rts (OnePoint.some x)) =
            ∫⁻ ω in A, P (ω (τ ω)) B_rect ∂(P x) := by
        have hcomp_meas : Measurable (fun ω : SkorokhodSpace K ↦ P (ω (τ ω)) B_rect) :=
          (hP_meas_set B_rect hB_rect).comp h_eval_tau_meas
        rw [← lintegral_indicator hA_meas, ← lintegral_indicator (hφ_meas hA_meas),
          lintegral_map (hcomp_meas.indicator hA_meas) hφ_meas]
        refine lintegral_congr fun γ ↦ ?_
        by_cases hγA : φ γ ∈ A
        · have hγA' : γ ∈ A_cad := hγA
          rw [Set.indicator_of_mem hγA', Set.indicator_of_mem hγA]
        · have hγA' : γ ∉ A_cad := hγA
          rw [Set.indicator_of_notMem hγA', Set.indicator_of_notMem hγA]
      exact hL.trans (hsm.trans (hR_congr.trans hR_map))
    let μ₁ : Measure (SkorokhodSpace K) :=
      ((P x).restrict A).map (fun ω ↦ skorokhodShift (τ ω) ω)
    let μ₂ : Measure (SkorokhodSpace K) :=
      ((P x).restrict A).bind (fun ω ↦ P (ω (τ ω)))
    have hμ₁_eq : ∀ S : Set (SkorokhodSpace K), MeasurableSet S →
        μ₁ S = P x (A ∩ {ω : SkorokhodSpace K | skorokhodShift (τ ω) ω ∈ S}) := fun S hS ↦ by
      rw [Measure.map_apply h_shift_meas hS, Measure.restrict_apply (h_shift_meas hS),
        Set.inter_comm]
      rfl
    have hμ₂_eq : ∀ S : Set (SkorokhodSpace K), MeasurableSet S →
        μ₂ S = ∫⁻ ω in A, P (ω (τ ω)) S ∂(P x) := fun S hS ↦
      Measure.bind_apply hS (hP_meas_map.comp h_eval_tau_meas).aemeasurable
    have hUniv : μ₁ Set.univ = μ₂ Set.univ := by
      rw [hμ₁_eq Set.univ MeasurableSet.univ, hμ₂_eq Set.univ MeasurableSet.univ]
      have huniv1 : (A ∩ {ω : SkorokhodSpace K | skorokhodShift (τ ω) ω ∈ Set.univ}) = A := by
        ext ω; simp
      rw [huniv1]
      have h_one : (fun ω : SkorokhodSpace K ↦ P (ω (τ ω)) Set.univ) = fun _ ↦ 1 :=
        funext fun ω ↦ (hP_prob (ω (τ ω))).measure_univ
      rw [h_one, setLIntegral_one]
    have hUniv_lt : μ₁ Set.univ < ⊤ := by
      have _ := hP_prob x
      rw [hμ₁_eq Set.univ MeasurableSet.univ]
      exact (measure_mono (Set.inter_subset_left)).trans_lt (measure_lt_top (P x) A)
    have h_meas_eq : μ₁ = μ₂ := by
      refine ext_measure_skorokhodSpace_of_finDimRect hUniv hUniv_lt fun m t E ht hE ↦ ?_
      have hB_m : MeasurableSet (⋂ i : Fin m, {ω : SkorokhodSpace K | ω (t i) ∈ E i}) :=
        MeasurableSet.iInter fun i ↦
          (hE i).preimage (SkorokhodSpace.measurable_eval_of_secondCountable (t i))
      rw [hμ₁_eq _ hB_m, hμ₂_eq _ hB_m]
      exact hrect_eq m t E ht hE
    rw [← hμ₁_eq B hB, ← hμ₂_eq B hB, h_meas_eq]
  refine ⟨P, (isResistanceHuntFamily_def μ P).mpr
    ⟨fun x ↦ ⟨hP_prob x, hP_start x⟩, hP_meas_set, hP_strong, fun α hα g ↦ ?_⟩⟩
  have hres_eq : huntResolvent P α g = (kigamiResolventMap μ hd hα g : K → ℝ) := by
    ext x
    rw [huntResolvent_def, setIntegral_congr_set Ioi_ae_eq_Ici.symm,
      ← huntTransition_laplace_eq_kigamiResolventMap μ hd rts hα g x]
    refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
    congr 1
    let tn : ℝ≥0 := t.toNNReal
    have hmeas_opt : @Measurable (OnePoint K) ℝ (borel (OnePoint K)) _
        (fun y : OnePoint K ↦ Option.elim y 0 (g : K → ℝ)) := by
      let g_cc : C_c(K, ℝ) := ⟨g, HasCompactSupport.of_compactSpace _⟩
      have heq : (fun y : OnePoint K ↦ Option.elim y 0 (g : K → ℝ)) =
          (onePointExtendCc g_cc : OnePoint K → ℝ) :=
        funext fun y ↦ (onePointExtendCc_eq_option_elim g_cc y).symm
      rw [heq]
      exact (onePointExtendCc g_cc).continuous.measurable
    rw [huntTransition_apply,
      integral_map (cadlagEval_measurable tn).aemeasurable hmeas_opt.aestronglyMeasurable]
    dsimp only [P]
    have hmeas_g : Measurable (fun ω : SkorokhodSpace K ↦ g (ω tn)) :=
      g.continuous.measurable.comp (SkorokhodSpace.measurable_eval_of_secondCountable tn)
    rw [integral_map hφ_meas.aemeasurable hmeas_g.aestronglyMeasurable]
    refine integral_congr_ae ?_
    filter_upwards [hae_never_infty x] with γ hγ
    have hne : cadlagEval tn γ ≠ OnePoint.infty := hγ tn
    have hφ_apply : ∀ (γ' : CadlagAbsorbedPath K) (s : ℝ≥0),
        φ γ' s = onePointProj x₀ (cadlagEval s γ') := fun _ _ ↦ rfl
    rw [hφ_apply γ tn]
    cases hce : cadlagEval tn γ with
    | infty => exact absurd hce hne
    | coe z =>
      have h1 : onePointProj x₀ (OnePoint.some z) = z := rfl
      have h2 : Option.elim (OnePoint.some z) 0 (g : K → ℝ) = g z := rfl
      rw [h1, h2]
  rw [hres_eq]
  exact ⟨(kigamiResolventMap μ hd hα g).continuous, kigamiResolventMap_energy_lt_top μ hd hα g,
    fun v hv ↦ ⟨kigamiResolventMap_eulerLagrange μ hd hα g hv,
      kigamiResolventMap_coercive μ hd hα g hv⟩⟩

end ResistanceHuntExistence

section Witness

private lemma exists_witness_twoPoint (K : Type*) [MetricSpace K] [CompactSpace K] [Nonempty K]
    [MeasurableSpace K] [BorelSpace K] (hd : IsKigamiResistanceMetric (dist : K → K → ℝ))
    (μ : Measure K) [IsFiniteMeasure μ] [μ.IsOpenPosMeasure] (x₀ x₁ : K) (hx : x₀ ≠ x₁) :
    ∃ P : K → Measure (SkorokhodSpace K),
      IsResistanceHuntFamily μ P ∧ (∃ x y : K, P x ≠ P y) ∧ (∀ x : K, P x Set.univ = 1) := by
  obtain ⟨P, hP⟩ := exists_isResistanceHuntFamily K hd μ
  refine ⟨P, hP, ⟨x₀, x₁, fun h01 ↦ ?_⟩, fun x ↦ (hP.isProbabilityMeasure x).measure_univ⟩
  have h0 := hP.eval_zero_eq_one x₀; have h1 := hP.eval_zero_eq_one x₁; rw [← h01] at h1
  have h_empty : ({ω : SkorokhodSpace K | ω 0 = x₀} ∩ {ω | ω 0 = x₁}) = ∅ := by
    ext ω; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false,
      not_and]
    exact fun hω0 hω1 ↦ hx (hω0.symm.trans hω1)
  have _ := hP.isProbabilityMeasure x₀
  have hm1 : MeasurableSet {ω : SkorokhodSpace K | ω 0 = x₁} :=
    (measurableSet_singleton _).preimage (SkorokhodSpace.measurable_eval_of_secondCountable 0)
  have hdisj : P x₀ ({ω : SkorokhodSpace K | ω 0 = x₀} ∪ {ω | ω 0 = x₁}) = 2 := by
    rw [measure_union (Set.disjoint_iff_inter_eq_empty.mpr h_empty) hm1, h0, h1]; norm_num
  have hle1 : P x₀ ({ω : SkorokhodSpace K | ω 0 = x₀} ∪ {ω | ω 0 = x₁}) ≤ 1 :=
    (measure_mono (Set.subset_univ _)).trans_eq (hP.isProbabilityMeasure x₀).measure_univ
  rw [hdisj] at hle1; norm_num at hle1

private example :
    ∃ (K : Type) (_ : MetricSpace K) (_ : CompactSpace K) (_ : Nonempty K)
      (_ : MeasurableSpace K) (_ : BorelSpace K)
      (μ : Measure K) (_ : IsFiniteMeasure μ) (_ : μ.IsOpenPosMeasure)
      (P : K → Measure (SkorokhodSpace K)),
      IsResistanceHuntFamily μ P ∧ (∃ x y : K, P x ≠ P y) ∧ (∀ x : K, P x Set.univ = 1) := by
  let hd := isKigamiResistanceMetric_twoPoint zero_lt_one
  let tm : TopologicalSpace (Fin 2) := hd.toMetricSpace.toUniformSpace.toTopologicalSpace
  let M : MetricSpace (Fin 2) := hd.toMetricSpace.replaceTopology <|
    DiscreteTopology.eq_bot.trans <| (@DiscreteTopology.eq_bot _ tm <| by
      rw [@discreteTopology_iff_isOpen_singleton _ tm]; intro i
      have hb : @Metric.ball (Fin 2) hd.toMetricSpace.toPseudoMetricSpace i (1 / 2 : ℝ) = {i} := by
        ext j; simp only [Metric.mem_ball, Set.mem_singleton_iff]
        rw [IsKigamiResistanceMetric.toMetricSpace_dist hd j i]
        by_cases h : j = i <;> [simp [h]; (simp [h]; norm_num)]
      exact hb ▸ @Metric.isOpen_ball _ hd.toMetricSpace.toPseudoMetricSpace i (1 / 2)).symm
  have htop : M.toUniformSpace.toTopologicalSpace = (inferInstance : TopologicalSpace (Fin 2)) :=
    rfl
  have hd_dist : @IsKigamiResistanceMetric (Fin 2) (@dist (Fin 2) M.toDist) := by
    convert isKigamiResistanceMetric_twoPoint zero_lt_one
  exact ⟨Fin 2, M, htop ▸ inferInstance, inferInstance, inferInstance, htop ▸ inferInstance,
    Measure.count, inferInstance, htop ▸ inferInstance,
    @exists_witness_twoPoint (Fin 2) M (htop ▸ inferInstance) inferInstance inferInstance
      (htop ▸ inferInstance) hd_dist Measure.count inferInstance (htop ▸ inferInstance)
      0 1 (by decide)⟩

end Witness

end PaperLib.Analysis
