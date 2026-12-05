/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.MarkovProcess.DirichletHunt

import PaperLib.Probability.FunctionalLimit.PoissonLimit
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Martingale.OptionalStopping
import TauCeti.Probability.Renewal.Exponential.Independence
import TauCeti.Probability.Renewal.Restart.Exponential

/-!
# Two-Point Symmetric Dirichlet Form Hunt Process Witness

Explicit standard-Lean-axiom rate-1 Poisson parity Hunt process on `OnePoint (Fin 2)` associated
with `SymmetricDirichletForm.twoPointDirichletForm`.

## Main declarations

* `ProbabilityTheory.SymmetricDirichletForm.twoPointDirichletForm` and
  `ProbabilityTheory.SymmetricDirichletForm.twoPointDirichletForm_isRegular`.
* `ProbabilityTheory.twoPointHuntProcess` and `ProbabilityTheory.twoPointHuntProcess_exists`.
-/

public section

open Filter MeasureTheory Set Topology
open scoped ENNReal InnerProductSpace MeasureTheory NNReal Topology CompactlySupported

namespace ProbabilityTheory

section TwoPointWitness

/-- Canonical symmetric Dirichlet form on `(Fin 2, Measure.count)` associated with the
standard two-point energy `(u 1 - u 0) * (v 1 - v 0)`. -/
noncomputable def SymmetricDirichletForm.twoPointDirichletForm :
    SymmetricDirichletForm (Measure.count : Measure (Fin 2)) where
  domain := ⊤
  form := Analysis.toCountL2DirichletForm Analysis.twoPointEnergyBilin
  isBeurlingDeny := Analysis.isBeurlingDenyDirichletForm_twoPointCount

/-- Definitional unfolding of `SymmetricDirichletForm.twoPointDirichletForm`. -/
theorem SymmetricDirichletForm.twoPointDirichletForm_def :
    SymmetricDirichletForm.twoPointDirichletForm =
      ⟨⊤, Analysis.toCountL2DirichletForm Analysis.twoPointEnergyBilin,
        Analysis.isBeurlingDenyDirichletForm_twoPointCount⟩ := by rfl

/-- Domain of `twoPointDirichletForm` is the whole space `⊤`. -/
@[simp, grind =]
theorem SymmetricDirichletForm.twoPointDirichletForm_domain :
    SymmetricDirichletForm.twoPointDirichletForm.domain = ⊤ := by rfl

/-- Evaluation of `twoPointDirichletForm.form` on elements of its domain. -/
@[simp, grind =]
theorem SymmetricDirichletForm.twoPointDirichletForm_form
    (u v : SymmetricDirichletForm.twoPointDirichletForm.domain) :
    SymmetricDirichletForm.twoPointDirichletForm.form u v =
      ((u.1 : Fin 2 → ℝ) 1 - (u.1 : Fin 2 → ℝ) 0) *
        ((v.1 : Fin 2 → ℝ) 1 - (v.1 : Fin 2 → ℝ) 0) := by
  change Analysis.toCountL2DirichletForm Analysis.twoPointEnergyBilin
    ⟨u.1, Submodule.mem_top⟩ ⟨v.1, Submodule.mem_top⟩ = _
  simp

private lemma memLp_count_fin2 (f : Fin 2 → ℝ) :
    MemLp f 2 (Measure.count : Measure (Fin 2)) :=
  (memLp_two_iff_integrable_sq (Measurable.aestronglyMeasurable (by fun_prop))).mpr
    Integrable.of_finite

/-- Regularity of `SymmetricDirichletForm.twoPointDirichletForm` on discrete compact `Fin 2`. -/
theorem SymmetricDirichletForm.twoPointDirichletForm_isRegular :
    SymmetricDirichletForm.twoPointDirichletForm.IsRegular := by
  rw [SymmetricDirichletForm.isRegular_iff]
  refine ⟨fun u ε hε ↦ ?_, fun f ε hε ↦ ?_⟩
  · let fc : C_c(Fin 2, ℝ) :=
      ⟨⟨fun x ↦ (u.1 : Fin 2 → ℝ) x, continuous_of_discreteTopology⟩,
        HasCompactSupport.of_support_subset_isCompact isCompact_univ (Set.subset_univ _)⟩
    refine ⟨u, fc, ae_of_all _ fun _ ↦ rfl, ?_⟩
    simpa [SymmetricDirichletForm.innerOne_apply] using hε
  · let v : SymmetricDirichletForm.twoPointDirichletForm.domain :=
      ⟨(memLp_count_fin2 (f : Fin 2 → ℝ)).toLp f, by
        rw [twoPointDirichletForm_domain]; exact Submodule.mem_top⟩
    refine ⟨v, f, (memLp_count_fin2 (f : Fin 2 → ℝ)).coeFn_toLp, fun x ↦ ?_⟩
    simpa using hε

section TwoPointInternals

/-- Borel measurable space on the two-point compactification `OnePoint (Fin 2)`. -/
local instance instMΔFin2 : MeasurableSpace (OnePoint (Fin 2)) := borel (OnePoint (Fin 2))

private lemma isOpen_onePoint_fin2 (A : Set (OnePoint (Fin 2))) : IsOpen A := by
  rw [OnePoint.isOpen_def]
  exact ⟨fun _ ↦ Set.Finite.isCompact (Set.toFinite _), isOpen_discrete _⟩

private lemma measurableSet_onePoint_fin2 (A : Set (OnePoint (Fin 2))) : MeasurableSet A :=
  let _ : OpensMeasurableSpace (OnePoint (Fin 2)) := ⟨le_rfl⟩
  (isOpen_onePoint_fin2 A).measurableSet

/-- Every singleton in `OnePoint (Fin 2)` is Borel measurable. -/
local instance instSingletonFin2 : MeasurableSingletonClass (OnePoint (Fin 2)) :=
  ⟨fun _ ↦ measurableSet_onePoint_fin2 _⟩

private lemma measurable_onePoint_fin2 {β : Type*} [MeasurableSpace β]
    (f : OnePoint (Fin 2) → β) : Measurable f :=
  fun s _ ↦ measurableSet_onePoint_fin2 (f ⁻¹' s)

private lemma measurable_prod_onePoint_nat {β : Type*} [MeasurableSpace β]
    (f : OnePoint (Fin 2) × ℕ → β) : Measurable f := by
  intro S _
  rw [show f ⁻¹' S = ⋃ p : {p : OnePoint (Fin 2) × ℕ // f p ∈ S}, ({p.1.1} ×ˢ {p.1.2}) by
    ext ⟨x, n⟩; simp]
  exact MeasurableSet.iUnion fun p ↦
    (measurableSet_onePoint_fin2 _).prod MeasurableSet.of_discrete

private lemma tendsto_of_isRightContinuous_of_le {β : Type*} [TopologicalSpace β]
    {g : ℝ≥0 → β} (hg : IsRightContinuous g) {t : ℝ≥0} {u : ℕ → ℝ≥0}
    (hu_le : ∀ n, t ≤ u n) (hu_tend : Tendsto u atTop (𝓝 t)) :
    Tendsto (fun n ↦ g (u n)) atTop (𝓝 (g t)) := by
  rw [tendsto_nhds]; intro U hU htU
  have h1 := eventually_nhdsWithin_iff.mp (hg t (hU.mem_nhds htU))
  filter_upwards [hu_tend h1] with n hn
  rcases eq_or_lt_of_le (hu_le n) with heq | hlt
  · change g (u n) ∈ U; rwa [← heq]
  · exact hn hlt

private lemma untopD_le_untopD {a b : WithTop ℝ≥0} (hab : a ≤ b) (hb : b < ⊤) :
    a.untopD 0 ≤ b.untopD 0 := by
  cases a with
  | top => exact absurd (hab.trans_lt hb) (lt_irrefl _)
  | coe ra => cases b with
    | top => exact absurd hb (lt_irrefl _)
    | coe rb => simpa only [WithTop.untopD_coe] using WithTop.coe_le_coe.mp hab

private def parityFin2 (k : ℕ) : Fin 2 := ⟨k % 2, Nat.mod_lt k two_pos⟩

private lemma parityFin2_add (m n : ℕ) :
    parityFin2 (m + n) = parityFin2 m + parityFin2 n := by
  apply Fin.ext; simp [parityFin2, Fin.val_add]

private lemma parityFin2_zero_iff (k : ℕ) : parityFin2 k = 0 ↔ k % 2 = 0 := by
  simp [parityFin2, Fin.ext_iff]

private lemma fin_two_cases (a : Fin 2) : a = 0 ∨ a = 1 := by fin_cases a <;> simp

private noncomputable def pSame (t : ℝ≥0) : ℝ := (1 + Real.exp (-2 * (t : ℝ))) / 2

private noncomputable def pFlip (t : ℝ≥0) : ℝ := (1 - Real.exp (-2 * (t : ℝ))) / 2

private lemma pSame_nonneg (t : ℝ≥0) : 0 ≤ pSame t := by
  dsimp only [pSame]; linarith [Real.exp_pos (-2 * (t : ℝ))]

private lemma pFlip_nonneg (t : ℝ≥0) : 0 ≤ pFlip t := by
  dsimp only [pFlip]
  linarith [Real.exp_le_one_iff.mpr (by nlinarith [t.coe_nonneg] : -2 * (t : ℝ) ≤ 0)]

private lemma pSame_add_pFlip (t : ℝ≥0) : pSame t + pFlip t = 1 := by
  dsimp only [pSame, pFlip]; ring

private lemma pSame_add (s t : ℝ≥0) :
    pSame (s + t) = pSame s * pSame t + pFlip s * pFlip t := by
  dsimp only [pSame, pFlip]
  rw [NNReal.coe_add, show -2 * ((s : ℝ) + t) = -2 * s + -2 * t by ring, Real.exp_add]; ring

private lemma pFlip_add (s t : ℝ≥0) :
    pFlip (s + t) = pSame s * pFlip t + pFlip s * pSame t := by
  dsimp only [pSame, pFlip]
  rw [NNReal.coe_add, show -2 * ((s : ℝ) + t) = -2 * s + -2 * t by ring, Real.exp_add]; ring

private lemma continuous_pSame : Continuous pSame :=
  (continuous_const.add
    (Real.continuous_exp.comp (continuous_const.mul NNReal.continuous_coe))).div_const 2

private lemma continuous_pFlip : Continuous pFlip :=
  (continuous_const.sub
    (Real.continuous_exp.comp (continuous_const.mul NNReal.continuous_coe))).div_const 2

private lemma poissonMeasure_parity_zero (t : ℝ≥0) :
    poissonMeasure t {k : ℕ | parityFin2 k = 0} = ENNReal.ofReal (pSame t) := by
  let f : ℕ → ℝ := fun k ↦ if parityFin2 k = 0 then 1 else 0
  have hf_nn : 0 ≤ f := fun k ↦ by dsimp [f]; split_ifs <;> norm_num
  have h01 (k : ℕ) : f k = (1 ^ k + (-1 : ℝ) ^ k) / 2 := by
    dsimp [f]
    rcases Nat.mod_two_eq_zero_or_one k with hk | hk
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd ((parityFin2_zero_iff k).mpr hk) h, one_pow,
        (Nat.even_iff.mpr hk).neg_one_pow]; norm_num
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h ((parityFin2_zero_iff k).not.mpr (by omega)),
        one_pow, (Nat.odd_iff.mpr hk).neg_one_pow]; norm_num
  have hcomb := ((TauCeti.Probability.hasSum_pow_poissonMeasure t 1).add
    (TauCeti.Probability.hasSum_pow_poissonMeasure t (-1))).div_const 2
  rw [show (Real.exp ((1 - 1) * (t : ℝ)) + Real.exp ((-1 - 1) * (t : ℝ))) / 2 = pSame t by
    simp [pSame]; ring_nf] at hcomb
  have hlint := TauCeti.Probability.lintegral_ofReal_poissonMeasure hf_nn t
    (hcomb.congr_fun fun k ↦ by rw [h01 k]; ring)
  have hset : (fun k : ℕ ↦ ENNReal.ofReal (f k)) =
      Set.indicator {k : ℕ | parityFin2 k = 0} 1 := by
    ext k; by_cases hk : parityFin2 k = 0 <;> simp [f, hk]
  rwa [hset, lintegral_indicator_one MeasurableSet.of_discrete] at hlint

private lemma poissonMeasure_parity_one (t : ℝ≥0) :
    poissonMeasure t {k : ℕ | parityFin2 k = 1} = ENNReal.ofReal (pFlip t) := by
  have hdisj : Disjoint {k : ℕ | parityFin2 k = 0} {k : ℕ | parityFin2 k = 1} :=
    Set.disjoint_left.mpr fun k h0 h1 ↦ by simp_all
  have huniv : {k : ℕ | parityFin2 k = 0} ∪ {k : ℕ | parityFin2 k = 1} = Set.univ := by
    ext k; exact iff_true_intro (fin_two_cases (parityFin2 k))
  have htot : poissonMeasure t {k : ℕ | parityFin2 k = 0} +
      poissonMeasure t {k : ℕ | parityFin2 k = 1} = 1 := by
    rw [← measure_union hdisj MeasurableSet.of_discrete, huniv, measure_univ]
  rw [poissonMeasure_parity_zero] at htot
  have hp : ENNReal.ofReal (pSame t) + ENNReal.ofReal (pFlip t) = 1 := by
    rw [← ENNReal.ofReal_add (pSame_nonneg t) (pFlip_nonneg t), pSame_add_pFlip, ENNReal.ofReal_one]
  exact (ENNReal.add_right_inj ENNReal.ofReal_ne_top).mp (htot.trans hp.symm)

private noncomputable def twoPointKernel (t : ℝ≥0) :
    Kernel (OnePoint (Fin 2)) (OnePoint (Fin 2)) where
  toFun x := match x with
    | OnePoint.infty => Measure.dirac OnePoint.infty
    | OnePoint.some a =>
        ENNReal.ofReal (pSame t) • Measure.dirac (OnePoint.some a) +
        ENNReal.ofReal (pFlip t) • Measure.dirac (OnePoint.some (a + 1))
  measurable' := measurable_onePoint_fin2 _

private lemma twoPointKernel_infty (t : ℝ≥0) :
    twoPointKernel t OnePoint.infty = Measure.dirac OnePoint.infty := rfl

private lemma twoPointKernel_some (t : ℝ≥0) (a : Fin 2) :
    twoPointKernel t (OnePoint.some a) =
      ENNReal.ofReal (pSame t) • Measure.dirac (OnePoint.some a) +
      ENNReal.ofReal (pFlip t) • Measure.dirac (OnePoint.some (a + 1)) := rfl

private lemma isMarkovKernel_twoPointKernel (t : ℝ≥0) : IsMarkovKernel (twoPointKernel t) := by
  refine ⟨fun x ↦ ⟨?_⟩⟩
  induction x using OnePoint.rec with
  | infty => simp [twoPointKernel_infty]
  | coe a =>
    rw [twoPointKernel_some]
    simp only [add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one]
    rw [← ENNReal.ofReal_add (pSame_nonneg t) (pFlip_nonneg t), pSame_add_pFlip, ENNReal.ofReal_one]

private lemma lintegral_twoPointKernel_some (t : ℝ≥0) (a : Fin 2)
    (φ : OnePoint (Fin 2) → ℝ≥0∞) :
    ∫⁻ y, φ y ∂twoPointKernel t (OnePoint.some a) =
      ENNReal.ofReal (pSame t) * φ (OnePoint.some a) +
        ENNReal.ofReal (pFlip t) * φ (OnePoint.some (a + 1)) := by
  have hm := measurable_onePoint_fin2 φ
  rw [twoPointKernel_some, lintegral_add_measure, lintegral_smul_measure,
    lintegral_smul_measure, lintegral_dirac' _ hm, lintegral_dirac' _ hm]
  rfl

private lemma integral_twoPointKernel_some (t : ℝ≥0) (a : Fin 2) (φ : OnePoint (Fin 2) → ℝ) :
    ∫ y, φ y ∂twoPointKernel t (OnePoint.some a) =
      pSame t * φ (OnePoint.some a) + pFlip t * φ (OnePoint.some (a + 1)) := by
  have hi (y : OnePoint (Fin 2)) (c : ℝ≥0∞) (hc : c ≠ ⊤) :
      Integrable φ (c • Measure.dirac y) := (integrable_dirac (a := y) eNorm_lt_top).smul_measure hc
  rw [twoPointKernel_some, integral_add_measure
    (hi _ _ ENNReal.ofReal_ne_top) (hi _ _ ENNReal.ofReal_ne_top),
    integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]
  simp only [ENNReal.toReal_ofReal (pSame_nonneg t), ENNReal.toReal_ofReal (pFlip_nonneg t),
    smul_eq_mul]

private lemma continuous_twoPointKernel_apply (y : OnePoint (Fin 2))
    (A : Set (OnePoint (Fin 2))) : Continuous (fun t : ℝ≥0 ↦ twoPointKernel t y A) := by
  classical
  induction y using OnePoint.rec with
  | infty => simp_rw [twoPointKernel_infty]; exact continuous_const
  | coe a =>
    have hA := measurableSet_onePoint_fin2 A
    have hrew (t : ℝ≥0) : twoPointKernel t (OnePoint.some a) A =
        ENNReal.ofReal (pSame t * (if OnePoint.some a ∈ A then 1 else 0) +
          pFlip t * (if OnePoint.some (a + 1) ∈ A then 1 else 0)) := by
      rw [twoPointKernel_some, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
        Measure.dirac_apply' _ hA, Measure.dirac_apply' _ hA,
        ENNReal.ofReal_add (mul_nonneg (pSame_nonneg t) (by split_ifs <;> norm_num))
          (mul_nonneg (pFlip_nonneg t) (by split_ifs <;> norm_num)),
        ENNReal.ofReal_mul (pSame_nonneg t), ENNReal.ofReal_mul (pFlip_nonneg t)]
      by_cases h0 : OnePoint.some a ∈ A <;> by_cases h1 : OnePoint.some (a + 1) ∈ A <;>
        simp [h0, h1]
    simp_rw [hrew]
    exact ENNReal.continuous_ofReal.comp
      ((continuous_pSame.mul continuous_const).add (continuous_pFlip.mul continuous_const))

private lemma twoPointKernel_comp (s t : ℝ≥0) :
    twoPointKernel s ∘ₖ twoPointKernel t = twoPointKernel (s + t) := by
  refine Kernel.ext fun x ↦ Measure.ext fun A _ ↦ ?_
  have hA := measurableSet_onePoint_fin2 A
  rw [Kernel.comp_apply' _ _ _ hA]
  induction x using OnePoint.rec with
  | infty => simp [twoPointKernel_infty, lintegral_dirac' _ (Kernel.measurable_coe _ hA)]
  | coe a =>
    rw [lintegral_twoPointKernel_some, twoPointKernel_some, twoPointKernel_some,
      twoPointKernel_some]
    have ha2 : a + 1 + 1 = a := by fin_cases a <;> rfl
    simp only [add_apply, smul_apply, smul_eq_mul, Measure.dirac_apply' _ hA, ha2]
    have hps : ENNReal.ofReal (pSame (s + t)) =
        ENNReal.ofReal (pSame t) * ENNReal.ofReal (pSame s) +
          ENNReal.ofReal (pFlip t) * ENNReal.ofReal (pFlip s) := by
      rw [pSame_add, ENNReal.ofReal_add (mul_nonneg (pSame_nonneg s) (pSame_nonneg t))
        (mul_nonneg (pFlip_nonneg s) (pFlip_nonneg t)),
        ENNReal.ofReal_mul (pSame_nonneg s), ENNReal.ofReal_mul (pFlip_nonneg s)]; ring
    have hpf : ENNReal.ofReal (pFlip (s + t)) =
        ENNReal.ofReal (pSame t) * ENNReal.ofReal (pFlip s) +
          ENNReal.ofReal (pFlip t) * ENNReal.ofReal (pSame s) := by
      rw [pFlip_add, ENNReal.ofReal_add (mul_nonneg (pSame_nonneg s) (pFlip_nonneg t))
        (mul_nonneg (pFlip_nonneg s) (pSame_nonneg t)),
        ENNReal.ofReal_mul (pSame_nonneg s), ENNReal.ofReal_mul (pFlip_nonneg s)]; ring
    rw [hps, hpf]; ring

private noncomputable def twoPointProb (x : OnePoint (Fin 2)) :
    Measure (OnePoint (Fin 2) × (ℕ → ℝ)) :=
  (Measure.dirac x).prod stdExpSpace

private lemma twoPointProb_isProbabilityMeasure (x : OnePoint (Fin 2)) :
    IsProbabilityMeasure (twoPointProb x) := by dsimp only [twoPointProb]; infer_instance

private lemma map_snd_twoPointProb (x : OnePoint (Fin 2)) :
    Measure.map Prod.snd (twoPointProb x) = stdExpSpace := by
  dsimp only [twoPointProb]; rw [Measure.map_snd_prod, measure_univ, one_smul]

private noncomputable def twoPointPath (t : ℝ≥0) (ω : OnePoint (Fin 2) × (ℕ → ℝ)) :
    OnePoint (Fin 2) :=
  ω.1.map (fun a ↦ a + parityFin2 (stdPoissonProcess t ω.2))

private lemma isCadlag_twoPointPath (ω : OnePoint (Fin 2) × (ℕ → ℝ)) :
    IsCadlag (fun t : ℝ≥0 ↦ twoPointPath t ω) := by
  induction h1 : ω.1 using OnePoint.rec with
  | infty =>
    have hconst : (fun t : ℝ≥0 ↦ twoPointPath t ω) = fun _ ↦ OnePoint.infty := by
      ext t; simp [twoPointPath, h1]
    rw [hconst]; exact IsCadlag.const
  | coe a =>
    have hcad := isCadlag_nat_of_monotone_isRightContinuous (monotone_stdPoissonProcess ω.2)
      (isRightContinuous_stdPoissonProcess ω.2)
    have hcomp : (fun t : ℝ≥0 ↦ twoPointPath t ω) =
        (fun k : ℕ ↦ OnePoint.some (a + parityFin2 k)) ∘
          fun t : ℝ≥0 ↦ stdPoissonProcess t ω.2 := by
      ext t; simp [twoPointPath, h1]
    rw [hcomp]
    exact hcad.continuous_comp continuous_of_discreteTopology

private lemma twoPointPath_cemetery_absorbed (ω : OnePoint (Fin 2) × (ℕ → ℝ)) {s t : ℝ≥0}
    (hs : twoPointPath s ω = OnePoint.infty) :
    twoPointPath t ω = OnePoint.infty := by
  induction h1 : ω.1 using OnePoint.rec with
  | infty => simp [twoPointPath, h1]
  | coe a => simp [twoPointPath, h1] at hs

private lemma measurable_twoPointPath (t : ℝ≥0) : Measurable (twoPointPath t) :=
  (measurable_prod_onePoint_nat (fun p ↦ p.1.map (fun a ↦ a + parityFin2 p.2))).comp
    (measurable_fst.prodMk ((measurable_stdPoissonProcess t).comp measurable_snd))

private noncomputable def twoPointHist (r : ℝ≥0) (w : ℕ → ℝ) (q : Set.Iic r) : ℕ :=
  stdPoissonProcess q.1 w

private noncomputable def twoPointProj (r : ℝ≥0) (ω : OnePoint (Fin 2) × (ℕ → ℝ)) :
    OnePoint (Fin 2) × (Set.Iic r → ℕ) :=
  (ω.1, twoPointHist r ω.2)

private lemma measurable_twoPointHist (r : ℝ≥0) : Measurable (twoPointHist r) :=
  measurable_pi_iff.mpr fun q ↦ measurable_stdPoissonProcess q.1

private noncomputable def twoPointRawFilt :
    Filtration ℝ≥0 (inferInstance : MeasurableSpace (OnePoint (Fin 2) × (ℕ → ℝ))) where
  seq t := MeasurableSpace.comap (twoPointProj t) inferInstance
  mono' s t hst := by
    let res : OnePoint (Fin 2) × (Set.Iic t → ℕ) → OnePoint (Fin 2) × (Set.Iic s → ℕ) :=
      fun p ↦ (p.1, fun q ↦ p.2 ⟨q.1, q.2.trans hst⟩)
    have hres : Measurable res := measurable_fst.prodMk
      (measurable_pi_iff.mpr fun q ↦ (measurable_pi_apply _).comp measurable_snd)
    dsimp only
    rw [show twoPointProj s = res ∘ twoPointProj t from rfl, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono hres.comap_le
  le' t := (measurable_fst.prodMk ((measurable_twoPointHist t).comp measurable_snd)).comap_le

private lemma twoPointPath_measurable_rawFilt (t : ℝ≥0) :
    Measurable[twoPointRawFilt t] (twoPointPath t) := by
  have hproj : Measurable[twoPointRawFilt t] (twoPointProj t) :=
    (measurable_iff_comap_le (f := twoPointProj t)).mpr le_rfl
  exact (measurable_prod_onePoint_nat (fun p ↦ p.1.map (fun a ↦ a + parityFin2 p.2))).comp
    (measurable_fst.prodMk
      ((measurable_pi_apply (⟨t, le_rfl⟩ : Set.Iic t)).comp measurable_snd) |>.comp hproj)

private lemma lintegral_twoPointProb (x : OnePoint (Fin 2))
    {F : OnePoint (Fin 2) × (ℕ → ℝ) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ ω, F ω ∂twoPointProb x = ∫⁻ w, F (x, w) ∂stdExpSpace := by
  dsimp only [twoPointProb]; rw [lintegral_prod _ hF.aemeasurable]
  exact lintegral_dirac' _ (measurable_onePoint_fin2 _)

private lemma integral_twoPointProb (x : OnePoint (Fin 2))
    {F : OnePoint (Fin 2) × (ℕ → ℝ) → ℝ} (hF : Integrable F (twoPointProb x)) :
    ∫ ω, F ω ∂twoPointProb x = ∫ w, F (x, w) ∂stdExpSpace := by
  dsimp only [twoPointProb]; rw [integral_prod _ hF, integral_dirac]

private lemma twoPointProb_apply (x : OnePoint (Fin 2))
    {S : Set (OnePoint (Fin 2) × (ℕ → ℝ))} (hS : MeasurableSet S) :
    twoPointProb x S = stdExpSpace {w | (x, w) ∈ S} := by
  have h1 := lintegral_twoPointProb x (measurable_one.indicator hS)
  rw [lintegral_indicator_one hS] at h1
  have hind : (fun w ↦ S.indicator (1 : OnePoint (Fin 2) × (ℕ → ℝ) → ℝ≥0∞) (x, w)) =
      ({w : ℕ → ℝ | (x, w) ∈ S}).indicator 1 := by ext w; simp [Set.indicator]
  have hm : MeasurableSet {w : ℕ → ℝ | (x, w) ∈ S} :=
    hS.preimage (measurable_const.prodMk measurable_id)
  rw [hind, lintegral_indicator_one hm] at h1
  exact h1

private lemma twoPointProb_law_shift (t : ℝ≥0) (y : OnePoint (Fin 2))
    (A : Set (OnePoint (Fin 2))) :
    stdExpSpace {w | y.map (fun a ↦ a + parityFin2 (stdPoissonProcess t w)) ∈ A} =
      twoPointKernel t y A := by
  classical
  have hA := measurableSet_onePoint_fin2 A
  induction y using OnePoint.rec with
  | infty =>
    rw [twoPointKernel_infty, Measure.dirac_apply' _ hA]
    by_cases h : OnePoint.infty ∈ A <;> simp [h]
  | coe a =>
    rw [twoPointKernel_some, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
      Measure.dirac_apply' _ hA, Measure.dirac_apply' _ hA]
    have hp (d : Fin 2) : stdExpSpace {w | parityFin2 (stdPoissonProcess t w) = d} =
        poissonMeasure t {k : ℕ | parityFin2 k = d} := by
      rw [← (hasLaw_stdPoissonProcess t).map_eq,
        Measure.map_apply (measurable_stdPoissonProcess t) MeasurableSet.of_discrete]; rfl
    have h0 := (hp 0).trans (poissonMeasure_parity_zero t)
    have h1 := (hp 1).trans (poissonMeasure_parity_one t)
    let S0 := if OnePoint.some a ∈ A then {w | parityFin2 (stdPoissonProcess t w) = 0} else ∅
    let S1 := if OnePoint.some (a + 1) ∈ A then {w | parityFin2 (stdPoissonProcess t w) = 1} else ∅
    have hset : {w | OnePoint.some (a + parityFin2 (stdPoissonProcess t w)) ∈ A} = S0 ∪ S1 := by
      ext w; simp only [S0, S1, Set.mem_ofPred_eq, Set.mem_union]
      rcases fin_two_cases (parityFin2 (stdPoissonProcess t w)) with hk | hk <;>
        by_cases ha0 : OnePoint.some a ∈ A <;> by_cases ha1 : OnePoint.some (a + 1) ∈ A <;>
        simp [hk, ha0, ha1]
    have hdisj : Disjoint S0 S1 := Set.disjoint_left.mpr fun w hw0 hw1 ↦ by
      dsimp only [S0, S1] at hw0 hw1; split_ifs at hw0 hw1 <;> simp_all
    have hm1 : MeasurableSet S1 := by
      dsimp only [S1]; split_ifs
      · exact (Measurable.comp (measurable_from_top (f := parityFin2))
          (measurable_stdPoissonProcess t)) (measurableSet_singleton 1)
      · exact MeasurableSet.empty
    change stdExpSpace {w | OnePoint.some (a + parityFin2 (stdPoissonProcess t w)) ∈ A} = _
    rw [hset, measure_union hdisj hm1]
    dsimp only [S0, S1]
    by_cases ha0 : OnePoint.some a ∈ A <;> by_cases ha1 : OnePoint.some (a + 1) ∈ A <;>
      simp [ha0, ha1, h0, h1]

private lemma twoPoint_law_eq_transition (t : ℝ≥0) (x : OnePoint (Fin 2)) :
    Measure.map (twoPointPath t) (twoPointProb x) = twoPointKernel t x := by
  refine Measure.ext fun A _ ↦ ?_
  have hA := measurableSet_onePoint_fin2 A
  rw [Measure.map_apply (measurable_twoPointPath t) hA,
    twoPointProb_apply x ((measurable_twoPointPath t) hA)]
  exact twoPointProb_law_shift t x A

private lemma twoPoint_rawFilt_slice {r : ℝ≥0} {B : Set (OnePoint (Fin 2) × (ℕ → ℝ))}
    (hB : MeasurableSet[twoPointRawFilt r] B) (x : OnePoint (Fin 2)) :
    MeasurableSet[MeasurableSpace.comap (twoPointHist r) inferInstance] {w | (x, w) ∈ B} := by
  obtain ⟨S, hS, rfl⟩ := hB
  exact ⟨{g | (x, g) ∈ S}, hS.preimage (measurable_const.prodMk measurable_id), rfl⟩

private lemma twoPointHist_indep_future (r : ℝ≥0) :
    IndepFun (fun w (δ : ℝ≥0) ↦ stdPoissonProcess (r + δ) w - stdPoissonProcess r w)
      (twoPointHist r) stdExpSpace :=
  (TauCeti.Probability.indepFun_renewalCountNat_future_history_of_expMeasure
    (T := stdPoissonInterarrival) (r := 1) measurable_stdPoissonInterarrival
    iIndepFun_stdPoissonInterarrival hasLaw_stdPoissonInterarrival r).congr
    (Eventually.of_forall fun _ ↦ funext fun _ ↦ by simp [stdPoissonProcess_def])
    (Eventually.of_forall fun _ ↦ funext fun _ ↦ by simp [twoPointHist, stdPoissonProcess_def])

private lemma twoPointHist_indep_sub {r u : ℝ≥0} (hru : r ≤ u) :
    IndepFun (fun w ↦ stdPoissonProcess u w - stdPoissonProcess r w)
      (twoPointHist r) stdExpSpace := by
  have hcomp : (fun w ↦ stdPoissonProcess u w - stdPoissonProcess r w) =
      (fun g : ℝ≥0 → ℕ ↦ g (u - r)) ∘
        (fun w (δ : ℝ≥0) ↦ stdPoissonProcess (r + δ) w - stdPoissonProcess r w) := by
    ext w; simp [add_tsub_cancel_of_le hru]
  rw [hcomp]; exact (twoPointHist_indep_future r).comp (measurable_pi_apply (u - r)) measurable_id

private lemma twoPoint_raw_markov (x : OnePoint (Fin 2)) {r u : ℝ≥0} (hru : r ≤ u)
    {B : Set (OnePoint (Fin 2) × (ℕ → ℝ))} (hB : MeasurableSet[twoPointRawFilt r] B)
    (A : Set (OnePoint (Fin 2))) :
    twoPointProb x (B ∩ twoPointPath u ⁻¹' A) =
      ∫⁻ ω in B, twoPointKernel (u - r) (twoPointPath r ω) A ∂(twoPointProb x) := by
  have hA := measurableSet_onePoint_fin2 A
  have hBm : MeasurableSet B := twoPointRawFilt.le r _ hB
  let Bw : Set (ℕ → ℝ) := {w | (x, w) ∈ B}
  have hBw_comap := twoPoint_rawFilt_slice hB x
  have hinc_meas : Measurable (fun w ↦ stdPoissonProcess u w - stdPoissonProcess r w) :=
    (measurable_stdPoissonProcess u).sub (measurable_stdPoissonProcess r)
  have hpath_eq (w : ℕ → ℝ) : twoPointPath u (x, w) = (twoPointPath r (x, w)).map
      (fun a ↦ a + parityFin2 (stdPoissonProcess u w - stdPoissonProcess r w)) := by
    induction x using OnePoint.rec with
    | infty => simp [twoPointPath]
    | coe a₀ =>
      simp only [twoPointPath, OnePoint.map_some, OnePoint.some_eq_iff]
      rw [add_assoc, ← parityFin2_add, add_tsub_cancel_of_le (monotone_stdPoissonProcess w hru)]
  have hshift_y (y : OnePoint (Fin 2)) :
      stdExpSpace {w | y.map (fun b ↦
        b + parityFin2 (stdPoissonProcess u w - stdPoissonProcess r w)) ∈ A} =
        twoPointKernel (u - r) y A := by
    induction y using OnePoint.rec with
    | infty =>
      rw [twoPointKernel_infty, Measure.dirac_apply' _ hA]
      by_cases h : OnePoint.infty ∈ A <;> simp [h]
    | coe b =>
      have hmap_eq := (hasLaw_sub_stdPoissonProcess hru).map_eq.trans
        (hasLaw_stdPoissonProcess (u - r)).map_eq.symm
      let Tset : Set ℕ := {k : ℕ | OnePoint.some (b + parityFin2 k) ∈ A}
      have h1 : stdExpSpace ((fun w ↦ stdPoissonProcess u w - stdPoissonProcess r w) ⁻¹' Tset) =
          stdExpSpace ((stdPoissonProcess (u - r)) ⁻¹' Tset) := by
        rw [← Measure.map_apply hinc_meas MeasurableSet.of_discrete,
          ← Measure.map_apply (measurable_stdPoissonProcess _) MeasurableSet.of_discrete, hmap_eq]
      exact h1.trans (twoPointProb_law_shift (u - r) (OnePoint.some b) A)
  let piece (y : OnePoint (Fin 2)) : Set (ℕ → ℝ) := Bw ∩ {w | twoPointPath r (x, w) = y}
  have hm_piece (y : OnePoint (Fin 2)) :
      MeasurableSet[MeasurableSpace.comap (twoPointHist r) inferInstance] (piece y) := by
    have hm_y : Measurable (fun g : Set.Iic r → ℕ ↦
        x.map (fun a ↦ a + parityFin2 (g ⟨r, le_rfl⟩))) :=
      (measurable_from_top (f := fun n : ℕ ↦ x.map (fun a ↦ a + parityFin2 n))).comp
        (measurable_pi_apply (⟨r, le_rfl⟩ : Set.Iic r))
    exact hBw_comap.inter ⟨_, hm_y (measurableSet_onePoint_fin2 {y}), rfl⟩
  have hm_piece' (y : OnePoint (Fin 2)) : MeasurableSet (piece y) :=
    (measurable_twoPointHist r).comap_le _ (hm_piece y)
  have hlhs : twoPointProb x (B ∩ twoPointPath u ⁻¹' A) =
      ∑ y : OnePoint (Fin 2), stdExpSpace (piece y) * twoPointKernel (u - r) y A := by
    rw [twoPointProb_apply x (hBm.inter ((measurable_twoPointPath u) hA))]
    let incSet (y : OnePoint (Fin 2)) : Set (ℕ → ℝ) :=
      {w | y.map (fun b ↦ b + parityFin2 (stdPoissonProcess u w - stdPoissonProcess r w)) ∈ A}
    have hw_eq : {w | (x, w) ∈ B ∩ twoPointPath u ⁻¹' A} =
        ⋃ y : OnePoint (Fin 2), piece y ∩ incSet y := by
      ext w; simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage, Set.mem_iUnion,
        piece, Bw, incSet]
      exact ⟨fun ⟨hwB, hwA⟩ ↦ ⟨twoPointPath r (x, w), ⟨hwB, rfl⟩, by rwa [← hpath_eq w]⟩,
        fun ⟨y, ⟨hwB, hy⟩, hwA⟩ ↦ ⟨hwB, by rwa [hpath_eq w, hy]⟩⟩
    have hdisj : Pairwise fun y₁ y₂ ↦ Disjoint (piece y₁ ∩ incSet y₁) (piece y₂ ∩ incSet y₂) :=
      fun _ _ hne ↦ Set.disjoint_left.mpr fun _ h1 h2 ↦ hne (h1.1.2.symm.trans h2.1.2)
    have hm_inc (y : OnePoint (Fin 2)) : MeasurableSet (incSet y) :=
      ((measurable_from_top (f := fun k : ℕ ↦ y.map (fun b ↦ b + parityFin2 k))).comp
        hinc_meas) hA
    rw [hw_eq, measure_iUnion hdisj fun y ↦ (hm_piece' y).inter (hm_inc y), tsum_fintype]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    obtain ⟨Sy, hSy, hSy_eq⟩ := hm_piece y
    have hind := indepFun_iff_measure_inter_preimage_eq_mul.mp (twoPointHist_indep_sub hru).symm
      Sy {k : ℕ | y.map (fun b ↦ b + parityFin2 k) ∈ A} hSy MeasurableSet.of_discrete
    rw [hSy_eq] at hind
    exact hind.trans (congrArg (stdExpSpace (piece y) * ·) (hshift_y y))
  have hrhs : ∫⁻ ω in B, twoPointKernel (u - r) (twoPointPath r ω) A ∂(twoPointProb x) =
      ∑ y : OnePoint (Fin 2), stdExpSpace (piece y) * twoPointKernel (u - r) y A := by
    have hm_ker : Measurable (fun ω ↦ twoPointKernel (u - r) (twoPointPath r ω) A) :=
      (Kernel.measurable_coe _ hA).comp (measurable_twoPointPath r)
    rw [← lintegral_indicator hBm, lintegral_twoPointProb x (hm_ker.indicator hBm)]
    have hrew : (fun w ↦ (B.indicator (fun ω ↦ twoPointKernel (u - r) (twoPointPath r ω) A))
        (x, w)) = fun w ↦ ∑ y : OnePoint (Fin 2),
          (piece y).indicator (fun _ ↦ twoPointKernel (u - r) y A) w := by
      ext w; by_cases hw : w ∈ Bw
      · have hmem : w ∈ piece (twoPointPath r (x, w)) := ⟨hw, rfl⟩
        rw [Set.indicator_of_mem (show (x, w) ∈ B from hw),
          Finset.sum_eq_single (twoPointPath r (x, w))]
        · rw [Set.indicator_of_mem hmem]
        · intro y _ hy
          have hnot : w ∉ piece y := fun h ↦ hy h.2.symm
          rw [Set.indicator_of_notMem hnot]
        · intro hy; exact absurd (Finset.mem_univ _) hy
      · rw [Set.indicator_of_notMem (show (x, w) ∉ B from hw)]
        exact (Finset.sum_eq_zero fun y _ ↦ by
          have hnot : w ∉ piece y := fun h ↦ hw h.1
          rw [Set.indicator_of_notMem hnot]).symm
    rw [hrew, lintegral_finsetSum _ fun y _ ↦ measurable_const.indicator (hm_piece' y)]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [lintegral_indicator (hm_piece' y), setLIntegral_const, mul_comm]
  exact hlhs.trans hrhs.symm

private lemma twoPoint_markov_property (x : OnePoint (Fin 2)) (s t : ℝ≥0)
    {B : Set (OnePoint (Fin 2) × (ℕ → ℝ))} (hB : MeasurableSet[twoPointRawFilt.rightCont s] B)
    {A : Set (OnePoint (Fin 2))} (hA : MeasurableSet A) :
    twoPointProb x (B ∩ twoPointPath (s + t) ⁻¹' A) =
      ∫⁻ ω in B, twoPointKernel t (twoPointPath s ω) A ∂(twoPointProb x) := by
  have hBm : MeasurableSet B := twoPointRawFilt.rightCont.le s _ hB
  rcases eq_or_ne t 0 with rfl | ht0
  · simp only [add_zero]
    have hk0 (y : OnePoint (Fin 2)) : twoPointKernel 0 y A = A.indicator 1 y := by
      induction y using OnePoint.rec with
      | infty => rw [twoPointKernel_infty, Measure.dirac_apply' _ hA]
      | coe a =>
        rw [twoPointKernel_some, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
          show pSame 0 = 1 by simp [pSame], show pFlip 0 = 0 by simp [pFlip],
          ENNReal.ofReal_one, ENNReal.ofReal_zero, one_mul, zero_mul, add_zero,
          Measure.dirac_apply' _ hA]
    simp_rw [hk0]
    rw [← lintegral_indicator hBm,
      show B.indicator (fun ω ↦ A.indicator 1 (twoPointPath s ω)) =
        (B ∩ twoPointPath s ⁻¹' A).indicator 1 by
        ext ω; by_cases h1 : ω ∈ B <;> by_cases h2 : twoPointPath s ω ∈ A <;> simp [h1, h2],
      lintegral_indicator_one (hBm.inter ((measurable_twoPointPath s) hA))]
  · have ht : 0 < t := pos_iff_ne_zero.mpr ht0
    let sn (n : ℕ) : ℝ≥0 := s + t / ((n : ℝ≥0) + 2)
    have hsn_gt (n : ℕ) : s < sn n := lt_add_of_pos_right s (div_pos ht (by positivity))
    have hsn_le (n : ℕ) : sn n ≤ s + t :=
      add_le_add_right (div_le_self ht.le (by norm_cast; omega)) s
    have hB_sn (n : ℕ) : MeasurableSet[twoPointRawFilt (sn n)] B := by
      rw [Filtration.rightCont_eq] at hB
      exact MeasurableSpace.measurableSet_iInf.mp
        (MeasurableSpace.measurableSet_iInf.mp hB (sn n)) (hsn_gt n)
    have heq_n (n : ℕ) : twoPointProb x (B ∩ twoPointPath (s + t) ⁻¹' A) =
        ∫⁻ ω in B, twoPointKernel (s + t - sn n) (twoPointPath (sn n) ω) A ∂(twoPointProb x) :=
      twoPoint_raw_markov x (hsn_le n) (hB_sn n) A
    let F (n : ℕ) (ω : OnePoint (Fin 2) × (ℕ → ℝ)) : ℝ≥0∞ :=
      twoPointKernel (s + t - sn n) (twoPointPath (sn n) ω) A
    have hF_meas (n : ℕ) : Measurable (F n) :=
      (Kernel.measurable_coe _ hA).comp (measurable_twoPointPath (sn n))
    have hF_le (n : ℕ) (ω) : F n ω ≤ 1 := by
      have := isMarkovKernel_twoPointKernel (s + t - sn n)
      exact (measure_mono (Set.subset_univ _)).trans_eq measure_univ
    have hdiv_r : Tendsto (fun n : ℕ ↦ (t : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hdiv_nn : Tendsto (fun n : ℕ ↦ t / ((n : ℝ≥0) + 2)) atTop (𝓝 (0 : ℝ≥0)) := by
      rw [← NNReal.tendsto_coe]
      simpa [NNReal.coe_div, NNReal.coe_add, NNReal.coe_natCast] using hdiv_r
    have hsn_tendsto : Tendsto sn atTop (𝓝 s) := by
      simpa [sn] using tendsto_const_nhds.add hdiv_nn
    have hsub_tendsto : Tendsto (fun n : ℕ ↦ s + t - sn n) atTop (𝓝 t) := by
      have hsub : (fun n : ℕ ↦ s + t - sn n) = fun n : ℕ ↦ t - t / ((n : ℝ≥0) + 2) := by
        ext n; simp [sn, tsub_add_eq_tsub_tsub]
      rw [hsub, ← NNReal.tendsto_coe]
      have hc : (fun n : ℕ ↦ ((t - t / ((n : ℝ≥0) + 2) : ℝ≥0) : ℝ)) =
          fun n : ℕ ↦ (t : ℝ) - (t : ℝ) / ((n : ℝ) + 2) := by
        ext n; rw [NNReal.coe_sub (div_le_self ht.le (by norm_cast; omega))]; push_cast; rfl
      rw [hc]; simpa using tendsto_const_nhds.sub hdiv_r
    have hpt (ω) : Tendsto (fun n ↦ F n ω) atTop (𝓝 (twoPointKernel t (twoPointPath s ω) A)) := by
      have hev := (tendsto_of_isRightContinuous_of_le (isCadlag_twoPointPath ω).isRightContinuous
        (fun n ↦ (hsn_gt n).le) hsn_tendsto)
        ((isOpen_onePoint_fin2 {twoPointPath s ω}).mem_nhds rfl)
      refine (((continuous_twoPointKernel_apply (twoPointPath s ω) A).tendsto t).comp
        hsub_tendsto).congr' ?_
      filter_upwards [hev] with n hn
      change twoPointPath (sn n) ω = twoPointPath s ω at hn
      dsimp only [Function.comp_apply, F]; rw [hn]
    have hbound : ∫⁻ _ in B, (1 : ℝ≥0∞) ∂(twoPointProb x) ≠ ⊤ := by
      have := twoPointProb_isProbabilityMeasure x; rw [setLIntegral_one]; exact measure_ne_top _ _
    have htend := tendsto_lintegral_of_dominated_convergence (fun _ ↦ (1 : ℝ≥0∞)) hF_meas
      (fun n ↦ ae_of_all _ (hF_le n)) hbound (ae_of_all _ hpt)
    exact tendsto_const_nhds_iff.mp (htend.congr fun n ↦ (heq_n n).symm)

private lemma twoPoint_strong_markov (x : OnePoint (Fin 2))
    {τ : OnePoint (Fin 2) × (ℕ → ℝ) → WithTop ℝ≥0}
    (hτ : IsStoppingTime twoPointRawFilt.rightCont τ) (t : ℝ≥0)
    {B : Set (OnePoint (Fin 2) × (ℕ → ℝ))} (hB : MeasurableSet[hτ.measurableSpace] B)
    {A : Set (OnePoint (Fin 2))} (hA : MeasurableSet A) :
    twoPointProb x (B ∩ {ω | τ ω < ⊤} ∩ {ω | twoPointPath ((τ ω).untopD 0 + t) ω ∈ A}) =
      ∫⁻ ω in B ∩ {ω | τ ω < ⊤},
        twoPointKernel t (twoPointPath ((τ ω).untopD 0) ω) A ∂(twoPointProb x) := by
  let q (k m : ℕ) : ℝ≥0 := (m : ℝ≥0) / (2 : ℝ≥0) ^ k
  let D (k : ℕ) : ℕ → Set (OnePoint (Fin 2) × (ℕ → ℝ))
    | 0 => {ω | τ ω ≤ (0 : ℝ≥0)}
    | m + 1 => {ω | (q k m : WithTop ℝ≥0) < τ ω ∧ τ ω ≤ q k (m + 1)}
  have hD_meas (k m : ℕ) : MeasurableSet[twoPointRawFilt.rightCont (q k m)] (B ∩ D k m) := by
    have hBm := (hτ.measurableSet B).mp hB
    cases m with
    | zero => rw [show q k 0 = 0 by simp [q]]; exact hBm.2 0
    | succ m =>
      have hle : q k m ≤ q k (m + 1) :=
        div_le_div_of_nonneg_right (by norm_cast; omega) (by positivity)
      rw [show B ∩ D k (m + 1) = (B ∩ {ω | τ ω ≤ q k (m + 1)}) ∩
          {ω | (q k m : WithTop ℝ≥0) < τ ω} by ext ω; simp [D]; tauto]
      exact (hBm.2 (q k (m + 1))).inter
        (twoPointRawFilt.rightCont.mono hle _ (hτ.measurableSet_gt (q k m)))
  have hD_meas_tot (k m : ℕ) : MeasurableSet (B ∩ D k m) :=
    twoPointRawFilt.rightCont.le (q k m) _ (hD_meas k m)
  have hD_disj (k : ℕ) : Pairwise fun m₁ m₂ ↦ Disjoint (B ∩ D k m₁) (B ∩ D k m₂) := by
    have hlt {m₁ m₂ : ℕ} (hlt : m₁ < m₂) : Disjoint (B ∩ D k m₁) (B ∩ D k m₂) := by
      rw [Set.disjoint_left]; intro ω ⟨_, h1⟩ ⟨_, h2⟩
      cases m₂ with
      | zero => omega
      | succ m₂ =>
        have hq : (q k m₁ : WithTop ℝ≥0) ≤ q k m₂ := by
          exact_mod_cast div_le_div_of_nonneg_right
            (by exact_mod_cast Nat.lt_succ_iff.mp hlt) (by positivity)
        cases m₁ with
        | zero => simp only [D, Set.mem_ofPred_eq] at h1 h2
                  exact not_lt.mpr (h1.trans (by simpa [q] using hq)) h2.1
        | succ m₁ => exact not_lt.mpr (h1.2.trans hq) h2.1
    intro m₁ m₂ hne; rcases lt_or_gt_of_ne hne with h | h
    · exact hlt h
    · exact (hlt h).symm
  have hD_union (k : ℕ) : ⋃ m, (B ∩ D k m) = B ∩ {ω | τ ω < ⊤} := by
    ext ω; simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq]
    refine ⟨fun ⟨m, hwB, hwm⟩ ↦ ⟨hwB, ?_⟩, fun ⟨hwB, hwfin⟩ ↦ ?_⟩
    · cases m with
      | zero => exact hwm.trans_lt (WithTop.coe_lt_top _)
      | succ m => exact hwm.2.trans_lt (WithTop.coe_lt_top _)
    · lift τ ω to ℝ≥0 using hwfin.ne with r hr
      rcases eq_or_ne r 0 with rfl | hr0
      · exact ⟨0, hwB, by simp [D, ← hr]⟩
      · let m := Nat.ceil ((2 : ℝ) ^ k * (r : ℝ)) - 1
        have hpos : 0 < Nat.ceil ((2 : ℝ) ^ k * (r : ℝ)) :=
          Nat.ceil_pos.mpr (mul_pos (by positivity) (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hr0)))
        have hm1 : m + 1 = Nat.ceil ((2 : ℝ) ^ k * (r : ℝ)) := Nat.sub_add_cancel hpos
        have h2 : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
        refine ⟨m + 1, hwB, ?_, ?_⟩
        · rw [← hr, WithTop.coe_lt_coe, ← NNReal.coe_lt_coe]; dsimp only [q]; push_cast
          have hm_lt : (m : ℝ) < (2 : ℝ) ^ k * (r : ℝ) := by
            exact_mod_cast Nat.lt_ceil.mp (show m < Nat.ceil ((2 : ℝ) ^ k * (r : ℝ)) by omega)
          exact (div_lt_iff₀ h2).mpr (by linarith)
        · rw [← hr, WithTop.coe_le_coe, ← NNReal.coe_le_coe]; dsimp only [q]; push_cast
          have hle_c : (2 : ℝ) ^ k * (r : ℝ) ≤ (m + 1 : ℝ) := by
            exact_mod_cast (hm1 ▸ Nat.le_ceil ((2 : ℝ) ^ k * (r : ℝ)))
          exact (le_div_iff₀ h2).mpr (by linarith)
  have hBfin_meas : MeasurableSet (B ∩ {ω | τ ω < ⊤}) := by
    rw [← hD_union 0]; exact MeasurableSet.iUnion (hD_meas_tot 0)
  let σ (k : ℕ) (ω : OnePoint (Fin 2) × (ℕ → ℝ)) : ℝ≥0 :=
    q k (Nat.ceil ((2 : ℝ) ^ k * (((τ ω).untopD (0 : ℝ≥0) : ℝ≥0) : ℝ)))
  have hσ_eq {k m : ℕ} {ω : OnePoint (Fin 2) × (ℕ → ℝ)} (hω : ω ∈ B ∩ D k m) :
      σ k ω = q k m := by
    have hm := hω.2
    cases m with
    | zero => have h0 : τ ω = 0 := le_antisymm hm bot_le; simp [σ, q, h0]
    | succ m =>
      lift τ ω to ℝ≥0 using (hm.2.trans_lt (WithTop.coe_lt_top _)).ne with r hr
      have hlt : (q k m : ℝ) < (r : ℝ) := by
        exact_mod_cast WithTop.coe_lt_coe.mp (hr ▸ hm.1)
      have hle : (r : ℝ) ≤ (q k (m + 1) : ℝ) := by
        exact_mod_cast WithTop.coe_le_coe.mp (hr ▸ hm.2)
      have h2 : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
      dsimp only [q] at hlt hle; push_cast at hlt hle
      rw [div_lt_iff₀ h2] at hlt; rw [le_div_iff₀ h2] at hle
      have hceil : Nat.ceil ((2 : ℝ) ^ k * (r : ℝ)) = m + 1 := le_antisymm
        (Nat.ceil_le.mpr (by exact_mod_cast (by linarith : (2 : ℝ) ^ k * r ≤ m + 1)))
        (Nat.succ_le_of_lt (Nat.lt_ceil.mpr
          (by exact_mod_cast (by linarith : (m : ℝ) < 2 ^ k * r))))
      simp only [σ, ← hr, WithTop.untopD_coe, hceil]
  have hσ_ge {ω : OnePoint (Fin 2) × (ℕ → ℝ)} (hω : τ ω < ⊤) (k : ℕ) :
      (τ ω).untopD 0 ≤ σ k ω := by
    lift τ ω to ℝ≥0 using hω.ne with r hr
    simp only [← hr, WithTop.untopD_coe, ← NNReal.coe_le_coe, σ, q]; push_cast
    exact (le_div_iff₀ (by positivity : (0 : ℝ) < 2 ^ k)).mpr
      (by rw [mul_comm]; exact Nat.le_ceil _)
  have hσ_tendsto {ω : OnePoint (Fin 2) × (ℕ → ℝ)} (hω : τ ω < ⊤) :
      Tendsto (fun k ↦ σ k ω) atTop (𝓝 ((τ ω).untopD 0)) := by
    lift τ ω to ℝ≥0 using hω.ne with r hr
    simp only [WithTop.untopD_coe, ← NNReal.tendsto_coe]
    have hpow : Tendsto (fun k : ℕ ↦ (1 : ℝ) / (2 : ℝ) ^ k) atTop (𝓝 0) := by
      simpa [one_div] using
        tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num : (2 : ℝ)⁻¹ < 1)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using tendsto_const_nhds.add hpow)
      (fun k ↦ NNReal.coe_le_coe.mpr (by
        have h := hσ_ge (hr ▸ WithTop.coe_lt_top r) k
        rwa [← hr, WithTop.untopD_coe] at h))
      (fun k ↦ ?_)
    dsimp only [σ, q, Function.comp_apply]; push_cast
    rw [← hr, WithTop.untopD_coe, div_le_iff₀ (by positivity : (0 : ℝ) < 2 ^ k)]
    have hc := Nat.ceil_lt_add_one (by positivity : 0 ≤ (2 : ℝ) ^ k * (r : ℝ))
    have hmul : ((r : ℝ) + 1 / (2 : ℝ) ^ k) * (2 : ℝ) ^ k = (2 : ℝ) ^ k * (r : ℝ) + 1 := by
      field_simp
    rw [one_div] at hmul; linarith
  let FL (k : ℕ) (ω : OnePoint (Fin 2) × (ℕ → ℝ)) : ℝ≥0∞ :=
    ∑' m, (B ∩ D k m).indicator (fun ω ↦ A.indicator 1 (twoPointPath (q k m + t) ω)) ω
  let FR (k : ℕ) (ω : OnePoint (Fin 2) × (ℕ → ℝ)) : ℝ≥0∞ :=
    ∑' m, (B ∩ D k m).indicator (fun ω ↦ twoPointKernel t (twoPointPath (q k m) ω) A) ω
  have hFL_meas (k : ℕ) : Measurable (FL k) := Measurable.tsum fun m ↦
    ((measurable_one.indicator hA).comp (measurable_twoPointPath (q k m + t))).indicator
      (hD_meas_tot k m)
  have hFR_meas (k : ℕ) : Measurable (FR k) := Measurable.tsum fun m ↦
    ((Kernel.measurable_coe _ hA).comp (measurable_twoPointPath (q k m))).indicator
      (hD_meas_tot k m)
  have heq_k (k : ℕ) : ∫⁻ ω, FL k ω ∂(twoPointProb x) = ∫⁻ ω, FR k ω ∂(twoPointProb x) := by
    dsimp only [FL, FR]
    have hmL (m : ℕ) : AEMeasurable
        (fun ω ↦ (B ∩ D k m).indicator
          (fun ω ↦ A.indicator (1 : OnePoint (Fin 2) → ℝ≥0∞) (twoPointPath (q k m + t) ω)) ω)
        (twoPointProb x) :=
      (((measurable_one.indicator hA).comp (measurable_twoPointPath (q k m + t))).indicator
        (hD_meas_tot k m)).aemeasurable
    have hmR (m : ℕ) : AEMeasurable
        (fun ω ↦ (B ∩ D k m).indicator (fun ω ↦ twoPointKernel t (twoPointPath (q k m) ω) A) ω)
        (twoPointProb x) :=
      (((Kernel.measurable_coe _ hA).comp (measurable_twoPointPath (q k m))).indicator
        (hD_meas_tot k m)).aemeasurable
    rw [lintegral_tsum hmL, lintegral_tsum hmR]
    refine tsum_congr fun m ↦ ?_
    rw [lintegral_indicator (hD_meas_tot k m), lintegral_indicator (hD_meas_tot k m),
      ← lintegral_indicator (hD_meas_tot k m),
      show (B ∩ D k m).indicator (fun ω ↦ A.indicator 1 (twoPointPath (q k m + t) ω)) =
        (B ∩ D k m ∩ twoPointPath (q k m + t) ⁻¹' A).indicator 1 by
        ext ω; by_cases h1 : ω ∈ B ∩ D k m <;>
          by_cases h2 : twoPointPath (q k m + t) ω ∈ A <;> simp [h1, h2],
      lintegral_indicator_one ((hD_meas_tot k m).inter ((measurable_twoPointPath _) hA)),
      twoPoint_markov_property x (q k m) t (hD_meas k m) hA]
  have hF_eval (k : ℕ) (g : ℝ≥0 → OnePoint (Fin 2) × (ℕ → ℝ) → ℝ≥0∞) (ω) :
      (∑' m, (B ∩ D k m).indicator (fun ω ↦ g (q k m) ω) ω) =
        (B ∩ {ω | τ ω < ⊤}).indicator (fun ω ↦ g (σ k ω) ω) ω := by
    by_cases hω : ω ∈ B ∩ {ω | τ ω < ⊤}
    · obtain ⟨m₀, hm₀⟩ := Set.mem_iUnion.mp (show ω ∈ ⋃ m, (B ∩ D k m) by rwa [hD_union k])
      rw [Set.indicator_of_mem hω, hσ_eq hm₀, tsum_eq_single m₀]
      · exact Set.indicator_of_mem hm₀ _
      · intro m hm
        exact Set.indicator_of_notMem (fun h ↦ Set.disjoint_left.mp (hD_disj k hm) h hm₀) _
    · rw [Set.indicator_of_notMem hω]
      exact tsum_eq_zero_iff.mpr fun m ↦ Set.indicator_of_notMem
        (fun hm ↦ hω (hD_union k ▸ Set.mem_iUnion.mpr ⟨m, hm⟩)) _
  have hFL_val (k : ℕ) (ω) : FL k ω = (B ∩ {ω | τ ω < ⊤}).indicator
      (fun ω ↦ (A.indicator 1) (twoPointPath (σ k ω + t) ω)) ω :=
    hF_eval k (fun s ω ↦ (A.indicator 1) (twoPointPath (s + t) ω)) ω
  have hFR_val (k : ℕ) (ω) : FR k ω = (B ∩ {ω | τ ω < ⊤}).indicator
      (fun ω ↦ twoPointKernel t (twoPointPath (σ k ω) ω) A) ω :=
    hF_eval k (fun s ω ↦ twoPointKernel t (twoPointPath s ω) A) ω
  have hFL_le (k : ℕ) (ω) : FL k ω ≤ 1 := by
    rw [hFL_val]; by_cases h : ω ∈ B ∩ {ω | τ ω < ⊤}
    · rw [Set.indicator_of_mem h]; exact Set.indicator_apply_le fun _ ↦ le_rfl
    · simp [h]
  have hFR_le (k : ℕ) (ω) : FR k ω ≤ 1 := by
    rw [hFR_val]; by_cases h : ω ∈ B ∩ {ω | τ ω < ⊤}
    · rw [Set.indicator_of_mem h]; have := isMarkovKernel_twoPointKernel t
      exact (measure_mono (Set.subset_univ _)).trans_eq measure_univ
    · simp [h]
  let FL_lim (ω) : ℝ≥0∞ := (B ∩ {ω | τ ω < ⊤}).indicator
    (fun ω ↦ (A.indicator 1) (twoPointPath ((τ ω).untopD 0 + t) ω)) ω
  let FR_lim (ω) : ℝ≥0∞ := (B ∩ {ω | τ ω < ⊤}).indicator
    (fun ω ↦ twoPointKernel t (twoPointPath ((τ ω).untopD 0) ω) A) ω
  have hFL_pt (ω) : Tendsto (fun k ↦ FL k ω) atTop (𝓝 (FL_lim ω)) := by
    simp_rw [hFL_val]; by_cases hω : ω ∈ B ∩ {ω | τ ω < ⊤}
    · simp only [FL_lim, Set.indicator_of_mem hω]
      have hev := (tendsto_of_isRightContinuous_of_le (isCadlag_twoPointPath ω).isRightContinuous
        (fun k ↦ add_le_add (hσ_ge hω.2 k) le_rfl) ((hσ_tendsto hω.2).add tendsto_const_nhds))
        ((isOpen_onePoint_fin2 {twoPointPath ((τ ω).untopD 0 + t) ω}).mem_nhds rfl)
      exact tendsto_const_nhds.congr' (by filter_upwards [hev] with k hk; simp_all)
    · simp [FL_lim, hω]
  have hFR_pt (ω) : Tendsto (fun k ↦ FR k ω) atTop (𝓝 (FR_lim ω)) := by
    simp_rw [hFR_val]; by_cases hω : ω ∈ B ∩ {ω | τ ω < ⊤}
    · simp only [FR_lim, Set.indicator_of_mem hω]
      have hev := (tendsto_of_isRightContinuous_of_le (isCadlag_twoPointPath ω).isRightContinuous
        (hσ_ge hω.2) (hσ_tendsto hω.2))
        ((isOpen_onePoint_fin2 {twoPointPath ((τ ω).untopD 0) ω}).mem_nhds rfl)
      exact tendsto_const_nhds.congr' (by filter_upwards [hev] with k hk; simp_all)
    · simp [FR_lim, hω]
  have hbound : ∫⁻ _, (1 : ℝ≥0∞) ∂(twoPointProb x) ≠ ⊤ := by
    have := twoPointProb_isProbabilityMeasure x; simp
  have hlim_eq : ∫⁻ ω, FL_lim ω ∂(twoPointProb x) = ∫⁻ ω, FR_lim ω ∂(twoPointProb x) :=
    tendsto_nhds_unique
      ((tendsto_lintegral_of_dominated_convergence (fun _ ↦ (1 : ℝ≥0∞)) hFL_meas
        (fun k ↦ ae_of_all _ (hFL_le k)) hbound (ae_of_all _ hFL_pt)).congr fun k ↦ heq_k k)
      (tendsto_lintegral_of_dominated_convergence (fun _ ↦ (1 : ℝ≥0∞)) hFR_meas
        (fun k ↦ ae_of_all _ (hFR_le k)) hbound (ae_of_all _ hFR_pt))
  have hm_target : MeasurableSet
      (B ∩ {ω | τ ω < ⊤} ∩ {ω | twoPointPath ((τ ω).untopD 0 + t) ω ∈ A}) := by
    have hm_r : Measurable (fun ω ↦ (FL_lim ω).toReal) := measurable_of_tendsto_metrizable
      (fun k ↦ (hFL_meas k).ennreal_toReal)
      (tendsto_pi_nhds.mpr fun ω ↦ (ENNReal.continuousAt_toReal (by
        have := hFL_pt ω
        have hle : FL_lim ω ≤ 1 :=
          le_of_tendsto (hFL_pt ω) (Eventually.of_forall fun k ↦ hFL_le k ω)
        exact (hle.trans_lt ENNReal.one_lt_top).ne)).tendsto.comp (hFL_pt ω))
    have hpre : B ∩ {ω | τ ω < ⊤} ∩ {ω | twoPointPath ((τ ω).untopD 0 + t) ω ∈ A} =
        (fun ω ↦ (FL_lim ω).toReal) ⁻¹' {1} := by
      ext ω; simp only [FL_lim, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_preimage,
        Set.mem_singleton_iff]
      by_cases h1 : ω ∈ B ∧ τ ω < ⊤ <;>
        by_cases h2 : twoPointPath ((τ ω).untopD 0 + t) ω ∈ A <;> simp [h1, h2]
    rw [hpre]; exact hm_r (measurableSet_singleton 1)
  have hFL_int : ∫⁻ ω, FL_lim ω ∂(twoPointProb x) =
      twoPointProb x (B ∩ {ω | τ ω < ⊤} ∩ {ω | twoPointPath ((τ ω).untopD 0 + t) ω ∈ A}) := by
    have hind : FL_lim =
        (B ∩ {ω | τ ω < ⊤} ∩ {ω | twoPointPath ((τ ω).untopD 0 + t) ω ∈ A}).indicator 1 := by
      ext ω; by_cases h1 : ω ∈ B ∩ {ω | τ ω < ⊤} <;>
        by_cases h2 : twoPointPath ((τ ω).untopD 0 + t) ω ∈ A <;> simp [FL_lim, h1, h2]
    rw [hind, lintegral_indicator_one hm_target]
  exact hFL_int.symm.trans (hlim_eq.trans (lintegral_indicator hBfin_meas
    (fun ω ↦ twoPointKernel t (twoPointPath ((τ ω).untopD 0) ω) A)))

private lemma twoPoint_integrable_poisson (x : OnePoint (Fin 2)) (r : ℝ≥0) :
    Integrable (fun ω : OnePoint (Fin 2) × (ℕ → ℝ) ↦ (stdPoissonProcess r ω.2 : ℝ))
      (twoPointProb x) := by
  have := twoPointProb_isProbabilityMeasure x
  have hi1 : Integrable (fun n : ℕ ↦ (n : ℝ)) (poissonMeasure r) := by
    simpa using TauCeti.Probability.integrable_natCast_rpow_poissonMeasure r zero_le_one
  have hi2 : Integrable (fun w ↦ (stdPoissonProcess r w : ℝ)) stdExpSpace :=
    (integrable_map_measure measurable_from_top.aestronglyMeasurable
      (measurable_stdPoissonProcess r).aemeasurable).mp
      ((hasLaw_stdPoissonProcess r).map_eq.symm ▸ hi1)
  have hm := map_snd_twoPointProb x
  exact (integrable_map_measure (by rw [hm]; exact hi2.aestronglyMeasurable)
    measurable_snd.aemeasurable).mp (by rw [hm]; exact hi2)

private lemma twoPoint_stopping_poisson_props (x : OnePoint (Fin 2)) (T : ℕ)
    {η : OnePoint (Fin 2) × (ℕ → ℝ) → WithTop ℝ≥0}
    (hη : IsStoppingTime twoPointRawFilt.rightCont η) (hη_le : ∀ ω, η ω ≤ (T : ℝ≥0)) :
    Measurable (fun ω ↦ (stdPoissonProcess ((η ω).untopD (0 : ℝ≥0)) ω.2 : ℝ)) ∧
    Measurable (fun ω ↦ (((η ω).untopD (0 : ℝ≥0) : ℝ≥0) : ℝ)) ∧
    Integrable (fun ω ↦ (stdPoissonProcess ((η ω).untopD (0 : ℝ≥0)) ω.2 : ℝ))
      (twoPointProb x) ∧
    Integrable (fun ω ↦ (((η ω).untopD (0 : ℝ≥0) : ℝ≥0) : ℝ)) (twoPointProb x) ∧
    ∫ ω, ((stdPoissonProcess ((η ω).untopD (0 : ℝ≥0)) ω.2 : ℝ) -
      (((η ω).untopD (0 : ℝ≥0) : ℝ≥0) : ℝ)) ∂(twoPointProb x) = 0 := by
  have := twoPointProb_isProbabilityMeasure x
  have hη_fin (ω) : η ω < ⊤ := (hη_le ω).trans_lt (WithTop.coe_lt_top _)
  let q (k j : ℕ) : ℝ≥0 := (j : ℝ≥0) / (2 : ℝ≥0) ^ k
  let J (k : ℕ) (ω : OnePoint (Fin 2) × (ℕ → ℝ)) : WithTop ℕ :=
    ((Nat.floor ((2 : ℝ) ^ k * (((η ω).untopD (0 : ℝ≥0) : ℝ≥0) : ℝ)) + 2 : ℕ) : WithTop ℕ)
  let r_k (k : ℕ) (ω : OnePoint (Fin 2) × (ℕ → ℝ)) : ℝ≥0 :=
    q k (Nat.floor ((2 : ℝ) ^ k * (((η ω).untopD (0 : ℝ≥0) : ℝ≥0) : ℝ)) + 2)
  have hr_gt (k : ℕ) (ω) : (η ω).untopD (0 : ℝ≥0) < r_k k ω := by
    lift η ω to ℝ≥0 using (hη_fin ω).ne with r hr
    simp only [← hr, WithTop.untopD_coe, ← NNReal.coe_lt_coe, r_k, q]; push_cast
    rw [lt_div_iff₀ (by positivity : (0 : ℝ) < 2 ^ k)]
    linarith [Nat.lt_floor_add_one ((2 : ℝ) ^ k * (r : ℝ))]
  have hr_le (k : ℕ) (ω) : r_k k ω ≤ (T : ℝ≥0) + 2 := by
    lift η ω to ℝ≥0 using (hη_fin ω).ne with r hr
    have hrT : (r : ℝ) ≤ T := by exact_mod_cast WithTop.coe_le_coe.mp (hr ▸ hη_le ω)
    simp only [← hr, WithTop.untopD_coe, ← NNReal.coe_le_coe, r_k, q]; push_cast
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < 2 ^ k)]
    have hfl := Nat.floor_le (by positivity : 0 ≤ (2 : ℝ) ^ k * (r : ℝ))
    have h2ge : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
    nlinarith
  have hr_tend (ω) : Tendsto (fun k ↦ r_k k ω) atTop (𝓝 ((η ω).untopD (0 : ℝ≥0))) := by
    lift η ω to ℝ≥0 using (hη_fin ω).ne with r hr
    simp only [WithTop.untopD_coe, ← NNReal.tendsto_coe]
    have hpow : Tendsto (fun k : ℕ ↦ (2 : ℝ) / (2 : ℝ) ^ k) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using (tendsto_const_nhds.mul
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num : (2 : ℝ)⁻¹ < 1)))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using tendsto_const_nhds.add hpow)
      (fun k ↦ NNReal.coe_le_coe.mpr (by
        have h := (hr_gt k ω).le
        rwa [← hr, WithTop.untopD_coe] at h))
      (fun k ↦ ?_)
    dsimp only [r_k, q, Function.comp_apply]; push_cast
    rw [← hr, WithTop.untopD_coe, div_le_iff₀ (by positivity : (0 : ℝ) < 2 ^ k)]
    have hfl := Nat.floor_le (by positivity : 0 ≤ (2 : ℝ) ^ k * (r : ℝ))
    have hmul : ((r : ℝ) + 2 / (2 : ℝ) ^ k) * (2 : ℝ) ^ k = (2 : ℝ) ^ k * (r : ℝ) + 2 := by
      field_simp
    linarith
  let 𝒢 (k : ℕ) : Filtration ℕ (inferInstance : MeasurableSpace (OnePoint (Fin 2) × (ℕ → ℝ))) :=
    { seq := fun j ↦ twoPointRawFilt (q k j)
      mono' := fun _ _ hij ↦ twoPointRawFilt.mono
        (div_le_div_of_nonneg_right (by exact_mod_cast hij) (by positivity))
      le' := fun _ ↦ twoPointRawFilt.le _ }
  have hJ_st (k : ℕ) : IsStoppingTime (𝒢 k) (J k) := fun j ↦ by
    rcases j with _ | _ | j
    · change MeasurableSet[𝒢 k 0] {ω | J k ω ≤ ((0 : ℕ) : WithTop ℕ)}
      rw [show {ω | J k ω ≤ ((0 : ℕ) : WithTop ℕ)} = ∅ from
        Set.eq_empty_of_forall_notMem fun ω h ↦ by
          change ((Nat.floor ((2 : ℝ) ^ k * (((η ω).untopD (0 : ℝ≥0) : ℝ≥0) : ℝ)) + 2 : ℕ) :
              WithTop ℕ) ≤ ((0 : ℕ) : WithTop ℕ) at h
          have hle := Nat.cast_le.mp h
          omega]
      exact @MeasurableSet.empty _ (𝒢 k 0)
    · change MeasurableSet[𝒢 k 1] {ω | J k ω ≤ ((1 : ℕ) : WithTop ℕ)}
      rw [show {ω | J k ω ≤ ((1 : ℕ) : WithTop ℕ)} = ∅ from
        Set.eq_empty_of_forall_notMem fun ω h ↦ by
          change ((Nat.floor ((2 : ℝ) ^ k * (((η ω).untopD (0 : ℝ≥0) : ℝ≥0) : ℝ)) + 2 : ℕ) :
              WithTop ℕ) ≤ ((1 : ℕ) : WithTop ℕ) at h
          have hle := Nat.cast_le.mp h
          omega]
      exact @MeasurableSet.empty _ (𝒢 k 1)
    · have hq_lt : q k (j + 1) < q k (j + 2) :=
        div_lt_div_of_pos_right (by norm_cast; omega) (by positivity)
      have hlt_meas := hη.measurableSet_lt (q k (j + 1))
      rw [Filtration.rightCont_eq] at hlt_meas
      have hmeas : MeasurableSet[𝒢 k (j + 1 + 1)] {ω | η ω < (q k (j + 1) : WithTop ℝ≥0)} :=
        MeasurableSpace.measurableSet_iInf.mp
          (MeasurableSpace.measurableSet_iInf.mp hlt_meas (q k (j + 2))) hq_lt
      convert hmeas using 1
      ext ω; lift η ω to ℝ≥0 using (hη_fin ω).ne with r hr
      simp only [J, ← hr, Set.mem_ofPred_eq, WithTop.untopD_coe, WithTop.coe_lt_coe]
      change (((Nat.floor ((2 : ℝ) ^ k * (r : ℝ)) + 2 : ℕ) : WithTop ℕ) ≤
          ((j + 2 : ℕ) : WithTop ℕ)) ↔ _
      rw [Nat.cast_le, add_le_add_iff_right, ← Nat.lt_succ_iff, Nat.floor_lt (by positivity),
        ← NNReal.coe_lt_coe]
      dsimp only [q]; push_cast
      rw [lt_div_iff₀ (by positivity : (0 : ℝ) < 2 ^ k), mul_comm]
  have hJ_bdd (k : ℕ) (ω) : J k ω ≤ ((T * 2 ^ k + 2 : ℕ) : WithTop ℕ) := by
    lift η ω to ℝ≥0 using (hη_fin ω).ne with r hr
    have hrT : (r : ℝ) ≤ T := by exact_mod_cast WithTop.coe_le_coe.mp (hr ▸ hη_le ω)
    simp only [J, ← hr, WithTop.untopD_coe]
    rw [Nat.cast_le, add_le_add_iff_right]
    exact Nat.floor_le_of_le (by push_cast; nlinarith [show (0 : ℝ) ≤ 2 ^ k by positivity])
  have hJ_set_meas (k j : ℕ) : MeasurableSet {ω | J k ω = (j : WithTop ℕ)} :=
    (𝒢 k).le j _ ((hJ_st k).measurableSet_eq j)
  have hsum_ind (k : ℕ) (g : ℕ → OnePoint (Fin 2) × (ℕ → ℝ) → ℝ) (ω) :
      g (Nat.floor ((2 : ℝ) ^ k * (((η ω).untopD (0 : ℝ≥0) : ℝ≥0) : ℝ)) + 2) ω =
        ∑ j ∈ Finset.range (T * 2 ^ k + 3),
          ({ω | J k ω = (j : WithTop ℕ)}).indicator (g j) ω := by
    let m₀ := Nat.floor ((2 : ℝ) ^ k * (((η ω).untopD (0 : ℝ≥0) : ℝ≥0) : ℝ)) + 2
    rw [Finset.sum_eq_single m₀]
    · exact (Set.indicator_of_mem (rfl : J k ω = (m₀ : WithTop ℕ)) _).symm
    · intro j _ hj; exact Set.indicator_of_notMem (fun h ↦ by
        simp only [Set.mem_ofPred_eq, J] at h; exact hj (Nat.cast_injective h).symm) _
    · intro hm; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le
        (Nat.cast_le.mp (hJ_bdd k ω)))) hm
  have hm_rk (k : ℕ) : Measurable (fun ω ↦ (r_k k ω : ℝ)) := by
    rw [show (fun ω ↦ (r_k k ω : ℝ)) = fun ω ↦ ∑ j ∈ Finset.range (T * 2 ^ k + 3),
        ({ω | J k ω = (j : WithTop ℕ)}).indicator (fun _ ↦ (q k j : ℝ)) ω from
      funext fun ω ↦ hsum_ind k (fun j _ ↦ (q k j : ℝ)) ω]
    exact Finset.measurable_sum _ fun j _ ↦ measurable_const.indicator (hJ_set_meas k j)
  have hm_Nk (k : ℕ) : Measurable (fun ω ↦ (stdPoissonProcess (r_k k ω) ω.2 : ℝ)) := by
    rw [show (fun ω ↦ (stdPoissonProcess (r_k k ω) ω.2 : ℝ)) =
        fun ω ↦ ∑ j ∈ Finset.range (T * 2 ^ k + 3),
          ({ω | J k ω = (j : WithTop ℕ)}).indicator
            (fun ω ↦ (stdPoissonProcess (q k j) ω.2 : ℝ)) ω from
      funext fun ω ↦ hsum_ind k (fun j ω ↦ (stdPoissonProcess (q k j) ω.2 : ℝ)) ω]
    exact Finset.measurable_sum _ fun j _ ↦
      (measurable_from_top.comp ((measurable_stdPoissonProcess _).comp measurable_snd)).indicator
        (hJ_set_meas k j)
  have hN_pt (ω) : Tendsto (fun k ↦ (stdPoissonProcess (r_k k ω) ω.2 : ℝ)) atTop
      (𝓝 (stdPoissonProcess ((η ω).untopD (0 : ℝ≥0)) ω.2 : ℝ)) :=
    (continuous_of_discreteTopology.tendsto _).comp (tendsto_of_isRightContinuous_of_le
      (isRightContinuous_stdPoissonProcess ω.2) (fun k ↦ (hr_gt k ω).le) (hr_tend ω))
  have hr_pt (ω) : Tendsto (fun k ↦ (r_k k ω : ℝ)) atTop
      (𝓝 (((η ω).untopD (0 : ℝ≥0) : ℝ≥0) : ℝ)) :=
    (NNReal.continuous_coe.tendsto _).comp (hr_tend ω)
  have hm_N : Measurable (fun ω ↦ (stdPoissonProcess ((η ω).untopD (0 : ℝ≥0)) ω.2 : ℝ)) :=
    measurable_of_tendsto_metrizable hm_Nk (tendsto_pi_nhds.mpr hN_pt)
  have hm_r : Measurable (fun ω ↦ (((η ω).untopD (0 : ℝ≥0) : ℝ≥0) : ℝ)) :=
    measurable_of_tendsto_metrizable hm_rk (tendsto_pi_nhds.mpr hr_pt)
  have hη_untop_le (ω) : (η ω).untopD (0 : ℝ≥0) ≤ (T : ℝ≥0) := by
    lift η ω to ℝ≥0 using (hη_fin ω).ne with r hr
    exact_mod_cast WithTop.coe_le_coe.mp (hr ▸ hη_le ω)
  have hint_N : Integrable (fun ω ↦ (stdPoissonProcess ((η ω).untopD (0 : ℝ≥0)) ω.2 : ℝ))
      (twoPointProb x) :=
    (twoPoint_integrable_poisson x (T : ℝ≥0)).mono' hm_N.aestronglyMeasurable
      (ae_of_all _ fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
        exact_mod_cast monotone_stdPoissonProcess ω.2 (hη_untop_le ω))
  have hint_r : Integrable (fun ω ↦ (((η ω).untopD (0 : ℝ≥0) : ℝ≥0) : ℝ)) (twoPointProb x) :=
    (integrable_const (T : ℝ)).mono' hm_r.aestronglyMeasurable (ae_of_all _ fun ω ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg ((η ω).untopD 0).coe_nonneg]
      exact_mod_cast hη_untop_le ω)
  refine ⟨hm_N, hm_r, hint_N, hint_r, ?_⟩
  have hk_mean (k : ℕ) :
      ∫ ω, ((stdPoissonProcess (r_k k ω) ω.2 : ℝ) - (r_k k ω : ℝ)) ∂(twoPointProb x) = 0 := by
    let M (j : ℕ) (ω : OnePoint (Fin 2) × (ℕ → ℝ)) : ℝ :=
      (stdPoissonProcess (q k j) ω.2 : ℝ) - (q k j : ℝ)
    have hM_adp : StronglyAdapted (𝒢 k) M := fun j ↦ by
      have hm_proj : Measurable[twoPointRawFilt (q k j)] (twoPointProj (q k j)) :=
        (measurable_iff_comap_le (f := twoPointProj (q k j))).mpr le_rfl
      have hm : Measurable[twoPointRawFilt (q k j)] (fun ω ↦ stdPoissonProcess (q k j) ω.2) :=
        ((measurable_pi_apply (⟨q k j, le_rfl⟩ : Set.Iic (q k j))).comp measurable_snd).comp hm_proj
      exact ((measurable_from_top.comp hm).sub measurable_const).stronglyMeasurable
    have hM_int (j : ℕ) : Integrable (M j) (twoPointProb x) :=
      (twoPoint_integrable_poisson x (q k j)).sub (integrable_const _)
    have hM_mart : Martingale M (𝒢 k) (twoPointProb x) := by
      refine martingale_of_setIntegral_eq_succ hM_adp hM_int fun j s hs ↦ ?_
      have hsm : MeasurableSet s := (𝒢 k).le j _ hs
      rw [← sub_eq_zero, ← integral_sub (hM_int j).integrableOn (hM_int (j + 1)).integrableOn,
        ← integral_indicator hsm]
      change ∫ ω, s.indicator (M j - M (j + 1)) ω ∂(twoPointProb x) = 0
      rw [integral_twoPointProb x (((hM_int j).sub (hM_int (j + 1))).indicator hsm)]
      let sw : Set (ℕ → ℝ) := {w | (x, w) ∈ s}
      have hsw_comap := twoPoint_rawFilt_slice hs x
      have hsw_meas : MeasurableSet sw := (measurable_twoPointHist (q k j)).comap_le _ hsw_comap
      let ΔM (w : ℕ → ℝ) : ℝ := (stdPoissonProcess (q k j) w : ℝ) - (q k j : ℝ) -
        ((stdPoissonProcess (q k (j + 1)) w : ℝ) - (q k (j + 1) : ℝ))
      have hrew : (fun w ↦ s.indicator (M j - M (j + 1)) (x, w)) =
          (sw.indicator (fun _ ↦ (1 : ℝ))) * ΔM := by
        ext w; by_cases hw : w ∈ sw
        · simp [Set.indicator_of_mem (show (x, w) ∈ s from hw),
            Set.indicator_of_mem hw, M, ΔM]
        · simp [Set.indicator_of_notMem (show (x, w) ∉ s from hw),
            Set.indicator_of_notMem hw]
      have hq_le : q k j ≤ q k (j + 1) :=
        div_le_div_of_nonneg_right (by norm_cast; omega) (by positivity)
      have hindep_Δ : IndepFun (sw.indicator (fun _ ↦ (1 : ℝ))) ΔM stdExpSpace := by
        obtain ⟨U, hU, hUeq⟩ := hsw_comap
        have hsw_f : sw.indicator (fun _ ↦ (1 : ℝ)) =
            (U.indicator (fun _ ↦ (1 : ℝ))) ∘ twoPointHist (q k j) := by
          ext w
          have hmem : w ∈ sw ↔ twoPointHist (q k j) w ∈ U := by
            dsimp only [sw]; rw [← hUeq]; rfl
          by_cases hw : w ∈ sw
          · simp [hw, hmem.mp hw]
          · simp [hw, (not_congr hmem).mp hw]
        have hΔ_eq : ΔM = (fun c : ℕ ↦ ((q k (j + 1) : ℝ) - (q k j : ℝ)) - (c : ℝ)) ∘
            (fun w ↦ stdPoissonProcess (q k (j + 1)) w - stdPoissonProcess (q k j) w) := by
          ext w; simp only [Function.comp_apply, Nat.cast_sub (monotone_stdPoissonProcess w hq_le),
            ΔM]; ring
        rw [hsw_f, hΔ_eq]
        exact (twoPointHist_indep_sub hq_le).symm.comp (measurable_const.indicator hU)
          measurable_from_top
      have hm_Δ : AEStronglyMeasurable ΔM stdExpSpace :=
        (((measurable_from_top.comp (measurable_stdPoissonProcess _)).sub measurable_const).sub
          ((measurable_from_top.comp (measurable_stdPoissonProcess _)).sub
            measurable_const)).aestronglyMeasurable
      rw [hrew,
        show ∫ w, ((sw.indicator (fun _ ↦ (1 : ℝ))) * ΔM) w ∂stdExpSpace =
            stdExpSpace[(sw.indicator (fun _ ↦ (1 : ℝ))) * ΔM] from rfl,
        hindep_Δ.integral_mul_eq_mul_integral
          ((measurable_const.indicator hsw_meas).aestronglyMeasurable) hm_Δ]
      have hmean : ∫ w, ΔM w ∂stdExpSpace = 0 := by
        have hΔ_eq2 : ΔM = fun w ↦ ((q k (j + 1) : ℝ) - (q k j : ℝ)) -
            ((stdPoissonProcess (q k (j + 1)) w - stdPoissonProcess (q k j) w : ℕ) : ℝ) := by
          ext w; simp only [Nat.cast_sub (monotone_stdPoissonProcess w hq_le), ΔM]; ring
        have hsub_meas : Measurable (fun w ↦ stdPoissonProcess (q k (j + 1)) w -
            stdPoissonProcess (q k j) w) :=
          (measurable_stdPoissonProcess _).sub (measurable_stdPoissonProcess _)
        have hi1 : Integrable (fun n : ℕ ↦ (n : ℝ)) (poissonMeasure (q k (j + 1) - q k j)) := by
          simpa using TauCeti.Probability.integrable_natCast_rpow_poissonMeasure
            (q k (j + 1) - q k j) zero_le_one
        have hiN : Integrable (fun w ↦
            ((stdPoissonProcess (q k (j + 1)) w - stdPoissonProcess (q k j) w : ℕ) : ℝ))
            stdExpSpace :=
          (integrable_map_measure measurable_from_top.aestronglyMeasurable
            hsub_meas.aemeasurable).mp ((hasLaw_sub_stdPoissonProcess hq_le).map_eq.symm ▸ hi1)
        have hpoiss_mean : ∫ w, ((stdPoissonProcess (q k (j + 1)) w -
            stdPoissonProcess (q k j) w : ℕ) : ℝ) ∂stdExpSpace =
            ((q k (j + 1) - q k j : ℝ≥0) : ℝ) := by
          rw [← integral_map hsub_meas.aemeasurable measurable_from_top.aestronglyMeasurable,
            (hasLaw_sub_stdPoissonProcess hq_le).map_eq]
          exact TauCeti.Probability.integral_natCast_poissonMeasure (q k (j + 1) - q k j)
        rw [hΔ_eq2, integral_sub (integrable_const _) hiN, integral_const, hpoiss_mean,
          NNReal.coe_sub hq_le]; simp [Measure.real_def]
      rw [hmean, mul_zero]
    have hst1 := hM_mart.submartingale.expected_stoppedValue_mono
      (isStoppingTime_const (𝒢 k) (0 : ℕ)) (hJ_st k) (fun _ ↦ bot_le) (hJ_bdd k)
    have hst2 := hM_mart.neg.submartingale.expected_stoppedValue_mono
      (isStoppingTime_const (𝒢 k) (0 : ℕ)) (hJ_st k) (fun _ ↦ bot_le) (hJ_bdd k)
    have heq_sv : (twoPointProb x)[stoppedValue M (J k)] =
        (twoPointProb x)[stoppedValue M (fun _ ↦ (0 : WithTop ℕ))] :=
      (le_antisymm hst1 (by simpa [stoppedValue, integral_neg] using hst2)).symm
    have hm0 : (twoPointProb x)[stoppedValue M (fun _ ↦ (0 : WithTop ℕ))] = 0 := by
      rw [show stoppedValue M (fun _ ↦ (0 : WithTop ℕ)) = 0 by ext ω; simp [stoppedValue, M, q]]
      simp
    have huntop_J (ω) : (J k ω).untopA =
        Nat.floor ((2 : ℝ) ^ k * (((η ω).untopD (0 : ℝ≥0) : ℝ≥0) : ℝ)) + 2 := by
      dsimp only [J]
      rw [WithTop.untopA_eq_untop (WithTop.natCast_ne_top _)]
      exact WithTop.coe_injective (WithTop.coe_untop _ _)
    rw [show stoppedValue M (J k) =
        fun ω ↦ (stdPoissonProcess (r_k k ω) ω.2 : ℝ) - (r_k k ω : ℝ)
      by ext ω; simp only [stoppedValue, huntop_J, M, r_k], hm0] at heq_sv
    exact heq_sv
  have htend := tendsto_integral_of_dominated_convergence
    (fun ω ↦ (stdPoissonProcess ((T : ℝ≥0) + 2) ω.2 : ℝ) + ((T : ℝ) + 2))
    (fun k ↦ ((hm_Nk k).sub (hm_rk k)).aestronglyMeasurable)
    ((twoPoint_integrable_poisson x ((T : ℝ≥0) + 2)).add (integrable_const _))
    (fun k ↦ ae_of_all _ fun ω ↦ by
      rw [Real.norm_eq_abs]
      have h1 : (stdPoissonProcess (r_k k ω) ω.2 : ℝ) ≤
          (stdPoissonProcess ((T : ℝ≥0) + 2) ω.2 : ℝ) := by
        exact_mod_cast monotone_stdPoissonProcess ω.2 (hr_le k ω)
      have h2 : (r_k k ω : ℝ) ≤ (T : ℝ) + 2 := by exact_mod_cast hr_le k ω
      exact abs_sub_le_iff.mpr ⟨by linarith [NNReal.coe_nonneg (r_k k ω)],
        by linarith [Nat.cast_nonneg (α := ℝ) (stdPoissonProcess (r_k k ω) ω.2)]⟩)
    (ae_of_all _ fun ω ↦ (hN_pt ω).sub (hr_pt ω))
  exact tendsto_nhds_unique
    (htend.congr fun k ↦ by simpa only [Pi.sub_apply] using hk_mean k) tendsto_const_nhds

private lemma twoPoint_quasi_left_continuous (x : OnePoint (Fin 2))
    (τ : ℕ → OnePoint (Fin 2) × (ℕ → ℝ) → WithTop ℝ≥0)
    (hτ_mono : Monotone τ) (hτ : ∀ n, IsStoppingTime twoPointRawFilt.rightCont (τ n)) :
    ∀ᵐ ω ∂(twoPointProb x), (⨆ n, τ n) ω < ⊤ →
      Tendsto (fun n ↦ twoPointPath ((τ n ω).untopD 0) ω) atTop
        (𝓝 (twoPointPath (((⨆ n, τ n) ω).untopD 0) ω)) := by
  let σ : OnePoint (Fin 2) × (ℕ → ℝ) → WithTop ℝ≥0 := ⨆ n, τ n
  have hσ : IsStoppingTime twoPointRawFilt.rightCont σ := fun t ↦ by
    rw [show {ω | σ ω ≤ (t : WithTop ℝ≥0)} = ⋂ n, {ω | τ n ω ≤ (t : WithTop ℝ≥0)} by
      ext ω; simp only [σ, Set.mem_ofPred_eq, iSup_apply, iSup_le_iff, Set.mem_iInter]]
    exact MeasurableSet.iInter fun n ↦ hτ n t
  have hT_ae (T : ℕ) : ∀ᵐ ω ∂(twoPointProb x), ∃ N : ℕ, ∀ n ≥ N,
      stdPoissonProcess ((min (σ ω) (T : ℝ≥0)).untopD 0) ω.2 =
        stdPoissonProcess ((min (τ n ω) (T : ℝ≥0)).untopD 0) ω.2 := by
    have := twoPointProb_isProbabilityMeasure x
    let σT (ω) : WithTop ℝ≥0 := min (σ ω) (T : ℝ≥0)
    let τT (n : ℕ) (ω) : WithTop ℝ≥0 := min (τ n ω) (T : ℝ≥0)
    have hσT := twoPoint_stopping_poisson_props x T (hσ.min_const (T : ℝ≥0))
      (fun _ ↦ min_le_right _ _)
    have hτT (n : ℕ) := twoPoint_stopping_poisson_props x T ((hτ n).min_const (T : ℝ≥0))
      (fun _ ↦ min_le_right _ _)
    have hle_T (n : ℕ) (ω) : (τT n ω).untopD 0 ≤ (σT ω).untopD 0 :=
      untopD_le_untopD (min_le_min (le_iSup τ n ω) le_rfl)
        ((min_le_right _ _ : σT ω ≤ _).trans_lt (WithTop.coe_lt_top _))
    let d (n : ℕ) (ω : OnePoint (Fin 2) × (ℕ → ℝ)) : ℝ :=
      (stdPoissonProcess ((σT ω).untopD 0) ω.2 : ℝ) -
        (stdPoissonProcess ((τT n ω).untopD 0) ω.2 : ℝ)
    have hd_nn (n : ℕ) (ω) : 0 ≤ d n ω :=
      sub_nonneg.mpr (Nat.cast_le.mpr (monotone_stdPoissonProcess ω.2 (hle_T n ω)))
    have heq_int (n : ℕ) : ∫ ω, d n ω ∂(twoPointProb x) =
        ∫ ω, ((((σT ω).untopD 0 : ℝ≥0) : ℝ) - (((τT n ω).untopD 0 : ℝ≥0) : ℝ))
          ∂(twoPointProb x) := by
      have h0L := hσT.2.2.2.2; have h0R := (hτT n).2.2.2.2
      rw [integral_sub hσT.2.2.1 (hτT n).2.2.1, integral_sub hσT.2.2.2.1 (hτT n).2.2.2.1]
      have hL := integral_sub hσT.2.2.1 hσT.2.2.2.1
      have hR := integral_sub (hτT n).2.2.1 (hτT n).2.2.2.1
      linarith
    have hpt (ω) : Tendsto (fun n ↦ ((((σT ω).untopD 0 : ℝ≥0) : ℝ) -
        (((τT n ω).untopD 0 : ℝ≥0) : ℝ))) atTop (𝓝 0) := by
      rw [Metric.tendsto_atTop]; intro ε hε
      lift σT ω to ℝ≥0 using ((min_le_right _ _ : σT ω ≤ _).trans_lt (WithTop.coe_lt_top _)).ne
        with b hb
      rcases lt_or_ge (b : ℝ) ε with hlt | hge
      · refine ⟨0, fun n _ ↦ ?_⟩
        have hle' : (τT n ω).untopD 0 ≤ b := by
          have h := hle_T n ω
          rwa [← hb, WithTop.untopD_coe] at h
        have hcoe_le : (((τT n ω).untopD 0 : ℝ≥0) : ℝ) ≤ (b : ℝ) := NNReal.coe_le_coe.mpr hle'
        rw [WithTop.untopD_coe, Real.dist_eq, sub_zero, abs_of_nonneg (sub_nonneg.mpr hcoe_le)]
        exact (sub_le_self (b : ℝ) ((τT n ω).untopD 0).coe_nonneg).trans_lt hlt
      · let u : ℝ≥0 := ⟨(b : ℝ) - ε / 2, by linarith⟩
        have hu_lt_b : (u : WithTop ℝ≥0) < σT ω := by
          rw [← hb, WithTop.coe_lt_coe, ← NNReal.coe_lt_coe]
          change (b : ℝ) - ε / 2 < (b : ℝ)
          linarith
        have hex : ∃ N, (u : WithTop ℝ≥0) < τ N ω := by
          by_contra hnone; push Not at hnone
          have hσ_le_u : σ ω ≤ u := by
            simp only [σ, iSup_apply]
            exact iSup_le fun n ↦ hnone n
          exact absurd ((min_le_left (σ ω) (T : ℝ≥0) : σT ω ≤ σ ω).trans hσ_le_u)
            (not_le.mpr hu_lt_b)
        obtain ⟨N, hN⟩ := hex
        refine ⟨N, fun n hn ↦ ?_⟩
        have hτT_lt : (u : WithTop ℝ≥0) < τT n ω :=
          lt_min (hN.trans_le (hτ_mono hn ω))
            (hu_lt_b.trans_le (min_le_right (σ ω) (T : ℝ≥0) : σT ω ≤ (T : ℝ≥0)))
        lift τT n ω to ℝ≥0 using
          ((min_le_right _ _ : τT n ω ≤ _).trans_lt (WithTop.coe_lt_top _)).ne with a ha
        have hua : (u : ℝ) < a := NNReal.coe_lt_coe.mpr (WithTop.coe_lt_coe.mp (ha ▸ hτT_lt))
        have hle_ab : (a : ℝ) ≤ b := NNReal.coe_le_coe.mpr (by
          have h := hle_T n ω
          rwa [← hb, ← ha, WithTop.untopD_coe] at h)
        rw [WithTop.untopD_coe, WithTop.untopD_coe, Real.dist_eq, sub_zero,
          abs_of_nonneg (sub_nonneg.mpr hle_ab)]
        change (b : ℝ) - ε / 2 < (a : ℝ) at hua
        linarith
    have htend_int : Tendsto (fun n ↦ ∫ ω, d n ω ∂(twoPointProb x)) atTop (𝓝 0) := by
      simp_rw [heq_int]
      have htend0 : Tendsto (fun n ↦ ∫ ω, ((fun ω ↦ (((σT ω).untopD 0 : ℝ≥0) : ℝ)) -
          fun ω ↦ (((τT n ω).untopD 0 : ℝ≥0) : ℝ)) ω ∂(twoPointProb x)) atTop
          (𝓝 (∫ _ : OnePoint (Fin 2) × (ℕ → ℝ), (0 : ℝ) ∂(twoPointProb x))) :=
        tendsto_integral_of_dominated_convergence (fun _ ↦ (T : ℝ))
          (fun n ↦ (hσT.2.1.sub (hτT n).2.1).aestronglyMeasurable) (integrable_const _)
          (fun n ↦ ae_of_all _ fun ω ↦ by
            dsimp only [Pi.sub_apply]
            rw [Real.norm_eq_abs,
              abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr (hle_T n ω)))]
            have hσ_le : (((σT ω).untopD 0 : ℝ≥0) : ℝ) ≤ T := by
              exact_mod_cast untopD_le_untopD (min_le_right (σ ω) (T : ℝ≥0))
                (WithTop.coe_lt_top _)
            linarith [((τT n ω).untopD 0).coe_nonneg])
          (ae_of_all _ hpt)
      simpa only [Pi.sub_apply, integral_zero] using htend0
    let E (n : ℕ) : Set (OnePoint (Fin 2) × (ℕ → ℝ)) := {ω | (1 : ℝ) ≤ d n ω}
    have hE_meas (n : ℕ) : MeasurableSet (E n) := (hσT.1.sub (hτT n).1) measurableSet_Ici
    have hE_anti : Antitone E := fun m n hmn ω hω ↦ by
      have hle_mn : (τT m ω).untopD 0 ≤ (τT n ω).untopD 0 :=
        untopD_le_untopD (min_le_min (hτ_mono hmn ω) le_rfl)
          ((min_le_right _ _ : τT n ω ≤ _).trans_lt (WithTop.coe_lt_top _))
      have hNm : (stdPoissonProcess ((τT m ω).untopD 0) ω.2 : ℝ) ≤
          stdPoissonProcess ((τT n ω).untopD 0) ω.2 :=
        Nat.cast_le.mpr (monotone_stdPoissonProcess ω.2 hle_mn)
      change (1 : ℝ) ≤ d m ω; change (1 : ℝ) ≤ d n ω at hω; dsimp only [d] at *; linarith
    have hd_int (n : ℕ) : Integrable (d n) (twoPointProb x) := hσT.2.2.1.sub (hτT n).2.2.1
    have hE_real : Tendsto (fun n ↦ (twoPointProb x).real (E n)) atTop (𝓝 0) :=
      squeeze_zero (fun _ ↦ measureReal_nonneg)
        (fun n ↦ by simpa [E, one_mul] using
          mul_meas_ge_le_integral_of_nonneg (ae_of_all _ (hd_nn n)) (hd_int n) 1)
        htend_int
    have hE_iInter : twoPointProb x (⋂ n, E n) = 0 := by
      refine tendsto_nhds_unique
        (tendsto_measure_iInter_atTop (fun n ↦ (hE_meas n).nullMeasurableSet) hE_anti
          ⟨0, measure_ne_top _ _⟩) ?_
      have hrew : (twoPointProb x ∘ E) = fun n ↦ ENNReal.ofReal ((twoPointProb x).real (E n)) :=
        funext fun n ↦ by
          dsimp only [Function.comp_apply]
          rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
      rw [hrew, ← ENNReal.ofReal_zero]; exact ENNReal.continuous_ofReal.tendsto 0 |>.comp hE_real
    filter_upwards [compl_mem_ae_iff.mpr hE_iInter] with ω hω
    rw [Set.mem_compl_iff, Set.mem_iInter, not_forall] at hω
    obtain ⟨N, hN⟩ := hω
    refine ⟨N, fun n hn ↦ ?_⟩
    have hnot : ¬ (1 : ℝ) ≤ d n ω := fun h ↦ hN (hE_anti hn h)
    have hleN : stdPoissonProcess ((τT n ω).untopD 0) ω.2 ≤
        stdPoissonProcess ((σT ω).untopD 0) ω.2 := monotone_stdPoissonProcess ω.2 (hle_T n ω)
    have hlt_r : (stdPoissonProcess ((σT ω).untopD 0) ω.2 : ℝ) -
        (stdPoissonProcess ((τT n ω).untopD 0) ω.2 : ℝ) < 1 := by
      simpa [d] using not_le.mp hnot
    have hlt_nat : stdPoissonProcess ((σT ω).untopD 0) ω.2 <
        stdPoissonProcess ((τT n ω).untopD 0) ω.2 + 1 := by
      exact_mod_cast (by linarith :
        (stdPoissonProcess ((σT ω).untopD 0) ω.2 : ℝ) <
          (stdPoissonProcess ((τT n ω).untopD 0) ω.2 : ℝ) + 1)
    dsimp only [σT, τT] at hleN hlt_nat
    omega
  filter_upwards [ae_all_iff.mpr hT_ae] with ω hω hfin
  obtain ⟨T, hT⟩ : ∃ T : ℕ, σ ω ≤ (T : ℝ≥0) := by
    lift σ ω to ℝ≥0 using hfin.ne with s hs
    obtain ⟨T, hT⟩ := exists_nat_ge (s : ℝ)
    exact ⟨T, WithTop.coe_le_coe.mpr (NNReal.coe_le_coe.mp hT)⟩
  obtain ⟨N, hN⟩ := hω T
  have hev : ∀ n ≥ N, twoPointPath ((τ n ω).untopD 0) ω = twoPointPath ((σ ω).untopD 0) ω := by
    intro n hn
    have hτn : τ n ω ≤ (T : ℝ≥0) := (le_iSup τ n ω).trans hT
    have hpoi := hN n hn
    rw [min_eq_left hT, min_eq_left hτn] at hpoi
    simp only [twoPointPath, hpoi]
  exact tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨N, fun n hn ↦ (hev n hn).symm⟩)

private lemma twoPoint_symmetric (t : ℝ≥0) {f g : Fin 2 → ℝ≥0∞} :
    ∫⁻ x : Fin 2, f x *
        ∫⁻ y : OnePoint (Fin 2), Option.elim y 0 g ∂twoPointKernel t (OnePoint.some x)
        ∂Measure.count =
      ∫⁻ x : Fin 2, g x *
        ∫⁻ y : OnePoint (Fin 2), Option.elim y 0 f ∂twoPointKernel t (OnePoint.some x)
        ∂Measure.count := by
  have helim (ϕ : Fin 2 → ℝ≥0∞) (a : Fin 2) : Option.elim (OnePoint.some a) 0 ϕ = ϕ a := rfl
  simp_rw [lintegral_twoPointKernel_some, helim, lintegral_count, tsum_fintype, Fin.sum_univ_two]
  change f 0 * (ENNReal.ofReal (pSame t) * g 0 + ENNReal.ofReal (pFlip t) * g 1) +
      f 1 * (ENNReal.ofReal (pSame t) * g 1 + ENNReal.ofReal (pFlip t) * g 0) =
    g 0 * (ENNReal.ofReal (pSame t) * f 0 + ENNReal.ofReal (pFlip t) * f 1) +
      g 1 * (ENNReal.ofReal (pSame t) * f 1 + ENNReal.ofReal (pFlip t) * f 0)
  ring

private lemma twoPoint_inner_eq (a b : Lp ℝ 2 (Measure.count : Measure (Fin 2))) :
    ⟪a, b⟫_ℝ = a 0 * b 0 + a 1 * b 1 := by
  rw [L2.inner_def, integral_count, Fin.sum_univ_two]
  simp only [RCLike.inner_apply, starRingEnd_apply, star_trivial]; ring

private lemma twoPoint_resolvent_ae_eq {α : ℝ} (hα : 0 < α) (f : C_c(Fin 2, ℝ))
    (hf2 : MemLp (f : Fin 2 → ℝ) 2 Measure.count) :
    (fun x : Fin 2 ↦ ∫ t in Set.Ioi (0 : ℝ), Real.exp (-α * t) *
        ∫ y : OnePoint (Fin 2), Option.elim y 0 (f : Fin 2 → ℝ)
          ∂twoPointKernel t.toNNReal (OnePoint.some x)) =ᵐ[Measure.count]
      ((SymmetricDirichletForm.twoPointDirichletForm.resolvent hα
        (hf2.toLp (f : Fin 2 → ℝ)) :
          SymmetricDirichletForm.twoPointDirichletForm.domain) : Fin 2 → ℝ) := by
  let g (x : Fin 2) : ℝ := ((f x + f (x + 1)) / 2) / α + ((f x - f (x + 1)) / 2) / (α + 2)
  have helim (a : Fin 2) : Option.elim (OnePoint.some a) 0 (f : Fin 2 → ℝ) = f a := rfl
  have hLHS (x : Fin 2) : (∫ t in Set.Ioi (0 : ℝ), Real.exp (-α * t) *
      ∫ y : OnePoint (Fin 2), Option.elim y 0 (f : Fin 2 → ℝ)
        ∂twoPointKernel t.toNNReal (OnePoint.some x)) = g x := by
    have h1 : IntegrableOn (fun t : ℝ ↦ ((f x + f (x + 1)) / 2) * Real.exp (-α * t))
        (Set.Ioi 0) := (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hα) 0).const_mul _
    have h2 : IntegrableOn (fun t : ℝ ↦ ((f x - f (x + 1)) / 2) * Real.exp (-(α + 2) * t))
        (Set.Ioi 0) := (integrableOn_exp_mul_Ioi (by linarith) 0).const_mul _
    have hcongr : Set.EqOn (fun t : ℝ ↦ Real.exp (-α * t) *
        ∫ y : OnePoint (Fin 2), Option.elim y 0 (f : Fin 2 → ℝ)
          ∂twoPointKernel t.toNNReal (OnePoint.some x))
        (fun t : ℝ ↦ ((f x + f (x + 1)) / 2) * Real.exp (-α * t) +
          ((f x - f (x + 1)) / 2) * Real.exp (-(α + 2) * t)) (Set.Ioi 0) := by
      intro t ht
      dsimp only
      have hker := integral_twoPointKernel_some t.toNNReal x
        (fun y : OnePoint (Fin 2) ↦ Option.elim y 0 (f : Fin 2 → ℝ))
      simp only [helim] at hker
      rw [show (∫ y : OnePoint (Fin 2), Option.elim y 0 (f : Fin 2 → ℝ)
          ∂twoPointKernel t.toNNReal (OnePoint.some x)) =
          pSame t.toNNReal * f x + pFlip t.toNNReal * f (x + 1) from hker]
      simp only [pSame, pFlip, Real.coe_toNNReal t (Set.mem_Ioi.mp ht).le]
      rw [show -(α + 2) * t = -α * t + -2 * t by ring, Real.exp_add]; ring
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_add h1 h2,
      integral_const_mul, integral_const_mul,
      integral_exp_mul_Ioi (neg_lt_zero.mpr hα) 0, integral_exp_mul_Ioi (by linarith) 0]
    simp only [mul_zero, Real.exp_zero, neg_div_neg_eq, one_div]; dsimp only [g]; ring
  let u := SymmetricDirichletForm.twoPointDirichletForm.resolvent hα (hf2.toLp (f : Fin 2 → ℝ))
  let gLp : SymmetricDirichletForm.twoPointDirichletForm.domain :=
    ⟨(memLp_count_fin2 g).toLp g, by
      rw [SymmetricDirichletForm.twoPointDirichletForm_domain]; exact Submodule.mem_top⟩
  let v := u - gLp
  have hg_eval (x : Fin 2) : (gLp.1 : Fin 2 → ℝ) x = g x :=
    (Measure.ae_count_iff.mp (memLp_count_fin2 g).coeFn_toLp) x
  have hf_eval (x : Fin 2) : (hf2.toLp (f : Fin 2 → ℝ) : Fin 2 → ℝ) x = f x :=
    (Measure.ae_count_iff.mp hf2.coeFn_toLp) x
  have hvar_u : SymmetricDirichletForm.twoPointDirichletForm.form u v +
      α * ⟪(u.1 : Lp ℝ 2 Measure.count), (v.1 : Lp ℝ 2 Measure.count)⟫_ℝ =
      ⟪hf2.toLp (f : Fin 2 → ℝ), (v.1 : Lp ℝ 2 Measure.count)⟫_ℝ :=
    SymmetricDirichletForm.twoPointDirichletForm.resolvent_inner_eq
      hα (hf2.toLp (f : Fin 2 → ℝ)) v
  have hvar_g : SymmetricDirichletForm.twoPointDirichletForm.form gLp v +
      α * ⟪(gLp.1 : Lp ℝ 2 Measure.count), (v.1 : Lp ℝ 2 Measure.count)⟫_ℝ =
      ⟪hf2.toLp (f : Fin 2 → ℝ), (v.1 : Lp ℝ 2 Measure.count)⟫_ℝ := by
    rw [SymmetricDirichletForm.twoPointDirichletForm_form, twoPoint_inner_eq, twoPoint_inner_eq,
      hg_eval 0, hg_eval 1, hf_eval 0, hf_eval 1]
    dsimp only [g]
    have ha0 : (0 : Fin 2) + 1 = 1 := rfl
    have ha1 : (1 : Fin 2) + 1 = 0 := rfl
    rw [ha0, ha1]; field_simp; ring
  have hzero : SymmetricDirichletForm.twoPointDirichletForm.form v v +
      α * ‖(v.1 : Lp ℝ 2 Measure.count)‖ ^ 2 = 0 := by
    have hform_sub : SymmetricDirichletForm.twoPointDirichletForm.form u v -
        SymmetricDirichletForm.twoPointDirichletForm.form gLp v =
        SymmetricDirichletForm.twoPointDirichletForm.form v v := by
      calc
        SymmetricDirichletForm.twoPointDirichletForm.form u v -
            SymmetricDirichletForm.twoPointDirichletForm.form gLp v =
            (SymmetricDirichletForm.twoPointDirichletForm.form u -
              SymmetricDirichletForm.twoPointDirichletForm.form gLp) v := by
          rw [LinearMap.sub_apply]
        _ = SymmetricDirichletForm.twoPointDirichletForm.form (u - gLp) v := by
          rw [← map_sub]
        _ = SymmetricDirichletForm.twoPointDirichletForm.form v v := rfl
    have hinn_sub : ⟪(u.1 : Lp ℝ 2 Measure.count), (v.1 : Lp ℝ 2 Measure.count)⟫_ℝ -
        ⟪(gLp.1 : Lp ℝ 2 Measure.count), (v.1 : Lp ℝ 2 Measure.count)⟫_ℝ =
        ‖(v.1 : Lp ℝ 2 Measure.count)‖ ^ 2 := by
      rw [← inner_sub_left]; change ⟪(u - gLp).1, (v.1 : Lp ℝ 2 Measure.count)⟫_ℝ = _
      exact real_inner_self_eq_norm_sq _
    linear_combination hvar_u - hvar_g - hform_sub - α * hinn_sub
  have hnorm0 : ‖(v.1 : Lp ℝ 2 Measure.count)‖ = 0 := by
    have hnn := SymmetricDirichletForm.twoPointDirichletForm.isBeurlingDeny.nonneg v
    have hsq0 : ‖(v.1 : Lp ℝ 2 Measure.count)‖ ^ 2 = 0 := by
      nlinarith [sq_nonneg ‖(v.1 : Lp ℝ 2 Measure.count)‖]
    exact sq_eq_zero_iff.mp hsq0
  have huv : (u.1 : Lp ℝ 2 Measure.count) = gLp.1 := sub_eq_zero.mp (norm_eq_zero.mp hnorm0)
  filter_upwards with x
  rw [hLHS x, ← hg_eval x, ← huv]

/-- Explicit standard-Lean-axiom Poisson-parity Hunt process on `OnePoint (Fin 2)` associated
with `SymmetricDirichletForm.twoPointDirichletForm`. -/
noncomputable def twoPointHuntProcess :
    @AssociatedHuntProcess (Fin 2) _ _ (Measure.count : Measure (Fin 2))
      SymmetricDirichletForm.twoPointDirichletForm (borel (OnePoint (Fin 2)))
      (OnePoint (Fin 2) × (ℕ → ℝ)) inferInstance where
  measurable_eq_borel := rfl
  filt := twoPointRawFilt.rightCont
  rightCont_filt := inferInstance
  prob := twoPointProb
  prob_isProb := twoPointProb_isProbabilityMeasure
  prob_measurable A _ := measurable_onePoint_fin2 _
  path := twoPointPath
  adapted t := (twoPointPath_measurable_rawFilt t).mono (twoPointRawFilt.le_rightCont t) le_rfl
  isCadlag := isCadlag_twoPointPath
  start_ae x := by
    have h0_id (y : OnePoint (Fin 2)) : y.map (fun a ↦ a + parityFin2 0) = y := by
      induction y using OnePoint.rec with
      | infty => rfl
      | coe a => exact congrArg OnePoint.some (add_zero a)
    have h0_path (ω : OnePoint (Fin 2) × (ℕ → ℝ)) : twoPointPath 0 ω = ω.1 := by
      dsimp only [twoPointPath]; rw [stdPoissonProcess_zero]; exact h0_id ω.1
    have hs : MeasurableSet {ω : OnePoint (Fin 2) × (ℕ → ℝ) | ω.1 ≠ x} :=
      (measurableSet_onePoint_fin2 {x}ᶜ).preimage measurable_fst
    have hae : twoPointProb x {ω : OnePoint (Fin 2) × (ℕ → ℝ) | ¬ twoPointPath 0 ω = x} = 0 := by
      rw [show {ω : OnePoint (Fin 2) × (ℕ → ℝ) | ¬ twoPointPath 0 ω = x} =
          {ω | ω.1 ≠ x} by ext ω; simp only [Set.mem_ofPred_eq, h0_path, ne_eq],
        twoPointProb_apply x hs]
      have hne : {w : ℕ → ℝ | (x, w) ∈ {ω : OnePoint (Fin 2) × (ℕ → ℝ) | ω.1 ≠ x}} = ∅ := by
        ext w; simp
      rw [hne, measure_empty]
    filter_upwards [ae_iff.mpr hae] with ω hω
    exact hω
  cemetery_absorbed := fun ω {_ _} _ hs ↦ twoPointPath_cemetery_absorbed ω hs
  transition := twoPointKernel
  transition_isMarkovKernel := isMarkovKernel_twoPointKernel
  transition_none := twoPointKernel_infty
  law_eq_transition := twoPoint_law_eq_transition
  chapman_kolmogorov := twoPointKernel_comp
  markov_property x s t {_ _} hB hA := twoPoint_markov_property x s t hB hA
  strong_markov x {_} hτ t {_ _} hB hA := twoPoint_strong_markov x hτ t hB hA
  quasi_left_continuous := twoPoint_quasi_left_continuous
  symmetric := fun t {_ _} _ _ ↦ twoPoint_symmetric t
  resolvent_ae_eq := twoPoint_resolvent_ae_eq

/-- Standard-Lean-axiom existence witness for an associated Hunt process of the regular two-point
Dirichlet form `SymmetricDirichletForm.twoPointDirichletForm`. -/
theorem twoPointHuntProcess_exists :
    ∃ (mΔ : MeasurableSpace (OnePoint (Fin 2))) (_ : @BorelSpace (OnePoint (Fin 2)) _ mΔ)
      (Ω : Type) (mΩ : MeasurableSpace Ω),
      Nonempty (@AssociatedHuntProcess (Fin 2) _ _ (Measure.count : Measure (Fin 2))
        SymmetricDirichletForm.twoPointDirichletForm mΔ Ω mΩ) :=
  ⟨borel (OnePoint (Fin 2)), ⟨rfl⟩, OnePoint (Fin 2) × (ℕ → ℝ), inferInstance,
    ⟨twoPointHuntProcess⟩⟩

end TwoPointInternals

end TwoPointWitness

end ProbabilityTheory
