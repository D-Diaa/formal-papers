/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.MarkovProcess.DirichletSPDEFoundation.HuntResolventBridge

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop
import Mathlib.Probability.Distributions.Exponential

/-!
# Explicit Two-Point Pure-Killing Exponential Hunt Process

Constructs a self-contained non-degenerate `ProbabilityTheory.AssociatedHuntProcess` on
`(Fin 2, Measure.count)` for the pure-killing Dirichlet form
`PaperLib.ProbabilityTheory.twoPointKillDirichletForm` (`ℰ(u, v) = ⟨u, v⟩_{L²}`), unconditionally
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

## Main definitions

* `PaperLib.ProbabilityTheory.twoPointKillDirichletForm`: closed, densely defined Beurling–Deny
  Dirichlet form on `Lp ℝ 2 (Measure.count : Measure (Fin 2))` with resolvent
  `G_α f = (1 + α)⁻¹ • f`.
* `PaperLib.ProbabilityTheory.twoPointKillHuntProcess`: full
  `ProbabilityTheory.AssociatedHuntProcess` structure on
  `(OnePoint (Fin 2) × ℝ, borel (OnePoint (Fin 2)) × Exp(1))` with exponential killing rate `1`
  and absorbing cemetery `OnePoint.infty`, proving càdlàg paths, right-continuity of the
  killing filtration, Chapman–Kolmogorov, simple and strong Markov properties,
  quasi-left-continuity via atomlessness of `Exp(1)`, symmetry, and resolvent Laplace matching.

## Main results

* `PaperLib.ProbabilityTheory.twoPointKillDirichletForm_domain`,
  `PaperLib.ProbabilityTheory.twoPointKillDirichletForm_form`: full domain `⊤` and inner-product
  form evaluation for `PaperLib.ProbabilityTheory.twoPointKillDirichletForm`.
* `PaperLib.ProbabilityTheory.twoPointKillHuntProcess_transition_infty`,
  `PaperLib.ProbabilityTheory.twoPointKillHuntProcess_transition_some`: cemetery absorption and
  exponential-killing transition formulas for `PaperLib.ProbabilityTheory.twoPointKillHuntProcess`.

## References

* M. Fukushima, Y. Oshima, and M. Takeda, *Dirichlet Forms and Symmetric Markov Processes*,
  2nd rev. and ext. ed., De Gruyter Studies in Mathematics 19, Walter de Gruyter, Berlin,
  2011, Chapters 1 and 4.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped CompactlySupported ENNReal InnerProductSpace NNReal Topology ZeroAtInfty

namespace PaperLib.ProbabilityTheory

section TwoPointKillWitness

private noncomputable def twoPointKillBilin :
    (⊤ : Submodule ℝ (Lp ℝ 2 (Measure.count : Measure (Fin 2)))) →ₗ[ℝ]
      (⊤ : Submodule ℝ (Lp ℝ 2 (Measure.count : Measure (Fin 2)))) →ₗ[ℝ] ℝ where
  toFun u :=
    { toFun := fun v ↦ ⟪(u.1 : Lp ℝ 2 Measure.count), (v.1 : Lp ℝ 2 Measure.count)⟫_ℝ
      map_add' := fun _ _ ↦ inner_add_right _ _ _
      map_smul' := fun _ _ ↦ by
        simp only [Submodule.coe_smul, inner_smul_right, RingHom.id_apply, smul_eq_mul] }
  map_add' _ _ := by
    ext v
    simp only [LinearMap.coe_mk, AddHom.coe_mk, Submodule.coe_add, inner_add_left,
      LinearMap.add_apply]
  map_smul' _ _ := by
    ext v
    simp only [LinearMap.coe_mk, AddHom.coe_mk, Submodule.coe_smul, inner_smul_left,
      conj_trivial, LinearMap.smul_apply, RingHom.id_apply, smul_eq_mul]

private lemma memLp_count_fin2 (f : Fin 2 → ℝ) :
    MemLp f 2 (Measure.count : Measure (Fin 2)) :=
  (memLp_two_iff_integrable_sq (Measurable.aestronglyMeasurable (by fun_prop))).mpr
    Integrable.of_finite

private lemma isBeurlingDeny_twoPointKill :
    Analysis.IsBeurlingDenyDirichletForm (Measure.count : Measure (Fin 2))
      (⊤ : Submodule ℝ (Lp ℝ 2 (Measure.count : Measure (Fin 2)))) twoPointKillBilin := by
  rw [Analysis.isBeurlingDenyDirichletForm_iff]
  refine ⟨dense_univ, fun u v ↦ ?_, fun u ↦ ?_, ?_, ?_⟩
  · dsimp only [twoPointKillBilin, LinearMap.coe_mk, AddHom.coe_mk]
    exact real_inner_comm _ _
  · dsimp only [twoPointKillBilin, LinearMap.coe_mk, AddHom.coe_mk]
    exact real_inner_self_nonneg
  · intro s hs
    have hcauchy : CauchySeq (fun n ↦ (s n).1) := by
      rw [Metric.cauchySeq_iff]; intro ε hε
      obtain ⟨N, hN⟩ := hs (ε ^ 2) (sq_pos_of_pos hε)
      refine ⟨N, fun m hm n hn ↦ ?_⟩
      have h1 := hN m hm n hn
      dsimp only [twoPointKillBilin, LinearMap.coe_mk, AddHom.coe_mk] at h1
      rw [Submodule.coe_sub, real_inner_self_eq_norm_sq, ← two_mul] at h1
      have hsq : dist (s m).1 (s n).1 ^ 2 < ε ^ 2 := by
        rw [dist_eq_norm]; linarith [sq_nonneg ‖(s m).1 - (s n).1‖]
      exact (sq_lt_sq₀ dist_nonneg hε.le).mp hsq
    obtain ⟨u, hu⟩ := cauchySeq_tendsto_of_complete hcauchy
    refine ⟨⟨u, Submodule.mem_top⟩, ?_⟩
    have hnorm : Tendsto (fun n ↦ ‖(s n).1 - u‖ ^ 2) atTop (𝓝 0) := by
      simpa using (tendsto_iff_norm_sub_tendsto_zero.mp hu).pow 2
    have hsum : Tendsto (fun n ↦ 2 * ‖(s n).1 - u‖ ^ 2) atTop (𝓝 (2 * 0)) :=
      tendsto_const_nhds.mul hnorm
    rw [mul_zero] at hsum
    refine hsum.congr fun n ↦ ?_
    dsimp only [twoPointKillBilin, LinearMap.coe_mk, AddHom.coe_mk]
    rw [Submodule.coe_sub, real_inner_self_eq_norm_sq]
    ring
  · intro u
    let f_star (x : Fin 2) : ℝ := Analysis.unitCutoff ((u.1 : Fin 2 → ℝ) x)
    have hf_le (x : Fin 2) : |f_star x| ≤ |(u.1 : Fin 2 → ℝ) x| := by
      simpa [f_star, Analysis.unitCutoff_zero] using
        Analysis.abs_unitCutoff_sub_le ((u.1 : Fin 2 → ℝ) x) 0
    have hf_mem := memLp_count_fin2 f_star
    let u_star : Lp ℝ 2 (Measure.count : Measure (Fin 2)) := hf_mem.toLp f_star
    refine ⟨⟨u_star, Submodule.mem_top⟩, hf_mem.coeFn_toLp, ?_⟩
    dsimp only [twoPointKillBilin, LinearMap.coe_mk, AddHom.coe_mk]
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
      ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, L2.inner_def, L2.inner_def]
    refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ real_inner_self_nonneg)
      ((Lp.memLp u.1).integrable_mul (Lp.memLp u.1)) ?_
    filter_upwards [hf_mem.coeFn_toLp] with x hx
    simp only [RCLike.inner_apply, conj_trivial]
    change (u_star : Fin 2 → ℝ) x * (u_star : Fin 2 → ℝ) x ≤
      (u.1 : Fin 2 → ℝ) x * (u.1 : Fin 2 → ℝ) x
    rw [hx, ← sq, ← sq, ← sq_abs (f_star x), ← sq_abs ((u.1 : Fin 2 → ℝ) x)]
    exact (sq_le_sq₀ (abs_nonneg _) (abs_nonneg _)).mpr (hf_le x)

/-- Pure-killing symmetric Dirichlet form `ℰ(u, v) = ⟨u, v⟩_{L²}` on `(Fin 2, Measure.count)`
associated with rate-1 exponential killing without spatial jumps. -/
noncomputable def twoPointKillDirichletForm :
    SymmetricDirichletForm (Measure.count : Measure (Fin 2)) where
  domain := ⊤
  form := twoPointKillBilin
  isBeurlingDeny := isBeurlingDeny_twoPointKill

/-- Domain of `PaperLib.ProbabilityTheory.twoPointKillDirichletForm` is `⊤`. -/
@[simp, grind =]
theorem twoPointKillDirichletForm_domain :
    twoPointKillDirichletForm.domain = ⊤ := by rfl

/-- Form evaluation for `PaperLib.ProbabilityTheory.twoPointKillDirichletForm`. -/
@[simp, grind =]
theorem twoPointKillDirichletForm_form
    (u v : twoPointKillDirichletForm.domain) :
    twoPointKillDirichletForm.form u v =
      ⟪(u.1 : Lp ℝ 2 Measure.count), (v.1 : Lp ℝ 2 Measure.count)⟫_ℝ := by rfl

private lemma twoPointKillDirichletForm_resolvent_eq {α : ℝ} (hα : 0 < α)
    (f : Lp ℝ 2 (Measure.count : Measure (Fin 2))) :
    ((twoPointKillDirichletForm.resolvent hα f : twoPointKillDirichletForm.domain) :
        Lp ℝ 2 Measure.count) = (1 + α)⁻¹ • f := by
  let r := twoPointKillDirichletForm.resolvent hα f
  let w : twoPointKillDirichletForm.domain := ⟨(1 + α)⁻¹ • f, Submodule.mem_top⟩
  let v := r - w
  have hvar := twoPointKillDirichletForm.resolvent_inner_eq hα f v
  have hform : twoPointKillDirichletForm.form r v =
      ⟪(r.1 : Lp ℝ 2 Measure.count), (v.1 : Lp ℝ 2 Measure.count)⟫_ℝ := rfl
  have h1a : 0 < 1 + α := by positivity
  have hw_eq : (1 + α) * ⟪(w.1 : Lp ℝ 2 Measure.count), (v.1 : Lp ℝ 2 Measure.count)⟫_ℝ =
      ⟪f, (v.1 : Lp ℝ 2 Measure.count)⟫_ℝ := by
    change (1 + α) * ⟪(1 + α)⁻¹ • f, (v.1 : Lp ℝ 2 Measure.count)⟫_ℝ =
      ⟪f, (v.1 : Lp ℝ 2 Measure.count)⟫_ℝ
    rw [inner_smul_left, conj_trivial, ← mul_assoc, mul_inv_cancel₀ h1a.ne', one_mul]
  have hzero : (1 + α) * ‖(v.1 : Lp ℝ 2 Measure.count)‖ ^ 2 = 0 := by
    have hr_eq : (twoPointKillDirichletForm.resolvent hα f : Lp ℝ 2 Measure.count) = r.1 := rfl
    have hv_eq : (v.1 : Lp ℝ 2 Measure.count) = r.1 - w.1 := rfl
    rw [hr_eq] at hvar
    rw [← real_inner_self_eq_norm_sq, hv_eq, inner_sub_left, mul_sub]
    rw [hform, hv_eq] at hvar
    rw [hv_eq] at hw_eq
    linarith [hvar, hw_eq]
  have hv0 : ‖(v.1 : Lp ℝ 2 Measure.count)‖ ^ 2 = 0 := (mul_eq_zero.mp hzero).resolve_left h1a.ne'
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hv0))

/-- Local Borel measurable space instance on `OnePoint (Fin 2)` for the witness construction. -/
local instance instMΔFin2 : MeasurableSpace (OnePoint (Fin 2)) := borel (OnePoint (Fin 2))

private lemma isOpen_onePoint_fin2 (A : Set (OnePoint (Fin 2))) : IsOpen A := by
  rw [OnePoint.isOpen_def]
  exact ⟨fun _ ↦ Set.Finite.isCompact (Set.toFinite _), isOpen_discrete _⟩

private lemma measurableSet_onePoint_fin2 (A : Set (OnePoint (Fin 2))) : MeasurableSet A :=
  let _ : OpensMeasurableSpace (OnePoint (Fin 2)) := ⟨le_rfl⟩
  (isOpen_onePoint_fin2 A).measurableSet

local instance instBorelFin2 : BorelSpace (OnePoint (Fin 2)) := ⟨rfl⟩

private lemma measurable_onePoint_fin2 {β : Type*} [MeasurableSpace β]
    (f : OnePoint (Fin 2) → β) : Measurable f :=
  fun s _ ↦ measurableSet_onePoint_fin2 (f ⁻¹' s)

private lemma expMeasure_Iic (t : ℝ) :
    expMeasure 1 (Set.Iic t) = ENNReal.ofReal (if 0 ≤ t then 1 - Real.exp (-t) else 0) := by
  have _ : IsProbabilityMeasure (expMeasure (1 : ℝ)) := isProbabilityMeasure_expMeasure zero_lt_one
  have hreal : (expMeasure 1).real (Set.Iic t) = cdf (expMeasure 1) t :=
    (cdf_eq_real (expMeasure 1) t).symm
  rw [cdf_expMeasure_eq zero_lt_one t] at hreal
  rw [← ofReal_measureReal, hreal]
  simp only [one_mul]

private lemma expMeasure_Ioi {t : ℝ} (ht : 0 ≤ t) :
    expMeasure 1 (Set.Ioi t) = ENNReal.ofReal (Real.exp (-t)) := by
  have _ : IsProbabilityMeasure (expMeasure (1 : ℝ)) := isProbabilityMeasure_expMeasure zero_lt_one
  rw [← Set.compl_Iic, measure_compl measurableSet_Iic (measure_ne_top _ _), measure_univ,
    expMeasure_Iic, ite_eq_left_iff.mpr fun h ↦ absurd ht h, ← ENNReal.ofReal_one,
    ← ENNReal.ofReal_sub 1 (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith)))]
  simp only [sub_sub_cancel]

private lemma expMeasure_Ioc {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    expMeasure 1 (Set.Ioc a b) = ENNReal.ofReal (Real.exp (-a) - Real.exp (-b)) := by
  have _ : IsProbabilityMeasure (expMeasure (1 : ℝ)) := isProbabilityMeasure_expMeasure zero_lt_one
  rw [← Set.Iic_sdiff_Iic, measure_sdiff (Set.Iic_subset_Iic.mpr hab)
    measurableSet_Iic.nullMeasurableSet (measure_ne_top _ _), expMeasure_Iic, expMeasure_Iic,
    ite_eq_left_iff.mpr fun h ↦ absurd (ha.trans hab) h,
    ite_eq_left_iff.mpr fun h ↦ absurd ha h,
    ← ENNReal.ofReal_sub _ (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith)))]
  congr 1; ring

private lemma expMeasure_singleton (a : ℝ) : expMeasure 1 {a} = 0 := by
  have _ : IsProbabilityMeasure (expMeasure (1 : ℝ)) := isProbabilityMeasure_expMeasure zero_lt_one
  rcases le_or_gt a 0 with ha | ha
  · refine le_antisymm
      ((measure_mono (Set.singleton_subset_iff.mpr (Set.mem_Iic.mpr ha))).trans_eq ?_) bot_le
    rw [expMeasure_Iic]
    simp
  · let I : ℕ → Set ℝ := fun n ↦ Set.Iic (a - 1 / ((n : ℝ) + 1))
    have hI_mono : Monotone I := fun m n hmn x hx ↦ hx.trans <| sub_le_sub_left
      (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hmn 1)) a
    have hI_union : Set.Iio a = ⋃ n : ℕ, I n := by
      ext x
      simp only [Set.mem_Iio, Set.mem_iUnion, I, Set.mem_Iic]
      refine ⟨fun hxa ↦ ?_, fun ⟨n, hn⟩ ↦ hn.trans_lt (sub_lt_self a (by positivity))⟩
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hxa)
      exact ⟨n, by linarith⟩
    have htend_meas : Tendsto (fun n : ℕ ↦ expMeasure 1 (I n)) atTop
        (𝓝 (expMeasure 1 (Set.Iio a))) := by
      rw [hI_union]
      exact tendsto_measure_iUnion_atTop hI_mono
    have htend_val : Tendsto (fun n : ℕ ↦ expMeasure 1 (I n)) atTop
        (𝓝 (expMeasure 1 (Set.Iic a))) := by
      have hlim_seq : Tendsto (fun n : ℕ ↦ a - 1 / ((n : ℝ) + 1)) atTop (𝓝 a) := by
        simpa using tendsto_const_nhds.sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      obtain ⟨N, hN⟩ := (hlim_seq.eventually (Ici_mem_nhds ha)).exists
      have hev : ∀ᶠ n : ℕ in atTop, expMeasure 1 (I n) =
          ENNReal.ofReal (1 - Real.exp (-(a - 1 / ((n : ℝ) + 1)))) := by
        refine eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩
        have hpos : 0 ≤ a - 1 / ((n : ℝ) + 1) := by
          have : a - 1 / ((N : ℝ) + 1) ≤ a - 1 / ((n : ℝ) + 1) := sub_le_sub_left
            (one_div_le_one_div_of_le (by positivity)
              (by exact_mod_cast Nat.add_le_add_right hn 1)) a
          exact hN.trans this
        simp only [I, expMeasure_Iic, hpos, ↓reduceIte]
      have hcont_exp : Tendsto (fun n : ℕ ↦
          ENNReal.ofReal (1 - Real.exp (-(a - 1 / ((n : ℝ) + 1))))) atTop
          (𝓝 (ENNReal.ofReal (1 - Real.exp (-a)))) :=
        ENNReal.continuous_ofReal.continuousAt.tendsto.comp
          (tendsto_const_nhds.sub (Real.continuous_exp.continuousAt.tendsto.comp hlim_seq.neg))
      rw [expMeasure_Iic, ite_eq_left_iff.mpr fun h ↦ absurd ha.le h]
      exact hcont_exp.congr' (hev.mono fun _ h ↦ h.symm)
    have heq_io_ic : expMeasure 1 (Set.Iio a) = expMeasure 1 (Set.Iic a) :=
      tendsto_nhds_unique htend_meas htend_val
    have hdiff : ({a} : Set ℝ) = Set.Iic a \ Set.Iio a := by
      ext x; simp only [Set.mem_singleton_iff, Set.mem_sdiff, Set.mem_Iic, Set.mem_Iio]
      exact ⟨fun h ↦ h ▸ ⟨le_rfl, lt_irrefl _⟩, fun ⟨h1, h2⟩ ↦ le_antisymm h1 (not_lt.mp h2)⟩
    rw [hdiff, measure_sdiff (Set.Iio_subset_Iic_self : Set.Iio a ⊆ Set.Iic a)
      (measurableSet_Iio : MeasurableSet (Set.Iio a)).nullMeasurableSet (measure_ne_top _ _),
      heq_io_ic, tsub_self]

private lemma expMeasure_nonpos_zero : expMeasure 1 (Set.Iic (0 : ℝ)) = 0 := by
  rw [expMeasure_Iic, ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h,
    neg_zero, Real.exp_zero, sub_self, ENNReal.ofReal_zero]

private noncomputable def killTransition (t : ℝ≥0) :
    Kernel (OnePoint (Fin 2)) (OnePoint (Fin 2)) where
  toFun x := match x with
    | OnePoint.infty => Measure.dirac OnePoint.infty
    | OnePoint.some a =>
        ENNReal.ofReal (Real.exp (-(t : ℝ))) • Measure.dirac (OnePoint.some a) +
          ENNReal.ofReal (1 - Real.exp (-(t : ℝ))) • Measure.dirac OnePoint.infty
  measurable' := measurable_onePoint_fin2 _

private lemma killTransition_infty (t : ℝ≥0) :
    killTransition t OnePoint.infty = Measure.dirac OnePoint.infty := rfl

private lemma killTransition_some (t : ℝ≥0) (a : Fin 2) :
    killTransition t (OnePoint.some a) =
      ENNReal.ofReal (Real.exp (-(t : ℝ))) • Measure.dirac (OnePoint.some a) +
        ENNReal.ofReal (1 - Real.exp (-(t : ℝ))) • Measure.dirac OnePoint.infty := rfl

private lemma isMarkovKernel_killTransition (t : ℝ≥0) : IsMarkovKernel (killTransition t) := by
  refine ⟨fun x ↦ ⟨?_⟩⟩
  induction x using OnePoint.rec with
  | infty => simp [killTransition_infty]
  | coe a =>
    rw [killTransition_some, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
      measure_univ, measure_univ, mul_one, mul_one,
      ← ENNReal.ofReal_add (Real.exp_nonneg _)
        (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith [t.coe_nonneg]))),
      add_sub_cancel, ENNReal.ofReal_one]

private lemma killTransition_comp (s t : ℝ≥0) :
    killTransition s ∘ₖ killTransition t = killTransition (s + t) := by
  refine Kernel.ext fun x ↦ Measure.ext fun A _ ↦ ?_
  have hA := measurableSet_onePoint_fin2 A
  rw [Kernel.comp_apply' _ _ _ hA]
  induction x using OnePoint.rec with
  | infty => simp [killTransition_infty, lintegral_dirac' _ (Kernel.measurable_coe _ hA)]
  | coe a =>
    have hm : Measurable (fun y ↦ killTransition s y A) := Kernel.measurable_coe _ hA
    rw [killTransition_some, lintegral_add_measure, lintegral_smul_measure,
      lintegral_smul_measure, lintegral_dirac' _ hm, lintegral_dirac' _ hm]
    simp only [killTransition_some, killTransition_infty, add_apply, smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ hA]
    rw [NNReal.coe_add, neg_add, Real.exp_add,
      ENNReal.ofReal_mul (Real.exp_nonneg _),
      show 1 - Real.exp (-(s : ℝ)) * Real.exp (-(t : ℝ)) =
        (1 - Real.exp (-(t : ℝ))) + Real.exp (-(t : ℝ)) * (1 - Real.exp (-(s : ℝ))) by ring,
      ENNReal.ofReal_add (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith [t.coe_nonneg])))
        (mul_nonneg (Real.exp_nonneg _)
          (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith [s.coe_nonneg])))),
      ENNReal.ofReal_mul (Real.exp_nonneg _)]
    ring

private noncomputable def killProb (x : OnePoint (Fin 2)) : Measure (OnePoint (Fin 2) × ℝ) :=
  (Measure.dirac x).prod (expMeasure 1)

private lemma killProb_isProb (x : OnePoint (Fin 2)) : IsProbabilityMeasure (killProb x) := by
  have _ : IsProbabilityMeasure (expMeasure (1 : ℝ)) := isProbabilityMeasure_expMeasure zero_lt_one
  dsimp only [killProb]; infer_instance

private lemma killProb_apply (x : OnePoint (Fin 2)) {S : Set (OnePoint (Fin 2) × ℝ)}
    (hS : MeasurableSet S) :
    killProb x S = expMeasure 1 {τ : ℝ | (x, τ) ∈ S} := by
  have _ : IsProbabilityMeasure (expMeasure (1 : ℝ)) := isProbabilityMeasure_expMeasure zero_lt_one
  rw [killProb, Measure.prod_apply hS,
    lintegral_dirac' _ (measurable_measure_prodMk_left hS)]
  rfl

private noncomputable def killPath (t : ℝ≥0) (ω : OnePoint (Fin 2) × ℝ) : OnePoint (Fin 2) :=
  if (t : ℝ) < ω.2 then ω.1 else OnePoint.infty

private noncomputable def killProj (t : ℝ≥0) (ω : OnePoint (Fin 2) × ℝ) :
    OnePoint (Fin 2) × Bool × ℝ :=
  (ω.1, decide (ω.2 ≤ (t : ℝ)), min ω.2 (t : ℝ))

private lemma measurable_decide_le (c : ℝ) : Measurable (fun x : ℝ ↦ decide (x ≤ c)) := by
  have heq : (fun x : ℝ ↦ decide (x ≤ c)) = fun x : ℝ ↦ if x ≤ c then true else false := by
    ext x; by_cases h : x ≤ c <;> simp [h]
  rw [heq]
  exact Measurable.ite measurableSet_Iic measurable_const measurable_const

private lemma measurable_killProj (t : ℝ≥0) : Measurable (killProj t) :=
  measurable_fst.prodMk
    (((measurable_decide_le (t : ℝ)).comp measurable_snd).prodMk
      (measurable_snd.min measurable_const))

private noncomputable def killFilt :
    Filtration ℝ≥0 (inferInstance : MeasurableSpace (OnePoint (Fin 2) × ℝ)) where
  seq t := MeasurableSpace.comap (killProj t) inferInstance
  mono' s t hst := by
    let res : OnePoint (Fin 2) × Bool × ℝ → OnePoint (Fin 2) × Bool × ℝ :=
      fun p ↦ (p.1, p.2.1 && decide (p.2.2 ≤ (s : ℝ)), min p.2.2 (s : ℝ))
    have hres : Measurable res := by
      have hmid : Measurable (fun p : OnePoint (Fin 2) × Bool × ℝ ↦
          p.2.1 && decide (p.2.2 ≤ (s : ℝ))) := by
        have heq : (fun p : OnePoint (Fin 2) × Bool × ℝ ↦
            p.2.1 && decide (p.2.2 ≤ (s : ℝ))) =
            fun p ↦ if p.2.1 = true ∧ p.2.2 ≤ (s : ℝ) then true else false := by
          ext p; cases p.2.1 <;> by_cases h : p.2.2 ≤ (s : ℝ) <;> simp [h]
        rw [heq]
        have hm : MeasurableSet
            {p : OnePoint (Fin 2) × Bool × ℝ | p.2.1 = true ∧ p.2.2 ≤ (s : ℝ)} :=
          ((measurable_fst.comp measurable_snd) (MeasurableSet.singleton true)).inter
            (measurableSet_Iic.preimage (measurable_snd.comp measurable_snd))
        exact Measurable.ite hm measurable_const measurable_const
      exact measurable_fst.prodMk (hmid.prodMk ((measurable_snd.comp measurable_snd).min
        measurable_const))
    have hcomp : killProj s = res ∘ killProj t := by
      ext ω
      · rfl
      · dsimp only [killProj, res, Function.comp_apply]
        by_cases hτt : ω.2 ≤ (t : ℝ) <;> by_cases hτs : ω.2 ≤ (s : ℝ)
        · simp [hτt, hτs]
        · simp [hτt, hτs]
        · exact absurd (hτs.trans (NNReal.coe_le_coe.mpr hst)) hτt
        · simp [hτt, hτs]
      · dsimp only [killProj, res, Function.comp_apply]
        rw [min_assoc, min_eq_right (NNReal.coe_le_coe.mpr hst)]
    dsimp only
    rw [hcomp, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono hres.comap_le
  le' t := (measurable_killProj t).comap_le

private lemma rightCont_killFilt : killFilt.IsRightContinuous := by
  refine Filtration.IsRightContinuous.mk fun t S hS ↦ ?_
  rw [Filtration.rightCont_eq] at hS
  let δ : ℕ → ℝ≥0 := fun n ↦ (1 : ℝ≥0) / ((n : ℝ≥0) + 1)
  have hδ_pos (n : ℕ) : (0 : ℝ≥0) < δ n := by dsimp [δ]; positivity
  have hS_step (n : ℕ) : MeasurableSet[killFilt (t + δ n)] S :=
    (MeasurableSpace.measurableSet_iInf.mp
      ((MeasurableSpace.measurableSet_iInf.mp hS) (t + δ n)))
      (lt_add_of_pos_right t (hδ_pos n))
  have hconst_gt (x : OnePoint (Fin 2)) (τ₁ τ₂ : ℝ) (hτ₁ : (t : ℝ) < τ₁) (hτ₂ : (t : ℝ) < τ₂) :
      (x, τ₁) ∈ S ↔ (x, τ₂) ∈ S := by
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr (lt_min hτ₁ hτ₂))
    let u : ℝ≥0 := t + δ n
    have hu_coe : (u : ℝ) = (t : ℝ) + 1 / ((n : ℝ) + 1) := by
      dsimp only [u, δ]; push_cast; rfl
    obtain ⟨B, _, hB⟩ := hS_step n
    have hu₁ : ¬ τ₁ ≤ (u : ℝ) := not_le.mpr (by
      have hlt : 1 / ((n : ℝ) + 1) < τ₁ - (t : ℝ) :=
        (by simpa using hn : 1 / ((n : ℝ) + 1) < min τ₁ τ₂ - (t : ℝ)).trans_le
          (sub_le_sub_right (min_le_left _ _) _)
      linarith [hu_coe])
    have hu₂ : ¬ τ₂ ≤ (u : ℝ) := not_le.mpr (by
      have hlt : 1 / ((n : ℝ) + 1) < τ₂ - (t : ℝ) :=
        (by simpa using hn : 1 / ((n : ℝ) + 1) < min τ₁ τ₂ - (t : ℝ)).trans_le
          (sub_le_sub_right (min_le_right _ _) _)
      linarith [hu_coe])
    have heq₁ : killProj u (x, τ₁) = (x, false, (u : ℝ)) := by
      simp [killProj, hu₁, min_eq_right (not_le.mp hu₁).le]
    have heq₂ : killProj u (x, τ₂) = (x, false, (u : ℝ)) := by
      simp [killProj, hu₂, min_eq_right (not_le.mp hu₂).le]
    rw [← hB, Set.mem_preimage, Set.mem_preimage, heq₁, heq₂]
  obtain ⟨B₀, hB₀, hB₀_eq⟩ := hS_step 0
  let B : Set (OnePoint (Fin 2) × Bool × ℝ) :=
    ({p | p.2.1 = true} ∩ B₀) ∪ ({p | p.2.1 = false} ∩ {p | (p.1, (t : ℝ) + 1) ∈ S})
  have hB_meas : MeasurableSet B := by
    have h1 : MeasurableSet ({p : OnePoint (Fin 2) × Bool × ℝ | p.2.1 = true} ∩ B₀) :=
      ((measurable_fst.comp measurable_snd) (MeasurableSet.singleton true)).inter hB₀
    have h2 : MeasurableSet
        ({p : OnePoint (Fin 2) × Bool × ℝ | p.2.1 = false} ∩ {p | (p.1, (t : ℝ) + 1) ∈ S}) :=
      ((measurable_fst.comp measurable_snd) (MeasurableSet.singleton false)).inter
        (measurable_fst
          (measurableSet_onePoint_fin2 {x : OnePoint (Fin 2) | (x, (t : ℝ) + 1) ∈ S}))
    exact h1.union h2
  refine ⟨B, hB_meas, ?_⟩
  ext ⟨x, τ⟩
  change (x, decide (τ ≤ (t : ℝ)), min τ (t : ℝ)) ∈ B ↔ (x, τ) ∈ S
  by_cases hτ : τ ≤ (t : ℝ)
  · have hu₀_coe : ((t + δ 0 : ℝ≥0) : ℝ) = (t : ℝ) + 1 := by
      dsimp only [δ]; push_cast; norm_num
    have hu₀ : τ ≤ ((t + δ 0 : ℝ≥0) : ℝ) := by linarith
    simp only [B, Set.mem_union, Set.mem_inter_iff, Set.mem_ofPred_eq,
      decide_eq_true hτ, Bool.true_eq_false, false_and, or_false, true_and]
    rw [← hB₀_eq, Set.mem_preimage]
    simp only [killProj, decide_eq_true hu₀, min_eq_left hτ, min_eq_left hu₀]
  · have hgt : (t : ℝ) < τ := not_le.mp hτ
    simp only [B, Set.mem_union, Set.mem_inter_iff, Set.mem_ofPred_eq,
      decide_eq_false hτ, Bool.false_eq_true, false_and, false_or, true_and]
    exact hconst_gt x ((t : ℝ) + 1) τ (by linarith) hgt

private lemma measurable_killPath_filt (t : ℝ≥0) : Measurable[killFilt t] (killPath t) := by
  have hproj : Measurable[killFilt t] (killProj t) :=
    (measurable_iff_comap_le (f := killProj t)).mpr le_rfl
  let g : OnePoint (Fin 2) × Bool × ℝ → OnePoint (Fin 2) :=
    fun p ↦ if !p.2.1 then p.1 else OnePoint.infty
  have hg : Measurable g :=
    Measurable.ite
      (((measurable_fst.comp measurable_snd) (MeasurableSet.singleton false)).congr
        (by ext p; simp))
      ((measurable_onePoint_fin2 id).comp measurable_fst) measurable_const
  have hcomp : killPath t = g ∘ killProj t := by
    ext ⟨x, τ⟩
    by_cases hτ : (t : ℝ) < τ
    · simp [killPath, g, killProj, hτ, not_le.mpr hτ]
    · simp [killPath, g, killProj, hτ, not_lt.mp hτ]
  rw [hcomp]
  exact hg.comp hproj

private lemma stronglyAdapted_killPath :
    @Adapted (OnePoint (Fin 2) × ℝ) ℝ≥0 _ _ (fun _ ↦ OnePoint (Fin 2)) (fun _ ↦ instMΔFin2)
      killFilt killPath :=
  fun t ↦ measurable_killPath_filt t

private lemma isCadlag_killPath (ω : OnePoint (Fin 2) × ℝ) :
    IsCadlag (fun t : ℝ≥0 ↦ killPath t ω) := by
  refine ⟨fun t₀ ↦ ?_, fun t₀ ↦ ?_⟩
  · by_cases ht₀ : (t₀ : ℝ) < ω.2
    · let u : ℝ≥0 := ⟨ω.2, (t₀.coe_nonneg.trans_lt ht₀).le⟩
      have ht₀u : t₀ < u := NNReal.coe_lt_coe.mp ht₀
      have hev : ∀ᶠ t : ℝ≥0 in 𝓝[Set.Ioi t₀] t₀, killPath t ω = killPath t₀ ω := by
        filter_upwards [nhdsWithin_le_nhds (isOpen_Iio.mem_nhds ht₀u)] with t ht
        have hlt : (t : ℝ) < ω.2 := NNReal.coe_lt_coe.mp ht
        simp [killPath, ht₀, hlt]
      exact tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)
    · have hev : ∀ᶠ t : ℝ≥0 in 𝓝[Set.Ioi t₀] t₀, killPath t ω = killPath t₀ ω := by
        refine eventually_nhdsWithin_of_forall fun t ht ↦ ?_
        have hnot : ¬ (t : ℝ) < ω.2 := fun h ↦ ht₀ ((NNReal.coe_lt_coe.mpr ht).trans h)
        simp [killPath, ht₀, hnot]
      exact tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)
  · by_cases ht₀ : (t₀ : ℝ) < ω.2
    · refine ⟨ω.1, ?_⟩
      have hev : ∀ᶠ t : ℝ≥0 in 𝓝[Set.Iio t₀] t₀, killPath t ω = ω.1 := by
        refine eventually_nhdsWithin_of_forall fun t ht ↦ ?_
        have hlt : (t : ℝ) < ω.2 := (NNReal.coe_lt_coe.mpr ht).trans ht₀
        simp [killPath, hlt]
      exact tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)
    · have hle : ω.2 ≤ (t₀ : ℝ) := not_lt.mp ht₀
      rcases hle.eq_or_lt with heq | hlt
      · refine ⟨ω.1, ?_⟩
        have hev : ∀ᶠ t : ℝ≥0 in 𝓝[Set.Iio t₀] t₀, killPath t ω = ω.1 := by
          refine eventually_nhdsWithin_of_forall fun t ht ↦ ?_
          have ht_lt : (t : ℝ) < ω.2 := heq ▸ NNReal.coe_lt_coe.mpr ht
          simp [killPath, ht_lt]
        exact tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)
      · refine ⟨OnePoint.infty, ?_⟩
        rcases eq_or_ne t₀ 0 with rfl | ht₀0
        · have hemp : Set.Iio (0 : ℝ≥0) = ∅ :=
            Set.eq_empty_of_forall_notMem fun x hx ↦ not_lt.mpr x.coe_nonneg hx
          rw [hemp, nhdsWithin_empty]
          exact tendsto_bot
        · let s : ℝ≥0 := ⟨max 0 ω.2, le_max_left _ _⟩
          have hst₀ : s < t₀ := NNReal.coe_lt_coe.mp
            (max_lt (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr ht₀0)) hlt)
          have hev : ∀ᶠ t : ℝ≥0 in 𝓝[Set.Iio t₀] t₀, killPath t ω = OnePoint.infty := by
            filter_upwards [nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds hst₀)] with t ht
            have hnot : ¬ (t : ℝ) < ω.2 :=
              not_lt.mpr ((le_max_right 0 ω.2).trans (NNReal.coe_lt_coe.mp ht).le)
            simp [killPath, hnot]
          exact tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)

private lemma measurable_killPath (t : ℝ≥0) :
    @Measurable (OnePoint (Fin 2) × ℝ) (OnePoint (Fin 2)) _ instMΔFin2 (killPath t) :=
  (measurable_killPath_filt t).mono (killFilt.le t) le_rfl

private lemma killProb_fst_ae_eq (x : OnePoint (Fin 2)) :
    ∀ᵐ ω ∂(killProb x), ω.1 = x := by
  have hmeas : MeasurableSet {ω : OnePoint (Fin 2) × ℝ | ω.1 ≠ x} :=
    (measurable_fst (measurableSet_onePoint_fin2 {x})).compl
  rw [ae_iff]
  change killProb x {ω : OnePoint (Fin 2) × ℝ | ω.1 ≠ x} = 0
  rw [killProb_apply x hmeas]
  simp

private lemma start_ae_killPath (x : OnePoint (Fin 2)) :
    ∀ᵐ ω ∂(killProb x), killPath 0 ω = x := by
  have hmeas : MeasurableSet {ω : OnePoint (Fin 2) × ℝ | killPath 0 ω ≠ x} :=
    ((measurable_killPath 0) (measurableSet_onePoint_fin2 {x})).compl
  rw [ae_iff]
  change killProb x {ω : OnePoint (Fin 2) × ℝ | killPath 0 ω ≠ x} = 0
  rw [killProb_apply x hmeas]
  have hsub : {τ : ℝ | killPath 0 (x, τ) ≠ x} ⊆ Set.Iic (0 : ℝ) := fun τ hτ ↦ by
    by_contra hgt
    exact hτ (by simp [killPath, not_le.mp hgt])
  exact measure_mono_null hsub expMeasure_nonpos_zero

private lemma cemetery_absorbed_killPath (ω : OnePoint (Fin 2) × ℝ) {s t : ℝ≥0} (hst : s ≤ t)
    (hs : killPath s ω = OnePoint.infty) : killPath t ω = OnePoint.infty := by
  by_cases ht : (t : ℝ) < ω.2
  · have hlt : (s : ℝ) < ω.2 := (NNReal.coe_le_coe.mpr hst).trans_lt ht
    simpa [killPath, ht, hlt] using hs
  · simp [killPath, ht]

private lemma law_eq_transition_killPath (t : ℝ≥0) (x : OnePoint (Fin 2)) :
    @Measure.map (OnePoint (Fin 2) × ℝ) (OnePoint (Fin 2)) _ instMΔFin2
      (killPath t) (killProb x) = killTransition t x := by
  have _ : IsProbabilityMeasure (expMeasure (1 : ℝ)) := isProbabilityMeasure_expMeasure zero_lt_one
  refine Measure.ext fun A _ ↦ ?_
  have hA := measurableSet_onePoint_fin2 A
  rw [Measure.map_apply (measurable_killPath t) hA,
    killProb_apply x (measurable_killPath t hA)]
  induction x using OnePoint.rec with
  | infty =>
    by_cases hinf : OnePoint.infty ∈ A
    · have hset : {τ : ℝ | (OnePoint.infty, τ) ∈ killPath t ⁻¹' A} = Set.univ :=
        Set.eq_univ_of_forall fun τ ↦ by simp [Set.mem_preimage, killPath, hinf]
      rw [hset, measure_univ, killTransition_infty, Measure.dirac_apply' _ hA,
        Set.indicator_of_mem hinf, Pi.one_apply]
    · have hset : {τ : ℝ | (OnePoint.infty, τ) ∈ killPath t ⁻¹' A} = ∅ :=
        Set.eq_empty_of_forall_notMem fun τ ↦ by simp [Set.mem_preimage, killPath, hinf]
      rw [hset, measure_empty, killTransition_infty, Measure.dirac_apply' _ hA,
        Set.indicator_of_notMem hinf]
  | coe a =>
    rw [killTransition_some, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
      Measure.dirac_apply' _ hA, Measure.dirac_apply' _ hA]
    by_cases ha : OnePoint.some a ∈ A <;> by_cases hinf : OnePoint.infty ∈ A
    · have hset : {τ : ℝ | (OnePoint.some a, τ) ∈ killPath t ⁻¹' A} = Set.univ :=
        Set.eq_univ_of_forall fun τ ↦ by
          by_cases hτ : (t : ℝ) < τ <;> simp [Set.mem_preimage, killPath, hτ, ha, hinf]
      rw [hset, measure_univ, Set.indicator_of_mem ha, Set.indicator_of_mem hinf,
        Pi.one_apply, Pi.one_apply, mul_one, mul_one,
        ← ENNReal.ofReal_add (Real.exp_nonneg _)
          (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith [t.coe_nonneg]))),
        add_sub_cancel, ENNReal.ofReal_one]
    · have hset : {τ : ℝ | (OnePoint.some a, τ) ∈ killPath t ⁻¹' A} = Set.Ioi (t : ℝ) := by
        ext τ
        simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Ioi, killPath]
        by_cases h : (t : ℝ) < τ <;> simp [h, ha, hinf]
      rw [hset, expMeasure_Ioi t.coe_nonneg, Set.indicator_of_mem ha,
        Set.indicator_of_notMem hinf, Pi.one_apply, mul_one, mul_zero, add_zero]
    · have hset : {τ : ℝ | (OnePoint.some a, τ) ∈ killPath t ⁻¹' A} = Set.Iic (t : ℝ) := by
        ext τ
        simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Iic, killPath]
        by_cases h : (t : ℝ) < τ <;> simp [h, not_lt.mp, not_le.mpr, ha, hinf]
      rw [hset, expMeasure_Iic (t : ℝ), ite_eq_left_iff.mpr fun h ↦ absurd t.coe_nonneg h,
        Set.indicator_of_notMem ha, Set.indicator_of_mem hinf, Pi.one_apply, mul_zero, zero_add,
        mul_one]
    · have hset : {τ : ℝ | (OnePoint.some a, τ) ∈ killPath t ⁻¹' A} = ∅ :=
        Set.eq_empty_of_forall_notMem fun τ ↦ by
          by_cases hτ : (t : ℝ) < τ <;> simp [Set.mem_preimage, killPath, hτ, ha, hinf]
      rw [hset, measure_empty, Set.indicator_of_notMem ha, Set.indicator_of_notMem hinf,
        mul_zero, mul_zero, add_zero]

private lemma killFilt_mem_iff_of_gt {s : ℝ≥0} {B : Set (OnePoint (Fin 2) × ℝ)}
    (hB : MeasurableSet[killFilt s] B) {x : OnePoint (Fin 2)} {τ₁ τ₂ : ℝ}
    (hτ₁ : (s : ℝ) < τ₁) (hτ₂ : (s : ℝ) < τ₂) : (x, τ₁) ∈ B ↔ (x, τ₂) ∈ B := by
  obtain ⟨B', _, rfl⟩ := hB
  have heq : killProj s (x, τ₁) = killProj s (x, τ₂) := by
    simp [killProj, not_le.mpr hτ₁, not_le.mpr hτ₂, min_eq_right hτ₁.le, min_eq_right hτ₂.le]
  simp only [Set.mem_preimage, heq]

private lemma killFilt_stoppingTime_eq_of_lt
    {τ : OnePoint (Fin 2) × ℝ → WithTop ℝ≥0} (hτ : IsStoppingTime killFilt τ)
    {x : OnePoint (Fin 2)} {u : ℝ≥0} {ξ₁ ξ₂ : ℝ}
    (hτ₁ : τ (x, ξ₁) = (u : WithTop ℝ≥0)) (hu₁ : (u : ℝ) < ξ₁) (hu₂ : (u : ℝ) < ξ₂) :
    τ (x, ξ₂) = (u : WithTop ℝ≥0) := by
  have hle : τ (x, ξ₂) ≤ (u : WithTop ℝ≥0) :=
    (killFilt_mem_iff_of_gt (hτ u) hu₁ hu₂).mp (le_of_eq hτ₁)
  refine le_antisymm hle (not_lt.mp fun hlt ↦ ?_)
  induction h : τ (x, ξ₂) using WithTop.recTopCoe with
  | top => rw [h] at hlt; exact not_lt.mpr le_top hlt
  | coe v =>
    have hvu : v < u := WithTop.coe_lt_coe.mp (h ▸ hlt)
    have hv₁ : (v : ℝ) < ξ₁ := (NNReal.coe_lt_coe.mpr hvu).trans hu₁
    have hv₂ : (v : ℝ) < ξ₂ := (NNReal.coe_lt_coe.mpr hvu).trans hu₂
    have h1 : τ (x, ξ₁) ≤ (v : WithTop ℝ≥0) :=
      (killFilt_mem_iff_of_gt (hτ v) hv₂ hv₁).mp (le_of_eq h)
    rw [hτ₁, WithTop.coe_le_coe] at h1
    exact (not_le_of_gt hvu) h1

private lemma expMeasure_killPath_add_gt (x : OnePoint (Fin 2)) (u t : ℝ≥0)
    (A : Set (OnePoint (Fin 2))) :
    expMeasure 1 {ξ : ℝ | (u : ℝ) < ξ ∧ killPath (u + t) (x, ξ) ∈ A} =
      killTransition t x A * expMeasure 1 (Set.Ioi (u : ℝ)) := by
  have hA := measurableSet_onePoint_fin2 A
  induction x using OnePoint.rec with
  | infty =>
    rw [killTransition_infty, Measure.dirac_apply' _ hA]
    by_cases hinf : OnePoint.infty ∈ A
    · have hset : {ξ : ℝ | (u : ℝ) < ξ ∧ killPath (u + t) (OnePoint.infty, ξ) ∈ A} =
          Set.Ioi (u : ℝ) := by
        ext ξ
        simp only [Set.mem_ofPred_eq, Set.mem_Ioi, killPath, ite_self, and_iff_left_iff_imp]
        intro _
        exact hinf
      rw [hset, Set.indicator_of_mem hinf, Pi.one_apply, one_mul]
    · have hset : {ξ : ℝ | (u : ℝ) < ξ ∧ killPath (u + t) (OnePoint.infty, ξ) ∈ A} = ∅ :=
        Set.eq_empty_of_forall_notMem fun ξ ⟨_, hkp⟩ ↦ by
          simp only [killPath, ite_self] at hkp
          exact hinf hkp
      rw [hset, measure_empty, Set.indicator_of_notMem hinf, zero_mul]
  | coe a =>
    rw [killTransition_some, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
      Measure.dirac_apply' _ hA, Measure.dirac_apply' _ hA, expMeasure_Ioi u.coe_nonneg]
    by_cases ha : OnePoint.some a ∈ A <;> by_cases hinf : OnePoint.infty ∈ A
    · have hset : {ξ : ℝ | (u : ℝ) < ξ ∧ killPath (u + t) (OnePoint.some a, ξ) ∈ A} =
          Set.Ioi (u : ℝ) := by
        ext ξ
        simp only [Set.mem_ofPred_eq, Set.mem_Ioi, and_iff_left_iff_imp, killPath]
        intro _
        split_ifs <;> assumption
      rw [hset, expMeasure_Ioi u.coe_nonneg, Set.indicator_of_mem ha, Set.indicator_of_mem hinf]
      simp only [Pi.one_apply, mul_one]
      rw [← ENNReal.ofReal_add (Real.exp_nonneg _)
          (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith [t.coe_nonneg]))),
        add_sub_cancel, ENNReal.ofReal_one, one_mul]
    · have hset : {ξ : ℝ | (u : ℝ) < ξ ∧ killPath (u + t) (OnePoint.some a, ξ) ∈ A} =
          Set.Ioi ((u + t : ℝ≥0) : ℝ) := by
        ext ξ
        simp only [Set.mem_ofPred_eq, Set.mem_Ioi, killPath]
        constructor
        · rintro ⟨_, hkp⟩
          split_ifs at hkp with hτ
          · exact hτ
          · exact absurd hkp hinf
        · intro hτ
          have hu_lt : (u : ℝ) < ξ :=
            lt_of_le_of_lt (NNReal.coe_le_coe.mpr le_self_add) hτ
          refine ⟨hu_lt, ?_⟩
          rw [ite_eq_left_iff.mpr fun h ↦ absurd hτ h]
          exact ha
      rw [hset, expMeasure_Ioi (u + t).coe_nonneg, Set.indicator_of_mem ha,
        Set.indicator_of_notMem hinf, Pi.one_apply, mul_one, mul_zero, add_zero,
        ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
      congr 2; push_cast; ring
    · have hset : {ξ : ℝ | (u : ℝ) < ξ ∧ killPath (u + t) (OnePoint.some a, ξ) ∈ A} =
          Set.Ioc (u : ℝ) ((u + t : ℝ≥0) : ℝ) := by
        ext ξ
        simp only [Set.mem_ofPred_eq, Set.mem_Ioc, killPath]
        constructor
        · rintro ⟨hu, hkp⟩
          refine ⟨hu, ?_⟩
          split_ifs at hkp with hτ
          · exact absurd hkp ha
          · exact not_lt.mp hτ
        · rintro ⟨hu, hle⟩
          refine ⟨hu, ?_⟩
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hle)]
          exact hinf
      rw [hset, expMeasure_Ioc u.coe_nonneg (NNReal.coe_le_coe.mpr le_self_add),
        Set.indicator_of_notMem ha, Set.indicator_of_mem hinf, Pi.one_apply, mul_zero, zero_add,
        mul_one, ← ENNReal.ofReal_mul
          (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith [t.coe_nonneg])))]
      congr 2
      rw [NNReal.coe_add, neg_add, Real.exp_add]
      ring
    · have hset : {ξ : ℝ | (u : ℝ) < ξ ∧ killPath (u + t) (OnePoint.some a, ξ) ∈ A} = ∅ :=
        Set.eq_empty_of_forall_notMem fun ξ ⟨_, hkp⟩ ↦ by
          dsimp only [killPath] at hkp
          split_ifs at hkp
          · exact ha hkp
          · exact hinf hkp
      rw [hset, measure_empty, Set.indicator_of_notMem ha, Set.indicator_of_notMem hinf,
        mul_zero, mul_zero, add_zero, zero_mul]

private lemma markov_property_killPath (x : OnePoint (Fin 2)) (s t : ℝ≥0)
    {B : Set (OnePoint (Fin 2) × ℝ)} {A : Set (OnePoint (Fin 2))}
    (hB : MeasurableSet[killFilt s] B) (_ : MeasurableSet[instMΔFin2] A) :
    killProb x (B ∩ killPath (s + t) ⁻¹' A) =
      ∫⁻ ω in B, killTransition t (killPath s ω) A ∂(killProb x) := by
  have hB_meas : MeasurableSet B := killFilt.le s B hB
  have hA : MeasurableSet[instMΔFin2] A := measurableSet_onePoint_fin2 A
  let S : Set (OnePoint (Fin 2) × ℝ) := {ω | (s : ℝ) < ω.2}
  have hS : MeasurableSet S := measurableSet_Ioi.preimage measurable_snd
  have hsplit_B : B = (B ∩ S) ∪ (B ∩ Sᶜ) := (Set.inter_union_compl B S).symm
  have hdisj_B : Disjoint (B ∩ S) (B ∩ Sᶜ) :=
    disjoint_compl_right.mono inter_subset_right inter_subset_right
  have hsplit_L : B ∩ killPath (s + t) ⁻¹' A =
      ((B ∩ S) ∩ killPath (s + t) ⁻¹' A) ∪ ((B ∩ Sᶜ) ∩ killPath (s + t) ⁻¹' A) := by
    ext ω; simp only [Set.mem_inter_iff, Set.mem_union, Set.mem_compl_iff]; tauto
  have hdisj_L : Disjoint ((B ∩ S) ∩ killPath (s + t) ⁻¹' A)
      ((B ∩ Sᶜ) ∩ killPath (s + t) ⁻¹' A) :=
    (disjoint_compl_right.mono inter_subset_right inter_subset_right).mono
      inter_subset_left inter_subset_left
  have hdead : killProb x ((B ∩ Sᶜ) ∩ killPath (s + t) ⁻¹' A) =
      ∫⁻ ω in (B ∩ Sᶜ), killTransition t (killPath s ω) A ∂(killProb x) := by
    have hpath : ∀ ω ∈ B ∩ Sᶜ, killPath s ω = OnePoint.infty ∧
        killPath (s + t) ω = OnePoint.infty := by
      rintro ω ⟨_, hω⟩
      have hnot₁ : ¬ (s : ℝ) < ω.2 := hω
      have hle : ω.2 ≤ (s : ℝ) := not_lt.mp hnot₁
      have hnot₂ : ¬ (s : ℝ) + t < ω.2 := by
        have h' : ¬ ((s + t : ℝ≥0) : ℝ) < ω.2 :=
          not_lt.mpr (hle.trans (NNReal.coe_le_coe.mpr le_self_add))
        simpa [NNReal.coe_add] using h'
      exact ⟨by dsimp only [killPath]; exact ite_eq_right_iff.mpr fun h ↦ absurd h hnot₁,
        by dsimp only [killPath]; exact ite_eq_right_iff.mpr fun h ↦ absurd h hnot₂⟩
    have hrhs : ∫⁻ ω in (B ∩ Sᶜ), killTransition t (killPath s ω) A ∂(killProb x) =
        killTransition t OnePoint.infty A * killProb x (B ∩ Sᶜ) := by
      calc ∫⁻ ω in (B ∩ Sᶜ), killTransition t (killPath s ω) A ∂(killProb x)
          = ∫⁻ _ in (B ∩ Sᶜ), killTransition t OnePoint.infty A ∂(killProb x) :=
            setLIntegral_congr_fun (hB_meas.inter hS.compl) fun ω hω ↦ by
              rw [(hpath ω hω).1]
        _ = killTransition t OnePoint.infty A * killProb x (B ∩ Sᶜ) := setLIntegral_const _ _
    rw [hrhs, killTransition_infty, Measure.dirac_apply' _ hA]
    by_cases hinf : OnePoint.infty ∈ A
    · have heq : (B ∩ Sᶜ) ∩ killPath (s + t) ⁻¹' A = B ∩ Sᶜ := by
        ext ω; constructor
        · exact fun h ↦ h.1
        · intro h; exact ⟨h, by simp [(hpath ω h).2, hinf]⟩
      rw [heq, Set.indicator_of_mem hinf, Pi.one_apply, one_mul]
    · have heq : (B ∩ Sᶜ) ∩ killPath (s + t) ⁻¹' A = ∅ :=
        Set.eq_empty_of_forall_notMem fun ω ⟨h1, h2⟩ ↦ by
          rw [Set.mem_preimage, (hpath ω h1).2] at h2; exact hinf h2
      rw [heq, measure_empty, Set.indicator_of_notMem hinf, zero_mul]
  have halive : killProb x ((B ∩ S) ∩ killPath (s + t) ⁻¹' A) =
      ∫⁻ ω in (B ∩ S), killTransition t (killPath s ω) A ∂(killProb x) := by
    have hae : ∀ᵐ ω ∂((killProb x).restrict (B ∩ S)),
        killTransition t (killPath s ω) A = killTransition t x A := by
      have hae_fst : ∀ᵐ ω ∂((killProb x).restrict (B ∩ S)), ω.1 = x :=
        ae_restrict_of_ae (killProb_fst_ae_eq x)
      have hae_mem : ∀ᵐ ω ∂((killProb x).restrict (B ∩ S)), ω ∈ B ∩ S :=
        ae_restrict_mem (hB_meas.inter hS)
      filter_upwards [hae_fst, hae_mem] with ω hfst ⟨_, hωS⟩
      have hgt : (s : ℝ) < ω.2 := hωS
      simp [killPath, hgt, hfst]
    have hrhs : ∫⁻ ω in (B ∩ S), killTransition t (killPath s ω) A ∂(killProb x) =
        killTransition t x A * killProb x (B ∩ S) := by
      calc ∫⁻ ω in (B ∩ S), killTransition t (killPath s ω) A ∂(killProb x)
          = ∫⁻ _ in (B ∩ S), killTransition t x A ∂(killProb x) := lintegral_congr_ae hae
        _ = killTransition t x A * killProb x (B ∩ S) := setLIntegral_const _ _
    rw [hrhs]
    have hBS_meas : MeasurableSet (B ∩ S) := hB_meas.inter hS
    have hL_meas : MeasurableSet ((B ∩ S) ∩ killPath (s + t) ⁻¹' A) :=
      hBS_meas.inter (measurable_killPath (s + t) hA)
    rw [killProb_apply x hL_meas, killProb_apply x hBS_meas]
    by_cases hmem : (x, (s : ℝ) + 1) ∈ B
    · have hB_iff : ∀ ξ : ℝ, (s : ℝ) < ξ → ((x, ξ) ∈ B ↔ True) := fun ξ hξ ↦
        ⟨fun _ ↦ trivial, fun _ ↦
          (killFilt_mem_iff_of_gt hB (by linarith : (s : ℝ) < s + 1) hξ).mp hmem⟩
      have hsetL : {ξ : ℝ | (x, ξ) ∈ (B ∩ S) ∩ killPath (s + t) ⁻¹' A} =
          {ξ : ℝ | (s : ℝ) < ξ ∧ killPath (s + t) (x, ξ) ∈ A} := by
        ext ξ
        simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage, S]
        constructor
        · rintro ⟨⟨_, hξ⟩, hkp⟩; exact ⟨hξ, hkp⟩
        · rintro ⟨hξ, hkp⟩; exact ⟨⟨(hB_iff ξ hξ).mpr trivial, hξ⟩, hkp⟩
      have hsetR : {ξ : ℝ | (x, ξ) ∈ B ∩ S} = Set.Ioi (s : ℝ) := by
        ext ξ
        simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_Ioi, S]
        exact ⟨fun h ↦ h.2, fun h ↦ ⟨(hB_iff ξ h).mpr trivial, h⟩⟩
      rw [hsetL, hsetR, expMeasure_killPath_add_gt]
    · have hsetL : {ξ : ℝ | (x, ξ) ∈ (B ∩ S) ∩ killPath (s + t) ⁻¹' A} = ∅ :=
        Set.eq_empty_of_forall_notMem fun ξ ⟨⟨h1, h2⟩, _⟩ ↦
          hmem ((killFilt_mem_iff_of_gt hB h2 (by linarith : (s : ℝ) < s + 1)).mp h1)
      have hsetR : {ξ : ℝ | (x, ξ) ∈ B ∩ S} = ∅ :=
        Set.eq_empty_of_forall_notMem fun ξ ⟨h1, h2⟩ ↦
          hmem ((killFilt_mem_iff_of_gt hB h2 (by linarith : (s : ℝ) < s + 1)).mp h1)
      rw [hsetL, hsetR, measure_empty, mul_zero]
  rw [hsplit_L, measure_union hdisj_L ((hB_meas.inter hS.compl).inter (measurable_killPath (s +
    t) hA))]
  conv_rhs => rw [hsplit_B, lintegral_union (hB_meas.inter hS.compl) hdisj_B]
  rw [hdead, halive]

private def untopNN (x : WithTop ℝ≥0) : ℝ≥0 :=
  WithTop.untopD (α := ℝ≥0) 0 x

private lemma untopNN_eq (x : WithTop ℝ≥0) : untopNN x = WithTop.untopD (α := ℝ≥0) 0 x :=
  rfl

private lemma untopNN_coe (u : ℝ≥0) : untopNN (u : WithTop ℝ≥0) = u :=
  rfl

private lemma measurable_untopNN {α : Type*} [MeasurableSpace α] {f : α → WithTop ℝ≥0}
    (hf : Measurable f) : Measurable (fun a ↦ untopNN (f a)) :=
  hf.untopD (0 : ℝ≥0)

private lemma strong_markov_killPath (x : OnePoint (Fin 2))
    {τ : OnePoint (Fin 2) × ℝ → WithTop ℝ≥0} (hτ : IsStoppingTime killFilt τ) (t : ℝ≥0)
    {B : Set (OnePoint (Fin 2) × ℝ)} {A : Set (OnePoint (Fin 2))}
    (hB : MeasurableSet[hτ.measurableSpace] B) (_ : MeasurableSet[instMΔFin2] A) :
    killProb x (B ∩ {ω | τ ω < ⊤} ∩ {ω | killPath ((τ ω).untopD (0 : ℝ≥0) + t) ω ∈ A}) =
      ∫⁻ ω in B ∩ {ω | τ ω < ⊤}, killTransition t (killPath ((τ ω).untopD (0 : ℝ≥0)) ω) A
        ∂(killProb x) := by
  have hB_meas : MeasurableSet B := hτ.measurableSpace_le B hB
  have hτ_meas : Measurable τ := hτ.measurable'
  have huntop_meas : Measurable (fun ω ↦ (untopNN (τ ω) : ℝ)) :=
    NNReal.continuous_coe.measurable.comp (measurable_untopNN hτ_meas)
  have htop_meas : MeasurableSet {ω : OnePoint (Fin 2) × ℝ | τ ω < ⊤} :=
    hτ_meas measurableSet_Iio
  have hBT_meas : MeasurableSet (B ∩ {ω | τ ω < ⊤}) := hB_meas.inter htop_meas
  have hA : MeasurableSet[instMΔFin2] A := measurableSet_onePoint_fin2 A
  let S : Set (OnePoint (Fin 2) × ℝ) := {ω | (untopNN (τ ω) : ℝ) < ω.2}
  have hS : MeasurableSet S := measurableSet_lt huntop_meas measurable_snd
  have hhit_meas : MeasurableSet {ω : OnePoint (Fin 2) × ℝ |
      killPath ((τ ω).untopD (0 : ℝ≥0) + t) ω ∈ A} := by
    let g : OnePoint (Fin 2) × ℝ → OnePoint (Fin 2) :=
      fun ω ↦ if ((untopNN (τ ω) + t : ℝ≥0) : ℝ) < ω.2 then ω.1 else OnePoint.infty
    have hg : @Measurable (OnePoint (Fin 2) × ℝ) (OnePoint (Fin 2)) _ instMΔFin2 g := by
      have hcond : MeasurableSet {ω : OnePoint (Fin 2) × ℝ |
          ((untopNN (τ ω) + t : ℝ≥0) : ℝ) < ω.2} :=
        measurableSet_lt (NNReal.continuous_coe.measurable.comp
          ((measurable_untopNN hτ_meas).add measurable_const)) measurable_snd
      have hfst : @Measurable (OnePoint (Fin 2) × ℝ) (OnePoint (Fin 2)) _ instMΔFin2 Prod.fst :=
        fun s _ ↦ measurable_fst (measurableSet_onePoint_fin2 s)
      exact Measurable.ite hcond hfst measurable_const
    exact hg hA
  have hsplit_BT : B ∩ {ω | τ ω < ⊤} =
      ((B ∩ {ω | τ ω < ⊤}) ∩ S) ∪ ((B ∩ {ω | τ ω < ⊤}) ∩ Sᶜ) :=
    (Set.inter_union_compl (B ∩ {ω | τ ω < ⊤}) S).symm
  have hdisj_BT : Disjoint ((B ∩ {ω | τ ω < ⊤}) ∩ S) ((B ∩ {ω | τ ω < ⊤}) ∩ Sᶜ) :=
    disjoint_compl_right.mono inter_subset_right inter_subset_right
  have hsplit_L : (B ∩ {ω | τ ω < ⊤}) ∩ {ω | killPath ((τ ω).untopD (0 : ℝ≥0) + t) ω ∈ A} =
      (((B ∩ {ω | τ ω < ⊤}) ∩ S) ∩ {ω | killPath ((τ ω).untopD (0 : ℝ≥0) + t) ω ∈ A}) ∪
      (((B ∩ {ω | τ ω < ⊤}) ∩ Sᶜ) ∩ {ω | killPath ((τ ω).untopD (0 : ℝ≥0) + t) ω ∈ A}) := by
    ext ω; by_cases h : ω ∈ S <;> simp [h]
  have hdisj_L :
      Disjoint (((B ∩ {ω | τ ω < ⊤}) ∩ S) ∩
          {ω | killPath ((τ ω).untopD (0 : ℝ≥0) + t) ω ∈ A})
        (((B ∩ {ω | τ ω < ⊤}) ∩ Sᶜ) ∩
          {ω | killPath ((τ ω).untopD (0 : ℝ≥0) + t) ω ∈ A}) :=
    hdisj_BT.mono inter_subset_left inter_subset_left
  have hdead :
      killProb x (((B ∩ {ω | τ ω < ⊤}) ∩ Sᶜ) ∩
          {ω | killPath ((τ ω).untopD (0 : ℝ≥0) + t) ω ∈ A}) =
        ∫⁻ ω in ((B ∩ {ω | τ ω < ⊤}) ∩ Sᶜ),
          killTransition t (killPath ((τ ω).untopD (0 : ℝ≥0)) ω) A ∂(killProb x) := by
    have hpath : ∀ ω ∈ (B ∩ {ω | τ ω < ⊤}) ∩ Sᶜ,
        killPath ((τ ω).untopD (0 : ℝ≥0)) ω = OnePoint.infty ∧
          killPath ((τ ω).untopD (0 : ℝ≥0) + t) ω = OnePoint.infty := by
      rintro ω ⟨_, hω⟩
      have hnot₁ : ¬ (untopNN (τ ω) : ℝ) < ω.2 := hω
      have hle : ω.2 ≤ (untopNN (τ ω) : ℝ) := not_lt.mp hnot₁
      have hnot₂ : ¬ ((untopNN (τ ω) + t : ℝ≥0) : ℝ) < ω.2 :=
        not_lt.mpr (hle.trans (NNReal.coe_le_coe.mpr le_self_add))
      exact
        ⟨by
          dsimp only [killPath]; rw [← untopNN_eq]
          exact ite_eq_right_iff.mpr fun h ↦ absurd h hnot₁,
        by
          dsimp only [killPath]; rw [← untopNN_eq]
          exact ite_eq_right_iff.mpr fun h ↦ absurd h hnot₂⟩
    have hrhs : ∫⁻ ω in ((B ∩ {ω | τ ω < ⊤}) ∩ Sᶜ),
        killTransition t (killPath ((τ ω).untopD (0 : ℝ≥0)) ω) A ∂(killProb x) =
        killTransition t OnePoint.infty A * killProb x ((B ∩ {ω | τ ω < ⊤}) ∩ Sᶜ) := by
      calc ∫⁻ ω in ((B ∩ {ω | τ ω < ⊤}) ∩ Sᶜ),
            killTransition t (killPath ((τ ω).untopD (0 : ℝ≥0)) ω) A ∂(killProb x)
          = ∫⁻ _ in ((B ∩ {ω | τ ω < ⊤}) ∩ Sᶜ),
              killTransition t OnePoint.infty A ∂(killProb x) :=
            setLIntegral_congr_fun (hBT_meas.inter hS.compl) fun ω hω ↦ by rw [(hpath ω hω).1]
        _ = killTransition t OnePoint.infty A * killProb x ((B ∩ {ω | τ ω < ⊤}) ∩ Sᶜ) :=
            setLIntegral_const _ _
    rw [hrhs, killTransition_infty, Measure.dirac_apply' _ hA]
    by_cases hinf : OnePoint.infty ∈ A
    · have heq : ((B ∩ {ω | τ ω < ⊤}) ∩ Sᶜ) ∩
          {ω | killPath ((τ ω).untopD (0 : ℝ≥0) + t) ω ∈ A} =
          (B ∩ {ω | τ ω < ⊤}) ∩ Sᶜ := by
        ext ω; constructor
        · exact fun h ↦ h.1
        · intro h; exact ⟨h, by simp [(hpath ω h).2, hinf]⟩
      rw [heq, Set.indicator_of_mem hinf, Pi.one_apply, one_mul]
    · have heq : ((B ∩ {ω | τ ω < ⊤}) ∩ Sᶜ) ∩
          {ω | killPath ((τ ω).untopD (0 : ℝ≥0) + t) ω ∈ A} = ∅ :=
        Set.eq_empty_of_forall_notMem fun ω ⟨h1, h2⟩ ↦ by
          rw [Set.mem_ofPred_eq, (hpath ω h1).2] at h2; exact hinf h2
      rw [heq, measure_empty, Set.indicator_of_notMem hinf, zero_mul]
  have halive :
      killProb x (((B ∩ {ω | τ ω < ⊤}) ∩ S) ∩
          {ω | killPath ((τ ω).untopD (0 : ℝ≥0) + t) ω ∈ A}) =
        ∫⁻ ω in ((B ∩ {ω | τ ω < ⊤}) ∩ S),
          killTransition t (killPath ((τ ω).untopD (0 : ℝ≥0)) ω) A ∂(killProb x) := by
    have hBS_meas : MeasurableSet ((B ∩ {ω | τ ω < ⊤}) ∩ S) := hBT_meas.inter hS
    have hL_meas : MeasurableSet
        (((B ∩ {ω | τ ω < ⊤}) ∩ S) ∩ {ω | killPath ((τ ω).untopD (0 : ℝ≥0) + t) ω ∈ A}) :=
      hBS_meas.inter hhit_meas
    by_cases hex : ∃ ξ₀ : ℝ, (x, ξ₀) ∈ (B ∩ {ω | τ ω < ⊤}) ∩ S
    · obtain ⟨ξ₀, ⟨hx₀B, hx₀top⟩, hx₀S⟩ := hex
      induction h₀ : τ (x, ξ₀) using WithTop.recTopCoe with
      | top =>
        change τ (x, ξ₀) < ⊤ at hx₀top
        rw [h₀] at hx₀top
        exact absurd hx₀top (lt_irrefl _)
      | coe u₀ =>
        have hu₀_lt : (u₀ : ℝ) < ξ₀ := by
          simp only [S, Set.mem_ofPred_eq] at hx₀S
          rwa [h₀, untopNN_coe] at hx₀S
        have hmem_iff : ∀ ξ : ℝ, (x, ξ) ∈ (B ∩ {ω | τ ω < ⊤}) ∩ S ↔ (u₀ : ℝ) < ξ := by
          intro ξ
          constructor
          · rintro ⟨⟨_, hxtop⟩, hxS⟩
            induction h : τ (x, ξ) using WithTop.recTopCoe with
            | top =>
              change τ (x, ξ) < ⊤ at hxtop
              rw [h] at hxtop
              exact absurd hxtop (lt_irrefl _)
            | coe u =>
              have hu_lt : (u : ℝ) < ξ := by
                simp only [S, Set.mem_ofPred_eq] at hxS
                rwa [h, untopNN_coe] at hxS
              rcases lt_trichotomy u u₀ with hlt | rfl | hgt
              · have heq := killFilt_stoppingTime_eq_of_lt hτ h hu_lt
                  ((NNReal.coe_lt_coe.mpr hlt).trans hu₀_lt)
                rw [h₀] at heq
                exact absurd (WithTop.coe_inj.mp heq) hlt.ne'
              · exact hu_lt
              · have heq := killFilt_stoppingTime_eq_of_lt hτ h₀ hu₀_lt
                  ((NNReal.coe_lt_coe.mpr hgt).trans hu_lt)
                rw [h] at heq
                exact absurd (WithTop.coe_inj.mp heq) hgt.ne'
          · intro hu_ξ
            have hτξ := killFilt_stoppingTime_eq_of_lt hτ h₀ hu₀_lt hu_ξ
            have hBu₀ : MeasurableSet[killFilt u₀] (B ∩ {ω | τ ω ≤ (u₀ : WithTop ℝ≥0)}) :=
              ((hτ.measurableSet B).mp hB).2 u₀
            have hξB : (x, ξ) ∈ B ∩ {ω | τ ω ≤ (u₀ : WithTop ℝ≥0)} :=
              (killFilt_mem_iff_of_gt hBu₀ hu₀_lt hu_ξ).mp ⟨hx₀B, le_of_eq h₀⟩
            have hlt_top : τ (x, ξ) < ⊤ := by rw [hτξ]; exact WithTop.coe_lt_top u₀
            exact ⟨⟨hξB.1, hlt_top⟩, by simp only [S, Set.mem_ofPred_eq]; rwa [hτξ, untopNN_coe]⟩
        have hτ_eq_on : ∀ ξ : ℝ, (u₀ : ℝ) < ξ → τ (x, ξ) = (u₀ : WithTop ℝ≥0) :=
          fun ξ hξ ↦ killFilt_stoppingTime_eq_of_lt hτ h₀ hu₀_lt hξ
        have hae : ∀ᵐ ω ∂((killProb x).restrict ((B ∩ {ω | τ ω < ⊤}) ∩ S)),
            killTransition t (killPath ((τ ω).untopD (0 : ℝ≥0)) ω) A =
              killTransition t x A := by
          have hae_fst :
              ∀ᵐ ω ∂((killProb x).restrict ((B ∩ {ω | τ ω < ⊤}) ∩ S)), ω.1 = x :=
            ae_restrict_of_ae (killProb_fst_ae_eq x)
          have hae_mem :
              ∀ᵐ ω ∂((killProb x).restrict ((B ∩ {ω | τ ω < ⊤}) ∩ S)),
                ω ∈ (B ∩ {ω | τ ω < ⊤}) ∩ S :=
            ae_restrict_mem hBS_meas
          filter_upwards [hae_fst, hae_mem] with ω hfst ⟨_, hωS⟩
          have hgt : (untopNN (τ ω) : ℝ) < ω.2 := hωS
          dsimp only [killPath]
          rw [← untopNN_eq, ite_eq_left_iff.mpr fun h ↦ absurd hgt h, hfst]
        have hrhs : ∫⁻ ω in ((B ∩ {ω | τ ω < ⊤}) ∩ S),
            killTransition t (killPath ((τ ω).untopD (0 : ℝ≥0)) ω) A ∂(killProb x) =
            killTransition t x A * killProb x ((B ∩ {ω | τ ω < ⊤}) ∩ S) := by
          calc ∫⁻ ω in ((B ∩ {ω | τ ω < ⊤}) ∩ S),
                killTransition t (killPath ((τ ω).untopD (0 : ℝ≥0)) ω) A ∂(killProb x)
              = ∫⁻ _ in ((B ∩ {ω | τ ω < ⊤}) ∩ S), killTransition t x A ∂(killProb x) :=
                lintegral_congr_ae hae
            _ = killTransition t x A * killProb x ((B ∩ {ω | τ ω < ⊤}) ∩ S) :=
                setLIntegral_const _ _
        rw [hrhs, killProb_apply x hL_meas, killProb_apply x hBS_meas]
        have hsetL : {ξ : ℝ | (x, ξ) ∈ ((B ∩ {ω | τ ω < ⊤}) ∩ S) ∩
            {ω | killPath ((τ ω).untopD (0 : ℝ≥0) + t) ω ∈ A}} =
            {ξ : ℝ | (u₀ : ℝ) < ξ ∧ killPath (u₀ + t) (x, ξ) ∈ A} := by
          ext ξ
          simp only [Set.mem_ofPred_eq, Set.mem_inter_iff]
          constructor
          · rintro ⟨h1, h2⟩
            have hξ := (hmem_iff ξ).mp h1
            have huntop : (τ (x, ξ)).untopD (0 : ℝ≥0) = u₀ := by
              rw [hτ_eq_on ξ hξ]; rfl
            rw [huntop] at h2
            exact ⟨hξ, h2⟩
          · rintro ⟨hξ, h2⟩
            have huntop : (τ (x, ξ)).untopD (0 : ℝ≥0) = u₀ := by
              rw [hτ_eq_on ξ hξ]; rfl
            refine ⟨(hmem_iff ξ).mpr hξ, ?_⟩
            rwa [huntop]
        have hsetR : {ξ : ℝ | (x, ξ) ∈ (B ∩ {ω | τ ω < ⊤}) ∩ S} = Set.Ioi (u₀ : ℝ) := by
          ext ξ
          simp only [Set.mem_ofPred_eq, Set.mem_Ioi]
          exact hmem_iff ξ
        rw [hsetL, hsetR, expMeasure_killPath_add_gt]
    · push Not at hex
      have hnull : killProb x ((B ∩ {ω | τ ω < ⊤}) ∩ S) = 0 := by
        rw [killProb_apply x hBS_meas]
        have hemp : {ξ : ℝ | (x, ξ) ∈ (B ∩ {ω | τ ω < ⊤}) ∩ S} = ∅ :=
          Set.eq_empty_of_forall_notMem fun ξ h ↦ hex ξ h
        rw [hemp, measure_empty]
      have hnullL :
          killProb x (((B ∩ {ω | τ ω < ⊤}) ∩ S) ∩
            {ω | killPath ((τ ω).untopD (0 : ℝ≥0) + t) ω ∈ A}) = 0 :=
        measure_mono_null inter_subset_left hnull
      rw [hnullL, setLIntegral_measure_zero _ _ hnull]
  rw [hsplit_L, measure_union hdisj_L ((hBT_meas.inter hS.compl).inter hhit_meas)]
  conv_rhs => rw [hsplit_BT, lintegral_union (hBT_meas.inter hS.compl) hdisj_BT]
  rw [hdead, halive]

private lemma quasi_left_continuous_killPath :
    ∀ (x : OnePoint (Fin 2)) (τ : ℕ → OnePoint (Fin 2) × ℝ → WithTop ℝ≥0),
      Monotone τ → (∀ n, IsStoppingTime killFilt (τ n)) →
      ∀ᵐ ω ∂(killProb x), (⨆ n, τ n) ω < ⊤ →
        Tendsto (fun n ↦ killPath ((τ n ω).untopD (0 : ℝ≥0)) ω) atTop
          (𝓝 (killPath (((⨆ n, τ n) ω).untopD (0 : ℝ≥0)) ω)) := by
  intro x τ hmono hτ
  let S : Set (OnePoint (Fin 2) × ℝ) :=
    {ω | ω.1 = x ∧ (⨆ n, τ n) ω < ⊤ ∧
      (∀ n, (untopNN (τ n ω) : ℝ) < ω.2) ∧
      (untopNN ((⨆ n, τ n) ω) : ℝ) = ω.2}
  have hS_sub : S.Subsingleton := by
    have hle_ext : ∀ {a b : ℝ},
        (⨆ n, τ n) (x, a) < ⊤ → (∀ n, (untopNN (τ n (x, a)) : ℝ) < a) →
        (untopNN ((⨆ n, τ n) (x, a)) : ℝ) = a →
        (untopNN ((⨆ n, τ n) (x, b)) : ℝ) = b → a ≤ b → a = b := by
      intro a b htop_a hlt_a heq_a heq_b hab
      rcases hab.eq_or_lt with rfl | hlt_ab
      · rfl
      · have hτeq : ∀ n, τ n (x, b) = τ n (x, a) := fun n ↦ by
          have hna : τ n (x, a) < ⊤ := by
            have hle_n : τ n (x, a) ≤ (⨆ m, τ m) (x, a) := by
              rw [iSup_apply]
              exact le_iSup (fun m ↦ τ m (x, a)) n
            exact hle_n.trans_lt htop_a
          induction h : τ n (x, a) using WithTop.recTopCoe with
          | top => rw [h] at hna; exact absurd hna (lt_irrefl _)
          | coe u =>
            have hua : (u : ℝ) < a := by
              have hu_eq : untopNN (τ n (x, a)) = u := by rw [untopNN_eq, h]; rfl
              simpa [hu_eq] using hlt_a n
            exact killFilt_stoppingTime_eq_of_lt (hτ n) h hua (hua.trans hlt_ab)
        have hsup : (⨆ n, τ n) (x, b) = (⨆ n, τ n) (x, a) := by
          simp only [iSup_apply, hτeq]
        rw [← heq_b, hsup, heq_a]
    rintro ⟨x₁, ξ₁⟩ ⟨rfl, htop₁, hlt₁, heq₁⟩ ⟨x₂, ξ₂⟩ ⟨rfl, htop₂, hlt₂, heq₂⟩
    rcases le_total ξ₁ ξ₂ with h12 | h21
    · exact Prod.ext rfl (hle_ext htop₁ hlt₁ heq₁ heq₂ h12)
    · exact Prod.ext rfl (hle_ext htop₂ hlt₂ heq₂ heq₁ h21).symm
  have hS_null : killProb x S = 0 := by
    by_cases hex : S.Nonempty
    · obtain ⟨ω₀, hω₀⟩ := hex
      have hsub : S ⊆ {ω₀} := fun ω hω ↦ hS_sub hω hω₀
      have hsing : MeasurableSet ({ω₀} : Set (OnePoint (Fin 2) × ℝ)) := by
        rw [show ({ω₀} : Set (OnePoint (Fin 2) × ℝ)) = {ω₀.1} ×ˢ {ω₀.2} by
          ext ⟨a, b⟩; simp [Prod.ext_iff]]
        exact (measurableSet_onePoint_fin2 _).prod (measurableSet_singleton _)
      refine measure_mono_null hsub ?_
      rw [killProb_apply x hsing]
      exact measure_mono_null (fun ξ (hξ : (x, ξ) = ω₀) ↦ congrArg Prod.snd hξ)
        (expMeasure_singleton ω₀.2)
    · rw [Set.not_nonempty_iff_eq_empty.mp hex, measure_empty]
  have hbad_sub :
      {ω : OnePoint (Fin 2) × ℝ | ¬ ((⨆ n, τ n) ω < ⊤ →
        Tendsto (fun n ↦ killPath ((τ n ω).untopD (0 : ℝ≥0)) ω) atTop
          (𝓝 (killPath (((⨆ n, τ n) ω).untopD (0 : ℝ≥0)) ω)))} ⊆ {ω | ω.1 ≠ x} ∪ S := by
    intro ω hω
    by_cases hfst : ω.1 = x
    · right
      simp only [Set.mem_ofPred_eq, not_imp] at hω
      obtain ⟨htop, hntend⟩ := hω
      induction hsup : (⨆ n, τ n) ω using WithTop.recTopCoe with
      | top =>
        rw [hsup] at htop
        exact absurd htop (lt_irrefl _)
      | coe t_inf =>
        have ht_inf_eq : ((⨆ n, τ n) ω).untopD (0 : ℝ≥0) = t_inf := by rw [hsup]; rfl
        let t : ℕ → ℝ≥0 := fun n ↦ (τ n ω).untopD (0 : ℝ≥0)
        have ht_coe : ∀ n, (t n : WithTop ℝ≥0) = τ n ω := fun n ↦ by
          have hle : τ n ω ≤ (t_inf : WithTop ℝ≥0) := by
            rw [← hsup, iSup_apply]
            exact le_iSup (fun m ↦ τ m ω) n
          induction hn : τ n ω using WithTop.recTopCoe with
          | top =>
            rw [hn] at hle
            exact absurd hle (not_le.mpr (WithTop.coe_lt_top t_inf))
          | coe r =>
            have hreq : t n = r := by dsimp only [t]; rw [hn]; rfl
            rw [hreq]
        have ht_le : ∀ n, t n ≤ t_inf := fun n ↦ by
          rw [← WithTop.coe_le_coe, ht_coe n, ← hsup, iSup_apply]
          exact le_iSup (fun m ↦ τ m ω) n
        have ht_mono : Monotone t := fun m n hmn ↦ by
          rw [← WithTop.coe_le_coe, ht_coe m, ht_coe n]
          exact hmono hmn ω
        have hiSup_eq : ⨆ n, t n = t_inf := by
          refine le_antisymm (ciSup_le ht_le) ?_
          rw [← WithTop.coe_le_coe, ← hsup, iSup_apply]
          refine iSup_le fun n ↦ ?_
          rw [← ht_coe n, WithTop.coe_le_coe]
          exact le_ciSup ⟨t_inf, Set.forall_mem_range.mpr ht_le⟩ n
        have htend_real : Tendsto (fun n ↦ (t n : ℝ)) atTop (𝓝 (t_inf : ℝ)) := by
          have ht_nn : Tendsto t atTop (𝓝 t_inf) := by
            rw [← hiSup_eq]
            exact tendsto_atTop_ciSup ht_mono ⟨t_inf, Set.forall_mem_range.mpr ht_le⟩
          exact NNReal.continuous_coe.continuousAt.tendsto.comp ht_nn
        have hlt_lt : ¬ (t_inf : ℝ) < ω.2 := fun h ↦ hntend <| by
          have hconst : ∀ n, killPath (t n) ω = killPath t_inf ω := fun n ↦ by
            have hn : (t n : ℝ) < ω.2 := (NNReal.coe_le_coe.mpr (ht_le n)).trans_lt h
            simp [killPath, h, hn]
          rw [ht_inf_eq]
          exact tendsto_const_nhds.congr fun n ↦ (hconst n).symm
        have hgt_lt : ¬ ω.2 < (t_inf : ℝ) := fun h ↦ hntend <| by
          have hev : ∀ᶠ n in atTop, killPath (t n) ω = killPath t_inf ω := by
            filter_upwards [htend_real.eventually (isOpen_Ioi.mem_nhds h)] with n hn
            simp [killPath, not_lt.mpr h.le, not_lt.mpr (hn : ω.2 < (t n : ℝ)).le]
          rw [ht_inf_eq]
          exact tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)
        have heq_ω2 : (t_inf : ℝ) = ω.2 := le_antisymm (not_lt.mp hgt_lt) (not_lt.mp hlt_lt)
        have hstrict : ∀ n, t n < t_inf := fun n ↦ lt_of_le_of_ne (ht_le n) fun hne ↦ hntend <| by
          have hev : ∀ᶠ m in atTop, killPath (t m) ω = killPath t_inf ω := by
            refine eventually_atTop.mpr ⟨n, fun m hm ↦ ?_⟩
            have hm_eq : t m = t_inf := le_antisymm (ht_le m) (hne ▸ ht_mono hm)
            rw [hm_eq]
          rw [ht_inf_eq]
          exact tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)
        refine ⟨hfst, htop, fun n ↦ ?_, by rw [untopNN_eq, ht_inf_eq, heq_ω2]⟩
        exact heq_ω2 ▸ NNReal.coe_lt_coe.mpr (hstrict n)
    · exact Or.inl hfst
  have hfst_null : killProb x {ω : OnePoint (Fin 2) × ℝ | ω.1 ≠ x} = 0 := by
    have hae := killProb_fst_ae_eq x
    rwa [ae_iff] at hae
  rw [ae_iff]
  exact measure_mono_null hbad_sub (measure_union_null hfst_null hS_null)

private lemma symmetric_killTransition :
    ∀ (t : ℝ≥0) {f g : Fin 2 → ℝ≥0∞}, Measurable f → Measurable g →
      ∫⁻ x : Fin 2, f x * ∫⁻ y : OnePoint (Fin 2), Option.elim y 0 g
          ∂killTransition t (OnePoint.some x) ∂Measure.count =
        ∫⁻ x : Fin 2, g x * ∫⁻ y : OnePoint (Fin 2), Option.elim y 0 f
          ∂killTransition t (OnePoint.some x) ∂Measure.count := by
  intro t f g _ _
  have hinner : ∀ (h : Fin 2 → ℝ≥0∞) (x : Fin 2),
      ∫⁻ y : OnePoint (Fin 2), Option.elim y 0 h ∂killTransition t (OnePoint.some x) =
        ENNReal.ofReal (Real.exp (-(t : ℝ))) * h x := by
    intro h x
    have hm : Measurable (fun y : OnePoint (Fin 2) ↦ Option.elim y 0 h) :=
      measurable_onePoint_fin2 _
    rw [killTransition_some, lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure,
      lintegral_dirac' _ hm, lintegral_dirac' _ hm]
    change ENNReal.ofReal (Real.exp (-(t : ℝ))) * h x +
        ENNReal.ofReal (1 - Real.exp (-(t : ℝ))) * 0 =
      ENNReal.ofReal (Real.exp (-(t : ℝ))) * h x
    rw [mul_zero, add_zero]
  refine lintegral_congr fun x ↦ ?_
  rw [hinner g x, hinner f x]
  ring

private lemma integral_exp_neg_mul_Ioi_zero {c : ℝ} (hc : 0 < c) :
    ∫ t in Set.Ioi (0 : ℝ), Real.exp (-c * t) = c⁻¹ := by
  let F : ℝ → ℝ := fun t ↦ -(c⁻¹ * Real.exp (-c * t))
  have hderiv : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivAt F (Real.exp (-c * t)) t := fun t _ ↦ by
    have hmul : HasDerivAt (fun s : ℝ ↦ -c * s) (-c) t := by
      simpa using (hasDerivAt_id t).const_mul (-c)
    have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-c * s)) (Real.exp (-c * t) * (-c)) t :=
      (Real.hasDerivAt_exp _).comp t hmul
    convert (hexp.const_mul c⁻¹).neg using 1
    field_simp [hc.ne']
  have htend : Tendsto F atTop (𝓝 (0 : ℝ)) := by
    have hmul : Tendsto (fun t : ℝ ↦ -c * t) atTop atBot :=
      Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hc) tendsto_id
    have hexp : Tendsto (fun t : ℝ ↦ Real.exp (-c * t)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp hmul
    simpa [F] using (tendsto_const_nhds.mul hexp).neg
  have hint : IntegrableOn (fun t : ℝ ↦ Real.exp (-c * t)) (Set.Ioi (0 : ℝ)) :=
    integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hc) 0
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint htend]
  simp [F]

private lemma resolvent_ae_eq_twoPointKill :
    ∀ {α : ℝ} (hα : 0 < α) (f : C_c(Fin 2, ℝ)) (hf2 : MemLp (f : Fin 2 → ℝ) 2 Measure.count),
      (fun x : Fin 2 ↦ ∫ t in Set.Ioi (0 : ℝ), Real.exp (-α * t) *
          ∫ y : OnePoint (Fin 2), Option.elim y 0 (f : Fin 2 → ℝ)
            ∂killTransition t.toNNReal (OnePoint.some x)) =ᵐ[Measure.count]
        ((twoPointKillDirichletForm.resolvent hα (hf2.toLp (f : Fin 2 → ℝ)) :
            twoPointKillDirichletForm.domain) : Fin 2 → ℝ) := by
  intro α hα f hf2
  have h1a : 0 < 1 + α := by positivity
  have hrhs : ((twoPointKillDirichletForm.resolvent hα (hf2.toLp (f : Fin 2 → ℝ)) :
      twoPointKillDirichletForm.domain) : Fin 2 → ℝ) =ᵐ[Measure.count]
      fun x : Fin 2 ↦ (1 + α)⁻¹ * f x := by
    rw [twoPointKillDirichletForm_resolvent_eq hα (hf2.toLp (f : Fin 2 → ℝ))]
    filter_upwards [Lp.coeFn_smul (1 + α)⁻¹ (hf2.toLp (f : Fin 2 → ℝ)), hf2.coeFn_toLp]
      with x hsm hfx
    rw [hsm, Pi.smul_apply, smul_eq_mul, hfx]
  refine EventuallyEq.trans ?_ hrhs.symm
  refine ae_of_all _ fun x ↦ ?_
  have hcongr : ∫ t in Set.Ioi (0 : ℝ), Real.exp (-α * t) *
        ∫ y : OnePoint (Fin 2), Option.elim y 0 (f : Fin 2 → ℝ)
          ∂killTransition t.toNNReal (OnePoint.some x) =
      ∫ t in Set.Ioi (0 : ℝ), Real.exp (-(1 + α) * t) * f x := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
    have hsm : StronglyMeasurable (fun y : OnePoint (Fin 2) ↦ Option.elim y 0 (f : Fin 2 → ℝ)) :=
      (measurable_onePoint_fin2 _).stronglyMeasurable
    have hdir1 : Integrable (fun y : OnePoint (Fin 2) ↦ Option.elim y 0 (f : Fin 2 → ℝ))
        (ENNReal.ofReal (Real.exp (-(t.toNNReal : ℝ))) •
          @Measure.dirac (OnePoint (Fin 2)) instMΔFin2 (OnePoint.some x)) :=
      (integrable_dirac (a := OnePoint.some x) eNorm_lt_top).smul_measure ENNReal.ofReal_ne_top
    have hdir2 : Integrable (fun y : OnePoint (Fin 2) ↦ Option.elim y 0 (f : Fin 2 → ℝ))
        (ENNReal.ofReal (1 - Real.exp (-(t.toNNReal : ℝ))) •
          @Measure.dirac (OnePoint (Fin 2)) instMΔFin2 OnePoint.infty) :=
      (integrable_dirac (a := OnePoint.infty) eNorm_lt_top).smul_measure ENNReal.ofReal_ne_top
    rw [killTransition_some, integral_add_measure hdir1 hdir2, integral_smul_measure,
      integral_smul_measure, integral_dirac' _ (OnePoint.some x) hsm,
      integral_dirac' _ OnePoint.infty hsm]
    change Real.exp (-α * t) * ((ENNReal.ofReal (Real.exp (-(t.toNNReal : ℝ)))).toReal • f x +
        (ENNReal.ofReal (1 - Real.exp (-(t.toNNReal : ℝ)))).toReal • 0) =
      Real.exp (-(1 + α) * t) * f x
    rw [smul_zero, add_zero, ENNReal.toReal_ofReal (Real.exp_nonneg _),
      Real.coe_toNNReal t (le_of_lt ht), smul_eq_mul, ← mul_assoc, ← Real.exp_add]
    congr 2; ring
  calc ∫ t in Set.Ioi (0 : ℝ), Real.exp (-α * t) *
          ∫ y : OnePoint (Fin 2), Option.elim y 0 (f : Fin 2 → ℝ)
            ∂killTransition t.toNNReal (OnePoint.some x)
      = ∫ t in Set.Ioi (0 : ℝ), Real.exp (-(1 + α) * t) * f x := hcongr
    _ = (∫ t in Set.Ioi (0 : ℝ), Real.exp (-(1 + α) * t)) * f x := integral_mul_const _ _
    _ = (1 + α)⁻¹ * f x := by rw [integral_exp_neg_mul_Ioi_zero h1a]

/-- Explicit non-degenerate pure-killing exponential `ProbabilityTheory.AssociatedHuntProcess` on
`(Fin 2, Measure.count)` for `PaperLib.ProbabilityTheory.twoPointKillDirichletForm`, with killing
rate `1` and absorbing cemetery `OnePoint.infty`. -/
noncomputable def twoPointKillHuntProcess :
    AssociatedHuntProcess (mΔ := instMΔFin2) twoPointKillDirichletForm
      (inferInstance : MeasurableSpace (OnePoint (Fin 2) × ℝ)) where
  measurable_eq_borel := rfl
  filt := killFilt
  rightCont_filt := rightCont_killFilt
  prob := killProb
  prob_isProb := killProb_isProb
  prob_measurable := fun _ _ ↦ measurable_onePoint_fin2 _
  path := killPath
  adapted := stronglyAdapted_killPath
  isCadlag := isCadlag_killPath
  start_ae := start_ae_killPath
  cemetery_absorbed := cemetery_absorbed_killPath
  transition := killTransition
  transition_isMarkovKernel := isMarkovKernel_killTransition
  transition_none := killTransition_infty
  law_eq_transition := law_eq_transition_killPath
  chapman_kolmogorov := killTransition_comp
  markov_property := markov_property_killPath
  strong_markov := strong_markov_killPath
  quasi_left_continuous := quasi_left_continuous_killPath
  symmetric := symmetric_killTransition
  resolvent_ae_eq := resolvent_ae_eq_twoPointKill

/-- Cemetery absorption of `PaperLib.ProbabilityTheory.twoPointKillHuntProcess` at
`OnePoint.infty`. -/
@[simp, grind =]
theorem twoPointKillHuntProcess_transition_infty (t : ℝ≥0) :
    twoPointKillHuntProcess.transition t OnePoint.infty =
      @Measure.dirac (OnePoint (Fin 2)) (borel (OnePoint (Fin 2))) OnePoint.infty := by
  rw [twoPointKillHuntProcess]
  exact killTransition_infty t

/-- Explicit exponential-killing transition formula for
`PaperLib.ProbabilityTheory.twoPointKillHuntProcess` at interior points `OnePoint.some a`. -/
@[simp, grind =]
theorem twoPointKillHuntProcess_transition_some (t : ℝ≥0) (a : Fin 2) :
    twoPointKillHuntProcess.transition t (OnePoint.some a) =
      ENNReal.ofReal (Real.exp (-(t : ℝ))) •
          @Measure.dirac (OnePoint (Fin 2)) (borel (OnePoint (Fin 2))) (OnePoint.some a) +
        ENNReal.ofReal (1 - Real.exp (-(t : ℝ))) •
          @Measure.dirac (OnePoint (Fin 2)) (borel (OnePoint (Fin 2))) OnePoint.infty := by
  rw [twoPointKillHuntProcess]
  exact killTransition_some t a

/-- Non-degenerate two-point witness for the one-point Markov kernel extension and Dirichlet–Hunt
Laplace resolvent bridges:
1. extending the sub-probability kernel `κ(x, ·) = (1 / 2) • δ_x` on `Fin 2` yields a Markov kernel
   on `OnePoint (Fin 2)` assigning cemetery mass `1 / 2` to `{OnePoint.infty}`;
2. the pure-killing `PaperLib.ProbabilityTheory.twoPointKillHuntProcess` assigns strictly positive
   cemetery mass `1 - exp(-1)` at `t = 1`; and
3. its Laplace resolvent pairing against the unit function `f₀ ≡ 1` at `α = 1` equals `1 > 0`
   via `PaperLib.ProbabilityTheory.AssociatedHuntProcess.integral_resolvent_symm`. -/
private theorem twoPointHuntProcess_resolvent_bridge_witness :
    let _ : MeasurableSpace (Fin 2) := ⊤
    let κ : Kernel (Fin 2) (Fin 2) :=
      Kernel.mk (fun x : Fin 2 ↦ (1 / 2 : ℝ≥0∞) • Measure.dirac x) (measurable_from_top)
    let hκ : ∀ x : Fin 2, IsSubProbabilityMeasure (κ x) := fun x ↦
      isSubProbabilityMeasure_iff.mpr (by simp [κ])
    let f₀ : C_c(Fin 2, ℝ) := ⟨ContinuousMap.const (Fin 2) 1, HasCompactSupport.of_compactSpace _⟩
    (∀ x : Fin 2, onePointMarkovKernel κ hκ (OnePoint.some x) {OnePoint.infty} = 1 / 2) ∧
      (0 < twoPointKillHuntProcess.transition 1 (OnePoint.some (0 : Fin 2)) {OnePoint.infty}) ∧
      (∫ x : Fin 2, f₀ x * (∫ t in Set.Ioi (0 : ℝ), Real.exp (-1 * t) *
          ∫ y : OnePoint (Fin 2), extendCompactSupport f₀ y
            ∂twoPointKillHuntProcess.transition t.toNNReal (OnePoint.some x))
          ∂Measure.count = 1) := by
  let _ : MeasurableSpace (Fin 2) := ⊤
  let κ : Kernel (Fin 2) (Fin 2) :=
    Kernel.mk (fun x : Fin 2 ↦ (1 / 2 : ℝ≥0∞) • Measure.dirac x) (measurable_from_top)
  have hκ : ∀ x : Fin 2, IsSubProbabilityMeasure (κ x) := fun x ↦
    isSubProbabilityMeasure_iff.mpr (by simp [κ])
  let f₀ : C_c(Fin 2, ℝ) := ⟨ContinuousMap.const (Fin 2) 1, HasCompactSupport.of_compactSpace _⟩
  refine ⟨fun x ↦ ?_, ?_, ?_⟩
  · have hinf : MeasurableSet[borel (OnePoint (Fin 2))]
        ({OnePoint.infty} : Set (OnePoint (Fin 2))) :=
      measurableSet_onePoint_fin2 _
    rw [onePointMarkovKernel_some]
    change (@Measure.map (Fin 2) (OnePoint (Fin 2)) _ (borel (OnePoint (Fin 2)))
        OnePoint.some (κ x) +
        (1 - κ x Set.univ) •
          @Measure.dirac (OnePoint (Fin 2)) (borel (OnePoint (Fin 2))) OnePoint.infty)
        {OnePoint.infty} = 1 / 2
    rw [add_apply, Measure.map_apply OnePoint.continuous_coe.measurable hinf,
      Set.preimage_singleton_eq_empty.mpr (fun ⟨a, ha⟩ ↦ OnePoint.coe_ne_infty a ha),
      measure_empty, zero_add, smul_apply, smul_eq_mul, Measure.dirac_apply' _ hinf,
      Set.indicator_of_mem (Set.mem_singleton _), Pi.one_apply, mul_one]
    simp only [κ, Kernel.coe_mk, smul_apply, smul_eq_mul, measure_univ, mul_one]
    rw [ENNReal.sub_eq_of_eq_add (by norm_num)]
    simpa [one_div] using ENNReal.inv_two_add_inv_two.symm
  · rw [twoPointKillHuntProcess_transition_some]
    have hinf : MeasurableSet[borel (OnePoint (Fin 2))]
        ({OnePoint.infty} : Set (OnePoint (Fin 2))) :=
      measurableSet_onePoint_fin2 _
    rw [add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul, Measure.dirac_apply' _ hinf,
      Measure.dirac_apply' _ hinf, Set.indicator_of_notMem (OnePoint.coe_ne_infty _),
      Set.indicator_of_mem (Set.mem_singleton _), Pi.one_apply, mul_zero, zero_add, mul_one,
      ENNReal.ofReal_pos]
    simp
  · have hf2 : MemLp (f₀ : Fin 2 → ℝ) 2 Measure.count := memLp_count_fin2 _
    have hres_ae : (fun x : Fin 2 ↦ ∫ t in Set.Ioi (0 : ℝ), Real.exp (-1 * t) *
          ∫ y : OnePoint (Fin 2), extendCompactSupport f₀ y
            ∂twoPointKillHuntProcess.transition t.toNNReal (OnePoint.some x)) =ᵐ[Measure.count]
        fun _ : Fin 2 ↦ (1 / 2 : ℝ) := by
      have hae_opt := twoPointKillHuntProcess.resolvent_ae_eq zero_lt_one f₀ hf2
      have hae : (fun x : Fin 2 ↦ ∫ t in Set.Ioi (0 : ℝ), Real.exp (-1 * t) *
            ∫ y : OnePoint (Fin 2), extendCompactSupport f₀ y
              ∂twoPointKillHuntProcess.transition t.toNNReal (OnePoint.some x)) =ᵐ[Measure.count]
          ((twoPointKillDirichletForm.resolvent zero_lt_one (hf2.toLp (f₀ : Fin 2 → ℝ)) :
              twoPointKillDirichletForm.domain) : Fin 2 → ℝ) := by
        filter_upwards [hae_opt] with x hx
        have hcongr : (∫ t in Set.Ioi (0 : ℝ), Real.exp (-1 * t) *
              ∫ y : OnePoint (Fin 2), extendCompactSupport f₀ y
                ∂twoPointKillHuntProcess.transition t.toNNReal (OnePoint.some x)) =
            (∫ t in Set.Ioi (0 : ℝ), Real.exp (-1 * t) *
              ∫ y : OnePoint (Fin 2), Option.elim y 0 (f₀ : Fin 2 → ℝ)
                ∂twoPointKillHuntProcess.transition t.toNNReal (OnePoint.some x)) :=
          setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ congrArg (Real.exp (-1 * t) * ·)
            (integral_congr_ae (ae_of_all _ fun y ↦ extendCompactSupport_eq_option_elim f₀ y))
        rw [hcongr, hx]
      have hr : ((twoPointKillDirichletForm.resolvent zero_lt_one (hf2.toLp (f₀ : Fin 2 → ℝ)) :
          twoPointKillDirichletForm.domain) : Fin 2 → ℝ) =ᵐ[Measure.count]
          fun _ : Fin 2 ↦ (1 / 2 : ℝ) := by
        rw [twoPointKillDirichletForm_resolvent_eq zero_lt_one (hf2.toLp (f₀ : Fin 2 → ℝ))]
        filter_upwards [Lp.coeFn_smul ((1 + (1 : ℝ))⁻¹) (hf2.toLp (f₀ : Fin 2 → ℝ)),
          hf2.coeFn_toLp] with x hsm hfx
        rw [hsm, Pi.smul_apply, smul_eq_mul, hfx]
        have : f₀ x = 1 := rfl
        rw [this]; norm_num
      exact hae.trans hr
    have hint_eq : ∫ x : Fin 2, (∫ t in Set.Ioi (0 : ℝ), Real.exp (-1 * t) *
          ∫ y : OnePoint (Fin 2), extendCompactSupport f₀ y
            ∂twoPointKillHuntProcess.transition t.toNNReal (OnePoint.some x)) * f₀ x
          ∂Measure.count =
        ∫ x : Fin 2, (1 / 2 : ℝ) ∂Measure.count := by
      refine integral_congr_ae ?_
      filter_upwards [hres_ae] with x hx
      have hfx : f₀ x = 1 := rfl
      rw [hfx, mul_one]
      exact hx
    have hconst : ∫ x : Fin 2, (1 / 2 : ℝ) ∂Measure.count = 1 := by
      rw [integral_const, smul_eq_mul, Measure.real_def, Measure.count_univ]
      norm_num
    rw [PaperLib.ProbabilityTheory.AssociatedHuntProcess.integral_resolvent_symm
      twoPointKillHuntProcess zero_lt_one f₀ f₀ hf2 hf2, hint_eq, hconst]

end TwoPointKillWitness

end PaperLib.ProbabilityTheory
