/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.DirichletForm.Form
public import PaperLib.Analysis.DirichletForm.FormExtension
public import PaperLib.Analysis.DirichletForm.OrderIdeal
public import PaperLib.Analysis.DirichletForm.Semigroup
public import Mathlib.Topology.ContinuousMap.CompactlySupported

import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.OuterMeasure.Basic

/-!
# Regular Dirichlet Forms, Outer Capacity, Continuity, and Measure Domination

Lattice closure and strong submodularity of the squared form norm on a Beurling--Deny Dirichlet
form domain, canonical embedding of compactly supported continuous functions `C_c(X, ℝ)` into
`Lp ℝ 2 m`, regular Dirichlet forms, open-set capacity `openCap`, outer capacity `cap`, strong
subadditivity, countable subadditivity, upward continuity along monotone sequences of open sets,
downward continuity along antitone sequences of compact sets, and measure domination
`m A ≤ cap Q A`.

## Main declarations

* `Analysis.DirichletForm.form_abs_le`,
  `Analysis.DirichletForm.sup_mem_domain`, `Analysis.DirichletForm.inf_mem_domain`,
  `Analysis.DirichletForm.formNormSq_sup_add_inf_le`: lattice closure and strong submodularity
  of the squared form norm on `Q.domain`.
* `Analysis.DirichletForm.toLpOfCc`, `Analysis.DirichletForm.ccSubmodule`,
  `Analysis.IsRegularDirichletForm`, `Analysis.isRegularDirichletForm_iff_forall_lt`:
  embedding of `C_c(X, ℝ)` into `Lp ℝ 2 m` and regular Dirichlet forms.
* `Analysis.DirichletForm.openCap`, `Analysis.DirichletForm.cap`,
  `Analysis.DirichletForm.cap_eq_openCap`, `Analysis.DirichletForm.cap_mono`,
  `Analysis.DirichletForm.openCap_union_add_inter_le`, `Analysis.DirichletForm.openCap_iUnion_le`,
  `Analysis.DirichletForm.cap_iUnion_le`, `Analysis.DirichletForm.cap_iUnion_eq_iSup_of_isOpen`,
  `Analysis.DirichletForm.cap_iInter_eq_iInf_of_isCompact`, `Analysis.DirichletForm.measure_le_cap`:
  open capacity, outer capacity, strong subadditivity, continuity along monotone open and
  compact sequences, and measure domination.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped CompactlySupported ENNReal InnerProductSpace ZeroAtInfty

namespace Analysis

/-! ### Section 1: Lattice Closure and Submodularity on `DirichletForm` -/

section LatticeContraction

variable {X : Type*} [MeasurableSpace X] {m : Measure X}

private lemma lp_norm_sq_eq_integral (w : Lp ℝ 2 m) : ‖w‖ ^ 2 = ∫ x, (w x) ^ 2 ∂m := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  simp only [RCLike.inner_apply, starRingEnd_apply, star_trivial, sq]

private lemma cauchySeq_of_monotone_bddAbove {u : ℕ → ℝ} (hmono : Monotone u)
    {M : ℝ} (hbdd : ∀ n : ℕ, u n ≤ M) : CauchySeq u := by
  have htend : Tendsto u atTop (𝓝 (⨆ n, u n)) :=
    tendsto_atTop_ciSup hmono ⟨M, Set.forall_mem_range.mpr hbdd⟩
  rw [Metric.cauchySeq_iff]
  intro ε hε
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
    ((tendsto_order.mp htend).1 ((⨆ n, u n) - ε / 2) (by linarith))
  refine ⟨N, fun a ha b hb ↦ ?_⟩
  wlog hab : a ≤ b generalizing a b
  · rw [dist_comm]; exact this b hb a ha (le_of_not_ge hab)
  have hNa : u N ≤ u a := hmono ha
  have hab' : u a ≤ u b := hmono hab
  have hb_sup : u b ≤ ⨆ n, u n :=
    le_ciSup ⟨M, Set.forall_mem_range.mpr hbdd⟩ b
  have hN_gt := hN N le_rfl
  rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hab')]
  linarith

namespace DirichletForm

/-- Energy contraction under absolute value:
`Q.form ⟨|(u : Lp ℝ 2 m)|, Q.abs_mem_domain u⟩ ⟨|(u : Lp ℝ 2 m)|, Q.abs_mem_domain u⟩` is at most
`Q.form u u`. -/
theorem form_abs_le (Q : DirichletForm m) (u : Q.domain) :
    Q.form ⟨|(u : Lp ℝ 2 m)|, Q.abs_mem_domain u⟩ ⟨|(u : Lp ℝ 2 m)|, Q.abs_mem_domain u⟩ ≤
      Q.form u u :=
  Q.abs_form_le u

private lemma lp_sup_eq_half_add_abs (f g : Lp ℝ 2 m) :
    f ⊔ g = (1 / 2 : ℝ) • (f + g + |f - g|) := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_sup f g, Lp.coeFn_smul (1 / 2 : ℝ) (f + g + |f - g|),
    Lp.coeFn_add (f + g) |f - g|, Lp.coeFn_add f g, Lp.coeFn_abs (f - g), Lp.coeFn_sub f g]
    with x hsup hsm hadd1 hadd2 habs hsub
  rw [hsup, Pi.sup_apply, hsm, Pi.smul_apply, smul_eq_mul, hadd1, Pi.add_apply, hadd2,
    Pi.add_apply, habs, hsub, Pi.sub_apply]
  rcases le_total (f x) (g x) with h | h
  · rw [max_eq_right h, abs_of_nonpos (sub_nonpos.mpr h)]; ring
  · rw [max_eq_left h, abs_of_nonneg (sub_nonneg.mpr h)]; ring

private lemma lp_inf_eq_half_sub_abs (f g : Lp ℝ 2 m) :
    f ⊓ g = (1 / 2 : ℝ) • (f + g - |f - g|) := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_inf f g, Lp.coeFn_smul (1 / 2 : ℝ) (f + g - |f - g|),
    Lp.coeFn_sub (f + g) |f - g|, Lp.coeFn_add f g, Lp.coeFn_abs (f - g), Lp.coeFn_sub f g]
    with x hinf hsm hsub1 hadd2 habs hsub
  rw [hinf, Pi.inf_apply, hsm, Pi.smul_apply, smul_eq_mul, hsub1, Pi.sub_apply, hadd2,
    Pi.add_apply, habs, hsub, Pi.sub_apply]
  rcases le_total (f x) (g x) with h | h
  · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]; ring
  · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]; ring

/-- Pointwise supremum `(u : Lp ℝ 2 m) ⊔ (v : Lp ℝ 2 m)` belongs to `Q.domain`. -/
theorem sup_mem_domain (Q : DirichletForm m) (u v : Q.domain) :
    (u : Lp ℝ 2 m) ⊔ (v : Lp ℝ 2 m) ∈ Q.domain := by
  rw [lp_sup_eq_half_add_abs]
  exact Q.domain.smul_mem _
    (Q.domain.add_mem (Q.domain.add_mem u.2 v.2) (Q.abs_mem_domain (u - v)))

/-- Pointwise infimum `(u : Lp ℝ 2 m) ⊓ (v : Lp ℝ 2 m)` belongs to `Q.domain`. -/
theorem inf_mem_domain (Q : DirichletForm m) (u v : Q.domain) :
    (u : Lp ℝ 2 m) ⊓ (v : Lp ℝ 2 m) ∈ Q.domain := by
  rw [lp_inf_eq_half_sub_abs]
  exact Q.domain.smul_mem _
    (Q.domain.sub_mem (Q.domain.add_mem u.2 v.2) (Q.abs_mem_domain (u - v)))

/-- Strong submodularity of `Q.formNormSq`:
`Q.formNormSq ⟨u ⊔ v, _⟩ + Q.formNormSq ⟨u ⊓ v, _⟩ ≤ Q.formNormSq u + Q.formNormSq v`. -/
theorem formNormSq_sup_add_inf_le (Q : DirichletForm m) (u v : Q.domain) :
    Q.formNormSq ⟨(u : Lp ℝ 2 m) ⊔ (v : Lp ℝ 2 m), Q.sup_mem_domain u v⟩ +
        Q.formNormSq ⟨(u : Lp ℝ 2 m) ⊓ (v : Lp ℝ 2 m), Q.inf_mem_domain u v⟩ ≤
      Q.formNormSq u + Q.formNormSq v := by
  let usup : Q.domain := ⟨(u : Lp ℝ 2 m) ⊔ (v : Lp ℝ 2 m), Q.sup_mem_domain u v⟩
  let uinf : Q.domain := ⟨(u : Lp ℝ 2 m) ⊓ (v : Lp ℝ 2 m), Q.inf_mem_domain u v⟩
  let uabs : Q.domain := ⟨|((u - v : Q.domain) : Lp ℝ 2 m)|, Q.abs_mem_domain (u - v)⟩
  have hsup_eq : usup = (1 / 2 : ℝ) • ((u + v) + uabs) :=
    Subtype.ext (lp_sup_eq_half_add_abs u.1 v.1)
  have hinf_eq : uinf = (1 / 2 : ℝ) • ((u + v) - uabs) :=
    Subtype.ext (lp_inf_eq_half_sub_abs u.1 v.1)
  have hform_le : Q.form usup usup + Q.form uinf uinf ≤ Q.form u u + Q.form v v := by
    rw [hsup_eq, hinf_eq]
    simp only [map_smul, map_add, map_sub, LinearMap.smul_apply, LinearMap.add_apply,
      LinearMap.sub_apply, smul_eq_mul, Q.symm v u]
    have habs_le := Q.form_abs_le (u - v)
    simp only [map_sub, LinearMap.sub_apply, Q.symm v u] at habs_le
    linarith
  have hlp_eq : ‖(usup : Lp ℝ 2 m)‖ ^ 2 + ‖(uinf : Lp ℝ 2 m)‖ ^ 2 =
      ‖(u : Lp ℝ 2 m)‖ ^ 2 + ‖(v : Lp ℝ 2 m)‖ ^ 2 := by
    rw [lp_norm_sq_eq_integral, lp_norm_sq_eq_integral, lp_norm_sq_eq_integral,
      lp_norm_sq_eq_integral,
      ← integral_add (Lp.memLp _).integrable_sq (Lp.memLp _).integrable_sq,
      ← integral_add (Lp.memLp _).integrable_sq (Lp.memLp _).integrable_sq]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sup u.1 v.1, Lp.coeFn_inf u.1 v.1] with x hs hi
    change (usup.1 x) ^ 2 + (uinf.1 x) ^ 2 = (u.1 x) ^ 2 + (v.1 x) ^ 2
    dsimp only [usup, uinf]
    rw [hs, hi, Pi.sup_apply, Pi.inf_apply]
    rcases le_total (u.1 x) (v.1 x) with h | h
    · rw [max_eq_right h, min_eq_left h]; ring
    · rw [max_eq_left h, min_eq_right h]
  simp only [ClosedMarkovForm.formNormSq_def]
  linarith

end DirichletForm

end LatticeContraction

/-! ### Section 2: Regular Dirichlet Forms and `C_c(X, ℝ)` Embedding -/

section RegularDirichletForm

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]

/-- Canonical embedding of a compactly supported continuous real function into `Lp ℝ 2 m`. -/
@[expose] def DirichletForm.toLpOfCc (m : Measure X) [IsFiniteMeasureOnCompacts m]
    (f : C_c(X, ℝ)) : Lp ℝ 2 m :=
  (f.continuous.memLp_of_hasCompactSupport f.hasCompactSupport).toLp f

lemma DirichletForm.toLpOfCc_def (m : Measure X) [IsFiniteMeasureOnCompacts m] (f : C_c(X, ℝ)) :
    DirichletForm.toLpOfCc m f =
      (f.continuous.memLp_of_hasCompactSupport f.hasCompactSupport).toLp f := rfl

lemma DirichletForm.toLpOfCc_coeFn (m : Measure X) [IsFiniteMeasureOnCompacts m] (f : C_c(X, ℝ)) :
    (DirichletForm.toLpOfCc m f : X → ℝ) =ᵐ[m] f :=
  (f.continuous.memLp_of_hasCompactSupport f.hasCompactSupport).coeFn_toLp

@[simp, grind =]
lemma DirichletForm.toLpOfCc_zero (m : Measure X) [IsFiniteMeasureOnCompacts m] :
    DirichletForm.toLpOfCc m 0 = 0 := by
  apply Lp.ext
  filter_upwards [DirichletForm.toLpOfCc_coeFn m 0, Lp.coeFn_zero ℝ 2 m] with x h1 h2
  rw [h1, h2]; rfl

@[simp, grind =]
lemma DirichletForm.toLpOfCc_add (m : Measure X) [IsFiniteMeasureOnCompacts m]
    (f g : C_c(X, ℝ)) :
    DirichletForm.toLpOfCc m (f + g) = DirichletForm.toLpOfCc m f + DirichletForm.toLpOfCc m g := by
  apply Lp.ext
  filter_upwards [DirichletForm.toLpOfCc_coeFn m (f + g), DirichletForm.toLpOfCc_coeFn m f,
    DirichletForm.toLpOfCc_coeFn m g,
    Lp.coeFn_add (DirichletForm.toLpOfCc m f) (DirichletForm.toLpOfCc m g)] with x hfg hf hg hadd
  rw [hfg, hadd, Pi.add_apply, hf, hg]; rfl

@[simp, grind =]
lemma DirichletForm.toLpOfCc_sub (m : Measure X) [IsFiniteMeasureOnCompacts m]
    (f g : C_c(X, ℝ)) :
    DirichletForm.toLpOfCc m (f - g) = DirichletForm.toLpOfCc m f - DirichletForm.toLpOfCc m g := by
  apply Lp.ext
  filter_upwards [DirichletForm.toLpOfCc_coeFn m (f - g), DirichletForm.toLpOfCc_coeFn m f,
    DirichletForm.toLpOfCc_coeFn m g,
    Lp.coeFn_sub (DirichletForm.toLpOfCc m f) (DirichletForm.toLpOfCc m g)] with x hfg hf hg hsub
  rw [hfg, hsub, Pi.sub_apply, hf, hg]; rfl

@[simp, grind =]
lemma DirichletForm.toLpOfCc_neg (m : Measure X) [IsFiniteMeasureOnCompacts m] (f : C_c(X, ℝ)) :
    DirichletForm.toLpOfCc m (-f) = -DirichletForm.toLpOfCc m f := by
  apply Lp.ext
  filter_upwards [DirichletForm.toLpOfCc_coeFn m (-f), DirichletForm.toLpOfCc_coeFn m f,
    Lp.coeFn_neg (DirichletForm.toLpOfCc m f)] with x hnf hf hneg
  rw [hnf, hneg, Pi.neg_apply, hf]; rfl

@[simp, grind =]
lemma DirichletForm.toLpOfCc_smul (m : Measure X) [IsFiniteMeasureOnCompacts m]
    (c : ℝ) (f : C_c(X, ℝ)) :
    DirichletForm.toLpOfCc m (c • f) = c • DirichletForm.toLpOfCc m f := by
  apply Lp.ext
  filter_upwards [DirichletForm.toLpOfCc_coeFn m (c • f), DirichletForm.toLpOfCc_coeFn m f,
    Lp.coeFn_smul c (DirichletForm.toLpOfCc m f)] with x hcf hf hsm
  rw [hcf, hsm, Pi.smul_apply, hf]; rfl

lemma DirichletForm.toLpOfCc_sup (m : Measure X) [IsFiniteMeasureOnCompacts m]
    (f g : C_c(X, ℝ)) :
    DirichletForm.toLpOfCc m (f ⊔ g) = DirichletForm.toLpOfCc m f ⊔ DirichletForm.toLpOfCc m g := by
  apply Lp.ext
  filter_upwards [DirichletForm.toLpOfCc_coeFn m (f ⊔ g), DirichletForm.toLpOfCc_coeFn m f,
    DirichletForm.toLpOfCc_coeFn m g,
    Lp.coeFn_sup (DirichletForm.toLpOfCc m f) (DirichletForm.toLpOfCc m g)] with x hfg hf hg hsup
  rw [hfg, hsup, Pi.sup_apply, hf, hg]; rfl

lemma DirichletForm.toLpOfCc_mono {m : Measure X} [IsFiniteMeasureOnCompacts m]
    {f g : C_c(X, ℝ)} (hfg : f ≤ g) :
    DirichletForm.toLpOfCc m f ≤ DirichletForm.toLpOfCc m g := by
  rw [← Lp.coeFn_le]
  filter_upwards [DirichletForm.toLpOfCc_coeFn m f, DirichletForm.toLpOfCc_coeFn m g] with x hf hg
  rw [hf, hg]; exact hfg x

/-- The submodule `D(Q) ∩ C_c(X, ℝ)` of compactly supported continuous functions belonging to
`Q.domain`. -/
@[expose] def DirichletForm.ccSubmodule {m : Measure X} [IsFiniteMeasureOnCompacts m]
    (Q : DirichletForm m) : Submodule ℝ C_c(X, ℝ) where
  carrier := {f : C_c(X, ℝ) | DirichletForm.toLpOfCc m f ∈ Q.domain}
  zero_mem' := by simp
  add_mem' hf hg := by simpa using Q.domain.add_mem hf hg
  smul_mem' c f hf := by simpa using Q.domain.smul_mem c hf

@[simp, grind =]
lemma DirichletForm.mem_ccSubmodule_iff {m : Measure X} [IsFiniteMeasureOnCompacts m]
    {Q : DirichletForm m} {f : C_c(X, ℝ)} :
    f ∈ Q.ccSubmodule ↔ DirichletForm.toLpOfCc m f ∈ Q.domain := Iff.rfl

lemma DirichletForm.isSublattice_ccSubmodule {m : Measure X} [IsFiniteMeasureOnCompacts m]
    (Q : DirichletForm m) : CompactlySupportedContinuousMap.IsSublattice Q.ccSubmodule := by
  intro f g hf hg
  rw [DirichletForm.mem_ccSubmodule_iff, DirichletForm.toLpOfCc_sup]
  exact Q.sup_mem_domain ⟨DirichletForm.toLpOfCc m f, hf⟩ ⟨DirichletForm.toLpOfCc m g, hg⟩

/-- A Dirichlet form `Q` on `Lp ℝ 2 m` over a locally compact second-countable Hausdorff space
`X` with a regular Radon measure `m` of full support is **regular** if `D(Q) ∩ C_c(X, ℝ)` is
uniformly dense in `C_c(X, ℝ)` and `Q.formNorm`-dense in `Q.domain`. -/
@[expose, nolint unusedArguments]
def IsRegularDirichletForm [LocallyCompactSpace X] [SecondCountableTopology X] [T2Space X]
    {m : Measure X} [m.IsOpenPosMeasure] [m.Regular] (Q : DirichletForm m) : Prop :=
  CompactlySupportedContinuousMap.IsUniformlyDense Q.ccSubmodule ∧
    Dense {u : Q.FormHilbert | ∃ f : C_c(X, ℝ), DirichletForm.toLpOfCc m f = u.val.1}

lemma isRegularDirichletForm_def [LocallyCompactSpace X] [SecondCountableTopology X] [T2Space X]
    {m : Measure X} [m.IsOpenPosMeasure] [m.Regular] (Q : DirichletForm m) :
    IsRegularDirichletForm Q =
      (CompactlySupportedContinuousMap.IsUniformlyDense Q.ccSubmodule ∧
        Dense {u : Q.FormHilbert | ∃ f : C_c(X, ℝ), DirichletForm.toLpOfCc m f = u.val.1}) := rfl

@[simp, grind =]
lemma isRegularDirichletForm_iff [LocallyCompactSpace X] [SecondCountableTopology X] [T2Space X]
    {m : Measure X} [m.IsOpenPosMeasure] [m.Regular] {Q : DirichletForm m} :
    IsRegularDirichletForm Q ↔
      CompactlySupportedContinuousMap.IsUniformlyDense Q.ccSubmodule ∧
        Dense {u : Q.FormHilbert | ∃ f : C_c(X, ℝ), DirichletForm.toLpOfCc m f = u.val.1} :=
  Iff.rfl

/-- Quantitative `ε`-approximation characterization of `IsRegularDirichletForm Q`. -/
theorem isRegularDirichletForm_iff_forall_lt [LocallyCompactSpace X] [SecondCountableTopology X]
    [T2Space X] {m : Measure X} [m.IsOpenPosMeasure] [m.Regular] {Q : DirichletForm m} :
    IsRegularDirichletForm Q ↔
      (∀ (f : C_c(X, ℝ)) {ε : ℝ}, 0 < ε → ∃ g : C_c(X, ℝ),
        DirichletForm.toLpOfCc m g ∈ Q.domain ∧
          CompactlySupportedContinuousMap.supNorm (g - f) < ε) ∧
      (∀ (u : Q.domain) {ε : ℝ}, 0 < ε → ∃ (g : C_c(X, ℝ))
        (hg : DirichletForm.toLpOfCc m g ∈ Q.domain),
        Q.formNorm (⟨DirichletForm.toLpOfCc m g, hg⟩ - u) < ε) := by
  rw [isRegularDirichletForm_iff, CompactlySupportedContinuousMap.isUniformlyDense_iff]
  refine and_congr Iff.rfl ⟨fun h u ε hε ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨v, ⟨g, hg⟩, hvu⟩ := Metric.mem_closure_iff.mp (h ⟨u⟩) ε hε
    have hg_mem : DirichletForm.toLpOfCc m g ∈ Q.domain := hg ▸ v.val.2
    refine ⟨g, hg_mem, ?_⟩
    rw [dist_comm, dist_eq_norm, ClosedMarkovForm.FormHilbert.norm_eq_formNorm] at hvu
    have hveq : v.val = ⟨DirichletForm.toLpOfCc m g, hg_mem⟩ := Subtype.ext hg.symm
    rwa [← hveq]
  · intro w
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨g, hg, hgu⟩ := h w.val hε
    refine ⟨⟨⟨DirichletForm.toLpOfCc m g, hg⟩⟩, ⟨g, rfl⟩, ?_⟩
    rw [dist_comm, dist_eq_norm, ClosedMarkovForm.FormHilbert.norm_eq_formNorm]
    exact hgu

end RegularDirichletForm

/-! ### Section 3: Open Capacity, Outer Capacity, Continuity, and Measure Domination -/

section CapacityProperties

variable {X : Type*} [MeasurableSpace X] {m : Measure X}

namespace DirichletForm

/-- Open-set `Q`-capacity `Cap(O) = inf { ‖u‖_Q^2 : u ∈ D(Q), u ≥ 1 m-a.e. on O }`. -/
@[expose] def openCap (Q : DirichletForm m) (O : Set X) : ℝ≥0∞ :=
  ⨅ (u : Q.domain) (_ : ∀ᵐ x ∂m.restrict O, 1 ≤ (u : Lp ℝ 2 m) x),
    ENNReal.ofReal (Q.formNormSq u)

lemma openCap_def (Q : DirichletForm m) (O : Set X) :
    openCap Q O =
      ⨅ (u : Q.domain) (_ : ∀ᵐ x ∂m.restrict O, 1 ≤ (u : Lp ℝ 2 m) x),
        ENNReal.ofReal (Q.formNormSq u) := rfl

lemma openCap_empty (Q : DirichletForm m) : openCap Q ∅ = 0 := by
  rw [openCap_def]
  refine le_antisymm ?_ bot_le
  refine iInf_le_of_le 0 (iInf_le_of_le (by simp) ?_)
  simp [ClosedMarkovForm.formNormSq_def]

lemma openCap_mono (Q : DirichletForm m) {O₁ O₂ : Set X} (h : O₁ ⊆ O₂) :
    openCap Q O₁ ≤ openCap Q O₂ := by
  refine le_iInf fun u ↦ le_iInf fun hu ↦ ?_
  exact iInf_le_of_le u (iInf_le_of_le (ae_mono (Measure.restrict_mono h le_rfl) hu) le_rfl)

private lemma openCap_le_of_ae {Q : DirichletForm m} {O : Set X} {u : Q.domain}
    (hu : ∀ᵐ x ∂m.restrict O, 1 ≤ (u : Lp ℝ 2 m) x) :
    openCap Q O ≤ ENNReal.ofReal (Q.formNormSq u) :=
  iInf_le_of_le u (iInf_le_of_le hu le_rfl)

/-- Strong subadditivity of `openCap`:
`openCap Q (O₁ ∪ O₂) + openCap Q (O₁ ∩ O₂) ≤ openCap Q O₁ + openCap Q O₂`. -/
theorem openCap_union_add_inter_le (Q : DirichletForm m) (O₁ O₂ : Set X) :
    openCap Q (O₁ ∪ O₂) + openCap Q (O₁ ∩ O₂) ≤ openCap Q O₁ + openCap Q O₂ := by
  have hpair : ∀ u₁ : Q.domain, (∀ᵐ x ∂m.restrict O₁, 1 ≤ (u₁ : Lp ℝ 2 m) x) →
      ∀ u₂ : Q.domain, (∀ᵐ x ∂m.restrict O₂, 1 ≤ (u₂ : Lp ℝ 2 m) x) →
      openCap Q (O₁ ∪ O₂) + openCap Q (O₁ ∩ O₂) ≤
        ENNReal.ofReal (Q.formNormSq u₁) + ENNReal.ofReal (Q.formNormSq u₂) := by
    intro u₁ hu₁ u₂ hu₂
    let usup : Q.domain := ⟨(u₁ : Lp ℝ 2 m) ⊔ (u₂ : Lp ℝ 2 m), Q.sup_mem_domain u₁ u₂⟩
    let uinf : Q.domain := ⟨(u₁ : Lp ℝ 2 m) ⊓ (u₂ : Lp ℝ 2 m), Q.inf_mem_domain u₁ u₂⟩
    have hsup_ae : ∀ᵐ x ∂m.restrict (O₁ ∪ O₂), 1 ≤ (usup : Lp ℝ 2 m) x := by
      refine ae_mono (Measure.restrict_union_le O₁ O₂) (ae_add_measure_iff.mpr ⟨?_, ?_⟩)
      · filter_upwards [hu₁, ae_restrict_of_ae (Lp.coeFn_sup u₁.1 u₂.1)] with x h1 hsp
        change 1 ≤ (u₁.1 ⊔ u₂.1) x
        rw [hsp, Pi.sup_apply]
        exact h1.trans (le_max_left _ _)
      · filter_upwards [hu₂, ae_restrict_of_ae (Lp.coeFn_sup u₁.1 u₂.1)] with x h2 hsp
        change 1 ≤ (u₁.1 ⊔ u₂.1) x
        rw [hsp, Pi.sup_apply]
        exact h2.trans (le_max_right _ _)
    have hinf_ae : ∀ᵐ x ∂m.restrict (O₁ ∩ O₂), 1 ≤ (uinf : Lp ℝ 2 m) x := by
      have h1 : ∀ᵐ x ∂m.restrict (O₁ ∩ O₂), 1 ≤ (u₁ : Lp ℝ 2 m) x :=
        ae_mono (Measure.restrict_mono inter_subset_left le_rfl) hu₁
      have h2 : ∀ᵐ x ∂m.restrict (O₁ ∩ O₂), 1 ≤ (u₂ : Lp ℝ 2 m) x :=
        ae_mono (Measure.restrict_mono inter_subset_right le_rfl) hu₂
      filter_upwards [h1, h2, ae_restrict_of_ae (Lp.coeFn_inf u₁.1 u₂.1)] with x hx1 hx2 hif
      change 1 ≤ (u₁.1 ⊓ u₂.1) x
      rw [hif, Pi.inf_apply]
      exact le_min hx1 hx2
    calc openCap Q (O₁ ∪ O₂) + openCap Q (O₁ ∩ O₂)
        ≤ ENNReal.ofReal (Q.formNormSq usup) + ENNReal.ofReal (Q.formNormSq uinf) :=
          add_le_add (openCap_le_of_ae hsup_ae) (openCap_le_of_ae hinf_ae)
      _ = ENNReal.ofReal (Q.formNormSq usup + Q.formNormSq uinf) :=
          (ENNReal.ofReal_add (Q.formNormSq_nonneg _) (Q.formNormSq_nonneg _)).symm
      _ ≤ ENNReal.ofReal (Q.formNormSq u₁ + Q.formNormSq u₂) :=
          ENNReal.ofReal_le_ofReal (Q.formNormSq_sup_add_inf_le u₁ u₂)
      _ = ENNReal.ofReal (Q.formNormSq u₁) + ENNReal.ofReal (Q.formNormSq u₂) :=
          ENNReal.ofReal_add (Q.formNormSq_nonneg _) (Q.formNormSq_nonneg _)
  have h1 : ∀ u₁ : Q.domain, (∀ᵐ x ∂m.restrict O₁, 1 ≤ (u₁ : Lp ℝ 2 m) x) →
      openCap Q (O₁ ∪ O₂) + openCap Q (O₁ ∩ O₂) ≤
        ENNReal.ofReal (Q.formNormSq u₁) + openCap Q O₂ := by
    intro u₁ hu₁
    by_cases htop₂ : openCap Q O₂ = ⊤
    · simp [htop₂]
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
    have hlt : openCap Q O₂ < openCap Q O₂ + ENNReal.ofReal (ε : ℝ) :=
      ENNReal.lt_add_right htop₂ (by positivity)
    rw [openCap_def] at hlt
    obtain ⟨u₂, hu₂_lt⟩ := iInf_lt_iff.mp hlt
    obtain ⟨hu₂, hu₂_bd⟩ := iInf_lt_iff.mp hu₂_lt
    calc openCap Q (O₁ ∪ O₂) + openCap Q (O₁ ∩ O₂)
        ≤ ENNReal.ofReal (Q.formNormSq u₁) + ENNReal.ofReal (Q.formNormSq u₂) :=
          hpair u₁ hu₁ u₂ hu₂
      _ ≤ ENNReal.ofReal (Q.formNormSq u₁) + (openCap Q O₂ + ENNReal.ofReal (ε : ℝ)) :=
          add_le_add_right hu₂_bd.le _
      _ = ENNReal.ofReal (Q.formNormSq u₁) + openCap Q O₂ + ENNReal.ofReal (ε : ℝ) := by
          ac_rfl
      _ ≤ ENNReal.ofReal (Q.formNormSq u₁) + openCap Q O₂ + (ε : ℝ≥0∞) :=
          add_le_add_right ENNReal.ofReal_coe_nnreal.le _
  by_cases htop₁ : openCap Q O₁ = ⊤
  · simp [htop₁]
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  have hlt : openCap Q O₁ < openCap Q O₁ + ENNReal.ofReal (ε : ℝ) :=
    ENNReal.lt_add_right htop₁ (by positivity)
  rw [openCap_def] at hlt
  obtain ⟨u₁, hu₁_lt⟩ := iInf_lt_iff.mp hlt
  obtain ⟨hu₁, hu₁_bd⟩ := iInf_lt_iff.mp hu₁_lt
  calc openCap Q (O₁ ∪ O₂) + openCap Q (O₁ ∩ O₂)
      ≤ ENNReal.ofReal (Q.formNormSq u₁) + openCap Q O₂ := h1 u₁ hu₁
    _ ≤ (openCap Q O₁ + ENNReal.ofReal (ε : ℝ)) + openCap Q O₂ :=
        add_le_add_left hu₁_bd.le _
    _ = openCap Q O₁ + openCap Q O₂ + ENNReal.ofReal (ε : ℝ) := by ac_rfl
    _ ≤ openCap Q O₁ + openCap Q O₂ + (ε : ℝ≥0∞) :=
        add_le_add_right ENNReal.ofReal_coe_nnreal.le _

private lemma exists_unitCutoff_admissible (Q : DirichletForm m) (O : Set X)
    {u : Q.domain} (hu : ∀ᵐ x ∂m.restrict O, 1 ≤ (u : Lp ℝ 2 m) x) :
    ∃ v : Q.domain, 0 ≤ (v : Lp ℝ 2 m) ∧ (v : Lp ℝ 2 m) ≤ᵐ[m] (1 : X → ℝ) ∧
      (∀ᵐ x ∂m.restrict O, 1 ≤ (v : Lp ℝ 2 m) x) ∧ Q.formNormSq v ≤ Q.formNormSq u := by
  obtain ⟨v, hv_ae, hv_form⟩ := Q.markov u
  refine ⟨v, ?_, ?_, ?_, ?_⟩
  · rw [← Lp.coeFn_nonneg]
    exact hv_ae.mono fun x hx ↦ by rw [Pi.zero_apply, hx]; exact unitCutoff_nonneg _
  · exact hv_ae.mono fun x hx ↦ by rw [Pi.one_apply, hx]; exact unitCutoff_le_one _
  · filter_upwards [hu, ae_restrict_of_ae hv_ae] with x h1 h2
    rw [h2]
    exact (unitCutoff_of_one_le h1).ge
  · have hlp_le : ‖(v : Lp ℝ 2 m)‖ ^ 2 ≤ ‖(u : Lp ℝ 2 m)‖ ^ 2 := by
      rw [lp_norm_sq_eq_integral, lp_norm_sq_eq_integral]
      refine integral_mono_ae (Lp.memLp _).integrable_sq (Lp.memLp _).integrable_sq ?_
      filter_upwards [hv_ae] with x hx
      rw [hx]
      have hab := abs_unitCutoff_sub_le (u.1 x) 0
      rw [unitCutoff_zero, sub_zero, sub_zero] at hab
      nlinarith [sq_abs (unitCutoff (u.1 x)), sq_abs (u.1 x),
        abs_nonneg (unitCutoff (u.1 x)), abs_nonneg (u.1 x)]
    simp only [ClosedMarkovForm.formNormSq_def]
    linarith

private lemma exists_lim_of_closed_convex_seq (Q : DirichletForm m)
    {S : ℕ → Set Q.FormHilbert} (hnonempty : ∀ n, (S n).Nonempty)
    (hclosed : ∀ n, IsClosed (S n)) (hconvex : ∀ n, Convex ℝ (S n))
    (hanti : Antitone S) {M : ℝ}
    (hbdd : ∀ n, ∃ w ∈ S n, ‖w‖ ^ 2 ≤ M) :
    ∃ p : Q.FormHilbert, (∀ n, p ∈ S n) ∧ ‖p‖ ^ 2 ≤ M := by
  have hproj : ∀ n : ℕ,
      ∃ p ∈ S n, ‖(0 : Q.FormHilbert) - p‖ = ⨅ w : S n, ‖(0 : Q.FormHilbert) - w‖ :=
    fun n ↦
      exists_norm_eq_iInf_of_complete_convex (hnonempty n) (hclosed n).isComplete (hconvex n) 0
  choose p hpS hpmin using hproj
  simp only [zero_sub, norm_neg] at hpmin
  have hp_le_all : ∀ n : ℕ, ∀ w ∈ S n, ‖p n‖ ≤ ‖w‖ := by
    intro n w hw
    rw [hpmin n]
    exact ciInf_le ⟨0, Set.forall_mem_range.mpr fun _ ↦ norm_nonneg _⟩ (⟨w, hw⟩ : S n)
  have hp_sq_le_M : ∀ n : ℕ, ‖p n‖ ^ 2 ≤ M := by
    intro n
    obtain ⟨w, hw, hwM⟩ := hbdd n
    exact (pow_le_pow_left₀ (norm_nonneg _) (hp_le_all n w hw) 2).trans hwM
  have hp_mono : Monotone (fun n : ℕ ↦ ‖p n‖ ^ 2) := by
    intro a b hab
    exact pow_le_pow_left₀ (norm_nonneg _) (hp_le_all a (p b) (hanti hab (hpS b))) 2
  have hp_diff : ∀ a b : ℕ, a ≤ b → ‖p b - p a‖ ^ 2 ≤ 2 * (‖p b‖ ^ 2 - ‖p a‖ ^ 2) := by
    intro a b hab
    have hmid : (1 / 2 : ℝ) • p a + (1 / 2 : ℝ) • p b ∈ S a :=
      hconvex a (hpS a) (hanti hab (hpS b)) (by norm_num) (by norm_num) (by norm_num)
    have hle := hp_le_all a _ hmid
    have hsq : ‖p a‖ ^ 2 ≤ ‖(1 / 2 : ℝ) • p a + (1 / 2 : ℝ) • p b‖ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hle 2
    have hpar : ‖p a + p b‖ ^ 2 + ‖p a - p b‖ ^ 2 = 2 * (‖p a‖ ^ 2 + ‖p b‖ ^ 2) :=
      parallelogram_law_with_norm ℝ (p a) (p b)
    have hsm : (1 / 2 : ℝ) • p a + (1 / 2 : ℝ) • p b = (1 / 2 : ℝ) • (p a + p b) := by
      rw [smul_add]
    rw [hsm, norm_smul, Real.norm_of_nonneg (by norm_num), mul_pow] at hsq
    rw [norm_sub_rev]
    linarith
  have hcauchy_norm : CauchySeq (fun n : ℕ ↦ ‖p n‖ ^ 2) :=
    cauchySeq_of_monotone_bddAbove hp_mono hp_sq_le_M
  have hcauchy_p : CauchySeq p := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hcauchy_norm (ε ^ 2 / 2) (by positivity)
    refine ⟨N, fun a ha b hb ↦ ?_⟩
    wlog hab : a ≤ b generalizing a b
    · rw [dist_comm]; exact this b hb a ha (le_of_not_ge hab)
    have hd := hN b hb a ha
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (hp_mono hab))] at hd
    have h1 := hp_diff a b hab
    rw [dist_eq_norm, norm_sub_rev]
    nlinarith [norm_nonneg (p b - p a)]
  obtain ⟨p_lim, hp_lim⟩ := cauchySeq_tendsto_of_complete hcauchy_p
  refine ⟨p_lim, fun n ↦ ?_, ?_⟩
  · refine (hclosed n).mem_of_tendsto hp_lim ?_
    filter_upwards [eventually_ge_atTop n] with k hk
    exact hanti hk (hpS k)
  · exact le_of_tendsto ((continuous_norm.pow 2).continuousAt.tendsto.comp hp_lim)
      (Eventually.of_forall hp_sq_le_M)

private lemma isClosed_ae_one_le_set (Q : DirichletForm m) (O : Set X) :
    IsClosed {w : Q.FormHilbert | ∀ᵐ x ∂m.restrict O, 1 ≤ (w.val : Lp ℝ 2 m) x} := by
  rw [← isSeqClosed_iff_isClosed]
  intro u p hu hlim
  have hLp : Tendsto (fun n ↦ (u n).val.1) atTop (𝓝 p.val.1) :=
    (ClosedMarkovForm.FormHilbert.toLp Q.toClosedMarkovForm).continuous.continuousAt.tendsto.comp
      hlim
  obtain ⟨φ, -, hae⟩ := (tendstoInMeasure_of_tendsto_Lp hLp).exists_seq_tendsto_ae
  have hae_O : ∀ᵐ x ∂m.restrict O, Tendsto (fun n ↦ (u (φ n)).val.1 x) atTop (𝓝 (p.val.1 x)) :=
    ae_restrict_of_ae hae
  have hall : ∀ᵐ x ∂m.restrict O, ∀ n : ℕ, 1 ≤ (u (φ n)).val.1 x :=
    ae_all_iff.mpr fun n ↦ hu (φ n)
  filter_upwards [hae_O, hall] with x hlimx hlex
  exact ge_of_tendsto hlimx (Eventually.of_forall hlex)

private lemma convex_ae_one_le_set (Q : DirichletForm m) (O : Set X) :
    Convex ℝ {w : Q.FormHilbert | ∀ᵐ x ∂m.restrict O, 1 ≤ (w.val : Lp ℝ 2 m) x} := by
  intro u hu v hv a b ha hb hab
  change ∀ᵐ x ∂m.restrict O, 1 ≤ (a • u.val.1 + b • v.val.1) x
  filter_upwards [hu, hv,
    ae_restrict_of_ae (Lp.coeFn_add (a • u.val.1) (b • v.val.1)),
    ae_restrict_of_ae (Lp.coeFn_smul a u.val.1),
    ae_restrict_of_ae (Lp.coeFn_smul b v.val.1)] with x hux hvx hadd hsm1 hsm2
  rw [hadd, Pi.add_apply, hsm1, hsm2, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
  calc (1 : ℝ) = a * 1 + b * 1 := by linarith
    _ ≤ a * u.val.1 x + b * v.val.1 x :=
        add_le_add (mul_le_mul_of_nonneg_left hux ha) (mul_le_mul_of_nonneg_left hvx hb)

private lemma restrict_iUnion_le_sum (O : ℕ → Set X) :
    m.restrict (⋃ n, O n) ≤ Measure.sum fun n ↦ m.restrict (O n) := by
  refine Measure.le_iff.mpr fun s hs ↦ ?_
  rw [Measure.restrict_apply hs, Measure.sum_apply _ hs]
  simp only [Measure.restrict_apply hs, Set.inter_iUnion]
  exact measure_iUnion_le _

/-- Countable subadditivity of `openCap`:
`openCap Q (⋃ n, O n) ≤ ∑' n, openCap Q (O n)`. -/
theorem openCap_iUnion_le (Q : DirichletForm m) (O : ℕ → Set X) :
    openCap Q (⋃ n, O n) ≤ ∑' n, openCap Q (O n) := by
  by_cases htop : ∑' n, openCap Q (O n) = ⊤
  · rw [htop]; exact le_top
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  have hterm_lt : ∀ n : ℕ, openCap Q (O n) < ⊤ := fun n ↦
    lt_of_le_of_lt (le_tsum (fun k ↦ openCap Q (O k)) n) (Ne.lt_top htop)
  have hex_u : ∀ n : ℕ, ∃ u : Q.domain,
      (∀ᵐ x ∂m.restrict (O n), 1 ≤ (u : Lp ℝ 2 m) x) ∧
      ENNReal.ofReal (Q.formNormSq u) ≤
        openCap Q (O n) + ENNReal.ofReal ((ε : ℝ) / 2 ^ (n + 1)) := by
    intro n
    have hlt : openCap Q (O n) < openCap Q (O n) + ENNReal.ofReal ((ε : ℝ) / 2 ^ (n + 1)) :=
      ENNReal.lt_add_right (hterm_lt n).ne (by positivity)
    rw [openCap_def] at hlt
    obtain ⟨u, hu_lt⟩ := iInf_lt_iff.mp hlt
    obtain ⟨hu, hu_bound⟩ := iInf_lt_iff.mp hu_lt
    exact ⟨u, hu, hu_bound.le⟩
  choose u hu_ae hu_bd using hex_u
  choose v hv0 hv1 hv_ae hv_form using fun n ↦ exists_unitCutoff_admissible Q (O n) (hu_ae n)
  let s : ℕ → Q.domain := Nat.rec (v 0) fun n prev ↦
    ⟨(prev : Lp ℝ 2 m) ⊔ (v (n + 1) : Lp ℝ 2 m), Q.sup_mem_domain prev (v (n + 1))⟩
  have hs_ge : ∀ k n : ℕ, k ≤ n → (v k : Lp ℝ 2 m) ≤ (s n).1 := by
    intro k n hkn
    induction hkn with
    | refl =>
      cases k with
      | zero => exact le_rfl
      | succ m' => exact le_sup_right
    | @step m' hkm' ih =>
      exact ih.trans le_sup_left
  let r : ℕ → ℝ := fun n ↦ (openCap Q (O n)).toReal + (ε : ℝ) / 2 ^ (n + 1)
  have hr_nonneg : ∀ n : ℕ, 0 ≤ r n := fun n ↦
    add_nonneg ENNReal.toReal_nonneg (by positivity)
  have hv_sq_le_r : ∀ n : ℕ, Q.formNormSq (v n) ≤ r n := by
    intro n
    have h1 : ENNReal.ofReal (Q.formNormSq (v n)) ≤
        openCap Q (O n) + ENNReal.ofReal ((ε : ℝ) / 2 ^ (n + 1)) :=
      (ENNReal.ofReal_le_ofReal (hv_form n)).trans (hu_bd n)
    have hfin : openCap Q (O n) + ENNReal.ofReal ((ε : ℝ) / 2 ^ (n + 1)) ≠ ⊤ :=
      ENNReal.add_ne_top.mpr ⟨(hterm_lt n).ne, ENNReal.ofReal_ne_top⟩
    have h2 := ENNReal.toReal_mono hfin h1
    rw [ENNReal.toReal_ofReal (Q.formNormSq_nonneg _),
      ENNReal.toReal_add (hterm_lt n).ne ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal (by positivity)] at h2
    exact h2
  have hs_sq_le : ∀ n : ℕ, Q.formNormSq (s n) ≤ ∑ k ∈ Finset.range (n + 1), r k := by
    intro n
    induction n with
    | zero =>
      simpa [s, Finset.sum_range_one] using hv_sq_le_r 0
    | succ n ih =>
      rw [Finset.sum_range_succ]
      have hs_succ : s (n + 1) =
          ⟨(s n).1 ⊔ (v (n + 1)).1, Q.sup_mem_domain (s n) (v (n + 1))⟩ := rfl
      let uinf : Q.domain :=
        ⟨(s n).1 ⊓ (v (n + 1)).1, Q.inf_mem_domain (s n) (v (n + 1))⟩
      have hsub := Q.formNormSq_sup_add_inf_le (s n) (v (n + 1))
      have hnn : 0 ≤ Q.formNormSq uinf := Q.formNormSq_nonneg uinf
      have hvn1 := hv_sq_le_r (n + 1)
      rw [hs_succ]
      linarith
  have hr_summable : Summable r := by
    have h1 : Summable (fun n ↦ (openCap Q (O n)).toReal) :=
      ENNReal.summable_toReal htop
    have h2 : Summable (fun n : ℕ ↦ (ε : ℝ) / 2 ^ (n + 1)) := by
      have hgeom : Summable (fun n : ℕ ↦ ((ε : ℝ) / 2) * ((1 / 2 : ℝ) ^ n)) :=
        (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
      refine hgeom.congr fun n ↦ ?_
      rw [pow_succ', one_div, inv_pow]
      ring
    exact h1.add h2
  let M : ℝ := ∑' n, r n
  have hs_le_M : ∀ n : ℕ, Q.formNormSq (s n) ≤ M := fun n ↦
    (hs_sq_le n).trans (hr_summable.sum_le_tsum (Finset.range (n + 1)) (fun k _ ↦ hr_nonneg k))
  let S : ℕ → Set Q.FormHilbert := fun N ↦
    ⋂ k ≤ N, {w : Q.FormHilbert | ∀ᵐ x ∂m.restrict (O k), 1 ≤ (w.val : Lp ℝ 2 m) x}
  have hs_mem_S : ∀ N : ℕ, (⟨s N⟩ : Q.FormHilbert) ∈ S N := by
    intro N
    simp only [S, mem_iInter, mem_ofPred_eq]
    intro k hk
    have hle := hs_ge k N hk
    rw [← Lp.coeFn_le] at hle
    filter_upwards [hv_ae k, ae_restrict_of_ae hle] with x h1 h2
    exact h1.trans h2
  obtain ⟨p, hpS, hpM⟩ := exists_lim_of_closed_convex_seq Q
    (fun N ↦ ⟨⟨s N⟩, hs_mem_S N⟩)
    (fun N ↦ isClosed_iInter fun k ↦ isClosed_iInter fun _ ↦ isClosed_ae_one_le_set Q (O k))
    (fun N ↦ convex_iInter fun k ↦ convex_iInter fun _ ↦ convex_ae_one_le_set Q (O k))
    (fun a b hab w hw ↦ mem_iInter₂.mpr fun k hk ↦ mem_iInter₂.mp hw k (hk.trans hab))
    (fun N ↦ ⟨⟨s N⟩, hs_mem_S N, by
      rw [ClosedMarkovForm.FormHilbert.norm_sq_eq_formNormSq]; exact hs_le_M N⟩)
  have hp_union : ∀ᵐ x ∂m.restrict (⋃ n, O n), 1 ≤ (p.val : Lp ℝ 2 m) x :=
    ae_mono (restrict_iUnion_le_sum O)
      (Measure.ae_sum_iff.mpr fun n ↦ mem_iInter₂.mp (hpS n) n le_rfl)
  calc openCap Q (⋃ n, O n)
      ≤ ENNReal.ofReal (Q.formNormSq p.val) := openCap_le_of_ae hp_union
    _ = ENNReal.ofReal (‖p‖ ^ 2) := by
        rw [ClosedMarkovForm.FormHilbert.norm_sq_eq_formNormSq]
    _ ≤ ENNReal.ofReal M := ENNReal.ofReal_le_ofReal hpM
    _ = ∑' n, ENNReal.ofReal (r n) := ENNReal.ofReal_tsum_of_nonneg hr_nonneg hr_summable
    _ = ∑' n, (openCap Q (O n) + ENNReal.ofReal ((ε : ℝ) / 2 ^ (n + 1))) := by
        refine tsum_congr fun n ↦ ?_
        rw [ENNReal.ofReal_add ENNReal.toReal_nonneg (by positivity),
          ENNReal.ofReal_toReal (hterm_lt n).ne]
    _ = (∑' n, openCap Q (O n)) + ∑' n, ENNReal.ofReal ((ε : ℝ) / 2 ^ (n + 1)) :=
        tsum_add
    _ ≤ (∑' n, openCap Q (O n)) + (ε : ℝ≥0∞) := by
        refine add_le_add_right ?_ _
        have hsum_eq : ∑' n : ℕ, ENNReal.ofReal ((ε : ℝ) / 2 ^ (n + 1)) = ENNReal.ofReal ε := by
          rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity)]
          · congr 1
            have hgeom : ∑' n : ℕ, ((ε : ℝ) / 2) * ((1 / 2 : ℝ) ^ n) = (ε : ℝ) := by
              rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
              ring
            refine (tsum_congr fun n ↦ ?_).trans hgeom
            rw [pow_succ', one_div, inv_pow]
            ring
          · have hgeom : Summable (fun n : ℕ ↦ ((ε : ℝ) / 2) * ((1 / 2 : ℝ) ^ n)) :=
              (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
            exact hgeom.congr fun n ↦ by rw [pow_succ', one_div, inv_pow]; ring
        exact hsum_eq.trans_le ENNReal.ofReal_coe_nnreal.le

private lemma measure_le_openCap (Q : DirichletForm m) {O : Set X} (hO : MeasurableSet O) :
    m O ≤ openCap Q O := by
  rw [openCap_def]
  refine le_iInf fun u ↦ le_iInf fun hu ↦ ?_
  have h1 : m O = ∫⁻ _ in O, (1 : ℝ≥0∞) ∂m := by simp
  have h2 : ∫⁻ _ in O, (1 : ℝ≥0∞) ∂m ≤ ∫⁻ x in O, ENNReal.ofReal ((u : Lp ℝ 2 m) x ^ 2) ∂m := by
    refine setLIntegral_mono_ae' hO ?_
    rw [ae_restrict_iff' hO] at hu
    filter_upwards [hu] with x hx hxO
    have hsq : (1 : ℝ) ≤ (u : Lp ℝ 2 m) x ^ 2 := by nlinarith [hx hxO]
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal hsq
  have h3 : ∫⁻ x in O, ENNReal.ofReal ((u : Lp ℝ 2 m) x ^ 2) ∂m ≤
      ∫⁻ x, ENNReal.ofReal ((u : Lp ℝ 2 m) x ^ 2) ∂m :=
    setLIntegral_le_lintegral O _
  have h4 : ∫⁻ x, ENNReal.ofReal ((u : Lp ℝ 2 m) x ^ 2) ∂m =
      ENNReal.ofReal (‖(u : Lp ℝ 2 m)‖ ^ 2) := by
    have hint : Integrable (fun x ↦ (u : Lp ℝ 2 m) x ^ 2) m := (Lp.memLp u.1).integrable_sq
    rw [← ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun _ ↦ sq_nonneg _),
      lp_norm_sq_eq_integral]
  have h5 : ENNReal.ofReal (‖(u : Lp ℝ 2 m)‖ ^ 2) ≤ ENNReal.ofReal (Q.formNormSq u) :=
    ENNReal.ofReal_le_ofReal (by
      rw [ClosedMarkovForm.formNormSq_def]
      exact le_add_of_nonneg_left (Q.nonneg u))
  exact h1.trans_le ((h2.trans h3).trans (h4.trans_le h5))

section TopologicalCapacity

variable [TopologicalSpace X]

/-- Outer `Q`-capacity `Cap(A) = inf { openCap Q O : O open, A ⊆ O }`. -/
@[expose] def cap (Q : DirichletForm m) (A : Set X) : ℝ≥0∞ :=
  ⨅ (O : Set X) (_ : IsOpen O) (_ : A ⊆ O), openCap Q O

lemma cap_def (Q : DirichletForm m) (A : Set X) :
    cap Q A = ⨅ (O : Set X) (_ : IsOpen O) (_ : A ⊆ O), openCap Q O := rfl

/-- On open sets, `cap Q O` agrees with `openCap Q O`. -/
theorem cap_eq_openCap (Q : DirichletForm m) {O : Set X} (hO : IsOpen O) :
    cap Q O = openCap Q O := by
  refine le_antisymm (iInf_le_of_le O (iInf_le_of_le hO (iInf_le_of_le Subset.rfl le_rfl))) ?_
  exact le_iInf fun U ↦ le_iInf fun _ ↦ le_iInf fun hOU ↦ openCap_mono Q hOU

/-- Monotonicity of `cap Q`: `A ⊆ B → cap Q A ≤ cap Q B`. -/
theorem cap_mono (Q : DirichletForm m) {A B : Set X} (hAB : A ⊆ B) : cap Q A ≤ cap Q B := by
  refine le_iInf fun O ↦ le_iInf fun hO ↦ le_iInf fun hBO ↦ ?_
  exact iInf_le_of_le O (iInf_le_of_le hO (iInf_le_of_le (hAB.trans hBO) le_rfl))

lemma cap_empty (Q : DirichletForm m) : cap Q ∅ = 0 := by
  rw [cap_eq_openCap Q isOpen_empty, openCap_empty]

/-- Countable subadditivity of `cap`:
`cap Q (⋃ n, A n) ≤ ∑' n, cap Q (A n)`. -/
theorem cap_iUnion_le (Q : DirichletForm m) (A : ℕ → Set X) :
    cap Q (⋃ n, A n) ≤ ∑' n, cap Q (A n) := by
  by_cases htop : ∑' n, cap Q (A n) = ⊤
  · rw [htop]; exact le_top
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  have hterm_lt : ∀ n : ℕ, cap Q (A n) < ⊤ := fun n ↦
    lt_of_le_of_lt (le_tsum (fun k ↦ cap Q (A k)) n) (Ne.lt_top htop)
  have hex_O : ∀ n : ℕ, ∃ O : Set X, IsOpen O ∧ A n ⊆ O ∧
      openCap Q O ≤ cap Q (A n) + ENNReal.ofReal ((ε : ℝ) / 2 ^ (n + 1)) := by
    intro n
    have hlt : cap Q (A n) < cap Q (A n) + ENNReal.ofReal ((ε : ℝ) / 2 ^ (n + 1)) :=
      ENNReal.lt_add_right (hterm_lt n).ne (by positivity)
    rw [cap_def] at hlt
    obtain ⟨O, h1⟩ := iInf_lt_iff.mp hlt
    obtain ⟨hO, h2⟩ := iInf_lt_iff.mp h1
    obtain ⟨hAO, hbd⟩ := iInf_lt_iff.mp h2
    exact ⟨O, hO, hAO, hbd.le⟩
  choose O hO hAO hO_bd using hex_O
  have hU_open : IsOpen (⋃ n, O n) := isOpen_iUnion hO
  have hAU : (⋃ n, A n) ⊆ (⋃ n, O n) := iUnion_mono hAO
  calc cap Q (⋃ n, A n)
      ≤ cap Q (⋃ n, O n) := cap_mono Q hAU
    _ = openCap Q (⋃ n, O n) := cap_eq_openCap Q hU_open
    _ ≤ ∑' n, openCap Q (O n) := openCap_iUnion_le Q O
    _ ≤ ∑' n, (cap Q (A n) + ENNReal.ofReal ((ε : ℝ) / 2 ^ (n + 1))) :=
        tsum_le_tsum hO_bd
    _ = (∑' n, cap Q (A n)) + ∑' n, ENNReal.ofReal ((ε : ℝ) / 2 ^ (n + 1)) :=
        tsum_add
    _ ≤ (∑' n, cap Q (A n)) + (ε : ℝ≥0∞) := by
        refine add_le_add_right ?_ _
        have hsum_eq : ∑' n : ℕ, ENNReal.ofReal ((ε : ℝ) / 2 ^ (n + 1)) = ENNReal.ofReal ε := by
          rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity)]
          · congr 1
            have hgeom : ∑' n : ℕ, ((ε : ℝ) / 2) * ((1 / 2 : ℝ) ^ n) = (ε : ℝ) := by
              rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
              ring
            refine (tsum_congr fun n ↦ ?_).trans hgeom
            rw [pow_succ', one_div, inv_pow]
            ring
          · have hgeom : Summable (fun n : ℕ ↦ ((ε : ℝ) / 2) * ((1 / 2 : ℝ) ^ n)) :=
              (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
            exact hgeom.congr fun n ↦ by rw [pow_succ', one_div, inv_pow]; ring
        exact hsum_eq.trans_le ENNReal.ofReal_coe_nnreal.le

/-- Upward continuity of `cap` along monotone sequences of open sets:
`Monotone O → (∀ n, IsOpen (O n)) → cap Q (⋃ n, O n) = ⨆ n, cap Q (O n)`. -/
theorem cap_iUnion_eq_iSup_of_isOpen (Q : DirichletForm m) {O : ℕ → Set X}
    (hmono : Monotone O) (hO : ∀ n, IsOpen (O n)) :
    cap Q (⋃ n, O n) = ⨆ n, cap Q (O n) := by
  refine le_antisymm ?_ (iSup_le fun n ↦ cap_mono Q (subset_iUnion O n))
  by_cases htop : ⨆ n, cap Q (O n) = ⊤
  · rw [htop]; exact le_top
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  have hterm_lt : ∀ n : ℕ, openCap Q (O n) < ⊤ := fun n ↦ by
    rw [← cap_eq_openCap Q (hO n)]
    exact lt_of_le_of_lt (le_iSup (fun k ↦ cap Q (O k)) n) (Ne.lt_top htop)
  have hex_u : ∀ n : ℕ, ∃ u : Q.domain,
      (∀ᵐ x ∂m.restrict (O n), 1 ≤ (u : Lp ℝ 2 m) x) ∧
      ENNReal.ofReal (Q.formNormSq u) ≤ openCap Q (O n) + ENNReal.ofReal (ε : ℝ) := by
    intro n
    have hlt : openCap Q (O n) < openCap Q (O n) + ENNReal.ofReal (ε : ℝ) :=
      ENNReal.lt_add_right (hterm_lt n).ne (by positivity)
    rw [openCap_def] at hlt
    obtain ⟨u, hu_lt⟩ := iInf_lt_iff.mp hlt
    obtain ⟨hu, hu_bd⟩ := iInf_lt_iff.mp hu_lt
    exact ⟨u, hu, hu_bd.le⟩
  choose u hu_ae hu_bd using hex_u
  let M : ℝ := ((⨆ n, cap Q (O n)) + ENNReal.ofReal (ε : ℝ)).toReal
  have hfin_sup : (⨆ n, cap Q (O n)) + ENNReal.ofReal (ε : ℝ) ≠ ⊤ :=
    ENNReal.add_ne_top.mpr ⟨htop, ENNReal.ofReal_ne_top⟩
  have hu_le_M : ∀ n : ℕ, Q.formNormSq (u n) ≤ M := by
    intro n
    have h1 : ENNReal.ofReal (Q.formNormSq (u n)) ≤
        (⨆ k, cap Q (O k)) + ENNReal.ofReal (ε : ℝ) := by
      calc ENNReal.ofReal (Q.formNormSq (u n))
          ≤ openCap Q (O n) + ENNReal.ofReal (ε : ℝ) := hu_bd n
        _ = cap Q (O n) + ENNReal.ofReal (ε : ℝ) := by rw [cap_eq_openCap Q (hO n)]
        _ ≤ (⨆ k, cap Q (O k)) + ENNReal.ofReal (ε : ℝ) :=
            add_le_add_left (le_iSup (fun k ↦ cap Q (O k)) n) _
    have h2 := ENNReal.toReal_mono hfin_sup h1
    rwa [ENNReal.toReal_ofReal (Q.formNormSq_nonneg _)] at h2
  let S : ℕ → Set Q.FormHilbert := fun N ↦
    {w : Q.FormHilbert | ∀ᵐ x ∂m.restrict (O N), 1 ≤ (w.val : Lp ℝ 2 m) x}
  have hu_mem_S : ∀ N : ℕ, (⟨u N⟩ : Q.FormHilbert) ∈ S N := fun N ↦ hu_ae N
  obtain ⟨p, hpS, hpM⟩ := exists_lim_of_closed_convex_seq Q
    (fun N ↦ ⟨⟨u N⟩, hu_mem_S N⟩)
    (fun N ↦ isClosed_ae_one_le_set Q (O N))
    (fun N ↦ convex_ae_one_le_set Q (O N))
    (fun a b hab w hw ↦ ae_mono (Measure.restrict_mono (hmono hab) le_rfl) hw)
    (fun N ↦ ⟨⟨u N⟩, hu_mem_S N, by
      rw [ClosedMarkovForm.FormHilbert.norm_sq_eq_formNormSq]; exact hu_le_M N⟩)
  have hp_union : ∀ᵐ x ∂m.restrict (⋃ n, O n), 1 ≤ (p.val : Lp ℝ 2 m) x :=
    ae_mono (restrict_iUnion_le_sum O) (Measure.ae_sum_iff.mpr hpS)
  calc cap Q (⋃ n, O n)
      = openCap Q (⋃ n, O n) := cap_eq_openCap Q (isOpen_iUnion hO)
    _ ≤ ENNReal.ofReal (Q.formNormSq p.val) := openCap_le_of_ae hp_union
    _ = ENNReal.ofReal (‖p‖ ^ 2) := by
        rw [ClosedMarkovForm.FormHilbert.norm_sq_eq_formNormSq]
    _ ≤ ENNReal.ofReal M := ENNReal.ofReal_le_ofReal hpM
    _ = (⨆ n, cap Q (O n)) + ENNReal.ofReal (ε : ℝ) := ENNReal.ofReal_toReal hfin_sup
    _ ≤ (⨆ n, cap Q (O n)) + (ε : ℝ≥0∞) :=
        add_le_add_right ENNReal.ofReal_coe_nnreal.le _

/-- Downward continuity of `cap` along antitone sequences of compact sets in a Hausdorff space:
`Antitone K → (∀ n, IsCompact (K n)) → cap Q (⋂ n, K n) = ⨅ n, cap Q (K n)`. -/
theorem cap_iInter_eq_iInf_of_isCompact [T2Space X] (Q : DirichletForm m) {K : ℕ → Set X}
    (hanti : Antitone K) (hK : ∀ n, IsCompact (K n)) :
    cap Q (⋂ n, K n) = ⨅ n, cap Q (K n) := by
  refine le_antisymm (le_iInf fun n ↦ cap_mono Q (iInter_subset K n)) ?_
  rw [cap_def]
  refine le_iInf fun O ↦ le_iInf fun hO ↦ le_iInf fun hKO ↦ ?_
  have hex_N : ∃ N : ℕ, K N ⊆ O := by
    by_contra! hall
    have hnonempty : ∀ n : ℕ, (K n \ O).Nonempty := fun n ↦ Set.sdiff_nonempty.mpr (hall n)
    have hcomp : ∀ n : ℕ, IsCompact (K n \ O) := fun n ↦ (hK n).diff hO
    have hclosed : ∀ n : ℕ, IsClosed (K n \ O) := fun n ↦ (hcomp n).isClosed
    have hanti' : Antitone (fun n ↦ K n \ O) :=
      fun a b hab ↦ Set.sdiff_subset_sdiff_left (hanti hab)
    obtain ⟨x, hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
      (fun n ↦ K n \ O) (fun i ↦ hanti' (Nat.le_succ i)) hnonempty (hcomp 0) hclosed
    rw [mem_iInter] at hx
    exact (hx 0).2 (hKO (mem_iInter.mpr fun n ↦ (hx n).1))
  obtain ⟨N, hNO⟩ := hex_N
  calc ⨅ n, cap Q (K n)
      ≤ cap Q (K N) := iInf_le _ N
    _ ≤ cap Q O := cap_mono Q hNO
    _ = openCap Q O := cap_eq_openCap Q hO

/-- The underlying measure `m A` is dominated by `cap Q A` for every `A : Set X`. -/
theorem measure_le_cap [BorelSpace X] (Q : DirichletForm m) (A : Set X) : m A ≤ cap Q A := by
  rw [cap_def]
  refine le_iInf fun O ↦ le_iInf fun hO ↦ le_iInf fun hAO ↦ ?_
  exact (measure_mono hAO).trans (measure_le_openCap Q hO.measurableSet)

/-- Sets of zero `Q`-capacity have zero `m`-measure. -/
theorem measure_eq_zero_of_cap_eq_zero [BorelSpace X] (Q : DirichletForm m) {A : Set X}
    (hA : cap Q A = 0) : m A = 0 :=
  le_antisymm (hA ▸ measure_le_cap Q A) bot_le

/-- When `m` assigns positive measure to nonempty open sets, an open set has zero `Q`-capacity
if and only if it is empty. -/
theorem cap_eq_zero_iff_eq_empty_of_isOpen [BorelSpace X] [m.IsOpenPosMeasure]
    (Q : DirichletForm m) {O : Set X} (hO : IsOpen O) : cap Q O = 0 ↔ O = ∅ := by
  refine ⟨fun h ↦ (hO.measure_eq_zero_iff m).mp (measure_eq_zero_of_cap_eq_zero Q h), ?_⟩
  rintro rfl
  exact cap_empty Q

end TopologicalCapacity

end DirichletForm

end CapacityProperties

end Analysis
