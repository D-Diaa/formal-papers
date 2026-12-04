module

public import PaperLib.Analysis.SingularSturmLiouville.Defs

import PaperLib.Analysis.SingularSturmLiouville.Asymptotics
import PaperLib.Analysis.SingularSturmLiouville.Basic
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm

/-!
# Borg–Marchenko–Hryniv–Mykytyuk Inverse Uniqueness and Zero-Mean Potential Reconstruction

This module formalizes the inverse Dirichlet spectral uniqueness theory and canonical zero-mean
potential reconstruction for singular Sturm–Liouville equations `-y'' + q(x) y = λ y` on `(0, l)`
(`l > 0`) with distributional potentials `q = σ' ∈ W₂⁻¹(0, l)` represented by real-valued
primitives `σ ∈ L²(0, l)`, proved unconditionally from standard Lean axioms.

We first establish constant-elimination and zero-mean gauge-normalization results for
`zeroMeanShift`, specification properties of the canonical zero-mean Dirichlet selector
`reconstructDirichletPotential`, a constant-potential gauge-orbit base case, and gauge-shift
sharpness counterexamples showing that neither the additive constant freedom `+ c` nor the
equal-mean hypothesis can be omitted. Using the high-energy Duhamel asymptotics from
`PaperLib.Analysis.SingularSturmLiouville.Asymptotics`, removable-singularity division on simple
zeros, sublinear Liouville estimates on expanding spectral circles, time-reversed transfer-matrix
identities, and a zero-division Wronskian ODE cancellation identity at `λ = 0`, we then prove the
Borg–Marchenko–Hryniv–Mykytyuk Dirichlet inverse uniqueness theorem
`hrynivMykytyuk_dirichlet_uniqueness` and derive equal-mean uniqueness, zero-mean uniqueness,
reconstruction correctness, and unit-interval `(0, 1)` specializations.

## Main declarations

* `SingularSturmLiouville.ae_eq_of_ae_eq_add_const_of_integral_eq`: elimination of an additive real
  constant `c` on `(0, l]` (`l > 0`) from equal interval integrals on `[0, l]`.
* `SingularSturmLiouville.zeroMeanShift`, `SingularSturmLiouville.memLp_zeroMeanShift`,
  `SingularSturmLiouville.integral_zeroMeanShift_eq_zero`,
  `SingularSturmLiouville.fundS_zeroMeanShift`,
  `SingularSturmLiouville.IsDirichletEigenvalueSeq.zeroMeanShift`,
  `SingularSturmLiouville.dirichletNormingConstant_zeroMeanShift`: zero-mean gauge normalization
  preserving `L²(0, l)` regularity, `fundS`, Dirichlet eigenvalue sequences, and Dirichlet norming
  constants.
* `SingularSturmLiouville.const_potential_dirichlet_uniqueness`,
  `SingularSturmLiouville.dirichlet_data_eq_not_ae_eq_of_ne_zero`,
  `SingularSturmLiouville.not_ae_eq_const_shift_of_ne_zero`: constant-potential base case and gauge
  non-uniqueness sharpness counterexamples without mean normalization.
* `SingularSturmLiouville.reconstructDirichletPotential`,
  `SingularSturmLiouville.reconstructDirichletPotential_of_nonpos`,
  `SingularSturmLiouville.reconstructDirichletPotential_memLp`,
  `SingularSturmLiouville.reconstructDirichletPotential_integral_eq_zero`,
  `SingularSturmLiouville.reconstructDirichletPotential_realizes_spec`,
  `SingularSturmLiouville.isDirichletEigenvalueSeq_reconstructDirichletPotential`,
  `SingularSturmLiouville.dirichletNormingConstant_reconstructDirichletPotential`: canonical
  zero-mean Dirichlet potential selector and its regularity, zero-mean, and spectral realization
  properties.
* `SingularSturmLiouville.hrynivMykytyuk_dirichlet_uniqueness`: the
  Borg–Marchenko–Hryniv–Mykytyuk Dirichlet inverse uniqueness theorem on `(0, l)`.
* `SingularSturmLiouville.dirichlet_uniqueness_of_integral_eq`,
  `SingularSturmLiouville.dirichlet_uniqueness_of_integral_eq_zero`,
  `SingularSturmLiouville.reconstructDirichletPotential_ae_eq_zeroMeanShift`,
  `SingularSturmLiouville.reconstructDirichletPotential_ae_eq_sub_mean`,
  `SingularSturmLiouville.reconstructDirichletPotential_exists_add_const`,
  `SingularSturmLiouville.reconstructDirichletPotential_ae_eq_of_integral_eq_zero`,
  `SingularSturmLiouville.hrynivMykytyuk_dirichlet_uniqueness_unit`,
  `SingularSturmLiouville.dirichlet_uniqueness_unit_of_integral_eq`,
  `SingularSturmLiouville.reconstructDirichletPotential_unit_exists_add_const`,
  `SingularSturmLiouville.reconstructDirichletPotential_unit_ae_eq_of_integral_eq_zero`: equal-mean
  uniqueness, canonical zero-mean reconstruction correctness, and `(0, 1)` specializations.
-/

open Filter MeasureTheory Set Topology

namespace SingularSturmLiouville

/-! ### Equal-Mean Constant Elimination and Zero-Mean Gauge Normalization -/

private lemma isFiniteMeasure_restrict_Ioc (l : ℝ) :
    IsFiniteMeasure (volume.restrict (Ioc 0 l)) :=
  ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩

private lemma intervalIntegrable_of_memLp {l : ℝ} (hl : 0 ≤ l) {σ : ℝ → ℝ}
    (hσ : MemLp σ 2 (volume.restrict (Ioc 0 l))) :
    IntervalIntegrable σ volume 0 l := by
  have hfin := isFiniteMeasure_restrict_Ioc l
  exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hl).mpr (hσ.integrable one_le_two)

public section

/-- If `l > 0`, `σ₂ ∈ L²(0, l)`, `σ₁(t) = σ₂(t) + c` almost everywhere on `(0, l]`, and `σ₁` and
`σ₂` have equal interval integrals over `[0, l]`, then `c = 0` and `σ₁ = σ₂` almost everywhere on
`(0, l]`. -/
theorem ae_eq_of_ae_eq_add_const_of_integral_eq {l : ℝ} (hl : 0 < l) {σ₁ σ₂ : ℝ → ℝ}
    (hσ₂ : MemLp σ₂ 2 (volume.restrict (Ioc 0 l))) {c : ℝ}
    (hae : σ₁ =ᵐ[volume.restrict (Ioc 0 l)] fun t ↦ σ₂ t + c)
    (hmean : ∫ t in (0 : ℝ)..l, σ₁ t = ∫ t in (0 : ℝ)..l, σ₂ t) :
    σ₁ =ᵐ[volume.restrict (Ioc 0 l)] σ₂ := by
  have hint₂ : IntervalIntegrable σ₂ volume 0 l := intervalIntegrable_of_memLp hl.le hσ₂
  have hcongr : ∫ t in (0 : ℝ)..l, σ₁ t = ∫ t in (0 : ℝ)..l, (σ₂ t + c) := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [(ae_restrict_iff' measurableSet_Ioc).mp hae] with t ht htl
    exact ht (uIoc_of_le hl.le ▸ htl)
  rw [intervalIntegral.integral_add hint₂ intervalIntegrable_const,
    intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hcongr
  have hlc : l * c = 0 := by linarith [hmean, hcongr]
  have hc0 : c = 0 := (mul_eq_zero.mp hlc).resolve_left hl.ne'
  exact hae.mono fun t ht ↦ by simpa [hc0] using ht

/-- Canonical zero-mean shift `σ(t) - (∫₀ˡ σ(s) ds) / l` subtracting the `[0, l]` mean from `σ`. -/
@[expose] noncomputable def zeroMeanShift (l : ℝ) (σ : ℝ → ℝ) (t : ℝ) : ℝ :=
  σ t - (∫ s in (0 : ℝ)..l, σ s) / l

theorem zeroMeanShift_def (l : ℝ) (σ : ℝ → ℝ) :
    zeroMeanShift l σ = fun t ↦ σ t - (∫ s in (0 : ℝ)..l, σ s) / l := by
  rfl

@[simp, grind =]
theorem zeroMeanShift_apply (l : ℝ) (σ : ℝ → ℝ) (t : ℝ) :
    zeroMeanShift l σ t = σ t - (∫ s in (0 : ℝ)..l, σ s) / l := by
  rfl

private lemma zeroMeanShift_eq_add_neg_mean (l : ℝ) (σ : ℝ → ℝ) :
    zeroMeanShift l σ = fun t ↦ σ t + -((∫ s in (0 : ℝ)..l, σ s) / l) := by
  ext t
  rw [zeroMeanShift_apply, sub_eq_add_neg]

/-- Zero-mean gauge normalization preserves `L²(0, l)` membership. -/
theorem memLp_zeroMeanShift {l : ℝ} {σ : ℝ → ℝ}
    (hσ : MemLp σ 2 (volume.restrict (Ioc 0 l))) :
    MemLp (zeroMeanShift l σ) 2 (volume.restrict (Ioc 0 l)) := by
  have hfin := isFiniteMeasure_restrict_Ioc l
  rw [zeroMeanShift_def]
  exact hσ.sub (memLp_const _)

/-- For `l > 0` and `σ ∈ L²(0, l)`, `zeroMeanShift l σ` has zero integral over `[0, l]`. -/
theorem integral_zeroMeanShift_eq_zero {l : ℝ} {σ : ℝ → ℝ} (hl : 0 < l)
    (hσ : MemLp σ 2 (volume.restrict (Ioc 0 l))) :
    ∫ t in (0 : ℝ)..l, zeroMeanShift l σ t = 0 := by
  have hint : IntervalIntegrable σ volume 0 l := intervalIntegrable_of_memLp hl.le hσ
  simp only [zeroMeanShift_apply]
  rw [intervalIntegral.integral_sub hint intervalIntegrable_const,
    intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_div_cancel₀ _ hl.ne', sub_self]

/-- Zero-mean gauge normalization leaves `fundS` invariant on `[0, l]`. -/
theorem fundS_zeroMeanShift {l : ℝ} {σ : ℝ → ℝ} (hl : 0 ≤ l)
    (hσ : MemLp σ 2 (volume.restrict (Ioc 0 l))) {x : ℝ} (hx : x ∈ Icc 0 l) (lam : ℂ) :
    fundS l (zeroMeanShift l σ) x lam = fundS l σ x lam := by
  rw [zeroMeanShift_eq_add_neg_mean]
  exact fundS_add_const hl hσ _ hx lam

/-- Zero-mean gauge normalization preserves the Dirichlet eigenvalue sequence on `(0, l)`. -/
theorem IsDirichletEigenvalueSeq.zeroMeanShift {l : ℝ} {σ : ℝ → ℝ} {ν : ℕ → ℝ}
    (hl : 0 ≤ l) (hσ : MemLp σ 2 (volume.restrict (Ioc 0 l)))
    (hν : IsDirichletEigenvalueSeq l σ ν) :
    IsDirichletEigenvalueSeq l (SingularSturmLiouville.zeroMeanShift l σ) ν := by
  rw [zeroMeanShift_eq_add_neg_mean]
  exact hν.add_const hl hσ _

/-- Zero-mean gauge normalization preserves all Dirichlet norming constants on `[0, l]`. -/
theorem dirichletNormingConstant_zeroMeanShift {l : ℝ} {σ : ℝ → ℝ}
    (hl : 0 ≤ l) (hσ : MemLp σ 2 (volume.restrict (Ioc 0 l))) (ν : ℝ) :
    dirichletNormingConstant l (zeroMeanShift l σ) ν = dirichletNormingConstant l σ ν := by
  rw [zeroMeanShift_eq_add_neg_mean]
  exact dirichletNormingConstant_add_const hl hσ _ ν

/-! ### Constant-Potential Base Case and Gauge-Shift Sharpness Counterexamples -/

/-- Constant-potential base case: any two constant primitives `c₁, c₂` belong to `L²(0, l)`, share
identical `fundS` and `dirichletNormingConstant` on `[0, l]`, differ by the additive constant
`c₁ - c₂` almost everywhere on `(0, l]`, and have equal integrals on `[0, l]` (`l > 0`) if and only
if `c₁ = c₂`. -/
theorem const_potential_dirichlet_uniqueness {l : ℝ} (hl : 0 < l) (c₁ c₂ : ℝ) :
    MemLp (fun _ : ℝ ↦ c₁) 2 (volume.restrict (Ioc 0 l)) ∧
      MemLp (fun _ : ℝ ↦ c₂) 2 (volume.restrict (Ioc 0 l)) ∧
      fundS l (fun _ ↦ c₁) l = fundS l (fun _ ↦ c₂) l ∧
      dirichletNormingConstant l (fun _ ↦ c₁) = dirichletNormingConstant l (fun _ ↦ c₂) ∧
      ((fun _ : ℝ ↦ c₁) =ᵐ[volume.restrict (Ioc 0 l)] fun _ ↦ c₂ + (c₁ - c₂)) ∧
      ((∫ _ in (0 : ℝ)..l, c₁ = ∫ _ in (0 : ℝ)..l, c₂) ↔ c₁ = c₂) := by
  have hfin := isFiniteMeasure_restrict_Ioc l
  have hS : ∀ c : ℝ, fundS l (fun _ ↦ c) l = fundS l 0 l := fun c ↦ by
    funext lam
    simpa using fundS_add_const hl.le MemLp.zero c ⟨hl.le, le_rfl⟩ lam
  have hβ : ∀ c : ℝ, dirichletNormingConstant l (fun _ ↦ c) = dirichletNormingConstant l 0 :=
    fun c ↦ by
      funext ν
      simpa using dirichletNormingConstant_add_const hl.le MemLp.zero c ν
  refine ⟨memLp_const c₁, memLp_const c₂, (hS c₁).trans (hS c₂).symm,
    (hβ c₁).trans (hβ c₂).symm, Eventually.of_forall fun _ ↦ by ring, ?_⟩
  simp [intervalIntegral.integral_const, smul_eq_mul, mul_right_inj' hl.ne']

/-- Gauge non-uniqueness without mean normalization: for any `l > 0`, `σ ∈ L²(0, l)`, and nonzero
constant `c ≠ 0`, `σ + c` and `σ` have identical `fundS` at `x = l` and identical Dirichlet norming
constants at all real parameters, yet are not equal almost everywhere on `(0, l]`. -/
theorem dirichlet_data_eq_not_ae_eq_of_ne_zero {l : ℝ} (hl : 0 < l) {σ : ℝ → ℝ}
    (hσ : MemLp σ 2 (volume.restrict (Ioc 0 l))) {c : ℝ} (hc : c ≠ 0) :
    fundS l (fun t ↦ σ t + c) l = fundS l σ l ∧
      dirichletNormingConstant l (fun t ↦ σ t + c) = dirichletNormingConstant l σ ∧
      ¬ ((fun t ↦ σ t + c) =ᵐ[volume.restrict (Ioc 0 l)] σ) := by
  refine ⟨funext fun lam ↦ fundS_add_const hl.le hσ c ⟨hl.le, le_rfl⟩ lam,
    funext fun ν ↦ dirichletNormingConstant_add_const hl.le hσ c ν, fun hae ↦ ?_⟩
  have hint : IntervalIntegrable σ volume 0 l := intervalIntegrable_of_memLp hl.le hσ
  have hcongr : ∫ t in (0 : ℝ)..l, (σ t + c) = ∫ t in (0 : ℝ)..l, σ t := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [(ae_restrict_iff' measurableSet_Ioc).mp hae] with t ht htl
    exact ht (uIoc_of_le hl.le ▸ htl)
  rw [intervalIntegral.integral_add hint intervalIntegrable_const,
    intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hcongr
  have hlc : l * c = 0 := by linarith
  exact hc ((mul_eq_zero.mp hlc).resolve_left hl.ne')

/-- Sharpness counterexample at `σ = 0`: for any `l > 0` and `c ≠ 0`, the constant primitive
`fun _ ↦ c` and `0` share identical `fundS` at `x = l` and identical Dirichlet norming constants,
yet fail to agree almost everywhere on `(0, l]`, proving that neither the `+ c` gauge freedom nor
the equal-mean hypothesis can be omitted. -/
theorem not_ae_eq_const_shift_of_ne_zero {l : ℝ} (hl : 0 < l) {c : ℝ} (hc : c ≠ 0) :
    fundS l (fun _ ↦ c) l = fundS l 0 l ∧
      dirichletNormingConstant l (fun _ ↦ c) = dirichletNormingConstant l 0 ∧
      ¬ ((fun _ : ℝ ↦ c) =ᵐ[volume.restrict (Ioc 0 l)] (0 : ℝ → ℝ)) := by
  simpa using dirichlet_data_eq_not_ae_eq_of_ne_zero hl MemLp.zero hc

/-! ### Canonical Zero-Mean Dirichlet Potential Selector -/

/-- Canonical zero-mean Dirichlet potential reconstruction `ℛ_l(ν, β)`: when `0 < l` and there
exists `σ ∈ L²(0, l)` with `∫₀ˡ σ(t) dt = 0`, Dirichlet eigenvalue sequence `ν` on `(0, l)`, and
norming constants `β_σ(l, ν n) = β n` for all `n : ℕ`, selects such a zero-mean primitive;
otherwise returns `0`. -/
noncomputable def reconstructDirichletPotential (l : ℝ) (ν β : ℕ → ℝ) : ℝ → ℝ := by
  classical
  exact if h : 0 < l ∧ ∃ σ : ℝ → ℝ, MemLp σ 2 (volume.restrict (Ioc 0 l)) ∧
      ∫ t in (0 : ℝ)..l, σ t = 0 ∧ IsDirichletEigenvalueSeq l σ ν ∧
      ∀ n : ℕ, dirichletNormingConstant l σ (ν n) = β n then
    Classical.choose h.2
  else 0

theorem reconstructDirichletPotential_def (l : ℝ) (ν β : ℕ → ℝ) :
    reconstructDirichletPotential l ν β = by
      classical
      exact if h : 0 < l ∧ ∃ σ : ℝ → ℝ, MemLp σ 2 (volume.restrict (Ioc 0 l)) ∧
          ∫ t in (0 : ℝ)..l, σ t = 0 ∧ IsDirichletEigenvalueSeq l σ ν ∧
          ∀ n : ℕ, dirichletNormingConstant l σ (ν n) = β n then
        Classical.choose h.2
      else 0 := by
  rfl

/-- For nonpositive interval length `l ≤ 0`, `reconstructDirichletPotential l ν β` defaults to
`0`. -/
theorem reconstructDirichletPotential_of_nonpos {l : ℝ} (hl : l ≤ 0) (ν β : ℕ → ℝ) :
    reconstructDirichletPotential l ν β = 0 := by
  classical
  rw [reconstructDirichletPotential_def]
  split_ifs with h
  · exact absurd h.1 (not_lt_of_ge hl)
  · rfl

@[simp, grind =]
theorem reconstructDirichletPotential_zero_left (ν β : ℕ → ℝ) :
    reconstructDirichletPotential 0 ν β = 0 :=
  reconstructDirichletPotential_of_nonpos le_rfl ν β

/-- `reconstructDirichletPotential l ν β` belongs to `L²(0, l)` unconditionally for all `l`, `ν`,
and `β`. -/
theorem reconstructDirichletPotential_memLp (l : ℝ) (ν β : ℕ → ℝ) :
    MemLp (reconstructDirichletPotential l ν β) 2 (volume.restrict (Ioc 0 l)) := by
  classical
  rw [reconstructDirichletPotential_def]
  split_ifs with h
  · exact (Classical.choose_spec h.2).1
  · exact MemLp.zero

/-- `reconstructDirichletPotential l ν β` has zero integral over `[0, l]` unconditionally for all
`l`, `ν`, and `β`. -/
theorem reconstructDirichletPotential_integral_eq_zero (l : ℝ) (ν β : ℕ → ℝ) :
    ∫ t in (0 : ℝ)..l, reconstructDirichletPotential l ν β t = 0 := by
  classical
  rw [reconstructDirichletPotential_def]
  split_ifs with h
  · exact (Classical.choose_spec h.2).2.1
  · simp

/-- Whenever `l > 0`, `σ ∈ L²(0, l)`, and `ν` is a Dirichlet eigenvalue sequence of `σ` on
`(0, l)`, `reconstructDirichletPotential` applied to `(ν, n ↦ β_σ(l, ν n))` has Dirichlet
eigenvalue sequence `ν` on `(0, l)` and realizes every norming constant `β_σ(l, ν n)`. -/
theorem reconstructDirichletPotential_realizes_spec {l : ℝ} (hl : 0 < l) {σ : ℝ → ℝ}
    (hσ : MemLp σ 2 (volume.restrict (Ioc 0 l))) {ν : ℕ → ℝ}
    (hν : IsDirichletEigenvalueSeq l σ ν) :
    IsDirichletEigenvalueSeq l
      (reconstructDirichletPotential l ν (fun n ↦ dirichletNormingConstant l σ (ν n))) ν ∧
      ∀ n : ℕ, dirichletNormingConstant l
        (reconstructDirichletPotential l ν (fun n ↦ dirichletNormingConstant l σ (ν n)))
        (ν n) = dirichletNormingConstant l σ (ν n) := by
  classical
  have hcond : 0 < l ∧ ∃ σ' : ℝ → ℝ, MemLp σ' 2 (volume.restrict (Ioc 0 l)) ∧
      ∫ t in (0 : ℝ)..l, σ' t = 0 ∧ IsDirichletEigenvalueSeq l σ' ν ∧
      ∀ n : ℕ, dirichletNormingConstant l σ' (ν n) = dirichletNormingConstant l σ (ν n) :=
    ⟨hl, zeroMeanShift l σ, memLp_zeroMeanShift hσ, integral_zeroMeanShift_eq_zero hl hσ,
      hν.zeroMeanShift hl.le hσ, fun n ↦ dirichletNormingConstant_zeroMeanShift hl.le hσ (ν n)⟩
  simp only [reconstructDirichletPotential_def, hcond]
  exact (Classical.choose_spec hcond.2).2.2

/-- `reconstructDirichletPotential` preserves the Dirichlet eigenvalue sequence `ν` of any
`σ ∈ L²(0, l)` on `(0, l)` (`l > 0`). -/
theorem isDirichletEigenvalueSeq_reconstructDirichletPotential {l : ℝ} (hl : 0 < l)
    {σ : ℝ → ℝ} (hσ : MemLp σ 2 (volume.restrict (Ioc 0 l))) {ν : ℕ → ℝ}
    (hν : IsDirichletEigenvalueSeq l σ ν) :
    IsDirichletEigenvalueSeq l
      (reconstructDirichletPotential l ν (fun n ↦ dirichletNormingConstant l σ (ν n))) ν :=
  (reconstructDirichletPotential_realizes_spec hl hσ hν).1

/-- `reconstructDirichletPotential` realizes every Dirichlet norming constant `β_σ(l, ν n)` of
any `σ ∈ L²(0, l)` on `(0, l)` (`l > 0`). -/
theorem dirichletNormingConstant_reconstructDirichletPotential {l : ℝ} (hl : 0 < l)
    {σ : ℝ → ℝ} (hσ : MemLp σ 2 (volume.restrict (Ioc 0 l))) {ν : ℕ → ℝ}
    (hν : IsDirichletEigenvalueSeq l σ ν) (n : ℕ) :
    dirichletNormingConstant l
      (reconstructDirichletPotential l ν (fun n ↦ dirichletNormingConstant l σ (ν n))) (ν n) =
      dirichletNormingConstant l σ (ν n) :=
  (reconstructDirichletPotential_realizes_spec hl hσ hν).2 n

/-! ### Complex-Analytic Quotients and Sublinear Circle Liouville Helpers -/

private lemma differentiable_dslope_of_entire {f : ℂ → ℂ} (hf : Differentiable ℂ f) (c : ℂ) :
    Differentiable ℂ (dslope f c) :=
  differentiableOn_univ.mp
    ((Complex.differentiableOn_dslope Filter.univ_mem).mpr hf.differentiableOn)

private noncomputable def entireSimpleQuotient (f g : ℂ → ℂ) (z : ℂ) : ℂ := by
  classical
  exact if g z = 0 then deriv f z / deriv g z else f z / g z

private lemma entireSimpleQuotient_of_ne_zero {f g : ℂ → ℂ} {z : ℂ} (hz : g z ≠ 0) :
    entireSimpleQuotient f g z = f z / g z := by
  simp [entireSimpleQuotient, hz]

private lemma entireSimpleQuotient_mul_cancel {f g : ℂ → ℂ}
    (hzero : ∀ z : ℂ, g z = 0 → f z = 0) (z : ℂ) :
    entireSimpleQuotient f g z * g z = f z := by
  by_cases hz : g z = 0
  · simp [entireSimpleQuotient, hz, hzero z hz]
  · rw [entireSimpleQuotient_of_ne_zero hz, div_mul_cancel₀ _ hz]

private lemma differentiable_entireSimpleQuotient {f g : ℂ → ℂ}
    (hf : Differentiable ℂ f) (hg : Differentiable ℂ g)
    (hzero : ∀ z : ℂ, g z = 0 → f z = 0 ∧ deriv g z ≠ 0) :
    Differentiable ℂ (entireSimpleQuotient f g) := by
  intro z₀
  by_cases hg₀ : g z₀ = 0
  · obtain ⟨hf₀, hdg₀⟩ := hzero z₀ hg₀
    have hdf : Differentiable ℂ (dslope f z₀) := differentiable_dslope_of_entire hf z₀
    have hdg : Differentiable ℂ (dslope g z₀) := differentiable_dslope_of_entire hg z₀
    have hdg_z₀ : dslope g z₀ z₀ ≠ 0 := by rwa [dslope_same]
    have hopen : {z : ℂ | dslope g z₀ z ≠ 0} ∈ 𝓝 z₀ :=
      (hdg.continuous.isOpen_preimage _ isOpen_compl_singleton).mem_nhds hdg_z₀
    refine ((hdf z₀).fun_div (hdg z₀) hdg_z₀).congr_of_eventuallyEq ?_
    filter_upwards [hopen] with z hz
    by_cases hzz : z = z₀
    · subst hzz
      simp [entireSimpleQuotient, hg₀, dslope_same]
    · have hgz_eq : g z = (z - z₀) * dslope g z₀ z := by
        simpa [smul_eq_mul] using (sub_smul_dslope_of_zero hg₀ z).symm
      have hfz_eq : f z = (z - z₀) * dslope f z₀ z := by
        simpa [smul_eq_mul] using (sub_smul_dslope_of_zero hf₀ z).symm
      have hgz_ne : g z ≠ 0 := by
        rw [hgz_eq]
        exact mul_ne_zero (sub_ne_zero.mpr hzz) hz
      rw [entireSimpleQuotient_of_ne_zero hgz_ne, hfz_eq, hgz_eq,
        mul_div_mul_left _ _ (sub_ne_zero.mpr hzz)]
  · have hopen : {z : ℂ | g z ≠ 0} ∈ 𝓝 z₀ :=
      (hg.continuous.isOpen_preimage _ isOpen_compl_singleton).mem_nhds hg₀
    refine ((hf z₀).fun_div (hg z₀) hg₀).congr_of_eventuallyEq ?_
    filter_upwards [hopen] with z hz
    exact entireSimpleQuotient_of_ne_zero hz

private lemma eq_const_of_littleO_radius_on_spheres {F : ℂ → ℂ} (hF : Differentiable ℂ F)
    {r b : ℕ → ℝ} (hr : Tendsto r atTop atTop)
    (hb : Tendsto (fun N ↦ b N / r N) atTop (𝓝 0))
    (hsph : ∀ᶠ N in atTop, ∀ z ∈ Metric.sphere (0 : ℂ) (r N), ‖F z‖ ≤ b N) :
    ∀ z : ℂ, F z = F 0 := by
  let Q : ℂ → ℂ := dslope F 0
  have hQ : Differentiable ℂ Q := differentiable_dslope_of_entire hF 0
  have hlim : Tendsto (fun N ↦ (b N + ‖F 0‖) / r N) atTop (𝓝 0) := by
    have h1 : Tendsto (fun N ↦ b N / r N + ‖F 0‖ / r N) atTop (𝓝 (0 + 0)) :=
      hb.add (tendsto_const_nhds.div_atTop hr)
    simpa [add_div] using h1
  intro z₀
  have hQz₀_le : ‖Q z₀‖ ≤ 0 := by
    refine ge_of_tendsto hlim ?_
    filter_upwards [hr.eventually_gt_atTop (max ‖z₀‖ 1), hsph] with N hN hNsph
    have hrN_pos : 0 < r N := lt_of_lt_of_le zero_lt_one ((le_max_right _ _).trans hN.le)
    have hz₀_lt : ‖z₀‖ < r N := lt_of_le_of_lt (le_max_left _ _) hN
    refine Complex.norm_le_of_forall_mem_frontier_norm_le
      (Metric.isBounded_ball (x := (0 : ℂ)) (r := r N))
      hQ.differentiableOn.diffContOnCl (fun w hw ↦ ?_)
      (subset_closure (by simpa [Metric.mem_ball, dist_zero_right] using hz₀_lt))
    have hw_sph : w ∈ Metric.sphere (0 : ℂ) (r N) := Metric.frontier_ball_subset_sphere hw
    have hw_norm : ‖w‖ = r N := by simpa [Metric.mem_sphere, dist_zero_right] using hw_sph
    have hw_ne : w ≠ 0 := by rintro rfl; simp at hw_norm; linarith
    have hQw : Q w = (F w - F 0) / w := by
      simp [Q, dslope_of_ne _ hw_ne, slope_def_field, div_eq_inv_mul]
    rw [hQw, norm_div, hw_norm]
    exact div_le_div_of_nonneg_right
      (by linarith [norm_sub_le (F w) (F 0), hNsph w hw_sph]) hrN_pos.le
  have hQ0 : Q z₀ = 0 := norm_le_zero_iff.mp hQz₀_le
  have hsub := sub_smul_dslope F 0 z₀
  simp only [sub_zero, hQ0, smul_zero, Q] at hsub
  exact sub_eq_zero.mp hsub.symm

private lemma exists_complex_sq_eq (z : ℂ) : ∃ ρ : ℂ, ρ ^ 2 = z := by
  by_cases hz : z = 0
  · exact ⟨0, by simp [hz]⟩
  · exact ⟨Complex.exp (Complex.log z / 2),
      by rw [sq, ← Complex.exp_add, add_halves, Complex.exp_log hz]⟩

private lemma exists_sq_eq_of_mem_sphere {R : ℝ} (hR : 0 ≤ R) {z : ℂ}
    (hz : z ∈ Metric.sphere (0 : ℂ) (R ^ 2)) :
    ∃ ρ : ℂ, ρ ^ 2 = z ∧ ‖ρ‖ = R := by
  obtain ⟨ρ, rfl⟩ := exists_complex_sq_eq z
  have hsq : ‖ρ‖ ^ 2 = R ^ 2 := by
    simpa [Metric.mem_sphere, dist_zero_right, norm_pow] using hz
  exact ⟨ρ, rfl, by nlinarith [norm_nonneg ρ, hR]⟩

private lemma norm_complex_sin_le_exp_im (z : ℂ) : ‖Complex.sin z‖ ≤ Real.exp |z.im| := by
  have h1 : ‖Complex.exp (z * Complex.I)‖ ≤ Real.exp |z.im| := by
    rw [Complex.norm_exp, Complex.mul_I_re]; exact Real.exp_le_exp.mpr (neg_le_abs z.im)
  have h2 : ‖Complex.exp (-z * Complex.I)‖ ≤ Real.exp |z.im| := by
    rw [Complex.norm_exp, neg_mul, Complex.neg_re, Complex.mul_I_re, neg_neg]
    exact Real.exp_le_exp.mpr (le_abs_self z.im)
  rw [Complex.sin, norm_div, norm_mul, Complex.norm_I, mul_one, Complex.norm_ofNat]
  linarith [norm_sub_le (Complex.exp (-z * Complex.I)) (Complex.exp (z * Complex.I))]

private lemma norm_complex_cos_le_exp_im (z : ℂ) : ‖Complex.cos z‖ ≤ Real.exp |z.im| := by
  have h1 : ‖Complex.exp (z * Complex.I)‖ ≤ Real.exp |z.im| := by
    rw [Complex.norm_exp, Complex.mul_I_re]; exact Real.exp_le_exp.mpr (neg_le_abs z.im)
  have h2 : ‖Complex.exp (-z * Complex.I)‖ ≤ Real.exp |z.im| := by
    rw [Complex.norm_exp, neg_mul, Complex.neg_re, Complex.mul_I_re, neg_neg]
    exact Real.exp_le_exp.mpr (le_abs_self z.im)
  rw [Complex.cos, norm_div, Complex.norm_ofNat]
  linarith [norm_add_le (Complex.exp (z * Complex.I)) (Complex.exp (-z * Complex.I))]

private lemma im_mul_ofReal_abs {a : ℝ} (ha : 0 ≤ a) (ρ : ℂ) :
    |(ρ * (a : ℂ)).im| = a * |ρ.im| := by
  rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add,
    abs_mul, abs_of_nonneg ha, mul_comm]

/-! ### Zero-Division Wronskian ODE Cancellation and Transfer-Matrix Uniqueness -/

private lemma real_ibp_eq_sub {l : ℝ} {f g f' g' : ℝ → ℝ} (hl : 0 ≤ l)
    (hf' : IntervalIntegrable f' volume 0 l) (hg' : IntervalIntegrable g' volume 0 l)
    (hf : ∀ x ∈ Icc 0 l, f x = f 0 + ∫ t in (0 : ℝ)..x, f' t)
    (hg : ∀ x ∈ Icc 0 l, g x = g 0 + ∫ t in (0 : ℝ)..x, g' t)
    {x : ℝ} (hx : x ∈ Icc 0 l) :
    ∫ t in (0 : ℝ)..x, (f' t * g t + f t * g' t) = f x * g x - f 0 * g 0 := by
  let F (t : ℝ) : ℝ := f 0 + ∫ s in (0 : ℝ)..t, f' s
  let G (t : ℝ) : ℝ := g 0 + ∫ s in (0 : ℝ)..t, g' s
  have hsub : uIcc 0 x ⊆ uIcc 0 l := uIcc_subset_uIcc_left (uIcc_of_le hl ▸ hx)
  have hF_ac : AbsolutelyContinuousOnInterval F 0 x :=
    ((LipschitzWith.const (f 0)).lipschitzOnWith.absolutelyContinuousOnInterval).add
      ((hf'.mono_set hsub).absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc)
  have hG_ac : AbsolutelyContinuousOnInterval G 0 x :=
    ((LipschitzWith.const (g 0)).lipschitzOnWith.absolutelyContinuousOnInterval).add
      ((hg'.mono_set hsub).absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc)
  have hprod := hF_ac.integral_deriv_mul_eq_sub hG_ac
  have hF0 : F 0 = f 0 := by simp [F]
  have hG0 : G 0 = g 0 := by simp [G]
  rw [hF0, hG0] at hprod
  dsimp only [F, G] at hprod
  rw [(hf x hx).symm, (hg x hx).symm] at hprod
  rw [← hprod]
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [(hf'.mono_set hsub).ae_hasDerivAt_integral,
    (hg'.mono_set hsub).ae_hasDerivAt_integral] with t hFt hGt ht
  have ht_u : t ∈ uIcc 0 x := uIoc_subset_uIcc ht
  have ht_I : t ∈ Icc 0 l := uIcc_of_le hl ▸ hsub ht_u
  rw [((hFt ht_u 0 left_mem_uIcc).const_add (f 0)).deriv,
    ((hGt ht_u 0 left_mem_uIcc).const_add (g 0)).deriv, (hf t ht_I).symm, (hg t ht_I).symm]

private lemma ae_eq_zero_of_forall_intervalIntegral_eq_zero {l : ℝ} (hl : 0 < l) {f : ℝ → ℝ}
    (hf : IntervalIntegrable f volume 0 l)
    (h0 : ∀ x ∈ Icc 0 l, ∫ t in (0 : ℝ)..x, f t = 0) :
    f =ᵐ[volume.restrict (Ioc 0 l)] 0 := by
  have hne_l : ∀ᵐ t ∂volume, t ≠ l := by simp [ae_iff]
  rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioc]
  filter_upwards [hf.ae_hasDerivAt_integral, hne_l] with t hderiv htl ht
  have ht_oo : t ∈ Ioo 0 l := ⟨ht.1, lt_of_le_of_ne ht.2 htl⟩
  have ht_u : t ∈ uIcc 0 l := uIcc_of_le hl.le ▸ Ioo_subset_Icc_self ht_oo
  have hd1 : HasDerivAt (fun x ↦ ∫ s in (0 : ℝ)..x, f s) (f t) t := hderiv ht_u 0 left_mem_uIcc
  have hd0 : HasDerivAt (fun x ↦ ∫ s in (0 : ℝ)..x, f s) 0 t := by
    refine (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds ht_oo.1 ht_oo.2] with x hx
    exact h0 x (Ioo_subset_Icc_self hx)
  exact hd1.unique hd0

private lemma real_sol_integral_at_zero {l : ℝ} (hl : 0 ≤ l) {σ : ℝ → ℝ}
    (hσ : MemLp σ 2 (volume.restrict (Ioc 0 l))) {y yQ : ℝ → ℂ}
    (hsol : IsSturmLiouvilleSol l σ 0 y yQ) :
    IntervalIntegrable (fun t ↦ σ t * (y t).re + (yQ t).re) volume 0 l ∧
      IntervalIntegrable (fun t ↦ -(σ t * (yQ t).re + (σ t) ^ 2 * (y t).re)) volume 0 l ∧
      (∀ x ∈ Icc 0 l, (y x).re = (y 0).re +
        ∫ t in (0 : ℝ)..x, (σ t * (y t).re + (yQ t).re)) ∧
      (∀ x ∈ Icc 0 l, (yQ x).re = (yQ 0).re +
        ∫ t in (0 : ℝ)..x, -(σ t * (yQ t).re + (σ t) ^ 2 * (y t).re)) := by
  have hd1 : IntervalIntegrable (fun t ↦ Complex.reCLM ((σ t : ℂ) * y t + yQ t)) volume 0 l :=
    ⟨Complex.reCLM.integrable_comp (hsol.intervalIntegrable_drift hσ).1,
      Complex.reCLM.integrable_comp (hsol.intervalIntegrable_drift hσ).2⟩
  have hd20 : IntervalIntegrable
      (fun t ↦ Complex.reCLM ((σ t : ℂ) * yQ t + ((σ t : ℂ) ^ 2 + 0) * y t)) volume 0 l :=
    ⟨Complex.reCLM.integrable_comp (hsol.intervalIntegrable_quasiDrift hσ).1,
      Complex.reCLM.integrable_comp (hsol.intervalIntegrable_quasiDrift hσ).2⟩
  have hd2 := hd20.neg
  have heq1 : ∀ t ∈ uIcc 0 l,
      Complex.reCLM ((σ t : ℂ) * y t + yQ t) = σ t * (y t).re + (yQ t).re := fun t _ ↦ by
    simp [Complex.mul_re]
  have heq2 : ∀ t ∈ uIcc 0 l,
      -(Complex.reCLM ((σ t : ℂ) * yQ t + ((σ t : ℂ) ^ 2 + 0) * y t)) =
        -(σ t * (yQ t).re + (σ t) ^ 2 * (y t).re) := fun t _ ↦ by
    have hsq : ((σ t : ℂ) ^ 2).re = (σ t) ^ 2 ∧ ((σ t : ℂ) ^ 2).im = 0 := by
      rw [← Complex.ofReal_pow]; exact ⟨Complex.ofReal_re _, Complex.ofReal_im _⟩
    simp [Complex.mul_re, hsq.1, hsq.2]
  have hi1 : IntervalIntegrable (fun t ↦ σ t * (y t).re + (yQ t).re) volume 0 l :=
    hd1.congr fun t ht ↦ heq1 t (uIoc_subset_uIcc ht)
  have hi2 : IntervalIntegrable (fun t ↦ -(σ t * (yQ t).re + (σ t) ^ 2 * (y t).re)) volume 0 l :=
    hd2.congr fun t ht ↦ heq2 t (uIoc_subset_uIcc ht)
  refine ⟨hi1, hi2, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · have hsub := uIcc_subset_uIcc_left (uIcc_of_le hl ▸ hx)
    have h := congrArg Complex.reCLM (hsol.eq_add_integral hx)
    rw [map_add, ← Complex.reCLM.intervalIntegral_comp_comm
      ((hsol.intervalIntegrable_drift hσ).mono_set hsub)] at h
    exact h.trans (congrArg ((y 0).re + ·)
      (intervalIntegral.integral_congr fun t ht ↦ heq1 t (hsub ht)))
  · have hsub := uIcc_subset_uIcc_left (uIcc_of_le hl ▸ hx)
    have h := congrArg Complex.reCLM (hsol.quasi_eq_sub_integral hx)
    rw [map_sub, ← Complex.reCLM.intervalIntegral_comp_comm
      ((hsol.intervalIntegrable_quasiDrift hσ).mono_set hsub), sub_eq_add_neg,
      ← intervalIntegral.integral_neg] at h
    exact h.trans (congrArg ((yQ 0).re + ·)
      (intervalIntegral.integral_congr fun t ht ↦ heq2 t (hsub ht)))

private lemma ae_eq_of_fundC_and_fundS_eq_at_zero {l : ℝ} (hl : 0 < l) {σ₁ σ₂ : ℝ → ℝ}
    (hσ₁ : MemLp σ₁ 2 (volume.restrict (Ioc 0 l)))
    (hσ₂ : MemLp σ₂ 2 (volume.restrict (Ioc 0 l)))
    (hC : ∀ x ∈ Icc 0 l, fundC l σ₁ x 0 = fundC l σ₂ x 0)
    (hS : ∀ x ∈ Icc 0 l, fundS l σ₁ x 0 = fundS l σ₂ x 0) :
    σ₁ =ᵐ[volume.restrict (Ioc 0 l)] σ₂ := by
  have hcSol₁ := isSturmLiouvilleSol_fundC hl.le hσ₁ 0
  have hcSol₂ := isSturmLiouvilleSol_fundC hl.le hσ₂ 0
  have hsSol₁ := isSturmLiouvilleSol_fundS hl.le hσ₁ 0
  have hsSol₂ := isSturmLiouvilleSol_fundS hl.le hσ₂ 0
  let c (t : ℝ) : ℝ := (fundC l σ₂ t 0).re
  let s (t : ℝ) : ℝ := (fundS l σ₂ t 0).re
  let cQ₁ (t : ℝ) : ℝ := (fundCQuasi l σ₁ t 0).re
  let cQ₂ (t : ℝ) : ℝ := (fundCQuasi l σ₂ t 0).re
  let sQ₁ (t : ℝ) : ℝ := (fundSQuasi l σ₁ t 0).re
  let sQ₂ (t : ℝ) : ℝ := (fundSQuasi l σ₂ t 0).re
  have hc_re : ∀ t ∈ Icc 0 l, (fundC l σ₁ t 0).re = c t := fun t ht ↦ congrArg Complex.re (hC t ht)
  have hs_re : ∀ t ∈ Icc 0 l, (fundS l σ₁ t 0).re = s t := fun t ht ↦ congrArg Complex.re (hS t ht)
  have hwron : ∀ t ∈ Icc 0 l, c t * sQ₂ t - cQ₂ t * s t = 1 := fun t ht ↦ by
    have hw := congrArg Complex.re (fund_wronskian_eq_one hl.le hσ₂ ht (0 : ℝ))
    have hi1 := fundC_im_eq_zero hl.le hσ₂ ht 0
    have hi2 := fundSQuasi_im_eq_zero hl.le hσ₂ ht 0
    have hi3 := fundCQuasi_im_eq_zero hl.le hσ₂ ht 0
    have hi4 := fundS_im_eq_zero hl.le hσ₂ ht 0
    dsimp only [c, s, cQ₂, sQ₂]
    rw [Complex.ofReal_zero] at hw hi1 hi2 hi3 hi4
    simp only [Complex.sub_re, Complex.mul_re, hi1, hi2, hi3, hi4,
      mul_zero, sub_zero, Complex.one_re] at hw
    exact hw
  obtain ⟨hic₁, hicQ₁, heqc₁, heqcQ₁⟩ := real_sol_integral_at_zero hl.le hσ₁ hcSol₁
  obtain ⟨hic₂, hicQ₂, heqc₂, heqcQ₂⟩ := real_sol_integral_at_zero hl.le hσ₂ hcSol₂
  obtain ⟨his₁, hisQ₁, heqs₁, heqsQ₁⟩ := real_sol_integral_at_zero hl.le hσ₁ hsSol₁
  obtain ⟨his₂, hisQ₂, heqs₂, heqsQ₂⟩ := real_sol_integral_at_zero hl.le hσ₂ hsSol₂
  have hc_diff_int : ∀ x ∈ Icc 0 l,
      ∫ t in (0 : ℝ)..x, ((σ₁ t - σ₂ t) * c t + (cQ₁ t - cQ₂ t)) = 0 := fun x hx ↦ by
    have hsub := uIcc_subset_uIcc_left (uIcc_of_le hl.le ▸ hx)
    have h1 := heqc₁ x hx
    have h2 := heqc₂ x hx
    simp only [hc_re x hx, fundC_zero, Complex.one_re] at h1 h2
    have hsub_i := intervalIntegral.integral_sub (hic₁.mono_set hsub) (hic₂.mono_set hsub)
    have hcongr : ∫ t in (0 : ℝ)..x,
        ((σ₁ t * (fundC l σ₁ t 0).re + cQ₁ t) - (σ₂ t * c t + cQ₂ t)) =
        ∫ t in (0 : ℝ)..x, ((σ₁ t - σ₂ t) * c t + (cQ₁ t - cQ₂ t)) :=
      intervalIntegral.integral_congr fun t ht ↦ by
        rw [hc_re t (uIcc_of_le hl.le ▸ hsub ht)]; ring
    linarith [hsub_i.symm.trans hcongr]
  have hs_diff_int : ∀ x ∈ Icc 0 l,
      ∫ t in (0 : ℝ)..x, ((σ₁ t - σ₂ t) * s t + (sQ₁ t - sQ₂ t)) = 0 := fun x hx ↦ by
    have hsub := uIcc_subset_uIcc_left (uIcc_of_le hl.le ▸ hx)
    have h1 := heqs₁ x hx
    have h2 := heqs₂ x hx
    simp only [hs_re x hx, fundS_zero, Complex.zero_re, zero_add] at h1 h2
    have hsub_i := intervalIntegral.integral_sub (his₁.mono_set hsub) (his₂.mono_set hsub)
    have hcongr : ∫ t in (0 : ℝ)..x,
        ((σ₁ t * (fundS l σ₁ t 0).re + sQ₁ t) - (σ₂ t * s t + sQ₂ t)) =
        ∫ t in (0 : ℝ)..x, ((σ₁ t - σ₂ t) * s t + (sQ₁ t - sQ₂ t)) :=
      intervalIntegral.integral_congr fun t ht ↦ by
        rw [hs_re t (uIcc_of_le hl.le ▸ hsub ht)]; ring
    linarith [hsub_i.symm.trans hcongr]
  have hic_diff : IntervalIntegrable (fun t ↦ (σ₁ t - σ₂ t) * c t + (cQ₁ t - cQ₂ t))
      volume 0 l := (hic₁.sub hic₂).congr fun t ht ↦ by
    rw [hc_re t (uIcc_of_le hl.le ▸ uIoc_subset_uIcc ht)]; ring
  have his_diff : IntervalIntegrable (fun t ↦ (σ₁ t - σ₂ t) * s t + (sQ₁ t - sQ₂ t))
      volume 0 l := (his₁.sub his₂).congr fun t ht ↦ by
    rw [hs_re t (uIcc_of_le hl.le ▸ uIoc_subset_uIcc ht)]; ring
  have hae_c := ae_eq_zero_of_forall_intervalIntegral_eq_zero hl hic_diff hc_diff_int
  have hae_s := ae_eq_zero_of_forall_intervalIntegral_eq_zero hl his_diff hs_diff_int
  let dcQ (t : ℝ) : ℝ := cQ₁ t - cQ₂ t
  let dsQ (t : ℝ) : ℝ := sQ₁ t - sQ₂ t
  let dcQ' (t : ℝ) : ℝ := -(σ₁ t * cQ₁ t + (σ₁ t) ^ 2 * (fundC l σ₁ t 0).re) -
    (-(σ₂ t * cQ₂ t + (σ₂ t) ^ 2 * c t))
  let dsQ' (t : ℝ) : ℝ := -(σ₁ t * sQ₁ t + (σ₁ t) ^ 2 * (fundS l σ₁ t 0).re) -
    (-(σ₂ t * sQ₂ t + (σ₂ t) ^ 2 * s t))
  have hidcQ' : IntervalIntegrable dcQ' volume 0 l := hicQ₁.sub hicQ₂
  have hidsQ' : IntervalIntegrable dsQ' volume 0 l := hisQ₁.sub hisQ₂
  have hdcQ_eq : ∀ x ∈ Icc 0 l, dcQ x = dcQ 0 + ∫ t in (0 : ℝ)..x, dcQ' t := fun x hx ↦ by
    have hsub := uIcc_subset_uIcc_left (uIcc_of_le hl.le ▸ hx)
    dsimp only [dcQ, dcQ', cQ₁, cQ₂, c]
    rw [heqcQ₁ x hx, heqcQ₂ x hx, add_sub_add_comm, intervalIntegral.integral_sub
      (hicQ₁.mono_set hsub) (hicQ₂.mono_set hsub)]
  have hdsQ_eq : ∀ x ∈ Icc 0 l, dsQ x = dsQ 0 + ∫ t in (0 : ℝ)..x, dsQ' t := fun x hx ↦ by
    have hsub := uIcc_subset_uIcc_left (uIcc_of_le hl.le ▸ hx)
    dsimp only [dsQ, dsQ', sQ₁, sQ₂, s]
    rw [heqsQ₁ x hx, heqsQ₂ x hx, add_sub_add_comm, intervalIntegral.integral_sub
      (hisQ₁.mono_set hsub) (hisQ₂.mono_set hsub)]
  let g (x : ℝ) : ℝ := dsQ x * cQ₂ x - dcQ x * sQ₂ x
  have hg_eq_zero : ∀ x ∈ Icc 0 l, g x = 0 := fun x hx ↦ by
    let cQ₂' (t : ℝ) : ℝ := -(σ₂ t * cQ₂ t + (σ₂ t) ^ 2 * c t)
    let sQ₂' (t : ℝ) : ℝ := -(σ₂ t * sQ₂ t + (σ₂ t) ^ 2 * s t)
    have hicQ₂' : IntervalIntegrable cQ₂' volume 0 l := hicQ₂
    have hisQ₂' : IntervalIntegrable sQ₂' volume 0 l := hisQ₂
    have heqcQ₂' : ∀ y ∈ Icc 0 l, cQ₂ y = cQ₂ 0 + ∫ t in (0 : ℝ)..y, cQ₂' t := heqcQ₂
    have heqsQ₂' : ∀ y ∈ Icc 0 l, sQ₂ y = sQ₂ 0 + ∫ t in (0 : ℝ)..y, sQ₂' t := heqsQ₂
    have hp1 := real_ibp_eq_sub hl.le hidsQ' hicQ₂' hdsQ_eq heqcQ₂' hx
    have hp2 := real_ibp_eq_sub hl.le hidcQ' hisQ₂' hdcQ_eq heqsQ₂' hx
    have hg0 : dsQ 0 = 0 ∧ dcQ 0 = 0 := by simp [dsQ, dcQ, sQ₁, sQ₂, cQ₁, cQ₂]
    have hsub := uIcc_subset_uIcc_left (uIcc_of_le hl.le ▸ hx)
    have hdsQ_c : ContinuousOn dsQ (uIcc 0 l) := uIcc_of_le hl.le ▸
      ((Complex.continuous_re.comp_continuousOn hsSol₁.continuousOn_quasi).sub
        (Complex.continuous_re.comp_continuousOn hsSol₂.continuousOn_quasi))
    have hdcQ_c : ContinuousOn dcQ (uIcc 0 l) := uIcc_of_le hl.le ▸
      ((Complex.continuous_re.comp_continuousOn hcSol₁.continuousOn_quasi).sub
        (Complex.continuous_re.comp_continuousOn hcSol₂.continuousOn_quasi))
    have hcQ₂_c : ContinuousOn cQ₂ (uIcc 0 l) := uIcc_of_le hl.le ▸
      (Complex.continuous_re.comp_continuousOn hcSol₂.continuousOn_quasi)
    have hsQ₂_c : ContinuousOn sQ₂ (uIcc 0 l) := uIcc_of_le hl.le ▸
      (Complex.continuous_re.comp_continuousOn hsSol₂.continuousOn_quasi)
    have hip1 := ((hidsQ'.mul_continuousOn hcQ₂_c).add
      (hicQ₂'.continuousOn_mul hdsQ_c)).mono_set hsub
    have hip2 := ((hidcQ'.mul_continuousOn hsQ₂_c).add
      (hisQ₂'.continuousOn_mul hdcQ_c)).mono_set hsub
    have hdiff : (∫ t in (0 : ℝ)..x,
        ((dsQ' t * cQ₂ t + dsQ t * cQ₂' t) - (dcQ' t * sQ₂ t + dcQ t * sQ₂' t))) =
        (dsQ x * cQ₂ x - dsQ 0 * cQ₂ 0) - (dcQ x * sQ₂ x - dcQ 0 * sQ₂ 0) := by
      rw [intervalIntegral.integral_sub hip1 hip2, hp1, hp2]
    simp only [hg0.1, hg0.2, zero_mul, sub_zero] at hdiff
    have hint0 : ∫ t in (0 : ℝ)..x,
        ((dsQ' t * cQ₂ t + dsQ t * cQ₂' t) - (dcQ' t * sQ₂ t + dcQ t * sQ₂' t)) = 0 := by
      refine (intervalIntegral.integral_congr_ae ?_).trans intervalIntegral.integral_zero
      filter_upwards [(ae_restrict_iff' measurableSet_Ioc).mp hae_c,
        (ae_restrict_iff' measurableSet_Ioc).mp hae_s] with t htc hts ht
      have ht_oc : t ∈ Ioc 0 l := Ioc_subset_Ioc_right hx.2 (uIoc_of_le hx.1 ▸ ht)
      have ht_cc : t ∈ Icc 0 l := Ioc_subset_Icc_self ht_oc
      have hc1 : cQ₁ t = cQ₂ t - (σ₁ t - σ₂ t) * c t := by
        have := htc ht_oc; dsimp at this; linarith
      have hs1 : sQ₁ t = sQ₂ t - (σ₁ t - σ₂ t) * s t := by
        have := hts ht_oc; dsimp at this; linarith
      dsimp only [dsQ', dcQ', dsQ, dcQ, cQ₂', sQ₂']
      rw [hc_re t ht_cc, hs_re t ht_cc, hc1, hs1]
      ring
    dsimp only [g]
    linarith [hdiff.symm.trans hint0]
  rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioc]
  filter_upwards [(ae_restrict_iff' measurableSet_Ioc).mp hae_c,
    (ae_restrict_iff' measurableSet_Ioc).mp hae_s] with t htc hts ht
  have ht_cc : t ∈ Icc 0 l := Ioc_subset_Icc_self ht
  have hc1 : dcQ t = -(σ₁ t - σ₂ t) * c t := by
    have := htc ht; dsimp [dcQ] at this ⊢; linarith
  have hs1 : dsQ t = -(σ₁ t - σ₂ t) * s t := by
    have := hts ht; dsimp [dsQ] at this ⊢; linarith
  have hg_t : g t = (σ₁ t - σ₂ t) * (c t * sQ₂ t - cQ₂ t * s t) := by
    dsimp only [g]; rw [hc1, hs1]; ring
  rw [hg_eq_zero t ht_cc, hwron t ht_cc, mul_one] at hg_t
  linarith

private lemma timeRev_fundS_basis_decomp {l : ℝ} (hl : 0 ≤ l) {σ : ℝ → ℝ}
    (hσ : MemLp σ 2 (volume.restrict (Ioc 0 l))) {x : ℝ} (hx : x ∈ Icc 0 l) (lam : ℂ) :
    fundS l (timeRevPotential l σ) (l - x) lam =
      fundS l σ l lam * fundC l σ x lam - fundC l σ l lam * fundS l σ x lam ∧
    -fundSQuasi l (timeRevPotential l σ) (l - x) lam =
      fundS l σ l lam * fundCQuasi l σ x lam - fundC l σ l lam * fundSQuasi l σ x lam := by
  let σr := timeRevPotential l σ
  have hσr : MemLp σr 2 (volume.restrict (Ioc 0 l)) := memLp_timeRevPotential hl hσ
  have hsol : IsSturmLiouvilleSol l σ lam
      (fun t ↦ fundS l σr (l - t) lam) (fun t ↦ -fundSQuasi l σr (l - t) lam) := by
    simpa only [σr, timeRevPotential_timeRevPotential] using
      (isSturmLiouvilleSol_fundS hl hσr lam).timeRev hσr
  have hy0 : fundS l σr (l - 0) lam = fundS l σ l lam := by
    rw [sub_zero]; exact fundS_timeRevPotential_end hl hσ lam
  have hyQ0 : -fundSQuasi l σr (l - 0) lam = -fundC l σ l lam := by
    rw [sub_zero, ← fundC_eq_fundSQuasi_timeRevPotential hl hσ lam]
  have h1 := eq_linear_comb_of_isSturmLiouvilleSol hσ hsol hx
  have h2 := quasi_eq_linear_comb_of_isSturmLiouvilleSol hσ hsol hx
  rw [hy0, hyQ0] at h1 h2
  exact ⟨by linear_combination h1, by linear_combination h2⟩

private noncomputable abbrev circleRadiusRho (l : ℝ) (N : ℕ) : ℝ :=
  ((N : ℝ) + 1 / 2) * Real.pi / l

private noncomputable abbrev circleRadiusLam (l : ℝ) (N : ℕ) : ℝ :=
  circleRadiusRho l N ^ 2

private lemma circleRadiusRho_pos {l : ℝ} (hl : 0 < l) (N : ℕ) :
    0 < circleRadiusRho l N := by
  dsimp [circleRadiusRho]; positivity

private lemma tendsto_circleRadiusRho_atTop {l : ℝ} (hl : 0 < l) :
    Tendsto (circleRadiusRho l) atTop atTop :=
  ((tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).atTop_mul_const
    Real.pi_pos).atTop_mul_const (inv_pos.mpr hl)

private lemma tendsto_circleRadiusLam_atTop {l : ℝ} (hl : 0 < l) :
    Tendsto (circleRadiusLam l) atTop atTop :=
  (Filter.tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp (tendsto_circleRadiusRho_atTop hl)

private lemma circleRadiusLam_mem_sphere (l : ℝ) (N : ℕ) :
    (circleRadiusLam l N : ℂ) ∈ Metric.sphere (0 : ℂ) (circleRadiusLam l N) := by
  rw [Metric.mem_sphere, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]

private lemma transfer_entries_sphere_bounds {l : ℝ} (hl : 0 < l) {σ₁ σ₂ : ℝ → ℝ}
    (hσ₁ : MemLp σ₁ 2 (volume.restrict (Ioc 0 l)))
    (hσ₂ : MemLp σ₂ 2 (volume.restrict (Ioc 0 l)))
    (hC_end : ∀ lam : ℂ, fundC l σ₁ l lam = fundC l σ₂ l lam)
    (hS_end : ∀ lam : ℂ, fundS l σ₁ l lam = fundS l σ₂ l lam)
    {x : ℝ} (hx : x ∈ Icc 0 l) :
    let P₁₂ (lam : ℂ) : ℂ :=
      fundS l σ₁ x lam * fundC l σ₂ x lam - fundC l σ₁ x lam * fundS l σ₂ x lam
    let P₁₁ (lam : ℂ) : ℂ :=
      fundC l σ₁ x lam * fundSQuasi l σ₂ x lam - fundS l σ₁ x lam * fundCQuasi l σ₂ x lam
    ∀ᶠ N in atTop,
      fundS l σ₁ l (circleRadiusLam l N) ≠ 0 ∧
      ∀ z ∈ Metric.sphere (0 : ℂ) (circleRadiusLam l N),
        ‖P₁₂ z‖ ≤ 128 / circleRadiusRho l N ∧ ‖P₁₁ z‖ ≤ 128 := by
  let σr₁ := timeRevPotential l σ₁
  let σr₂ := timeRevPotential l σ₂
  have hσr₁ : MemLp σr₁ 2 (volume.restrict (Ioc 0 l)) := memLp_timeRevPotential hl.le hσ₁
  have hσr₂ : MemLp σr₂ 2 (volume.restrict (Ioc 0 l)) := memLp_timeRevPotential hl.le hσ₂
  have hsub_x : l - x ∈ Icc 0 l := ⟨sub_nonneg.mpr hx.2, sub_le_self l hx.1⟩
  let P₁₂ (lam : ℂ) : ℂ :=
    fundS l σ₁ x lam * fundC l σ₂ x lam - fundC l σ₁ x lam * fundS l σ₂ x lam
  let P₁₁ (lam : ℂ) : ℂ :=
    fundC l σ₁ x lam * fundSQuasi l σ₂ x lam - fundS l σ₁ x lam * fundCQuasi l σ₂ x lam
  obtain ⟨R₀, _, hcirc⟩ := norm_mul_fundS_end_ge_exp_im_on_circle hl hσ₁
  obtain ⟨R₁, _, ho_s1⟩ := fundS_and_quasi_littleO_exp_im hl.le hσ₁ (by norm_num : (0 : ℝ) < 1)
  obtain ⟨R₂, _, ho_s2⟩ := fundS_and_quasi_littleO_exp_im hl.le hσ₂ (by norm_num : (0 : ℝ) < 1)
  obtain ⟨R₃, _, ho_r1⟩ := fundS_and_quasi_littleO_exp_im hl.le hσr₁ (by norm_num : (0 : ℝ) < 1)
  obtain ⟨R₄, _, ho_r2⟩ := fundS_and_quasi_littleO_exp_im hl.le hσr₂ (by norm_num : (0 : ℝ) < 1)
  filter_upwards [eventually_ge_atTop 1,
    (tendsto_circleRadiusRho_atTop hl).eventually_ge_atTop
      (max R₀ (max (max R₁ R₂) (max R₃ R₄)))] with N hN1 hRN
  have hR_pos : 0 < circleRadiusRho l N := circleRadiusRho_pos hl N
  have h_on_sph : ∀ z ∈ Metric.sphere (0 : ℂ) (circleRadiusLam l N),
      fundS l σ₁ l z ≠ 0 ∧ ‖P₁₂ z‖ ≤ 128 / circleRadiusRho l N ∧ ‖P₁₁ z‖ ≤ 128 := by
    intro z hz
    obtain ⟨ρ, rfl, hρ_norm⟩ := exists_sq_eq_of_mem_sphere hR_pos.le hz
    obtain ⟨hfS_ne, hden_lb⟩ :=
      hcirc hN1 ((le_max_left _ _).trans (hρ_norm ▸ hRN)) hρ_norm
    have hRN' : max (max R₁ R₂) (max R₃ R₄) ≤ ‖ρ‖ :=
      (le_max_right _ _).trans (hρ_norm ▸ hRN)
    have hub_sin {a : ℝ} (ha : a ∈ Icc 0 l) {σ : ℝ → ℝ}
        (ho : ‖ρ * fundS l σ a (ρ ^ 2) - Complex.sin (ρ * a)‖ ≤ 1 * Real.exp (a * |ρ.im|)) :
        ‖ρ * fundS l σ a (ρ ^ 2)‖ ≤ 2 * Real.exp (a * |ρ.im|) := by
      have hs : ‖Complex.sin (ρ * a)‖ ≤ Real.exp (a * |ρ.im|) := by
        have h := norm_complex_sin_le_exp_im (ρ * a)
        rwa [im_mul_ofReal_abs ha.1 ρ] at h
      have htri := norm_add_le (Complex.sin (ρ * a))
        (ρ * fundS l σ a (ρ ^ 2) - Complex.sin (ρ * a))
      rw [add_sub_cancel] at htri; linarith
    have hub_cos {a : ℝ} (ha : a ∈ Icc 0 l) {σ : ℝ → ℝ}
        (ho : ‖fundSQuasi l σ a (ρ ^ 2) - Complex.cos (ρ * a)‖ ≤ 1 * Real.exp (a * |ρ.im|)) :
        ‖fundSQuasi l σ a (ρ ^ 2)‖ ≤ 2 * Real.exp (a * |ρ.im|) := by
      have hc : ‖Complex.cos (ρ * a)‖ ≤ Real.exp (a * |ρ.im|) := by
        have h := norm_complex_cos_le_exp_im (ρ * a)
        rwa [im_mul_ofReal_abs ha.1 ρ] at h
      have htri := norm_add_le (Complex.cos (ρ * a))
        (fundSQuasi l σ a (ρ ^ 2) - Complex.cos (ρ * a))
      rw [add_sub_cancel] at htri; linarith
    have hs1_x := hub_sin hx
      (ho_s1 ρ (((le_max_left _ _).trans (le_max_left _ _)).trans hRN') x hx).1
    have hs2_x := hub_sin hx
      (ho_s2 ρ (((le_max_right _ _).trans (le_max_left _ _)).trans hRN') x hx).1
    have hq2_x := hub_cos hx
      (ho_s2 ρ (((le_max_right _ _).trans (le_max_left _ _)).trans hRN') x hx).2
    have hr1_lx := hub_sin hsub_x
      (ho_r1 ρ (((le_max_left _ _).trans (le_max_right _ _)).trans hRN') (l - x) hsub_x).1
    have hr2_lx := hub_sin hsub_x
      (ho_r2 ρ (((le_max_right _ _).trans (le_max_right _ _)).trans hRN') (l - x) hsub_x).1
    have hqr2_lx := hub_cos hsub_x
      (ho_r2 ρ (((le_max_right _ _).trans (le_max_right _ _)).trans hRN') (l - x) hsub_x).2
    have hexp_add : Real.exp (x * |ρ.im|) * Real.exp ((l - x) * |ρ.im|) =
        Real.exp (l * |ρ.im|) := by rw [← Real.exp_add]; congr 1; ring
    obtain ⟨hr₁, _⟩ := timeRev_fundS_basis_decomp hl.le hσ₁ hx (ρ ^ 2)
    obtain ⟨hr₂, hq₂⟩ := timeRev_fundS_basis_decomp hl.le hσ₂ hx (ρ ^ 2)
    have hP₁₂_prod : fundS l σ₁ l (ρ ^ 2) * P₁₂ (ρ ^ 2) =
        fundS l σ₁ x (ρ ^ 2) * fundS l σr₂ (l - x) (ρ ^ 2) -
          fundS l σr₁ (l - x) (ρ ^ 2) * fundS l σ₂ x (ρ ^ 2) := by
      dsimp only [P₁₂, σr₁, σr₂]; rw [hr₁, hr₂, ← hC_end (ρ ^ 2), ← hS_end (ρ ^ 2)]; ring
    have hP₁₁_prod : fundS l σ₁ l (ρ ^ 2) * P₁₁ (ρ ^ 2) =
        fundS l σr₁ (l - x) (ρ ^ 2) * fundSQuasi l σ₂ x (ρ ^ 2) +
          fundS l σ₁ x (ρ ^ 2) * fundSQuasi l σr₂ (l - x) (ρ ^ 2) := by
      have hq₂' : fundSQuasi l σr₂ (l - x) (ρ ^ 2) =
          fundC l σ₂ l (ρ ^ 2) * fundSQuasi l σ₂ x (ρ ^ 2) -
            fundS l σ₂ l (ρ ^ 2) * fundCQuasi l σ₂ x (ρ ^ 2) := by linear_combination -hq₂
      dsimp only [P₁₁, σr₁, σr₂]; rw [hr₁, hq₂', ← hC_end (ρ ^ 2), ← hS_end (ρ ^ 2)]; ring
    have h12_num : ‖ρ * (ρ * fundS l σ₁ l (ρ ^ 2)) * P₁₂ (ρ ^ 2)‖ ≤
        8 * Real.exp (l * |ρ.im|) := by
      rw [show ρ * (ρ * fundS l σ₁ l (ρ ^ 2)) * P₁₂ (ρ ^ 2) =
          ρ * (ρ * (fundS l σ₁ l (ρ ^ 2) * P₁₂ (ρ ^ 2))) by ring, hP₁₂_prod,
        show ρ * (ρ * (fundS l σ₁ x (ρ ^ 2) * fundS l σr₂ (l - x) (ρ ^ 2) -
            fundS l σr₁ (l - x) (ρ ^ 2) * fundS l σ₂ x (ρ ^ 2))) =
          (ρ * fundS l σ₁ x (ρ ^ 2)) * (ρ * fundS l σr₂ (l - x) (ρ ^ 2)) -
            (ρ * fundS l σr₁ (l - x) (ρ ^ 2)) * (ρ * fundS l σ₂ x (ρ ^ 2)) by ring]
      have hp1 : ‖(ρ * fundS l σ₁ x (ρ ^ 2)) * (ρ * fundS l σr₂ (l - x) (ρ ^ 2))‖ ≤
          4 * Real.exp (l * |ρ.im|) := by
        rw [norm_mul]
        exact (mul_le_mul hs1_x hr2_lx (norm_nonneg _) (by positivity)).trans_eq
          (by linear_combination 4 * hexp_add)
      have hp2 : ‖(ρ * fundS l σr₁ (l - x) (ρ ^ 2)) * (ρ * fundS l σ₂ x (ρ ^ 2))‖ ≤
          4 * Real.exp (l * |ρ.im|) := by
        rw [norm_mul, mul_comm]
        exact (mul_le_mul hs2_x hr1_lx (norm_nonneg _) (by positivity)).trans_eq
          (by linear_combination 4 * hexp_add)
      linarith [norm_sub_le ((ρ * fundS l σ₁ x (ρ ^ 2)) * (ρ * fundS l σr₂ (l - x) (ρ ^ 2)))
        ((ρ * fundS l σr₁ (l - x) (ρ ^ 2)) * (ρ * fundS l σ₂ x (ρ ^ 2)))]
    have h12_le : ‖P₁₂ (ρ ^ 2)‖ ≤ 128 / circleRadiusRho l N := by
      rw [norm_mul, norm_mul, hρ_norm] at h12_num
      rw [le_div_iff₀ hR_pos]
      have hA_nn : 0 ≤ ‖P₁₂ (ρ ^ 2)‖ * circleRadiusRho l N :=
        mul_nonneg (norm_nonneg _) hR_pos.le
      have h1 : (‖P₁₂ (ρ ^ 2)‖ * circleRadiusRho l N) *
          ((1 / 16 : ℝ) * Real.exp (l * |ρ.im|)) ≤ 8 * Real.exp (l * |ρ.im|) := calc
        (‖P₁₂ (ρ ^ 2)‖ * circleRadiusRho l N) * ((1 / 16 : ℝ) * Real.exp (l * |ρ.im|))
            ≤ (‖P₁₂ (ρ ^ 2)‖ * circleRadiusRho l N) * ‖ρ * fundS l σ₁ l (ρ ^ 2)‖ :=
              mul_le_mul_of_nonneg_left hden_lb hA_nn
        _ = circleRadiusRho l N * ‖ρ * fundS l σ₁ l (ρ ^ 2)‖ * ‖P₁₂ (ρ ^ 2)‖ := by ring
        _ ≤ 8 * Real.exp (l * |ρ.im|) := h12_num
      have h2 : (‖P₁₂ (ρ ^ 2)‖ * circleRadiusRho l N) * Real.exp (l * |ρ.im|) ≤
          128 * Real.exp (l * |ρ.im|) := by linarith [h1]
      exact le_of_mul_le_mul_right h2 (Real.exp_pos (l * |ρ.im|))
    have h11_num : ‖(ρ * fundS l σ₁ l (ρ ^ 2)) * P₁₁ (ρ ^ 2)‖ ≤
        8 * Real.exp (l * |ρ.im|) := by
      rw [mul_assoc, hP₁₁_prod,
        show ρ * (fundS l σr₁ (l - x) (ρ ^ 2) * fundSQuasi l σ₂ x (ρ ^ 2) +
            fundS l σ₁ x (ρ ^ 2) * fundSQuasi l σr₂ (l - x) (ρ ^ 2)) =
          (ρ * fundS l σr₁ (l - x) (ρ ^ 2)) * fundSQuasi l σ₂ x (ρ ^ 2) +
            (ρ * fundS l σ₁ x (ρ ^ 2)) * fundSQuasi l σr₂ (l - x) (ρ ^ 2) by ring]
      have hp1 : ‖(ρ * fundS l σr₁ (l - x) (ρ ^ 2)) * fundSQuasi l σ₂ x (ρ ^ 2)‖ ≤
          4 * Real.exp (l * |ρ.im|) := by
        rw [norm_mul, mul_comm]
        exact (mul_le_mul hq2_x hr1_lx (norm_nonneg _) (by positivity)).trans_eq
          (by linear_combination 4 * hexp_add)
      have hp2 : ‖(ρ * fundS l σ₁ x (ρ ^ 2)) * fundSQuasi l σr₂ (l - x) (ρ ^ 2)‖ ≤
          4 * Real.exp (l * |ρ.im|) := by
        rw [norm_mul]
        exact (mul_le_mul hs1_x hqr2_lx (norm_nonneg _) (by positivity)).trans_eq
          (by linear_combination 4 * hexp_add)
      linarith [norm_add_le ((ρ * fundS l σr₁ (l - x) (ρ ^ 2)) * fundSQuasi l σ₂ x (ρ ^ 2))
        ((ρ * fundS l σ₁ x (ρ ^ 2)) * fundSQuasi l σr₂ (l - x) (ρ ^ 2))]
    have h11_le : ‖P₁₁ (ρ ^ 2)‖ ≤ 128 := by
      rw [norm_mul] at h11_num
      have h1 : ‖P₁₁ (ρ ^ 2)‖ * ((1 / 16 : ℝ) * Real.exp (l * |ρ.im|)) ≤
          8 * Real.exp (l * |ρ.im|) := by
        have := mul_le_mul_of_nonneg_right hden_lb (norm_nonneg (P₁₁ (ρ ^ 2)))
        linarith
      have h2 : ‖P₁₁ (ρ ^ 2)‖ * Real.exp (l * |ρ.im|) ≤ 128 * Real.exp (l * |ρ.im|) := by
        linarith [h1]
      exact le_of_mul_le_mul_right h2 (Real.exp_pos (l * |ρ.im|))
    exact ⟨hfS_ne, h12_le, h11_le⟩
  exact ⟨(h_on_sph (circleRadiusLam l N) (circleRadiusLam_mem_sphere l N)).1,
    fun z hz ↦ ⟨(h_on_sph z hz).2.1, (h_on_sph z hz).2.2⟩⟩

private lemma fundC_and_fundS_eq_at_zero_of_end_eq {l : ℝ} (hl : 0 < l) {σ₁ σ₂ : ℝ → ℝ}
    (hσ₁ : MemLp σ₁ 2 (volume.restrict (Ioc 0 l)))
    (hσ₂ : MemLp σ₂ 2 (volume.restrict (Ioc 0 l)))
    (hC_end : ∀ lam : ℂ, fundC l σ₁ l lam = fundC l σ₂ l lam)
    (hS_end : ∀ lam : ℂ, fundS l σ₁ l lam = fundS l σ₂ l lam) :
    ∀ x ∈ Icc 0 l, fundC l σ₁ x 0 = fundC l σ₂ x 0 ∧ fundS l σ₁ x 0 = fundS l σ₂ x 0 := by
  intro x hx
  let σr₁ := timeRevPotential l σ₁
  let σr₂ := timeRevPotential l σ₂
  have hσr₁ : MemLp σr₁ 2 (volume.restrict (Ioc 0 l)) := memLp_timeRevPotential hl.le hσ₁
  have hσr₂ : MemLp σr₂ 2 (volume.restrict (Ioc 0 l)) := memLp_timeRevPotential hl.le hσ₂
  have hsub_x : l - x ∈ Icc 0 l := ⟨sub_nonneg.mpr hx.2, sub_le_self l hx.1⟩
  let P₁₂ (lam : ℂ) : ℂ :=
    fundS l σ₁ x lam * fundC l σ₂ x lam - fundC l σ₁ x lam * fundS l σ₂ x lam
  let P₁₁ (lam : ℂ) : ℂ :=
    fundC l σ₁ x lam * fundSQuasi l σ₂ x lam - fundS l σ₁ x lam * fundCQuasi l σ₂ x lam
  have hP₁₂_diff : Differentiable ℂ P₁₂ :=
    ((differentiable_fundS hl.le hσ₁ hx).mul (differentiable_fundC hl.le hσ₂ hx)).sub
      ((differentiable_fundC hl.le hσ₁ hx).mul (differentiable_fundS hl.le hσ₂ hx))
  have hP₁₁_diff : Differentiable ℂ P₁₁ :=
    ((differentiable_fundC hl.le hσ₁ hx).mul (differentiable_fundSQuasi hl.le hσ₂ hx)).sub
      ((differentiable_fundS hl.le hσ₁ hx).mul (differentiable_fundCQuasi hl.le hσ₂ hx))
  have hP₁₁_prod : ∀ lam : ℂ, fundS l σ₁ l lam * P₁₁ lam =
      fundS l σr₁ (l - x) lam * fundSQuasi l σ₂ x lam +
        fundS l σ₁ x lam * fundSQuasi l σr₂ (l - x) lam := fun lam ↦ by
    obtain ⟨hr₁, _⟩ := timeRev_fundS_basis_decomp hl.le hσ₁ hx lam
    obtain ⟨_, hq₂⟩ := timeRev_fundS_basis_decomp hl.le hσ₂ hx lam
    have hq₂' : fundSQuasi l σr₂ (l - x) lam =
        fundC l σ₂ l lam * fundSQuasi l σ₂ x lam -
          fundS l σ₂ l lam * fundCQuasi l σ₂ x lam := by linear_combination -hq₂
    dsimp only [P₁₁, σr₁, σr₂]
    rw [hr₁, hq₂', ← hC_end lam, ← hS_end lam]
    ring
  have hsph_bounds := transfer_entries_sphere_bounds hl hσ₁ hσ₂ hC_end hS_end hx
  have hP₁₂_const : ∀ z : ℂ, P₁₂ z = P₁₂ 0 :=
    eq_const_of_littleO_radius_on_spheres (b := fun N ↦ 128 / circleRadiusRho l N) hP₁₂_diff
      (tendsto_circleRadiusLam_atTop hl)
      (((tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ (128 : ℝ)) atTop (𝓝 128)).div_atTop
        (tendsto_circleRadiusRho_atTop hl)).div_atTop (tendsto_circleRadiusLam_atTop hl))
      (hsph_bounds.mono fun N hN z hz ↦ (hN.2 z hz).1)
  have hP₁₂_zero : P₁₂ 0 = 0 := by
    have ht0 : Tendsto (fun N ↦ (128 : ℝ) / circleRadiusRho l N) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_circleRadiusRho_atTop hl)
    refine norm_le_zero_iff.mp <| ge_of_tendsto ht0 ?_
    filter_upwards [eventually_ge_atTop 1, hsph_bounds] with N _ hN
    rw [← hP₁₂_const (circleRadiusLam l N)]
    exact (hN.2 _ (circleRadiusLam_mem_sphere l N)).1
  have hP₁₁_const : ∀ z : ℂ, P₁₁ z = P₁₁ 0 :=
    eq_const_of_littleO_radius_on_spheres hP₁₁_diff (tendsto_circleRadiusLam_atTop hl)
      (tendsto_const_nhds.div_atTop (tendsto_circleRadiusLam_atTop hl))
      (hsph_bounds.mono fun N hN z hz ↦ (hN.2 z hz).2)
  have hP₁₁_one : P₁₁ 0 = 1 := by
    rcases hx.1.eq_or_lt with rfl | hx_pos
    · simp [P₁₁]
    · rcases hx.2.eq_or_lt with rfl | hx_lt
      · obtain ⟨N, hne, _⟩ := hsph_bounds.exists
        have hid := hP₁₁_prod (circleRadiusLam x N)
        simp only [sub_self, fundS_zero, zero_mul, zero_add, fundSQuasi_zero, mul_one] at hid
        rw [← hP₁₁_const (circleRadiusLam x N)]
        exact mul_left_cancel₀ hne (hid.trans (mul_one _).symm)
      · have hlx_pos : 0 < l - x := sub_pos.mpr hx_lt
        have ht_r1 := (tendsto_fundS_and_quasi_neg_sq hl.le hσr₁ hsub_x hlx_pos).1
        have ht_q2 := (tendsto_fundS_and_quasi_neg_sq hl.le hσ₂ hx hx_pos).2
        have ht_s1 := (tendsto_fundS_and_quasi_neg_sq hl.le hσ₁ hx hx_pos).1
        have ht_qr2 := (tendsto_fundS_and_quasi_neg_sq hl.le hσr₂ hsub_x hlx_pos).2
        have ht_den := (tendsto_fundS_and_quasi_neg_sq hl.le hσ₁ ⟨hl.le, le_rfl⟩ hl).1
        have ht_num : Tendsto (fun y : ℝ ↦
            (Real.exp (-(l * y)) : ℂ) *
              ((y : ℂ) * (fundS l σ₁ l (-(y : ℂ) ^ 2) * P₁₁ (-(y : ℂ) ^ 2))))
            atTop (𝓝 ((1 / 2 : ℂ) * (1 / 2) + (1 / 2) * (1 / 2))) := by
          refine ((ht_r1.mul ht_q2).add (ht_s1.mul ht_qr2)).congr fun y ↦ ?_
          have hexp : (Real.exp (-((l - x) * y)) : ℂ) * (Real.exp (-(x * y)) : ℂ) =
              (Real.exp (-(l * y)) : ℂ) := by
            rw [← Complex.ofReal_mul, ← Real.exp_add]; congr 2; ring
          rw [hP₁₁_prod (-(y : ℂ) ^ 2)]
          linear_combination ((y : ℂ) * (fundS l σr₁ (l - x) (-(y : ℂ) ^ 2) *
              fundSQuasi l σ₂ x (-(y : ℂ) ^ 2) +
            fundS l σ₁ x (-(y : ℂ) ^ 2) *
              fundSQuasi l σr₂ (l - x) (-(y : ℂ) ^ 2))) * hexp
        have ht_lhs : Tendsto (fun y : ℝ ↦
            (Real.exp (-(l * y)) : ℂ) *
              ((y : ℂ) * (fundS l σ₁ l (-(y : ℂ) ^ 2) * P₁₁ (-(y : ℂ) ^ 2))))
            atTop (𝓝 ((1 / 2 : ℂ) * P₁₁ 0)) := by
          refine (ht_den.mul_const (P₁₁ 0)).congr fun y ↦ ?_
          rw [hP₁₁_const (-(y : ℂ) ^ 2)]
          ring
        have heq := tendsto_nhds_unique ht_lhs ht_num
        linear_combination 2 * heq
  have hw := fund_wronskian_eq_one hl.le hσ₂ hx 0
  have hc_id : fundC l σ₁ x 0 =
      P₁₁ 0 * fundC l σ₂ x 0 + P₁₂ 0 * fundCQuasi l σ₂ x 0 -
        fundC l σ₁ x 0 * (fundC l σ₂ x 0 * fundSQuasi l σ₂ x 0 -
          fundCQuasi l σ₂ x 0 * fundS l σ₂ x 0 - 1) := by
    dsimp only [P₁₁, P₁₂]; ring
  have hs_id : fundS l σ₁ x 0 =
      P₁₁ 0 * fundS l σ₂ x 0 + P₁₂ 0 * fundSQuasi l σ₂ x 0 -
        fundS l σ₁ x 0 * (fundC l σ₂ x 0 * fundSQuasi l σ₂ x 0 -
          fundCQuasi l σ₂ x 0 * fundS l σ₂ x 0 - 1) := by
    dsimp only [P₁₁, P₁₂]; ring
  rw [hw, sub_self, mul_zero, sub_zero, hP₁₁_one, hP₁₂_zero, one_mul, zero_mul, add_zero]
    at hc_id hs_id
  exact ⟨hc_id, hs_id⟩

/-! ### Borg–Marchenko–Hryniv–Mykytyuk Inverse Uniqueness Theorem and Corollaries -/

private lemma eq_eigenvalue_and_deriv_ne_zero_of_fundS_eq_zero {l : ℝ} (hl : 0 < l)
    {σ : ℝ → ℝ} (hσ : MemLp σ 2 (volume.restrict (Ioc 0 l)))
    {ν : ℕ → ℝ} (hν : IsDirichletEigenvalueSeq l σ ν) {z : ℂ} (hz : fundS l σ l z = 0) :
    (∃ n : ℕ, z = ν n) ∧ deriv (fundS l σ l) z ≠ 0 := by
  obtain ⟨n, hn⟩ := ((isDirichletEigenvalueSeq_iff.mp hν).2 z).mp hz
  subst hn
  exact ⟨⟨n, rfl⟩, deriv_fundS_ne_zero_of_eq_zero hl hσ (hν.apply_eq_zero n)⟩

private lemma fundS_end_eq_of_dirichlet_eigenvalues_eq {l : ℝ} (hl : 0 < l) {σ₁ σ₂ : ℝ → ℝ}
    (hσ₁ : MemLp σ₁ 2 (volume.restrict (Ioc 0 l)))
    (hσ₂ : MemLp σ₂ 2 (volume.restrict (Ioc 0 l)))
    {ν : ℕ → ℝ} (hν₁ : IsDirichletEigenvalueSeq l σ₁ ν)
    (hν₂ : IsDirichletEigenvalueSeq l σ₂ ν) :
    ∀ lam : ℂ, fundS l σ₁ l lam = fundS l σ₂ l lam := by
  let H := entireSimpleQuotient (fundS l σ₁ l) (fundS l σ₂ l)
  have hH_diff : Differentiable ℂ H :=
    differentiable_entireSimpleQuotient (differentiable_fundS hl.le hσ₁ ⟨hl.le, le_rfl⟩)
      (differentiable_fundS hl.le hσ₂ ⟨hl.le, le_rfl⟩) fun z hz ↦ by
        obtain ⟨⟨n, rfl⟩, hd⟩ := eq_eigenvalue_and_deriv_ne_zero_of_fundS_eq_zero hl hσ₂ hν₂ hz
        exact ⟨hν₁.apply_eq_zero n, hd⟩
  have hH_small : ∀ δ : ℝ, 0 < δ → ∀ᶠ N in atTop,
      ∀ z ∈ Metric.sphere (0 : ℂ) (circleRadiusLam l N), ‖H z - 1‖ ≤ δ := by
    intro δ hδ
    let ε : ℝ := δ / 32
    have hε : 0 < ε := by positivity
    obtain ⟨R₀, _, hcirc⟩ := norm_mul_fundS_end_ge_exp_im_on_circle hl hσ₂
    obtain ⟨R₁, _, ho₁⟩ := fundS_and_quasi_littleO_exp_im hl.le hσ₁ hε
    obtain ⟨R₂, _, ho₂⟩ := fundS_and_quasi_littleO_exp_im hl.le hσ₂ hε
    filter_upwards [eventually_ge_atTop 1,
      (tendsto_circleRadiusRho_atTop hl).eventually_ge_atTop (max R₀ (max R₁ R₂))]
      with N hN1 hRN z hz
    have hR_pos : 0 < circleRadiusRho l N := circleRadiusRho_pos hl N
    obtain ⟨ρ, rfl, hρ_norm⟩ := exists_sq_eq_of_mem_sphere hR_pos.le hz
    have hρ_ne : ρ ≠ 0 := norm_ne_zero_iff.mp (hρ_norm ▸ hR_pos.ne')
    obtain ⟨hg_ne, hden_lb⟩ := hcirc hN1 ((le_max_left _ _).trans (hρ_norm ▸ hRN)) hρ_norm
    have hRN' : max R₁ R₂ ≤ ‖ρ‖ := (le_max_right _ _).trans (hρ_norm ▸ hRN)
    have hs₁ := (ho₁ ρ ((le_max_left _ _).trans hRN') l ⟨hl.le, le_rfl⟩).1
    have hs₂ := (ho₂ ρ ((le_max_right _ _).trans hRN') l ⟨hl.le, le_rfl⟩).1
    have hH_eq : H (ρ ^ 2) - 1 =
        ((ρ * fundS l σ₁ l (ρ ^ 2) - Complex.sin (ρ * l)) -
          (ρ * fundS l σ₂ l (ρ ^ 2) - Complex.sin (ρ * l))) /
        (ρ * fundS l σ₂ l (ρ ^ 2)) := by
      dsimp only [H]
      rw [entireSimpleQuotient_of_ne_zero hg_ne]
      field_simp [hρ_ne, hg_ne]; ring
    rw [hH_eq, norm_div]
    have hnum : ‖(ρ * fundS l σ₁ l (ρ ^ 2) - Complex.sin (ρ * l)) -
        (ρ * fundS l σ₂ l (ρ ^ 2) - Complex.sin (ρ * l))‖ ≤
        (2 * ε) * Real.exp (l * |ρ.im|) := by
      linarith [norm_sub_le (ρ * fundS l σ₁ l (ρ ^ 2) - Complex.sin (ρ * l))
        (ρ * fundS l σ₂ l (ρ ^ 2) - Complex.sin (ρ * l))]
    calc ‖(ρ * fundS l σ₁ l (ρ ^ 2) - Complex.sin (ρ * l)) -
            (ρ * fundS l σ₂ l (ρ ^ 2) - Complex.sin (ρ * l))‖ / ‖ρ * fundS l σ₂ l (ρ ^ 2)‖
        ≤ ((2 * ε) * Real.exp (l * |ρ.im|)) / ((1 / 16 : ℝ) * Real.exp (l * |ρ.im|)) :=
          div_le_div₀ (by positivity) hnum (by positivity) hden_lb
      _ = δ := by dsimp [ε]; field_simp [(Real.exp_pos (l * |ρ.im|)).ne']; ring
  have hH_const : ∀ z : ℂ, H z - 1 = H 0 - 1 :=
    eq_const_of_littleO_radius_on_spheres (hH_diff.sub (differentiable_const 1))
      (tendsto_circleRadiusLam_atTop hl)
      (tendsto_const_nhds.div_atTop (tendsto_circleRadiusLam_atTop hl))
      (hH_small 1 zero_lt_one)
  have hH0_eq : H 0 - 1 = 0 := by
    refine norm_le_zero_iff.mp (le_of_forall_pos_le_add fun δ hδ ↦ ?_)
    rw [zero_add]
    obtain ⟨N, _, hNsph⟩ := ((eventually_ge_atTop 1).and (hH_small δ hδ)).exists
    rw [← hH_const (circleRadiusLam l N)]
    exact hNsph (circleRadiusLam l N) (circleRadiusLam_mem_sphere l N)
  intro lam
  have hH_one : H lam = 1 := sub_eq_zero.mp ((hH_const lam).trans hH0_eq)
  have hmul := entireSimpleQuotient_mul_cancel
    (f := fundS l σ₁ l) (g := fundS l σ₂ l)
    (fun z hz ↦ by
      obtain ⟨⟨n, rfl⟩, _⟩ := eq_eigenvalue_and_deriv_ne_zero_of_fundS_eq_zero hl hσ₂ hν₂ hz
      exact hν₁.apply_eq_zero n) lam
  dsimp only [H] at hH_one
  rwa [hH_one, one_mul, eq_comm] at hmul

private lemma exists_const_fundC_end_sub_eq_mul_fundS {l : ℝ} (hl : 0 < l) {σ₁ σ₂ : ℝ → ℝ}
    (hσ₁ : MemLp σ₁ 2 (volume.restrict (Ioc 0 l)))
    (hσ₂ : MemLp σ₂ 2 (volume.restrict (Ioc 0 l)))
    {ν : ℕ → ℝ} (hν₁ : IsDirichletEigenvalueSeq l σ₁ ν)
    (hν₂ : IsDirichletEigenvalueSeq l σ₂ ν)
    (hS_end : ∀ lam : ℂ, fundS l σ₁ l lam = fundS l σ₂ l lam)
    (hβ : ∀ n : ℕ, dirichletNormingConstant l σ₁ (ν n) =
      dirichletNormingConstant l σ₂ (ν n)) :
    ∃ c : ℝ, ∀ lam : ℂ,
      fundC l σ₁ l lam - fundC l σ₂ l lam = (c : ℂ) * fundS l σ₂ l lam := by
  have hC_eig : ∀ n : ℕ, fundC l σ₁ l (ν n) = fundC l σ₂ l (ν n) := fun n ↦ by
    have hd_eq : deriv (fundS l σ₁ l) (ν n) = deriv (fundS l σ₂ l) (ν n) :=
      congrFun (congrArg deriv (funext hS_end)) (ν n)
    have hd_ne : deriv (fundS l σ₂ l) (ν n) ≠ 0 :=
      deriv_fundS_ne_zero_of_eq_zero hl hσ₂ (hν₂.apply_eq_zero n)
    have hb₁ := dirichletNormingConstant_coe_eq_deriv_mul_fundSQuasi hl.le hσ₁ (hν₁.apply_eq_zero n)
    have hb₂ := dirichletNormingConstant_coe_eq_deriv_mul_fundSQuasi hl.le hσ₂ (hν₂.apply_eq_zero n)
    rw [hβ n, hd_eq] at hb₁
    have hsq_eq : fundSQuasi l σ₁ l (ν n) = fundSQuasi l σ₂ l (ν n) :=
      mul_left_cancel₀ hd_ne (hb₁.symm.trans hb₂)
    have hsq_ne : fundSQuasi l σ₂ l (ν n) ≠ 0 :=
      fundSQuasi_ne_zero_of_fundS_eq_zero hl hσ₂ (hν₂.apply_eq_zero n)
    have hw₁ := fund_wronskian_eq_one hl.le hσ₁ ⟨hl.le, le_rfl⟩ (ν n)
    have hw₂ := fund_wronskian_eq_one hl.le hσ₂ ⟨hl.le, le_rfl⟩ (ν n)
    rw [hν₁.apply_eq_zero n, mul_zero, sub_zero, hsq_eq] at hw₁
    rw [hν₂.apply_eq_zero n, mul_zero, sub_zero] at hw₂
    exact mul_right_cancel₀ hsq_ne (hw₁.trans hw₂.symm)
  let F := entireSimpleQuotient (fun z ↦ fundC l σ₁ l z - fundC l σ₂ l z) (fundS l σ₂ l)
  have hF_diff : Differentiable ℂ F :=
    differentiable_entireSimpleQuotient
      ((differentiable_fundC hl.le hσ₁ ⟨hl.le, le_rfl⟩).sub
        (differentiable_fundC hl.le hσ₂ ⟨hl.le, le_rfl⟩))
      (differentiable_fundS hl.le hσ₂ ⟨hl.le, le_rfl⟩) fun z hz ↦ by
        obtain ⟨⟨n, rfl⟩, hd⟩ := eq_eigenvalue_and_deriv_ne_zero_of_fundS_eq_zero hl hσ₂ hν₂ hz
        exact ⟨sub_eq_zero.mpr (hC_eig n), hd⟩
  have hF_const : ∀ z : ℂ, F z = F 0 := by
    obtain ⟨R₁, _, hcirc⟩ := norm_mul_fundS_end_ge_exp_im_on_circle hl hσ₂
    obtain ⟨R₂, _, hc₁_o⟩ := fundC_end_littleO_exp_im hl.le hσ₁ (by norm_num : (0 : ℝ) < 1)
    obtain ⟨R₃, _, hc₂_o⟩ := fundC_end_littleO_exp_im hl.le hσ₂ (by norm_num : (0 : ℝ) < 1)
    refine eq_const_of_littleO_radius_on_spheres hF_diff (tendsto_circleRadiusLam_atTop hl)
      (b := fun N ↦ 32 * circleRadiusRho l N)
      (by
        have h1 : Tendsto (fun N ↦ (32 : ℝ) / circleRadiusRho l N) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop (tendsto_circleRadiusRho_atTop hl)
        refine h1.congr' ?_
        filter_upwards [eventually_ge_atTop 1] with N _
        have hR_pos : 0 < circleRadiusRho l N := circleRadiusRho_pos hl N
        dsimp only [circleRadiusLam]; field_simp [hR_pos.ne']) ?_
    filter_upwards [eventually_ge_atTop 1,
      (tendsto_circleRadiusRho_atTop hl).eventually_ge_atTop (max R₁ (max R₂ R₃))]
      with N hN1 hRN z hz
    have hR_pos : 0 < circleRadiusRho l N := circleRadiusRho_pos hl N
    obtain ⟨ρ, rfl, hρ_norm⟩ := exists_sq_eq_of_mem_sphere hR_pos.le hz
    obtain ⟨hg_ne, hden_lb⟩ := hcirc hN1 ((le_max_left _ _).trans (hρ_norm ▸ hRN)) hρ_norm
    have hc₁ := hc₁_o ρ (((le_max_left _ _).trans (le_max_right _ _)).trans (hρ_norm ▸ hRN))
    have hc₂ := hc₂_o ρ (((le_max_right _ _).trans (le_max_right _ _)).trans (hρ_norm ▸ hRN))
    have hnum_le : ‖fundC l σ₁ l (ρ ^ 2) - fundC l σ₂ l (ρ ^ 2)‖ ≤
        2 * Real.exp (l * |ρ.im|) := by
      have htri := norm_sub_le (fundC l σ₁ l (ρ ^ 2) - Complex.cos (ρ * l))
        (fundC l σ₂ l (ρ ^ 2) - Complex.cos (ρ * l))
      rw [sub_sub_sub_cancel_right] at htri
      linarith
    dsimp only [F]
    rw [entireSimpleQuotient_of_ne_zero hg_ne, norm_div]
    rw [norm_mul, hρ_norm] at hden_lb
    rw [div_le_iff₀ (norm_pos_iff.mpr hg_ne)]
    have h1 := mul_le_mul_of_nonneg_left hden_lb (by positivity : (0 : ℝ) ≤ 32)
    have hpos_e := Real.exp_pos (l * |ρ.im|)
    nlinarith
  let r₀ : ℝ := ν 0 - 1
  have hr₀_ne : fundS l σ₂ l r₀ ≠ 0 := by
    intro hz
    obtain ⟨n, hn⟩ := ((isDirichletEigenvalueSeq_iff.mp hν₂).2 r₀).mp hz
    have hle : ν 0 ≤ ν n := hν₂.strictMono.monotone (Nat.zero_le n)
    have hr₀_eq : ν n = r₀ := Complex.ofReal_injective hn
    dsimp [r₀] at hr₀_eq
    linarith
  let c : ℝ := (F r₀).re
  have hc_coe : (c : ℂ) = F 0 := by
    rw [← hF_const r₀]
    have him : (F r₀).im = 0 := by
      dsimp only [F]
      rw [entireSimpleQuotient_of_ne_zero hr₀_ne, Complex.div_im]
      simp [fundC_im_eq_zero hl.le hσ₁ ⟨hl.le, le_rfl⟩ r₀,
        fundC_im_eq_zero hl.le hσ₂ ⟨hl.le, le_rfl⟩ r₀,
        fundS_im_eq_zero hl.le hσ₂ ⟨hl.le, le_rfl⟩ r₀]
    exact Complex.ext rfl him.symm
  refine ⟨c, fun lam ↦ ?_⟩
  have hmul := entireSimpleQuotient_mul_cancel
    (f := fun z ↦ fundC l σ₁ l z - fundC l σ₂ l z) (g := fundS l σ₂ l)
    (fun z hz ↦ by
      obtain ⟨⟨n, rfl⟩, _⟩ := eq_eigenvalue_and_deriv_ne_zero_of_fundS_eq_zero hl hσ₂ hν₂ hz
      exact sub_eq_zero.mpr (hC_eig n)) lam
  change F lam * fundS l σ₂ l lam = fundC l σ₁ l lam - fundC l σ₂ l lam at hmul
  rw [hF_const lam, ← hc_coe] at hmul
  exact hmul.symm

/-- **Borg–Marchenko–Hryniv–Mykytyuk Dirichlet inverse uniqueness theorem**
(Hryniv–Mykytyuk 2003): for every `l > 0` and any two real-valued potential primitives
`σ₁, σ₂ ∈ L²(0, l)` sharing the same Dirichlet eigenvalue sequence `ν : ℕ → ℝ` on `(0, l)` and
satisfying `dirichletNormingConstant l σ₁ (ν n) = dirichletNormingConstant l σ₂ (ν n)` for all
`n : ℕ`, there exists `c : ℝ` such that `σ₁` and `fun t ↦ σ₂ t + c` agree Lebesgue-almost
everywhere on `(0, l]`. -/
theorem hrynivMykytyuk_dirichlet_uniqueness
    {l : ℝ} (hl : 0 < l) {σ₁ σ₂ : ℝ → ℝ}
    (hσ₁ : MemLp σ₁ 2 (volume.restrict (Ioc 0 l)))
    (hσ₂ : MemLp σ₂ 2 (volume.restrict (Ioc 0 l)))
    {ν : ℕ → ℝ} (hν₁ : IsDirichletEigenvalueSeq l σ₁ ν)
    (hν₂ : IsDirichletEigenvalueSeq l σ₂ ν)
    (hβ : ∀ n : ℕ, dirichletNormingConstant l σ₁ (ν n) =
      dirichletNormingConstant l σ₂ (ν n)) :
    ∃ c : ℝ, σ₁ =ᵐ[volume.restrict (Ioc 0 l)] fun t ↦ σ₂ t + c := by
  have hS_end := fundS_end_eq_of_dirichlet_eigenvalues_eq hl hσ₁ hσ₂ hν₁ hν₂
  obtain ⟨c, hC_sub⟩ :=
    exists_const_fundC_end_sub_eq_mul_fundS hl hσ₁ hσ₂ hν₁ hν₂ hS_end hβ
  have hσ₂c : MemLp (fun t ↦ σ₂ t + c) 2 (volume.restrict (Ioc 0 l)) := by
    have := isFiniteMeasure_restrict_Ioc l
    exact hσ₂.add (memLp_const c)
  have hC_shift : ∀ lam : ℂ, fundC l σ₁ l lam = fundC l (fun t ↦ σ₂ t + c) l lam := fun lam ↦ by
    rw [fundC_add_const hl.le hσ₂ c ⟨hl.le, le_rfl⟩ lam]
    linear_combination hC_sub lam
  have hS_shift : ∀ lam : ℂ, fundS l σ₁ l lam = fundS l (fun t ↦ σ₂ t + c) l lam := fun lam ↦ by
    rw [fundS_add_const hl.le hσ₂ c ⟨hl.le, le_rfl⟩ lam, hS_end lam]
  have hzero_lam := fundC_and_fundS_eq_at_zero_of_end_eq hl hσ₁ hσ₂c hC_shift hS_shift
  exact ⟨c, ae_eq_of_fundC_and_fundS_eq_at_zero hl hσ₁ hσ₂c
    (fun x hx ↦ (hzero_lam x hx).1) (fun x hx ↦ (hzero_lam x hx).2)⟩

/-- **Equal-mean Dirichlet inverse uniqueness**: if `l > 0` and `σ₁, σ₂ ∈ L²(0, l)` share the
same Dirichlet eigenvalue sequence `ν` on `(0, l)`, equal Dirichlet norming constants at every
`ν n`, and equal integrals `∫₀ˡ σ₁(t) dt = ∫₀ˡ σ₂(t) dt`, then `σ₁ = σ₂` Lebesgue-almost everywhere
on `(0, l]`. -/
theorem dirichlet_uniqueness_of_integral_eq
    {l : ℝ} (hl : 0 < l) {σ₁ σ₂ : ℝ → ℝ}
    (hσ₁ : MemLp σ₁ 2 (volume.restrict (Ioc 0 l)))
    (hσ₂ : MemLp σ₂ 2 (volume.restrict (Ioc 0 l)))
    {ν : ℕ → ℝ} (hν₁ : IsDirichletEigenvalueSeq l σ₁ ν)
    (hν₂ : IsDirichletEigenvalueSeq l σ₂ ν)
    (hβ : ∀ n : ℕ, dirichletNormingConstant l σ₁ (ν n) =
      dirichletNormingConstant l σ₂ (ν n))
    (hmean : ∫ t in (0 : ℝ)..l, σ₁ t = ∫ t in (0 : ℝ)..l, σ₂ t) :
    σ₁ =ᵐ[volume.restrict (Ioc 0 l)] σ₂ := by
  obtain ⟨c, hc⟩ := hrynivMykytyuk_dirichlet_uniqueness hl hσ₁ hσ₂ hν₁ hν₂ hβ
  exact ae_eq_of_ae_eq_add_const_of_integral_eq hl hσ₂ hc hmean

/-- **Zero-mean Dirichlet inverse uniqueness**: if `l > 0` and two zero-mean primitives
`σ₁, σ₂ ∈ L²(0, l)` share the same Dirichlet eigenvalue sequence `ν` on `(0, l)` and equal
Dirichlet norming constants at every `ν n`, then `σ₁ = σ₂` Lebesgue-almost everywhere on
`(0, l]`. -/
theorem dirichlet_uniqueness_of_integral_eq_zero
    {l : ℝ} (hl : 0 < l) {σ₁ σ₂ : ℝ → ℝ}
    (hσ₁ : MemLp σ₁ 2 (volume.restrict (Ioc 0 l)))
    (hσ₂ : MemLp σ₂ 2 (volume.restrict (Ioc 0 l)))
    {ν : ℕ → ℝ} (hν₁ : IsDirichletEigenvalueSeq l σ₁ ν)
    (hν₂ : IsDirichletEigenvalueSeq l σ₂ ν)
    (hβ : ∀ n : ℕ, dirichletNormingConstant l σ₁ (ν n) =
      dirichletNormingConstant l σ₂ (ν n))
    (hmean₁ : ∫ t in (0 : ℝ)..l, σ₁ t = 0)
    (hmean₂ : ∫ t in (0 : ℝ)..l, σ₂ t = 0) :
    σ₁ =ᵐ[volume.restrict (Ioc 0 l)] σ₂ :=
  dirichlet_uniqueness_of_integral_eq hl hσ₁ hσ₂ hν₁ hν₂ hβ (hmean₁.trans hmean₂.symm)

/-- **Correctness of canonical zero-mean Dirichlet reconstruction**: for `l > 0`, `σ ∈ L²(0, l)`,
and a Dirichlet eigenvalue sequence `ν` of `σ` on `(0, l)`, `reconstructDirichletPotential`
applied to `(ν, n ↦ β_σ(l, ν n))` agrees with `zeroMeanShift l σ` almost everywhere on `(0, l]`. -/
theorem reconstructDirichletPotential_ae_eq_zeroMeanShift
    {l : ℝ} (hl : 0 < l) {σ : ℝ → ℝ}
    (hσ : MemLp σ 2 (volume.restrict (Ioc 0 l)))
    {ν : ℕ → ℝ} (hν : IsDirichletEigenvalueSeq l σ ν) :
    reconstructDirichletPotential l ν (fun n ↦ dirichletNormingConstant l σ (ν n)) =ᵐ[
      volume.restrict (Ioc 0 l)] zeroMeanShift l σ := by
  let β : ℕ → ℝ := fun n ↦ dirichletNormingConstant l σ (ν n)
  exact dirichlet_uniqueness_of_integral_eq_zero hl
    (reconstructDirichletPotential_memLp l ν β)
    (memLp_zeroMeanShift hσ)
    (isDirichletEigenvalueSeq_reconstructDirichletPotential hl hσ hν)
    (hν.zeroMeanShift hl.le hσ)
    (fun n ↦ (dirichletNormingConstant_reconstructDirichletPotential hl hσ hν n).trans
      (dirichletNormingConstant_zeroMeanShift hl.le hσ (ν n)).symm)
    (reconstructDirichletPotential_integral_eq_zero l ν β)
    (integral_zeroMeanShift_eq_zero hl hσ)

/-- Canonical zero-mean reconstruction recovers `t ↦ σ t - (∫₀ˡ σ(s) ds) / l` almost everywhere
on `(0, l]`. -/
theorem reconstructDirichletPotential_ae_eq_sub_mean
    {l : ℝ} (hl : 0 < l) {σ : ℝ → ℝ}
    (hσ : MemLp σ 2 (volume.restrict (Ioc 0 l)))
    {ν : ℕ → ℝ} (hν : IsDirichletEigenvalueSeq l σ ν) :
    reconstructDirichletPotential l ν (fun n ↦ dirichletNormingConstant l σ (ν n)) =ᵐ[
      volume.restrict (Ioc 0 l)] fun t ↦ σ t - (∫ s in (0 : ℝ)..l, σ s) / l :=
  reconstructDirichletPotential_ae_eq_zeroMeanShift hl hσ hν

/-- Canonical zero-mean reconstruction recovers any `σ ∈ L²(0, l)` up to an additive real constant
almost everywhere on `(0, l]`. -/
theorem reconstructDirichletPotential_exists_add_const
    {l : ℝ} (hl : 0 < l) {σ : ℝ → ℝ}
    (hσ : MemLp σ 2 (volume.restrict (Ioc 0 l)))
    {ν : ℕ → ℝ} (hν : IsDirichletEigenvalueSeq l σ ν) :
    ∃ c : ℝ, reconstructDirichletPotential l ν (fun n ↦ dirichletNormingConstant l σ (ν n)) =ᵐ[
      volume.restrict (Ioc 0 l)] fun t ↦ σ t + c :=
  ⟨-((∫ s in (0 : ℝ)..l, σ s) / l),
    (reconstructDirichletPotential_ae_eq_sub_mean hl hσ hν).mono fun _ ht ↦ by
      dsimp only at ht ⊢
      rw [ht, sub_eq_add_neg]⟩

/-- Canonical zero-mean reconstruction recovers any zero-mean potential primitive `σ ∈ L²(0, l)`
almost everywhere on `(0, l]`. -/
theorem reconstructDirichletPotential_ae_eq_of_integral_eq_zero
    {l : ℝ} (hl : 0 < l) {σ : ℝ → ℝ}
    (hσ : MemLp σ 2 (volume.restrict (Ioc 0 l)))
    {ν : ℕ → ℝ} (hν : IsDirichletEigenvalueSeq l σ ν)
    (hmean : ∫ t in (0 : ℝ)..l, σ t = 0) :
    reconstructDirichletPotential l ν (fun n ↦ dirichletNormingConstant l σ (ν n)) =ᵐ[
      volume.restrict (Ioc 0 l)] σ :=
  (reconstructDirichletPotential_ae_eq_sub_mean hl hσ hν).mono fun _ ht ↦ by
    dsimp only at ht ⊢
    rw [ht, hmean, zero_div, sub_zero]

/-! ### Unit-Interval `(0, 1)` Specializations -/

/-- Unit-interval specialization of `hrynivMykytyuk_dirichlet_uniqueness` on `(0, 1)`. -/
theorem hrynivMykytyuk_dirichlet_uniqueness_unit
    {σ₁ σ₂ : ℝ → ℝ}
    (hσ₁ : MemLp σ₁ 2 (volume.restrict (Ioc 0 1)))
    (hσ₂ : MemLp σ₂ 2 (volume.restrict (Ioc 0 1)))
    {ν : ℕ → ℝ} (hν₁ : IsDirichletEigenvalueSeq 1 σ₁ ν)
    (hν₂ : IsDirichletEigenvalueSeq 1 σ₂ ν)
    (hβ : ∀ n : ℕ, dirichletNormingConstant 1 σ₁ (ν n) =
      dirichletNormingConstant 1 σ₂ (ν n)) :
    ∃ c : ℝ, σ₁ =ᵐ[volume.restrict (Ioc 0 1)] fun t ↦ σ₂ t + c :=
  hrynivMykytyuk_dirichlet_uniqueness zero_lt_one hσ₁ hσ₂ hν₁ hν₂ hβ

/-- Unit-interval equal-mean Dirichlet inverse uniqueness on `(0, 1)`. -/
theorem dirichlet_uniqueness_unit_of_integral_eq
    {σ₁ σ₂ : ℝ → ℝ}
    (hσ₁ : MemLp σ₁ 2 (volume.restrict (Ioc 0 1)))
    (hσ₂ : MemLp σ₂ 2 (volume.restrict (Ioc 0 1)))
    {ν : ℕ → ℝ} (hν₁ : IsDirichletEigenvalueSeq 1 σ₁ ν)
    (hν₂ : IsDirichletEigenvalueSeq 1 σ₂ ν)
    (hβ : ∀ n : ℕ, dirichletNormingConstant 1 σ₁ (ν n) =
      dirichletNormingConstant 1 σ₂ (ν n))
    (hmean : ∫ t in (0 : ℝ)..1, σ₁ t = ∫ t in (0 : ℝ)..1, σ₂ t) :
    σ₁ =ᵐ[volume.restrict (Ioc 0 1)] σ₂ :=
  dirichlet_uniqueness_of_integral_eq zero_lt_one hσ₁ hσ₂ hν₁ hν₂ hβ hmean

/-- Unit-interval canonical zero-mean reconstruction up to an additive constant on `(0, 1)`. -/
theorem reconstructDirichletPotential_unit_exists_add_const
    {σ : ℝ → ℝ}
    (hσ : MemLp σ 2 (volume.restrict (Ioc 0 1)))
    {ν : ℕ → ℝ} (hν : IsDirichletEigenvalueSeq 1 σ ν) :
    ∃ c : ℝ, reconstructDirichletPotential 1 ν (fun n ↦ dirichletNormingConstant 1 σ (ν n)) =ᵐ[
      volume.restrict (Ioc 0 1)] fun t ↦ σ t + c :=
  reconstructDirichletPotential_exists_add_const zero_lt_one hσ hν

/-- Unit-interval exact almost-everywhere recovery for zero-mean potentials on `(0, 1)`. -/
theorem reconstructDirichletPotential_unit_ae_eq_of_integral_eq_zero
    {σ : ℝ → ℝ}
    (hσ : MemLp σ 2 (volume.restrict (Ioc 0 1)))
    {ν : ℕ → ℝ} (hν : IsDirichletEigenvalueSeq 1 σ ν)
    (hmean : ∫ t in (0 : ℝ)..1, σ t = 0) :
    reconstructDirichletPotential 1 ν (fun n ↦ dirichletNormingConstant 1 σ (ν n)) =ᵐ[
      volume.restrict (Ioc 0 1)] σ :=
  reconstructDirichletPotential_ae_eq_of_integral_eq_zero zero_lt_one hσ hν hmean

end

end SingularSturmLiouville
