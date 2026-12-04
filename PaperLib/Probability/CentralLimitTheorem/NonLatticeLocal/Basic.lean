module

public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import Mathlib.Probability.Moments.Variance

import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion
import TauCeti.MeasureTheory.Measure.CharacteristicFunction.Lattice

/-!
# Non-Lattice Measures on `ℝ` and Characteristic-Function Contraction

This module defines the two-sided local-CLT non-lattice property `ProbabilityTheory.IsNonLattice`
for Borel measures on `ℝ`, forbidding concentration on any shifted lattice `a + b ℤ` (`a, b ∈ ℝ`),
establishes basic closure and affine-invariance properties, characterizes non-lattice probability
measures via `‖charFun μ t‖ < 1` for all `t ≠ 0`, and derives uniform compact strict contraction
on frequency annuli `δ ≤ |t| ≤ A`.

Unlike the unshifted renewal-theoretic predicate `MeasureTheory.Measure.IsNonLattice` (which
forbids concentration on `b ℤ`), `ProbabilityTheory.IsNonLattice μ` forbids concentration on any
*translated* lattice `a + b ℤ`, which is the sharp condition governing Stone's non-lattice local
central limit theorem.

## Main declarations

* `ProbabilityTheory.IsNonLattice`, `ProbabilityTheory.isNonLattice_def`,
  `ProbabilityTheory.isNonLattice_iff`, `ProbabilityTheory.isNonLattice_iff_forall_pos`:
  definition and positive-span equivalence.
* `ProbabilityTheory.not_isNonLattice_zero`, `ProbabilityTheory.not_isNonLattice_dirac`,
  `ProbabilityTheory.isNonLattice_of_nullSingletonClass`,
  `ProbabilityTheory.IsNonLattice.of_absolutelyContinuous`,
  `ProbabilityTheory.isNonLattice_map_add_const_iff`,
  `ProbabilityTheory.isNonLattice_map_const_add_iff`,
  `ProbabilityTheory.isNonLattice_map_const_mul_iff`,
  `ProbabilityTheory.isNonLattice_map_affine_iff`,
  `ProbabilityTheory.not_ae_eq_const_of_variance_pos`: degenerate counterexamples, atomless
  criterion, absolute-continuity transfer, affine invariance, and positive-variance exclusion.
* `ProbabilityTheory.isNonLattice_iff_forall_ne_zero_norm_charFun_lt_one`,
  `ProbabilityTheory.exists_lt_one_forall_Icc_norm_charFun_le`,
  `ProbabilityTheory.exists_lt_one_forall_abs_mem_Icc_norm_charFun_le`: characteristic-function
  modulus characterization and uniform compact contraction.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Real Set
open scoped RealInnerProductSpace Topology

namespace ProbabilityTheory

/-! ### Non-Lattice Measures on `ℝ` and Characteristic Contraction -/

/-- A Borel measure `μ` on `ℝ` is *non-lattice* (in the two-sided local-CLT sense) if it is not
almost everywhere concentrated on any shifted lattice `a + b ℤ` (`a, b ∈ ℝ`). -/
def IsNonLattice (μ : Measure ℝ) : Prop :=
  ∀ a b : ℝ, ¬ (∀ᵐ x ∂μ, ∃ k : ℤ, x = a + (k : ℝ) * b)

/-- Definitional unfolding of `ProbabilityTheory.IsNonLattice`. -/
theorem isNonLattice_def (μ : Measure ℝ) :
    IsNonLattice μ = ∀ a b : ℝ, ¬ (∀ᵐ x ∂μ, ∃ k : ℤ, x = a + (k : ℝ) * b) := rfl

/-- Characterization of `ProbabilityTheory.IsNonLattice`. -/
@[simp, grind =]
theorem isNonLattice_iff {μ : Measure ℝ} :
    IsNonLattice μ ↔ ∀ a b : ℝ, ¬ (∀ᵐ x ∂μ, ∃ k : ℤ, x = a + (k : ℝ) * b) := Iff.rfl

/-- `IsNonLattice μ` is equivalent to forbidding concentration on `a + b ℤ` for all `a ∈ ℝ` and
strictly positive spans `b > 0`. -/
theorem isNonLattice_iff_forall_pos {μ : Measure ℝ} :
    IsNonLattice μ ↔ ∀ a : ℝ, ∀ b > 0, ¬ (∀ᵐ x ∂μ, ∃ k : ℤ, x = a + (k : ℝ) * b) := by
  refine ⟨fun h a b _ ↦ h a b, fun h a b ↦ ?_⟩
  rcases lt_trichotomy b 0 with hb | rfl | hb
  · intro hae
    refine h a (-b) (neg_pos.mpr hb) ?_
    filter_upwards [hae] with x ⟨k, hx⟩
    exact ⟨-k, by rw [hx]; push_cast; ring⟩
  · intro hae
    refine h a 1 zero_lt_one ?_
    filter_upwards [hae] with x ⟨k, hx⟩
    exact ⟨0, by simp [hx]⟩
  · exact h a b hb

/-- The zero measure on `ℝ` is not non-lattice. -/
theorem not_isNonLattice_zero : ¬ IsNonLattice (0 : Measure ℝ) := by
  intro h; exact h 0 1 (by rw [ae_iff]; simp)

/-- No Dirac mass `δ_a` on `ℝ` is non-lattice. -/
theorem not_isNonLattice_dirac (a : ℝ) : ¬ IsNonLattice (Measure.dirac a) := by
  intro h
  exact h a 1 (by rw [ae_dirac_eq]; exact Filter.eventually_pure.mpr ⟨0, by simp⟩)

/-- Any nonzero atomless measure on `ℝ` is non-lattice. -/
theorem isNonLattice_of_nullSingletonClass {μ : Measure ℝ} [NullSingletonClass μ]
    (hμ : μ ≠ 0) : IsNonLattice μ := by
  intro a b hae
  have hnull : μ (Set.range fun k : ℤ ↦ a + (k : ℝ) * b) = 0 :=
    (Set.countable_range _).measure_zero μ
  have hsub : ∀ᵐ x ∂μ, x ∈ (Set.range fun k : ℤ ↦ a + (k : ℝ) * b)ᶜ :=
    mem_ae_iff.mpr (by simpa only [Set.ofPred_mem_eq, compl_compl] using hnull)
  have hfalse : ∀ᵐ (_ : ℝ) ∂μ, False := by
    filter_upwards [hae, hsub] with x ⟨k, hk⟩ hnot
    exact hnot ⟨k, hk.symm⟩
  have huniv : μ Set.univ = 0 := by
    rw [ae_iff] at hfalse
    simpa using hfalse
  exact hμ (Measure.measure_univ_eq_zero.mp huniv)

/-- Contravariant monotonicity under absolute continuity: if `ν ≪ μ` and `ν` is non-lattice,
then `μ` is non-lattice. -/
theorem IsNonLattice.of_absolutelyContinuous {μ ν : Measure ℝ} (hν : IsNonLattice ν)
    (h : ν ≪ μ) : IsNonLattice μ :=
  fun a b hae ↦ hν a b (h.ae_le hae)

private lemma measurableSet_shiftedLattice (a b : ℝ) :
    MeasurableSet {x : ℝ | ∃ k : ℤ, x = a + (k : ℝ) * b} := by
  have heq : {x : ℝ | ∃ k : ℤ, x = a + (k : ℝ) * b} =
      Set.range fun k : ℤ ↦ a + (k : ℝ) * b := by
    ext x; simp [eq_comm]
  rw [heq]; exact (Set.countable_range _).measurableSet

/-- Translation invariance of `IsNonLattice` under right addition `x ↦ x + c`. -/
theorem isNonLattice_map_add_const_iff {μ : Measure ℝ} (c : ℝ) :
    IsNonLattice (μ.map (· + c)) ↔ IsNonLattice μ := by
  have hm : AEMeasurable (fun x : ℝ ↦ x + c) μ := (measurable_id.add_const c).aemeasurable
  simp only [isNonLattice_iff]
  constructor
  · intro h a b hae
    refine h (a + c) b ((ae_map_iff hm (measurableSet_shiftedLattice (a + c) b)).mpr ?_)
    filter_upwards [hae] with x ⟨k, hk⟩
    exact ⟨k, by rw [hk]; ring⟩
  · intro h a b hae
    refine h (a - c) b ?_
    filter_upwards [(ae_map_iff hm (measurableSet_shiftedLattice a b)).mp hae] with x ⟨k, hk⟩
    exact ⟨k, by linarith⟩

/-- Translation invariance of `IsNonLattice` under left addition `x ↦ c + x`. -/
theorem isNonLattice_map_const_add_iff {μ : Measure ℝ} (c : ℝ) :
    IsNonLattice (μ.map (c + ·)) ↔ IsNonLattice μ := by
  simpa only [add_comm c] using isNonLattice_map_add_const_iff (μ := μ) c

/-- Scaling invariance of `IsNonLattice` under nonzero scalar multiplication `x ↦ c * x`. -/
theorem isNonLattice_map_const_mul_iff {μ : Measure ℝ} {c : ℝ} (hc : c ≠ 0) :
    IsNonLattice (μ.map (c * ·)) ↔ IsNonLattice μ := by
  have hm : AEMeasurable (fun x : ℝ ↦ c * x) μ := (measurable_const.mul measurable_id).aemeasurable
  simp only [isNonLattice_iff]
  constructor
  · intro h a b hae
    refine h (c * a) (c * b)
      ((ae_map_iff hm (measurableSet_shiftedLattice (c * a) (c * b))).mpr ?_)
    filter_upwards [hae] with x ⟨k, hk⟩
    exact ⟨k, by rw [hk]; ring⟩
  · intro h a b hae
    refine h (a / c) (b / c) ?_
    filter_upwards [(ae_map_iff hm (measurableSet_shiftedLattice a b)).mp hae] with x ⟨k, hk⟩
    exact ⟨k, by field_simp [hc] at hk ⊢; linarith⟩

/-- Affine invariance of `IsNonLattice` under `x ↦ a + b * x` for `b ≠ 0`. -/
theorem isNonLattice_map_affine_iff {μ : Measure ℝ} (a : ℝ) {b : ℝ} (hb : b ≠ 0) :
    IsNonLattice (μ.map (fun x ↦ a + b * x)) ↔ IsNonLattice μ := by
  have hcomp : (fun x : ℝ ↦ a + b * x) = (a + ·) ∘ (b * ·) := rfl
  rw [hcomp, ← Measure.map_map (by fun_prop : Measurable fun y : ℝ ↦ a + y)
      (by fun_prop : Measurable fun x : ℝ ↦ b * x),
    show (fun y : ℝ ↦ a + y) = (a + ·) from rfl,
    isNonLattice_map_const_add_iff,
    show (fun x : ℝ ↦ b * x) = (b * ·) from rfl,
    isNonLattice_map_const_mul_iff hb]

/-- Positive variance excludes degenerate point-mass concentration (`b = 0`). -/
theorem not_ae_eq_const_of_variance_pos {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hv : 0 < variance id μ) (a : ℝ) : ¬ (∀ᵐ x ∂μ, x = a) := by
  intro hae
  have hmean : ∫ x : ℝ, (fun _ : ℝ ↦ a) x ∂μ = a := by
    rw [integral_const, probReal_univ, one_smul]
  have h0 : variance id μ = 0 := by
    have hae' : (id : ℝ → ℝ) =ᵐ[μ] fun _ ↦ a := hae
    rw [variance_congr hae', variance_eq_integral aemeasurable_const, hmean]
    simp
  linarith

private lemma norm_charFun_eq_one_of_not_isNonLattice {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h : ¬ IsNonLattice μ) : ∃ t : ℝ, t ≠ 0 ∧ ‖charFun μ t‖ = 1 := by
  rw [isNonLattice_iff] at h
  push Not at h
  obtain ⟨a, b, hae⟩ := h
  by_cases hb : b = 0
  · subst hb
    refine ⟨1, one_ne_zero, ?_⟩
    have hcf : charFun μ 1 = Complex.exp ((a : ℂ) * Complex.I) := by
      rw [charFun_apply_real]
      have hae' : (fun x : ℝ ↦ Complex.exp (((1 : ℝ) : ℂ) * (x : ℂ) * Complex.I)) =ᵐ[μ]
          fun _ ↦ Complex.exp ((a : ℂ) * Complex.I) := by
        filter_upwards [hae] with x ⟨k, hk⟩
        have hxa : x = a := by simpa using hk
        rw [hxa, Complex.ofReal_one, one_mul]
      rw [integral_congr_ae hae', integral_const, probReal_univ, one_smul]
    rw [hcf, Complex.norm_exp_ofReal_mul_I]
  · refine ⟨2 * Real.pi / b, div_ne_zero Real.two_pi_pos.ne' hb, ?_⟩
    set t : ℝ := 2 * Real.pi / b
    have hcf : charFun μ t = Complex.exp (((t * a : ℝ) : ℂ) * Complex.I) := by
      rw [charFun_apply_real]
      have hae' : (fun x : ℝ ↦ Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I)) =ᵐ[μ]
          fun _ ↦ Complex.exp (((t * a : ℝ) : ℂ) * Complex.I) := by
        filter_upwards [hae] with x ⟨k, hk⟩
        have harg : (t : ℂ) * (x : ℂ) * Complex.I =
            ((t * a : ℝ) : ℂ) * Complex.I + (k : ℂ) * (2 * Real.pi * Complex.I) := by
          rw [hk]; dsimp only [t]; push_cast; field_simp [hb]
        rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
      rw [integral_congr_ae hae', integral_const, probReal_univ, one_smul]
    rw [hcf, Complex.norm_exp_ofReal_mul_I]

private lemma not_isNonLattice_of_norm_charFun_eq_one {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {t : ℝ} (ht : t ≠ 0) (hnorm : ‖charFun μ t‖ = 1) : ¬ IsNonLattice μ := by
  set θ : ℝ := Complex.arg (charFun μ t)
  have hcf_eq : charFun μ t = Complex.exp ((θ : ℂ) * Complex.I) := by
    have h := Complex.norm_mul_exp_arg_mul_I (charFun μ t)
    rw [hnorm, Complex.ofReal_one, one_mul] at h
    exact h.symm
  set r : ℝ := -(θ / t)
  have hmap_one : charFun (μ.map (· + r)) t = 1 := by
    rw [charFun_map_add_const r t, hcf_eq, RCLike.inner_apply, conj_trivial]
    have hrt : ((t * r : ℝ) : ℂ) * Complex.I = -(θ : ℂ) * Complex.I := by
      dsimp only [r]; push_cast; field_simp [ht]
    rw [hrt, ← Complex.exp_add]
    simp
  have hprob : IsProbabilityMeasure (μ.map (· + r)) :=
    ⟨by rw [Measure.map_apply (by fun_prop : Measurable fun x : ℝ ↦ x + r) MeasurableSet.univ,
      Set.preimage_univ, measure_univ]⟩
  have hae_map := (charFun_eq_one_iff_ae_inner_mem_int_mul (μ := μ.map (· + r)) t).mp hmap_one
  have hset_meas : MeasurableSet {y : ℝ | ∃ k : ℤ, ⟪y, t⟫ = (k : ℝ) * (2 * Real.pi)} := by
    have heq : {y : ℝ | ∃ k : ℤ, ⟪y, t⟫ = (k : ℝ) * (2 * Real.pi)} =
        Set.range fun k : ℤ ↦ (k : ℝ) * (2 * Real.pi) / t := by
      ext y
      simp only [Set.mem_ofPred_eq, Set.mem_range, RCLike.inner_apply, conj_trivial]
      constructor
      · rintro ⟨k, hk⟩; refine ⟨k, ?_⟩; field_simp [ht]; linarith
      · rintro ⟨k, rfl⟩; refine ⟨k, ?_⟩; field_simp [ht]
    rw [heq]; exact (Set.countable_range _).measurableSet
  have hae_μ : ∀ᵐ x ∂μ, ∃ k : ℤ, ⟪x + r, t⟫ = (k : ℝ) * (2 * Real.pi) :=
    (ae_map_iff (measurable_id.add_const r).aemeasurable hset_meas).mp hae_map
  intro hnl
  refine hnl (-r) (2 * Real.pi / t) ?_
  filter_upwards [hae_μ] with x ⟨k, hk⟩
  rw [RCLike.inner_apply, conj_trivial] at hk
  refine ⟨k, ?_⟩
  field_simp [ht]
  linarith

/-- **Characteristic-function characterization of non-lattice laws**: a probability measure `μ` on
`ℝ` is non-lattice if and only if `‖charFun μ t‖ < 1` for every nonzero frequency `t ≠ 0`. -/
theorem isNonLattice_iff_forall_ne_zero_norm_charFun_lt_one {μ : Measure ℝ}
    [IsProbabilityMeasure μ] :
    IsNonLattice μ ↔ ∀ t : ℝ, t ≠ 0 → ‖charFun μ t‖ < 1 := by
  constructor
  · intro hnl t ht
    rcases (norm_charFun_le_one (μ := μ) t).lt_or_eq with hlt | heq
    · exact hlt
    · exact absurd hnl (not_isNonLattice_of_norm_charFun_eq_one ht heq)
  · intro hlt
    by_contra hnl
    obtain ⟨t, ht, heq⟩ := norm_charFun_eq_one_of_not_isNonLattice hnl
    exact (hlt t ht).ne heq

/-- **Uniform compact strict contraction on `[δ, A]`**: if `μ` is a non-lattice probability
measure on `ℝ` and `0 < δ ≤ A`, then `sup_{t ∈ [δ, A]} ‖charFun μ t‖ < 1`. -/
theorem exists_lt_one_forall_Icc_norm_charFun_le {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : IsNonLattice μ) {δ A : ℝ} (hδ : 0 < δ) (hδA : δ ≤ A) :
    ∃ ρ < 1, 0 ≤ ρ ∧ ∀ t ∈ Set.Icc δ A, ‖charFun μ t‖ ≤ ρ := by
  obtain ⟨t₀, ht₀, hmax⟩ := isCompact_Icc.exists_isMaxOn (f := fun t : ℝ ↦ ‖charFun μ t‖)
    ⟨δ, le_rfl, hδA⟩ (continuous_charFun (μ := μ)).norm.continuousOn
  have ht₀_ne : t₀ ≠ 0 := (lt_of_lt_of_le hδ ht₀.1).ne'
  exact ⟨‖charFun μ t₀‖, isNonLattice_iff_forall_ne_zero_norm_charFun_lt_one.mp hμ t₀ ht₀_ne,
    norm_nonneg _, fun t ht ↦ hmax ht⟩

/-- **Symmetric uniform compact strict contraction on `{δ ≤ |t| ≤ A}`** for a non-lattice
probability measure `μ` on `ℝ` (`0 < δ ≤ A`). -/
theorem exists_lt_one_forall_abs_mem_Icc_norm_charFun_le {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : IsNonLattice μ) {δ A : ℝ} (hδ : 0 < δ) (hδA : δ ≤ A) :
    ∃ ρ < 1, 0 ≤ ρ ∧ ∀ t : ℝ, δ ≤ |t| → |t| ≤ A → ‖charFun μ t‖ ≤ ρ := by
  obtain ⟨ρ, hρ1, hρ0, hρ⟩ := exists_lt_one_forall_Icc_norm_charFun_le hμ hδ hδA
  refine ⟨ρ, hρ1, hρ0, fun t hlo hhi ↦ ?_⟩
  rcases le_total 0 t with ht | ht
  · exact hρ t ⟨by rwa [abs_of_nonneg ht] at hlo, by rwa [abs_of_nonneg ht] at hhi⟩
  · have hneg : -t ∈ Set.Icc δ A :=
      ⟨by rwa [abs_of_nonpos ht] at hlo, by rwa [abs_of_nonpos ht] at hhi⟩
    have hnorm : ‖charFun μ t‖ = ‖charFun μ (-t)‖ := by
      rw [charFun_neg, Complex.norm_conj]
    rw [hnorm]
    exact hρ (-t) hneg

end ProbabilityTheory
