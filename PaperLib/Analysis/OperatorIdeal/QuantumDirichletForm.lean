module

public import PaperLib.Analysis.OperatorIdeal.GibbsState
public import PaperLib.Analysis.OperatorIdeal.HilbertSchmidtAlgebra
public import PaperLib.Analysis.Semigroups.SectorialForm.Basic
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
public import TauCeti.Analysis.Semigroups.Basic

/-!
# Quantum Dirichlet Forms and Markovian Semigroups on Hilbert–Schmidt Operators

This module develops operator-ideal foundations for symmetric quantum Dirichlet forms and Markovian
contraction semigroups on the Hilbert–Schmidt algebra `𝒯₂(H)` relative to a positive trace-class
reference operator `ω`.

## Main declarations

* `PaperLib.OperatorIdeal.HermitianHS`: the closed real subspace of self-adjoint Hilbert–Schmidt
  operators.
* `PaperLib.OperatorIdeal.hsPosPart`, `PaperLib.OperatorIdeal.hsNegPart`,
  `PaperLib.OperatorIdeal.hsTruncate`: positive part, negative part, and upper truncation
  `x ∧ ω^{1/2} = x - (x - ω^{1/2})_+` in `𝒯₂(H)`.
* `PaperLib.OperatorIdeal.IsFormCore`, `PaperLib.OperatorIdeal.IsSymmetricClosedForm`: form cores
  and symmetric closed accretive sesquilinear forms on a complex Hilbert space.
* `PaperLib.OperatorIdeal.IsDirichletFormHS`: symmetric quantum Dirichlet forms on `𝒯₂(H)`
  relative to `ω`.
* `PaperLib.OperatorIdeal.IsMarkovSemigroupHS`: Markovian contraction semigroups on `𝒯₂(H)`
  preserving the order interval `[0, ω^{1/2}]`.

## References

* F. Cipriani and J.-L. Sauvageot, *Derivations as square roots of Dirichlet forms*,
  J. Funct. Anal. (2003), doi:10.1016/s0022-1236(03)00085-5.
* E. B. Davies, *Heat Kernels and Spectral Theory*, Cambridge University Press (1989),
  doi:10.1017/cbo9780511566158.
* M. Reed and B. Simon, *Methods of Modern Mathematical Physics*, Academic Press (1972),
  doi:10.1016/b978-0-12-585001-8.x5001-6.
* B. Sz.-Nagy, C. Foias, H. Bercovici, and L. Kérchy, *Harmonic Analysis of Operators on Hilbert
  Space*, Springer (2010), doi:10.1007/978-1-4419-6094-8.

All results are proved under standard Lean axioms.
-/

open scoped InnerProductSpace NNReal
open PaperLib.OperatorIdeal (HilbertSchmidtOp)
open TauCeti (OperatorGauge)

namespace PaperLib.OperatorIdeal

public section

universe u

/-! ### 1. Self-Adjoint Hilbert–Schmidt Subspace -/

/-- The real subspace of self-adjoint Hilbert–Schmidt operators on `H`. -/
def HermitianHS (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] :
    Submodule ℝ (HilbertSchmidtOp ℂ H H) where
  carrier := {x | IsSelfAdjoint x}
  add_mem' hx hy := IsSelfAdjoint.add hx hy
  zero_mem' := IsSelfAdjoint.zero _
  smul_mem' r x hx := by
    change star (r • x) = r • x
    rw [← Complex.coe_smul r x, star_smul, RCLike.star_def, Complex.conj_ofReal, hx.star_eq]

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Unfolding identity for `HermitianHS`. -/
theorem hermitianHS_def :
    (HermitianHS H : Set (HilbertSchmidtOp ℂ H H)) = {x | IsSelfAdjoint x} := by rfl

/-- Membership characterization for `HermitianHS`. -/
@[simp, grind =]
theorem mem_hermitianHS_iff {x : HilbertSchmidtOp ℂ H H} :
    x ∈ HermitianHS H ↔ IsSelfAdjoint x := by rfl

/-- The real subspace of self-adjoint Hilbert–Schmidt operators is closed. -/
theorem isClosed_hermitianHS : IsClosed (HermitianHS H : Set (HilbertSchmidtOp ℂ H H)) := by
  have hstar : Continuous (star : HilbertSchmidtOp ℂ H H → HilbertSchmidtOp ℂ H H) := by
    rw [Metric.continuous_iff]
    intro x ε hε
    refine ⟨ε, hε, fun y hy ↦ ?_⟩
    rw [dist_eq_norm, ← star_sub, HilbertSchmidtOp.norm_star, ← dist_eq_norm]
    exact hy
  simpa [hermitianHS_def, IsSelfAdjoint] using isClosed_eq hstar continuous_id

/-! ### 2. Positive Part, Negative Part, and Truncation in `𝒯₂(H)` -/

private theorem isSelfAdjoint_toCLM_iff {x : HilbertSchmidtOp ℂ H H} :
    IsSelfAdjoint x.toContinuousLinearMap ↔ IsSelfAdjoint x := by
  constructor
  · intro h
    apply OperatorGauge.Carrier.ext
    rw [HilbertSchmidtOp.toContinuousLinearMap_star]
    exact h
  · intro h
    rw [isSelfAdjoint_iff, ContinuousLinearMap.star_eq_adjoint,
      ← HilbertSchmidtOp.toContinuousLinearMap_star]
    exact congrArg OperatorGauge.Carrier.toContinuousLinearMap h

private theorem cfc_posPart_norm_apply_le {T : H →L[ℂ] H} (hT : IsSelfAdjoint T) (v : H) :
    ‖cfc (fun r : ℝ ↦ max r 0) T v‖ ≤ ‖T v‖ := by
  set P : H →L[ℂ] H := cfc (fun r : ℝ ↦ max r 0) T
  have hcont_pos : ContinuousOn (fun r : ℝ ↦ max r 0) (spectrum ℝ T) :=
    (continuous_id.max continuous_const).continuousOn
  have hcont_id : ContinuousOn (fun r : ℝ ↦ r) (spectrum ℝ T) := continuous_id.continuousOn
  have hP_sa : IsSelfAdjoint P := cfc_predicate (fun r : ℝ ↦ max r 0) T
  have hdiff_nonneg : 0 ≤ T * T - P * P := by
    have h1 : T * T = cfc (fun r : ℝ ↦ r * r) T := by
      rw [cfc_mul (fun r : ℝ ↦ r) (fun r : ℝ ↦ r) T hcont_id hcont_id, cfc_id' ℝ T hT]
    have h2 : P * P = cfc (fun r : ℝ ↦ max r 0 * max r 0) T := by
      rw [cfc_mul (fun r : ℝ ↦ max r 0) (fun r : ℝ ↦ max r 0) T hcont_pos hcont_pos]
    rw [h1, h2, ← cfc_sub (fun r : ℝ ↦ r * r) (fun r : ℝ ↦ max r 0 * max r 0) T
      (hcont_id.mul hcont_id) (hcont_pos.mul hcont_pos)]
    refine cfc_nonneg fun r _ ↦ ?_
    rcases le_total r 0 with hr | hr
    · simp [max_eq_right hr]; nlinarith
    · simp [max_eq_left hr]
  have hpos := (ContinuousLinearMap.isPositive_iff_complex (T * T - P * P)).1
    (ContinuousLinearMap.nonneg_iff_isPositive.1 hdiff_nonneg) v
  have hre : 0 ≤ (⟪v, (T * T - P * P) v⟫_ℂ).re := by
    rw [← inner_conj_symm, Complex.conj_re]
    exact hpos.2
  have hinner_sq : ∀ (A : H →L[ℂ] H), IsSelfAdjoint A →
      (⟪v, (A * A) v⟫_ℂ).re = ‖A v‖ ^ 2 := fun A hA ↦ by
    rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
    have hadj : ContinuousLinearMap.adjoint A = A := hA.adjoint_eq
    calc (⟪v, A (A v)⟫_ℂ).re = (⟪v, ContinuousLinearMap.adjoint A (A v)⟫_ℂ).re := by rw [hadj]
      _ = (⟪A v, A v⟫_ℂ).re := by rw [ContinuousLinearMap.adjoint_inner_right]
      _ = ‖A v‖ ^ 2 := by rw [inner_self_eq_norm_sq_to_K]; norm_cast
  have hsq : ‖P v‖ ^ 2 ≤ ‖T v‖ ^ 2 := by
    rw [sub_apply, inner_sub_right, Complex.sub_re,
      hinner_sq T hT, hinner_sq P hP_sa] at hre
    linarith
  nlinarith [norm_nonneg (P v), norm_nonneg (T v)]

/-- The functional-calculus positive part of a Hilbert–Schmidt operator is Hilbert–Schmidt. -/
theorem cfc_posPart_isHilbertSchmidt (x : HilbertSchmidtOp ℂ H H) :
    (cfc (fun r : ℝ ↦ max r 0) x.toContinuousLinearMap).IsHilbertSchmidt := by
  set T : H →L[ℂ] H := x.toContinuousLinearMap
  set P : H →L[ℂ] H := cfc (fun r : ℝ ↦ max r 0) T
  by_cases hT : IsSelfAdjoint T
  · obtain ⟨ι, b, _⟩ := exists_hilbertBasis ℂ H
    rw [ContinuousLinearMap.isHilbertSchmidt_iff_hilbertSchmidtEnergy_ne_top P b]
    have hT_ne : T.hilbertSchmidtEnergy b ≠ ⊤ :=
      (ContinuousLinearMap.isHilbertSchmidt_iff_hilbertSchmidtEnergy_ne_top T b).1
        x.isHilbertSchmidt
    have hle : P.hilbertSchmidtEnergy b ≤ T.hilbertSchmidtEnergy b := by
      rw [ContinuousLinearMap.hilbertSchmidtEnergy_def,
        ContinuousLinearMap.hilbertSchmidtEnergy_def]
      refine tsum_le_tsum fun i ↦ ?_
      gcongr
      simpa [eNorm_le_iff_norm_le] using cfc_posPart_norm_apply_le hT (b i)
    exact ne_top_of_le_ne_top hT_ne hle
  · have hP0 : P = 0 := cfc_apply_of_not_predicate T hT
    rw [hP0]
    exact (0 : HilbertSchmidtOp ℂ H H).isHilbertSchmidt

/-- The positive part `x_+ := cfc (fun r ↦ max r 0) x` of a Hilbert–Schmidt operator `x`.
For self-adjoint `x`, this is the spectral positive part; for non-self-adjoint `x`, the
continuous functional calculus defaults to `0`. -/
noncomputable def hsPosPart (x : HilbertSchmidtOp ℂ H H) : HilbertSchmidtOp ℂ H H :=
  HilbertSchmidtOp.mk' (cfc_posPart_isHilbertSchmidt x)

/-- Unfolding identity for `hsPosPart`. -/
theorem hsPosPart_def (x : HilbertSchmidtOp ℂ H H) :
    hsPosPart x = HilbertSchmidtOp.mk' (cfc_posPart_isHilbertSchmidt x) := by rfl

/-- The underlying bounded operator of `hsPosPart x` is `cfc (fun r ↦ max r 0) x`. -/
@[simp, grind =]
theorem toContinuousLinearMap_hsPosPart (x : HilbertSchmidtOp ℂ H H) :
    (hsPosPart x).toContinuousLinearMap = cfc (fun r : ℝ ↦ max r 0) x.toContinuousLinearMap :=
  HilbertSchmidtOp.toContinuousLinearMap_mk' _

/-- The positive part `hsPosPart x` is nonnegative as a bounded operator. -/
theorem hsPosPart_nonneg (x : HilbertSchmidtOp ℂ H H) :
    0 ≤ (hsPosPart x).toContinuousLinearMap := by
  rw [toContinuousLinearMap_hsPosPart]
  exact cfc_nonneg fun r _ ↦ le_max_right r 0

/-- The positive part `hsPosPart x` is self-adjoint in `𝒯₂(H)`. -/
theorem isSelfAdjoint_hsPosPart (x : HilbertSchmidtOp ℂ H H) :
    IsSelfAdjoint (hsPosPart x) :=
  isSelfAdjoint_toCLM_iff.1 (hsPosPart_nonneg x).isSelfAdjoint

/-- The positive part is contractive in the Hilbert–Schmidt norm: `‖x_+‖₂ ≤ ‖x‖₂`. -/
theorem norm_hsPosPart_le (x : HilbertSchmidtOp ℂ H H) : ‖hsPosPart x‖ ≤ ‖x‖ := by
  set T : H →L[ℂ] H := x.toContinuousLinearMap
  set P : H →L[ℂ] H := cfc (fun r : ℝ ↦ max r 0) T
  rw [HilbertSchmidtOp.norm_eq_hilbertSchmidtNorm, HilbertSchmidtOp.norm_eq_hilbertSchmidtNorm,
    toContinuousLinearMap_hsPosPart]
  change P.hilbertSchmidtNorm ≤ T.hilbertSchmidtNorm
  by_cases hT : IsSelfAdjoint T
  · obtain ⟨ι, b, _⟩ := exists_hilbertBasis ℂ H
    rw [ContinuousLinearMap.hilbertSchmidtNorm_eq_sqrt P b,
      ContinuousLinearMap.hilbertSchmidtNorm_eq_sqrt T b]
    apply Real.sqrt_le_sqrt
    have hT_ne : T.hilbertSchmidtEnergy b ≠ ⊤ :=
      (ContinuousLinearMap.isHilbertSchmidt_iff_hilbertSchmidtEnergy_ne_top T b).1
        x.isHilbertSchmidt
    refine ENNReal.toReal_mono hT_ne ?_
    rw [ContinuousLinearMap.hilbertSchmidtEnergy_def,
      ContinuousLinearMap.hilbertSchmidtEnergy_def]
    refine tsum_le_tsum fun i ↦ ?_
    gcongr
    simpa [eNorm_le_iff_norm_le] using cfc_posPart_norm_apply_le hT (b i)
  · have hP0 : P = 0 := cfc_apply_of_not_predicate T hT
    rw [hP0, ContinuousLinearMap.hilbertSchmidtNorm_zero]
    exact ContinuousLinearMap.hilbertSchmidtNorm_nonneg T

/-- For a nonnegative Hilbert–Schmidt operator `x`, `hsPosPart x = x`. -/
theorem hsPosPart_of_nonneg {x : HilbertSchmidtOp ℂ H H}
    (hx : 0 ≤ x.toContinuousLinearMap) : hsPosPart x = x := by
  apply OperatorGauge.Carrier.ext
  rw [toContinuousLinearMap_hsPosPart]
  have hcongr : cfc (fun r : ℝ ↦ max r 0) x.toContinuousLinearMap =
      cfc (fun r : ℝ ↦ r) x.toContinuousLinearMap :=
    cfc_congr fun r hr ↦ max_eq_left (spectrum_nonneg_of_nonneg hx hr)
  rw [hcongr, cfc_id' ℝ _ hx.isSelfAdjoint]

/-- The negative part `x_- := (-x)_+` of a Hilbert–Schmidt operator `x`. -/
noncomputable def hsNegPart (x : HilbertSchmidtOp ℂ H H) : HilbertSchmidtOp ℂ H H :=
  hsPosPart (-x)

/-- Unfolding identity for `hsNegPart`. -/
theorem hsNegPart_def (x : HilbertSchmidtOp ℂ H H) : hsNegPart x = hsPosPart (-x) := by rfl

/-- The negative part `hsNegPart x` is nonnegative as a bounded operator. -/
theorem hsNegPart_nonneg (x : HilbertSchmidtOp ℂ H H) :
    0 ≤ (hsNegPart x).toContinuousLinearMap := hsPosPart_nonneg (-x)

/-- The negative part `hsNegPart x` is self-adjoint in `𝒯₂(H)`. -/
theorem isSelfAdjoint_hsNegPart (x : HilbertSchmidtOp ℂ H H) :
    IsSelfAdjoint (hsNegPart x) := isSelfAdjoint_hsPosPart (-x)

private theorem toContinuousLinearMap_hsNegPart_eq {x : HilbertSchmidtOp ℂ H H}
    (hx : IsSelfAdjoint x) :
    (hsNegPart x).toContinuousLinearMap =
      cfc (fun r : ℝ ↦ max (-r) 0) x.toContinuousLinearMap := by
  have hT : IsSelfAdjoint x.toContinuousLinearMap := isSelfAdjoint_toCLM_iff.2 hx
  rw [hsNegPart_def, toContinuousLinearMap_hsPosPart,
    OperatorGauge.Carrier.toContinuousLinearMap_neg]
  have hneg : -x.toContinuousLinearMap = cfc (fun r : ℝ ↦ -r) x.toContinuousLinearMap :=
    (cfc_neg_id (R := ℝ) x.toContinuousLinearMap hT).symm
  rw [hneg, ← cfc_comp (fun r : ℝ ↦ max r 0) (fun r : ℝ ↦ -r) x.toContinuousLinearMap hT
    (continuous_id.max continuous_const).continuousOn continuous_neg.continuousOn]
  rfl

/-- Jordan decomposition `x_+ - x_- = x` for a self-adjoint Hilbert–Schmidt operator `x`. -/
theorem hsPosPart_sub_hsNegPart {x : HilbertSchmidtOp ℂ H H} (hx : IsSelfAdjoint x) :
    hsPosPart x - hsNegPart x = x := by
  have hT : IsSelfAdjoint x.toContinuousLinearMap := isSelfAdjoint_toCLM_iff.2 hx
  apply OperatorGauge.Carrier.ext
  rw [OperatorGauge.Carrier.toContinuousLinearMap_sub, toContinuousLinearMap_hsPosPart,
    toContinuousLinearMap_hsNegPart_eq hx,
    ← cfc_sub (fun r : ℝ ↦ max r 0) (fun r : ℝ ↦ max (-r) 0) x.toContinuousLinearMap
      (continuous_id.max continuous_const).continuousOn
      (continuous_neg.max continuous_const).continuousOn]
  have hfun : (fun r : ℝ ↦ max r 0 - max (-r) 0) = (fun r : ℝ ↦ r) := by
    ext r
    rcases le_total r 0 with hr | hr
    · simp [max_eq_right hr, max_eq_left (neg_nonneg.mpr hr)]
    · simp [max_eq_left hr, max_eq_right (neg_nonpos.mpr hr)]
  rw [hfun, cfc_id' ℝ _ hT]

/-- Orthogonality `x_+ x_- = 0` for a self-adjoint Hilbert–Schmidt operator `x`. -/
theorem hsPosPart_mul_hsNegPart {x : HilbertSchmidtOp ℂ H H} (hx : IsSelfAdjoint x) :
    hsPosPart x * hsNegPart x = 0 := by
  have _hT : IsSelfAdjoint x.toContinuousLinearMap := isSelfAdjoint_toCLM_iff.2 hx
  apply OperatorGauge.Carrier.ext
  rw [HilbertSchmidtOp.toContinuousLinearMap_mul, toContinuousLinearMap_hsPosPart,
    toContinuousLinearMap_hsNegPart_eq hx, OperatorGauge.Carrier.toContinuousLinearMap_zero,
    ← ContinuousLinearMap.mul_def,
    ← cfc_mul (fun r : ℝ ↦ max r 0) (fun r : ℝ ↦ max (-r) 0) x.toContinuousLinearMap
      (continuous_id.max continuous_const).continuousOn
      (continuous_neg.max continuous_const).continuousOn]
  have hfun : (fun r : ℝ ↦ max r 0 * max (-r) 0) = 0 := by
    ext r
    rcases le_total r 0 with hr | hr
    · simp [max_eq_right hr]
    · simp [max_eq_right (neg_nonpos.mpr hr)]
  rw [hfun, cfc_zero]

/-- Orthogonality `x_- x_+ = 0` for a self-adjoint Hilbert–Schmidt operator `x`. -/
theorem hsNegPart_mul_hsPosPart {x : HilbertSchmidtOp ℂ H H} (hx : IsSelfAdjoint x) :
    hsNegPart x * hsPosPart x = 0 := by
  have h := congrArg star (hsPosPart_mul_hsNegPart hx)
  rw [star_mul, (isSelfAdjoint_hsPosPart x).star_eq, (isSelfAdjoint_hsNegPart x).star_eq,
    star_zero] at h
  exact h

/-- Upper truncation `x ∧ ω^{1/2} := x - (x - ω^{1/2})_+` relative to a positive trace-class
operator `ω`. -/
noncomputable def hsTruncate (ω : TraceClassEnd H) (hω : IsTraceClassPositive ω)
    (x : HilbertSchmidtOp ℂ H H) : HilbertSchmidtOp ℂ H H :=
  x - hsPosPart (x - stateSqrtHS ω hω)

/-- Unfolding identity for `hsTruncate`. -/
theorem hsTruncate_def (ω : TraceClassEnd H) (hω : IsTraceClassPositive ω)
    (x : HilbertSchmidtOp ℂ H H) :
    hsTruncate ω hω x = x - hsPosPart (x - stateSqrtHS ω hω) := by rfl

/-- The upper truncation of a self-adjoint operator is self-adjoint. -/
theorem isSelfAdjoint_hsTruncate (ω : TraceClassEnd H) (hω : IsTraceClassPositive ω)
    {x : HilbertSchmidtOp ℂ H H} (hx : IsSelfAdjoint x) :
    IsSelfAdjoint (hsTruncate ω hω x) :=
  hx.sub (isSelfAdjoint_hsPosPart _)

/-- The upper truncation always satisfies `x ∧ ω^{1/2} ≤ x`. -/
theorem hsTruncate_le_self (ω : TraceClassEnd H) (hω : IsTraceClassPositive ω)
    (x : HilbertSchmidtOp ℂ H H) :
    (hsTruncate ω hω x).toContinuousLinearMap ≤ x.toContinuousLinearMap := by
  rw [hsTruncate_def, OperatorGauge.Carrier.toContinuousLinearMap_sub]
  exact sub_le_self _ (hsPosPart_nonneg _)

/-- For self-adjoint `x`, the upper truncation satisfies
`x ∧ ω^{1/2} = ω^{1/2} - (ω^{1/2} - x)_+`. -/
theorem hsTruncate_eq_stateSqrtHS_sub (ω : TraceClassEnd H) (hω : IsTraceClassPositive ω)
    {x : HilbertSchmidtOp ℂ H H} (hx : IsSelfAdjoint x) :
    hsTruncate ω hω x = stateSqrtHS ω hω - hsPosPart (stateSqrtHS ω hω - x) := by
  have hy : IsSelfAdjoint (x - stateSqrtHS ω hω) := hx.sub (isSelfAdjoint_stateSqrtHS ω hω)
  have hdec := hsPosPart_sub_hsNegPart hy
  rw [hsNegPart_def, neg_sub] at hdec
  rw [hsTruncate_def]
  calc x - hsPosPart (x - stateSqrtHS ω hω)
      = stateSqrtHS ω hω + (x - stateSqrtHS ω hω) - hsPosPart (x - stateSqrtHS ω hω) := by abel
    _ = stateSqrtHS ω hω + (hsPosPart (x - stateSqrtHS ω hω) - hsPosPart (stateSqrtHS ω hω - x)) -
          hsPosPart (x - stateSqrtHS ω hω) := by rw [hdec]
    _ = stateSqrtHS ω hω - hsPosPart (stateSqrtHS ω hω - x) := by abel

/-- For self-adjoint `x`, the upper truncation satisfies `x ∧ ω^{1/2} ≤ ω^{1/2}`. -/
theorem hsTruncate_le_stateSqrtHS (ω : TraceClassEnd H) (hω : IsTraceClassPositive ω)
    {x : HilbertSchmidtOp ℂ H H} (hx : IsSelfAdjoint x) :
    (hsTruncate ω hω x).toContinuousLinearMap ≤ (stateSqrtHS ω hω).toContinuousLinearMap := by
  rw [hsTruncate_eq_stateSqrtHS_sub ω hω hx, OperatorGauge.Carrier.toContinuousLinearMap_sub]
  exact sub_le_self _ (hsPosPart_nonneg _)

/-- If `x ≤ ω^{1/2}`, then `x ∧ ω^{1/2} = x`. -/
theorem hsTruncate_eq_self_of_le (ω : TraceClassEnd H) (hω : IsTraceClassPositive ω)
    {x : HilbertSchmidtOp ℂ H H}
    (hx : x.toContinuousLinearMap ≤ (stateSqrtHS ω hω).toContinuousLinearMap) :
    hsTruncate ω hω x = x := by
  have hsub_le : (x - stateSqrtHS ω hω).toContinuousLinearMap ≤ 0 := by
    rw [OperatorGauge.Carrier.toContinuousLinearMap_sub]
    exact sub_nonpos.mpr hx
  have hneg_nonneg : 0 ≤ (-(x - stateSqrtHS ω hω)).toContinuousLinearMap := by
    rw [OperatorGauge.Carrier.toContinuousLinearMap_neg]
    exact neg_nonneg.mpr hsub_le
  have hpos0 : hsPosPart (x - stateSqrtHS ω hω) = 0 := by
    have hneg_eq : hsNegPart (x - stateSqrtHS ω hω) = -(x - stateSqrtHS ω hω) :=
      hsPosPart_of_nonneg hneg_nonneg
    have hsa : IsSelfAdjoint (x - stateSqrtHS ω hω) :=
      isSelfAdjoint_toCLM_iff.1 (by
        have := hneg_nonneg.isSelfAdjoint
        rw [OperatorGauge.Carrier.toContinuousLinearMap_neg] at this
        simpa using this.neg)
    have hdec := hsPosPart_sub_hsNegPart hsa
    rw [hneg_eq, sub_neg_eq_add] at hdec
    exact add_right_cancel (hdec.trans (zero_add _).symm)
  rw [hsTruncate_def, hpos0, sub_zero]

/-! ### 3. Form Cores, Symmetric Forms, and Dirichlet Forms -/

section GeneralForms

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- A complex subspace `D` is a **form core** of a closed accretive form `a` if `D ≤ a.domain`
and `D` is dense in the form Hilbert space `FormHilbert a`. -/
def IsFormCore (a : SectorialForm.ClosedAccretiveForm E) (D : Submodule ℂ E) : Prop :=
  D ≤ a.domain ∧ Dense {u : SectorialForm.FormHilbert a | (u.val : E) ∈ D}

/-- Unfolding identity for `IsFormCore`. -/
theorem isFormCore_def (a : SectorialForm.ClosedAccretiveForm E) (D : Submodule ℂ E) :
    IsFormCore a D ↔
      D ≤ a.domain ∧ Dense {u : SectorialForm.FormHilbert a | (u.val : E) ∈ D} := by rfl

/-- Characterization of `IsFormCore`. -/
@[grind =]
theorem isFormCore_iff {a : SectorialForm.ClosedAccretiveForm E} {D : Submodule ℂ E} :
    IsFormCore a D ↔
      D ≤ a.domain ∧ Dense {u : SectorialForm.FormHilbert a | (u.val : E) ∈ D} := by rfl

/-- The full domain `a.domain` is always a form core of `a`. -/
theorem isFormCore_domain (a : SectorialForm.ClosedAccretiveForm E) :
    IsFormCore a a.domain := by
  refine ⟨le_rfl, ?_⟩
  have huniv : {u : SectorialForm.FormHilbert a | (u.val : E) ∈ a.domain} = Set.univ := by
    ext u; simp
  rw [huniv]
  exact dense_univ

/-- A closed accretive form `a` is **symmetric** if `a(u, v) = star (a(v, u))` for all
`u, v ∈ D(a)`. -/
def IsSymmetricClosedForm (a : SectorialForm.ClosedAccretiveForm E) : Prop :=
  ∀ u v : a.domain, a.form u v = star (a.form v u)

/-- Unfolding identity for `IsSymmetricClosedForm`. -/
theorem isSymmetricClosedForm_def (a : SectorialForm.ClosedAccretiveForm E) :
    IsSymmetricClosedForm a ↔ ∀ u v : a.domain, a.form u v = star (a.form v u) := by rfl

/-- Characterization of `IsSymmetricClosedForm`. -/
@[grind =]
theorem isSymmetricClosedForm_iff {a : SectorialForm.ClosedAccretiveForm E} :
    IsSymmetricClosedForm a ↔ ∀ u v : a.domain, a.form u v = star (a.form v u) := by rfl

private theorem closedAccretiveForm_ext {a b : SectorialForm.ClosedAccretiveForm E}
    (hdom : a.domain = b.domain) (hc : a.continuityConst = b.continuityConst)
    (hform : ∀ u v : a.domain, a.form u v = b.form ⟨u.1, hdom ▸ u.2⟩ ⟨v.1, hdom ▸ v.2⟩) :
    a = b := by
  cases a; cases b
  dsimp only at hdom hc hform
  subst hdom; subst hc
  congr 1
  exact LinearMap.ext fun u ↦ LinearMap.ext fun v ↦ hform u v

/-- A closed accretive form is symmetric if and only if it equals its adjoint form. -/
theorem isSymmetricClosedForm_iff_adjoint_eq (a : SectorialForm.ClosedAccretiveForm E) :
    IsSymmetricClosedForm a ↔ a.adjoint = a := by
  constructor
  · intro h
    refine closedAccretiveForm_ext a.adjoint_domain a.adjoint_continuityConst fun u v ↦ ?_
    rw [a.adjoint_form_apply u v]
    exact (h u v).symm
  · intro h u v
    have h1 := a.adjoint_form_apply u v
    have hc : ∀ (b : SectorialForm.ClosedAccretiveForm E) (hb : b = a)
        (u' v' : b.domain), b.form u' v' = a.form ⟨u'.1, hb ▸ u'.2⟩ ⟨v'.1, hb ▸ v'.2⟩ := by
      rintro _ rfl _ _; rfl
    have h2 : a.adjoint.form u v = a.form u v := hc a.adjoint h u v
    exact h2.symm.trans h1

end GeneralForms

/-- A closed accretive form `a` on `𝒯₂(H)` is a **quantum Dirichlet form** relative to a positive
trace-class operator `ω` if it is symmetric, reality-preserving, and contracts both the positive
part `x ↦ x_+` and the upper truncation `x ↦ x ∧ ω^{1/2}` on self-adjoint elements of `D(a)`. -/
def IsDirichletFormHS (ω : TraceClassEnd H) (hω : IsTraceClassPositive ω)
    (a : SectorialForm.ClosedAccretiveForm (HilbertSchmidtOp ℂ H H)) : Prop :=
  IsSymmetricClosedForm a ∧
    (∀ u : a.domain, ∃ hu : star (u : HilbertSchmidtOp ℂ H H) ∈ a.domain,
      (a.form ⟨star u.1, hu⟩ ⟨star u.1, hu⟩).re = (a.form u u).re) ∧
    (∀ u : a.domain, IsSelfAdjoint (u : HilbertSchmidtOp ℂ H H) →
      ∃ hpos : hsPosPart u.1 ∈ a.domain,
        (a.form ⟨hsPosPart u.1, hpos⟩ ⟨hsPosPart u.1, hpos⟩).re ≤ (a.form u u).re) ∧
    (∀ u : a.domain, IsSelfAdjoint (u : HilbertSchmidtOp ℂ H H) →
      ∃ htr : hsTruncate ω hω u.1 ∈ a.domain,
        (a.form ⟨hsTruncate ω hω u.1, htr⟩ ⟨hsTruncate ω hω u.1, htr⟩).re ≤ (a.form u u).re)

/-- Unfolding identity for `IsDirichletFormHS`. -/
theorem isDirichletFormHS_def (ω : TraceClassEnd H) (hω : IsTraceClassPositive ω)
    (a : SectorialForm.ClosedAccretiveForm (HilbertSchmidtOp ℂ H H)) :
    IsDirichletFormHS ω hω a ↔
      IsSymmetricClosedForm a ∧
        (∀ u : a.domain, ∃ hu : star (u : HilbertSchmidtOp ℂ H H) ∈ a.domain,
          (a.form ⟨star u.1, hu⟩ ⟨star u.1, hu⟩).re = (a.form u u).re) ∧
        (∀ u : a.domain, IsSelfAdjoint (u : HilbertSchmidtOp ℂ H H) →
          ∃ hpos : hsPosPart u.1 ∈ a.domain,
            (a.form ⟨hsPosPart u.1, hpos⟩ ⟨hsPosPart u.1, hpos⟩).re ≤ (a.form u u).re) ∧
        (∀ u : a.domain, IsSelfAdjoint (u : HilbertSchmidtOp ℂ H H) →
          ∃ htr : hsTruncate ω hω u.1 ∈ a.domain,
            (a.form ⟨hsTruncate ω hω u.1, htr⟩ ⟨hsTruncate ω hω u.1, htr⟩).re ≤
              (a.form u u).re) := by rfl

/-- Characterization of `IsDirichletFormHS`. -/
@[grind =]
theorem isDirichletFormHS_iff {ω : TraceClassEnd H} {hω : IsTraceClassPositive ω}
    {a : SectorialForm.ClosedAccretiveForm (HilbertSchmidtOp ℂ H H)} :
    IsDirichletFormHS ω hω a ↔
      IsSymmetricClosedForm a ∧
        (∀ u : a.domain, ∃ hu : star (u : HilbertSchmidtOp ℂ H H) ∈ a.domain,
          (a.form ⟨star u.1, hu⟩ ⟨star u.1, hu⟩).re = (a.form u u).re) ∧
        (∀ u : a.domain, IsSelfAdjoint (u : HilbertSchmidtOp ℂ H H) →
          ∃ hpos : hsPosPart u.1 ∈ a.domain,
            (a.form ⟨hsPosPart u.1, hpos⟩ ⟨hsPosPart u.1, hpos⟩).re ≤ (a.form u u).re) ∧
        (∀ u : a.domain, IsSelfAdjoint (u : HilbertSchmidtOp ℂ H H) →
          ∃ htr : hsTruncate ω hω u.1 ∈ a.domain,
            (a.form ⟨hsTruncate ω hω u.1, htr⟩ ⟨hsTruncate ω hω u.1, htr⟩).re ≤
              (a.form u u).re) := by rfl

/-! ### 4. Markovian Contraction Semigroups on `𝒯₂(H)` -/

/-- A contraction semigroup `S` on `𝒯₂(H)` is **Markovian** relative to `ω` if it preserves the
order interval `[0, ω^{1/2}]`. -/
def IsMarkovSemigroupHS (ω : TraceClassEnd H) (hω : IsTraceClassPositive ω)
    (S : TauCeti.Semigroups.ContractionSemigroup (HilbertSchmidtOp ℂ H H)) : Prop :=
  ∀ (t : ℝ≥0) (x : HilbertSchmidtOp ℂ H H),
    0 ≤ x.toContinuousLinearMap →
    x.toContinuousLinearMap ≤ (stateSqrtHS ω hω).toContinuousLinearMap →
    0 ≤ (S t x).toContinuousLinearMap ∧
      (S t x).toContinuousLinearMap ≤ (stateSqrtHS ω hω).toContinuousLinearMap

/-- Unfolding identity for `IsMarkovSemigroupHS`. -/
theorem isMarkovSemigroupHS_def (ω : TraceClassEnd H) (hω : IsTraceClassPositive ω)
    (S : TauCeti.Semigroups.ContractionSemigroup (HilbertSchmidtOp ℂ H H)) :
    IsMarkovSemigroupHS ω hω S ↔
      ∀ (t : ℝ≥0) (x : HilbertSchmidtOp ℂ H H),
        0 ≤ x.toContinuousLinearMap →
        x.toContinuousLinearMap ≤ (stateSqrtHS ω hω).toContinuousLinearMap →
        0 ≤ (S t x).toContinuousLinearMap ∧
          (S t x).toContinuousLinearMap ≤ (stateSqrtHS ω hω).toContinuousLinearMap := by rfl

/-- Characterization of `IsMarkovSemigroupHS`. -/
@[grind =]
theorem isMarkovSemigroupHS_iff {ω : TraceClassEnd H} {hω : IsTraceClassPositive ω}
    {S : TauCeti.Semigroups.ContractionSemigroup (HilbertSchmidtOp ℂ H H)} :
    IsMarkovSemigroupHS ω hω S ↔
      ∀ (t : ℝ≥0) (x : HilbertSchmidtOp ℂ H H),
        0 ≤ x.toContinuousLinearMap →
        x.toContinuousLinearMap ≤ (stateSqrtHS ω hω).toContinuousLinearMap →
        0 ≤ (S t x).toContinuousLinearMap ∧
          (S t x).toContinuousLinearMap ≤ (stateSqrtHS ω hω).toContinuousLinearMap := by rfl

/-! ### 5. Non-Degenerate Witness on `EuclideanSpace ℂ (Fin 2)` -/

private noncomputable def zeroClosedForm (E : Type u) [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] :
    SectorialForm.ClosedAccretiveForm E where
  domain := ⊤
  dense_domain := by simp
  form := 0
  accretive _ := le_rfl
  continuityConst := 1
  continuityConst_pos := zero_lt_one
  continuous_bound _ _ := by
    simp only [LinearMap.zero_apply, norm_zero]
    positivity
  isClosed_form u hu := by
    have hc : CauchySeq (fun k ↦ (u k : E)) := by
      rw [Metric.cauchySeq_iff]
      intro ε hε
      obtain ⟨N, hN⟩ := hu (ε ^ 2) (sq_pos_of_pos hε)
      refine ⟨N, fun m hm k hk ↦ ?_⟩
      have h := hN m hm k hk
      simp only [LinearMap.zero_apply, Complex.zero_re, zero_add, Submodule.coe_sub] at h
      rw [dist_eq_norm]
      nlinarith [norm_nonneg ((u m : E) - (u k : E))]
    obtain ⟨v, hv⟩ := cauchySeq_tendsto_of_complete hc
    refine ⟨⟨v, Submodule.mem_top⟩, fun ε hε ↦ ?_⟩
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hv (Real.sqrt ε) (Real.sqrt_pos.mpr hε)
    refine ⟨N, fun k hk ↦ ?_⟩
    simp only [LinearMap.zero_apply, Complex.zero_re, zero_add, Submodule.coe_sub]
    have h := hN k hk
    rw [dist_eq_norm] at h
    calc ‖(u k : E) - v‖ ^ 2 < (Real.sqrt ε) ^ 2 :=
          sq_lt_sq' (by linarith [norm_nonneg ((u k : E) - v), Real.sqrt_nonneg ε]) h
      _ = ε := Real.sq_sqrt hε.le

private def idContractionSemigroup (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    TauCeti.Semigroups.ContractionSemigroup E where
  toFun _ := ContinuousLinearMap.id ℝ E
  map_zero' := rfl
  map_add' _ _ := rfl
  continuousAt_zero' _ := continuousAt_const
  contracting _ := ContinuousLinearMap.norm_id_le

/-- Non-degenerate joint witness on `EuclideanSpace ℂ (Fin 2)` showing that faithful density
states, quantum Dirichlet forms, and Markovian Hilbert–Schmidt semigroups are jointly
inhabited. -/
private theorem exists_quantumDirichletForm_euclidFinTwo_witness :
    Nontrivial (EuclideanSpace ℂ (Fin 2)) ∧
    ∃ (ω : TraceClassEnd (EuclideanSpace ℂ (Fin 2)))
      (hω : IsFaithfulDensityState ω)
      (a : SectorialForm.ClosedAccretiveForm
        (HilbertSchmidtOp ℂ (EuclideanSpace ℂ (Fin 2)) (EuclideanSpace ℂ (Fin 2))))
      (S : TauCeti.Semigroups.ContractionSemigroup
        (HilbertSchmidtOp ℂ (EuclideanSpace ℂ (Fin 2)) (EuclideanSpace ℂ (Fin 2)))),
      IsDirichletFormHS ω hω.isTraceClassPositive a ∧
      IsMarkovSemigroupHS ω hω.isTraceClassPositive S := by
  obtain ⟨hnt, _, _, _, _, ω, hω, _⟩ :=
    exists_isGibbsTraceClass_and_isFaithfulDensityState
  let a := zeroClosedForm (HilbertSchmidtOp ℂ (EuclideanSpace ℂ (Fin 2))
    (EuclideanSpace ℂ (Fin 2)))
  let S := idContractionSemigroup (HilbertSchmidtOp ℂ (EuclideanSpace ℂ (Fin 2))
    (EuclideanSpace ℂ (Fin 2)))
  have hzero (u v : a.domain) : a.form u v = 0 := rfl
  have ha : IsDirichletFormHS ω hω.isTraceClassPositive a := by
    refine ⟨fun u v ↦ ?_, fun u ↦ ⟨Submodule.mem_top, ?_⟩,
      fun u _ ↦ ⟨Submodule.mem_top, ?_⟩, fun u _ ↦ ⟨Submodule.mem_top, ?_⟩⟩
    · simp [hzero]
    · simp [hzero]
    · simp [hzero]
    · simp [hzero]
  have hS : IsMarkovSemigroupHS ω hω.isTraceClassPositive S := fun _ _ hx0 hxle ↦ ⟨hx0, hxle⟩
  exact ⟨hnt, ω, hω, a, S, ha, hS⟩

end

end PaperLib.OperatorIdeal
