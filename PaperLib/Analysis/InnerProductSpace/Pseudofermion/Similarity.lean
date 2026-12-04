module

public import PaperLib.Analysis.InnerProductSpace.Pseudofermion.Basic

import PaperLib.Analysis.InnerProductSpace.BlockOperator

/-!
# Dimension-Free Bagarello Similarity for Bounded Pseudofermions

Dimension-free similarity characterization of bounded pseudofermionic operator pairs `(a, b)` on
any complete Hilbert space `H` over `RCLike 𝕜` (finite- or infinite-dimensional):

* **Forward similarity**: conjugating a fermionic CAR operator `c` by any unit `T` (in particular,
  any strictly positive operator `T`) or bounded linear equivalence `e` yields a pseudofermionic
  pair `(T ∘L c ∘L T⁻¹, T ∘L c† ∘L T⁻¹)`.
* **Constructive metric operator and backward similarity**: for any pseudofermionic pair `(a, b)`
  on `H` (with zero finite-dimensionality or basis assumptions), the operator
  `S := (a ∘L b) ∘L (a ∘L b)† + b ∘L b†` is self-adjoint, satisfies the uniform lower quadratic-form
  bound `(1 + ‖a‖ ^ 2)⁻¹ * ‖x‖ ^ 2 ≤ Re ⟪S x, x⟫_𝕜` (hence is strictly positive), and satisfies
  the intertwining identity `S ∘L a† = b ∘L S`. Conjugating by `T := CFC.sqrt S` yields the CAR
  operator `c := invSqrt S ∘L a ∘L CFC.sqrt S` with `c† = invSqrt S ∘L b ∘L CFC.sqrt S`,
  `a = T ∘L c ∘L T⁻¹`, and `b = T ∘L c† ∘L T⁻¹`.
* **Infinite-dimensional non-Hermitian witness**: `a = [[1, 1], [-1, -1]]`, `b = [[0, 0], [1, 0]]`
  on `WithLp 2 (lp (fun _ : ℕ ↦ ℂ) 2 × lp (fun _ : ℕ ↦ ℂ) 2)` realizes a concrete
  non-CAR pseudofermion in infinite dimension to which the similarity theorem applies.

## Main declarations

* `PaperLib.ContinuousLinearMap.IsFermionCAR.isPseudofermion_conj_of_isUnit`,
  `PaperLib.ContinuousLinearMap.IsFermionCAR.isPseudofermion_conj_of_isStrictlyPositive`,
  `PaperLib.ContinuousLinearMap.IsFermionCAR.isPseudofermion_conj_equiv`
* `PaperLib.ContinuousLinearMap.IsPseudofermion.metricOp`,
  `PaperLib.ContinuousLinearMap.IsPseudofermion.metricOp_def`,
  `PaperLib.ContinuousLinearMap.IsPseudofermion.re_inner_metricOp_self`,
  `PaperLib.ContinuousLinearMap.IsPseudofermion.lowerFormBoundOn_metricOp`,
  `PaperLib.ContinuousLinearMap.IsPseudofermion.isStrictlyPositive_metricOp`,
  `PaperLib.ContinuousLinearMap.IsPseudofermion.metricOp_comp_adjoint_left`
* `PaperLib.ContinuousLinearMap.IsPseudofermion.carConjugate`,
  `PaperLib.ContinuousLinearMap.IsPseudofermion.carConjugate_def`,
  `PaperLib.ContinuousLinearMap.IsPseudofermion.adjoint_carConjugate`,
  `PaperLib.ContinuousLinearMap.IsPseudofermion.isFermionCAR_carConjugate`,
  `PaperLib.ContinuousLinearMap.IsPseudofermion.eq_cfcSqrt_metricOp_comp_carConjugate`,
  `PaperLib.ContinuousLinearMap.IsPseudofermion`
  `.right_eq_cfcSqrt_metricOp_comp_carConjugate_adjoint`,
  `PaperLib.ContinuousLinearMap.IsPseudofermion.exists_isFermionCAR_conj`,
  `PaperLib.ContinuousLinearMap.IsPseudofermion.exists_isFermionCAR_ringInverse`

## References

* Fabio Bagarello, *Linear pseudo-fermions*, J. Phys. A 45 (2012), no. 44, 444002,
  DOI `10.1088/1751-8113/45/44/444002`.
* Fabio Bagarello and Francesco Gargano, *Model pseudofermionic systems: Connections with
  exceptional points*, Phys. Rev. A 89 (2014), no. 3, 032113,
  DOI `10.1103/PhysRevA.89.032113`.
* Fabio Bagarello, *Pseudo-Bosons and Their Coherent States*, Springer, 2022,
  DOI `10.1007/978-3-030-94999-0`.
* Ole Christensen, *An Introduction to Frames and Riesz Bases*, Birkhäuser Boston, 2003,
  DOI `10.1007/978-0-8176-8224-8`.
-/

public section
noncomputable section

open scoped InnerProductSpace InnerProduct

namespace PaperLib.ContinuousLinearMap

open _root_.ContinuousLinearMap

section ForwardSimilarity

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [CompleteSpace H]

/-- Conjugating a CAR operator `c` by a bounded invertible operator `T` produces a pseudofermionic
pair `(T ∘L c ∘L Ring.inverse T, T ∘L c† ∘L Ring.inverse T)`. -/
theorem IsFermionCAR.isPseudofermion_conj_of_isUnit {c T : H →L[𝕜] H} (hc : IsFermionCAR c)
    (hT : IsUnit T) :
    IsPseudofermion (T ∘L c ∘L Ring.inverse T) (T ∘L c.adjoint ∘L Ring.inverse T) :=
  hc.isPseudofermion.conj_ringInverse hT

/-- Conjugating a CAR operator `c` by a strictly positive operator `T` produces a pseudofermionic
pair `(T ∘L c ∘L Ring.inverse T, T ∘L c† ∘L Ring.inverse T)`. -/
theorem IsFermionCAR.isPseudofermion_conj_of_isStrictlyPositive {c T : H →L[𝕜] H}
    (hc : IsFermionCAR c) (hT : IsStrictlyPositive T) :
    IsPseudofermion (T ∘L c ∘L Ring.inverse T) (T ∘L c.adjoint ∘L Ring.inverse T) :=
  hc.isPseudofermion_conj_of_isUnit hT.isUnit

/-- Conjugating a CAR operator `c` by a continuous linear equivalence `e : H ≃L[𝕜] H` produces a
pseudofermionic pair `(e ∘L c ∘L e⁻¹, e ∘L c† ∘L e⁻¹)`. -/
theorem IsFermionCAR.isPseudofermion_conj_equiv {c : H →L[𝕜] H} (hc : IsFermionCAR c)
    (e : H ≃L[𝕜] H) :
    IsPseudofermion ((e : H →L[𝕜] H) ∘L c ∘L (e.symm : H →L[𝕜] H))
      ((e : H →L[𝕜] H) ∘L c.adjoint ∘L (e.symm : H →L[𝕜] H)) :=
  hc.isPseudofermion.conj_equiv e

end ForwardSimilarity

section MetricOperator

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [CompleteSpace H]

namespace IsPseudofermion

/-- Constructive metric operator `S := (a ∘L b) ∘L (a ∘L b)† + b ∘L b†` associated with a
pseudofermionic pair `(a, b)` in arbitrary (finite or infinite) Hilbert-space dimension. -/
def metricOp (a b : H →L[𝕜] H) : H →L[𝕜] H :=
  (a ∘L b) ∘L (a ∘L b).adjoint + b ∘L b.adjoint

/-- Definitional equation for `PaperLib.ContinuousLinearMap.IsPseudofermion.metricOp`. -/
theorem metricOp_def (a b : H →L[𝕜] H) :
    metricOp a b = (a ∘L b) ∘L (a ∘L b).adjoint + b ∘L b.adjoint := by rfl

/-- Evaluation of `metricOp a b` on `x : H`. -/
@[simp, grind =]
theorem metricOp_apply (a b : H →L[𝕜] H) (x : H) :
    metricOp a b x = (a ∘L b) ((a ∘L b).adjoint x) + b (b.adjoint x) := by rfl

/-- `metricOp a b` is equal to its own adjoint. -/
@[simp, grind =]
theorem adjoint_metricOp (a b : H →L[𝕜] H) : (metricOp a b).adjoint = metricOp a b := by
  simp [metricOp_def]

/-- `metricOp a b` is self-adjoint. -/
theorem isSelfAdjoint_metricOp (a b : H →L[𝕜] H) : IsSelfAdjoint (metricOp a b) :=
  isSelfAdjoint_iff'.mpr (adjoint_metricOp a b)

/-- Quadratic form identity for `metricOp a b`:
`Re ⟪metricOp a b x, x⟫_𝕜 = ‖(a ∘L b)† x‖ ^ 2 + ‖b† x‖ ^ 2`. -/
theorem re_inner_metricOp_self (a b : H →L[𝕜] H) (x : H) :
    RCLike.re ⟪metricOp a b x, x⟫_𝕜 = ‖(a ∘L b).adjoint x‖ ^ 2 + ‖b.adjoint x‖ ^ 2 := by
  have h1 : RCLike.re ⟪((a ∘L b) ∘L (a ∘L b).adjoint) x, x⟫_𝕜 = ‖(a ∘L b).adjoint x‖ ^ 2 := by
    calc RCLike.re ⟪((a ∘L b) ∘L (a ∘L b).adjoint) x, x⟫_𝕜
        = RCLike.re ⟪((a ∘L b).adjoint.adjoint ∘L (a ∘L b).adjoint) x, x⟫_𝕜 := by
          rw [adjoint_adjoint]
      _ = ‖(a ∘L b).adjoint x‖ ^ 2 := (apply_norm_sq_eq_inner_adjoint_left _ x).symm
  have h2 : RCLike.re ⟪(b ∘L b.adjoint) x, x⟫_𝕜 = ‖b.adjoint x‖ ^ 2 := by
    calc RCLike.re ⟪(b ∘L b.adjoint) x, x⟫_𝕜
        = RCLike.re ⟪(b.adjoint.adjoint ∘L b.adjoint) x, x⟫_𝕜 := by rw [adjoint_adjoint]
      _ = ‖b.adjoint x‖ ^ 2 := (apply_norm_sq_eq_inner_adjoint_left _ x).symm
  rw [metricOp_def, add_apply, inner_add_left, map_add, h1, h2]

/-- `metricOp a b` is positive (`0 ≤ metricOp a b`) in the Loewner order. -/
theorem metricOp_nonneg (a b : H →L[𝕜] H) : (0 : H →L[𝕜] H) ≤ metricOp a b := by
  rw [nonneg_iff_isPositive, isPositive_def']
  refine ⟨isSelfAdjoint_metricOp a b, fun x ↦ ?_⟩
  rw [reApplyInnerSelf_apply, re_inner_metricOp_self]
  positivity

/-- Uniform coercivity of `metricOp a b` for any pseudofermionic pair `(a, b)`:
`(1 + ‖a‖ ^ 2)⁻¹ * ‖x‖ ^ 2 ≤ Re ⟪metricOp a b x, x⟫_𝕜`. -/
theorem lowerFormBoundOn_metricOp {a b : H →L[𝕜] H} (hab : IsPseudofermion a b) :
    (metricOp a b).LowerFormBoundOn ⊤ (1 + ‖a‖ ^ 2)⁻¹ := by
  rw [lowerFormBoundOn_iff]
  intro x _
  have hadj_sum : (a ∘L b).adjoint + a.adjoint ∘L b.adjoint = 1 := by
    rw [← adjoint_comp, ← map_add, hab.anticomm, adjoint_one]
  have hx_eq : x = (a ∘L b).adjoint x + a.adjoint (b.adjoint x) := by
    have hx := congrArg (· x) hadj_sum
    simpa only [add_apply, comp_apply, one_apply_eq_self] using hx.symm
  have htri : ‖x‖ ≤ ‖(a ∘L b).adjoint x‖ + ‖a‖ * ‖b.adjoint x‖ := by
    calc ‖x‖ = ‖(a ∘L b).adjoint x + a.adjoint (b.adjoint x)‖ := congrArg norm hx_eq
      _ ≤ ‖(a ∘L b).adjoint x‖ + ‖a.adjoint (b.adjoint x)‖ := norm_add_le _ _
      _ ≤ ‖(a ∘L b).adjoint x‖ + ‖a.adjoint‖ * ‖b.adjoint x‖ :=
        add_le_add_right (le_opNorm a.adjoint (b.adjoint x)) _
      _ = ‖(a ∘L b).adjoint x‖ + ‖a‖ * ‖b.adjoint x‖ := by
        rw [LinearIsometryEquiv.norm_map]
  have hsq_tri := pow_le_pow_left₀ (norm_nonneg x) htri 2
  have hcs : (‖(a ∘L b).adjoint x‖ + ‖a‖ * ‖b.adjoint x‖) ^ 2 ≤
      (1 + ‖a‖ ^ 2) * (‖(a ∘L b).adjoint x‖ ^ 2 + ‖b.adjoint x‖ ^ 2) := by
    nlinarith [sq_nonneg (‖(a ∘L b).adjoint x‖ * ‖a‖ - ‖b.adjoint x‖)]
  rw [re_inner_metricOp_self, inv_mul_le_iff₀ (by positivity)]
  exact hsq_tri.trans hcs

/-- For any pseudofermionic pair `(a, b)`, `metricOp a b` is strictly positive in arbitrary
dimension. -/
theorem isStrictlyPositive_metricOp {a b : H →L[𝕜] H} (hab : IsPseudofermion a b) :
    IsStrictlyPositive (metricOp a b) :=
  isStrictlyPositive_of_lowerFormBoundOn (isSelfAdjoint_metricOp a b) (by positivity)
    hab.lowerFormBoundOn_metricOp

/-- Intertwining identity `metricOp a b ∘L a† = b ∘L metricOp a b` in arbitrary dimension:
both sides equal `b ∘L (a ∘L b)†`. -/
theorem metricOp_comp_adjoint_left {a b : H →L[𝕜] H} (hab : IsPseudofermion a b) :
    metricOp a b ∘L a.adjoint = b ∘L metricOp a b := by
  have hl : metricOp a b ∘L a.adjoint = b ∘L (a ∘L b).adjoint := by
    have h1 : (a ∘L b).adjoint ∘L a.adjoint = 0 := by
      rw [← adjoint_comp, ← comp_assoc, hab.comp_self_left, zero_comp, map_zero]
    calc metricOp a b ∘L a.adjoint
        = ((a ∘L b) ∘L (a ∘L b).adjoint) ∘L a.adjoint + (b ∘L b.adjoint) ∘L a.adjoint := by
          rw [metricOp_def, add_comp]
      _ = (a ∘L b) ∘L ((a ∘L b).adjoint ∘L a.adjoint) + b ∘L (b.adjoint ∘L a.adjoint) := by
          simp only [comp_assoc]
      _ = b ∘L (a ∘L b).adjoint := by
          rw [h1, comp_zero, zero_add, ← adjoint_comp]
  have hr : b ∘L metricOp a b = b ∘L (a ∘L b).adjoint := by
    calc b ∘L metricOp a b
        = b ∘L ((a ∘L b) ∘L (a ∘L b).adjoint) + b ∘L (b ∘L b.adjoint) := by
          rw [metricOp_def, comp_add]
      _ = (b ∘L a ∘L b) ∘L (a ∘L b).adjoint + (b ∘L b) ∘L b.adjoint := by
          simp only [comp_assoc]
      _ = b ∘L (a ∘L b).adjoint := by
          rw [hab.right_comp_left_comp_right, hab.comp_self_right, zero_comp, add_zero]
  exact hl.trans hr.symm

/-- Dual intertwining identity `a ∘L metricOp a b = metricOp a b ∘L b†`. -/
theorem comp_metricOp_eq_metricOp_comp_adjoint_right {a b : H →L[𝕜] H}
    (hab : IsPseudofermion a b) :
    a ∘L metricOp a b = metricOp a b ∘L b.adjoint := by
  have h := congrArg _root_.ContinuousLinearMap.adjoint hab.metricOp_comp_adjoint_left
  simpa only [adjoint_comp, adjoint_metricOp, adjoint_adjoint] using h

end IsPseudofermion

end MetricOperator

section DimensionFreeSimilarity

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [CompleteSpace H] [Algebra ℝ (H →L[𝕜] H)] [IsScalarTower ℝ 𝕜 (H →L[𝕜] H)]

namespace IsPseudofermion

/-- Canonical CAR conjugate `c := invSqrt (metricOp a b) ∘L a ∘L CFC.sqrt (metricOp a b)` of a
pseudofermionic pair `(a, b)` in arbitrary Hilbert-space dimension. -/
def carConjugate (a b : H →L[𝕜] H) : H →L[𝕜] H :=
  invSqrt (metricOp a b) ∘L a ∘L CFC.sqrt (metricOp a b)

/-- Definitional equation for `PaperLib.ContinuousLinearMap.IsPseudofermion.carConjugate`. -/
theorem carConjugate_def (a b : H →L[𝕜] H) :
    carConjugate a b = invSqrt (metricOp a b) ∘L a ∘L CFC.sqrt (metricOp a b) := by rfl

/-- Evaluation of `carConjugate a b` on `x : H`. -/
@[simp, grind =]
theorem carConjugate_apply (a b : H →L[𝕜] H) (x : H) :
    carConjugate a b x = invSqrt (metricOp a b) (a (CFC.sqrt (metricOp a b) x)) := by rfl

/-- Adjoint intertwining for `carConjugate`:
`(carConjugate a b)† = invSqrt (metricOp a b) ∘L b ∘L CFC.sqrt (metricOp a b)`. -/
theorem adjoint_carConjugate {a b : H →L[𝕜] H} (hab : IsPseudofermion a b) :
    (carConjugate a b).adjoint = invSqrt (metricOp a b) ∘L b ∘L CFC.sqrt (metricOp a b) := by
  let S := metricOp a b
  let T := CFC.sqrt S
  let Tinv := invSqrt S
  have hS := hab.isStrictlyPositive_metricOp
  have hTTinv : T ∘L Tinv = 1 := cfcSqrt_comp_invSqrt hS
  have hTinvT : Tinv ∘L T = 1 := invSqrt_comp_cfcSqrt hS
  have hT_sq : T ∘L T = S := cfcSqrt_comp_cfcSqrt hS.nonneg
  change (Tinv ∘L a ∘L T).adjoint = Tinv ∘L b ∘L T
  rw [adjoint_comp, adjoint_comp, adjoint_cfcSqrt, adjoint_invSqrt, comp_assoc]
  calc T ∘L a.adjoint ∘L Tinv
      = (Tinv ∘L T) ∘L (T ∘L a.adjoint ∘L Tinv) := by rw [hTinvT, one_def, id_comp]
    _ = Tinv ∘L ((T ∘L T) ∘L a.adjoint) ∘L Tinv := by simp only [comp_assoc]
    _ = Tinv ∘L (S ∘L a.adjoint) ∘L Tinv := by rw [hT_sq]
    _ = Tinv ∘L (b ∘L S) ∘L Tinv := by rw [hab.metricOp_comp_adjoint_left]
    _ = Tinv ∘L (b ∘L (T ∘L T)) ∘L Tinv := by rw [hT_sq]
    _ = Tinv ∘L b ∘L T ∘L (T ∘L Tinv) := by simp only [comp_assoc]
    _ = Tinv ∘L b ∘L T := by rw [hTTinv, one_def, comp_id]

/-- **Dimension-free Bagarello Similarity Theorem**: for any pseudofermionic pair `(a, b)` on any
complete Hilbert space `H` over `RCLike 𝕜`, `carConjugate a b` satisfies the canonical fermionic
anticommutation relations `IsFermionCAR (carConjugate a b)`. -/
theorem isFermionCAR_carConjugate {a b : H →L[𝕜] H} (hab : IsPseudofermion a b) :
    IsFermionCAR (carConjugate a b) := by
  have hS := hab.isStrictlyPositive_metricOp
  have hp := hab.conj_isUnit (invSqrt (metricOp a b)) (CFC.sqrt (metricOp a b))
    (invSqrt_comp_cfcSqrt hS) (cfcSqrt_comp_invSqrt hS)
  rw [← carConjugate_def, ← hab.adjoint_carConjugate] at hp
  exact ⟨hp.anticomm, hp.comp_self_left⟩

/-- Reconstruction of the lowering operator `a` from `carConjugate a b`:
`a = CFC.sqrt (metricOp a b) ∘L carConjugate a b ∘L invSqrt (metricOp a b)`. -/
theorem eq_cfcSqrt_metricOp_comp_carConjugate {a b : H →L[𝕜] H} (hab : IsPseudofermion a b) :
    a = CFC.sqrt (metricOp a b) ∘L carConjugate a b ∘L invSqrt (metricOp a b) := by
  have h1 := cfcSqrt_comp_invSqrt hab.isStrictlyPositive_metricOp
  calc a = 1 ∘L a ∘L 1 := by rw [one_def, id_comp, comp_id]
    _ = (CFC.sqrt (metricOp a b) ∘L invSqrt (metricOp a b)) ∘L a ∘L
        (CFC.sqrt (metricOp a b) ∘L invSqrt (metricOp a b)) := by rw [h1]
    _ = CFC.sqrt (metricOp a b) ∘L carConjugate a b ∘L invSqrt (metricOp a b) := by
      simp only [carConjugate_def, comp_assoc]

/-- Reconstruction of the raising operator `b` from `(carConjugate a b)†`:
`b = CFC.sqrt (metricOp a b) ∘L (carConjugate a b)† ∘L invSqrt (metricOp a b)`. -/
theorem right_eq_cfcSqrt_metricOp_comp_carConjugate_adjoint {a b : H →L[𝕜] H}
    (hab : IsPseudofermion a b) :
    b = CFC.sqrt (metricOp a b) ∘L (carConjugate a b).adjoint ∘L invSqrt (metricOp a b) := by
  have h1 := cfcSqrt_comp_invSqrt hab.isStrictlyPositive_metricOp
  rw [hab.adjoint_carConjugate]
  calc b = 1 ∘L b ∘L 1 := by rw [one_def, id_comp, comp_id]
    _ = (CFC.sqrt (metricOp a b) ∘L invSqrt (metricOp a b)) ∘L b ∘L
        (CFC.sqrt (metricOp a b) ∘L invSqrt (metricOp a b)) := by rw [h1]
    _ = CFC.sqrt (metricOp a b) ∘L
        (invSqrt (metricOp a b) ∘L b ∘L CFC.sqrt (metricOp a b)) ∘L
        invSqrt (metricOp a b) := by
      simp only [comp_assoc]

/-- Existential summary of **Dimension-Free Bagarello Similarity** via a continuous linear
equivalence `T : H ≃L[𝕜] H` whose underlying operator is strictly positive. -/
theorem exists_isFermionCAR_conj {a b : H →L[𝕜] H} (hab : IsPseudofermion a b) :
    ∃ (T : H ≃L[𝕜] H) (c : H →L[𝕜] H),
      IsStrictlyPositive (T : H →L[𝕜] H) ∧ IsFermionCAR c ∧
      a = (T : H →L[𝕜] H) ∘L c ∘L (T.symm : H →L[𝕜] H) ∧
      b = (T : H →L[𝕜] H) ∘L c.adjoint ∘L (T.symm : H →L[𝕜] H) := by
  have hS := hab.isStrictlyPositive_metricOp
  let T := cfcSqrtEquiv hS
  refine ⟨T, carConjugate a b, isStrictlyPositive_cfcSqrt hS, hab.isFermionCAR_carConjugate,
    ?_, ?_⟩
  · simpa [T, cfcSqrtEquiv_def, toContinuousLinearMap_cfcSqrtEquiv_symm] using
      hab.eq_cfcSqrt_metricOp_comp_carConjugate
  · simpa [T, cfcSqrtEquiv_def, toContinuousLinearMap_cfcSqrtEquiv_symm] using
      hab.right_eq_cfcSqrt_metricOp_comp_carConjugate_adjoint

/-- Existential summary of **Dimension-Free Bagarello Similarity** via a strictly positive operator
`T` and `Ring.inverse T`. -/
theorem exists_isFermionCAR_ringInverse {a b : H →L[𝕜] H} (hab : IsPseudofermion a b) :
    ∃ (c T : H →L[𝕜] H), IsFermionCAR c ∧ IsStrictlyPositive T ∧
      a = T ∘L c ∘L Ring.inverse T ∧ b = T ∘L c.adjoint ∘L Ring.inverse T := by
  have hS := hab.isStrictlyPositive_metricOp
  refine ⟨carConjugate a b, CFC.sqrt (metricOp a b), hab.isFermionCAR_carConjugate,
    isStrictlyPositive_cfcSqrt hS, ?_, ?_⟩
  · rw [← invSqrt_eq_ringInverse_cfcSqrt hS]
    exact hab.eq_cfcSqrt_metricOp_comp_carConjugate
  · rw [← invSqrt_eq_ringInverse_cfcSqrt hS]
    exact hab.right_eq_cfcSqrt_metricOp_comp_carConjugate_adjoint

end IsPseudofermion

end DimensionFreeSimilarity

section InfiniteDimWitness

private lemma lp_smul_apply (c : ℂ) (f : lp (fun _ : ℕ ↦ ℂ) 2) (i : ℕ) :
    (c • f : lp (fun _ : ℕ ↦ ℂ) 2) i = c * f i := by
  rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]

private lemma lp_sum_apply {ι : Type*} (s : Finset ι) (g : ι → lp (fun _ : ℕ ↦ ℂ) 2) (i : ℕ) :
    (∑ n ∈ s, g n : lp (fun _ : ℕ ↦ ℂ) 2) i = ∑ n ∈ s, g n i := by
  change (⇑(∑ n ∈ s, g n)) i = ∑ n ∈ s, (⇑(g n)) i
  rw [lp.coeFn_sum, Finset.sum_apply]

private lemma lp_add_apply (f g : lp (fun _ : ℕ ↦ ℂ) 2) (i : ℕ) :
    (f + g : lp (fun _ : ℕ ↦ ℂ) 2) i = f i + g i := by
  rw [lp.coeFn_add, Pi.add_apply]

private lemma infDim_not_finiteDimensional :
    ¬ FiniteDimensional ℂ (WithLp 2 (lp (fun _ : ℕ ↦ ℂ) 2 × lp (fun _ : ℕ ↦ ℂ) 2)) := by
  intro hfd
  let E := lp (fun _ : ℕ ↦ ℂ) 2
  let H := WithLp 2 (E × E)
  let f : ℕ → H := fun n ↦ WithLp.toLp 2 (lp.single (E := fun _ : ℕ ↦ ℂ) 2 n (1 : ℂ), 0)
  have hli : LinearIndependent ℂ f := by
    rw [linearIndependent_iff']
    intro s c hc i his
    have hfst : (WithLp.fstL 2 ℂ E E (∑ n ∈ s, c n • f n)) i = 0 := by rw [hc, map_zero]; rfl
    have hsum : (WithLp.fstL 2 ℂ E E (∑ n ∈ s, c n • f n)) i =
        ∑ n ∈ s, c n * lp.single (E := fun _ : ℕ ↦ ℂ) 2 n (1 : ℂ) i := by
      simp only [f, map_sum, map_smul, WithLp.fstL_apply, WithLp.toLp_fst]
      rw [lp_sum_apply]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [lp_smul_apply]
    rw [hsum, Finset.sum_eq_single i
      (fun n _ hni ↦ by simp [lp.single_apply, hni.symm])
      (fun hi ↦ absurd his hi)] at hfst
    simpa [lp.single_apply_self] using hfst
  have hfin : (Finset.univ : Finset (Fin (Module.finrank ℂ H + 1))).card ≤ Module.finrank ℂ H := by
    have hli' := hli.comp ((↑) : Fin (Module.finrank ℂ H + 1) → ℕ) Fin.val_injective
    exact hli'.fintype_card_le_finrank
  simp only [Finset.card_univ, Fintype.card_fin] at hfin
  omega

/-- **Infinite-dimensional non-Hermitian pseudofermion witness**: on the infinite-dimensional
Hilbert space `H := WithLp 2 (lp (fun _ : ℕ ↦ ℂ) 2 × lp (fun _ : ℕ ↦ ℂ) 2)`, the `2 × 2` block
operators `a := blockOp 1 1 (-1) (-1)` and `b := blockOp 0 0 1 0` form a non-CAR, non-adjoint
pseudofermionic pair (`IsPseudofermion a b`, `¬ IsFermionCAR a`, `b ≠ a†`), and are similar via a
strictly positive `T : H ≃L[ℂ] H` to a genuine CAR pair `(c, c†)`. -/
private theorem isPseudofermion_infiniteDimensional_witness :
    let E := lp (fun _ : ℕ ↦ ℂ) 2
    let H := WithLp 2 (E × E)
    let a : H →L[ℂ] H := blockOp 1 1 (-1) (-1)
    let b : H →L[ℂ] H := blockOp 0 0 1 0
    ¬ FiniteDimensional ℂ H ∧ IsPseudofermion a b ∧ ¬ IsFermionCAR a ∧ b ≠ a.adjoint ∧
      ∃ (T : H ≃L[ℂ] H) (c : H →L[ℂ] H),
        IsStrictlyPositive (T : H →L[ℂ] H) ∧ IsFermionCAR c ∧
        a = (T : H →L[ℂ] H) ∘L c ∘L (T.symm : H →L[ℂ] H) ∧
        b = (T : H →L[ℂ] H) ∘L c.adjoint ∘L (T.symm : H →L[ℂ] H) := by
  intro E H a b
  have hab : IsPseudofermion a b := by
    refine ⟨?_, ?_, ?_⟩ <;>
      · ext x
        refine WithLp.ofLp_injective 2 <| Prod.ext ?_ ?_ <;> simp [H, a, b]
  let u : E := lp.single (E := fun _ : ℕ ↦ ℂ) 2 0 (1 : ℂ)
  let v : H := WithLp.toLp 2 (u, 0)
  have hu0 : u 0 = 1 := lp.single_apply_self (E := fun _ : ℕ ↦ ℂ) 2 0 (1 : ℂ)
  have hadj : a.adjoint = blockOp (1 : E →L[ℂ] E) (-1) 1 (-1) := by
    dsimp only [H, a]
    rw [adjoint_blockOp, map_neg, adjoint_one]
  have hnot_car : ¬ IsFermionCAR a := by
    intro hc
    have hv := congrArg (fun T : H →L[ℂ] H ↦ (WithLp.fstL 2 ℂ E E (T v)) 0) hc.anticomm
    simp only [add_apply, comp_apply, one_apply_eq_self, map_add] at hv
    have hv1 : (a (a.adjoint v)).fst = (2 : ℂ) • u := by
      rw [hadj]
      simp [H, a, v, two_smul]
    have hv2 : (a.adjoint (a v)).fst = (2 : ℂ) • u := by
      rw [hadj]
      simp [H, a, v, two_smul]
    rw [WithLp.fstL_apply, WithLp.fstL_apply, WithLp.fstL_apply, hv1, hv2, lp_add_apply,
      lp_smul_apply, hu0] at hv
    simp only [v, WithLp.toLp_fst, hu0] at hv
    norm_num at hv
  have hne_adj : b ≠ a.adjoint := by
    intro hba
    have hv := congrArg (fun T : H →L[ℂ] H ↦ (T v).fst 0) hba
    rw [hadj] at hv
    simp [H, b, v, hu0] at hv
  exact ⟨infDim_not_finiteDimensional, hab, hnot_car, hne_adj, hab.exists_isFermionCAR_conj⟩

end InfiniteDimWitness

end PaperLib.ContinuousLinearMap
