module

public import TauCeti.Analysis.Holder.Algebra

import Mathlib.Analysis.Normed.Ring.Units
import TauCeti.Topology.MetricSpace.Holder

/-!
# Inversion, Units, and Spectral Permanence in Bounded Hölder Algebras

This module develops Wiener–Hölder inverse permanence, unit-group characterizations, quantitative
inverse norm estimates, and compact-domain spectral formulas for the normed algebra
`TauCeti.HolderSpace α X A` of bounded continuous globally `α`-Hölder functions with values in a
unital normed ring or unital real normed algebra `A`.

## Main declarations

* `HolderOnWith.ringInverse`, `HolderWith.ringInverse`: if `f : X → A` is `(C, α)`-Hölder on `s`
  (or globally) and takes unit values with `‖Ring.inverse (f x)‖ ≤ M`, then
  `x ↦ Ring.inverse (f x)` is `(M ^ 2 * C, α)`-Hölder on `s` (or globally).
* `TauCeti.HolderSpace.isUnit_apply`, `TauCeti.HolderSpace.val_inv_apply`,
  `TauCeti.HolderSpace.ringInverse_apply`: pointwise unit preservation and pointwise evaluation of
  inverses in `TauCeti.HolderSpace α X A`.
* `TauCeti.HolderSpace.norm_val_inv_le`, `TauCeti.HolderSpace.norm_ringInverse_le`: sharp
  quantitative bound `‖f⁻¹‖ ≤ M + M ^ 2 * nnHolderNorm α f` under a uniform pointwise inverse bound
  `M`.
* `TauCeti.HolderSpace.isUnit_iff`, `TauCeti.HolderSpace.isUnit_iff_of_pos`: characterization of
  units in `TauCeti.HolderSpace α X A` for an arbitrary unital real normed algebra `A`.
* `TauCeti.HolderSpace.unitOfPointwise`, `TauCeti.HolderSpace.norm_inv_unitOfPointwise_le`,
  `TauCeti.HolderSpace.isUnit_iff_forall_isUnit_and_bdd`: explicit unit constructor, quantitative
  inverse bound, and unit characterization when `A` has summable geometric series (in particular for
  every Banach algebra).
* `TauCeti.HolderSpace.isUnit_iff_forall_isUnit`, `TauCeti.HolderSpace.mem_resolventSet_iff`,
  `TauCeti.HolderSpace.spectrum_eq_iUnion`: over a compact metric space `X` and `A` with summable
  geometric series, `f` is a unit iff `f x` is a unit for every `x`, and
  `spectrum ℝ f = ⋃ x : X, spectrum ℝ (f x)`.
* `TauCeti.HolderSpace.isUnit_real_iff_exists_pos_le_abs`,
  `TauCeti.HolderSpace.val_inv_real_apply`, `TauCeti.HolderSpace.ringInverse_real_apply`,
  `TauCeti.HolderSpace.norm_val_inv_real_le`, `TauCeti.HolderSpace.norm_ringInverse_real_le`:
  scalar characterization of units in
  `TauCeti.HolderSpace α X ℝ` on an arbitrary metric space via uniform separation from zero.
* `TauCeti.HolderSpace.shiftedCuspHolder`, `TauCeti.HolderSpace.invOneAddSqHolder`: explicit
  non-constant invertible witness `x ↦ 2 + min (|x| ^ α) 1` and non-compact counterexample
  `x ↦ (1 + x ^ 2)⁻¹` (pointwise invertible everywhere on `ℝ` yet not a unit in
  `TauCeti.HolderSpace α ℝ ℝ`).
-/

public section

noncomputable section

open Set
open scoped NNReal BoundedContinuousFunction

/-! ### Quantitative Hölder continuity of pointwise ring inversion -/

private lemma ringInverse_sub_ringInverse {R : Type*} [Ring R] {a b : R}
    (ha : IsUnit a) (hb : IsUnit b) :
    Ring.inverse a - Ring.inverse b = Ring.inverse a * (b - a) * Ring.inverse b := by
  obtain ⟨u, rfl⟩ := ha
  obtain ⟨v, rfl⟩ := hb
  simp only [Ring.inverse_unit]
  rw [mul_sub, sub_mul, mul_assoc, Units.mul_inv, mul_one, Units.inv_mul, one_mul]

namespace HolderOnWith

/-- If `f : X → A` into a unital seminormed ring is `(C, α)`-Hölder on `s ⊆ X` and every value
`f x` (`x ∈ s`) is a two-sided unit in `A` with `‖Ring.inverse (f x)‖ ≤ M`, then the pointwise
inverse `x ↦ Ring.inverse (f x)` is `(M ^ 2 * C, α)`-Hölder on `s`. -/
theorem ringInverse {X A : Type*} [PseudoMetricSpace X] [SeminormedRing A] {C M α : ℝ≥0}
    {f : X → A} {s : Set X} (hf : HolderOnWith C α f s) (hu : ∀ x ∈ s, IsUnit (f x))
    (hM : ∀ x ∈ s, ‖Ring.inverse (f x)‖ ≤ M) :
    HolderOnWith (M ^ 2 * C) α (fun x ↦ Ring.inverse (f x)) s := by
  refine HolderOnWith.of_dist_le fun x hx y hy ↦ ?_
  rw [dist_eq_norm, ringInverse_sub_ringInverse (hu x hx) (hu y hy)]
  have hsub : ‖f y - f x‖ ≤ (C : ℝ) * dist x y ^ (α : ℝ) := by
    rw [← dist_eq_norm, dist_comm]
    exact hf.dist_le hx hy
  calc
    ‖Ring.inverse (f x) * (f y - f x) * Ring.inverse (f y)‖ ≤
        ‖Ring.inverse (f x) * (f y - f x)‖ * ‖Ring.inverse (f y)‖ := norm_mul_le _ _
    _ ≤ ‖Ring.inverse (f x)‖ * ‖f y - f x‖ * ‖Ring.inverse (f y)‖ := by
      gcongr
      exact norm_mul_le _ _
    _ ≤ (M : ℝ) * ((C : ℝ) * dist x y ^ (α : ℝ)) * (M : ℝ) := by
      gcongr
      · exact hM x hx
      · exact hM y hy
    _ = ((M ^ 2 * C : ℝ≥0) : ℝ) * dist x y ^ (α : ℝ) := by
      push_cast
      ring

end HolderOnWith

namespace HolderWith

/-- If `f : X → A` into a unital seminormed ring is globally `(C, α)`-Hölder and every value `f x`
is a two-sided unit in `A` with `‖Ring.inverse (f x)‖ ≤ M`, then `x ↦ Ring.inverse (f x)` is
globally `(M ^ 2 * C, α)`-Hölder. -/
theorem ringInverse {X A : Type*} [PseudoMetricSpace X] [SeminormedRing A] {C M α : ℝ≥0}
    {f : X → A} (hf : HolderWith C α f) (hu : ∀ x, IsUnit (f x))
    (hM : ∀ x, ‖Ring.inverse (f x)‖ ≤ M) :
    HolderWith (M ^ 2 * C) α (fun x ↦ Ring.inverse (f x)) := by
  rw [← holderOnWith_univ] at hf ⊢
  exact hf.ringInverse (fun x _ ↦ hu x) (fun x _ ↦ hM x)

end HolderWith

/-! ### Characterization of units and quantitative inverse bounds in `HolderSpace` -/

namespace TauCeti.HolderSpace

section NormedAlgebra

variable {α : ℝ≥0} {X A : Type*} [MetricSpace X] [NormedRing A] [NormedAlgebra ℝ A]

/-- Evaluating a unit of `HolderSpace α X A` at any point `x : X` yields a unit in `A`. -/
theorem isUnit_apply {f : HolderSpace α X A} (hf : IsUnit f) (x : X) : IsUnit (f x) := by
  simpa only [evalA_apply] using hf.map (evalA x)

/-- Pointwise evaluation of the inverse of a unit in `HolderSpace α X A` agrees with `Ring.inverse`
in `A`. -/
@[simp, grind =]
theorem val_inv_apply (u : (HolderSpace α X A)ˣ) (x : X) :
    (↑u⁻¹ : HolderSpace α X A) x = Ring.inverse ((u : HolderSpace α X A) x) := by
  let ux : Aˣ := Units.map (evalA (α := α) (A := A) x).toMonoidHom u
  have hval : (ux : A) = (u : HolderSpace α X A) x := evalA_apply x (u : HolderSpace α X A)
  have hinv : (↑ux⁻¹ : A) = (↑u⁻¹ : HolderSpace α X A) x := evalA_apply x (↑u⁻¹ : HolderSpace α X A)
  rw [← hval, Ring.inverse_unit, hinv]

/-- For a unit `f : HolderSpace α X A`, `Ring.inverse f` evaluates pointwise to
`Ring.inverse (f x)`. -/
theorem ringInverse_apply {f : HolderSpace α X A} (hf : IsUnit f) (x : X) :
    Ring.inverse f x = Ring.inverse (f x) := by
  obtain ⟨u, rfl⟩ := hf
  rw [Ring.inverse_unit, val_inv_apply]

/-- Sharp quantitative bound on the `C^{0,α}` norm of the inverse of a unit in
`HolderSpace α X A` whose pointwise inverses are bounded in norm by `M`. -/
theorem norm_val_inv_le (u : (HolderSpace α X A)ˣ) {M : ℝ≥0}
    (hM : ∀ x, ‖Ring.inverse ((u : HolderSpace α X A) x)‖ ≤ M) :
    ‖(↑u⁻¹ : HolderSpace α X A)‖ ≤
      M + M ^ 2 * nnHolderNorm α ((u : HolderSpace α X A) : X → A) := by
  have hinv_eq : ((↑u⁻¹ : HolderSpace α X A) : X → A) =
      fun x ↦ Ring.inverse ((u : HolderSpace α X A) x) :=
    funext (val_inv_apply u)
  have hholder : HolderWith (M ^ 2 * nnHolderNorm α ((u : HolderSpace α X A) : X → A)) α
      ((↑u⁻¹ : HolderSpace α X A) : X → A) := by
    rw [hinv_eq]
    exact (u : HolderSpace α X A).holderWith.ringInverse (isUnit_apply u.isUnit) hM
  refine (norm_le_of_norm_le_of_holderWith M.coe_nonneg (fun x ↦ ?_) hholder).trans_eq ?_
  · rw [val_inv_apply]
    exact hM x
  · push_cast
    rfl

/-- Sharp quantitative bound on `‖Ring.inverse f‖` for a unit `f : HolderSpace α X A` with
pointwise inverse norm bounded by `M`. -/
theorem norm_ringInverse_le {f : HolderSpace α X A} {M : ℝ≥0} (hf : IsUnit f)
    (hM : ∀ x, ‖Ring.inverse (f x)‖ ≤ M) :
    ‖Ring.inverse f‖ ≤ M + M ^ 2 * nnHolderNorm α (f : X → A) := by
  obtain ⟨u, rfl⟩ := hf
  rw [Ring.inverse_unit]
  exact norm_val_inv_le u hM

private def unitOfPointwiseCont (f : HolderSpace α X A) {M : ℝ≥0}
    (hu : ∀ x, IsUnit (f x)) (hM : ∀ x, ‖Ring.inverse (f x)‖ ≤ M)
    (hcont : Continuous (fun x ↦ Ring.inverse (f x))) : (HolderSpace α X A)ˣ where
  val := f
  inv := ofBoundedContinuousFunction
    (.ofNormedAddCommGroup (fun x ↦ Ring.inverse (f x)) hcont M hM)
    (by
      have hcoe : ((BoundedContinuousFunction.ofNormedAddCommGroup (fun x ↦ Ring.inverse (f x))
          hcont M hM) : X → A) = fun x ↦ Ring.inverse (f x) := by
        ext x
        simp
      rw [hcoe]
      exact (f.holderWith.ringInverse hu hM).memHolder)
  val_inv := ext fun x ↦ by
    rw [mul_apply, ofBoundedContinuousFunction_apply, one_apply]
    simpa using Ring.mul_inverse_cancel (f x) (hu x)
  inv_val := ext fun x ↦ by
    rw [mul_apply, ofBoundedContinuousFunction_apply, one_apply]
    simpa using Ring.inverse_mul_cancel (f x) (hu x)

/-- An element `f : HolderSpace α X A` in a bounded Hölder algebra over a unital real normed
algebra `A` is a two-sided unit if and only if `f x` is a unit in `A` for every `x : X`, the
pointwise inverses `Ring.inverse (f x)` are uniformly bounded in norm, and
`x ↦ Ring.inverse (f x)` is continuous on `X`. -/
theorem isUnit_iff {f : HolderSpace α X A} :
    IsUnit f ↔ (∀ x, IsUnit (f x)) ∧ (∃ M : ℝ≥0, ∀ x, ‖Ring.inverse (f x)‖ ≤ M) ∧
      Continuous (fun x ↦ Ring.inverse (f x)) := by
  constructor
  · rintro ⟨u, rfl⟩
    have hinv_eq : (fun x ↦ Ring.inverse ((u : HolderSpace α X A) x)) =
        ((↑u⁻¹ : HolderSpace α X A) : X → A) :=
      funext fun x ↦ (val_inv_apply u x).symm
    refine ⟨isUnit_apply u.isUnit, ⟨‖(↑u⁻¹ : HolderSpace α X A)‖₊, fun x ↦ ?_⟩, ?_⟩
    · rw [← val_inv_apply]
      exact (↑u⁻¹ : HolderSpace α X A).norm_apply_le x
    · rw [hinv_eq]
      exact (↑u⁻¹ : HolderSpace α X A).continuous
  · rintro ⟨hu, ⟨M, hM⟩, hcont⟩
    exact (unitOfPointwiseCont f hu hM hcont).isUnit

/-- For positive Hölder exponent `0 < α`, continuity of `x ↦ Ring.inverse (f x)` follows
automatically from its global Hölder bound, so `f : HolderSpace α X A` is a unit if and only if
`f x` is a unit for every `x` and `‖Ring.inverse (f x)‖` is uniformly bounded. -/
theorem isUnit_iff_of_pos {f : HolderSpace α X A} (hα : 0 < α) :
    IsUnit f ↔ (∀ x, IsUnit (f x)) ∧ ∃ M : ℝ≥0, ∀ x, ‖Ring.inverse (f x)‖ ≤ M := by
  rw [isUnit_iff]
  exact ⟨fun ⟨hu, hM, _⟩ ↦ ⟨hu, hM⟩,
    fun ⟨hu, M, hM⟩ ↦ ⟨hu, ⟨M, hM⟩, (f.holderWith.ringInverse hu hM).continuous hα⟩⟩

end NormedAlgebra

section HasSummableGeomSeries

variable {α : ℝ≥0} {X A : Type*} [MetricSpace X] [NormedRing A] [NormedAlgebra ℝ A]
  [HasSummableGeomSeries A]

private lemma continuous_ringInverse_of_forall_isUnit {f : HolderSpace α X A}
    (hu : ∀ x, IsUnit (f x)) : Continuous (fun x ↦ Ring.inverse (f x)) := by
  refine continuous_iff_continuousAt.mpr fun x ↦ ?_
  have hat : ContinuousAt Ring.inverse (f x) := by
    rw [← (hu x).unit_spec]
    exact NormedRing.inverse_continuousAt (hu x).unit
  exact hat.comp f.continuous.continuousAt

/-- Explicit unit constructor in `HolderSpace α X A` when `A` has summable geometric series (in
particular when `A` is a Banach algebra), given pointwise invertibility `hu` and a uniform norm
bound `hM` on the pointwise inverses. -/
def unitOfPointwise (f : HolderSpace α X A) {M : ℝ≥0}
    (hu : ∀ x, IsUnit (f x)) (hM : ∀ x, ‖Ring.inverse (f x)‖ ≤ M) :
    (HolderSpace α X A)ˣ :=
  unitOfPointwiseCont f hu hM (continuous_ringInverse_of_forall_isUnit hu)

@[simp, grind =]
theorem val_unitOfPointwise (f : HolderSpace α X A) {M : ℝ≥0}
    (hu : ∀ x, IsUnit (f x)) (hM : ∀ x, ‖Ring.inverse (f x)‖ ≤ M) :
    (unitOfPointwise f hu hM : HolderSpace α X A) = f := (rfl)

theorem unitOfPointwise_def (f : HolderSpace α X A) {M : ℝ≥0}
    (hu : ∀ x, IsUnit (f x)) (hM : ∀ x, ‖Ring.inverse (f x)‖ ≤ M) :
    (unitOfPointwise f hu hM : HolderSpace α X A) = f ∧
      ∀ x, (↑(unitOfPointwise f hu hM)⁻¹ : HolderSpace α X A) x = Ring.inverse (f x) :=
  ⟨rfl, fun x ↦ by simp⟩

theorem val_inv_unitOfPointwise_apply (f : HolderSpace α X A) {M : ℝ≥0}
    (hu : ∀ x, IsUnit (f x)) (hM : ∀ x, ‖Ring.inverse (f x)‖ ≤ M) (x : X) :
    (↑(unitOfPointwise f hu hM)⁻¹ : HolderSpace α X A) x = Ring.inverse (f x) := by
  simp

/-- Sharp quantitative bound on the `C^{0,α}` norm of `(unitOfPointwise f hu hM)⁻¹`. -/
theorem norm_inv_unitOfPointwise_le (f : HolderSpace α X A) {M : ℝ≥0}
    (hu : ∀ x, IsUnit (f x)) (hM : ∀ x, ‖Ring.inverse (f x)‖ ≤ M) :
    ‖(↑(unitOfPointwise f hu hM)⁻¹ : HolderSpace α X A)‖ ≤
      M + M ^ 2 * nnHolderNorm α (f : X → A) :=
  norm_val_inv_le (unitOfPointwise f hu hM) hM

/-- When `A` has summable geometric series (in particular for any Banach algebra `A`), an element
`f : HolderSpace α X A` is a unit if and only if every `f x` is a unit in `A` and
`‖Ring.inverse (f x)‖` is uniformly bounded on `X`. -/
theorem isUnit_iff_forall_isUnit_and_bdd {f : HolderSpace α X A} :
    IsUnit f ↔ (∀ x, IsUnit (f x)) ∧ ∃ M : ℝ≥0, ∀ x, ‖Ring.inverse (f x)‖ ≤ M := by
  rw [isUnit_iff]
  exact ⟨fun ⟨hu, hM, _⟩ ↦ ⟨hu, hM⟩,
    fun ⟨hu, M, hM⟩ ↦ ⟨hu, ⟨M, hM⟩, continuous_ringInverse_of_forall_isUnit hu⟩⟩

end HasSummableGeomSeries

/-! ### Units and spectra over compact metric spaces -/

section CompactSpace

variable {α : ℝ≥0} {X A : Type*} [MetricSpace X] [CompactSpace X]
  [NormedRing A] [NormedAlgebra ℝ A] [HasSummableGeomSeries A]

/-- Over a compact metric space `X` and a unital real normed algebra `A` with summable geometric
series, `f : HolderSpace α X A` is a unit if and only if `f x` is a unit in `A` for every
`x : X`. -/
theorem isUnit_iff_forall_isUnit {f : HolderSpace α X A} :
    IsUnit f ↔ ∀ x, IsUnit (f x) := by
  rw [isUnit_iff_forall_isUnit_and_bdd]
  refine ⟨fun ⟨hu, _⟩ ↦ hu, fun hu ↦ ⟨hu, ?_⟩⟩
  let g : X →ᵇ A := BoundedContinuousFunction.mkOfCompact
    ⟨fun x ↦ Ring.inverse (f x), continuous_ringInverse_of_forall_isUnit hu⟩
  exact ⟨‖g‖₊, fun x ↦ g.norm_coe_le_norm x⟩

/-- Over a compact metric space `X` and `A` with summable geometric series, a real scalar `r : ℝ`
lies in `resolventSet ℝ f` if and only if `r ∈ resolventSet ℝ (f x)` for every `x : X`. -/
theorem mem_resolventSet_iff {f : HolderSpace α X A} {r : ℝ} :
    r ∈ resolventSet ℝ f ↔ ∀ x, r ∈ resolventSet ℝ (f x) := by
  simp only [spectrum.mem_resolventSet_iff, isUnit_iff_forall_isUnit, sub_apply, algebraMap_apply]

/-- Over a compact metric space `X` and `A` with summable geometric series, the real spectrum of
`f : HolderSpace α X A` equals the union of the pointwise spectra `spectrum ℝ (f x)`. -/
theorem spectrum_eq_iUnion (f : HolderSpace α X A) :
    spectrum ℝ f = ⋃ x : X, spectrum ℝ (f x) := by
  ext r
  simp only [spectrum, mem_compl_iff, mem_resolventSet_iff, not_forall, mem_iUnion]

end CompactSpace

/-! ### Scalar inversion on arbitrary metric spaces -/

section Real

variable {α : ℝ≥0} {X : Type*} [MetricSpace X]

/-- On an arbitrary metric space `X`, a real-valued bounded Hölder function
`f : HolderSpace α X ℝ` is a unit in `HolderSpace α X ℝ` if and only if it is uniformly bounded
away from zero (`∃ δ > 0, ∀ x, δ ≤ |f x|`). -/
theorem isUnit_real_iff_exists_pos_le_abs {f : HolderSpace α X ℝ} :
    IsUnit f ↔ ∃ δ > 0, ∀ x, δ ≤ |f x| := by
  rw [isUnit_iff_forall_isUnit_and_bdd]
  constructor
  · rintro ⟨hu, M, hM⟩
    have hM1 : (0 : ℝ) < (M : ℝ) + 1 := by positivity
    refine ⟨((M : ℝ) + 1)⁻¹, inv_pos.mpr hM1, fun x ↦ ?_⟩
    have hfx0 : f x ≠ 0 := isUnit_iff_ne_zero.mp (hu x)
    have hfx : 0 < |f x| := abs_pos.mpr hfx0
    have hinv : |f x|⁻¹ ≤ (M : ℝ) + 1 := by
      have hMx := hM x
      rw [Ring.inverse_eq_inv, Real.norm_eq_abs, abs_inv] at hMx
      linarith
    exact inv_le_of_inv_le₀ hfx hinv
  · rintro ⟨δ, hδ, hle⟩
    refine ⟨fun x ↦ isUnit_iff_ne_zero.mpr (abs_pos.mp (hδ.trans_le (hle x))),
      ⟨⟨δ⁻¹, inv_nonneg.mpr hδ.le⟩, fun x ↦ ?_⟩⟩
    rw [Ring.inverse_eq_inv, Real.norm_eq_abs, abs_inv]
    exact inv_anti₀ hδ (hle x)

/-- Pointwise evaluation of the inverse of a unit in `HolderSpace α X ℝ` is the pointwise real
reciprocal. -/
theorem val_inv_real_apply (u : (HolderSpace α X ℝ)ˣ) (x : X) :
    (↑u⁻¹ : HolderSpace α X ℝ) x = ((u : HolderSpace α X ℝ) x)⁻¹ := by
  rw [val_inv_apply, Ring.inverse_eq_inv]

/-- For a unit `f : HolderSpace α X ℝ`, `Ring.inverse f` evaluates pointwise to `(f x)⁻¹`. -/
theorem ringInverse_real_apply {f : HolderSpace α X ℝ} (hf : IsUnit f) (x : X) :
    Ring.inverse f x = (f x)⁻¹ := by
  rw [ringInverse_apply hf, Ring.inverse_eq_inv]

/-- Quantitative `C^{0,α}` norm bound `‖u⁻¹‖ ≤ δ⁻¹ + δ⁻¹ ^ 2 * [u]_α` for a unit
`u : (HolderSpace α X ℝ)ˣ` uniformly bounded away from zero by `δ > 0`. -/
theorem norm_val_inv_real_le (u : (HolderSpace α X ℝ)ˣ) {δ : ℝ} (hδ : 0 < δ)
    (hle : ∀ x, δ ≤ |(u : HolderSpace α X ℝ) x|) :
    ‖(↑u⁻¹ : HolderSpace α X ℝ)‖ ≤
      δ⁻¹ + δ⁻¹ ^ 2 * nnHolderNorm α ((u : HolderSpace α X ℝ) : X → ℝ) := by
  let M : ℝ≥0 := ⟨δ⁻¹, inv_nonneg.mpr hδ.le⟩
  have hM : ∀ x, ‖Ring.inverse ((u : HolderSpace α X ℝ) x)‖ ≤ M := fun x ↦ by
    rw [Ring.inverse_eq_inv, Real.norm_eq_abs, abs_inv]
    exact inv_anti₀ hδ (hle x)
  exact norm_val_inv_le u hM

/-- Quantitative `C^{0,α}` norm bound `‖Ring.inverse f‖ ≤ δ⁻¹ + δ⁻¹ ^ 2 * [f]_α` for a real-valued
bounded Hölder function `f : HolderSpace α X ℝ` uniformly bounded away from zero by `δ > 0`. -/
theorem norm_ringInverse_real_le {f : HolderSpace α X ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hle : ∀ x, δ ≤ |f x|) :
    ‖Ring.inverse f‖ ≤ δ⁻¹ + δ⁻¹ ^ 2 * nnHolderNorm α (f : X → ℝ) := by
  have hf : IsUnit f := isUnit_real_iff_exists_pos_le_abs.mpr ⟨δ, hδ, hle⟩
  obtain ⟨u, rfl⟩ := hf
  rw [Ring.inverse_unit]
  exact norm_val_inv_real_le u hδ hle

end Real

/-! ### Explicit non-vacuity and sharpness witnesses on `ℝ` -/

section Examples

private lemma holderWith_shiftedCusp {α : ℝ≥0} (hα : α ≤ 1) :
    HolderWith 1 α (fun x : ℝ ↦ 2 + min (|x| ^ (α : ℝ)) 1) := by
  have hcusp : HolderWith 1 α (fun x : ℝ ↦ min (|x| ^ (α : ℝ)) 1) := by
    have h := (LipschitzWith.id.min_const (1 : ℝ)).holderWith.comp
      (TauCeti.holderWith_norm_rpow (E := ℝ) hα)
    rw [NNReal.one_rpow, mul_one, one_mul] at h
    simpa only [Function.comp_def, id_eq, Real.norm_eq_abs] using h
  rw [← holderOnWith_univ]
  refine HolderOnWith.of_dist_le fun x _ y _ ↦ ?_
  simpa only [Real.dist_eq, add_sub_add_left_eq_sub] using hcusp.dist_le x y

private lemma norm_shiftedCusp_le (α : ℝ≥0) (x : ℝ) :
    ‖(2 : ℝ) + min (|x| ^ (α : ℝ)) 1‖ ≤ 3 := by
  have hmin0 : 0 ≤ min (|x| ^ (α : ℝ)) 1 := le_min (by positivity) zero_le_one
  have hmin1 : min (|x| ^ (α : ℝ)) 1 ≤ 1 := min_le_right _ _
  rw [Real.norm_of_nonneg (by linarith)]
  linarith

/-- Non-constant invertible Hölder profile `x ↦ 2 + min (|x| ^ α) 1` in `HolderSpace α ℝ ℝ` for
`0 < α ≤ 1`. -/
def shiftedCuspHolder (α : ℝ≥0) (hα0 : 0 < α) (hα1 : α ≤ 1) : HolderSpace α ℝ ℝ :=
  ofBoundedContinuousFunction
    (.ofNormedAddCommGroup (fun x : ℝ ↦ 2 + min (|x| ^ (α : ℝ)) 1)
      ((holderWith_shiftedCusp hα1).continuous hα0) 3 (norm_shiftedCusp_le α))
    (by
      have hcoe : ((BoundedContinuousFunction.ofNormedAddCommGroup
          (fun x : ℝ ↦ 2 + min (|x| ^ (α : ℝ)) 1)
          ((holderWith_shiftedCusp hα1).continuous hα0) 3 (norm_shiftedCusp_le α)) : ℝ → ℝ) =
          fun x ↦ 2 + min (|x| ^ (α : ℝ)) 1 := by
        ext x
        simp
      rw [hcoe]
      exact (holderWith_shiftedCusp hα1).memHolder)

@[simp, grind =]
theorem shiftedCuspHolder_apply (α : ℝ≥0) (hα0 : 0 < α) (hα1 : α ≤ 1) (x : ℝ) :
    shiftedCuspHolder α hα0 hα1 x = 2 + min (|x| ^ (α : ℝ)) 1 := by
  rw [shiftedCuspHolder, ofBoundedContinuousFunction_apply]
  simp

theorem shiftedCuspHolder_def (α : ℝ≥0) (hα0 : 0 < α) (hα1 : α ≤ 1) :
    (shiftedCuspHolder α hα0 hα1 : ℝ → ℝ) = fun x ↦ 2 + min (|x| ^ (α : ℝ)) 1 :=
  funext (shiftedCuspHolder_apply α hα0 hα1)

/-- The profile `shiftedCuspHolder α hα0 hα1` is genuinely non-constant (`f 0 = 2 ≠ 3 = f 1`). -/
theorem shiftedCuspHolder_zero_ne_one {α : ℝ≥0} (hα0 : 0 < α) (hα1 : α ≤ 1) :
    shiftedCuspHolder α hα0 hα1 0 ≠ shiftedCuspHolder α hα0 hα1 1 := by
  have h0 : shiftedCuspHolder α hα0 hα1 0 = 2 := by
    rw [shiftedCuspHolder_apply, abs_zero, Real.zero_rpow (NNReal.coe_pos.mpr hα0).ne',
      min_eq_left zero_le_one, add_zero]
  have h1 : shiftedCuspHolder α hα0 hα1 1 = 3 := by
    rw [shiftedCuspHolder_apply, abs_one, Real.one_rpow, min_self]
    norm_num
  rw [h0, h1]
  norm_num

/-- For `0 < α ≤ 1`, `shiftedCuspHolder α hα0 hα1` is a unit in `HolderSpace α ℝ ℝ`. -/
theorem isUnit_shiftedCuspHolder {α : ℝ≥0} (hα0 : 0 < α) (hα1 : α ≤ 1) :
    IsUnit (shiftedCuspHolder α hα0 hα1) := by
  refine isUnit_real_iff_exists_pos_le_abs.mpr ⟨2, zero_lt_two, fun x ↦ ?_⟩
  rw [shiftedCuspHolder_apply]
  have hmin0 : 0 ≤ min (|x| ^ (α : ℝ)) 1 := le_min (by positivity) zero_le_one
  rw [abs_of_nonneg (by linarith)]
  linarith

private lemma lipschitzWith_invOneAddSq : LipschitzWith 1 (fun x : ℝ ↦ (1 + x ^ 2)⁻¹) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  have hx : 0 < 1 + x ^ 2 := by positivity
  have hy : 0 < 1 + y ^ 2 := by positivity
  have hxy : 0 < (1 + x ^ 2) * (1 + y ^ 2) := mul_pos hx hy
  have hsum : |y + x| ≤ (1 + x ^ 2) * (1 + y ^ 2) := abs_le.mpr
    ⟨by nlinarith [sq_nonneg (x + 1 / 2), sq_nonneg (y + 1 / 2), sq_nonneg (x * y)],
     by nlinarith [sq_nonneg (x - 1 / 2), sq_nonneg (y - 1 / 2), sq_nonneg (x * y)]⟩
  rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul, inv_sub_inv hx.ne' hy.ne', abs_div,
    abs_of_pos hxy, div_le_iff₀ hxy]
  calc
    |1 + y ^ 2 - (1 + x ^ 2)| = |y + x| * |x - y| := by
      have hring : 1 + y ^ 2 - (1 + x ^ 2) = (y + x) * (y - x) := by ring
      rw [hring, abs_mul, abs_sub_comm]
    _ ≤ (1 + x ^ 2) * (1 + y ^ 2) * |x - y| := by
      gcongr
    _ = |x - y| * ((1 + x ^ 2) * (1 + y ^ 2)) := mul_comm _ _

private lemma norm_invOneAddSq_le (x : ℝ) : ‖((1 : ℝ) + x ^ 2)⁻¹‖ ≤ (1 : ℝ≥0) := by
  have hx : 1 ≤ 1 + x ^ 2 := by nlinarith [sq_nonneg x]
  rw [Real.norm_of_nonneg (by positivity), NNReal.coe_one]
  exact inv_le_one_of_one_le₀ hx

private lemma holderWith_invOneAddSq {α : ℝ≥0} (hα : α ≤ 1) :
    HolderWith 3 α (fun x : ℝ ↦ (1 + x ^ 2)⁻¹) := by
  rw [← holderOnWith_univ]
  have h := (lipschitzWith_invOneAddSq.lipschitzOnWith (s := univ)).holderOnWith_of_norm_le
    (M := 1) (fun x _ ↦ norm_invOneAddSq_le x) hα
  norm_num at h
  exact h

/-- The smooth rational profile `x ↦ (1 + x ^ 2)⁻¹` on the non-compact domain `ℝ`, belonging to
`HolderSpace α ℝ ℝ` for every `α ≤ 1`. -/
def invOneAddSqHolder (α : ℝ≥0) (hα : α ≤ 1) : HolderSpace α ℝ ℝ :=
  ofBoundedContinuousFunction
    (.ofNormedAddCommGroup (fun x : ℝ ↦ (1 + x ^ 2)⁻¹)
      lipschitzWith_invOneAddSq.continuous 1 (fun x ↦ by simpa using norm_invOneAddSq_le x))
    (by
      have hcoe : ((BoundedContinuousFunction.ofNormedAddCommGroup (fun x : ℝ ↦ (1 + x ^ 2)⁻¹)
          lipschitzWith_invOneAddSq.continuous 1
          (fun x ↦ by simpa using norm_invOneAddSq_le x)) : ℝ → ℝ) =
          fun x ↦ (1 + x ^ 2)⁻¹ := by
        ext x
        simp
      rw [hcoe]
      exact (holderWith_invOneAddSq hα).memHolder)

@[simp, grind =]
theorem invOneAddSqHolder_apply (α : ℝ≥0) (hα : α ≤ 1) (x : ℝ) :
    invOneAddSqHolder α hα x = (1 + x ^ 2)⁻¹ := by
  rw [invOneAddSqHolder, ofBoundedContinuousFunction_apply]
  simp

theorem invOneAddSqHolder_def (α : ℝ≥0) (hα : α ≤ 1) :
    (invOneAddSqHolder α hα : ℝ → ℝ) = fun x ↦ (1 + x ^ 2)⁻¹ :=
  funext (invOneAddSqHolder_apply α hα)

/-- At every point `x : ℝ`, the evaluation `invOneAddSqHolder α hα x` is a unit in `ℝ`. -/
theorem isUnit_invOneAddSqHolder_apply {α : ℝ≥0} (hα : α ≤ 1) (x : ℝ) :
    IsUnit (invOneAddSqHolder α hα x) := by
  rw [invOneAddSqHolder_apply]
  exact isUnit_iff_ne_zero.mpr (inv_ne_zero (by positivity))

/-- Despite being pointwise a unit everywhere on `ℝ`, `invOneAddSqHolder α hα` is not a unit in
`HolderSpace α ℝ ℝ` (`α ≤ 1`), witnessing the necessity of compactness of `X` and of the uniform
pointwise inverse bound. -/
theorem not_isUnit_invOneAddSqHolder {α : ℝ≥0} (hα : α ≤ 1) :
    ¬ IsUnit (invOneAddSqHolder α hα) := by
  rw [isUnit_real_iff_exists_pos_le_abs]
  rintro ⟨δ, hδ, hle⟩
  have h := hle (δ⁻¹ + 1)
  have hpos : 0 < 1 + (δ⁻¹ + 1) ^ 2 := by positivity
  rw [invOneAddSqHolder_apply, abs_of_pos (inv_pos.mpr hpos), le_inv_comm₀ hδ hpos] at h
  have hinv : δ * δ⁻¹ = 1 := mul_inv_cancel₀ hδ.ne'
  have hδinv : 0 < δ⁻¹ := inv_pos.mpr hδ
  nlinarith [sq_nonneg δ⁻¹]

end Examples

end TauCeti.HolderSpace
