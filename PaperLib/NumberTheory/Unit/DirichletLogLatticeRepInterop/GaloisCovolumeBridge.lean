/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Units.Log.Covolume
public import Mathlib.RepresentationTheory.Intertwining

import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Index
import Mathlib.NumberTheory.Real.GoldenRatio
import Mathlib.RingTheory.AdjoinRoot
import TauCeti.Algebra.Module.ZLattice.Covolume
import TauCeti.FieldTheory.Galois.Basic
import TauCeti.NumberTheory.NumberField.Minpoly
import TauCeti.NumberTheory.NumberField.Units.Dirichlet
import TauCeti.NumberTheory.NumberField.Units.Regulator.Basic
import TauCeti.NumberTheory.NumberField.WorkedExamples.Sqrt5.RealPlace
import TauCeti.NumberTheory.NumberField.WorkedExamples.Sqrt5.Units

/-!
# Interoperability between Dirichlet unit lattices, Galois actions, and covolumes

Unifies three presentations of the Dirichlet unit logarithmic lattice of `K` (and `L / K`), proved
under standard Lean axioms:
1. **Trace-zero hyperplane & coordinates**: Links `logEmbedding`, `TauCeti.unitLogEmbedding`, and
   `euclideanLogEmbedding` (`unitLogEmbedding_mem_traceZeroHyperplane`,
   `unitLogEmbedding_sum_mult_mul_log`), coordinate maps, and sharp norm/height bounds with
   `Height.logHeight₁`.
2. **Finite-index unit subgroups & covolumes**: Defines `unitLogSublattice`, `fullLogSublattice`,
   and `euclideanLogSublattice` for `H : Subgroup (𝓞 K)ˣ`, proves `DiscreteTopology` and
   `IsZLattice ℝ` under `[H.FiniteIndex]`, and derives `finiteIndexSubgroup_covolume_mul_index`.
3. **Galois representations & isometries**: Constructs `traceZeroProj`, `Gal(L/K)`-equivariant
   splitting `traceZeroSplitRepEquiv`, `unitLatticeSubrepAugmentationIso`, and
   `galoisEuclideanIsometry`.
4. **Concrete examples**: Exhibits rank-zero (`K = ℚ`) and positive-rank (`ℚ(√5)`) examples.

## Main definitions

- `PaperLib.NumberTheory.DirichletLogLatticeRepInterop.euclideanLogEmbedding`
- `PaperLib.NumberTheory.DirichletLogLatticeRepInterop.unitLogSublattice`,
  `PaperLib.NumberTheory.DirichletLogLatticeRepInterop.fullLogSublattice`,
  `PaperLib.NumberTheory.DirichletLogLatticeRepInterop.euclideanLogSublattice`
- `PaperLib.NumberTheory.DirichletLogLatticeRepInterop.traceZeroProj`,
  `PaperLib.NumberTheory.DirichletLogLatticeRepInterop.traceZeroSplitRepEquiv`
- `PaperLib.NumberTheory.DirichletLogLatticeRepInterop.unitLatticeSubrepAugmentationIso`
- `PaperLib.NumberTheory.DirichletLogLatticeRepInterop.galoisEuclideanIsometry`

## Main results

- `PaperLib.NumberTheory.DirichletLogLatticeRepInterop.unitLogEmbedding_mem_traceZeroHyperplane`
- `PaperLib.NumberTheory.DirichletLogLatticeRepInterop.euclideanLogEmbedding_norm_sq`
- `PaperLib.NumberTheory.DirichletLogLatticeRepInterop.finiteIndexSubgroup_covolume_mul_index`
- `PaperLib.NumberTheory.DirichletLogLatticeRepInterop.traceZeroProj_galois_equivariant`
- `PaperLib.NumberTheory.DirichletLogLatticeRepInterop.galoisEuclideanIsometry_embedding`

## References

- J. Neukirch, *Algebraic Number Theory*, Grundlehren der mathematischen Wissenschaften 322,
  Springer-Verlag, Berlin, 1999. DOI: `10.1007/978-3-662-03983-0`
- S. Lang, *Algebraic Number Theory*, Springer, New York, 1994.
  DOI: `10.1007/978-1-4612-0853-2`
- L. C. Washington, *Introduction to Cyclotomic Fields*, 2nd ed., Graduate Texts in Mathematics 83,
  Springer-Verlag, 1997. DOI: `10.1007/978-1-4612-1934-7`
- W. Sinnott, *On the Stickelberger ideal and the circular units of an abelian field*,
  Inventiones Mathematicae 62 (1980), no. 2, 181–234. DOI: `10.1007/bf01389158`
- W. M. Schmidt, *Diophantine Approximation*, Springer, Berlin Heidelberg, 1980.
  DOI: `10.1007/978-3-540-38645-2`
- E. Bombieri and W. Gubler, *Heights in Diophantine Geometry*, Cambridge University Press, 2001.
  DOI: `10.1017/cbo9780511542879`
-/

public noncomputable section

open MeasureTheory Module NumberField NumberField.InfinitePlace NumberField.Units
open NumberField.Units.dirichletUnitTheorem Polynomial
open scoped NumberField nonZeroDivisors

namespace PaperLib.NumberTheory.DirichletLogLatticeRepInterop

/-! ## Section 1: Trace-zero hyperplane and coordinate unification -/

section TraceZeroAndCoordinates

attribute [local instance 10] Classical.propDecidable

variable (K : Type*) [Field K] [NumberField K]

/-- **Product-formula trace-zero identity.** Every unit logarithm under `TauCeti.unitLogEmbedding`
has coordinate sum zero across all infinite places of `K`. -/
theorem unitLogEmbedding_mem_traceZeroHyperplane (u : Additive (𝓞 K)ˣ) :
    ∑ w : InfinitePlace K, (TauCeti.unitLogEmbedding K u).val w = 0 :=
  (TauCeti.mem_singleParityCheckCode ℝ (InfinitePlace K)).mp (TauCeti.unitLogEmbedding K u).property

/-- Componentwise product-formula trace-zero identity for `u : (𝓞 K)ˣ`. -/
theorem unitLogEmbedding_sum_mult_mul_log (u : (𝓞 K)ˣ) :
    ∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (w (u : K)) = 0 :=
  NumberField.Units.sum_mult_mul_log u

/-- `TauCeti.unitLogEmbedding K u` lies in `TauCeti.singleParityCheckCode ℝ (InfinitePlace K)`. -/
theorem unitLogEmbedding_mem_singleParityCheckCode (u : Additive (𝓞 K)ˣ) :
    (TauCeti.unitLogEmbedding K u).val ∈ TauCeti.singleParityCheckCode ℝ (InfinitePlace K) :=
  (TauCeti.unitLogEmbedding K u).property

/-- Logarithmic embedding of units into `TauCeti.euclideanLogSpace K`. -/
def euclideanLogEmbedding : Additive (𝓞 K)ˣ →+ TauCeti.euclideanLogSpace K :=
  (TauCeti.euclideanLogSpaceEquiv K).symm.toLinearMap.toAddMonoidHom.comp
    (TauCeti.unitLogEmbedding K)

/-- Unapplied defining equation for `euclideanLogEmbedding`. -/
theorem euclideanLogEmbedding_def : euclideanLogEmbedding K =
    (TauCeti.euclideanLogSpaceEquiv K).symm.toLinearMap.toAddMonoidHom.comp
      (TauCeti.unitLogEmbedding K) := by rw [euclideanLogEmbedding]

/-- Coordinate formula for `euclideanLogEmbedding` at an infinite place `w`. -/
@[simp] theorem euclideanLogEmbedding_apply (u : Additive (𝓞 K)ˣ) (w : InfinitePlace K) :
    (euclideanLogEmbedding K u).val w = (w.mult : ℝ) * Real.log (w (u.toMul : K)) := by
  rw [euclideanLogEmbedding_def, AddMonoidHom.comp_apply, LinearMap.toAddMonoidHom_coe,
    LinearEquiv.coe_coe, TauCeti.euclideanLogSpaceEquiv_symm_apply, TauCeti.unitLogEmbedding_apply]

/-- `euclideanLogEmbedding K u` lies in `TauCeti.euclideanLogSpace K`. -/
theorem euclideanLogEmbedding_mem_euclideanLogSpace (u : Additive (𝓞 K)ˣ) :
    (euclideanLogEmbedding K u).val ∈ TauCeti.euclideanLogSpace K :=
  (euclideanLogEmbedding K u).property

/-- The coordinates of `euclideanLogEmbedding K u` sum to zero across all infinite places. -/
theorem euclideanLogEmbedding_sum_zero (u : Additive (𝓞 K)ˣ) :
    ∑ w : InfinitePlace K, (euclideanLogEmbedding K u).val w = 0 := by
  simpa only [euclideanLogEmbedding_apply] using unitLogEmbedding_sum_mult_mul_log K u.toMul

/-- `euclideanLogEmbedding K u` vanishes iff `u` is a root of unity. -/
@[simp] theorem euclideanLogEmbedding_eq_zero_iff (u : Additive (𝓞 K)ˣ) :
    euclideanLogEmbedding K u = 0 ↔ u.toMul ∈ NumberField.Units.torsion K := by
  rw [euclideanLogEmbedding_def, AddMonoidHom.comp_apply, LinearMap.toAddMonoidHom_coe,
    LinearEquiv.coe_coe, EmbeddingLike.map_eq_zero_iff, TauCeti.unitLogEmbedding_eq_zero_iff]

/-- The kernel of `euclideanLogEmbedding` is the additive torsion subgroup of `(𝓞 K)ˣ`. -/
theorem euclideanLogEmbedding_ker :
    (euclideanLogEmbedding K).ker = (NumberField.Units.torsion K).toAddSubgroup := by
  ext u; simp only [AddMonoidHom.mem_ker, euclideanLogEmbedding_eq_zero_iff,
    Additive.mem_toAddSubgroup]

/-- Transporting `TauCeti.unitLogEmbedding` via `(TauCeti.euclideanLogSpaceEquiv K).symm`. -/
@[scoped simp] theorem euclideanLogSpaceEquiv_symm_unitLogEmbedding (u : Additive (𝓞 K)ˣ) :
    (TauCeti.euclideanLogSpaceEquiv K).symm (TauCeti.unitLogEmbedding K u) =
      euclideanLogEmbedding K u := by rw [euclideanLogEmbedding]; rfl

/-- Transporting `euclideanLogEmbedding` via `TauCeti.euclideanLogSpaceEquiv`. -/
@[simp] theorem euclideanLogSpaceEquiv_euclideanLogEmbedding (u : Additive (𝓞 K)ˣ) :
    TauCeti.euclideanLogSpaceEquiv K (euclideanLogEmbedding K u) =
      TauCeti.unitLogEmbedding K u := by
  rw [← euclideanLogSpaceEquiv_symm_unitLogEmbedding, LinearEquiv.apply_symm_apply]

/-- Every unit image under `euclideanLogEmbedding` lies in `TauCeti.euclideanUnitLattice`. -/
theorem euclideanLogEmbedding_mem_euclideanUnitLattice (u : Additive (𝓞 K)ˣ) :
    euclideanLogEmbedding K u ∈ TauCeti.euclideanUnitLattice K := by
  rw [TauCeti.mem_euclideanUnitLattice_iff, euclideanLogSpaceEquiv_euclideanLogEmbedding]
  exact (TauCeti.mem_fullUnitLattice K _).mpr ⟨u, rfl⟩

/-- The `ℤ`-linear range of `euclideanLogEmbedding` equals `TauCeti.euclideanUnitLattice`. -/
theorem euclideanLogEmbedding_range :
    (euclideanLogEmbedding K).toIntLinearMap.range = TauCeti.euclideanUnitLattice K := by
  ext x; rw [LinearMap.mem_range, TauCeti.mem_euclideanUnitLattice_iff, TauCeti.mem_fullUnitLattice]
  exact ⟨fun ⟨u, hu⟩ ↦ ⟨u, hu ▸ (euclideanLogSpaceEquiv_euclideanLogEmbedding K u).symm⟩,
    fun ⟨u, hu⟩ ↦ ⟨u, (TauCeti.euclideanLogSpaceEquiv K).injective
      ((euclideanLogSpaceEquiv_euclideanLogEmbedding K u).trans hu)⟩⟩

/-- Membership in `TauCeti.euclideanUnitLattice` via `euclideanLogEmbedding`. -/
theorem euclideanLog_mem_euclideanUnitLattice_iff (x : TauCeti.euclideanLogSpace K) :
    x ∈ TauCeti.euclideanUnitLattice K ↔ ∃ u : Additive (𝓞 K)ˣ, euclideanLogEmbedding K u = x := by
  rw [← euclideanLogEmbedding_range]; exact Iff.rfl

/-- `TauCeti.euclideanLogCoordinates` sends `euclideanLogEmbedding` to `logEmbedding`. -/
@[simp] theorem euclideanLogCoordinates_euclideanLogEmbedding (u : Additive (𝓞 K)ˣ) :
    TauCeti.euclideanLogCoordinates K (euclideanLogEmbedding K u) =
      NumberField.Units.logEmbedding K u := by
  rw [TauCeti.euclideanLogCoordinates_eq_unitLogCoordinates,
    euclideanLogSpaceEquiv_euclideanLogEmbedding, TauCeti.unitLogCoordinates_embedding]

/-- `(TauCeti.euclideanLogCoordinates K).symm` sends `logEmbedding` to `euclideanLogEmbedding`. -/
@[scoped simp] theorem euclideanLogCoordinates_symm_logEmbedding (u : Additive (𝓞 K)ˣ) :
    (TauCeti.euclideanLogCoordinates K).symm (NumberField.Units.logEmbedding K u) =
      euclideanLogEmbedding K u := by
  apply (TauCeti.euclideanLogCoordinates K).injective
  rw [ContinuousLinearEquiv.apply_symm_apply, euclideanLogCoordinates_euclideanLogEmbedding]

/-- `(TauCeti.unitLogCoordinates K).symm` sends `logEmbedding` to `TauCeti.unitLogEmbedding`. -/
@[scoped simp] theorem unitLogCoordinates_symm_logEmbedding (u : Additive (𝓞 K)ˣ) :
    (TauCeti.unitLogCoordinates K).symm (NumberField.Units.logEmbedding K u) =
      TauCeti.unitLogEmbedding K u := by
  apply (TauCeti.unitLogCoordinates K).injective
  rw [LinearEquiv.apply_symm_apply, TauCeti.unitLogCoordinates_embedding]

/-- `TauCeti.unitLogEmbedding` agrees with `logSpaceExtend` applied to `logEmbedding`. -/
theorem unitLogEmbedding_coe_eq_logSpaceExtend (u : Additive (𝓞 K)ˣ) :
    (TauCeti.unitLogEmbedding K u).val =
      TauCeti.NumberField.Units.logSpaceExtend K (NumberField.Units.logEmbedding K u) := by
  ext w; rw [TauCeti.unitLogEmbedding_apply]
  have h := congrFun (TauCeti.NumberField.Units.logSpaceExtend_logEmbedding u.toMul).symm w
  simpa only [ofMul_toMul] using h

/-- `euclideanLogEmbedding` agrees with `logSpaceExtend` applied to `logEmbedding`. -/
theorem euclideanLogEmbedding_coe_eq_logSpaceExtend (u : Additive (𝓞 K)ˣ) (w : InfinitePlace K) :
    (euclideanLogEmbedding K u).val w =
      TauCeti.NumberField.Units.logSpaceExtend K (NumberField.Units.logEmbedding K u) w := by
  rw [euclideanLogEmbedding_apply, ← unitLogEmbedding_coe_eq_logSpaceExtend,
    TauCeti.unitLogEmbedding_apply]

/-- `TauCeti.euclideanLogSpaceEquiv` agrees with `logSpaceExtend ∘ euclideanLogCoordinates`. -/
theorem euclideanLogSpaceEquiv_coe_eq_logSpaceExtend (x : TauCeti.euclideanLogSpace K) :
    (TauCeti.euclideanLogSpaceEquiv K x).val =
      TauCeti.NumberField.Units.logSpaceExtend K (TauCeti.euclideanLogCoordinates K x) := by
  ext w; rw [TauCeti.euclideanLogCoordinates_eq_unitLogCoordinates,
    ← TauCeti.unitLogCoordinates_symm_apply, LinearEquiv.symm_apply_apply]

/-- The three coordinate identifications form a commuting triangle of linear maps. -/
theorem unitLogCoordinates_comp_euclideanLogSpaceEquiv :
    (TauCeti.unitLogCoordinates K).toLinearMap.comp (TauCeti.euclideanLogSpaceEquiv K).toLinearMap =
      (TauCeti.euclideanLogCoordinates K).toLinearMap := by ext x w; simp

private theorem logHeight₁_nonneg_at_unit (u : (𝓞 K)ˣ) : 0 ≤ Height.logHeight₁ (u : K) := by
  have htwo := TauCeti.NumberField.Units.two_mul_logHeight₁_eq_sum_mult_mul_abs_log u
  linarith [Finset.sum_nonneg (s := Finset.univ) fun (w : InfinitePlace K) _ ↦
    mul_nonneg (Nat.cast_nonneg w.mult) (abs_nonneg (Real.log (w (u : K))))]

/-- Exact formula for the squared Euclidean norm of `euclideanLogEmbedding K u`. -/
theorem euclideanLogEmbedding_norm_sq (u : Additive (𝓞 K)ˣ) :
    ‖euclideanLogEmbedding K u‖ ^ 2 =
      ∑ w : InfinitePlace K, ((w.mult : ℝ) * Real.log (w (u.toMul : K))) ^ 2 := by
  rw [← Submodule.norm_coe, EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [Real.norm_eq_abs, sq_abs]; change ((euclideanLogEmbedding K u).val w) ^ 2 = _
  rw [euclideanLogEmbedding_apply]

/-- Supremum norm of `logEmbedding` is bounded by Euclidean norm of `euclideanLogEmbedding`. -/
theorem euclideanLog_norm_logEmbedding_le (u : Additive (𝓞 K)ˣ) :
    ‖NumberField.Units.logEmbedding K u‖ ≤ ‖euclideanLogEmbedding K u‖ := by
  rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]; intro w
  rw [Real.norm_eq_abs, ← euclideanLogCoordinates_euclideanLogEmbedding,
    TauCeti.euclideanLogCoordinates_apply]
  have hsq : ((euclideanLogEmbedding K u).val w.1) ^ 2 ≤ ‖euclideanLogEmbedding K u‖ ^ 2 := by
    rw [← Submodule.norm_coe, EuclideanSpace.norm_sq_eq]
    simpa only [Real.norm_eq_abs, sq_abs] using Finset.single_le_sum
      (f := fun v : InfinitePlace K ↦ ‖(euclideanLogEmbedding K u).val.ofLp v‖ ^ 2)
      (fun v _ ↦ sq_nonneg _) (Finset.mem_univ w.1)
  rw [← Real.sqrt_sq (norm_nonneg (euclideanLogEmbedding K u))]
  exact Real.abs_le_sqrt hsq

/-- Sharp upper bound `‖euclideanLogEmbedding K u‖ ≤ √2 * Height.logHeight₁ (u : K)`. -/
theorem euclideanLogEmbedding_norm_le_sqrt_two_mul_logHeight₁ (u : Additive (𝓞 K)ˣ) :
    ‖euclideanLogEmbedding K u‖ ≤ Real.sqrt 2 * Height.logHeight₁ (u.toMul : K) := by
  have hsum_abs : ∑ w : InfinitePlace K, |(w.mult : ℝ) * Real.log (w (u.toMul : K))| =
      2 * Height.logHeight₁ (u.toMul : K) := by
    rw [TauCeti.NumberField.Units.two_mul_logHeight₁_eq_sum_mult_mul_abs_log u.toMul]
    exact Finset.sum_congr rfl fun w _ ↦ by rw [abs_mul, Nat.abs_cast]
  have hsq : ‖euclideanLogEmbedding K u‖ ^ 2 ≤
      (Real.sqrt 2 * Height.logHeight₁ (u.toMul : K)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num), euclideanLogEmbedding_norm_sq]
    have hsum_le : ∑ w : InfinitePlace K, ((w.mult : ℝ) * Real.log (w (u.toMul : K))) ^ 2 ≤
        Height.logHeight₁ (u.toMul : K) *
          ∑ w : InfinitePlace K, |(w.mult : ℝ) * Real.log (w (u.toMul : K))| := by
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun w _ ↦ ?_
      have := InfinitePlace.abs_mult_mul_log_le_logHeight₁ w (u.toMul : K)
      rw [← sq_abs]; nlinarith [abs_nonneg ((w.mult : ℝ) * Real.log (w (u.toMul : K)))]
    rw [hsum_abs] at hsum_le; linarith
  exact le_of_sq_le_sq hsq (mul_nonneg (Real.sqrt_nonneg 2) (logHeight₁_nonneg_at_unit K u.toMul))

/-- Upper bound `‖euclideanLogEmbedding K u‖ ≤ 2 * Height.logHeight₁ (u : K)`. -/
theorem euclideanLogEmbedding_norm_le_two_mul_logHeight₁ (u : Additive (𝓞 K)ˣ) :
    ‖euclideanLogEmbedding K u‖ ≤ 2 * Height.logHeight₁ (u.toMul : K) :=
  (euclideanLogEmbedding_norm_le_sqrt_two_mul_logHeight₁ K u).trans <|
    mul_le_mul_of_nonneg_right (by rw [Real.sqrt_le_iff]; norm_num)
      (logHeight₁_nonneg_at_unit K u.toMul)

/-- Cauchy–Schwarz bound:
`2 * Height.logHeight₁ (u : K) ≤ √(rank K + 1) * ‖euclideanLogEmbedding K u‖`. -/
theorem euclideanLog_two_mul_logHeight₁_le_sqrt_rank_add_one_mul_norm (u : Additive (𝓞 K)ˣ) :
    2 * Height.logHeight₁ (u.toMul : K) ≤
      Real.sqrt (NumberField.Units.rank K + 1 : ℝ) * ‖euclideanLogEmbedding K u‖ := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (InfinitePlace K))
    (fun w ↦ |(w.mult : ℝ) * Real.log (w (u.toMul : K))|) (fun _ ↦ (1 : ℝ))
  have htwo : ∑ w : InfinitePlace K, |(w.mult : ℝ) * Real.log (w (u.toMul : K))| * 1 =
      2 * Height.logHeight₁ (u.toMul : K) := by
    rw [TauCeti.NumberField.Units.two_mul_logHeight₁_eq_sum_mult_mul_abs_log u.toMul]
    exact Finset.sum_congr rfl fun w _ ↦ by rw [mul_one, abs_mul, Nat.abs_cast]
  have hsq : ∑ w : InfinitePlace K, |(w.mult : ℝ) * Real.log (w (u.toMul : K))| ^ 2 =
      ‖euclideanLogEmbedding K u‖ ^ 2 := by
    rw [euclideanLogEmbedding_norm_sq]; exact Finset.sum_congr rfl fun w _ ↦ sq_abs _
  have hcard : (∑ _ : InfinitePlace K, (1 : ℝ) ^ 2) = (NumberField.Units.rank K + 1 : ℝ) := by
    simp only [one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
      NumberField.Units.rank]; exact_mod_cast (Nat.sub_add_cancel Fintype.card_pos).symm
  rw [htwo, hsq, hcard] at hcs
  have hcs' : (2 * Height.logHeight₁ (u.toMul : K)) ^ 2 ≤
      (Real.sqrt (NumberField.Units.rank K + 1 : ℝ) * ‖euclideanLogEmbedding K u‖) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]; linarith
  exact le_of_sq_le_sq hcs' (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))

/-- Rank-linear height bound via `euclideanLogEmbedding`. -/
theorem euclideanLog_logHeight₁_le_rank_mul_norm (u : Additive (𝓞 K)ˣ) :
    Height.logHeight₁ (u.toMul : K) ≤
      (NumberField.Units.rank K : ℝ) * ‖euclideanLogEmbedding K u‖ := by
  have h1 := TauCeti.NumberField.Units.logHeight₁_le_rank_mul_norm_logEmbedding u.toMul
  rw [ofMul_toMul] at h1
  exact h1.trans (mul_le_mul_of_nonneg_left (euclideanLog_norm_logEmbedding_le K u)
    (Nat.cast_nonneg _))

/-- Norm comparison: `‖euclideanLogEmbedding K u‖ ≤ (rank K + 1) * ‖logEmbedding K u‖`. -/
theorem euclideanLogEmbedding_norm_le_rank_add_one_mul_logEmbedding (u : Additive (𝓞 K)ˣ) :
    ‖euclideanLogEmbedding K u‖ ≤
      ((NumberField.Units.rank K : ℝ) + 1) * ‖NumberField.Units.logEmbedding K u‖ := by
  have hw₀ : |(euclideanLogEmbedding K u).val w₀| ≤
      (NumberField.Units.rank K : ℝ) * ‖NumberField.Units.logEmbedding K u‖ := by
    have hcard : Fintype.card {w : InfinitePlace K // w ≠ w₀} = NumberField.Units.rank K := by
      simp [NumberField.Units.rank]
    have hcomp : (euclideanLogEmbedding K u).val w₀ =
        -∑ w : {w : InfinitePlace K // w ≠ w₀}, NumberField.Units.logEmbedding K u w := by
      have hs := sum_logEmbedding_component u.toMul
      rw [ofMul_toMul] at hs; rw [euclideanLogEmbedding_apply]; linarith
    rw [hcomp, abs_neg]; refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    simpa only [Real.norm_eq_abs, hcard, nsmul_eq_mul] using
      Pi.sum_norm_apply_le_norm (NumberField.Units.logEmbedding K u)
  have hother : ∀ w : {w : InfinitePlace K // w ≠ w₀},
      |(euclideanLogEmbedding K u).val w.1| ≤ ‖NumberField.Units.logEmbedding K u‖ := fun w ↦ by
    rw [← TauCeti.euclideanLogCoordinates_apply, euclideanLogCoordinates_euclideanLogEmbedding]
    simpa only [Real.norm_eq_abs] using norm_le_pi_norm (NumberField.Units.logEmbedding K u) w
  have hsq : ‖euclideanLogEmbedding K u‖ ^ 2 ≤
      (((NumberField.Units.rank K : ℝ) + 1) * ‖NumberField.Units.logEmbedding K u‖) ^ 2 := by
    rw [euclideanLogEmbedding_norm_sq, Fintype.sum_eq_add_sum_subtype_ne
      (fun w : InfinitePlace K ↦ ((w.mult : ℝ) * Real.log (w (u.toMul : K))) ^ 2) w₀]
    have hw₀_sq : (((w₀ (K := K)).mult : ℝ) * Real.log (w₀ (u.toMul : K))) ^ 2 ≤
        ((NumberField.Units.rank K : ℝ) * ‖NumberField.Units.logEmbedding K u‖) ^ 2 := by
      rw [← euclideanLogEmbedding_apply K u w₀, ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hw₀ 2
    have hother_sq : ∑ w : {w : InfinitePlace K // w ≠ w₀},
        ((w.1.mult : ℝ) * Real.log (w.1 (u.toMul : K))) ^ 2 ≤
        (NumberField.Units.rank K : ℝ) * ‖NumberField.Units.logEmbedding K u‖ ^ 2 := by
      refine (Finset.sum_le_sum (s := Finset.univ)
        (g := fun _ ↦ ‖NumberField.Units.logEmbedding K u‖ ^ 2) fun w _ ↦ ?_).trans_eq
        (by simp [NumberField.Units.rank])
      rw [← euclideanLogEmbedding_apply K u w.1, ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hother w) 2
    have _hle : (NumberField.Units.rank K : ℝ) ^ 2 + (NumberField.Units.rank K : ℝ) ≤
        ((NumberField.Units.rank K : ℝ) + 1) ^ 2 := by nlinarith
    nlinarith [sq_nonneg ‖NumberField.Units.logEmbedding K u‖]
  exact le_of_sq_le_sq hsq (mul_nonneg (by positivity) (norm_nonneg _))

/-- Absolute logarithmic height bound via `‖euclideanLogEmbedding K u‖`. -/
theorem euclideanLog_absLogHeight₁_le_norm_mul (u : Additive (𝓞 K)ˣ) :
    NumberField.absLogHeight₁ (u.toMul : K) ≤
      Real.sqrt (NumberField.Units.rank K + 1 : ℝ) * ‖euclideanLogEmbedding K u‖ /
        (2 * Module.finrank ℚ K) := by
  have hdeg : (0 : ℝ) < Module.finrank ℚ K := Nat.cast_pos.mpr Module.finrank_pos
  rw [NumberField.absLogHeight₁_eq_div, le_div_iff₀ (by positivity)]
  calc Height.logHeight₁ (u.toMul : K) / Module.finrank ℚ K * (2 * Module.finrank ℚ K)
      = 2 * Height.logHeight₁ (u.toMul : K) := by field_simp
    _ ≤ Real.sqrt (NumberField.Units.rank K + 1 : ℝ) * ‖euclideanLogEmbedding K u‖ :=
        euclideanLog_two_mul_logHeight₁_le_sqrt_rank_add_one_mul_norm K u

end TraceZeroAndCoordinates

/-! ## Section 2: Finite-index unit subgroups and exact index-scaling covolumes -/

section FiniteIndexCovolumes

attribute [local instance 10] Classical.propDecidable

variable (K : Type*) [Field K] [NumberField K]

/-- The logarithmic sublattice in `logSpace K` associated to `H : Subgroup (𝓞 K)ˣ`. -/
def unitLogSublattice (H : Subgroup (𝓞 K)ˣ) : Submodule ℤ (logSpace K) :=
  Submodule.map (NumberField.Units.logEmbedding K).toIntLinearMap H.toAddSubgroup.toIntSubmodule

/-- Unapplied defining equation of `unitLogSublattice`. -/
theorem unitLogSublattice_def (H : Subgroup (𝓞 K)ˣ) : unitLogSublattice K H =
    Submodule.map (NumberField.Units.logEmbedding K).toIntLinearMap
      H.toAddSubgroup.toIntSubmodule := by rw [unitLogSublattice]

/-- Membership characterization for `unitLogSublattice`. -/
theorem unitLogSublattice_mem_iff (H : Subgroup (𝓞 K)ˣ) {y : logSpace K} :
    y ∈ unitLogSublattice K H ↔ ∃ u ∈ H, NumberField.Units.logEmbedding K (.ofMul u) = y := by
  rw [unitLogSublattice_def, Submodule.mem_map]
  exact ⟨fun ⟨x, hx, hx'⟩ ↦ ⟨x.toMul, hx, by simpa using hx'⟩,
    fun ⟨u, hu, hu'⟩ ↦ ⟨.ofMul u, hu, hu'⟩⟩

/-- The full-place logarithmic sublattice in `TauCeti.singleParityCheckCode ℝ (InfinitePlace K)`. -/
def fullLogSublattice (H : Subgroup (𝓞 K)ˣ) :
    Submodule ℤ (TauCeti.singleParityCheckCode ℝ (InfinitePlace K)) :=
  Submodule.map (TauCeti.unitLogEmbedding K).toIntLinearMap H.toAddSubgroup.toIntSubmodule

/-- Unapplied defining equation of `fullLogSublattice`. -/
theorem fullLogSublattice_def (H : Subgroup (𝓞 K)ˣ) : fullLogSublattice K H =
    Submodule.map (TauCeti.unitLogEmbedding K).toIntLinearMap
      H.toAddSubgroup.toIntSubmodule := by rw [fullLogSublattice]

/-- Membership characterization for `fullLogSublattice`. -/
theorem fullLogSublattice_mem_iff (H : Subgroup (𝓞 K)ˣ)
    {x : TauCeti.singleParityCheckCode ℝ (InfinitePlace K)} :
    x ∈ fullLogSublattice K H ↔ ∃ u ∈ H, TauCeti.unitLogEmbedding K (.ofMul u) = x := by
  rw [fullLogSublattice_def, Submodule.mem_map]
  exact ⟨fun ⟨z, hz, hz'⟩ ↦ ⟨z.toMul, hz, by simpa using hz'⟩,
    fun ⟨u, hu, hu'⟩ ↦ ⟨.ofMul u, hu, hu'⟩⟩

/-- The Euclidean logarithmic sublattice in `TauCeti.euclideanLogSpace K`. -/
def euclideanLogSublattice (H : Subgroup (𝓞 K)ˣ) : Submodule ℤ (TauCeti.euclideanLogSpace K) :=
  Submodule.map (euclideanLogEmbedding K).toIntLinearMap H.toAddSubgroup.toIntSubmodule

/-- Unapplied defining equation of `euclideanLogSublattice`. -/
theorem euclideanLogSublattice_def (H : Subgroup (𝓞 K)ˣ) : euclideanLogSublattice K H =
    Submodule.map (euclideanLogEmbedding K).toIntLinearMap
      H.toAddSubgroup.toIntSubmodule := by rw [euclideanLogSublattice]

/-- Membership characterization for `euclideanLogSublattice`. -/
theorem euclideanLogSublattice_mem_iff (H : Subgroup (𝓞 K)ˣ)
    {x : TauCeti.euclideanLogSpace K} :
    x ∈ euclideanLogSublattice K H ↔ ∃ u ∈ H, euclideanLogEmbedding K (.ofMul u) = x := by
  rw [euclideanLogSublattice_def, Submodule.mem_map]
  exact ⟨fun ⟨z, hz, hz'⟩ ↦ ⟨z.toMul, hz, by simpa using hz'⟩,
    fun ⟨u, hu, hu'⟩ ↦ ⟨.ofMul u, hu, hu'⟩⟩

/-- `fullLogSublattice` is the pullback of `unitLogSublattice` along
`TauCeti.unitLogCoordinates`. -/
theorem fullLogSublattice_eq_comap (H : Subgroup (𝓞 K)ˣ) :
    fullLogSublattice K H = ZLattice.comap ℝ (unitLogSublattice K H)
      (TauCeti.unitLogCoordinates K).toContinuousLinearEquiv.toLinearMap := by
  ext x; rw [fullLogSublattice_mem_iff, ← SetLike.mem_coe, ZLattice.coe_comap, Set.mem_preimage,
    SetLike.mem_coe]
  change (∃ u ∈ H, TauCeti.unitLogEmbedding K (.ofMul u) = x) ↔
    TauCeti.unitLogCoordinates K x ∈ unitLogSublattice K H
  rw [unitLogSublattice_mem_iff]
  exact ⟨fun ⟨u, hu, hu'⟩ ↦ ⟨u, hu, (hu' ▸ TauCeti.unitLogCoordinates_embedding K (.ofMul u)).symm⟩,
    fun ⟨u, hu, hu'⟩ ↦ ⟨u, hu, (TauCeti.unitLogCoordinates K).injective
      ((TauCeti.unitLogCoordinates_embedding K (.ofMul u)).trans hu')⟩⟩

/-- `euclideanLogSublattice` is the pullback of `fullLogSublattice` along
`TauCeti.euclideanLogSpaceEquiv`. -/
theorem euclideanLogSublattice_eq_comap_full (H : Subgroup (𝓞 K)ˣ) :
    euclideanLogSublattice K H = ZLattice.comap ℝ (fullLogSublattice K H)
      (TauCeti.euclideanLogSpaceEquiv K).toContinuousLinearEquiv.toLinearMap := by
  ext x; rw [euclideanLogSublattice_mem_iff, ← SetLike.mem_coe, ZLattice.coe_comap,
    Set.mem_preimage, SetLike.mem_coe]
  change (∃ u ∈ H, euclideanLogEmbedding K (.ofMul u) = x) ↔
    TauCeti.euclideanLogSpaceEquiv K x ∈ fullLogSublattice K H
  rw [fullLogSublattice_mem_iff]
  exact ⟨fun ⟨u, hu, hu'⟩ ↦
      ⟨u, hu, hu' ▸ (euclideanLogSpaceEquiv_euclideanLogEmbedding K (.ofMul u)).symm⟩,
    fun ⟨u, hu, hu'⟩ ↦ ⟨u, hu, (TauCeti.euclideanLogSpaceEquiv K).injective
      ((euclideanLogSpaceEquiv_euclideanLogEmbedding K (.ofMul u)).trans hu')⟩⟩

/-- `euclideanLogSublattice` is the pullback of `unitLogSublattice` along
`TauCeti.euclideanLogCoordinates`. -/
theorem euclideanLogSublattice_eq_comap_unitLog (H : Subgroup (𝓞 K)ˣ) :
    euclideanLogSublattice K H = ZLattice.comap ℝ (unitLogSublattice K H)
      (TauCeti.euclideanLogCoordinates K).toLinearMap := by
  ext x; rw [euclideanLogSublattice_mem_iff, ← SetLike.mem_coe, ZLattice.coe_comap,
    Set.mem_preimage, SetLike.mem_coe]
  change (∃ u ∈ H, euclideanLogEmbedding K (.ofMul u) = x) ↔
    TauCeti.euclideanLogCoordinates K x ∈ unitLogSublattice K H
  rw [unitLogSublattice_mem_iff]
  exact ⟨fun ⟨u, hu, hu'⟩ ↦
      ⟨u, hu, (hu' ▸ euclideanLogCoordinates_euclideanLogEmbedding K (.ofMul u)).symm⟩,
    fun ⟨u, hu, hu'⟩ ↦ ⟨u, hu, (TauCeti.euclideanLogCoordinates K).injective
      ((euclideanLogCoordinates_euclideanLogEmbedding K (.ofMul u)).trans hu')⟩⟩

/-- `unitLogSublattice` of the full unit group equals `NumberField.Units.unitLattice K`. -/
@[simp] theorem unitLogSublattice_top : unitLogSublattice K ⊤ =
  NumberField.Units.unitLattice K := by
  ext y; rw [unitLogSublattice_mem_iff, TauCeti.NumberField.Units.mem_unitLattice_iff]
  exact ⟨fun ⟨u, _, hu⟩ ↦ ⟨u, hu⟩, fun ⟨u, hu⟩ ↦ ⟨u, trivial, hu⟩⟩

/-- `fullLogSublattice` of the full unit group equals `TauCeti.fullUnitLattice K`. -/
@[simp] theorem fullLogSublattice_top : fullLogSublattice K ⊤ = TauCeti.fullUnitLattice K := by
  ext x; rw [fullLogSublattice_mem_iff, TauCeti.mem_fullUnitLattice]
  exact ⟨fun ⟨u, _, hu⟩ ↦ ⟨.ofMul u, hu⟩, fun ⟨u, hu⟩ ↦ ⟨u.toMul, trivial, hu⟩⟩

/-- `euclideanLogSublattice` of the full unit group equals `TauCeti.euclideanUnitLattice K`. -/
@[simp] theorem euclideanLogSublattice_top :
    euclideanLogSublattice K ⊤ = TauCeti.euclideanUnitLattice K := by
  ext x; rw [euclideanLogSublattice_mem_iff, euclideanLog_mem_euclideanUnitLattice_iff]
  exact ⟨fun ⟨u, _, hu⟩ ↦ ⟨.ofMul u, hu⟩, fun ⟨u, hu⟩ ↦ ⟨u.toMul, trivial, hu⟩⟩

/-- Monotonicity of `unitLogSublattice`. -/
theorem unitLogSublattice_mono {H₁ H₂ : Subgroup (𝓞 K)ˣ} (h : H₁ ≤ H₂) :
    unitLogSublattice K H₁ ≤ unitLogSublattice K H₂ := by
  rw [unitLogSublattice_def, unitLogSublattice_def]; exact Submodule.map_mono h

/-- Monotonicity of `fullLogSublattice`. -/
theorem fullLogSublattice_mono {H₁ H₂ : Subgroup (𝓞 K)ˣ} (h : H₁ ≤ H₂) :
    fullLogSublattice K H₁ ≤ fullLogSublattice K H₂ := by
  rw [fullLogSublattice_def, fullLogSublattice_def]; exact Submodule.map_mono h

/-- Monotonicity of `euclideanLogSublattice`. -/
theorem euclideanLogSublattice_mono {H₁ H₂ : Subgroup (𝓞 K)ˣ} (h : H₁ ≤ H₂) :
    euclideanLogSublattice K H₁ ≤ euclideanLogSublattice K H₂ := by
  rw [euclideanLogSublattice_def, euclideanLogSublattice_def]; exact Submodule.map_mono h

private theorem unitLogSublattice_toAddSubgroup (H : Subgroup (𝓞 K)ˣ) :
    (unitLogSublattice K H).toAddSubgroup =
      H.toAddSubgroup.map (NumberField.Units.logEmbedding K) := by
  ext y; rw [Submodule.mem_toAddSubgroup, unitLogSublattice_mem_iff, AddSubgroup.mem_map]
  exact ⟨fun ⟨u, hu, hy⟩ ↦ ⟨.ofMul u, hu, hy⟩, fun ⟨x, hx, hy⟩ ↦ ⟨x.toMul, hx, hy⟩⟩

private theorem fullLogSublattice_toAddSubgroup (H : Subgroup (𝓞 K)ˣ) :
    (fullLogSublattice K H).toAddSubgroup = H.toAddSubgroup.map (TauCeti.unitLogEmbedding K) := by
  ext y; rw [Submodule.mem_toAddSubgroup, fullLogSublattice_mem_iff, AddSubgroup.mem_map]
  exact ⟨fun ⟨u, hu, hy⟩ ↦ ⟨.ofMul u, hu, hy⟩, fun ⟨x, hx, hy⟩ ↦ ⟨x.toMul, hx, hy⟩⟩

private theorem euclideanLogSublattice_toAddSubgroup (H : Subgroup (𝓞 K)ˣ) :
    (euclideanLogSublattice K H).toAddSubgroup = H.toAddSubgroup.map (euclideanLogEmbedding K) := by
  ext y; rw [Submodule.mem_toAddSubgroup, euclideanLogSublattice_mem_iff, AddSubgroup.mem_map]
  exact ⟨fun ⟨u, hu, hy⟩ ↦ ⟨.ofMul u, hu, hy⟩, fun ⟨x, hx, hy⟩ ↦ ⟨x.toMul, hx, hy⟩⟩

/-- Adjoining roots of unity does not change `unitLogSublattice`. -/
@[simp] theorem unitLogSublattice_sup_torsion (H : Subgroup (𝓞 K)ˣ) :
    unitLogSublattice K (H ⊔ NumberField.Units.torsion K) = unitLogSublattice K H := by
  rw [← Submodule.toAddSubgroup_inj, unitLogSublattice_toAddSubgroup,
    unitLogSublattice_toAddSubgroup, OrderIso.map_sup Subgroup.toAddSubgroup]
  exact map_logEmbedding_sup_torsion H.toAddSubgroup

/-- Adjoining roots of unity does not change `fullLogSublattice`. -/
@[simp] theorem fullLogSublattice_sup_torsion (H : Subgroup (𝓞 K)ˣ) :
    fullLogSublattice K (H ⊔ NumberField.Units.torsion K) = fullLogSublattice K H := by
  rw [fullLogSublattice_eq_comap, fullLogSublattice_eq_comap, unitLogSublattice_sup_torsion]

/-- Adjoining roots of unity does not change `euclideanLogSublattice`. -/
@[simp] theorem euclideanLogSublattice_sup_torsion (H : Subgroup (𝓞 K)ˣ) :
    euclideanLogSublattice K (H ⊔ NumberField.Units.torsion K) = euclideanLogSublattice K H := by
  rw [euclideanLogSublattice_eq_comap_unitLog, euclideanLogSublattice_eq_comap_unitLog,
    unitLogSublattice_sup_torsion]

/-- Discreteness of `unitLogSublattice K H` for any subgroup `H ≤ (𝓞 K)ˣ`. -/
theorem unitLogSublattice_discreteTopology (H : Subgroup (𝓞 K)ˣ) :
    DiscreteTopology (unitLogSublattice K H) := by
  rw [← SetLike.isDiscrete_iff_discreteTopology]
  exact (inferInstance : DiscreteTopology (NumberField.Units.unitLattice K)).isDiscrete.mono
    (SetLike.coe_subset_coe.mpr (unitLogSublattice_top K ▸ unitLogSublattice_mono K le_top))

/-- Discreteness of `fullLogSublattice K H` for any subgroup `H ≤ (𝓞 K)ˣ`. -/
theorem fullLogSublattice_discreteTopology (H : Subgroup (𝓞 K)ˣ) :
    DiscreteTopology (fullLogSublattice K H) := by
  have : DiscreteTopology (unitLogSublattice K H) := unitLogSublattice_discreteTopology K H
  rw [fullLogSublattice_eq_comap]; infer_instance

/-- Discreteness of `euclideanLogSublattice K H` for any subgroup `H ≤ (𝓞 K)ˣ`. -/
theorem euclideanLogSublattice_discreteTopology (H : Subgroup (𝓞 K)ˣ) :
    DiscreteTopology (euclideanLogSublattice K H) := by
  have : DiscreteTopology (unitLogSublattice K H) := unitLogSublattice_discreteTopology K H
  rw [euclideanLogSublattice_eq_comap_unitLog]; infer_instance

/-- If `H ≤ (𝓞 K)ˣ` has finite index, then `unitLogSublattice K H` is a `ℤ`-lattice. -/
theorem unitLogSublattice_isZLattice (H : Subgroup (𝓞 K)ˣ) [H.FiniteIndex] :
    @IsZLattice ℝ _ (logSpace K) _ _ (unitLogSublattice K H)
      (unitLogSublattice_discreteTopology K H) := by
  classical
  have : DiscreteTopology (unitLogSublattice K H) := unitLogSublattice_discreteTopology K H
  refine ⟨eq_top_iff.mpr ?_⟩
  rw [← IsZLattice.span_top (K := ℝ) (L := NumberField.Units.unitLattice K)]
  refine Submodule.span_le.mpr ?_; rintro x ⟨u, _, rfl⟩
  have : Finite ((𝓞 K)ˣ ⧸ H) := Subgroup.finite_quotient_of_finiteIndex
  have hpow : u.toMul ^ H.index ∈ H := by
    rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_pow]
    exact pow_card_eq_one' (x := (QuotientGroup.mk u.toMul : (𝓞 K)ˣ ⧸ H))
  have hmem : ((H.index : ℤ) • NumberField.Units.logEmbedding K u) ∈ unitLogSublattice K H :=
    (unitLogSublattice_mem_iff K H).mpr ⟨u.toMul ^ H.index, hpow, by
      rw [ofMul_pow, AddMonoidHom.map_nsmul, ← natCast_zsmul, ofMul_toMul]⟩
  have hx_eq : NumberField.Units.logEmbedding K u =
      (H.index : ℝ)⁻¹ • (((H.index : ℤ) • NumberField.Units.logEmbedding K u) : logSpace K) := by
    rw [← Int.cast_smul_eq_zsmul ℝ, smul_smul, Int.cast_natCast,
      inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Subgroup.index_ne_zero), one_smul]
  exact hx_eq ▸ Submodule.smul_mem (Submodule.span ℝ (unitLogSublattice K H : Set (logSpace K)))
    (H.index : ℝ)⁻¹ (Submodule.subset_span hmem)

/-- If `H ≤ (𝓞 K)ˣ` has finite index, then `fullLogSublattice K H` is a `ℤ`-lattice. -/
theorem fullLogSublattice_isZLattice (H : Subgroup (𝓞 K)ˣ) [H.FiniteIndex] :
    @IsZLattice ℝ _ (TauCeti.singleParityCheckCode ℝ (InfinitePlace K)) _ _
      (fullLogSublattice K H) (fullLogSublattice_discreteTopology K H) := by
  have : DiscreteTopology (unitLogSublattice K H) := unitLogSublattice_discreteTopology K H
  have : IsZLattice ℝ (unitLogSublattice K H) := unitLogSublattice_isZLattice K H
  have : DiscreteTopology (fullLogSublattice K H) := fullLogSublattice_discreteTopology K H
  have hc : IsZLattice ℝ (ZLattice.comap ℝ (unitLogSublattice K H)
      (TauCeti.unitLogCoordinates K).toContinuousLinearEquiv.toLinearMap) := inferInstance
  refine ⟨?_⟩; rw [fullLogSublattice_eq_comap]; exact hc.span_top

/-- If `H ≤ (𝓞 K)ˣ` has finite index, then `euclideanLogSublattice K H` is a `ℤ`-lattice. -/
theorem euclideanLogSublattice_isZLattice (H : Subgroup (𝓞 K)ˣ) [H.FiniteIndex] :
    @IsZLattice ℝ _ (TauCeti.euclideanLogSpace K) _ _
      (euclideanLogSublattice K H) (euclideanLogSublattice_discreteTopology K H) := by
  have : DiscreteTopology (unitLogSublattice K H) := unitLogSublattice_discreteTopology K H
  have : IsZLattice ℝ (unitLogSublattice K H) := unitLogSublattice_isZLattice K H
  have : DiscreteTopology (euclideanLogSublattice K H) :=
    euclideanLogSublattice_discreteTopology K H
  have hc : IsZLattice ℝ (ZLattice.comap ℝ (unitLogSublattice K H)
      (TauCeti.euclideanLogCoordinates K).toLinearMap) := inferInstance
  refine ⟨?_⟩; rw [euclideanLogSublattice_eq_comap_unitLog]; exact hc.span_top

/-- Scoped `DiscreteTopology` instance on `unitLogSublattice K H`. -/
scoped instance instDiscreteTopologyUnitLogSublattice (H : Subgroup (𝓞 K)ˣ) :
    DiscreteTopology (unitLogSublattice K H) := unitLogSublattice_discreteTopology K H

/-- Scoped `DiscreteTopology` instance on `fullLogSublattice K H`. -/
scoped instance instDiscreteTopologyFullLogSublattice (H : Subgroup (𝓞 K)ˣ) :
    DiscreteTopology (fullLogSublattice K H) := fullLogSublattice_discreteTopology K H

/-- Scoped `DiscreteTopology` instance on `euclideanLogSublattice K H`. -/
scoped instance instDiscreteTopologyEuclideanLogSublattice (H : Subgroup (𝓞 K)ˣ) :
    DiscreteTopology (euclideanLogSublattice K H) := euclideanLogSublattice_discreteTopology K H

/-- Scoped `IsZLattice ℝ` instance on `unitLogSublattice K H`. -/
scoped instance instIsZLatticeUnitLogSublattice (H : Subgroup (𝓞 K)ˣ) [H.FiniteIndex] :
    IsZLattice ℝ (unitLogSublattice K H) := unitLogSublattice_isZLattice K H

/-- Scoped `IsZLattice ℝ` instance on `fullLogSublattice K H`. -/
scoped instance instIsZLatticeFullLogSublattice (H : Subgroup (𝓞 K)ˣ) [H.FiniteIndex] :
    IsZLattice ℝ (fullLogSublattice K H) := fullLogSublattice_isZLattice K H

/-- Scoped `IsZLattice ℝ` instance on `euclideanLogSublattice K H`. -/
scoped instance instIsZLatticeEuclideanLogSublattice (H : Subgroup (𝓞 K)ˣ) [H.FiniteIndex] :
    IsZLattice ℝ (euclideanLogSublattice K H) := euclideanLogSublattice_isZLattice K H

/-- Exact relative index of `unitLogSublattice K H₁` inside `unitLogSublattice K H₂`. -/
theorem unitLogSublattice_relIndex (H₁ H₂ : Subgroup (𝓞 K)ˣ) :
    (unitLogSublattice K H₁).toAddSubgroup.relIndex (unitLogSublattice K H₂).toAddSubgroup =
      (H₁ ⊔ NumberField.Units.torsion K).relIndex (H₂ ⊔ NumberField.Units.torsion K) := by
  rw [unitLogSublattice_toAddSubgroup, unitLogSublattice_toAddSubgroup,
    AddSubgroup.relIndex_map_map, dirichletUnitTheorem.logEmbedding_ker, ← OrderIso.map_sup,
    ← OrderIso.map_sup, ← Subgroup.relIndex_toAddSubgroup]

/-- Relative index of `unitLogSublattice K H` inside `NumberField.Units.unitLattice K`. -/
theorem unitLogSublattice_relIndex_unitLattice (H : Subgroup (𝓞 K)ˣ) :
    (unitLogSublattice K H).toAddSubgroup.relIndex (NumberField.Units.unitLattice K).toAddSubgroup =
      (H ⊔ NumberField.Units.torsion K).index := by
  rw [← unitLogSublattice_top K, unitLogSublattice_relIndex, top_sup_eq,
    Subgroup.relIndex_top_right]

/-- Relative index of `fullLogSublattice K H₁` inside `fullLogSublattice K H₂`. -/
theorem fullLogSublattice_relIndex (H₁ H₂ : Subgroup (𝓞 K)ˣ) :
    (fullLogSublattice K H₁).toAddSubgroup.relIndex (fullLogSublattice K H₂).toAddSubgroup =
      (H₁ ⊔ NumberField.Units.torsion K).relIndex (H₂ ⊔ NumberField.Units.torsion K) := by
  rw [fullLogSublattice_toAddSubgroup, fullLogSublattice_toAddSubgroup,
    AddSubgroup.relIndex_map_map, TauCeti.unitLogEmbedding_ker, ← OrderIso.map_sup,
    ← OrderIso.map_sup, ← Subgroup.relIndex_toAddSubgroup]

/-- Relative index of `fullLogSublattice K H` inside `TauCeti.fullUnitLattice K`. -/
theorem fullLogSublattice_relIndex_fullUnitLattice (H : Subgroup (𝓞 K)ˣ) :
    (fullLogSublattice K H).toAddSubgroup.relIndex (TauCeti.fullUnitLattice K).toAddSubgroup =
      (H ⊔ NumberField.Units.torsion K).index := by
  rw [← fullLogSublattice_top K, fullLogSublattice_relIndex, top_sup_eq,
    Subgroup.relIndex_top_right]

/-- Relative index of `euclideanLogSublattice K H₁` inside `euclideanLogSublattice K H₂`. -/
theorem euclideanLogSublattice_relIndex (H₁ H₂ : Subgroup (𝓞 K)ˣ) :
    (euclideanLogSublattice K H₁).toAddSubgroup.relIndex
        (euclideanLogSublattice K H₂).toAddSubgroup =
      (H₁ ⊔ NumberField.Units.torsion K).relIndex (H₂ ⊔ NumberField.Units.torsion K) := by
  rw [euclideanLogSublattice_toAddSubgroup, euclideanLogSublattice_toAddSubgroup,
    AddSubgroup.relIndex_map_map, euclideanLogEmbedding_ker, ← OrderIso.map_sup,
    ← OrderIso.map_sup, ← Subgroup.relIndex_toAddSubgroup]

/-- Relative index of `euclideanLogSublattice K H` inside `TauCeti.euclideanUnitLattice K`. -/
theorem euclideanLogSublattice_relIndex_euclideanUnitLattice (H : Subgroup (𝓞 K)ˣ) :
    (euclideanLogSublattice K H).toAddSubgroup.relIndex
        (TauCeti.euclideanUnitLattice K).toAddSubgroup =
      (H ⊔ NumberField.Units.torsion K).index := by
  rw [← euclideanLogSublattice_top K, euclideanLogSublattice_relIndex, top_sup_eq,
    Subgroup.relIndex_top_right]

/-- Arbitrary sublattice index-scaling covolume formula in `TauCeti.euclideanLogSpace K`. -/
theorem euclideanLog_sublattice_covolume_eq_relIndex_mul
    (Λ' Λ : Submodule ℤ (TauCeti.euclideanLogSpace K))
    [DiscreteTopology Λ'] [IsZLattice ℝ Λ'] [DiscreteTopology Λ] [IsZLattice ℝ Λ] (h : Λ' ≤ Λ) :
    ZLattice.covolume Λ' = (Λ'.toAddSubgroup.relIndex Λ.toAddSubgroup : ℝ) * ZLattice.covolume Λ :=
  (div_eq_iff (ZLattice.covolume_ne_zero Λ volume)).mp
    (ZLattice.covolume_div_covolume_eq_relIndex' Λ' Λ h)

/-- Arbitrary sublattice index-scaling covolume formula in `logSpace K`. -/
theorem unitLog_sublattice_covolume_eq_relIndex_mul (Λ' Λ : Submodule ℤ (logSpace K))
    [DiscreteTopology Λ'] [IsZLattice ℝ Λ'] [DiscreteTopology Λ] [IsZLattice ℝ Λ] (h : Λ' ≤ Λ) :
    ZLattice.covolume Λ' = (Λ'.toAddSubgroup.relIndex Λ.toAddSubgroup : ℝ) * ZLattice.covolume Λ :=
  (div_eq_iff (ZLattice.covolume_ne_zero Λ volume)).mp
    (ZLattice.covolume_div_covolume_eq_relIndex Λ' Λ h)

/-- Arbitrary sublattice index-scaling covolume formula in
`TauCeti.singleParityCheckCode ℝ (InfinitePlace K)` under `TauCeti.fullLogEuclideanVolume K`. -/
theorem fullLog_sublattice_covolume_eq_relIndex_mul
    (Λ' Λ : Submodule ℤ (TauCeti.singleParityCheckCode ℝ (InfinitePlace K)))
    [DiscreteTopology Λ'] [IsZLattice ℝ Λ'] [DiscreteTopology Λ] [IsZLattice ℝ Λ] (h : Λ' ≤ Λ) :
    ZLattice.covolume Λ' (TauCeti.fullLogEuclideanVolume K) =
      (Λ'.toAddSubgroup.relIndex Λ.toAddSubgroup : ℝ) *
        ZLattice.covolume Λ (TauCeti.fullLogEuclideanVolume K) := by
  let e := (TauCeti.euclideanLogSpaceEquiv K).toContinuousLinearEquiv
  have he := TauCeti.measurePreserving_euclideanLogSpaceEquiv K
  let M' := ZLattice.comap ℝ Λ' e.toLinearMap; let M := ZLattice.comap ℝ Λ e.toLinearMap
  have hrel : M'.toAddSubgroup.relIndex M.toAddSubgroup =
      Λ'.toAddSubgroup.relIndex Λ.toAddSubgroup := by
    change (Λ'.toAddSubgroup.comap e.toLinearEquiv.toAddEquiv.toAddMonoidHom).relIndex
      (Λ.toAddSubgroup.comap e.toLinearEquiv.toAddEquiv.toAddMonoidHom) = _
    rw [AddSubgroup.comap_equiv_eq_map_symm', AddSubgroup.comap_equiv_eq_map_symm',
      AddSubgroup.relIndex_map_map_of_injective _ _ e.toLinearEquiv.toAddEquiv.symm.injective]
  rw [← ZLattice.covolume_comap Λ' (TauCeti.fullLogEuclideanVolume K) volume he,
    ← ZLattice.covolume_comap Λ (TauCeti.fullLogEuclideanVolume K) volume he, ← hrel]
  exact euclideanLog_sublattice_covolume_eq_relIndex_mul K M' M (fun _ hx ↦ h hx)

/-- **Exact index-scaling covolume theorem for finite-index unit subgroups.** For any finite-index
subgroup `H ≤ (𝓞 K)ˣ`, the Euclidean covolume of `euclideanLogSublattice K H` equals the index
of `H ⊔ torsion K` in `(𝓞 K)ˣ` times the Euclidean covolume of `TauCeti.euclideanUnitLattice K`. -/
theorem finiteIndexSubgroup_covolume_mul_index (H : Subgroup (𝓞 K)ˣ) [H.FiniteIndex] :
    ZLattice.covolume (euclideanLogSublattice K H) =
      ((H ⊔ NumberField.Units.torsion K).index : ℝ) *
        ZLattice.covolume (TauCeti.euclideanUnitLattice K) := by
  rw [euclideanLog_sublattice_covolume_eq_relIndex_mul K (euclideanLogSublattice K H)
      (TauCeti.euclideanUnitLattice K)
      (euclideanLogSublattice_top K ▸ euclideanLogSublattice_mono K le_top),
    euclideanLogSublattice_relIndex_euclideanUnitLattice]

/-- Explicit `√(rank K + 1) * regulator K` form of `finiteIndexSubgroup_covolume_mul_index`. -/
theorem finiteIndexSubgroup_covolume_eq_index_mul_sqrt_regulator
    (H : Subgroup (𝓞 K)ˣ) [H.FiniteIndex] :
    ZLattice.covolume (euclideanLogSublattice K H) =
      ((H ⊔ NumberField.Units.torsion K).index : ℝ) *
        (Real.sqrt (NumberField.Units.rank K + 1) * NumberField.Units.regulator K) := by
  rw [finiteIndexSubgroup_covolume_mul_index, TauCeti.covolume_euclideanUnitLattice]

/-- Index-scaling covolume formula in `logSpace K` against `NumberField.Units.regulator K`. -/
theorem finiteIndexSubgroup_unitLog_covolume (H : Subgroup (𝓞 K)ˣ) [H.FiniteIndex] :
    ZLattice.covolume (unitLogSublattice K H) =
      ((H ⊔ NumberField.Units.torsion K).index : ℝ) * NumberField.Units.regulator K := by
  rw [unitLog_sublattice_covolume_eq_relIndex_mul K (unitLogSublattice K H)
      (NumberField.Units.unitLattice K)
      (unitLogSublattice_top K ▸ unitLogSublattice_mono K le_top),
    unitLogSublattice_relIndex_unitLattice, NumberField.Units.regulator]

/-- Index-scaling covolume formula in `TauCeti.singleParityCheckCode ℝ (InfinitePlace K)`. -/
theorem finiteIndexSubgroup_fullLog_covolume (H : Subgroup (𝓞 K)ˣ) [H.FiniteIndex] :
    ZLattice.covolume (fullLogSublattice K H) (TauCeti.fullLogEuclideanVolume K) =
      ((H ⊔ NumberField.Units.torsion K).index : ℝ) *
        ZLattice.covolume (TauCeti.fullUnitLattice K) (TauCeti.fullLogEuclideanVolume K) := by
  rw [fullLog_sublattice_covolume_eq_relIndex_mul K (fullLogSublattice K H)
      (TauCeti.fullUnitLattice K) (fullLogSublattice_top K ▸ fullLogSublattice_mono K le_top),
    fullLogSublattice_relIndex_fullUnitLattice]

/-- Explicit `√(rank K + 1) * regulator K` form of `finiteIndexSubgroup_fullLog_covolume`. -/
theorem finiteIndexSubgroup_fullLog_covolume_eq_index_mul_sqrt_regulator
    (H : Subgroup (𝓞 K)ˣ) [H.FiniteIndex] :
    ZLattice.covolume (fullLogSublattice K H) (TauCeti.fullLogEuclideanVolume K) =
      ((H ⊔ NumberField.Units.torsion K).index : ℝ) *
        (Real.sqrt (NumberField.Units.rank K + 1) * NumberField.Units.regulator K) := by
  rw [finiteIndexSubgroup_fullLog_covolume, TauCeti.covolume_fullUnitLattice_fullLogEuclideanVolume]

/-- Relative index-scaling covolume formula for `H₁ ≤ H₂` in `TauCeti.euclideanLogSpace K`. -/
theorem finiteIndexSubgroup_euclideanLog_rel_covolume {H₁ H₂ : Subgroup (𝓞 K)ˣ}
    [H₁.FiniteIndex] (h : H₁ ≤ H₂) :
    ZLattice.covolume (euclideanLogSublattice K H₁) =
      ((H₁ ⊔ NumberField.Units.torsion K).relIndex (H₂ ⊔ NumberField.Units.torsion K) : ℝ) *
        ZLattice.covolume (euclideanLogSublattice K H₂) := by
  have : H₂.FiniteIndex := Subgroup.finiteIndex_of_le h
  rw [euclideanLog_sublattice_covolume_eq_relIndex_mul K _ _ (euclideanLogSublattice_mono K h),
    euclideanLogSublattice_relIndex]

/-- Relative index-scaling covolume formula for `H₁ ≤ H₂` in `logSpace K`. -/
theorem finiteIndexSubgroup_unitLog_rel_covolume {H₁ H₂ : Subgroup (𝓞 K)ˣ}
    [H₁.FiniteIndex] (h : H₁ ≤ H₂) :
    ZLattice.covolume (unitLogSublattice K H₁) =
      ((H₁ ⊔ NumberField.Units.torsion K).relIndex (H₂ ⊔ NumberField.Units.torsion K) : ℝ) *
        ZLattice.covolume (unitLogSublattice K H₂) := by
  have : H₂.FiniteIndex := Subgroup.finiteIndex_of_le h
  rw [unitLog_sublattice_covolume_eq_relIndex_mul K _ _ (unitLogSublattice_mono K h),
    unitLogSublattice_relIndex]

/-- Relative index-scaling covolume formula for `H₁ ≤ H₂` in `TauCeti.singleParityCheckCode`. -/
theorem finiteIndexSubgroup_fullLog_rel_covolume {H₁ H₂ : Subgroup (𝓞 K)ˣ}
    [H₁.FiniteIndex] (h : H₁ ≤ H₂) :
    ZLattice.covolume (fullLogSublattice K H₁) (TauCeti.fullLogEuclideanVolume K) =
      ((H₁ ⊔ NumberField.Units.torsion K).relIndex (H₂ ⊔ NumberField.Units.torsion K) : ℝ) *
        ZLattice.covolume (fullLogSublattice K H₂) (TauCeti.fullLogEuclideanVolume K) := by
  have : H₂.FiniteIndex := Subgroup.finiteIndex_of_le h
  rw [fullLog_sublattice_covolume_eq_relIndex_mul K _ _ (fullLogSublattice_mono K h),
    fullLogSublattice_relIndex]

/-- When `H` contains all roots of unity, Euclidean covolume scales directly by `(H.index : ℝ)`. -/
theorem finiteIndexSubgroup_covolume_mul_index_of_torsion_le {H : Subgroup (𝓞 K)ˣ}
    [H.FiniteIndex] (htor : NumberField.Units.torsion K ≤ H) :
    ZLattice.covolume (euclideanLogSublattice K H) =
      (H.index : ℝ) * ZLattice.covolume (TauCeti.euclideanUnitLattice K) := by
  rw [finiteIndexSubgroup_covolume_mul_index, sup_eq_left.mpr htor]

/-- Every finite-index sublattice has Euclidean covolume at least that of
`TauCeti.euclideanUnitLattice K`. -/
theorem finiteIndexSubgroup_covolume_ge (H : Subgroup (𝓞 K)ˣ) [H.FiniteIndex] :
    ZLattice.covolume (TauCeti.euclideanUnitLattice K) ≤
      ZLattice.covolume (euclideanLogSublattice K H) :=
  ZLattice.covolume_le_covolume_of_le
    (euclideanLogSublattice_top K ▸ euclideanLogSublattice_mono K le_top) volume

end FiniteIndexCovolumes

/-! ## Section 3: Galois-equivariant trace-zero projection & augmentation splitting -/

section GaloisRepresentations

open scoped InnerProductSpace

variable (L : Type*) [Field L] [NumberField L]

private theorem card_infinitePlace_ne_zero : (Fintype.card (InfinitePlace L) : ℝ) ≠ 0 :=
  Nat.cast_ne_zero.mpr Fintype.card_pos.ne'

/-- The orthogonal trace-zero projection from `InfinitePlace L → ℝ` onto
`TauCeti.singleParityCheckCode ℝ (InfinitePlace L)`, subtracting the coordinate mean. -/
def traceZeroProj :
    (InfinitePlace L → ℝ) →ₗ[ℝ] TauCeti.singleParityCheckCode ℝ (InfinitePlace L) where
  toFun x :=
    ⟨fun w ↦ x w - (Fintype.card (InfinitePlace L) : ℝ)⁻¹ * ∑ v : InfinitePlace L, x v, by
      rw [TauCeti.mem_singleParityCheckCode]
      simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      rw [← mul_assoc, mul_inv_cancel₀ (card_infinitePlace_ne_zero L), one_mul, sub_self]⟩
  map_add' x y := by ext w; simp [Finset.sum_add_distrib, mul_add]; ring
  map_smul' a x := by ext w; simp [← Finset.mul_sum]; ring

/-- Coordinatewise formula for `traceZeroProj`. -/
@[simp] theorem traceZeroProj_apply (x : InfinitePlace L → ℝ) (w : InfinitePlace L) :
    (traceZeroProj L x).val w =
      x w - (Fintype.card (InfinitePlace L) : ℝ)⁻¹ * ∑ v : InfinitePlace L, x v :=
  by rw [traceZeroProj]; rfl

/-- `traceZeroProj` acts as the identity on vectors already in `TauCeti.singleParityCheckCode`. -/
@[simp] theorem traceZeroProj_of_mem {x : InfinitePlace L → ℝ}
    (hx : x ∈ TauCeti.singleParityCheckCode ℝ (InfinitePlace L)) : traceZeroProj L x = ⟨x, hx⟩ := by
  ext w; rw [traceZeroProj_apply, (TauCeti.mem_singleParityCheckCode ℝ (InfinitePlace L)).mp hx,
    mul_zero, sub_zero]

/-- `traceZeroProj` composed with subtype inclusion is the identity. -/
@[simp] theorem traceZeroProj_comp_subtype :
    (traceZeroProj L).comp (TauCeti.singleParityCheckCode ℝ (InfinitePlace L)).subtype =
      LinearMap.id := by ext x w; simp [traceZeroProj_of_mem L x.property]

/-- `traceZeroProj` is idempotent. -/
theorem traceZeroProj_idem (x : InfinitePlace L → ℝ) :
    traceZeroProj L (traceZeroProj L x).val = traceZeroProj L x :=
  traceZeroProj_of_mem L (traceZeroProj L x).property

/-- `traceZeroProj` is surjective onto `TauCeti.singleParityCheckCode ℝ (InfinitePlace L)`. -/
theorem traceZeroProj_surjective : Function.Surjective (traceZeroProj L) :=
  fun y ↦ ⟨y.val, traceZeroProj_of_mem L y.property⟩

/-- The kernel of `traceZeroProj` is `TauCeti.repetitionCode ℝ (InfinitePlace L)`. -/
@[simp] theorem traceZeroProj_ker :
    LinearMap.ker (traceZeroProj L) = TauCeti.repetitionCode ℝ (InfinitePlace L) := by
  ext x; rw [LinearMap.mem_ker, TauCeti.mem_repetitionCode]; constructor
  · intro hx
    refine ⟨(Fintype.card (InfinitePlace L) : ℝ)⁻¹ * ∑ v : InfinitePlace L, x v, funext fun w ↦ ?_⟩
    have hw := congrArg (fun y : TauCeti.singleParityCheckCode ℝ (InfinitePlace L) ↦ y.val w) hx
    rw [traceZeroProj_apply, Submodule.coe_zero, Pi.zero_apply, sub_eq_zero] at hw; exact hw.symm
  · rintro ⟨a, rfl⟩; ext w
    simp only [traceZeroProj_apply, Function.const_apply, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, Submodule.coe_zero, Pi.zero_apply]
    rw [← mul_assoc, inv_mul_cancel₀ (card_infinitePlace_ne_zero L), one_mul, sub_self]

/-- Orthogonality of `traceZeroProj L x` to every word in `TauCeti.repetitionCode`. -/
theorem traceZeroProj_dotProduct_repetition (x : InfinitePlace L → ℝ)
    {z : InfinitePlace L → ℝ} (hz : z ∈ TauCeti.repetitionCode ℝ (InfinitePlace L)) :
    (traceZeroProj L x).val ⬝ᵥ z = 0 := by
  have hd : (traceZeroProj L x).val ∈
      Submodule.euclideanDual (TauCeti.repetitionCode ℝ (InfinitePlace L)) := by
    rw [TauCeti.euclideanDual_repetitionCode]; exact (traceZeroProj L x).property
  exact (Submodule.mem_euclideanDual'.mp hd) z hz

/-- Explicit direct-sum splitting of `InfinitePlace L → ℝ` into the trace-zero hyperplane and the
repetition code of constant vectors. -/
def traceZeroSplitEquiv : (InfinitePlace L → ℝ) ≃ₗ[ℝ]
    TauCeti.singleParityCheckCode ℝ (InfinitePlace L) ×
      TauCeti.repetitionCode ℝ (InfinitePlace L) where
  toFun x := (traceZeroProj L x,
    ⟨Function.const _ ((Fintype.card (InfinitePlace L) : ℝ)⁻¹ * ∑ v : InfinitePlace L, x v),
      (TauCeti.mem_repetitionCode ℝ (InfinitePlace L)).mpr ⟨_, rfl⟩⟩)
  invFun p := p.1.val + p.2.val
  left_inv x := by ext w; simp [traceZeroProj_apply]
  right_inv := fun ⟨y, z⟩ ↦ by
    obtain ⟨a, ha⟩ := (TauCeti.mem_repetitionCode ℝ (InfinitePlace L)).mp z.property
    have hy := (TauCeti.mem_singleParityCheckCode ℝ (InfinitePlace L)).mp y.property
    have hzw : ∀ v : InfinitePlace L, z.val v = a := fun v ↦ congrFun ha.symm v
    have hsum : (Fintype.card (InfinitePlace L) : ℝ)⁻¹ *
        ∑ v : InfinitePlace L, (y.val v + z.val v) = a := by
      rw [Finset.sum_add_distrib, hy, zero_add, ← ha]
      simp only [Function.const_apply, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      rw [← mul_assoc, inv_mul_cancel₀ (card_infinitePlace_ne_zero L), one_mul]
    ext w
    · simp only [traceZeroProj_apply, Pi.add_apply, hsum, hzw w, add_sub_cancel_right]
    · simp only [Function.const_apply, Pi.add_apply, hsum, hzw w]
  map_add' x y := by ext w <;> simp [Finset.sum_add_distrib, mul_add]
  map_smul' c x := by ext w <;> simp [← Finset.mul_sum, mul_left_comm]

/-- Forward evaluation formula for `traceZeroSplitEquiv`. -/
@[simp] theorem traceZeroSplitEquiv_apply (x : InfinitePlace L → ℝ) :
    traceZeroSplitEquiv L x = (traceZeroProj L x,
      ⟨Function.const _ ((Fintype.card (InfinitePlace L) : ℝ)⁻¹ * ∑ v : InfinitePlace L, x v),
        (TauCeti.mem_repetitionCode ℝ (InfinitePlace L)).mpr ⟨_, rfl⟩⟩) :=
  by rw [traceZeroSplitEquiv]; rfl

/-- Inverse evaluation formula for `traceZeroSplitEquiv`. -/
@[simp] theorem traceZeroSplitEquiv_symm_apply
    (p : TauCeti.singleParityCheckCode ℝ (InfinitePlace L) ×
      TauCeti.repetitionCode ℝ (InfinitePlace L)) :
    (traceZeroSplitEquiv L).symm p = p.1.val + p.2.val := by rw [traceZeroSplitEquiv]; rfl

/-- The trace-zero hyperplane and the repetition code are complementary submodules. -/
theorem traceZero_isCompl : IsCompl (TauCeti.singleParityCheckCode ℝ (InfinitePlace L))
    (TauCeti.repetitionCode ℝ (InfinitePlace L)) := by
  rw [isCompl_iff, disjoint_iff, codisjoint_iff]; constructor
  · ext x; simp only [Submodule.mem_inf, TauCeti.mem_singleParityCheckCode,
      TauCeti.mem_repetitionCode, Submodule.mem_bot]
    refine ⟨?_, by rintro rfl; exact ⟨Finset.sum_const_zero, 0, rfl⟩⟩
    rintro ⟨hsum, ⟨a, rfl⟩⟩
    simp only [Function.const_apply, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      mul_eq_zero, card_infinitePlace_ne_zero L, false_or] at hsum; subst hsum; rfl
  · rw [eq_top_iff]; intro x _
    have hsplit := (traceZeroSplitEquiv L).symm_apply_apply x
    rw [traceZeroSplitEquiv_symm_apply, traceZeroSplitEquiv_apply] at hsplit; rw [← hsplit]
    exact Submodule.add_mem_sup (traceZeroProj L x).property (Submodule.coe_mem _)

section GaloisOverBase

variable (K : Type*) [Field K] [Algebra K L]

/-- The permutation representation of `Gal(L/K)` on `InfinitePlace L → ℝ`. -/
def galoisPlaceRep : Representation ℝ Gal(L/K) (InfinitePlace L → ℝ) where
  toFun σ := { toFun x w := x (σ⁻¹ • w), map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  map_one' := by ext x w; simp
  map_mul' σ τ := by ext x w; simp [mul_smul]

omit [NumberField L] in
/-- Coordinatewise action of `galoisPlaceRep`. -/
@[simp] theorem galoisPlaceRep_apply (σ : Gal(L/K)) (x : InfinitePlace L → ℝ)
    (w : InfinitePlace L) : galoisPlaceRep L K σ x w = x (σ⁻¹ • w) := by rw [galoisPlaceRep]; rfl

/-- `traceZeroProj` is `Gal(L/K)`-equivariant. -/
theorem traceZeroProj_galois_equivariant (σ : Gal(L/K)) (x : InfinitePlace L → ℝ) :
    traceZeroProj L (galoisPlaceRep L K σ x) =
      TauCeti.unitLogRepresentation L K σ (traceZeroProj L x) := by
  ext w; rw [traceZeroProj_apply, TauCeti.unitLogRepresentation_apply, traceZeroProj_apply]
  have hsum : ∑ v : InfinitePlace L, galoisPlaceRep L K σ x v = ∑ v : InfinitePlace L, x v :=
    Equiv.sum_comp (MulAction.toPerm σ⁻¹) x
  rw [hsum, galoisPlaceRep_apply]

/-- Bundled `Gal(L/K)`-intertwining map for `traceZeroProj`. -/
def traceZeroProjIntertwining :
    Representation.IntertwiningMap (galoisPlaceRep L K) (TauCeti.unitLogRepresentation L K) where
  toLinearMap := traceZeroProj L
  isIntertwining' σ := LinearMap.ext fun x ↦ traceZeroProj_galois_equivariant L K σ x

/-- Evaluation formula for `traceZeroProjIntertwining`. -/
@[simp] theorem traceZeroProjIntertwining_apply (x : InfinitePlace L → ℝ) :
    traceZeroProjIntertwining L K x = traceZeroProj L x := by rw [traceZeroProjIntertwining]; rfl

/-- Bundled `Gal(L/K)`-representation equivalence decomposing `galoisPlaceRep L K` as the product
of `TauCeti.unitLogRepresentation L K` and the trivial representation on
`TauCeti.repetitionCode ℝ (InfinitePlace L)`. -/
def traceZeroSplitRepEquiv : Representation.Equiv (galoisPlaceRep L K)
    ((TauCeti.unitLogRepresentation L K).prod
      (Representation.trivial ℝ Gal(L/K) (TauCeti.repetitionCode ℝ (InfinitePlace L)))) :=
  Representation.Equiv.mk (traceZeroSplitEquiv L) fun σ ↦ LinearMap.ext fun x ↦ by
    have hsum : ∑ v : InfinitePlace L, galoisPlaceRep L K σ x v = ∑ v : InfinitePlace L, x v :=
      Equiv.sum_comp (MulAction.toPerm σ⁻¹) x
    ext w
    · simp [traceZeroProj_galois_equivariant]
    · simpa [galoisPlaceRep_apply] using congrArg
        ((Fintype.card (InfinitePlace L) : ℝ)⁻¹ * ·) hsum

/-- Forward evaluation formula for `traceZeroSplitRepEquiv`. -/
@[simp] theorem traceZeroSplitRepEquiv_apply (x : InfinitePlace L → ℝ) :
    traceZeroSplitRepEquiv L K x = traceZeroSplitEquiv L x := by rw [traceZeroSplitRepEquiv]; rfl

/-- Inverse evaluation formula for `traceZeroSplitRepEquiv`. -/
@[simp] theorem traceZeroSplitRepEquiv_symm_apply
    (p : TauCeti.singleParityCheckCode ℝ (InfinitePlace L) ×
      TauCeti.repetitionCode ℝ (InfinitePlace L)) :
    (traceZeroSplitRepEquiv L K).symm p = p.1.val + p.2.val := by rw [traceZeroSplitRepEquiv]; simp

/-- `TauCeti.unitLogCoordinates L` is `Gal(L/K)`-equivariant. -/
theorem unitLogCoordinates_galois_equivariant (σ : Gal(L/K))
    (x : TauCeti.singleParityCheckCode ℝ (InfinitePlace L)) :
    TauCeti.unitLogCoordinates L (TauCeti.unitLogRepresentation L K σ x) =
      TauCeti.NumberField.Units.logSpaceRep K L σ (TauCeti.unitLogCoordinates L x) := by
  ext w; rw [TauCeti.unitLogCoordinates_apply, TauCeti.unitLogRepresentation_apply,
    TauCeti.NumberField.Units.logSpaceRep_apply, ← TauCeti.unitLogCoordinates_symm_apply,
    LinearEquiv.symm_apply_apply]

/-- Bundled `ℝ`-linear `Gal(L/K)`-equivariant equivalence between
`TauCeti.unitLogRepresentation L K` and `TauCeti.NumberField.Units.logSpaceRep K L`. -/
def unitLogRepresentationEquiv : Representation.Equiv (TauCeti.unitLogRepresentation L K)
    (TauCeti.NumberField.Units.logSpaceRep K L) :=
  Representation.Equiv.mk (TauCeti.unitLogCoordinates L) fun σ ↦
    LinearMap.ext fun x ↦ unitLogCoordinates_galois_equivariant L K σ x

/-- Forward evaluation formula for `unitLogRepresentationEquiv`. -/
@[simp] theorem unitLogRepresentationEquiv_apply
    (x : TauCeti.singleParityCheckCode ℝ (InfinitePlace L)) :
    unitLogRepresentationEquiv L K x = TauCeti.unitLogCoordinates L x :=
  by rw [unitLogRepresentationEquiv]; rfl

/-- Inverse evaluation formula for `unitLogRepresentationEquiv`. -/
@[simp] theorem unitLogRepresentationEquiv_symm_apply (y : logSpace L) :
    (unitLogRepresentationEquiv L K).symm y = (TauCeti.unitLogCoordinates L).symm y :=
  by rw [unitLogRepresentationEquiv]; rfl

private def unitLatticeSubrepLinearEquiv : TauCeti.fullUnitLattice L ≃ₗ[ℤ]
    (TauCeti.NumberField.Units.unitLatticeSubrep K L).toSubmodule where
  toFun x := ⟨TauCeti.unitLogCoordinates L x.val, by
    obtain ⟨u, hu⟩ := (TauCeti.mem_fullUnitLattice L x.val).mp x.property
    rw [TauCeti.NumberField.Units.toSubmodule_unitLatticeSubrep,
      TauCeti.NumberField.Units.mem_unitLattice_iff]
    exact ⟨u.toMul, by rw [ofMul_toMul, ← TauCeti.unitLogCoordinates_embedding, hu]⟩⟩
  invFun y := ⟨(TauCeti.unitLogCoordinates L).symm y.val, by
    have hy : y.val ∈ NumberField.Units.unitLattice L := by
      simpa only [TauCeti.NumberField.Units.toSubmodule_unitLatticeSubrep] using y.property
    obtain ⟨u, hu⟩ := TauCeti.NumberField.Units.mem_unitLattice_iff.mp hy
    rw [TauCeti.mem_fullUnitLattice]
    exact ⟨.ofMul u, (TauCeti.unitLogCoordinates L).injective (by
      rw [LinearEquiv.apply_symm_apply, TauCeti.unitLogCoordinates_embedding, hu])⟩⟩
  left_inv x := Subtype.ext ((TauCeti.unitLogCoordinates L).symm_apply_apply x.val)
  right_inv y := Subtype.ext ((TauCeti.unitLogCoordinates L).apply_symm_apply y.val)
  map_add' x₁ x₂ := Subtype.ext (map_add (TauCeti.unitLogCoordinates L) x₁.val x₂.val)
  map_smul' n x := Subtype.ext (by
    simp only [Submodule.coe_smul_of_tower, RingHom.id_apply, ← Int.cast_smul_eq_zsmul ℝ, map_smul])

/-- **Augmentation representation isomorphism.** Explicit `ℤ`-linear `Gal(L/K)`-equivariant
equivalence between `TauCeti.fullUnitLattice L` (with `TauCeti.fullUnitLatticeRepresentation L K`)
and `(TauCeti.NumberField.Units.unitLatticeSubrep K L).toSubmodule`. -/
def unitLatticeSubrepAugmentationIso :
    Representation.Equiv (TauCeti.fullUnitLatticeRepresentation L K)
      (TauCeti.NumberField.Units.unitLatticeSubrep K L).toRepresentation :=
  Representation.Equiv.mk (unitLatticeSubrepLinearEquiv L K) fun σ ↦
    LinearMap.ext fun x ↦ Subtype.ext <| by
      change TauCeti.unitLogCoordinates L (TauCeti.fullUnitLatticeRepresentation L K σ x).val =
        ((TauCeti.NumberField.Units.unitLatticeSubrep K L).toRepresentation σ
          (unitLatticeSubrepLinearEquiv L K x)).val
      rw [TauCeti.fullUnitLatticeRepresentation_apply,
        unitLogCoordinates_galois_equivariant L K σ x.val]
      have hsub := ((Subrepresentation.toRepresentation_apply_coe
        (ρ' := TauCeti.NumberField.Units.unitLatticeSubrep K L)
        (g := σ) (v := unitLatticeSubrepLinearEquiv L K x)
        (w := (TauCeti.NumberField.Units.unitLatticeSubrep K L).toRepresentation σ
          (unitLatticeSubrepLinearEquiv L K x))).mp rfl)
      rw [Representation.restrictScalars_apply] at hsub; exact hsub

/-- Forward application formula for `unitLatticeSubrepAugmentationIso`. -/
@[simp] theorem unitLatticeSubrepAugmentationIso_apply (x : TauCeti.fullUnitLattice L) :
    (unitLatticeSubrepAugmentationIso L K x).val = TauCeti.unitLogCoordinates L x.val := by
  rw [unitLatticeSubrepAugmentationIso]; rfl

/-- Inverse application formula for `unitLatticeSubrepAugmentationIso`. -/
@[simp] theorem unitLatticeSubrepAugmentationIso_symm_apply
    (y : (TauCeti.NumberField.Units.unitLatticeSubrep K L).toSubmodule) :
    ((unitLatticeSubrepAugmentationIso L K).symm y).val =
      (TauCeti.unitLogCoordinates L).symm y.val := by
  rw [unitLatticeSubrepAugmentationIso]; rfl

/-- Explicit `Gal(L/K)`-equivariance of `unitLatticeSubrepAugmentationIso`. -/
theorem unitLatticeSubrepAugmentationIso_equivariant (σ : Gal(L/K))
    (x : TauCeti.fullUnitLattice L) :
    unitLatticeSubrepAugmentationIso L K (TauCeti.fullUnitLatticeRepresentation L K σ x) =
      (TauCeti.NumberField.Units.unitLatticeSubrep K L).toRepresentation σ
        (unitLatticeSubrepAugmentationIso L K x) :=
  Representation.IntertwiningMap.isIntertwining _ _
    (unitLatticeSubrepAugmentationIso L K).toIntertwiningMap σ x

/-- Explicit `Gal(L/K)`-equivariance of `(unitLatticeSubrepAugmentationIso L K).symm`. -/
theorem unitLatticeSubrepAugmentationIso_symm_equivariant (σ : Gal(L/K))
    (y : (TauCeti.NumberField.Units.unitLatticeSubrep K L).toSubmodule) :
    (unitLatticeSubrepAugmentationIso L K).symm
        ((TauCeti.NumberField.Units.unitLatticeSubrep K L).toRepresentation σ y) =
      TauCeti.fullUnitLatticeRepresentation L K σ
        ((unitLatticeSubrepAugmentationIso L K).symm y) :=
  Representation.IntertwiningMap.isIntertwining _ _
    (unitLatticeSubrepAugmentationIso L K).symm.toIntertwiningMap σ y

/-- On unit embeddings, `unitLatticeSubrepAugmentationIso` sends `TauCeti.unitLogEmbedding L u`
to `NumberField.Units.logEmbedding L u`. -/
theorem unitLatticeSubrepAugmentationIso_embedding (u : Additive (𝓞 L)ˣ) :
    (unitLatticeSubrepAugmentationIso L K
        ⟨TauCeti.unitLogEmbedding L u, (TauCeti.mem_fullUnitLattice L _).mpr ⟨u, rfl⟩⟩).val =
      NumberField.Units.logEmbedding L u := by
  rw [unitLatticeSubrepAugmentationIso_apply, TauCeti.unitLogCoordinates_embedding]

/-- The Galois representation of `Gal(L/K)` on `TauCeti.euclideanLogSpace L`. -/
def galoisEuclideanRepresentation : Representation ℝ Gal(L/K) (TauCeti.euclideanLogSpace L) where
  toFun σ := (TauCeti.euclideanLogSpaceEquiv L).symm.toLinearMap ∘ₗ
    (TauCeti.unitLogRepresentation L K σ) ∘ₗ (TauCeti.euclideanLogSpaceEquiv L).toLinearMap
  map_one' := by ext x w; simp
  map_mul' σ τ := by ext x w; simp

/-- Coordinatewise formula for `galoisEuclideanRepresentation`. -/
@[simp] theorem galoisEuclideanRepresentation_apply (σ : Gal(L/K))
    (x : TauCeti.euclideanLogSpace L) (w : InfinitePlace L) :
    (galoisEuclideanRepresentation L K σ x).val w = x.val (σ⁻¹ • w) := by
  rw [galoisEuclideanRepresentation]
  simp [TauCeti.euclideanLogSpaceEquiv_apply, TauCeti.euclideanLogSpaceEquiv_symm_apply]

/-- Each `σ : Gal(L/K)` acts as a linear isometry equivalence on `TauCeti.euclideanLogSpace L`. -/
def galoisEuclideanIsometry (σ : Gal(L/K)) :
    TauCeti.euclideanLogSpace L ≃ₗᵢ[ℝ] TauCeti.euclideanLogSpace L where
  toLinearEquiv := LinearEquiv.ofLinearMap (galoisEuclideanRepresentation L K σ)
    (galoisEuclideanRepresentation L K σ⁻¹) (by ext x w; simp) (by ext x w; simp)
  norm_map' x := by
    have hsq : ‖galoisEuclideanRepresentation L K σ x‖ ^ 2 = ‖x‖ ^ 2 := by
      simp only [← Submodule.norm_coe, EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
      simpa only [galoisEuclideanRepresentation_apply, MulAction.toPerm_apply] using
        Equiv.sum_comp (MulAction.toPerm σ⁻¹) (fun w ↦ (x.val w) ^ 2)
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Coordinatewise action of `galoisEuclideanIsometry`. -/
@[simp] theorem galoisEuclideanIsometry_apply (σ : Gal(L/K))
    (x : TauCeti.euclideanLogSpace L) (w : InfinitePlace L) :
    (galoisEuclideanIsometry L K σ x).val w = x.val (σ⁻¹ • w) := by
  rw [galoisEuclideanIsometry]; simp

/-- `galoisEuclideanIsometry` preserves the Euclidean inner product on `euclideanLogSpace L`. -/
theorem galoisEuclideanIsometry_inner (σ : Gal(L/K)) (x y : TauCeti.euclideanLogSpace L) :
    ⟪galoisEuclideanIsometry L K σ x, galoisEuclideanIsometry L K σ y⟫_ℝ = ⟪x, y⟫_ℝ :=
  (galoisEuclideanIsometry L K σ).inner_map_map x y

/-- `galoisEuclideanIsometry` preserves the Euclidean norm on `euclideanLogSpace L`. -/
theorem galoisEuclideanIsometry_norm (σ : Gal(L/K)) (x : TauCeti.euclideanLogSpace L) :
    ‖galoisEuclideanIsometry L K σ x‖ = ‖x‖ := (galoisEuclideanIsometry L K σ).norm_map x

/-- `galoisEuclideanIsometry` acts measure-preservingly on `TauCeti.euclideanLogSpace L`. -/
theorem galoisEuclideanIsometry_measurePreserving (σ : Gal(L/K)) :
    MeasurePreserving (galoisEuclideanIsometry L K σ) :=
  (galoisEuclideanIsometry L K σ).measurePreserving

/-- `galoisEuclideanIsometry` intertwines the Galois action on units with
`euclideanLogEmbedding`. -/
@[simp] theorem galoisEuclideanIsometry_embedding (σ : Gal(L/K)) (u : (𝓞 L)ˣ) :
    galoisEuclideanIsometry L K σ (euclideanLogEmbedding L (.ofMul u)) =
      euclideanLogEmbedding L
        (.ofMul (Units.map (RingOfIntegers.mapRingEquiv σ.toRingEquiv) u)) := by
  ext w; rw [galoisEuclideanIsometry_apply, euclideanLogEmbedding_apply,
    euclideanLogEmbedding_apply]
  have hw := congrArg (fun z : TauCeti.singleParityCheckCode ℝ (InfinitePlace L) ↦ z.val w)
    (TauCeti.unitLogRepresentation_embedding L K σ u)
  simpa only [TauCeti.unitLogRepresentation_apply, TauCeti.unitLogEmbedding_apply,
    toMul_ofMul] using hw

/-- `TauCeti.euclideanUnitLattice L` is stable under `galoisEuclideanIsometry`. -/
theorem galoisEuclideanIsometry_mem_euclideanUnitLattice (σ : Gal(L/K))
    {x : TauCeti.euclideanLogSpace L} (hx : x ∈ TauCeti.euclideanUnitLattice L) :
    galoisEuclideanIsometry L K σ x ∈ TauCeti.euclideanUnitLattice L := by
  obtain ⟨u, rfl⟩ := (euclideanLog_mem_euclideanUnitLattice_iff L x).mp hx
  rw [← ofMul_toMul u, galoisEuclideanIsometry_embedding]
  exact euclideanLogEmbedding_mem_euclideanUnitLattice L _

/-- `TauCeti.euclideanLogSpaceEquiv L` intertwines `galoisEuclideanRepresentation L K` and
`TauCeti.unitLogRepresentation L K`. -/
def galoisEuclideanRepEquivUnitLog :
    Representation.Equiv (galoisEuclideanRepresentation L K) (TauCeti.unitLogRepresentation L K) :=
  Representation.Equiv.mk (TauCeti.euclideanLogSpaceEquiv L) fun σ ↦ LinearMap.ext fun x ↦ by
    ext w; simp [TauCeti.euclideanLogSpaceEquiv_apply, TauCeti.unitLogRepresentation_apply,
      galoisEuclideanRepresentation_apply]

@[simp] theorem galoisEuclideanRepEquivUnitLog_apply (x : TauCeti.euclideanLogSpace L) :
    galoisEuclideanRepEquivUnitLog L K x = TauCeti.euclideanLogSpaceEquiv L x :=
  by rw [galoisEuclideanRepEquivUnitLog]; rfl

/-- `TauCeti.euclideanLogCoordinates L` intertwines `galoisEuclideanRepresentation L K` and
`TauCeti.NumberField.Units.logSpaceRep K L`. -/
def galoisEuclideanRepEquivLogSpace : Representation.Equiv (galoisEuclideanRepresentation L K)
    (TauCeti.NumberField.Units.logSpaceRep K L) :=
  (galoisEuclideanRepEquivUnitLog L K).trans (unitLogRepresentationEquiv L K)

@[simp] theorem galoisEuclideanRepEquivLogSpace_apply (x : TauCeti.euclideanLogSpace L) :
    galoisEuclideanRepEquivLogSpace L K x = TauCeti.euclideanLogCoordinates L x := by
  rw [galoisEuclideanRepEquivLogSpace]
  simp [TauCeti.euclideanLogCoordinates_eq_unitLogCoordinates]

end GaloisOverBase

end GaloisRepresentations

/-! ## Section 4: Concrete non-vacuity examples -/

section Witnesses

/- Rank-zero example on `K = ℚ`: `rank ℚ = 0`, `regulator ℚ = 1`, Euclidean covolume `= 1`,
every subgroup of `(𝓞 ℚ)ˣ` has `H ⊔ torsion ℚ = ⊤`, and `traceZeroProj ℚ = 0`. -/
example (H : Subgroup (𝓞 ℚ)ˣ) :
    NumberField.Units.rank ℚ = 0 ∧ NumberField.Units.regulator ℚ = 1 ∧
      ZLattice.covolume (TauCeti.euclideanUnitLattice ℚ) = 1 ∧
      ZLattice.covolume (euclideanLogSublattice ℚ H) = 1 ∧
      (H ⊔ NumberField.Units.torsion ℚ).index = 1 ∧ traceZeroProj ℚ = 0 := by
  classical
  have hr := NumberField.Units.rank_eq_zero_of_finrank_eq_one ℚ (Module.finrank_self ℚ)
  have hreg : NumberField.Units.regulator ℚ = 1 := NumberField.Units.regulator_rat_eq_one
  have hcov : ZLattice.covolume (TauCeti.euclideanUnitLattice ℚ) = 1 := by
    rw [TauCeti.covolume_euclideanUnitLattice, hr, hreg]; norm_num
  have htor : NumberField.Units.torsion ℚ = ⊤ := eq_top_iff.mpr fun u _ ↦ by
    rw [NumberField.Units.mem_torsion]; intro w; rw [Subsingleton.elim w Rat.infinitePlace]
    rcases Rat.RingOfIntegers.isUnit_iff.mp u.isUnit with h1 | h1 <;> simp [h1]
  have hsup : H ⊔ NumberField.Units.torsion ℚ = ⊤ := by rw [htor, sup_top_eq]
  have hidx : (H ⊔ NumberField.Units.torsion ℚ).index = 1 := by rw [hsup, Subgroup.index_top]
  have _ : H.FiniteIndex := by
    rw [NumberField.Units.finiteIndex_iff_sup_torsion_finiteIndex, hsup]; infer_instance
  have hcovH : ZLattice.covolume (euclideanLogSublattice ℚ H) = 1 := by
    rw [finiteIndexSubgroup_covolume_mul_index ℚ H, hidx, hcov]; norm_num
  refine ⟨hr, hreg, hcov, hcovH, hidx, LinearMap.ext fun x ↦ Subtype.ext <| funext fun w ↦ ?_⟩
  have hcard := (NumberField.Units.rank_eq_zero_iff_card_infinitePlace_eq_one ℚ).mp hr
  have hsum : ∑ v : InfinitePlace ℚ, x v = x w := Finset.sum_eq_single w
    (fun v _ hne ↦ absurd (Subsingleton.elim v w) hne) (fun h ↦ absurd (Finset.mem_univ w) h)
  rw [traceZeroProj_apply, hcard, hsum]; simp

private theorem irreducible_goldenPoly_rat : Irreducible (X ^ 2 - X - 1 : ℚ[X]) := by
  have hdeg : (X ^ 2 - X - 1 : ℚ[X]).natDegree = 2 := by compute_degree!
  refine Polynomial.irreducible_of_degree_le_three_of_not_isRoot
    (by rw [hdeg]; decide) fun q hq ↦ ?_
  have hq0 : q ^ 2 - q - 1 = 0 := by simpa using hq
  have hint : q.num ^ 2 - q.num * (q.den : ℤ) - (q.den : ℤ) ^ 2 = 0 := by
    have hmul : (q * q.den) ^ 2 - (q * q.den) * q.den - (q.den : ℚ) ^ 2 = 0 := by
      linear_combination (q.den : ℚ) ^ 2 * hq0
    rw [Rat.mul_den_eq_num] at hmul; exact_mod_cast hmul
  have hmod := congrArg (Int.cast : ℤ → ZMod 2) hint; push_cast at hmod
  have hmod2 : ∀ x y : ZMod 2, x ^ 2 - x * y - y ^ 2 = 0 → x = 0 ∧ y = 0 := by decide
  have hboth := hmod2 (q.num : ZMod 2) ((q.den : ℤ) : ZMod 2) (by simpa using hmod)
  have h2 : (2 : ℕ) ∣ 1 := q.reduced ▸ Nat.dvd_gcd
    (Int.natCast_dvd.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd q.num 2).mp hboth.1))
    (Int.natCast_dvd.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd (q.den : ℤ) 2).mp hboth.2))
  omega

private def euclideanLogGoldenField : Type := AdjoinRoot (X ^ 2 - X - 1 : ℚ[X])

private local instance instFieldEuclideanLogGoldenField : Field euclideanLogGoldenField :=
  let _ : Fact (Irreducible (X ^ 2 - X - 1 : ℚ[X])) := ⟨irreducible_goldenPoly_rat⟩
  inferInstanceAs (Field (AdjoinRoot (X ^ 2 - X - 1 : ℚ[X])))

private local instance instCharZeroEuclideanLogGoldenField : CharZero euclideanLogGoldenField :=
  let _ : Fact (Irreducible (X ^ 2 - X - 1 : ℚ[X])) := ⟨irreducible_goldenPoly_rat⟩
  inferInstanceAs (CharZero (AdjoinRoot (X ^ 2 - X - 1 : ℚ[X])))

private local instance instAlgebraRatEuclideanLogGoldenField :
    Algebra ℚ euclideanLogGoldenField :=
  let _ : Fact (Irreducible (X ^ 2 - X - 1 : ℚ[X])) := ⟨irreducible_goldenPoly_rat⟩
  inferInstanceAs (Algebra ℚ (AdjoinRoot (X ^ 2 - X - 1 : ℚ[X])))

private def goldenFieldAlgEquiv :
    AdjoinRoot (X ^ 2 - X - 1 : ℚ[X]) ≃ₐ[ℚ] euclideanLogGoldenField :=
  let _ : Fact (Irreducible (X ^ 2 - X - 1 : ℚ[X])) := ⟨irreducible_goldenPoly_rat⟩
  { RingEquiv.refl _ with commutes' := fun _ ↦ rfl }

private local instance instNumberFieldEuclideanLogGoldenField :
    NumberField euclideanLogGoldenField :=
  have : Module.Finite ℚ (AdjoinRoot (X ^ 2 - X - 1 : ℚ[X])) :=
    (AdjoinRoot.powerBasis irreducible_goldenPoly_rat.ne_zero).finite
  have : FiniteDimensional ℚ euclideanLogGoldenField :=
    Module.Finite.equiv goldenFieldAlgEquiv.toLinearEquiv
  ⟨⟩

private theorem goldenField_gen_data :
    ∃ θ : 𝓞 euclideanLogGoldenField, minpoly ℤ θ = X ^ 2 - X - 1 ∧
      Algebra.adjoin ℚ {(θ : euclideanLogGoldenField)} = ⊤ := by
  let α : euclideanLogGoldenField := goldenFieldAlgEquiv (AdjoinRoot.root _)
  have haeval_ℚ : Polynomial.aeval α (X ^ 2 - X - 1 : ℚ[X]) = 0 := by
    dsimp [α]; rw [Polynomial.aeval_algHom_apply, AdjoinRoot.aeval_eq, AdjoinRoot.mk_self, map_zero]
  have haeval_ℤ : Polynomial.aeval α (X ^ 2 - X - 1 : ℤ[X]) = 0 := by
    rw [← Polynomial.aeval_map_algebraMap ℚ α]; simpa using haeval_ℚ
  let θ : 𝓞 euclideanLogGoldenField := ⟨α, X ^ 2 - X - 1, by monicity!, haeval_ℤ⟩
  have hmin_ℚ : minpoly ℚ α = X ^ 2 - X - 1 :=
    (minpoly.eq_of_irreducible_of_monic irreducible_goldenPoly_rat haeval_ℚ (by monicity!)).symm
  have hmin_ℤ : minpoly ℤ θ = X ^ 2 - X - 1 := by
    apply Polynomial.map_injective (algebraMap ℤ ℚ) (algebraMap ℤ ℚ).injective_int
    rw [← _root_.NumberField.RingOfIntegers.minpoly_rat_coe θ]
    change minpoly ℚ α = _; rw [hmin_ℚ]; simp
  refine ⟨θ, hmin_ℤ, eq_top_iff.mpr fun x _ ↦ ?_⟩
  let pb := AdjoinRoot.powerBasis irreducible_goldenPoly_rat.ne_zero
  have himg : goldenFieldAlgEquiv (goldenFieldAlgEquiv.symm x) ∈
      (Algebra.adjoin ℚ ({pb.gen} : Set _)).map goldenFieldAlgEquiv.toAlgHom :=
    Subalgebra.mem_map.mpr ⟨goldenFieldAlgEquiv.symm x, by rw [pb.adjoin_gen_eq_top]; trivial, rfl⟩
  rwa [goldenFieldAlgEquiv.apply_symm_apply, AlgHom.map_adjoin, Set.image_singleton,
    AdjoinRoot.powerBasis_gen] at himg

/- Positive-rank example on `ℚ(√5)`: rank `1`, regulator `Real.log ((1 + Real.sqrt 5) / 2)`,
Euclidean covolume `√2 * log ((1 + √5)/2)`, an explicit index-`2` unit subgroup whose Euclidean
sublattice has doubled covolume, a nontrivial trace-zero projection, and a nontrivial Galois sign
flip on the unit lattice. -/
example :
    NumberField.Units.rank euclideanLogGoldenField = 1 ∧
      NumberField.Units.regulator euclideanLogGoldenField = Real.log ((1 + Real.sqrt 5) / 2) ∧
      ZLattice.covolume (TauCeti.euclideanUnitLattice euclideanLogGoldenField) =
        Real.sqrt 2 * Real.log ((1 + Real.sqrt 5) / 2) ∧
      (∃ H : Subgroup (𝓞 euclideanLogGoldenField)ˣ,
        H.FiniteIndex ∧ (H ⊔ NumberField.Units.torsion euclideanLogGoldenField).index = 2 ∧
        ZLattice.covolume (euclideanLogSublattice euclideanLogGoldenField H) =
          2 * ZLattice.covolume (TauCeti.euclideanUnitLattice euclideanLogGoldenField)) ∧
      (∃ x : InfinitePlace euclideanLogGoldenField → ℝ,
        traceZeroProj euclideanLogGoldenField x ≠ 0 ∧
          (traceZeroProj euclideanLogGoldenField x).val ≠ x) ∧
      (∃ σ : Gal(euclideanLogGoldenField/ℚ),
        ∃ v : TauCeti.euclideanLogSpace euclideanLogGoldenField,
          v ∈ TauCeti.euclideanUnitLattice euclideanLogGoldenField ∧
            galoisEuclideanIsometry euclideanLogGoldenField ℚ σ v ≠ v) := by
  classical
  obtain ⟨θ, hmin, hgen⟩ := goldenField_gen_data
  have hrank := TauCeti.NumberField.Sqrt5.units_rank_eq_one hmin hgen
  have hreg : NumberField.Units.regulator euclideanLogGoldenField =
      Real.log ((1 + Real.sqrt 5) / 2) := by
    rw [TauCeti.NumberField.Sqrt5.regulator_eq_log_goldenRatio hmin hgen, Real.goldenRatio]
  have hcov : ZLattice.covolume (TauCeti.euclideanUnitLattice euclideanLogGoldenField) =
      Real.sqrt 2 * Real.log ((1 + Real.sqrt 5) / 2) := by
    rw [TauCeti.covolume_euclideanUnitLattice, hrank, hreg]; norm_num
  let u : (𝓞 euclideanLogGoldenField)ˣ :=
    Units.mkOfMulEqOne θ (θ - 1) (TauCeti.NumberField.Sqrt5.mul_sub_one_eq_one hmin)
  have hu : (u : 𝓞 euclideanLogGoldenField) = θ := Units.val_mkOfMulEqOne _
  obtain ⟨w, hw, hwθ⟩ :=
    TauCeti.NumberField.Sqrt5.exists_isReal_and_apply_eq_goldenRatio hmin hgen
  have hwu : w (u : euclideanLogGoldenField) = Real.goldenRatio := by
    change w ((u : 𝓞 euclideanLogGoldenField) : euclideanLogGoldenField) = Real.goldenRatio
    rw [hu]; exact hwθ
  let H : Subgroup (𝓞 euclideanLogGoldenField)ˣ := Subgroup.closure {u ^ 2}
  have hidx : (H ⊔ NumberField.Units.torsion euclideanLogGoldenField).index = 2 := by
    have hmul := TauCeti.NumberField.Units.mult_abs_log_eq_index_mul_regulator hrank (u ^ 2) w
    have hw2 : w ((u ^ 2 : (𝓞 euclideanLogGoldenField)ˣ) : euclideanLogGoldenField) =
        Real.goldenRatio ^ 2 := by rw [NumberField.Units.coe_pow, map_pow, hwu]
    have hlhs : (w.mult : ℝ) * |Real.log (w ((u ^ 2 : (𝓞 euclideanLogGoldenField)ˣ) :
        euclideanLogGoldenField))| = 2 * NumberField.Units.regulator euclideanLogGoldenField := by
      rw [hw2, hw.mult_eq_one, Nat.cast_one, one_mul, Real.log_pow, Nat.cast_ofNat, abs_mul,
        abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos (Real.log_pos Real.one_lt_goldenRatio),
        TauCeti.NumberField.Sqrt5.regulator_eq_log_goldenRatio hmin hgen]
    exact_mod_cast mul_right_cancel₀ (NumberField.Units.regulator_pos _).ne'
      (hmul.symm.trans hlhs)
  have hfin : H.FiniteIndex := by
    rw [NumberField.Units.finiteIndex_iff_sup_torsion_finiteIndex, Subgroup.finiteIndex_iff, hidx]
    norm_num
  have hcovH : ZLattice.covolume (euclideanLogSublattice euclideanLogGoldenField H) =
      2 * ZLattice.covolume (TauCeti.euclideanUnitLattice euclideanLogGoldenField) := by
    rw [finiteIndexSubgroup_covolume_mul_index euclideanLogGoldenField H, hidx]; norm_num
  let x₀ : InfinitePlace euclideanLogGoldenField → ℝ := fun v ↦ if v = w then 1 else 0
  have hplaces : Fintype.card (InfinitePlace euclideanLogGoldenField) = 2 := by
    have := Fintype.card_pos (α := InfinitePlace euclideanLogGoldenField)
    unfold NumberField.Units.rank at hrank; omega
  have hx₀_proj_w : (traceZeroProj euclideanLogGoldenField x₀).val w = 1 / 2 := by
    rw [traceZeroProj_apply, hplaces]; simp [x₀]; norm_num
  have hx₀_ne0 : traceZeroProj euclideanLogGoldenField x₀ ≠ 0 := fun h0 ↦ by
    have hw0 := congrArg (fun z : TauCeti.singleParityCheckCode ℝ _ ↦ z.val w) h0
    rw [hx₀_proj_w, Submodule.coe_zero, Pi.zero_apply] at hw0; norm_num at hw0
  have hx₀_nex : (traceZeroProj euclideanLogGoldenField x₀).val ≠ x₀ := fun hEq ↦ by
    have hwEq := congrFun hEq w; rw [hx₀_proj_w] at hwEq; simp [x₀] at hwEq
  have _ : Algebra.IsQuadraticExtension ℚ euclideanLogGoldenField :=
    ⟨TauCeti.NumberField.Sqrt5.finrank_eq_two hmin hgen⟩
  obtain ⟨σ, hσ⟩ := Algebra.IsQuadraticExtension.exists_algEquiv_ne_one ℚ euclideanLogGoldenField
  have hσ_inv : σ⁻¹ = σ := inv_eq_of_mul_eq_one_right
    (Algebra.IsQuadraticExtension.algEquiv_mul_self ℚ euclideanLogGoldenField σ)
  have hσθ_ne : σ (θ : euclideanLogGoldenField) ≠ θ := fun heq ↦ hσ <| AlgEquiv.ext fun x ↦ by
    have hx : x ∈ Algebra.adjoin ℚ {(θ : euclideanLogGoldenField)} := hgen ▸ trivial
    induction hx using Algebra.adjoin_induction with
    | mem y hy => exact Set.mem_singleton_iff.mp hy ▸ heq
    | algebraMap r => exact σ.commutes r
    | add a b _ _ ha hb => simp [ha, hb]
    | mul a b _ _ ha hb => simp [ha, hb]
  have hθ_sq : (θ : euclideanLogGoldenField) ^ 2 - θ - 1 = 0 := by
    have h := minpoly.aeval ℤ θ
    simp only [hmin, map_sub, map_pow, aeval_X, map_one] at h
    exact_mod_cast congrArg ((↑) : 𝓞 euclideanLogGoldenField → euclideanLogGoldenField) h
  have hσθ_eq : σ (θ : euclideanLogGoldenField) = 1 - θ := by
    have hσθ_sq : (σ (θ : euclideanLogGoldenField)) ^ 2 - σ θ - 1 = 0 := by
      simpa only [map_sub, map_pow, map_one, map_zero] using congrArg σ hθ_sq
    rcases mul_eq_zero.mp (by linear_combination hσθ_sq - hθ_sq :
        (σ (θ : euclideanLogGoldenField) - θ) * (σ θ + θ - 1) = 0) with h0 | h1
    · exact absurd (sub_eq_zero.mp h0) hσθ_ne
    · linear_combination h1
  let v := euclideanLogEmbedding euclideanLogGoldenField (.ofMul u)
  have hv_w : v.val w = Real.log Real.goldenRatio := by simp [v, hw.mult_eq_one, hwu]
  have hw_inv : w (1 - (θ : euclideanLogGoldenField)) = Real.goldenRatio⁻¹ := by
    have hmap := congrArg w
      (by linear_combination -hθ_sq : (θ : euclideanLogGoldenField) * (1 - θ) = -1)
    have hneg1 : w (-1 : euclideanLogGoldenField) = 1 := (w.1.map_neg 1).trans w.1.map_one
    rw [map_mul, hneg1] at hmap; exact eq_inv_of_mul_eq_one_right (hwθ ▸ hmap)
  have hσ_w : (galoisEuclideanIsometry euclideanLogGoldenField ℚ σ v).val w =
      -Real.log Real.goldenRatio := by
    rw [galoisEuclideanIsometry_apply, hσ_inv]
    simp only [v, euclideanLogEmbedding_apply, toMul_ofMul]
    have hmult : (σ • w).mult = 1 := (isReal_smul_iff.mpr hw).mult_eq_one
    have hwσ : (σ • w) (u : euclideanLogGoldenField) = Real.goldenRatio⁻¹ := by
      change w (σ.symm ((u : 𝓞 euclideanLogGoldenField) : euclideanLogGoldenField)) = _
      rw [show σ.symm = σ⁻¹ from rfl, hσ_inv, hu, hσθ_eq, hw_inv]
    rw [hmult, Nat.cast_one, one_mul, hwσ, Real.log_inv]
  have hv_ne : galoisEuclideanIsometry euclideanLogGoldenField ℚ σ v ≠ v := fun heq ↦ by
    have hweq := congrArg (fun z : TauCeti.euclideanLogSpace _ ↦ z.val w) heq
    rw [hσ_w, hv_w] at hweq; linarith [Real.log_pos Real.one_lt_goldenRatio]
  exact ⟨hrank, hreg, hcov, ⟨H, hfin, hidx, hcovH⟩, ⟨x₀, hx₀_ne0, hx₀_nex⟩,
    ⟨σ, v, euclideanLogEmbedding_mem_euclideanUnitLattice _ _, hv_ne⟩⟩

end Witnesses

end PaperLib.NumberTheory.DirichletLogLatticeRepInterop
