/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.CStarAlgebra.CStarModule.Order
public import PaperLib.Analysis.CStarAlgebra.CStarModule.Submodule

import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.LinearAlgebra.Projection
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Extend
import Mathlib.Topology.ContinuousMap.Weierstrass

/-!
# Partial Isometries, Wegge-Olsen Polar Decomposition, and Fractional-Power Intertwining

This module develops the theory of partial isometries, Wegge-Olsen's characterization and
uniqueness of polar decompositions `T = U * CFC.abs T` on complete Hilbert `C*`-modules,
and the Liu–Luo–Xu fractional-power intertwining identities for polar factors. All results
are proved under standard Lean axioms.

## Main definitions

* `PaperLib.CStarModule.AdjointableMap.IsPartialIsometry`: predicate `U.comp (U.symm.comp U) = U`
  defining partial isometries between Hilbert `C*`-modules.
* `PaperLib.CStarModule.AdjointableEnd.IsPolarDecomposition`: predicate characterizing polar
  decompositions `T = U * CFC.abs T` with matching kernels and range closures.
* `PaperLib.CStarModule.AdjointableEnd.HasPolarDecomposition` and
  `PaperLib.CStarModule.AdjointableEnd.polarFactor`: existence predicate and chosen polar factor.

## Main results

* `PaperLib.CStarModule.AdjointableMap.IsPartialIsometry.symm`,
  `PaperLib.CStarModule.AdjointableMap.IsPartialIsometry.symm_comp_self_idem`,
  `PaperLib.CStarModule.AdjointableMap.IsPartialIsometry.comp_symm_self_idem`,
  `PaperLib.CStarModule.AdjointableMap.IsPartialIsometry.of_symm_comp_self_idem`,
  `PaperLib.CStarModule.AdjointableMap.IsPartialIsometry.isOrthogonallyComplemented_range_symm`,
  `PaperLib.CStarModule.AdjointableMap.IsPartialIsometry.isOrthogonallyComplemented_range`, and
  `PaperLib.CStarModule.AdjointableMap.IsPartialIsometry.norm_apply_of_mem_range_symm`:
  idempotence, orthogonal complementation, and isometric characterizations of partial isometries.
* `PaperLib.CStarModule.AdjointableEnd.isPolarDecomposition_of_range_le`,
  `PaperLib.CStarModule.AdjointableEnd.IsPolarDecomposition.unique`,
  `PaperLib.CStarModule.AdjointableEnd.IsPolarDecomposition.adjoint`,
  `PaperLib.CStarModule.AdjointableEnd.IsPolarDecomposition.mul_abs_mul_star`, and
  `PaperLib.CStarModule.AdjointableEnd.IsPolarDecomposition.star_mul_abs_star_mul`: sufficiency,
  uniqueness, and adjoint symmetry of polar decompositions.
* `PaperLib.CStarModule.AdjointableEnd.hasPolarDecomposition_iff_isOrthogonallyComplemented`,
  `PaperLib.CStarModule.AdjointableEnd.hasPolarDecomposition_of_isClosed_range`, and
  `PaperLib.CStarModule.AdjointableEnd.hasPolarDecomposition_complex`: Wegge-Olsen's necessary
  and sufficient complementation criterion, closed-range existence, and complex Hilbert space
  existence.
* `PaperLib.CStarModule.AdjointableEnd.IsPolarDecomposition.mul_abs_rpow_mul_star`,
  `PaperLib.CStarModule.AdjointableEnd.IsPolarDecomposition.mul_abs_rpow`,
  `PaperLib.CStarModule.AdjointableEnd.IsPolarDecomposition.abs_rpow_mul_star`, and
  `PaperLib.CStarModule.AdjointableEnd.IsPolarDecomposition.star_mul_abs_star_rpow_mul`:
  Liu–Luo–Xu fractional-power intertwining identities for `0 < t : ℝ`.
* `PaperLib.CStarModule.AdjointableEnd.hasPolarDecomposition_shiftEuclidean2` and
  `PaperLib.CStarModule.AdjointableEnd.hasPolarDecomposition_diagEuclidean2`: concrete polar
  decomposition witnesses on `EuclideanSpace ℂ (Fin 2)`.

## References

* N. E. Wegge-Olsen, *K-Theory and `C*`-Algebras: A Friendly Approach*, Oxford Univ. Press, 1993.
* E. C. Lance, *Hilbert `C*`-Modules: A Toolkit for Operator Algebraists*, London Math. Soc.
  Lecture Note Ser. 210, Cambridge Univ. Press, 1995, doi:10.1017/CBO9780511526206.
* W. L. Paschke, *Inner product modules over `B*`-algebras*, Trans. Amer. Math. Soc. 182 (1973),
  443–468, doi:10.1090/S0002-9947-1973-0355613-0.
* Q. Xu and L. Sheng, *Positive semi-definite matrices of adjointable operators on Hilbert
  `C*`-modules*, Linear Algebra Appl. 428 (2008), 992–1000, doi:10.1016/j.laa.2007.08.035.
* Y. Liu, W. Luo, and Q. Xu, *Polar decompositions and fractional-power intertwining for
  adjointable operators on Hilbert `C*`-modules*, 2018.
-/

public section

open scoped InnerProductSpace ComplexOrder CStarAlgebra NNReal Polynomial
open Filter Topology

namespace PaperLib.CStarModule
open _root_.CStarModule

namespace AdjointableMap

/-! ### 1. Partial Isometries on Hilbert `C*`-Modules -/

section PartialIsometry
open _root_.CStarModule.AdjointableMap
variable {A E F : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul A E] [CStarModule A E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [SMul A F] [CStarModule A F]

/-- An adjointable operator `U : AdjointableMap A E F` is a *partial isometry* if
`U.comp (U.symm.comp U) = U`. -/
@[expose] def IsPartialIsometry (U : _root_.CStarModule.AdjointableMap A E F) : Prop :=
  U.comp (U.symm.comp U) = U

lemma isPartialIsometry_def (U : _root_.CStarModule.AdjointableMap A E F) :
    IsPartialIsometry U = (U.comp (U.symm.comp U) = U) := rfl

@[simp, grind =] lemma isPartialIsometry_iff {U : _root_.CStarModule.AdjointableMap A E F} :
    IsPartialIsometry U ↔ U.comp (U.symm.comp U) = U := Iff.rfl

/-- The adjoint `U.symm` of a partial isometry `U` is a partial isometry. -/
theorem IsPartialIsometry.symm {U : _root_.CStarModule.AdjointableMap A E F}
    (hU : IsPartialIsometry U) :
    IsPartialIsometry U.symm := by
  have h := congrArg _root_.CStarModule.AdjointableMap.symm hU
  simpa only [isPartialIsometry_iff, symm_comp, symm_symm, comp_assoc] using h

/-- If `U` is a partial isometry, then `U.symm.comp U` is an idempotent endomorphism on `E`. -/
theorem IsPartialIsometry.symm_comp_self_idem {U : _root_.CStarModule.AdjointableMap A E F}
    (hU : IsPartialIsometry U) :
    (U.symm.comp U).comp (U.symm.comp U) = U.symm.comp U := by
  rw [comp_assoc, hU]

/-- If `U` is a partial isometry, then `U.comp U.symm` is an idempotent endomorphism on `F`. -/
theorem IsPartialIsometry.comp_symm_self_idem {U : _root_.CStarModule.AdjointableMap A E F}
    (hU : IsPartialIsometry U) :
    (U.comp U.symm).comp (U.comp U.symm) = U.comp U.symm := by
  simpa only [symm_symm] using hU.symm.symm_comp_self_idem

/-- If `U.symm.comp U` is idempotent, then `U` is a partial isometry. -/
theorem IsPartialIsometry.of_symm_comp_self_idem {U : _root_.CStarModule.AdjointableMap A E F}
    (hP : (U.symm.comp U).comp (U.symm.comp U) = U.symm.comp U) :
    IsPartialIsometry U := by
  let P : AdjointableEnd A E := U.symm.comp U
  let D : _root_.CStarModule.AdjointableMap A E F := U.comp P - U
  have hP2 : ∀ z : E, P (P z) = P z := fun z ↦ by
    have := DFunLike.congr_fun hP z
    simpa [P] using this
  have hD0 : D.symm.comp D = 0 := by
    have hDz : ∀ z : E, (U.comp P - U).symm (U z) = 0 := by
      intro z
      apply inner_self (A := A).mp
      set v := (U.comp P - U).symm (U z)
      have hv : ⟪(U.comp P - U).symm (U z), v⟫_A = ⟪P (P z), v⟫_A - ⟪P z, v⟫_A := by
        rw [(U.comp P - U).symm.inner_map_left]
        change ⟪U z, (U.comp P - U) v⟫_A = ⟪P (P z), v⟫_A - ⟪P z, v⟫_A
        rw [sub_apply', comp_apply, _root_.CStarModule.inner_sub_right, U.inner_map_left,
          U.inner_map_left, ← symm_apply, ← symm_apply]
        change ⟪z, P (P v)⟫_A - ⟪z, P v⟫_A = ⟪P (P z), v⟫_A - ⟪P z, v⟫_A
        simp only [hP2, sub_self]
      rw [hv, hP2, sub_self]
    ext x
    rw [comp_apply]
    change (U.comp P - U).symm (U (P x) - U x) = 0
    rw [map_sub, hDz, hDz, sub_self]
  refine sub_eq_zero.mp (ext fun x ↦ inner_self (A := A).mp ?_)
  rw [D.inner_map_left, ← symm_apply, ← comp_apply, hD0,
    _root_.CStarModule.AdjointableMap.zero_apply, _root_.CStarModule.inner_zero_right]

/-- For a partial isometry `U`, `range (U.symm.comp U) = range U.symm`. -/
theorem IsPartialIsometry.range_symm_comp_self {U : _root_.CStarModule.AdjointableMap A E F}
    (hU : IsPartialIsometry U) :
    range (U.symm.comp U) = range U.symm := by
  refine le_antisymm (range_comp_le U.symm U) ?_
  rintro _ ⟨y, rfl⟩
  refine ⟨U.symm y, ?_⟩
  have h := DFunLike.congr_fun hU.symm y
  rw [comp_apply, comp_apply] at h
  change (U.symm.comp U) (U.symm y) = U.symm y
  rw [comp_apply]
  simpa only [symm_symm] using h

/-- For a partial isometry `U`, `range (U.comp U.symm) = range U`. -/
theorem IsPartialIsometry.range_comp_symm_self {U : _root_.CStarModule.AdjointableMap A E F}
    (hU : IsPartialIsometry U) :
    range (U.comp U.symm) = range U := by
  simpa only [symm_symm] using hU.symm.range_symm_comp_self

/-- A partial isometry `U` acts as the identity on `range U.symm`. -/
theorem IsPartialIsometry.symm_comp_apply_of_mem_range_symm
    {U : _root_.CStarModule.AdjointableMap A E F}
    (hU : IsPartialIsometry U) {x : E} (hx : x ∈ range U.symm) :
    (U.symm.comp U) x = x := by
  rw [← hU.range_symm_comp_self] at hx
  obtain ⟨z, rfl⟩ := hx
  exact DFunLike.congr_fun hU.symm_comp_self_idem z

/-- A partial isometry `U` preserves norms on `range U.symm`. -/
theorem IsPartialIsometry.norm_apply_of_mem_range_symm
    {U : _root_.CStarModule.AdjointableMap A E F}
    (hU : IsPartialIsometry U) {x : E} (hx : x ∈ range U.symm) :
    ‖U x‖ = ‖x‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_eq A, norm_sq_eq A,
    U.inner_map_left, ← symm_apply, ← comp_apply, hU.symm_comp_apply_of_mem_range_symm hx]

/-- The initial space `range U.symm` of a partial isometry `U` is orthogonally complemented. -/
theorem IsPartialIsometry.isOrthogonallyComplemented_range_symm
    {U : _root_.CStarModule.AdjointableMap A E F}
    (hU : IsPartialIsometry U) :
    IsOrthogonallyComplemented A (range U.symm) := by
  rw [isOrthogonallyComplemented_iff_forall_exists_add]
  intro x
  refine ⟨(U.symm.comp U) x, hU.range_symm_comp_self ▸ mem_range_self _ x,
    x - (U.symm.comp U) x, ?_, add_sub_cancel _ _⟩
  rw [mem_orthogonal_iff]
  rintro _ ⟨z, rfl⟩
  change ⟪U.symm z, x - (U.symm.comp U) x⟫_A = 0
  rw [U.symm.inner_map_left]
  change ⟪z, U (x - (U.symm.comp U) x)⟫_A = 0
  rw [map_sub, ← comp_apply, hU, sub_self, _root_.CStarModule.inner_zero_right]

/-- The final space `range U` of a partial isometry `U` is orthogonally complemented. -/
theorem IsPartialIsometry.isOrthogonallyComplemented_range
    {U : _root_.CStarModule.AdjointableMap A E F}
    (hU : IsPartialIsometry U) :
    IsOrthogonallyComplemented A (range U) := by
  simpa only [symm_symm] using hU.symm.isOrthogonallyComplemented_range_symm

end PartialIsometry

end AdjointableMap

namespace AdjointableEnd

open _root_.CStarModule.AdjointableMap
open AdjointableMap

/-! ### 2. Polar Decomposition, Uniqueness, Adjoint Symmetry, and Existence -/

section PolarDecomposition
variable {A E : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul A E] [CStarModule A E] [CompleteSpace E]

/-- `U : AdjointableEnd A E` is a *polar factor* of `T : AdjointableEnd A E` (`T = U * CFC.abs T`)
if `U` is a partial isometry with `T = U * CFC.abs T`, `ker U = ker T`,
`ker (star U) = ker (star T)`, `range U = (range T).topologicalClosure`, and
`range (star U) = (range (star T)).topologicalClosure`. -/
@[expose] def IsPolarDecomposition (T U : AdjointableEnd A E) : Prop :=
  IsPartialIsometry U ∧ T = U * CFC.abs T ∧
    ker U = ker T ∧ ker (star U) = ker (star T) ∧
    range U = (range T).topologicalClosure ∧
    range (star U) = (range (star T)).topologicalClosure

lemma isPolarDecomposition_def (T U : AdjointableEnd A E) :
    IsPolarDecomposition T U =
      (IsPartialIsometry U ∧ T = U * CFC.abs T ∧
        ker U = ker T ∧ ker (star U) = ker (star T) ∧
        range U = (range T).topologicalClosure ∧
        range (star U) = (range (star T)).topologicalClosure) := rfl

@[grind =] lemma isPolarDecomposition_iff {T U : AdjointableEnd A E} :
    IsPolarDecomposition T U ↔
      IsPartialIsometry U ∧ T = U * CFC.abs T ∧
        ker U = ker T ∧ ker (star U) = ker (star T) ∧
        range U = (range T).topologicalClosure ∧
        range (star U) = (range (star T)).topologicalClosure := Iff.rfl

/-- An adjointable endomorphism `T : AdjointableEnd A E` *admits a polar decomposition* if there
exists `U : AdjointableEnd A E` with `IsPolarDecomposition T U`. -/
@[expose] def HasPolarDecomposition (T : AdjointableEnd A E) : Prop :=
  ∃ U : AdjointableEnd A E, IsPolarDecomposition T U

lemma hasPolarDecomposition_def (T : AdjointableEnd A E) :
    HasPolarDecomposition T = ∃ U : AdjointableEnd A E, IsPolarDecomposition T U := rfl

@[grind =] lemma hasPolarDecomposition_iff {T : AdjointableEnd A E} :
    HasPolarDecomposition T ↔ ∃ U : AdjointableEnd A E, IsPolarDecomposition T U := Iff.rfl

/-- Chosen polar factor of an operator `T` satisfying `HasPolarDecomposition T`. -/
@[expose] noncomputable def polarFactor {T : AdjointableEnd A E} (hT : HasPolarDecomposition T) :
    AdjointableEnd A E :=
  Classical.choose hT

lemma polarFactor_def {T : AdjointableEnd A E} (hT : HasPolarDecomposition T) :
    polarFactor hT = Classical.choose hT := rfl

/-- The chosen `polarFactor hT` satisfies `IsPolarDecomposition T (polarFactor hT)`. -/
theorem polarFactor_spec {T : AdjointableEnd A E} (hT : HasPolarDecomposition T) :
    IsPolarDecomposition T (polarFactor hT) :=
  Classical.choose_spec hT

private lemma star_apply_mem_closure_image_star_mul_self (T : AdjointableEnd A E) (y : E) :
    (star T) y ∈ closure ((star T * T) '' ((range (star T)).topologicalClosure : Set E)) := by
  let P : AdjointableEnd A E := T * star T
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨n, hn⟩ := exists_nat_gt ((‖y‖ ^ 2 / ε ^ 2) ^ 2)
  let c : ℝ := (n : ℝ) + 1
  have hc_pos : 0 < c := by positivity
  let h : ℝ → ℝ := fun t ↦ c / (1 + c * t ^ 2)
  let k : ℝ → ℝ := fun t ↦ 1 / (1 + c * t ^ 2)
  have hh_cont : Continuous h := continuous_const.div (by fun_prop) fun t ↦ by positivity
  have hk_cont : Continuous k := continuous_const.div (by fun_prop) fun t ↦ by positivity
  have hk_eq : k = fun t : ℝ ↦ 1 - t ^ 2 * h t := by
    ext t
    dsimp [h, k]
    have hden : 1 + c * t ^ 2 ≠ 0 := by positivity
    field_simp
    ring
  have hcfc_k : cfc k P = 1 - P ^ 2 * cfc h P := by
    rw [hk_eq, cfc_sub _ _ P continuous_const.continuousOn (by fun_prop),
      cfc_const_one ℝ P, cfc_mul _ _ P (by fun_prop) hh_cont.continuousOn, cfc_pow_id P 2]
  let K : AdjointableEnd A E := cfc k P
  let u : E := (star T) ((P * cfc h P) y)
  have hu_mem : u ∈ ((range (star T)).topologicalClosure : Set E) :=
    (range (star T)).le_topologicalClosure ⟨(P * cfc h P) y, rfl⟩
  refine ⟨(star T * T) u, ⟨u, hu_mem, rfl⟩, ?_⟩
  have hdiff : (star T) y - (star T * T) u = (star T) (K y) := by
    have hmul : (star T * T) u = (star T) ((P ^ 2 * cfc h P) y) := by
      change (star T) (T ((star T) ((P * cfc h P) y))) = (star T) ((P ^ 2 * cfc h P) y)
      congr 1
    rw [hmul, ← map_sub]
    congr 1
    dsimp [K]
    rw [hcfc_k, sub_apply', _root_.CStarModule.AdjointableMap.one_apply,
      _root_.CStarModule.AdjointableMap.mul_apply]
  have hKPK : K * P * K = cfc (fun t : ℝ ↦ k t * t * k t) P := by
    have hPid : K * P * K = cfc k P * cfc (_root_.id : ℝ → ℝ) P * cfc k P := by
      rw [cfc_id ℝ P]
    rw [hPid, ← cfc_mul _ _ P hk_cont.continuousOn continuous_id.continuousOn,
      ← cfc_mul _ _ P (by fun_prop) hk_cont.continuousOn]
    rfl
  have hbound_fn : ∀ t ∈ spectrum ℝ P, ‖k t * t * k t‖ ≤ 1 / (2 * Real.sqrt c) := by
    intro t _
    rw [Real.norm_eq_abs]
    dsimp [k]
    rw [abs_mul, abs_mul]
    have hden_pos : 0 < 1 + c * t ^ 2 := by positivity
    have hden_ge_one : 1 ≤ 1 + c * t ^ 2 := by
      linarith [sq_nonneg t, mul_nonneg hc_pos.le (sq_nonneg t)]
    have hamgm : 2 * Real.sqrt c * |t| ≤ 1 + c * t ^ 2 := by
      have hsq_nonneg : 0 ≤ (1 - Real.sqrt c * |t|) ^ 2 := sq_nonneg _
      have hsc : (Real.sqrt c * |t|) ^ 2 = c * t ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hc_pos.le, sq_abs]
      linarith
    have hprod : 2 * Real.sqrt c * |t| ≤ (1 + c * t ^ 2) * (1 + c * t ^ 2) := by
      calc 2 * Real.sqrt c * |t|
          = (2 * Real.sqrt c * |t|) * 1 := (mul_one _).symm
        _ ≤ (1 + c * t ^ 2) * (1 + c * t ^ 2) :=
            mul_le_mul hamgm hden_ge_one (by positivity) (by positivity)
    have hlhs : 1 / (1 + c * t ^ 2) * |t| * (1 / (1 + c * t ^ 2)) =
        |t| / ((1 + c * t ^ 2) * (1 + c * t ^ 2)) := by field_simp
    rw [abs_of_pos (one_div_pos.mpr hden_pos), hlhs,
      div_le_div_iff₀ (mul_pos hden_pos hden_pos) (by positivity)]
    linarith [mul_comm (2 * Real.sqrt c) |t|]
  have hnorm_KPK : ‖K * P * K‖ ≤ 1 / (2 * Real.sqrt c) := by
    rw [hKPK]
    exact norm_cfc_le (by positivity) hbound_fn
  have hsq_le : ‖(star T) (K y)‖ ^ 2 ≤ 1 / (2 * Real.sqrt c) * ‖y‖ ^ 2 := by
    calc ‖(star T) (K y)‖ ^ 2
        = ‖⟪(star T) (K y), (star T) (K y)⟫_A‖ := norm_sq_eq A
      _ = ‖⟪y, (K * P * K) y⟫_A‖ := by
          have hK_sa : star K = K := cfc_predicate (R := ℝ) k P
          have h1 : ⟪(star T) (K y), (star T) (K y)⟫_A = ⟪K y, P (K y)⟫_A := by
            rw [(star T).inner_map_left]
            rfl
          have h2 : ⟪K y, P (K y)⟫_A = ⟪y, (K * P * K) y⟫_A := by
            rw [K.inner_map_left, ← star_apply, hK_sa]
            simp only [_root_.CStarModule.AdjointableMap.mul_apply]
          rw [h1, h2]
      _ ≤ ‖y‖ * ‖(K * P * K) y‖ := norm_inner_le E
      _ ≤ ‖y‖ * (‖K * P * K‖ * ‖y‖) := by gcongr; exact (K * P * K).le_opNorm y
      _ = ‖K * P * K‖ * ‖y‖ ^ 2 := by ring
      _ ≤ 1 / (2 * Real.sqrt c) * ‖y‖ ^ 2 := by gcongr
  rw [dist_eq_norm, hdiff]
  by_cases hy : y = 0
  · simp [hy, hε]
  · have hlt : 1 / (2 * Real.sqrt c) * ‖y‖ ^ 2 < ε ^ 2 := by
      have hc_gt : ((‖y‖ ^ 2 / ε ^ 2) ^ 2) < c := by dsimp [c]; linarith
      have hsqrt_gt : ‖y‖ ^ 2 / ε ^ 2 < Real.sqrt c := by
        rw [← Real.sqrt_sq (by positivity : 0 ≤ ‖y‖ ^ 2 / ε ^ 2)]
        exact Real.sqrt_lt_sqrt (by positivity) hc_gt
      have h2sqrt : ‖y‖ ^ 2 / ε ^ 2 < 2 * Real.sqrt c := by linarith [Real.sqrt_nonneg c]
      rw [div_lt_iff₀ (by positivity)] at h2sqrt
      rw [one_div_mul_eq_div, div_lt_iff₀ (by positivity)]
      linarith
    exact lt_of_pow_lt_pow_left₀ 2 hε.le (hsq_le.trans_lt hlt)

private theorem topologicalClosure_range_abs_eq (T : AdjointableEnd A E) :
    (range (CFC.abs T)).topologicalClosure = (range (star T)).topologicalClosure := by
  have hTT_le_abs : range (star T * T) ≤ range (CFC.abs T) := by
    rintro _ ⟨x, rfl⟩
    refine ⟨(CFC.abs T) x, ?_⟩
    change (CFC.abs T * CFC.abs T) x = (star T * T) x
    rw [CFC.abs_mul_abs]
  have hTT_le_star : range (star T * T) ≤ range (star T) := range_comp_le (star T) T
  have habs_le_TT : range (CFC.abs T) ≤ (range (star T * T)).topologicalClosure := by
    rintro _ ⟨x, rfl⟩
    have hmem := star_apply_mem_closure_image_star_mul_self (CFC.abs T) x
    rw [(CFC.abs_nonneg T).star_eq, CFC.abs_mul_abs] at hmem
    have himg_sub : (star T * T) '' ((range (CFC.abs T)).topologicalClosure : Set E) ⊆
        ((range (star T * T)).topologicalClosure : Set E) := by
      rintro _ ⟨u, -, rfl⟩
      exact (range (star T * T)).le_topologicalClosure ⟨u, rfl⟩
    exact (range (star T * T)).isClosed_topologicalClosure.closure_subset_iff.mpr himg_sub hmem
  have hstar_le_TT : range (star T) ≤ (range (star T * T)).topologicalClosure := by
    rintro _ ⟨y, rfl⟩
    have hmem := star_apply_mem_closure_image_star_mul_self T y
    have himg_sub : (star T * T) '' ((range (star T)).topologicalClosure : Set E) ⊆
        ((range (star T * T)).topologicalClosure : Set E) := by
      rintro _ ⟨u, -, rfl⟩
      exact (range (star T * T)).le_topologicalClosure ⟨u, rfl⟩
    exact (range (star T * T)).isClosed_topologicalClosure.closure_subset_iff.mpr himg_sub hmem
  have h1' : (range (CFC.abs T)).topologicalClosure = (range (star T * T)).topologicalClosure :=
    le_antisymm ((range (CFC.abs T)).topologicalClosure_minimal habs_le_TT
      (range (star T * T)).isClosed_topologicalClosure)
      (Submodule.topologicalClosure_mono hTT_le_abs)
  have h2' : (range (star T)).topologicalClosure = (range (star T * T)).topologicalClosure :=
    le_antisymm ((range (star T)).topologicalClosure_minimal hstar_le_TT
      (range (star T * T)).isClosed_topologicalClosure)
      (Submodule.topologicalClosure_mono hTT_le_star)
  exact h1'.trans h2'.symm

/-- Wegge-Olsen's sufficiency criterion: if `T = U * CFC.abs T` with
`range U ≤ (range T).topologicalClosure` and
`range (star U) ≤ (range (CFC.abs T)).topologicalClosure`,
then `IsPolarDecomposition T U`. -/
theorem isPolarDecomposition_of_range_le {T U : AdjointableEnd A E}
    (hfac : T = U * CFC.abs T)
    (hrange : range U ≤ (range T).topologicalClosure)
    (hstar_range : range (star U) ≤ (range (CFC.abs T)).topologicalClosure) :
    IsPolarDecomposition T U := by
  set M₁ : Submodule ℂ E := (range (CFC.abs T)).topologicalClosure
  have hinner_abs : ∀ x y : E,
      ⟪(star U * U) ((CFC.abs T) x), (CFC.abs T) y⟫_A =
        ⟪(CFC.abs T) x, (CFC.abs T) y⟫_A := by
    intro x y
    rw [_root_.CStarModule.AdjointableMap.mul_apply, (star U).inner_map_left]
    change ⟪U ((CFC.abs T) x), U ((CFC.abs T) y)⟫_A = ⟪(CFC.abs T) x, (CFC.abs T) y⟫_A
    rw [← _root_.CStarModule.AdjointableMap.mul_apply,
      ← _root_.CStarModule.AdjointableMap.mul_apply, ← hfac, inner_abs_apply]
  have horth_dense : ∀ u ∈ M₁, ∀ v ∈ M₁,
      ⟪(star U * U) u - u, v⟫_A = 0 := by
    have hcont : ∀ v ∈ M₁, IsClosed {u : E | ⟪(star U * U) u - u, v⟫_A = 0} := fun v _ ↦
      isClosed_eq (by fun_prop) continuous_const
    have hstep1 : ∀ y : E, ∀ u ∈ (range (CFC.abs T)).topologicalClosure,
        ⟪(star U * U) u - u, (CFC.abs T) y⟫_A = 0 := by
      intro y u hu
      have hsub : (range (CFC.abs T) : Set E) ⊆
          {z : E | ⟪(star U * U) z - z, (CFC.abs T) y⟫_A = 0} := by
        rintro _ ⟨x, rfl⟩
        change ⟪(star U * U) ((CFC.abs T) x) - (CFC.abs T) x, (CFC.abs T) y⟫_A = 0
        rw [_root_.CStarModule.inner_sub_left, hinner_abs x y, sub_self]
      exact (hcont _ ((range (CFC.abs T)).le_topologicalClosure ⟨y, rfl⟩)).closure_subset_iff.mpr
        hsub hu
    intro u hu v hv
    have hcont2 : IsClosed {z : E | ⟪(star U * U) u - u, z⟫_A = 0} :=
      isClosed_eq (by fun_prop) continuous_const
    have hsub2 : (range (CFC.abs T) : Set E) ⊆
        {z : E | ⟪(star U * U) u - u, z⟫_A = 0} := by
      rintro _ ⟨y, rfl⟩
      exact hstep1 y u hu
    exact hcont2.closure_subset_iff.mpr hsub2 hv
  have hP_on_M₁ : ∀ u ∈ M₁, (star U * U) u = u := by
    intro u hu
    have hw_mem : (star U * U) u - u ∈ M₁ :=
      M₁.sub_mem (hstar_range ⟨U u, rfl⟩) hu
    exact sub_eq_zero.mp (inner_self (A := A).mp (horth_dense u hu _ hw_mem))
  have hP_idem : (U.symm.comp U).comp (U.symm.comp U) = U.symm.comp U := by
    ext x
    change (star U * U) ((star U * U) x) = (star U * U) x
    exact hP_on_M₁ ((star U * U) x) (hstar_range ⟨U x, rfl⟩)
  have hU_pi : IsPartialIsometry U := IsPartialIsometry.of_symm_comp_self_idem hP_idem
  have hM₁_le : M₁ ≤ range (star U) := by
    intro u hu
    rw [← hP_on_M₁ u hu]
    exact ⟨U u, rfl⟩
  have hstar_eq_M₁ : range (star U) = M₁ := le_antisymm hstar_range hM₁_le
  have hstar_eq : range (star U) = (range (star T)).topologicalClosure :=
    hstar_eq_M₁.trans (topologicalClosure_range_abs_eq T)
  have hT_le_U : range T ≤ range U := by
    rw [hfac]
    exact range_comp_le U (CFC.abs T)
  have hU_closed : IsClosed (range U : Set E) :=
    hU_pi.isOrthogonallyComplemented_range.isClosed
  have hrange_eq : range U = (range T).topologicalClosure :=
    le_antisymm hrange ((range T).topologicalClosure_minimal hT_le_U hU_closed)
  have hker_eq : ker U = ker T := by
    rw [ker_eq_orthogonal_range_star U, hstar_eq, orthogonal_topologicalClosure,
      ← ker_eq_orthogonal_range_star T]
  have hstar_ker_eq : ker (star U) = ker (star T) := by
    rw [ker_star_eq_orthogonal_range U, hrange_eq, orthogonal_topologicalClosure,
      ← ker_star_eq_orthogonal_range T]
  exact ⟨hU_pi, hfac, hker_eq, hstar_ker_eq, hrange_eq, hstar_eq⟩

/-- **Uniqueness of polar decomposition**: if `T = U₁ * CFC.abs T` and `T = U₂ * CFC.abs T` are
polar decompositions of `T`, then `U₁ = U₂`. -/
theorem IsPolarDecomposition.unique {T U₁ U₂ : AdjointableEnd A E}
    (h₁ : IsPolarDecomposition T U₁) (h₂ : IsPolarDecomposition T U₂) :
    U₁ = U₂ := by
  obtain ⟨hpi₁, hfac₁, hker₁, _, _, hstar₁⟩ := h₁
  obtain ⟨_, hfac₂, hker₂, _, _, _⟩ := h₂
  have heq_on_M : ∀ u ∈ (range (star T)).topologicalClosure, U₁ u = U₂ u := by
    rw [← topologicalClosure_range_abs_eq]
    have hcl : IsClosed {u : E | U₁ u = U₂ u} := isClosed_eq (by fun_prop) (by fun_prop)
    have hsub : (range (CFC.abs T) : Set E) ⊆ {u : E | U₁ u = U₂ u} := by
      rintro _ ⟨x, rfl⟩
      have h1x := DFunLike.congr_fun hfac₁ x
      have h2x := DFunLike.congr_fun hfac₂ x
      simpa [_root_.CStarModule.AdjointableMap.mul_apply] using h1x.symm.trans h2x
    exact hcl.closure_subset_iff.mpr hsub
  ext x
  have hcomp : IsOrthogonallyComplemented A (range (star T)).topologicalClosure := by
    rw [← hstar₁]
    exact hpi₁.isOrthogonallyComplemented_range_symm
  obtain ⟨m, hm, n, hn, rfl⟩ := isOrthogonallyComplemented_iff_forall_exists_add.mp hcomp x
  have hn_ker : n ∈ ker T := by
    rwa [ker_eq_orthogonal_range_star T, ← orthogonal_topologicalClosure]
  have hn1 : U₁ n = 0 := by rwa [← AdjointableMap.mem_ker, hker₁]
  have hn2 : U₂ n = 0 := by rwa [← AdjointableMap.mem_ker, hker₂]
  rw [map_add, map_add, heq_on_M m hm, hn1, hn2, add_zero]

/-- In a polar decomposition `T = U * CFC.abs T`, `star U * U * CFC.abs T = CFC.abs T`. -/
theorem IsPolarDecomposition.star_mul_self_mul_abs {T U : AdjointableEnd A E}
    (h : IsPolarDecomposition T U) :
    star U * U * CFC.abs T = CFC.abs T := by
  ext x
  rw [_root_.CStarModule.AdjointableMap.mul_apply]
  refine h.1.symm_comp_apply_of_mem_range_symm ?_
  change (CFC.abs T) x ∈ range (star U)
  rw [h.2.2.2.2.2, ← topologicalClosure_range_abs_eq]
  exact (range (CFC.abs T)).le_topologicalClosure ⟨x, rfl⟩

/-- In a polar decomposition `T = U * CFC.abs T`, `CFC.abs T * (star U * U) = CFC.abs T`. -/
theorem IsPolarDecomposition.abs_mul_star_mul_self {T U : AdjointableEnd A E}
    (h : IsPolarDecomposition T U) :
    CFC.abs T * (star U * U) = CFC.abs T := by
  have h1 := congrArg star h.star_mul_self_mul_abs
  simpa only [star_mul, star_star, (CFC.abs_nonneg T).star_eq, mul_assoc] using h1

/-- In a polar decomposition `T = U * CFC.abs T`, `star U * T = CFC.abs T`. -/
theorem IsPolarDecomposition.star_mul_eq_abs {T U : AdjointableEnd A E}
    (h : IsPolarDecomposition T U) :
    star U * T = CFC.abs T := by
  conv_lhs => rw [h.2.1]
  rw [← mul_assoc, h.star_mul_self_mul_abs]

/-- In a polar decomposition `T = U * CFC.abs T`, `U * CFC.abs T * star U = CFC.abs (star T)`. -/
theorem IsPolarDecomposition.mul_abs_mul_star {T U : AdjointableEnd A E}
    (h : IsPolarDecomposition T U) :
    U * CFC.abs T * star U = CFC.abs (star T) := by
  let R : AdjointableEnd A E := U * CFC.abs T * star U
  have hR_nonneg : 0 ≤ R := by
    rw [nonneg_iff_forall_inner_nonneg]
    intro y
    change 0 ≤ ⟪U ((CFC.abs T) ((star U) y)), y⟫_A
    rw [U.inner_map_left, ← star_apply]
    exact nonneg_iff_forall_inner_nonneg.mp (CFC.abs_nonneg T) ((star U) y)
  have hR_sq : R * R = star (star T) * star T := by
    have hT_star : star T = CFC.abs T * star U := by
      have hs := congrArg star h.2.1
      simpa only [star_mul, (CFC.abs_nonneg T).star_eq] using hs
    calc R * R
        = U * (CFC.abs T * (star U * U)) * CFC.abs T * star U := by
            simp only [R, mul_assoc]
      _ = (U * CFC.abs T) * (CFC.abs T * star U) := by
            rw [h.abs_mul_star_mul_self]; simp only [mul_assoc]
      _ = star (star T) * star T := by
            rw [← h.2.1, ← hT_star, star_star]
  have habs_sq : CFC.abs (star T) * CFC.abs (star T) = R * R := by
    rw [CFC.abs_mul_abs, hR_sq]
  exact ((CFC.sq_eq_sq_iff _ _ (CFC.abs_nonneg (star T)) hR_nonneg).mp habs_sq).symm

/-- **Adjoint symmetry of polar decomposition**: if `T = U * CFC.abs T` is a polar decomposition
of `T`, then `star T = star U * CFC.abs (star T)` is a polar decomposition of `star T`. -/
theorem IsPolarDecomposition.adjoint {T U : AdjointableEnd A E}
    (h : IsPolarDecomposition T U) :
    IsPolarDecomposition (star T) (star U) := by
  refine ⟨h.1.symm, ?_, h.2.2.2.1, ?_, h.2.2.2.2.2, ?_⟩
  · have hs : star T = CFC.abs T * star U := by
      have h' := congrArg Star.star h.2.1
      simpa only [star_mul, (CFC.abs_nonneg T).star_eq] using h'
    calc star T
        = CFC.abs T * star U := hs
      _ = (star U * U * CFC.abs T) * star U := by rw [h.star_mul_self_mul_abs]
      _ = star U * (U * CFC.abs T * star U) := by simp only [mul_assoc]
      _ = star U * CFC.abs (star T) := by rw [h.mul_abs_mul_star]
  · simpa only [star_star] using h.2.2.1
  · simpa only [star_star] using h.2.2.2.2.1

/-- In a polar decomposition `T = U * CFC.abs T`, `star U * CFC.abs (star T) * U = CFC.abs T`. -/
theorem IsPolarDecomposition.star_mul_abs_star_mul {T U : AdjointableEnd A E}
    (h : IsPolarDecomposition T U) :
    star U * CFC.abs (star T) * U = CFC.abs T := by
  simpa only [star_star] using h.adjoint.mul_abs_mul_star

/-- In a polar decomposition `T = U * CFC.abs T`, `U * CFC.abs T = CFC.abs (star T) * U`. -/
theorem IsPolarDecomposition.mul_abs_eq_abs_star_mul {T U : AdjointableEnd A E}
    (h : IsPolarDecomposition T U) :
    U * CFC.abs T = CFC.abs (star T) * U := by
  calc U * CFC.abs T
      = U * (CFC.abs T * (star U * U)) := by rw [h.abs_mul_star_mul_self]
    _ = (U * CFC.abs T * star U) * U := by simp only [mul_assoc]
    _ = CFC.abs (star T) * U := by rw [h.mul_abs_mul_star]

/-- **Wegge-Olsen's polar decomposition criterion**: `T : AdjointableEnd A E` admits a polar
decomposition if and only if both `(range (CFC.abs T)).topologicalClosure` and
`(range T).topologicalClosure` are orthogonally complemented. -/
theorem hasPolarDecomposition_iff_isOrthogonallyComplemented (T : AdjointableEnd A E) :
    HasPolarDecomposition T ↔
      IsOrthogonallyComplemented A (range (CFC.abs T)).topologicalClosure ∧
        IsOrthogonallyComplemented A (range T).topologicalClosure := by
  refine ⟨fun ⟨U, hU⟩ ↦ ?_, fun ⟨hM₁, hM₂⟩ ↦ ?_⟩
  · exact ⟨(topologicalClosure_range_abs_eq T).trans hU.2.2.2.2.2.symm ▸
        hU.1.isOrthogonallyComplemented_range_symm,
      hU.2.2.2.2.1 ▸ hU.1.isOrthogonallyComplemented_range⟩
  · set M₁ : Submodule ℂ E := (range (CFC.abs T)).topologicalClosure
    set M₂ : Submodule ℂ E := (range T).topologicalClosure
    have hM₁_closed : IsClosed (M₁ : Set E) := (range (CFC.abs T)).isClosed_topologicalClosure
    have hM₂_closed : IsClosed (M₂ : Set E) := (range T).isClosed_topologicalClosure
    have : CompleteSpace M₁ := hM₁_closed.completeSpace_coe
    have : CompleteSpace M₂ := hM₂_closed.completeSpace_coe
    have hM₁_inj : Function.Injective M₁.subtype := Subtype.val_injective
    have hM₂_inj : Function.Injective M₂.subtype := Subtype.val_injective
    have hM₁_compl : IsCompl (LinearMap.range M₁.subtype) (orthogonal A (M₁ : Set E)) := by
      simpa only [Submodule.range_subtype] using hM₁.isCompl
    have hM₂_compl : IsCompl (LinearMap.range M₂.subtype) (orthogonal A (M₂ : Set E)) := by
      simpa only [Submodule.range_subtype] using hM₂.isCompl
    let p₁Lin : E →ₗ[ℂ] M₁ :=
      LinearMap.linearProjOfIsCompl (orthogonal A (M₁ : Set E)) M₁.subtype hM₁_inj hM₁_compl
    let p₂Lin : E →ₗ[ℂ] M₂ :=
      LinearMap.linearProjOfIsCompl (orthogonal A (M₂ : Set E)) M₂.subtype hM₂_inj hM₂_compl
    have hp₁_decomp : ∀ x : E, x - (p₁Lin x : E) ∈ orthogonal A (M₁ : Set E) := by
      intro x
      obtain ⟨m, hm, n, hn, hmn⟩ := isOrthogonallyComplemented_iff_forall_exists_add.mp hM₁ x
      have hm_eq : p₁Lin (M₁.subtype ⟨m, hm⟩) = ⟨m, hm⟩ :=
        LinearMap.linearProjOfIsCompl_apply_left (orthogonal A (M₁ : Set E)) M₁.subtype
          hM₁_inj hM₁_compl ⟨m, hm⟩
      have hn_eq : p₁Lin n = 0 :=
        LinearMap.linearProjOfIsCompl_apply_right' (orthogonal A (M₁ : Set E)) M₁.subtype
          hM₁_inj hM₁_compl n hn
      have hp : p₁Lin x = ⟨m, hm⟩ := by
        rw [← hmn, map_add, show p₁Lin m = p₁Lin (M₁.subtype ⟨m, hm⟩) from rfl, hm_eq, hn_eq,
          add_zero]
      rw [hp, ← hmn, add_sub_cancel_left]
      exact hn
    have hp₂_decomp : ∀ y : E, y - (p₂Lin y : E) ∈ orthogonal A (M₂ : Set E) := by
      intro y
      obtain ⟨m, hm, n, hn, hmn⟩ := isOrthogonallyComplemented_iff_forall_exists_add.mp hM₂ y
      have hm_eq : p₂Lin (M₂.subtype ⟨m, hm⟩) = ⟨m, hm⟩ :=
        LinearMap.linearProjOfIsCompl_apply_left (orthogonal A (M₂ : Set E)) M₂.subtype
          hM₂_inj hM₂_compl ⟨m, hm⟩
      have hn_eq : p₂Lin n = 0 :=
        LinearMap.linearProjOfIsCompl_apply_right' (orthogonal A (M₂ : Set E)) M₂.subtype
          hM₂_inj hM₂_compl n hn
      have hp : p₂Lin y = ⟨m, hm⟩ := by
        rw [← hmn, map_add, show p₂Lin m = p₂Lin (M₂.subtype ⟨m, hm⟩) from rfl, hm_eq, hn_eq,
          add_zero]
      rw [hp, ← hmn, add_sub_cancel_left]
      exact hn
    have hp₁_norm : ∀ x : E, ‖p₁Lin x‖ ≤ ‖x‖ := by
      intro x
      have horth : ⟪(p₁Lin x : E), x - (p₁Lin x : E)⟫_A = 0 :=
        (mem_orthogonal_iff.mp (hp₁_decomp x)) _ (p₁Lin x).2
      have hle := norm_le_norm_add_of_mem_orthogonal horth
      rwa [add_sub_cancel] at hle
    have hp₂_norm : ∀ y : E, ‖p₂Lin y‖ ≤ ‖y‖ := by
      intro y
      have horth : ⟪(p₂Lin y : E), y - (p₂Lin y : E)⟫_A = 0 :=
        (mem_orthogonal_iff.mp (hp₂_decomp y)) _ (p₂Lin y).2
      have hle := norm_le_norm_add_of_mem_orthogonal horth
      rwa [add_sub_cancel] at hle
    let P₁ : E →L[ℂ] M₁ := p₁Lin.mkContinuous 1 fun x ↦ by simpa using hp₁_norm x
    let P₂ : E →L[ℂ] M₂ := p₂Lin.mkContinuous 1 fun y ↦ by simpa using hp₂_norm y
    let R₁ : Submodule ℂ E := range (CFC.abs T)
    let R₂ : Submodule ℂ E := range T
    let e₁ : R₁ →L[ℂ] M₁ :=
      (Submodule.inclusion R₁.le_topologicalClosure).mkContinuous 1 fun u ↦ by simp
    let e₂ : R₂ →L[ℂ] M₂ :=
      (Submodule.inclusion R₂.le_topologicalClosure).mkContinuous 1 fun v ↦ by simp
    have he₁_dense : DenseRange e₁ := by
      rw [denseRange_iff_closure_range]
      ext ⟨u, hu⟩
      simp only [Set.mem_univ, iff_true]
      have hsub : (Subtype.val '' Set.range e₁) = (R₁ : Set E) := by
        ext z
        refine ⟨?_, fun hz ↦ ⟨⟨z, R₁.le_topologicalClosure hz⟩, ⟨⟨z, hz⟩, rfl⟩, rfl⟩⟩
        rintro ⟨_, ⟨w, rfl⟩, rfl⟩
        exact w.2
      have hmem : ((⟨u, hu⟩ : M₁) : E) ∈ closure (Subtype.val '' Set.range e₁) := by
        rw [hsub, ← Submodule.topologicalClosure_coe]
        exact hu
      rw [Topology.IsInducing.subtypeVal.closure_eq_preimage_closure_image]
      exact hmem
    have he₂_dense : DenseRange e₂ := by
      rw [denseRange_iff_closure_range]
      ext ⟨v, hv⟩
      simp only [Set.mem_univ, iff_true]
      have hsub : (Subtype.val '' Set.range e₂) = (R₂ : Set E) := by
        ext z
        refine ⟨?_, fun hz ↦ ⟨⟨z, R₂.le_topologicalClosure hz⟩, ⟨⟨z, hz⟩, rfl⟩, rfl⟩⟩
        rintro ⟨_, ⟨w, rfl⟩, rfl⟩
        exact w.2
      have hmem : ((⟨v, hv⟩ : M₂) : E) ∈ closure (Subtype.val '' Set.range e₂) := by
        rw [hsub, ← Submodule.topologicalClosure_coe]
        exact hv
      rw [Topology.IsInducing.subtypeVal.closure_eq_preimage_closure_image]
      exact hmem
    have he₁_ind : IsUniformInducing e₁ :=
      (Isometry.of_dist_eq (f := e₁) fun _ _ ↦ rfl).isUniformInducing
    have he₂_ind : IsUniformInducing e₂ :=
      (Isometry.of_dist_eq (f := e₂) fun _ _ ↦ rfl).isUniformInducing
    have hu_mem : ∀ u : R₁, ∃ x : E, (CFC.abs T) x = (u : E) := fun u ↦ u.2
    have hv_mem : ∀ v : R₂, ∃ x : E, T x = (v : E) := fun v ↦ v.2
    let u₀Lin : R₁ →ₗ[ℂ] M₂ :=
      { toFun := fun u ↦
          ⟨T (Classical.choose (hu_mem u)), (range T).le_topologicalClosure (mem_range_self T _)⟩
        map_add' := fun u₁ u₂ ↦ by
          apply Subtype.ext
          have hdiff : (CFC.abs T)
              (Classical.choose (hu_mem (u₁ + u₂)) -
                (Classical.choose (hu_mem u₁) + Classical.choose (hu_mem u₂))) = 0 := by
            rw [map_sub, map_add, Classical.choose_spec (hu_mem (u₁ + u₂)),
              Classical.choose_spec (hu_mem u₁), Classical.choose_spec (hu_mem u₂),
              Submodule.coe_add, sub_self]
          have hTdiff : T
              (Classical.choose (hu_mem (u₁ + u₂)) -
                (Classical.choose (hu_mem u₁) + Classical.choose (hu_mem u₂))) = 0 :=
            (abs_apply_eq_zero_iff T _).mp hdiff
          rw [map_sub, map_add] at hTdiff
          exact sub_eq_zero.mp hTdiff
        map_smul' := fun c u ↦ by
          apply Subtype.ext
          have hdiff : (CFC.abs T)
              (Classical.choose (hu_mem (c • u)) - c • Classical.choose (hu_mem u)) = 0 := by
            rw [map_sub, map_smul, Classical.choose_spec (hu_mem (c • u)),
              Classical.choose_spec (hu_mem u), Submodule.coe_smul, sub_self]
          have hTdiff : T
              (Classical.choose (hu_mem (c • u)) - c • Classical.choose (hu_mem u)) = 0 :=
            (abs_apply_eq_zero_iff T _).mp hdiff
          rw [map_sub, map_smul] at hTdiff
          exact sub_eq_zero.mp hTdiff }
    have hu₀_norm : ∀ u : R₁, ‖u₀Lin u‖ = ‖u‖ := by
      intro u
      change ‖T (Classical.choose (hu_mem u))‖ = ‖(u : E)‖
      rw [← norm_abs_apply, Classical.choose_spec (hu_mem u)]
    let u₀ : R₁ →L[ℂ] M₂ := u₀Lin.mkContinuous 1 fun u ↦ by rw [hu₀_norm]; simp
    let v₀Lin : R₂ →ₗ[ℂ] M₁ :=
      { toFun := fun v ↦
          ⟨(CFC.abs T) (Classical.choose (hv_mem v)),
            (range (CFC.abs T)).le_topologicalClosure (mem_range_self (CFC.abs T) _)⟩
        map_add' := fun v₁ v₂ ↦ by
          apply Subtype.ext
          have hdiff : T
              (Classical.choose (hv_mem (v₁ + v₂)) -
                (Classical.choose (hv_mem v₁) + Classical.choose (hv_mem v₂))) = 0 := by
            rw [map_sub, map_add, Classical.choose_spec (hv_mem (v₁ + v₂)),
              Classical.choose_spec (hv_mem v₁), Classical.choose_spec (hv_mem v₂),
              Submodule.coe_add, sub_self]
          have habsdiff : (CFC.abs T)
              (Classical.choose (hv_mem (v₁ + v₂)) -
                (Classical.choose (hv_mem v₁) + Classical.choose (hv_mem v₂))) = 0 :=
            (abs_apply_eq_zero_iff T _).mpr hdiff
          rw [map_sub, map_add] at habsdiff
          exact sub_eq_zero.mp habsdiff
        map_smul' := fun c v ↦ by
          apply Subtype.ext
          have hdiff : T
              (Classical.choose (hv_mem (c • v)) - c • Classical.choose (hv_mem v)) = 0 := by
            rw [map_sub, map_smul, Classical.choose_spec (hv_mem (c • v)),
              Classical.choose_spec (hv_mem v), Submodule.coe_smul, sub_self]
          have habsdiff : (CFC.abs T)
              (Classical.choose (hv_mem (c • v)) - c • Classical.choose (hv_mem v)) = 0 :=
            (abs_apply_eq_zero_iff T _).mpr hdiff
          rw [map_sub, map_smul] at habsdiff
          exact sub_eq_zero.mp habsdiff }
    have hv₀_norm : ∀ v : R₂, ‖v₀Lin v‖ = ‖v‖ := by
      intro v
      change ‖(CFC.abs T) (Classical.choose (hv_mem v))‖ = ‖(v : E)‖
      rw [norm_abs_apply, Classical.choose_spec (hv_mem v)]
    let v₀ : R₂ →L[ℂ] M₁ := v₀Lin.mkContinuous 1 fun v ↦ by rw [hv₀_norm]; simp
    let U₁ : M₁ →L[ℂ] M₂ := u₀.extend e₁
    let V₁ : M₂ →L[ℂ] M₁ := v₀.extend e₂
    have hU₁_abs :
        ∀ x : E, (U₁ (e₁ ⟨(CFC.abs T) x, mem_range_self (CFC.abs T) x⟩) : E) = T x := by
      intro x
      dsimp [U₁]
      rw [u₀.extend_eq he₁_dense he₁_ind]
      have hdiff : (CFC.abs T)
          (Classical.choose (hu_mem ⟨(CFC.abs T) x, mem_range_self (CFC.abs T) x⟩) - x) = 0 := by
        rw [map_sub,
          Classical.choose_spec (hu_mem ⟨(CFC.abs T) x, mem_range_self (CFC.abs T) x⟩), sub_self]
      have hTdiff :=
        (abs_apply_eq_zero_iff T
          (Classical.choose (hu_mem ⟨(CFC.abs T) x, mem_range_self (CFC.abs T) x⟩) - x)).mp hdiff
      rw [map_sub] at hTdiff
      exact sub_eq_zero.mp hTdiff
    have hV₁_T : ∀ x : E, (V₁ (e₂ ⟨T x, mem_range_self T x⟩) : E) = (CFC.abs T) x := by
      intro x
      dsimp [V₁]
      rw [v₀.extend_eq he₂_dense he₂_ind]
      have hdiff : T (Classical.choose (hv_mem ⟨T x, mem_range_self T x⟩) - x) = 0 := by
        rw [map_sub, Classical.choose_spec (hv_mem ⟨T x, mem_range_self T x⟩), sub_self]
      have habsdiff :=
        (abs_apply_eq_zero_iff T (Classical.choose (hv_mem ⟨T x, mem_range_self T x⟩) - x)).mpr
          hdiff
      rw [map_sub] at habsdiff
      exact sub_eq_zero.mp habsdiff
    have hadj_M : ∀ (u : M₁) (v : M₂), ⟪(U₁ u : E), (v : E)⟫_A = ⟪(u : E), (V₁ v : E)⟫_A := by
      have hstep1 : ∀ (x : E) (v : M₂),
          ⟪(U₁ (e₁ ⟨(CFC.abs T) x, mem_range_self (CFC.abs T) x⟩) : E), (v : E)⟫_A =
            ⟪(CFC.abs T) x, (V₁ v : E)⟫_A := by
        intro x v
        have hcl : IsClosed {w : M₂ |
            ⟪(U₁ (e₁ ⟨(CFC.abs T) x, mem_range_self (CFC.abs T) x⟩) : E), (w : E)⟫_A =
              ⟪(CFC.abs T) x, (V₁ w : E)⟫_A} :=
          isClosed_eq
            (_root_.CStarModule.continuous_inner.comp
              (continuous_const.prodMk continuous_subtype_val))
            (_root_.CStarModule.continuous_inner.comp
              (continuous_const.prodMk (continuous_subtype_val.comp V₁.continuous)))
        have hsub : Set.range e₂ ⊆ {w : M₂ |
            ⟪(U₁ (e₁ ⟨(CFC.abs T) x, mem_range_self (CFC.abs T) x⟩) : E), (w : E)⟫_A =
              ⟪(CFC.abs T) x, (V₁ w : E)⟫_A} := by
          rintro _ ⟨a, rfl⟩
          rcases a with ⟨_, y, rfl⟩
          change ⟪(U₁ (e₁ ⟨(CFC.abs T) x, mem_range_self (CFC.abs T) x⟩) : E), T y⟫_A =
            ⟪(CFC.abs T) x, (V₁ (e₂ ⟨T y, mem_range_self T y⟩) : E)⟫_A
          rw [hU₁_abs x, hV₁_T y, inner_abs_apply]
        exact hcl.closure_subset_iff.mpr hsub (he₂_dense v)
      intro u v
      have hcl : IsClosed {w : M₁ | ⟪(U₁ w : E), (v : E)⟫_A = ⟪(w : E), (V₁ v : E)⟫_A} :=
        isClosed_eq
          (_root_.CStarModule.continuous_inner.comp
            ((continuous_subtype_val.comp U₁.continuous).prodMk continuous_const))
          (_root_.CStarModule.continuous_inner.comp
            (continuous_subtype_val.prodMk continuous_const))
      have hsub : Set.range e₁ ⊆
          {w : M₁ | ⟪(U₁ w : E), (v : E)⟫_A = ⟪(w : E), (V₁ v : E)⟫_A} := by
        rintro _ ⟨a, rfl⟩
        rcases a with ⟨_, x, rfl⟩
        exact hstep1 x v
      exact hcl.closure_subset_iff.mpr hsub (he₁_dense u)
    have hadj_pair : IsAdjointPair A (fun x : E ↦ (U₁ (P₁ x) : E))
        (fun y : E ↦ (V₁ (P₂ y) : E)) := by
      intro x y
      have hy_split : y = (P₂ y : E) + (y - (P₂ y : E)) := (add_sub_cancel _ _).symm
      have hx_split : x = (P₁ x : E) + (x - (P₁ x : E)) := (add_sub_cancel _ _).symm
      have h1 : ⟪(U₁ (P₁ x) : E), y - (P₂ y : E)⟫_A = 0 :=
        (mem_orthogonal_iff.mp (hp₂_decomp y)) _ (U₁ (P₁ x)).2
      have h2 : ⟪x - (P₁ x : E), (V₁ (P₂ y) : E)⟫_A = 0 :=
        (mem_orthogonal_iff'.mp (hp₁_decomp x)) _ (V₁ (P₂ y)).2
      calc ⟪(U₁ (P₁ x) : E), y⟫_A
          = ⟪(U₁ (P₁ x) : E), (P₂ y : E)⟫_A + ⟪(U₁ (P₁ x) : E), y - (P₂ y : E)⟫_A := by
              conv_lhs => rw [hy_split]
              rw [_root_.CStarModule.inner_add_right]
        _ = ⟪(P₁ x : E), (V₁ (P₂ y) : E)⟫_A := by rw [h1, add_zero, hadj_M]
        _ = ⟪(P₁ x : E), (V₁ (P₂ y) : E)⟫_A + ⟪x - (P₁ x : E), (V₁ (P₂ y) : E)⟫_A := by
              rw [h2, add_zero]
        _ = ⟪x, (V₁ (P₂ y) : E)⟫_A := by
              conv_rhs => rw [hx_split]
              rw [_root_.CStarModule.inner_add_left]
    let U : AdjointableEnd A E :=
      ofIsAdjointPair (fun x ↦ (U₁ (P₁ x) : E)) (fun y ↦ (V₁ (P₂ y) : E)) hadj_pair
    refine ⟨U, isPolarDecomposition_of_range_le ?_ ?_ ?_⟩
    · ext x
      have hP₁ : P₁ ((CFC.abs T) x) = e₁ ⟨(CFC.abs T) x, mem_range_self (CFC.abs T) x⟩ := by
        apply Subtype.ext
        have h := LinearMap.linearProjOfIsCompl_apply_left (orthogonal A (M₁ : Set E))
          M₁.subtype hM₁_inj hM₁_compl
          ⟨(CFC.abs T) x,
            (range (CFC.abs T)).le_topologicalClosure (mem_range_self (CFC.abs T) x)⟩
        exact congrArg Subtype.val h
      change T x = (U₁ (P₁ ((CFC.abs T) x)) : E)
      rw [hP₁, hU₁_abs x]
    · rintro _ ⟨x, rfl⟩
      exact (U₁ (P₁ x)).2
    · rintro _ ⟨y, rfl⟩
      exact (V₁ (P₂ y)).2

/-- Every adjointable endomorphism with norm-closed range admits a polar decomposition. -/
theorem hasPolarDecomposition_of_isClosed_range {T : AdjointableEnd A E}
    (hT : IsClosed (range T : Set E)) :
    HasPolarDecomposition T := by
  rw [hasPolarDecomposition_iff_isOrthogonallyComplemented]
  have hT_star_closed : IsClosed (range (star T) : Set E) :=
    (isClosed_range_star_iff T).mpr hT
  have hcl_T : (range T).topologicalClosure = range T :=
    le_antisymm ((range T).topologicalClosure_minimal le_rfl hT) (range T).le_topologicalClosure
  have hcl_Tstar : (range (star T)).topologicalClosure = range (star T) :=
    le_antisymm ((range (star T)).topologicalClosure_minimal le_rfl hT_star_closed)
      (range (star T)).le_topologicalClosure
  refine ⟨?_, ?_⟩
  · rw [topologicalClosure_range_abs_eq T, hcl_Tstar]
    exact isOrthogonallyComplemented_range_star_of_isClosed_range hT
  · rw [hcl_T, ← star_star T]
    exact isOrthogonallyComplemented_range_star_of_isClosed_range hT_star_closed

/-! ### 3. Liu–Luo–Xu Fractional-Power Polar Intertwining Identities -/

private lemma mul_abs_pow_mul_star_and_idem {T U : AdjointableEnd A E}
    (h : IsPolarDecomposition T U) :
    ∀ n : ℕ, 1 ≤ n →
      U * ((CFC.abs T) ^ n) * star U = (U * CFC.abs T * star U) ^ n ∧
        ((CFC.abs T) ^ n) * (star U * U) = (CFC.abs T) ^ n
  | 0, hn => absurd hn (by omega)
  | 1, _ => by
      simp only [pow_one]
      exact ⟨trivial, h.abs_mul_star_mul_self⟩
  | n + 2, _ => by
      obtain ⟨ih1, ih2⟩ := mul_abs_pow_mul_star_and_idem h (n + 1) (by omega)
      refine ⟨?_, ?_⟩
      · rw [pow_succ (CFC.abs T) (n + 1), pow_succ (U * CFC.abs T * star U) (n + 1), ← ih1]
        calc U * ((CFC.abs T) ^ (n + 1) * CFC.abs T) * star U
            = U * (((CFC.abs T) ^ (n + 1) * (star U * U)) * CFC.abs T) * star U := by rw [ih2]
          _ = (U * (CFC.abs T) ^ (n + 1) * star U) * (U * CFC.abs T * star U) := by
              simp only [mul_assoc]
      · rw [pow_succ (CFC.abs T) (n + 1), mul_assoc, h.abs_mul_star_mul_self]

private lemma aeval_poly_conj_of_coeff_zero {T U : AdjointableEnd A E}
    (h : IsPolarDecomposition T U) (p : ℝ[X]) (hp0 : p.coeff 0 = 0) :
    U * Polynomial.aeval (CFC.abs T) p * star U =
      Polynomial.aeval (U * CFC.abs T * star U) p := by
  have hdvd : Polynomial.X ∣ p := Polynomial.X_dvd_iff.mpr hp0
  obtain ⟨q, rfl⟩ := hdvd
  clear hp0
  induction q using Polynomial.induction_on' with
  | add q₁ q₂ ih₁ ih₂ =>
    rw [mul_add, map_add, map_add, mul_add, add_mul, ih₁, ih₂]
  | monomial n c =>
    have hxn : Polynomial.X * Polynomial.monomial n c = Polynomial.monomial (n + 1) c := by
      rw [Polynomial.X_mul_monomial, add_comm]
    rw [hxn, Polynomial.aeval_monomial, Polynomial.aeval_monomial]
    have hsmul1 : (algebraMap ℝ (AdjointableEnd A E) c) * (CFC.abs T) ^ (n + 1) =
        c • ((CFC.abs T) ^ (n + 1)) := by
      rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
    have hsmul2 : (algebraMap ℝ (AdjointableEnd A E) c) *
        (U * CFC.abs T * star U) ^ (n + 1) =
        c • ((U * CFC.abs T * star U) ^ (n + 1)) := by
      rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
    rw [hsmul1, hsmul2, mul_smul_comm, smul_mul_assoc,
      (mul_abs_pow_mul_star_and_idem h (n + 1) (by omega)).1]

private lemma cfc_rpow_eq_rpow {S : AdjointableEnd A E} (hS : 0 ≤ S) (t : ℝ) :
    cfc (fun s : ℝ ↦ s ^ t) S = S ^ t :=
  (CFC.rpow_eq_cfc_real (ha := hS)).symm

private lemma abs_le_norm_of_mem_spectrum {S : AdjointableEnd A E} {s : ℝ}
    (hs : s ∈ spectrum ℝ S) : |s| ≤ ‖S‖ := by
  have : Nontrivial (AdjointableEnd A E) := ⟨⟨1, 0, fun h10 ↦ by
    have hsub : Subsingleton (AdjointableEnd A E) := subsingleton_of_zero_eq_one h10.symm
    exfalso
    have hunit : IsUnit (algebraMap ℝ (AdjointableEnd A E) s - S) := by
      rw [Subsingleton.elim (algebraMap ℝ (AdjointableEnd A E) s - S) 0]
      exact isUnit_of_subsingleton 0
    exact hs hunit⟩⟩
  rw [← Real.norm_eq_abs]
  exact spectrum.norm_le_norm_of_mem hs

/-- **Liu–Luo–Xu fractional-power intertwining (i)**: for `IsPolarDecomposition T U` and
`0 < t : ℝ`, `U * (CFC.abs T ^ t) * star U = CFC.abs (star T) ^ t`. -/
theorem IsPolarDecomposition.mul_abs_rpow_mul_star {T U : AdjointableEnd A E}
    (h : IsPolarDecomposition T U) {t : ℝ} (ht : 0 < t) :
    U * (CFC.abs T ^ t) * star U = CFC.abs (star T) ^ t := by
  let S₁ : AdjointableEnd A E := CFC.abs T
  let S₂ : AdjointableEnd A E := U * CFC.abs T * star U
  have hS₁ : 0 ≤ S₁ := CFC.abs_nonneg T
  have hS₂ : 0 ≤ S₂ := by
    dsimp [S₂]
    rw [h.mul_abs_mul_star]
    exact CFC.abs_nonneg (star T)
  suffices hgoal : U * (S₁ ^ t) * star U = S₂ ^ t by
    dsimp [S₁, S₂] at hgoal
    rwa [h.mul_abs_mul_star] at hgoal
  refine eq_of_forall_dist_le fun ε hε ↦ ?_
  let M : ℝ := max ‖S₁‖ ‖S₂‖ + 1
  have hM_pos : 0 < M := by positivity
  let f : C(Set.Icc (0 : ℝ) M, ℝ) :=
    ⟨fun s ↦ (s : ℝ) ^ t, (Real.continuous_rpow_const ht.le).comp continuous_subtype_val⟩
  let δ : ℝ := ε / (2 * (‖U‖ * ‖star U‖ + 2))
  have hδ_pos : 0 < δ := by positivity
  obtain ⟨q₀, hq₀⟩ := exists_polynomial_near_continuousMap 0 M f δ hδ_pos
  let q : ℝ[X] := q₀ - Polynomial.C (q₀.eval 0)
  have hq_zero : q.coeff 0 = 0 := by simp [q, Polynomial.coeff_zero_eq_eval_zero]
  have hq0_bound : |q₀.eval 0| < δ := by
    have h0mem : (0 : ℝ) ∈ Set.Icc (0 : ℝ) M := ⟨le_rfl, hM_pos.le⟩
    have hpt := ContinuousMap.norm_coe_le_norm (q₀.toContinuousMapOn (Set.Icc 0 M) - f) ⟨0, h0mem⟩
    have hf0 : f ⟨0, h0mem⟩ = 0 := Real.zero_rpow ht.ne'
    simp only [ContinuousMap.coe_sub, Pi.sub_apply, Polynomial.toContinuousMapOn_apply, hf0,
      sub_zero, Real.norm_eq_abs] at hpt
    exact hpt.trans_lt hq₀
  have hq_bound : ∀ s ∈ Set.Icc (0 : ℝ) M, |q.eval s - s ^ t| ≤ 2 * δ := by
    intro s hs
    have hpt := ContinuousMap.norm_coe_le_norm (q₀.toContinuousMapOn (Set.Icc 0 M) - f) ⟨s, hs⟩
    simp only [ContinuousMap.coe_sub, Pi.sub_apply, Polynomial.toContinuousMapOn_apply,
      Real.norm_eq_abs, f, ContinuousMap.coe_mk] at hpt
    have hq_eval : q.eval s = q₀.eval s - q₀.eval 0 := by simp [q]
    rw [hq_eval]
    calc |(q₀.eval s - q₀.eval 0) - s ^ t|
        = |(q₀.eval s - s ^ t) - q₀.eval 0| := by ring_nf
      _ ≤ |q₀.eval s - s ^ t| + |q₀.eval 0| := abs_sub _ _
      _ ≤ δ + δ := add_le_add (hpt.trans hq₀.le) hq0_bound.le
      _ = 2 * δ := by ring
  have hspec₁ : ∀ s ∈ spectrum ℝ S₁, s ∈ Set.Icc (0 : ℝ) M := fun s hs ↦
    ⟨spectrum_nonneg_of_nonneg hS₁ hs,
      (le_abs_self s).trans
        ((abs_le_norm_of_mem_spectrum hs).trans (by linarith [le_max_left ‖S₁‖ ‖S₂‖]))⟩
  have hspec₂ : ∀ s ∈ spectrum ℝ S₂, s ∈ Set.Icc (0 : ℝ) M := fun s hs ↦
    ⟨spectrum_nonneg_of_nonneg hS₂ hs,
      (le_abs_self s).trans
        ((abs_le_norm_of_mem_spectrum hs).trans (by linarith [le_max_right ‖S₁‖ ‖S₂‖]))⟩
  have hcfc₁ : ‖Polynomial.aeval S₁ q - S₁ ^ t‖ ≤ 2 * δ := by
    rw [← cfc_polynomial q S₁ hS₁.isSelfAdjoint, ← cfc_rpow_eq_rpow hS₁ t,
      ← cfc_sub (fun s : ℝ ↦ q.eval s) (fun s : ℝ ↦ s ^ t) S₁ (by fun_prop)
        (Real.continuous_rpow_const ht.le).continuousOn]
    exact norm_cfc_le (by positivity) fun s hs ↦ by
      rw [Real.norm_eq_abs]; exact hq_bound s (hspec₁ s hs)
  have hcfc₂ : ‖Polynomial.aeval S₂ q - S₂ ^ t‖ ≤ 2 * δ := by
    rw [← cfc_polynomial q S₂ hS₂.isSelfAdjoint, ← cfc_rpow_eq_rpow hS₂ t,
      ← cfc_sub (fun s : ℝ ↦ q.eval s) (fun s : ℝ ↦ s ^ t) S₂ (by fun_prop)
        (Real.continuous_rpow_const ht.le).continuousOn]
    exact norm_cfc_le (by positivity) fun s hs ↦ by
      rw [Real.norm_eq_abs]; exact hq_bound s (hspec₂ s hs)
  have hconj_bound : ‖U * (Polynomial.aeval S₁ q - S₁ ^ t) * star U‖ ≤
      ‖U‖ * ‖star U‖ * (2 * δ) := by
    calc ‖U * (Polynomial.aeval S₁ q - S₁ ^ t) * star U‖
        ≤ ‖U * (Polynomial.aeval S₁ q - S₁ ^ t)‖ * ‖star U‖ := norm_mul_le _ _
      _ ≤ (‖U‖ * ‖Polynomial.aeval S₁ q - S₁ ^ t‖) * ‖star U‖ := by
          gcongr; exact norm_mul_le _ _
      _ ≤ (‖U‖ * (2 * δ)) * ‖star U‖ := by gcongr
      _ = ‖U‖ * ‖star U‖ * (2 * δ) := by ring
  have hdiff_eq : U * (S₁ ^ t) * star U - S₂ ^ t =
      (Polynomial.aeval S₂ q - S₂ ^ t) -
        U * (Polynomial.aeval S₁ q - S₁ ^ t) * star U := by
    rw [← aeval_poly_conj_of_coeff_zero h q hq_zero]
    simp only [sub_mul, mul_sub]
    abel
  rw [dist_eq_norm, hdiff_eq]
  calc ‖(Polynomial.aeval S₂ q - S₂ ^ t) -
          U * (Polynomial.aeval S₁ q - S₁ ^ t) * star U‖
      ≤ ‖Polynomial.aeval S₂ q - S₂ ^ t‖ +
          ‖U * (Polynomial.aeval S₁ q - S₁ ^ t) * star U‖ := norm_sub_le _ _
    _ ≤ 2 * δ + ‖U‖ * ‖star U‖ * (2 * δ) := add_le_add hcfc₂ hconj_bound
    _ ≤ (‖U‖ * ‖star U‖ + 2) * (2 * δ) := by nlinarith [norm_nonneg U, norm_nonneg (star U)]
    _ = ε := by
        change (‖U‖ * ‖star U‖ + 2) * (2 * (ε / (2 * (‖U‖ * ‖star U‖ + 2)))) = ε
        field_simp

/-- **Liu–Luo–Xu fractional-power intertwining (ii)**: for `IsPolarDecomposition T U` and
`0 < t : ℝ`, `U * (CFC.abs T ^ t) = CFC.abs (star T) ^ t * U`. -/
theorem IsPolarDecomposition.mul_abs_rpow {T U : AdjointableEnd A E}
    (h : IsPolarDecomposition T U) {t : ℝ} (ht : 0 < t) :
    U * (CFC.abs T ^ t) = CFC.abs (star T) ^ t * U := by
  have hpi : U * star U * U = U := h.1
  have hconj : star U * (CFC.abs (star T) ^ t) * U = CFC.abs T ^ t := by
    simpa only [star_star] using h.adjoint.mul_abs_rpow_mul_star ht
  have h1 : (CFC.abs T ^ t) * (star U * U) = CFC.abs T ^ t := by
    calc (CFC.abs T ^ t) * (star U * U)
        = (star U * (CFC.abs (star T) ^ t) * U) * (star U * U) := by rw [← hconj]
      _ = star U * (CFC.abs (star T) ^ t) * (U * star U * U) := by simp only [mul_assoc]
      _ = star U * (CFC.abs (star T) ^ t) * U := by rw [hpi]
      _ = CFC.abs T ^ t := hconj
  calc U * (CFC.abs T ^ t)
      = U * ((CFC.abs T ^ t) * (star U * U)) := by rw [h1]
    _ = (U * (CFC.abs T ^ t) * star U) * U := by simp only [mul_assoc]
    _ = CFC.abs (star T) ^ t * U := by rw [h.mul_abs_rpow_mul_star ht]

/-- **Liu–Luo–Xu fractional-power intertwining (ii, adjoint form)**: for
`IsPolarDecomposition T U` and `0 < t : ℝ`,
`(CFC.abs T ^ t) * star U = star U * CFC.abs (star T) ^ t`. -/
theorem IsPolarDecomposition.abs_rpow_mul_star {T U : AdjointableEnd A E}
    (h : IsPolarDecomposition T U) {t : ℝ} (ht : 0 < t) :
    (CFC.abs T ^ t) * star U = star U * CFC.abs (star T) ^ t := by
  have h1 := congrArg Star.star (h.mul_abs_rpow ht)
  simpa only [star_mul, (CFC.rpow_nonneg (a := CFC.abs T) (y := t)).star_eq,
    (CFC.rpow_nonneg (a := CFC.abs (star T)) (y := t)).star_eq] using h1

/-- **Liu–Luo–Xu fractional-power intertwining (iii)**: for `IsPolarDecomposition T U` and
`0 < t : ℝ`, `star U * (CFC.abs (star T) ^ t) * U = CFC.abs T ^ t`. -/
theorem IsPolarDecomposition.star_mul_abs_star_rpow_mul {T U : AdjointableEnd A E}
    (h : IsPolarDecomposition T U) {t : ℝ} (ht : 0 < t) :
    star U * (CFC.abs (star T) ^ t) * U = CFC.abs T ^ t := by
  simpa only [star_star] using h.adjoint.mul_abs_rpow_mul_star ht

end PolarDecomposition

/-! ### 4. Existence on Complex Hilbert Spaces and Concrete Benchmarks -/

section ComplexHilbert
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma isOrthogonallyComplemented_of_isClosed_complex
    (M : Submodule ℂ H) (hM : IsClosed (M : Set H)) :
    IsOrthogonallyComplemented ℂ M := by
  have : CompleteSpace M := hM.completeSpace_coe
  have hsup : M ⊔ Mᗮ = ⊤ := M.sup_orthogonal_of_hasOrthogonalProjection
  have horth : Mᗮ = orthogonal ℂ (M : Set H) := by
    ext x
    exact Iff.rfl
  rwa [isOrthogonallyComplemented_iff, ← horth]

/-- Every continuous linear endomorphism of a complex Hilbert space (viewed as an adjointable
endomorphism over `ℂ`) admits a polar decomposition. -/
theorem hasPolarDecomposition_complex (T : AdjointableEnd ℂ H) :
    HasPolarDecomposition T := by
  rw [hasPolarDecomposition_iff_isOrthogonallyComplemented]
  exact ⟨isOrthogonallyComplemented_of_isClosed_complex _
      (range (CFC.abs T)).isClosed_topologicalClosure,
    isOrthogonallyComplemented_of_isClosed_complex _ (range T).isClosed_topologicalClosure⟩

end ComplexHilbert

section Benchmarks

/-- Concrete non-normal benchmark witness on `EuclideanSpace ℂ (Fin 2)`: the nilpotent
coordinate shift `shiftEuclidean2` admits a polar decomposition (`HasPolarDecomposition`). -/
theorem hasPolarDecomposition_shiftEuclidean2 :
    HasPolarDecomposition shiftEuclidean2 :=
  hasPolarDecomposition_complex shiftEuclidean2

/-- Concrete diagonal benchmark witness on `EuclideanSpace ℂ (Fin 2)`: every diagonal operator
`diagEuclidean2 d` admits a polar decomposition (`HasPolarDecomposition`). -/
theorem hasPolarDecomposition_diagEuclidean2 (d : Fin 2 → ℂ) :
    HasPolarDecomposition (diagEuclidean2 d) :=
  hasPolarDecomposition_complex (diagEuclidean2 d)

end Benchmarks

end AdjointableEnd
end PaperLib.CStarModule
