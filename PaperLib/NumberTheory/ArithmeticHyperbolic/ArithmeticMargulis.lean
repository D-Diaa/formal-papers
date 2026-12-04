module

public import PaperLib.Geometry.Hyperbolic.ClosedManifold
public import PaperLib.NumberTheory.ArithmeticHyperbolic.OrthogonalArithmetic
public import PaperLib.NumberTheory.ArithmeticHyperbolic.SpinLorentzTrace
public import TauCeti.GroupTheory.SurfaceGroup.Basic

import Mathlib.Analysis.SpecialFunctions.Arcosh
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.GroupTheory.Commensurable
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup

/-!
# Arithmetic Closed Hyperbolic Manifolds, Pell Circle Witnesses, and the Short Geodesic Conjecture

This module connects the geometric theory of closed hyperbolic $(m + 1)$-manifolds
(`TauCeti.ClosedHypManifold m`) with concrete Borel--Margulis arithmeticity
(`TauCeti.IsArithmeticLorentzSubgroup`), the real and complex adjoint trace fields, Pell-unit
arithmetic circle manifolds in dimension $1$, the arithmetic Margulis and bounded-degree
injectivity-radius pillars, the open Short Geodesic Conjecture
(`TauCeti.ArithmeticShortGeodesicConjecture`), and surface-by-cyclic holonomy bounds for arithmetic
hyperbolic $3$-manifolds:

1. **Adjoint trace field, exact dimension-$1$ structure, and Borel--Margulis arithmeticity on
   `ClosedHypManifold m`**:
   `ClosedHypManifold.adjointTraceField`, `ClosedHypManifold.adjointTraceFieldDegree`,
   `IsometryClass.adjointTraceFieldDegree`, exact cyclicity, rank-$1$, and universal Margulis-number
   structure on `ClosedHypManifold 0` (`ClosedHypManifold.isCyclic_dim_one`,
   `ClosedHypManifold.rank_dim_one`, `ClosedHypManifold.isMargulisNumber_dim_one`), and concrete
   manifold arithmeticity `ClosedHypManifold.IsArithmetic` with (under standard Lean axioms)
   invariance under isometry,
   finite-sheeted covers, double covers, cyclic covers, commensurability, and cyclic
   commensurability (`IsometryClass.IsArithmetic`, `IsFiniteSheetedCover.isArithmetic_iff`,
   `IsCommensurable.isArithmetic_iff`, `IsCyclicCommensurable.isArithmetic_iff`).
2. **Dimension-$3$ Kleinian invariant trace field bridge (`ClosedHypManifold 2`)**:
   `ClosedHypManifold.IsKleinianLift` relating a subgroup $\widetilde{\Gamma} \le
   \mathrm{SL}(2, \mathbb{C})$ to `M.subgroup` via `TauCeti.sl2ComplexToLorentz`, yielding exact
   equality with the complex adjoint trace field, $\mathbb{Q}$-algebra isomorphism and degree
   equality in the real-trace case, and the quadratic extension bound
   `[invariantTraceField Γ_SL : ℚ] ≤ 2 * M.adjointTraceFieldDegree`.
3. **Concrete Pell-unit arithmetic $1$-manifolds, non-arithmetic $1$-manifold, and sharpness under
   standard Lean axioms refutation**:
   `pellCircleManifold` (injRadius $\mathrm{arcosh}(3)/2$, arithmetic),
   `pellDoubleCircleManifold` (injRadius $\mathrm{arcosh}(3)$, arithmetic double cover of
   `pellCircleManifold`), `logTwoCircleManifold` (non-arithmetic), and
   `exists_arithmetic_dim_one_same_adjoint_diff_injRadius`, refuting the naive dimension-$1$ claim
   that eigenvalues of the adjoint representation determine closed geodesic lengths.
4. **Canonical arithmetic Margulis pillars, `ArithmeticShortGeodesicConjecture`, and
   Bowditch--Maclachlan--Reid / Cheetham-West--Lee--Miller finiteness**:
   `HasArithmeticMargulisLemma` (with unconditional proof under standard Lean axioms
   `hasArithmeticMargulisLemma_zero`
   at $m = 0$), `HasArithmeticDegreeInjRadiusBound`, the open
   `ArithmeticShortGeodesicConjecture` (`PaperLib/CONJECTURES.md`) with (Lean with standard
   axioms) dimension-$1$
   equivalences and non-arithmetic sharpness, and `ClosedHypManifold.HasSurfaceByCyclicHolonomy`
   + `HasBowditchMaclachlanReidFiniteness` yielding bounded adjoint trace field degree and finite
   cyclic commensurability classes for fibered arithmetic $3$-manifolds.

## Main declarations

* `TauCeti.ClosedHypManifold.adjointTraceField`,
  `TauCeti.ClosedHypManifold.adjointTraceFieldDegree`,
  `TauCeti.IsometryClass.adjointTraceFieldDegree`
* `TauCeti.ClosedHypManifold.isCyclic_dim_one`, `TauCeti.ClosedHypManifold.rank_dim_one`,
  `TauCeti.ClosedHypManifold.isMargulisNumber_dim_one`
* `TauCeti.ClosedHypManifold.IsArithmetic`, `TauCeti.isIsometryInvariant_isArithmetic`,
  `TauCeti.IsometryClass.IsArithmetic`, `TauCeti.IsFiniteSheetedCover.isArithmetic_iff`,
  `TauCeti.IsDoubleCover.isArithmetic_iff`, `TauCeti.IsCyclicCover.isArithmetic_iff`,
  `TauCeti.IsCommensurable.isArithmetic_iff`, `TauCeti.IsCyclicCommensurable.isArithmetic_iff`
* `TauCeti.ClosedHypManifold.IsKleinianLift`,
  `TauCeti.ClosedHypManifold.IsKleinianLift.finrank_invariantTraceField_eq`,
  `TauCeti.ClosedHypManifold.IsKleinianLift.finrank_invariantTraceField_le_two_mul`
* `TauCeti.pellCircleManifold`, `TauCeti.pellDoubleCircleManifold`,
  `TauCeti.logTwoCircleManifold`, `TauCeti.pellCircleManifold_isArithmetic`,
  `TauCeti.pellDoubleCircleManifold_isArithmetic`, `TauCeti.not_logTwoCircleManifold_isArithmetic`,
  `TauCeti.isDoubleCover_pellDoubleCircleManifold`,
  `TauCeti.exists_arithmetic_dim_one_same_adjoint_diff_injRadius`
* `TauCeti.HasArithmeticMargulisLemma`, `TauCeti.hasArithmeticMargulisLemma_zero`,
  `TauCeti.HasArithmeticDegreeInjRadiusBound`, `TauCeti.ArithmeticShortGeodesicConjecture`,
  `TauCeti.hasArithmeticDegreeInjRadiusBound_zero_iff`,
  `TauCeti.boundedRank_injRadius_zero_iff_shortGeodesicConjecture`
* `TauCeti.ClosedHypManifold.HasSurfaceByCyclicHolonomy`,
  `TauCeti.ClosedHypManifold.rank_le_two_mul_add_one_of_hasSurfaceByCyclicHolonomy`,
  `TauCeti.HasBowditchMaclachlanReidFiniteness`,
  `TauCeti.finitely_many_cyclicCommensurable_of_hasSurfaceByCyclicHolonomy`
-/

@[expose] public section

open Filter Metric Set Topology
open scoped InnerProductSpace Pointwise

namespace TauCeti

/-! ### 1. Adjoint Trace Field, Dimension-1 Structure, and Arithmeticity on `ClosedHypManifold` -/

namespace ClosedHypManifold

variable {m : ℕ}

/-- The adjoint trace field $k(\Gamma) = \mathbb{Q}(\mathrm{tr}(\mathrm{Ad}\,\gamma) :
\gamma \in \Gamma) \subseteq \mathbb{R}$ of a closed hyperbolic $(m + 1)$-manifold
$M = \Gamma \backslash \mathbb{H}^{m+1}$. -/
noncomputable def adjointTraceField (M : ClosedHypManifold m) : IntermediateField ℚ ℝ :=
  TauCeti.adjointTraceField M.subgroup

theorem adjointTraceField_def (M : ClosedHypManifold m) :
    M.adjointTraceField = TauCeti.adjointTraceField M.subgroup := rfl

/-- The adjoint trace field degree $[k(\Gamma) : \mathbb{Q}]$ of a closed hyperbolic
$(m + 1)$-manifold $M = \Gamma \backslash \mathbb{H}^{m+1}$. -/
noncomputable def adjointTraceFieldDegree (M : ClosedHypManifold m) : ℕ :=
  TauCeti.adjointTraceFieldDegree M.subgroup

theorem adjointTraceFieldDegree_def (M : ClosedHypManifold m) :
    M.adjointTraceFieldDegree = TauCeti.adjointTraceFieldDegree M.subgroup := rfl

/-- `M.adjointTraceFieldDegree` equals `Module.finrank ℚ M.adjointTraceField`. -/
theorem adjointTraceFieldDegree_eq_finrank (M : ClosedHypManifold m) :
    M.adjointTraceFieldDegree = Module.finrank ℚ M.adjointTraceField := rfl

/-- The adjoint trace field is an isometry invariant of closed hyperbolic manifolds. -/
theorem IsIsometricTo.adjointTraceField_eq {M N : ClosedHypManifold m}
    (h : M.IsIsometricTo N) : M.adjointTraceField = N.adjointTraceField := by
  obtain ⟨g, hg⟩ := h
  rw [adjointTraceField_def, adjointTraceField_def, ← hg, TauCeti.adjointTraceField_conjSubgroup]

/-- The adjoint trace field degree is an isometry invariant of closed hyperbolic manifolds. -/
theorem IsIsometricTo.adjointTraceFieldDegree_eq {M N : ClosedHypManifold m}
    (h : M.IsIsometricTo N) : M.adjointTraceFieldDegree = N.adjointTraceFieldDegree := by
  obtain ⟨g, hg⟩ := h
  rw [adjointTraceFieldDegree_def, adjointTraceFieldDegree_def, ← hg,
    TauCeti.adjointTraceFieldDegree_conjSubgroup]

/-- In dimension $1$ ($m = 0$), every closed orientable hyperbolic manifold has trivial adjoint
trace field $k(\Gamma) = \mathbb{Q}$. -/
theorem adjointTraceField_dim_one (M : ClosedHypManifold 0) :
    M.adjointTraceField = ⊥ :=
  TauCeti.adjointTraceField_eq_bot_of_le_specialOrthochronousLorentz_dim_one M.le_special

/-- In dimension $1$ ($m = 0$), every closed orientable hyperbolic manifold has adjoint trace field
degree $1$. -/
theorem adjointTraceFieldDegree_dim_one (M : ClosedHypManifold 0) :
    M.adjointTraceFieldDegree = 1 :=
  TauCeti.adjointTraceFieldDegree_eq_one_of_le_specialOrthochronousLorentz_dim_one M.le_special

/-- In dimension $1$ ($m = 0$), the adjoint trace field of every closed hyperbolic manifold is
finite-dimensional over $\mathbb{Q}$. -/
theorem finiteDimensional_adjointTraceField_dim_one (M : ClosedHypManifold 0) :
    FiniteDimensional ℚ M.adjointTraceField := by
  refine Module.finite_of_finrank_pos ?_
  rw [← M.adjointTraceFieldDegree_eq_finrank, M.adjointTraceFieldDegree_dim_one]
  exact Nat.zero_lt_one

/-- Every closed hyperbolic $1$-manifold ($m = 0$) has cyclic holonomy subgroup, since the boundary
sphere $S^0 \subseteq \mathbb{R}^0 \times \mathbb{R}$ consists of the two points `sphereZero` and
`sphereInfinity` and no element of the discrete torsion-free subgroup `M.subgroup` can swap them. -/
theorem isCyclic_dim_one (M : ClosedHypManifold 0) : IsCyclic M.subgroup := by
  let ξ₀ : Metric.sphere (0 : HypVec 0) 1 := sphereZero (E := EuclideanSpace ℝ (Fin 0))
  let ξ_inf : Metric.sphere (0 : HypVec 0) 1 := sphereInfinity (E := EuclideanSpace ℝ (Fin 0))
  have hne : ξ₀ ≠ ξ_inf := sphereZero_ne_sphereInfinity
  have htwo : ∀ x : Metric.sphere (0 : HypVec 0) 1, x = ξ₀ ∨ x = ξ_inf := fun x ↦ by
    have hsq := Metric.mem_sphere.mp x.2
    rw [dist_zero_right] at hsq
    have hsq2 : ‖x.1‖ ^ 2 = 1 := by rw [hsq]; norm_num
    rw [WithLp.prod_norm_sq_eq_of_L2] at hsq2
    have hfst : x.1.fst = 0 := Subsingleton.elim _ _
    rw [hfst, norm_zero, zero_pow two_ne_zero, zero_add, Real.norm_eq_abs, sq_abs] at hsq2
    rcases sq_eq_one_iff.mp hsq2 with hpos | hneg
    · right
      refine Subtype.ext ?_
      rw [coe_sphereInfinity]
      exact (WithLp.ext_iff 2).mpr (Prod.ext hfst hpos)
    · left
      refine Subtype.ext ?_
      rw [coe_sphereZero]
      exact (WithLp.ext_iff 2).mpr (Prod.ext hfst hneg)
  have hle : M.subgroup ≤ loxAxisStab M.subgroup ξ₀ ξ_inf := fun γ hγ ↦ by
    refine ⟨hγ, ?_⟩
    rcases htwo (γ • ξ₀) with h0 | h0 <;> rcases htwo (γ • ξ_inf) with hinf | hinf
    · exact (hne (MulAction.injective γ (h0.trans hinf.symm))).elim
    · exact ⟨h0, hinf⟩
    · exact (M.torsionFree.not_swap_sphere_pair hγ hne ⟨h0, hinf⟩).elim
    · exact (hne (MulAction.injective γ (h0.trans hinf.symm))).elim
  exact @Subgroup.isCyclic_of_le _ _ _ (loxAxisStab M.subgroup ξ₀ ξ_inf) hle
    (isCyclic_loxAxisStab M.torsionFree hne)

/-- Every closed hyperbolic $1$-manifold ($m = 0$) has fundamental-group rank equal to $1$. -/
@[simp]
theorem rank_dim_one (M : ClosedHypManifold 0) : M.rank = 1 := by
  have hle : M.rank ≤ 1 := Group.rank_le_one_iff_isCyclic.mpr M.isCyclic_dim_one
  have hge := M.one_le_rank
  omega

/-- Every positive real number $\delta > 0$ is a Margulis number for every closed hyperbolic
$1$-manifold ($m = 0$). -/
theorem isMargulisNumber_dim_one (M : ClosedHypManifold 0) {δ : ℝ} (hδ : 0 < δ) :
    M.IsMargulisNumber δ := by
  refine ⟨hδ, fun x ↦ ?_⟩
  have hle : Subgroup.closure {γ ∈ M.subgroup | dist x (γ • x) ≤ δ} ≤ M.subgroup :=
    (Subgroup.closure_le _).mpr fun _ h ↦ h.1
  exact @Subgroup.isCyclic_of_le _ _ _ M.subgroup hle M.isCyclic_dim_one

/-- Concrete Borel--Margulis arithmeticity of a closed hyperbolic $(m + 1)$-manifold
$M = \Gamma \backslash \mathbb{H}^{m+1}$: its holonomy lattice `M.subgroup` is arithmetic in
$O^+(m + 1, 1)$. -/
def IsArithmetic (M : ClosedHypManifold m) : Prop :=
  TauCeti.IsArithmeticLorentzSubgroup M.subgroup

theorem isArithmetic_def (M : ClosedHypManifold m) :
    M.IsArithmetic = TauCeti.IsArithmeticLorentzSubgroup M.subgroup := rfl

@[simp, grind =]
theorem isArithmetic_iff {M : ClosedHypManifold m} :
    M.IsArithmetic ↔ TauCeti.IsArithmeticLorentzSubgroup M.subgroup := Iff.rfl

end ClosedHypManifold

namespace IsometryClass

variable {m : ℕ}

/-- Adjoint trace field degree of an isometry class of closed hyperbolic $(m + 1)$-manifolds. -/
noncomputable def adjointTraceFieldDegree : IsometryClass m → ℕ :=
  Quotient.lift ClosedHypManifold.adjointTraceFieldDegree fun _ _ h ↦
    h.adjointTraceFieldDegree_eq

@[simp, grind =]
theorem adjointTraceFieldDegree_mk (M : ClosedHypManifold m) :
    adjointTraceFieldDegree (Quotient.mk (ClosedHypManifold.isometrySetoid m) M) =
      M.adjointTraceFieldDegree := rfl

end IsometryClass

/-- Borel--Margulis arithmeticity is an isometry invariant on `ClosedHypManifold m`. -/
theorem isIsometryInvariant_isArithmetic (m : ℕ) :
    IsIsometryInvariant (ClosedHypManifold.IsArithmetic (m := m)) := by
  intro M N ⟨g, hg⟩
  rw [ClosedHypManifold.isArithmetic_iff, ClosedHypManifold.isArithmetic_iff, ← hg,
    IsArithmeticLorentzSubgroup.conjSubgroup]

namespace IsometryClass

variable {m : ℕ}

/-- Borel--Margulis arithmeticity lifted to isometry classes of closed hyperbolic
$(m + 1)$-manifolds. -/
def IsArithmetic (q : IsometryClass m) : Prop :=
  IsometryClass.liftProp ClosedHypManifold.IsArithmetic (isIsometryInvariant_isArithmetic m) q

theorem isArithmetic_def (q : IsometryClass m) :
    q.IsArithmetic =
      IsometryClass.liftProp ClosedHypManifold.IsArithmetic
        (isIsometryInvariant_isArithmetic m) q := rfl

@[simp, grind =]
theorem isArithmetic_mk (M : ClosedHypManifold m) :
    IsArithmetic (Quotient.mk (ClosedHypManifold.isometrySetoid m) M) = M.IsArithmetic := rfl

end IsometryClass

section ArithmeticCoverInvariance

variable {m : ℕ}

/-- Arithmeticity of closed hyperbolic manifolds is invariant under finite-sheeted coverings. -/
theorem IsFiniteSheetedCover.isArithmetic_iff {M₁ M₂ : ClosedHypManifold m}
    (h : IsFiniteSheetedCover M₁ M₂) : M₁.IsArithmetic ↔ M₂.IsArithmetic := by
  obtain ⟨g, hle, hidx⟩ := h
  rw [ClosedHypManifold.isArithmetic_iff, ClosedHypManifold.isArithmetic_iff,
    ← IsArithmeticLorentzSubgroup.conjSubgroup g M₁.subgroup]
  exact IsArithmeticLorentzSubgroup.of_finiteIndex_le hle hidx

/-- Arithmeticity of closed hyperbolic manifolds is invariant under double coverings. -/
theorem IsDoubleCover.isArithmetic_iff {M₁ M₂ : ClosedHypManifold m}
    (h : IsDoubleCover M₁ M₂) : M₁.IsArithmetic ↔ M₂.IsArithmetic :=
  h.isFiniteSheetedCover.isArithmetic_iff

/-- Arithmeticity of closed hyperbolic manifolds is invariant under finite-sheeted cyclic coverings.
-/
theorem IsCyclicCover.isArithmetic_iff {M₁ M₂ : ClosedHypManifold m}
    (h : IsCyclicCover M₁ M₂) : M₁.IsArithmetic ↔ M₂.IsArithmetic :=
  h.isFiniteSheetedCover.isArithmetic_iff

/-- Commensurable closed hyperbolic manifolds are simultaneously arithmetic or non-arithmetic. -/
theorem IsCommensurable.isArithmetic_iff {M N : ClosedHypManifold m}
    (h : IsCommensurable M N) : M.IsArithmetic ↔ N.IsArithmetic := by
  obtain ⟨P, hPM, hPN⟩ := h
  exact hPM.isArithmetic_iff.symm.trans hPN.isArithmetic_iff

/-- Cyclically commensurable closed hyperbolic manifolds are simultaneously arithmetic or
non-arithmetic. -/
theorem IsCyclicCommensurable.isArithmetic_iff {M N : ClosedHypManifold m}
    (h : IsCyclicCommensurable M N) : M.IsArithmetic ↔ N.IsArithmetic :=
  h.isCommensurable.isArithmetic_iff

end ArithmeticCoverInvariance

/-! ### 2. Dimension-3 Kleinian Invariant Trace Field Bridge (`ClosedHypManifold 2`) -/

namespace ClosedHypManifold

/-- A subgroup $\widetilde{\Gamma} \le \mathrm{SL}(2, \mathbb{C})$ is a Kleinian spin lift of a
closed hyperbolic $3$-manifold `M : ClosedHypManifold 2` if `sl2ComplexToLorentz` maps
$\widetilde{\Gamma}$ onto `M.subgroup`. -/
def IsKleinianLift (M : ClosedHypManifold 2)
    (Γ_SL : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℂ)) : Prop :=
  Γ_SL.map sl2ComplexToLorentz = M.subgroup

theorem isKleinianLift_def (M : ClosedHypManifold 2)
    (Γ_SL : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℂ)) :
    M.IsKleinianLift Γ_SL = (Γ_SL.map sl2ComplexToLorentz = M.subgroup) := rfl

@[simp, grind =]
theorem isKleinianLift_iff {M : ClosedHypManifold 2}
    {Γ_SL : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℂ)} :
    M.IsKleinianLift Γ_SL ↔ Γ_SL.map sl2ComplexToLorentz = M.subgroup := Iff.rfl

/-- For any Kleinian lift $\widetilde{\Gamma} \le \mathrm{SL}(2, \mathbb{C})$ of `M`, the complex
adjoint trace field of $\widetilde{\Gamma}$ coincides with Reid's invariant trace field
`invariantTraceField Γ_SL`. -/
theorem IsKleinianLift.complexAdjointTraceField_eq {M : ClosedHypManifold 2}
    {Γ_SL : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℂ)} (h : M.IsKleinianLift Γ_SL) :
    complexAdjointTraceField Γ_SL = invariantTraceField Γ_SL ∧
      Γ_SL.map sl2ComplexToLorentz = M.subgroup :=
  ⟨complexAdjointTraceField_eq_invariantTraceField Γ_SL, h⟩

/-- When all complex adjoint traces in a Kleinian lift $\widetilde{\Gamma}$ of `M` are real,
`invariantTraceField Γ_SL` is isomorphic as a $\mathbb{Q}$-algebra to `M.adjointTraceField`. -/
noncomputable def IsKleinianLift.invariantTraceFieldAlgEquiv {M : ClosedHypManifold 2}
    {Γ_SL : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℂ)} (h : M.IsKleinianLift Γ_SL)
    (hreal : ∀ γ ∈ Γ_SL, (sl2ComplexAdjointTrace γ).im = 0) :
    invariantTraceField Γ_SL ≃ₐ[ℚ] M.adjointTraceField :=
  (invariantTraceFieldAlgEquivAdjointTraceField hreal).trans
    (IntermediateField.equivOfEq (by rw [M.adjointTraceField_def, isKleinianLift_iff.mp h]))

/-- When all complex adjoint traces in a Kleinian lift $\widetilde{\Gamma}$ of `M` are real, the
invariant trace field degree `[invariantTraceField Γ_SL : ℚ]` equals `M.adjointTraceFieldDegree`. -/
theorem IsKleinianLift.finrank_invariantTraceField_eq {M : ClosedHypManifold 2}
    {Γ_SL : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℂ)} (h : M.IsKleinianLift Γ_SL)
    (hreal : ∀ γ ∈ Γ_SL, (sl2ComplexAdjointTrace γ).im = 0) :
    Module.finrank ℚ (invariantTraceField Γ_SL) = M.adjointTraceFieldDegree := by
  rw [finrank_invariantTraceField_eq_adjointTraceFieldDegree hreal, M.adjointTraceFieldDegree_def,
    isKleinianLift_iff.mp h]

/-- If `M.adjointTraceField` is finite-dimensional over $\mathbb{Q}$ and
`invariantTraceField Γ_SL` lies in a quadratic extension $F(\alpha)$ ($\alpha^2 + b \alpha + c = 0$)
of $F = M.\mathrm{adjointTraceField}.\mathrm{map}\,\mathrm{ofRealRatAlgHom}$, then
`invariantTraceField Γ_SL` is finite-dimensional over $\mathbb{Q}$ of degree at most
`2 * M.adjointTraceFieldDegree`. -/
theorem IsKleinianLift.finrank_invariantTraceField_le_two_mul {M : ClosedHypManifold 2}
    {Γ_SL : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℂ)} (h : M.IsKleinianLift Γ_SL)
    [FiniteDimensional ℚ M.adjointTraceField]
    {α : ℂ} {b c : ℝ} (hb : b ∈ M.adjointTraceField) (hc : c ∈ M.adjointTraceField)
    (hquad : α ^ 2 + (b : ℂ) * α + (c : ℂ) = 0)
    (hle : invariantTraceField Γ_SL ≤
      (IntermediateField.adjoin
        (M.adjointTraceField.map ofRealRatAlgHom)
        ({α} : Set ℂ)).restrictScalars ℚ) :
    FiniteDimensional ℚ (invariantTraceField Γ_SL) ∧
      Module.finrank ℚ (invariantTraceField Γ_SL) ≤ 2 * M.adjointTraceFieldDegree ∧
      Module.finrank ℚ (invariantTraceField Γ_SL) ≤
        2 * TauCeti.adjointTraceFieldDegree (Γ_SL.map sl2ComplexToLorentz) := by
  let F := M.adjointTraceField.map ofRealRatAlgHom
  let eF : M.adjointTraceField ≃ₐ[ℚ] F := IntermediateField.equivMap _ ofRealRatAlgHom
  have : FiniteDimensional ℚ F := Module.Finite.equiv eF.toLinearEquiv
  have hbF : (b : ℂ) ∈ F := ⟨b, hb, ofRealRatAlgHom_apply b⟩
  have hcF : (c : ℂ) ∈ F := ⟨c, hc, ofRealRatAlgHom_apply c⟩
  obtain ⟨hfd, hbound⟩ :=
    finrank_le_two_mul_of_le_adjoin_quadratic (b := ⟨b, hbF⟩) (c := ⟨c, hcF⟩) hquad hle
  rw [← eF.toLinearEquiv.finrank_eq, ← M.adjointTraceFieldDegree_eq_finrank] at hbound
  refine ⟨hfd, hbound, ?_⟩
  simpa only [M.adjointTraceFieldDegree_def, isKleinianLift_iff.mp h] using hbound

/-- **Unconditional Kleinian-Lift Invariant Trace Field Degree Bound**: for **every** Kleinian
lift $\widetilde{\Gamma} \le \mathrm{SL}(2, \mathbb{C})$ of `M : ClosedHypManifold 2` with
finite-dimensional real adjoint trace field `M.adjointTraceField`, Reid's invariant trace field
`invariantTraceField Γ_SL` is unconditionally finite-dimensional over $\mathbb{Q}$ with
$0 < [k\widetilde{\Gamma} : \mathbb{Q}] \le 2 \cdot M.\mathrm{adjointTraceFieldDegree}$. -/
theorem IsKleinianLift.finrank_invariantTraceField_le_two_mul_uncond {M : ClosedHypManifold 2}
    {Γ_SL : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℂ)} (h : M.IsKleinianLift Γ_SL)
    [hfdM : FiniteDimensional ℚ M.adjointTraceField] :
    FiniteDimensional ℚ (invariantTraceField Γ_SL) ∧
      0 < Module.finrank ℚ (invariantTraceField Γ_SL) ∧
      Module.finrank ℚ (invariantTraceField Γ_SL) ≤ 2 * M.adjointTraceFieldDegree := by
  have heq : TauCeti.adjointTraceField (Γ_SL.map sl2ComplexToLorentz) = M.adjointTraceField := by
    rw [M.adjointTraceField_def, isKleinianLift_iff.mp h]
  have : FiniteDimensional ℚ (TauCeti.adjointTraceField (Γ_SL.map sl2ComplexToLorentz)) :=
    heq.symm ▸ hfdM
  obtain ⟨hfd, hle⟩ := finrank_invariantTraceField_le_two_mul_adjointTraceFieldDegree Γ_SL
  have hpos : 0 < Module.finrank ℚ (invariantTraceField Γ_SL) := Module.finrank_pos
  refine ⟨hfd, hpos, ?_⟩
  simpa only [M.adjointTraceFieldDegree_def, isKleinianLift_iff.mp h] using hle

end ClosedHypManifold

/-! ### 3. Concrete Pell-Unit Arithmetic $1$-Manifolds and Sharpness (under standard Lean axioms)
Refutation -/

section PellCircleWitnesses

private theorem arcosh_three_pos : 0 < Real.arcosh 3 :=
  Real.arcosh_pos (by norm_num)

/-- Concrete arithmetic closed hyperbolic $1$-manifold of circumference $\mathrm{arcosh}(3)$
associated with the fundamental Pell unit $3 + 2\sqrt{2} \in \mathbb{Z}[\sqrt{2}]^\times$. -/
noncomputable def pellCircleManifold : ClosedHypManifold 0 :=
  circleManifold (Real.arcosh 3) (Real.arcosh_pos (by norm_num))

theorem pellCircleManifold_def :
    pellCircleManifold = circleManifold (Real.arcosh 3) (Real.arcosh_pos (by norm_num)) := rfl

/-- Concrete arithmetic closed hyperbolic $1$-manifold of circumference $2\,\mathrm{arcosh}(3)$,
realizing the index-$2$ cover of `pellCircleManifold`. -/
noncomputable def pellDoubleCircleManifold : ClosedHypManifold 0 :=
  circleManifold (2 * Real.arcosh 3) (mul_pos two_pos (Real.arcosh_pos (by norm_num)))

theorem pellDoubleCircleManifold_def :
    pellDoubleCircleManifold =
      circleManifold (2 * Real.arcosh 3) (mul_pos two_pos (Real.arcosh_pos (by norm_num))) := rfl

/-- Concrete non-arithmetic closed hyperbolic $1$-manifold of circumference $\log 2$. -/
noncomputable def logTwoCircleManifold : ClosedHypManifold 0 :=
  circleManifold (Real.log 2) (Real.log_pos (by norm_num))

theorem logTwoCircleManifold_def :
    logTwoCircleManifold = circleManifold (Real.log 2) (Real.log_pos (by norm_num)) := rfl

/-- The holonomy subgroup of `pellCircleManifold` is `pellSubgroup`. -/
@[simp]
theorem pellCircleManifold_subgroup : pellCircleManifold.subgroup = pellSubgroup := by
  change Subgroup.zpowers (lorentzBoostSO (E := EuclideanSpace ℝ (Fin 0)) (Real.arcosh 3)).1 =
    pellSubgroup
  rw [coe_lorentzBoostSO, pellSubgroup_def, pellBoost_def]

/-- The holonomy subgroup of `pellDoubleCircleManifold` is `pellDoubleSubgroup`. -/
@[simp]
theorem pellDoubleCircleManifold_subgroup :
    pellDoubleCircleManifold.subgroup = pellDoubleSubgroup := by
  change Subgroup.zpowers (lorentzBoostSO (E := EuclideanSpace ℝ (Fin 0)) (2 * Real.arcosh 3)).1 =
    pellDoubleSubgroup
  rw [coe_lorentzBoostSO, pellDoubleSubgroup_def, pellBoost_def, lorentzBoost_pow, Nat.cast_ofNat]

/-- The holonomy subgroup of `logTwoCircleManifold` is `logTwoSubgroup`. -/
@[simp]
theorem logTwoCircleManifold_subgroup : logTwoCircleManifold.subgroup = logTwoSubgroup := by
  change Subgroup.zpowers (lorentzBoostSO (E := EuclideanSpace ℝ (Fin 0)) (Real.log 2)).1 =
    logTwoSubgroup
  rw [coe_lorentzBoostSO, logTwoSubgroup_def, logTwoBoost_def]

/-- `pellCircleManifold` is Borel--Margulis arithmetic. -/
theorem pellCircleManifold_isArithmetic : pellCircleManifold.IsArithmetic := by
  rw [ClosedHypManifold.isArithmetic_iff, pellCircleManifold_subgroup]
  exact isArithmeticLorentzSubgroup_pellSubgroup

/-- `pellDoubleCircleManifold` is Borel--Margulis arithmetic. -/
theorem pellDoubleCircleManifold_isArithmetic : pellDoubleCircleManifold.IsArithmetic := by
  rw [ClosedHypManifold.isArithmetic_iff, pellDoubleCircleManifold_subgroup]
  exact isArithmeticLorentzSubgroup_pellDoubleSubgroup

/-- `logTwoCircleManifold` is a closed hyperbolic $1$-manifold that is **not** arithmetic. -/
theorem not_logTwoCircleManifold_isArithmetic : ¬ logTwoCircleManifold.IsArithmetic := by
  rw [ClosedHypManifold.isArithmetic_iff, logTwoCircleManifold_subgroup]
  exact not_isArithmeticLorentzSubgroup_logTwoSubgroup

/-- `pellDoubleCircleManifold` is an explicit double cover of `pellCircleManifold`. -/
theorem isDoubleCover_pellDoubleCircleManifold :
    IsDoubleCover pellDoubleCircleManifold pellCircleManifold := by
  refine ⟨1, ?_, ?_⟩
  · rw [conjSubgroup_one, pellDoubleCircleManifold_subgroup, pellCircleManifold_subgroup,
      pellDoubleSubgroup_def, pellSubgroup_def, Subgroup.zpowers_le]
    exact pow_mem (Subgroup.mem_zpowers pellBoost) 2
  · rw [conjSubgroup_one, pellDoubleCircleManifold_subgroup, pellCircleManifold_subgroup]
    exact relIndex_pellDoubleSubgroup

/-- The injectivity radius of `pellCircleManifold` is $\mathrm{arcosh}(3) / 2$. -/
@[simp]
theorem pellCircleManifold_injRadius :
    pellCircleManifold.injRadius = Real.arcosh 3 / 2 := by
  rw [pellCircleManifold_def, circleManifold_injRadius]

/-- The injectivity radius of `pellDoubleCircleManifold` is $\mathrm{arcosh}(3)$. -/
@[simp]
theorem pellDoubleCircleManifold_injRadius :
    pellDoubleCircleManifold.injRadius = Real.arcosh 3 := by
  rw [pellDoubleCircleManifold_def, circleManifold_injRadius]
  ring

/-- In dimension $1$ ($m = 0$), every orientation-preserving Lorentz transformation
$g \in \mathrm{SO}^+(1, 1)$ acts as the identity `1` in the adjoint representation on
`lorentzLieAlgebra (HypVec 0)`. -/
theorem lorentzAdjointRep_eq_one_dim_one {g : OrthochronousLorentz (HypVec 0)}
    (hg : g ∈ specialOrthochronousLorentzSubgroup (HypVec 0)) :
    lorentzAdjointRep g = 1 :=
  lorentzAdjointRep_eq_refl_of_mem_specialOrthochronousLorentz_dim_one hg

/-- Pure-refutation under standard Lean axioms of the dimension-$1$ claim that eigenvalues of the
adjoint representation
determine closed geodesic lengths: `pellCircleManifold` and `pellDoubleCircleManifold` are both
arithmetic closed hyperbolic $1$-manifolds of rank $1$ and adjoint trace field degree $1$ whose
holonomy elements all act identically as `1` in the adjoint representation, yet their injectivity
radii $\mathrm{arcosh}(3)/2$ and $\mathrm{arcosh}(3)$ are distinct. -/
theorem exists_arithmetic_dim_one_same_adjoint_diff_injRadius :
    ∃ M₁ M₂ : ClosedHypManifold 0,
      M₁.IsArithmetic ∧ M₂.IsArithmetic ∧
      M₁.rank = 1 ∧ M₂.rank = 1 ∧
      M₁.adjointTraceFieldDegree = 1 ∧ M₂.adjointTraceFieldDegree = 1 ∧
      (∀ γ₁ ∈ M₁.subgroup, lorentzAdjointRep (V := HypVec 0) γ₁ = 1) ∧
      (∀ γ₂ ∈ M₂.subgroup, lorentzAdjointRep (V := HypVec 0) γ₂ = 1) ∧
      M₁.injRadius ≠ M₂.injRadius := by
  refine ⟨pellCircleManifold, pellDoubleCircleManifold, pellCircleManifold_isArithmetic,
    pellDoubleCircleManifold_isArithmetic, pellCircleManifold.rank_dim_one,
    pellDoubleCircleManifold.rank_dim_one, pellCircleManifold.adjointTraceFieldDegree_dim_one,
    pellDoubleCircleManifold.adjointTraceFieldDegree_dim_one,
    fun γ₁ hγ₁ ↦ lorentzAdjointRep_eq_one_dim_one (pellCircleManifold.le_special hγ₁),
    fun γ₂ hγ₂ ↦ lorentzAdjointRep_eq_one_dim_one (pellDoubleCircleManifold.le_special hγ₂), ?_⟩
  rw [pellCircleManifold_injRadius, pellDoubleCircleManifold_injRadius]
  linarith [arcosh_three_pos]

end PellCircleWitnesses

/-! ### 4. Arithmetic Margulis Pillars, Short Geodesic Conjecture, and Fibered Finiteness -/

/-- **Arithmetic Margulis Lemma** (Frączyk--Hurtado--Raimbault 2023, Theorem 1.2) in dimension
$n = m + 1$: there exists $\varepsilon > 0$ such that $\varepsilon \cdot [k(\Gamma) : \mathbb{Q}]$
is a Margulis number for every closed arithmetic hyperbolic $(m + 1)$-manifold $M$. -/
def HasArithmeticMargulisLemma (m : ℕ) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ M : ClosedHypManifold m, M.IsArithmetic →
    M.IsMargulisNumber (ε * (M.adjointTraceFieldDegree : ℝ))

theorem hasArithmeticMargulisLemma_def (m : ℕ) :
    HasArithmeticMargulisLemma m =
      (∃ ε : ℝ, 0 < ε ∧ ∀ M : ClosedHypManifold m, M.IsArithmetic →
        M.IsMargulisNumber (ε * (M.adjointTraceFieldDegree : ℝ))) := rfl

@[simp, grind =]
theorem hasArithmeticMargulisLemma_iff {m : ℕ} :
    HasArithmeticMargulisLemma m ↔
      ∃ ε : ℝ, 0 < ε ∧ ∀ M : ClosedHypManifold m, M.IsArithmetic →
        M.IsMargulisNumber (ε * (M.adjointTraceFieldDegree : ℝ)) := Iff.rfl

/-- Unconditional proof under standard Lean axioms of the arithmetic Margulis lemma in dimension
$1$ ($m = 0$):
taking $\varepsilon = 1$, every `M : ClosedHypManifold 0` has `M.adjointTraceFieldDegree = 1` and
cyclic holonomy subgroup, so `1 * 1 = 1` is a Margulis number for `M`. -/
theorem hasArithmeticMargulisLemma_zero : HasArithmeticMargulisLemma 0 := by
  refine ⟨1, zero_lt_one, fun M _ ↦ ?_⟩
  rw [M.adjointTraceFieldDegree_dim_one, Nat.cast_one, mul_one]
  exact M.isMargulisNumber_dim_one zero_lt_one

/-- **Degree-to-Injectivity-Radius Lower Bound** (Frączyk--Hurtado--Raimbault 2023, Proposition 2.3;
Salem--Lehmer bound for $n = m + 1 \ge 2$): closed arithmetic hyperbolic $(m + 1)$-manifolds with
adjoint trace field degree strictly below $D > 0$ have injectivity radius uniformly bounded away
from zero. -/
def HasArithmeticDegreeInjRadiusBound (m : ℕ) : Prop :=
  ∀ D : ℕ, 0 < D → ∃ ε : ℝ, 0 < ε ∧
    ∀ M : ClosedHypManifold m, M.IsArithmetic →
      FiniteDimensional ℚ M.adjointTraceField → M.adjointTraceFieldDegree < D →
        ε < M.injRadius

theorem hasArithmeticDegreeInjRadiusBound_def (m : ℕ) :
    HasArithmeticDegreeInjRadiusBound m =
      (∀ D : ℕ, 0 < D → ∃ ε : ℝ, 0 < ε ∧
        ∀ M : ClosedHypManifold m, M.IsArithmetic →
          FiniteDimensional ℚ M.adjointTraceField → M.adjointTraceFieldDegree < D →
            ε < M.injRadius) := rfl

@[simp, grind =]
theorem hasArithmeticDegreeInjRadiusBound_iff {m : ℕ} :
    HasArithmeticDegreeInjRadiusBound m ↔
      ∀ D : ℕ, 0 < D → ∃ ε : ℝ, 0 < ε ∧
        ∀ M : ClosedHypManifold m, M.IsArithmetic →
          FiniteDimensional ℚ M.adjointTraceField → M.adjointTraceFieldDegree < D →
            ε < M.injRadius := Iff.rfl

/-- The **Short Geodesic Conjecture** (Lehmer's conjecture for arithmetic hyperbolic
$(m + 1)$-manifolds): there exists a uniform constant $\varepsilon_m > 0$ such that every closed
arithmetic hyperbolic $(m + 1)$-manifold $M$ has injectivity radius strictly greater than
$\varepsilon_m$. At $m = 0$ ($n = 1$), closed arithmetic $1$-manifolds have geodesic lengths
commensurable with regulators $\log u$ of real algebraic units, and uniform lower boundedness is
open. -/
def ArithmeticShortGeodesicConjecture (m : ℕ) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ M : ClosedHypManifold m, M.IsArithmetic → ε < M.injRadius

theorem arithmeticShortGeodesicConjecture_def (m : ℕ) :
    ArithmeticShortGeodesicConjecture m =
      (∃ ε : ℝ, 0 < ε ∧ ∀ M : ClosedHypManifold m, M.IsArithmetic → ε < M.injRadius) := rfl

@[simp, grind =]
theorem arithmeticShortGeodesicConjecture_iff {m : ℕ} :
    ArithmeticShortGeodesicConjecture m ↔
      ∃ ε : ℝ, 0 < ε ∧ ∀ M : ClosedHypManifold m, M.IsArithmetic → ε < M.injRadius := Iff.rfl

/-- In dimension $1$ ($m = 0$), the bounded-degree injectivity-radius property
`HasArithmeticDegreeInjRadiusBound 0` is equivalent to the open
`ArithmeticShortGeodesicConjecture 0` because every `M : ClosedHypManifold 0` has
finite-dimensional adjoint trace field of degree $1 < 2$. -/
theorem hasArithmeticDegreeInjRadiusBound_zero_iff :
    HasArithmeticDegreeInjRadiusBound 0 ↔ ArithmeticShortGeodesicConjecture 0 := by
  constructor
  · intro h
    obtain ⟨ε, hε, hbound⟩ := h 2 (by decide)
    refine ⟨ε, hε, fun M hA ↦ hbound M hA M.finiteDimensional_adjointTraceField_dim_one ?_⟩
    rw [M.adjointTraceFieldDegree_dim_one]
    decide
  · rintro ⟨ε, hε, hbound⟩ D _
    exact ⟨ε, hε, fun M hA _ _ ↦ hbound M hA⟩

/-- In dimension $1$ ($m = 0$), a uniform positive lower bound on the injectivity radius of closed
arithmetic hyperbolic $1$-manifolds of rank at most $r > 0$ is equivalent to the open
`ArithmeticShortGeodesicConjecture 0`, since every `M : ClosedHypManifold 0` has
`M.rank = 1 ≤ r`. -/
theorem boundedRank_injRadius_zero_iff_shortGeodesicConjecture {r : ℕ} (hr : 0 < r) :
    (∃ ε : ℝ, 0 < ε ∧ ∀ M : ClosedHypManifold 0, M.IsArithmetic → M.rank ≤ r → ε < M.injRadius) ↔
      ArithmeticShortGeodesicConjecture 0 := by
  constructor
  · rintro ⟨ε, hε, hbound⟩
    refine ⟨ε, hε, fun M hA ↦ hbound M hA ?_⟩
    rw [M.rank_dim_one]
    exact hr
  · rintro ⟨ε, hε, hbound⟩
    exact ⟨ε, hε, fun M hA _ ↦ hbound M hA⟩

/-- Non-arithmetic sharpness in dimension $1$ ($m = 0$): without `M.IsArithmetic`, there is no
positive lower bound on the injectivity radius of closed hyperbolic $1$-manifolds of rank at most
$r > 0$. -/
theorem not_exists_injRadius_lower_bound_dim_one {r : ℕ} (hr : 0 < r) :
    ¬ ∃ ε : ℝ, 0 < ε ∧ ∀ M : ClosedHypManifold 0, M.rank ≤ r → ε < M.injRadius := by
  rintro ⟨ε, hε, hbound⟩
  let M : ClosedHypManifold 0 := circleManifold ε hε
  have hMr : M.rank ≤ r := by
    rw [M.rank_dim_one]
    exact hr
  have hinj : M.injRadius = ε / 2 := circleManifold_injRadius ε hε
  linarith [hbound M hMr]

/-- If the open `ArithmeticShortGeodesicConjecture m` fails in dimension $m + 1$, and every finite
rank bound admits a positive injectivity-radius lower bound for arithmetic manifolds, then there
exists a sequence of closed arithmetic hyperbolic $(m + 1)$-manifolds whose injectivity radii tend
to $0$ and whose ranks tend to $+\infty$. -/
theorem exists_seq_injRadius_tendsto_zero_rank_atTop_of_not_shortGeodesicConjecture {m : ℕ}
    (hInjBound : ∀ r : ℕ, 0 < r → ∃ ε : ℝ, 0 < ε ∧
      ∀ M : ClosedHypManifold m, M.IsArithmetic → M.rank ≤ r → ε < M.injRadius)
    (hnot : ¬ ArithmeticShortGeodesicConjecture m) :
    ∃ M : ℕ → ClosedHypManifold m,
      (∀ k : ℕ, (M k).IsArithmetic) ∧
      Tendsto (fun k ↦ (M k).injRadius) atTop (𝓝 0) ∧
      Tendsto (fun k ↦ (M k).rank) atTop atTop := by
  have hall : ∀ k : ℕ, ∃ Mk : ClosedHypManifold m,
      Mk.IsArithmetic ∧ Mk.injRadius ≤ 1 / ((k : ℝ) + 1) := fun k ↦ by
    by_contra hno
    push Not at hno
    exact hnot ⟨1 / ((k : ℝ) + 1), by positivity, hno⟩
  choose M hArith hle using hall
  have htend0 : Tendsto (fun k : ℕ ↦ (M k).injRadius) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
      (fun k ↦ (M k).injRadius_nonneg) hle
    have hinv : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa only [one_div] using hinv
  refine ⟨M, hArith, htend0, Filter.tendsto_atTop_atTop.mpr fun b ↦ ?_⟩
  obtain ⟨ε, hε, hbound⟩ :=
    hInjBound (max b 1) (lt_of_lt_of_le Nat.zero_lt_one (le_max_right b 1))
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp (htend0.eventually (Iio_mem_nhds hε))
  refine ⟨N₀, fun k hk ↦ ?_⟩
  by_contra hlt
  push Not at hlt
  linarith [hN₀ k hk, hbound (M k) (hArith k) (le_trans (le_of_lt hlt) (le_max_left b 1))]

/-! ### 5. Surface-by-Cyclic Holonomy and Bowditch--Maclachlan--Reid Finiteness (`m = 2`) -/

section SurfaceByCyclic

private theorem fg_and_rank_orientable_closed_le (g : ℕ) :
    ∃ hfg : Group.FG (SurfaceGroup.Orientable g 0),
      @Group.rank (SurfaceGroup.Orientable g 0) _ hfg ≤ 2 * g := by
  classical
  let eGen : Fin (2 * g) ≃ SurfaceGroup.OrientableGenerator g 0 :=
    (finCongr (two_mul g)).trans <| finSumFinEquiv.symm.trans
      { toFun := Sum.elim SurfaceGroup.OrientableGenerator.a SurfaceGroup.OrientableGenerator.b
        invFun := fun | .a i => .inl i | .b i => .inr i | .peripheral j => Fin.elim0 j
        left_inv := fun | .inl _ => rfl | .inr _ => rfl
        right_inv := fun | .a _ => rfl | .b _ => rfl | .peripheral j => Fin.elim0 j }
  let S : Finset (SurfaceGroup.Orientable g 0) :=
    Finset.univ.image fun k : Fin (2 * g) ↦ PresentedGroup.of (eGen k)
  have hS_coe : (S : Set (SurfaceGroup.Orientable g 0)) =
      Set.range (PresentedGroup.of :
        SurfaceGroup.OrientableGenerator g 0 → SurfaceGroup.Orientable g 0) := by
    ext x
    simp only [S, Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range]
    exact ⟨fun ⟨k, hk⟩ ↦ ⟨eGen k, hk⟩, fun ⟨y, hy⟩ ↦ ⟨eGen.symm y, by simpa using hy⟩⟩
  have hclosure : Subgroup.closure (S : Set (SurfaceGroup.Orientable g 0)) = ⊤ := by
    rw [hS_coe]
    exact PresentedGroup.closure_range_of _
  have hfg : Group.FG (SurfaceGroup.Orientable g 0) := Group.isMulFG_iff.mpr ⟨S, hclosure⟩
  refine ⟨hfg, ?_⟩
  calc @Group.rank (SurfaceGroup.Orientable g 0) _ hfg
      ≤ S.card := @Group.rank_le _ _ hfg S hclosure
    _ ≤ (Finset.univ : Finset (Fin (2 * g))).card := Finset.card_image_le
    _ = 2 * g := by simp

namespace ClosedHypManifold

/-- A closed hyperbolic $3$-manifold `M : ClosedHypManifold 2` has **surface-by-cyclic holonomy**
of fiber genus `g` if `M.subgroup` is isomorphic to a mapping-torus semidirect product
`FreeByCyclic (SurfaceGroup.Orientable g 0) ψ` for some monodromy automorphism `ψ`. -/
def HasSurfaceByCyclicHolonomy (M : ClosedHypManifold 2) (g : ℕ) : Prop :=
  ∃ ψ : MulAut (SurfaceGroup.Orientable g 0),
    Nonempty (M.subgroup ≃* FreeByCyclic (SurfaceGroup.Orientable g 0) ψ)

theorem hasSurfaceByCyclicHolonomy_def (M : ClosedHypManifold 2) (g : ℕ) :
    M.HasSurfaceByCyclicHolonomy g =
      (∃ ψ : MulAut (SurfaceGroup.Orientable g 0),
        Nonempty (M.subgroup ≃* FreeByCyclic (SurfaceGroup.Orientable g 0) ψ)) := rfl

@[simp, grind =]
theorem hasSurfaceByCyclicHolonomy_iff {M : ClosedHypManifold 2} {g : ℕ} :
    M.HasSurfaceByCyclicHolonomy g ↔
      ∃ ψ : MulAut (SurfaceGroup.Orientable g 0),
        Nonempty (M.subgroup ≃* FreeByCyclic (SurfaceGroup.Orientable g 0) ψ) := Iff.rfl

/-- `HasSurfaceByCyclicHolonomy` is an isometry invariant of closed hyperbolic $3$-manifolds. -/
theorem IsIsometricTo.hasSurfaceByCyclicHolonomy_iff {M N : ClosedHypManifold 2}
    (h : M.IsIsometricTo N) {g : ℕ} :
    M.HasSurfaceByCyclicHolonomy g ↔ N.HasSurfaceByCyclicHolonomy g := by
  refine ⟨fun ⟨ψ, ⟨e⟩⟩ ↦ ⟨ψ, ⟨h.mulEquiv.symm.trans e⟩⟩,
    fun ⟨ψ, ⟨e⟩⟩ ↦ ⟨ψ, ⟨h.mulEquiv.trans e⟩⟩⟩

/-- Every closed hyperbolic $3$-manifold with surface-by-cyclic holonomy of fiber genus `g` has
fundamental-group rank at most `2 * g + 1`. -/
theorem rank_le_two_mul_add_one_of_hasSurfaceByCyclicHolonomy {M : ClosedHypManifold 2} {g : ℕ}
    (h : M.HasSurfaceByCyclicHolonomy g) : M.rank ≤ 2 * g + 1 := by
  obtain ⟨ψ, ⟨e⟩⟩ := h
  obtain ⟨hfgS, hrankS⟩ := fg_and_rank_orientable_closed_le g
  have : Group.FG (SurfaceGroup.Orientable g 0) := hfgS
  rw [M.rank_def, Group.rank_congr e]
  exact (FreeByCyclic.rank_le ψ).trans (Nat.add_le_add_right hrankS 1)

end ClosedHypManifold

/-- **Bowditch--Maclachlan--Reid Cyclic Commensurability Finiteness**
(*Arithmetic hyperbolic surface bundles*, Math. Ann. 302 (1995), Corollary 4.4): for every fiber
genus $g \ge 2$ and degree bound $D > 0$, closed arithmetic hyperbolic $3$-manifolds with
surface-by-cyclic holonomy of genus $g$ and finite-dimensional adjoint trace field of degree $< D$
lie in finitely many cyclic commensurability classes. -/
def HasBowditchMaclachlanReidFiniteness : Prop :=
  ∀ (g D : ℕ), 2 ≤ g → 0 < D → ∃ F : Finset (ClosedHypManifold 2),
    ∀ M : ClosedHypManifold 2, M.IsArithmetic → M.HasSurfaceByCyclicHolonomy g →
      FiniteDimensional ℚ M.adjointTraceField → M.adjointTraceFieldDegree < D →
        ∃ N ∈ F, IsCyclicCommensurable M N

theorem hasBowditchMaclachlanReidFiniteness_def :
    HasBowditchMaclachlanReidFiniteness =
      (∀ (g D : ℕ), 2 ≤ g → 0 < D → ∃ F : Finset (ClosedHypManifold 2),
        ∀ M : ClosedHypManifold 2, M.IsArithmetic → M.HasSurfaceByCyclicHolonomy g →
          FiniteDimensional ℚ M.adjointTraceField → M.adjointTraceFieldDegree < D →
            ∃ N ∈ F, IsCyclicCommensurable M N) := rfl

@[simp, grind =]
theorem hasBowditchMaclachlanReidFiniteness_iff :
    HasBowditchMaclachlanReidFiniteness ↔
      ∀ (g D : ℕ), 2 ≤ g → 0 < D → ∃ F : Finset (ClosedHypManifold 2),
        ∀ M : ClosedHypManifold 2, M.IsArithmetic → M.HasSurfaceByCyclicHolonomy g →
          FiniteDimensional ℚ M.adjointTraceField → M.adjointTraceFieldDegree < D →
            ∃ N ∈ F, IsCyclicCommensurable M N := Iff.rfl

/-- Combining `HasArithmeticMargulisLemma m` with a non-Margulis constant for rank at most $r > 0$
bounds the adjoint trace field degree of every closed arithmetic hyperbolic $(m + 1)$-manifold of
rank at most $r$, while recording finite-dimensionality over $\mathbb{Q}$ and positivity of the
degree. -/
theorem exists_adjointTraceFieldDegree_bound_of_hasArithmeticMargulisLemma {m : ℕ}
    (hMarg : HasArithmeticMargulisLemma m)
    (hNonMarg : ∀ r : ℕ, 0 < r → ∃ δ : ℝ, 0 < δ ∧
      ∀ M : ClosedHypManifold m, M.rank ≤ r → ¬ M.IsMargulisNumber δ)
    {r : ℕ} (hr : 0 < r) :
    ∃ D : ℕ, 0 < D ∧ ∀ M : ClosedHypManifold m, M.IsArithmetic → M.rank ≤ r →
      FiniteDimensional ℚ M.adjointTraceField ∧ 0 < M.adjointTraceFieldDegree ∧
        M.adjointTraceFieldDegree < D := by
  obtain ⟨ε, hε, hM_arith⟩ := hMarg
  obtain ⟨δ, hδ, hM_non⟩ := hNonMarg r hr
  refine ⟨Nat.floor (δ / ε) + 1, Nat.succ_pos _, fun M hA hMr ↦ ?_⟩
  have hM := hM_arith M hA
  have hdeg_pos : 0 < M.adjointTraceFieldDegree :=
    Nat.cast_pos.mp (pos_of_mul_pos_right hM.pos hε.le)
  have hfin : FiniteDimensional ℚ M.adjointTraceField := by
    refine Module.finite_of_finrank_pos ?_
    rw [← M.adjointTraceFieldDegree_eq_finrank]
    exact hdeg_pos
  refine ⟨hfin, hdeg_pos, ?_⟩
  by_contra hge
  push Not at hge
  have hdiv_lt : δ / ε < (M.adjointTraceFieldDegree : ℝ) :=
    lt_of_lt_of_le (by exact_mod_cast Nat.lt_floor_add_one (δ / ε)) (Nat.cast_le.mpr hge)
  have hδ_le : δ ≤ ε * (M.adjointTraceFieldDegree : ℝ) := by
    linarith [(div_lt_iff₀ hε).mp hdiv_lt]
  exact hM_non M hMr (hM.anti hδ hδ_le)

/-- **Cheetham-West--Lee--Miller Finiteness Bridge** (Zevenbergen, Remark 1.8): combining the
dimension-$3$ arithmetic Margulis lemma, a rank-$(2g + 1)$ non-Margulis constant, and
`HasBowditchMaclachlanReidFiniteness` proves that for every genus $g \ge 2$, closed arithmetic
hyperbolic $3$-manifolds with surface-by-cyclic holonomy of genus $g$ have uniformly bounded
adjoint trace field degree and lie in finitely many cyclic commensurability classes. -/
theorem finitely_many_cyclicCommensurable_of_hasSurfaceByCyclicHolonomy
    (hMarg : HasArithmeticMargulisLemma 2)
    (hNonMarg : ∀ r : ℕ, 0 < r → ∃ δ : ℝ, 0 < δ ∧
      ∀ M : ClosedHypManifold 2, M.rank ≤ r → ¬ M.IsMargulisNumber δ)
    (hBMR : HasBowditchMaclachlanReidFiniteness)
    {g : ℕ} (hg : 2 ≤ g) :
    ∃ (D : ℕ) (F : Finset (ClosedHypManifold 2)), 0 < D ∧
      ∀ M : ClosedHypManifold 2, M.IsArithmetic → M.HasSurfaceByCyclicHolonomy g →
        FiniteDimensional ℚ M.adjointTraceField ∧ M.adjointTraceFieldDegree < D ∧
          ∃ N ∈ F, IsCyclicCommensurable M N := by
  obtain ⟨D, hD, hdeg⟩ := exists_adjointTraceFieldDegree_bound_of_hasArithmeticMargulisLemma
    hMarg hNonMarg (r := 2 * g + 1) (Nat.succ_pos _)
  obtain ⟨F, hF⟩ := hBMR g D hg hD
  refine ⟨D, F, hD, fun M hA hSurf ↦ ?_⟩
  obtain ⟨hfin, _, hlt⟩ := hdeg M hA (M.rank_le_two_mul_add_one_of_hasSurfaceByCyclicHolonomy hSurf)
  exact ⟨hfin, hlt, hF M hA hSurf hfin hlt⟩

end SurfaceByCyclic

end TauCeti
