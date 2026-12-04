/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.KTheory.WhiteheadGroup.Basic
public import PaperLib.Meta.Megatheorem
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Manifold.ChartedSpace
public import Mathlib.Topology.Homotopy.Equiv
public import TauCeti.AlgebraicTopology.Cohomology.IntegralCup

import PaperLib.Algebra.KTheory.WhiteheadGroup.Splitting
import PaperLib.LowDimTopology.FourManifold.FourManifoldClassification
import PaperLib.Topology.Manifold.PerelmanGeometrization
import Mathlib.Analysis.Normed.Module.Connected
import TauCeti.AlgebraicTopology.Cohomology.HomotopyInvariance
import TauCeti.AlgebraicTopology.NotSimplyConnected
import TauCeti.AlgebraicTopology.Sphere.SimplyConnected
import TauCeti.AlgebraicTopology.UniversalCover.Circle.NotSimplyConnected

/-!
# High-Dimensional Topological Poincaré Theorem and Unified Poincaré Classification (`n ≥ 3`)

This module develops (under standard Lean axioms) high-dimensional sphere foundations—the Alexander
radial coning homeomorphism on unit closed balls, twisted spheres `Dⁿ ∪_ψ Dⁿ ≃ₜ Sⁿ`, vanishing
of the Whitehead group `Wh(π₁(M, x₀))` for simply connected manifolds, and homotopy-invariance
helpers for simple connectivity and integral cohomology—together with (under standard Lean axioms)
base-case witnesses and hypothesis-sharpness counterexamples, the canonical published `megatheorem`
pillar for the Smale–Stallings–Zeeman–Newman generalized topological Poincaré theorem (`n ≥ 5`),
and the unified topological Poincaré theorem across all dimensions `n ≥ 3` combining Perelman
(`n = 3`), Freedman (`n = 4`), and Smale–Stallings–Zeeman–Newman (`n ≥ 5`).

## Main declarations

- **Alexander radial coning & twisted spheres (under standard Lean axioms)**:
  `PaperLib.Topology.Manifold.radialConeHomeomorph`,
  `PaperLib.Topology.Manifold.twistedSphereRel`,
  `PaperLib.Topology.Manifold.twistedSphereSetoid`,
  `PaperLib.Topology.Manifold.TwistedSphere`,
  `PaperLib.Topology.Manifold.TwistedSphere.mk`,
  `PaperLib.Topology.Manifold.TwistedSphere.equivUntwisted`,
  `PaperLib.Topology.Manifold.TwistedSphere.untwistedHomeomorphSphere`,
  `PaperLib.Topology.Manifold.twistedSphereHomeomorphSphere`,
  `PaperLib.Topology.Manifold.twistedSphere_homeomorph_sphere`.
- **Whitehead vanishing & homotopy-sphere helpers (under standard Lean axioms)**:
  `PaperLib.Topology.Manifold.subsingleton_whiteheadGroup_fundamentalGroup_of_simplyConnectedSpace`,
  `PaperLib.Topology.Manifold.simplyConnectedSpace_of_retract`,
  `PaperLib.Topology.Manifold.simplyConnectedSpace_of_homotopyEquiv_sphere`,
  `PaperLib.Topology.Manifold.integralCohomologyLinearEquivOfHomotopyEquiv`,
  `PaperLib.Topology.Manifold.subsingleton_integralCohomology_two_of_homotopyEquiv_sphere_four`.
- **Base-case (under standard Lean axioms) witnesses & hypothesis-sharpness counterexamples**:
  `PaperLib.Topology.Manifold.nonempty_homeomorph_sphere_self`,
  `PaperLib.Topology.Manifold.nonempty_homotopyEquiv_sphere_self`,
  `PaperLib.Topology.Manifold.isEmpty_homeomorph_euclideanSpace_sphere`,
  `PaperLib.Topology.Manifold.isEmpty_homeomorph_bool_prod_sphere`,
  `PaperLib.Topology.Manifold.not_simplyConnectedSpace_circle_prod`,
  `PaperLib.Topology.Manifold.isEmpty_homotopyEquiv_circle_prod_sphere_sphere`,
  `PaperLib.Topology.Manifold.isEmpty_homeomorph_circle_prod_sphere_sphere`.
- **Canonical `megatheorem` pillar**:
  `PaperLib.Topology.Manifold.smale_newman_poincare_homeomorph`.
- **`@[megatheorem_corollary]` consequences**:
  `PaperLib.Topology.Manifold.smale_newman_poincare_nonempty_homeomorph_between`,
  `PaperLib.Topology.Manifold.topological_poincare_all_dim_ge_three`,
  `PaperLib.Topology.Manifold.topological_poincare_all_dim_ge_three_between`.

## References

- J. W. Alexander, *On the deformation of an n-cell*, Proc. Natl. Acad. Sci. USA **9** (1923),
  406–407.
- S. Smale, *Generalized Poincaré's conjecture in dimensions greater than four*, Ann. of Math.
  **74** (1961), 391–406. DOI: `10.2307/1970239`.
- J. Stallings, *Polyhedral homotopy-spheres*, Bull. Amer. Math. Soc. **66** (1960), 485–488.
- E. C. Zeeman, *The generalized Poincaré conjecture*, Bull. Amer. Math. Soc. **67** (1961), 270.
- M. H. A. Newman, *The engulfing theorem for topological manifolds*, Ann. of Math. **84** (1966),
  555–571. DOI: `10.2307/1970460`.
- R. C. Kirby and L. C. Siebenmann, *Foundational Essays on Topological Manifolds, Smoothings, and
  Triangulations*, Ann. of Math. Stud. **88**, Princeton Univ. Press, 1977.
- C. T. C. Wall, *Surgery on Compact Manifolds*, 2nd ed., Math. Surveys Monogr. **69**, AMS, 1999.
  DOI: `10.1090/surv/069`.
-/

public section

open CategoryTheory Metric Set Topology

universe u v

namespace PaperLib.Topology.Manifold

/-! ### 1. Alexander Radial Coning and Twisted Spheres (under standard Lean axioms) -/

section RadialConing

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma norm_inv_smul_mem_sphere {v : E} (hv : v ≠ 0) :
    ‖v‖⁻¹ • v ∈ sphere (0 : E) 1 := by
  rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr (norm_nonneg v)), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]

private noncomputable def radialConeFun (ψ : sphere (0 : E) 1 → sphere (0 : E) 1)
    (x : closedBall (0 : E) 1) : closedBall (0 : E) 1 := by
  classical
  exact if hx : (x : E) = 0 then
    ⟨0, mem_closedBall_self zero_le_one⟩
  else
    ⟨‖(x : E)‖ • (ψ ⟨‖(x : E)‖⁻¹ • (x : E), norm_inv_smul_mem_sphere hx⟩ : E), by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _),
        norm_eq_of_mem_sphere, mul_one]
      exact mem_closedBall_zero_iff.mp x.2⟩

private lemma radialConeFun_eq_zero {ψ : sphere (0 : E) 1 → sphere (0 : E) 1}
    {x : closedBall (0 : E) 1} (hx : (x : E) = 0) :
    (radialConeFun ψ x : E) = 0 := by
  simp [radialConeFun, hx]

private lemma radialConeFun_eq_smul {ψ : sphere (0 : E) 1 → sphere (0 : E) 1}
    {x : closedBall (0 : E) 1} (hx : (x : E) ≠ 0) :
    (radialConeFun ψ x : E) =
      ‖(x : E)‖ • (ψ ⟨‖(x : E)‖⁻¹ • (x : E), norm_inv_smul_mem_sphere hx⟩ : E) := by
  simp [radialConeFun, hx]

private lemma norm_radialConeFun (ψ : sphere (0 : E) 1 → sphere (0 : E) 1)
    (x : closedBall (0 : E) 1) :
    ‖(radialConeFun ψ x : E)‖ = ‖(x : E)‖ := by
  by_cases hx : (x : E) = 0
  · simp [radialConeFun_eq_zero hx, hx]
  · rw [radialConeFun_eq_smul hx, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (norm_nonneg _), norm_eq_of_mem_sphere, mul_one]

private lemma radialConeFun_of_mem_sphere (ψ : sphere (0 : E) 1 → sphere (0 : E) 1)
    (x : closedBall (0 : E) 1) (hx : (x : E) ∈ sphere 0 1) :
    (radialConeFun ψ x : E) = (ψ ⟨x.1, hx⟩ : E) := by
  have hx0 : (x : E) ≠ 0 := ne_zero_of_mem_unit_sphere ⟨x.1, hx⟩
  have hnorm : ‖(x : E)‖ = 1 := mem_sphere_zero_iff_norm.mp hx
  have hu_eq :
      (⟨‖(x : E)‖⁻¹ • (x : E), norm_inv_smul_mem_sphere hx0⟩ : sphere (0 : E) 1) = ⟨x.1, hx⟩ := by
    ext
    simp [hnorm]
  rw [radialConeFun_eq_smul hx0, hu_eq, hnorm, one_smul]

private lemma radialConeFun_id (x : closedBall (0 : E) 1) :
    radialConeFun id x = x := by
  ext
  by_cases hx : (x : E) = 0
  · rw [radialConeFun_eq_zero hx, hx]
  · rw [radialConeFun_eq_smul hx, id_eq, smul_smul,
      mul_inv_cancel₀ (norm_ne_zero_iff.mpr hx), one_smul]

private lemma radialConeFun_comp (ψ₂ ψ₁ : sphere (0 : E) 1 → sphere (0 : E) 1)
    (x : closedBall (0 : E) 1) :
    radialConeFun (ψ₂ ∘ ψ₁) x = radialConeFun ψ₂ (radialConeFun ψ₁ x) := by
  ext
  by_cases hx : (x : E) = 0
  · have hy : (radialConeFun ψ₁ x : E) = 0 := radialConeFun_eq_zero hx
    rw [radialConeFun_eq_zero hx, radialConeFun_eq_zero hy]
  · have hnorm_y : ‖(radialConeFun ψ₁ x : E)‖ = ‖(x : E)‖ := norm_radialConeFun ψ₁ x
    have hy : (radialConeFun ψ₁ x : E) ≠ 0 := by
      intro h0
      have : ‖(x : E)‖ = 0 := by rw [← hnorm_y, h0, norm_zero]
      exact hx (norm_eq_zero.mp this)
    have hdir :
        (⟨‖(radialConeFun ψ₁ x : E)‖⁻¹ • (radialConeFun ψ₁ x : E),
            norm_inv_smul_mem_sphere hy⟩ : sphere (0 : E) 1) =
          ψ₁ ⟨‖(x : E)‖⁻¹ • (x : E), norm_inv_smul_mem_sphere hx⟩ := by
      ext
      dsimp only
      rw [hnorm_y, radialConeFun_eq_smul hx, smul_smul,
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx), one_smul]
    rw [radialConeFun_eq_smul hx, radialConeFun_eq_smul hy, hdir, hnorm_y, Function.comp_apply]

private lemma continuous_radialConeFun {ψ : sphere (0 : E) 1 → sphere (0 : E) 1}
    (hψ : Continuous ψ) : Continuous (radialConeFun ψ) := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : (x : E) = 0
  · rw [Metric.continuousAt_iff]
    intro ε hε
    refine ⟨ε, hε, fun y hy ↦ ?_⟩
    rw [Subtype.dist_eq, radialConeFun_eq_zero hx, dist_zero_right, norm_radialConeFun]
    simpa [Subtype.dist_eq, hx, dist_zero_right] using hy
  · let U : Set (closedBall (0 : E) 1) := {y | (y : E) ≠ 0}
    have hU : IsOpen U := isOpen_ne.preimage continuous_subtype_val
    have hcontOn : ContinuousOn (radialConeFun ψ) U := by
      rw [continuousOn_iff_continuous_domRestrict]
      have hnorm_ne : ∀ y : U, ‖((y : closedBall (0 : E) 1) : E)‖ ≠ 0 :=
        fun y ↦ norm_ne_zero_iff.mpr y.2
      have hval : Continuous (fun y : U ↦ ((y : closedBall (0 : E) 1) : E)) :=
        continuous_subtype_val.comp continuous_subtype_val
      have hnorm : Continuous (fun y : U ↦ ‖((y : closedBall (0 : E) 1) : E)‖) :=
        hval.norm
      have hdir : Continuous (fun y : U ↦
          (⟨‖((y : closedBall (0 : E) 1) : E)‖⁻¹ • ((y : closedBall (0 : E) 1) : E),
            norm_inv_smul_mem_sphere y.2⟩ : sphere (0 : E) 1)) :=
        Continuous.subtype_mk ((hnorm.inv₀ hnorm_ne).smul hval) _
      have hmap : Continuous (fun y : U ↦
          ‖((y : closedBall (0 : E) 1) : E)‖ •
            (ψ ⟨‖((y : closedBall (0 : E) 1) : E)‖⁻¹ • ((y : closedBall (0 : E) 1) : E),
              norm_inv_smul_mem_sphere y.2⟩ : E)) :=
        hnorm.smul (continuous_subtype_val.comp (hψ.comp hdir))
      refine Continuous.subtype_mk (hmap.congr fun y ↦ ?_) _
      exact (radialConeFun_eq_smul y.2).symm
    exact hcontOn.continuousAt (hU.mem_nhds hx)

/-- **Alexander radial coning homeomorphism**: every self-homeomorphism `ψ` of the unit sphere
`S(E)` extends radially to a self-homeomorphism of the closed unit ball `D(E)` via
`ψ̂(0) = 0` and `ψ̂(x) = ‖x‖ • ψ(x / ‖x‖)` for `x ≠ 0`. -/
noncomputable def radialConeHomeomorph (ψ : sphere (0 : E) 1 ≃ₜ sphere (0 : E) 1) :
    closedBall (0 : E) 1 ≃ₜ closedBall (0 : E) 1 where
  toFun := radialConeFun ψ
  invFun := radialConeFun ψ.symm
  left_inv x := by
    rw [← radialConeFun_comp]
    have hcomp : (⇑ψ.symm : sphere (0 : E) 1 → sphere (0 : E) 1) ∘ ⇑ψ = id := by
      funext u
      exact ψ.symm_apply_apply u
    rw [hcomp, radialConeFun_id]
  right_inv x := by
    rw [← radialConeFun_comp]
    have hcomp : (⇑ψ : sphere (0 : E) 1 → sphere (0 : E) 1) ∘ ⇑ψ.symm = id := by
      funext u
      exact ψ.apply_symm_apply u
    rw [hcomp, radialConeFun_id]
  continuous_toFun := continuous_radialConeFun ψ.continuous
  continuous_invFun := continuous_radialConeFun ψ.symm.continuous

/-- The radial coning extension fixes the origin `0`. -/
@[simp]
theorem radialConeHomeomorph_zero (ψ : sphere (0 : E) 1 ≃ₜ sphere (0 : E) 1) :
    (radialConeHomeomorph ψ ⟨0, mem_closedBall_self zero_le_one⟩ : E) = 0 :=
  radialConeFun_eq_zero rfl

/-- The radial coning extension preserves Euclidean norm everywhere on the closed unit ball. -/
@[simp]
theorem norm_radialConeHomeomorph (ψ : sphere (0 : E) 1 ≃ₜ sphere (0 : E) 1)
    (x : closedBall (0 : E) 1) :
    ‖(radialConeHomeomorph ψ x : E)‖ = ‖(x : E)‖ :=
  norm_radialConeFun ψ x

/-- On the boundary sphere `‖x‖ = 1`, the radial coning extension agrees with `ψ`. -/
theorem radialConeHomeomorph_of_mem_sphere (ψ : sphere (0 : E) 1 ≃ₜ sphere (0 : E) 1)
    (x : closedBall (0 : E) 1) (hx : (x : E) ∈ sphere 0 1) :
    (radialConeHomeomorph ψ x : E) = (ψ ⟨x.1, hx⟩ : E) :=
  radialConeFun_of_mem_sphere ψ x hx

/-- The inverse of `radialConeHomeomorph ψ` is `radialConeHomeomorph ψ.symm`. -/
@[simp]
theorem radialConeHomeomorph_symm (ψ : sphere (0 : E) 1 ≃ₜ sphere (0 : E) 1) :
    (radialConeHomeomorph ψ).symm = radialConeHomeomorph ψ.symm := by
  ext x
  rfl

end RadialConing

section TwistedSpheres

/-- The boundary-gluing equivalence relation on `Bool × Dⁿ` identifying `(false, x)` with
`(true, ψ x)` whenever `x ∈ Sⁿ⁻¹`. -/
@[expose] def twistedSphereRel {n : ℕ}
    (ψ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin n)) 1)
    (p q : Bool × closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) : Prop :=
  p = q ∨
    (p.1 = false ∧ q.1 = true ∧
      ∃ hx : (p.2 : EuclideanSpace ℝ (Fin n)) ∈ sphere 0 1,
        (q.2 : EuclideanSpace ℝ (Fin n)) = (ψ ⟨p.2.1, hx⟩ : EuclideanSpace ℝ (Fin n))) ∨
    (p.1 = true ∧ q.1 = false ∧
      ∃ hy : (q.2 : EuclideanSpace ℝ (Fin n)) ∈ sphere 0 1,
        (p.2 : EuclideanSpace ℝ (Fin n)) = (ψ ⟨q.2.1, hy⟩ : EuclideanSpace ℝ (Fin n)))

/-- Unfolding lemma for `twistedSphereRel`. -/
theorem twistedSphereRel_def {n : ℕ}
    (ψ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin n)) 1)
    (p q : Bool × closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) :
    twistedSphereRel ψ p q =
      (p = q ∨
        (p.1 = false ∧ q.1 = true ∧
          ∃ hx : (p.2 : EuclideanSpace ℝ (Fin n)) ∈ sphere 0 1,
            (q.2 : EuclideanSpace ℝ (Fin n)) = (ψ ⟨p.2.1, hx⟩ : EuclideanSpace ℝ (Fin n))) ∨
        (p.1 = true ∧ q.1 = false ∧
          ∃ hy : (q.2 : EuclideanSpace ℝ (Fin n)) ∈ sphere 0 1,
            (p.2 : EuclideanSpace ℝ (Fin n)) = (ψ ⟨q.2.1, hy⟩ : EuclideanSpace ℝ (Fin n)))) := by
  rfl

/-- The setoid on `Bool × Dⁿ` determined by a boundary gluing homeomorphism `ψ : Sⁿ⁻¹ ≃ₜ Sⁿ⁻¹`. -/
@[expose] def twistedSphereSetoid {n : ℕ}
    (ψ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    Setoid (Bool × closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) where
  r := twistedSphereRel ψ
  iseqv :=
    { refl := fun _ ↦ Or.inl rfl
      symm := by
        rintro p q (rfl | ⟨hp, hq, hx, heq⟩ | ⟨hp, hq, hy, heq⟩)
        · exact Or.inl rfl
        · exact Or.inr (Or.inr ⟨hq, hp, hx, heq⟩)
        · exact Or.inr (Or.inl ⟨hq, hp, hy, heq⟩)
      trans := by
        rintro p q r hpq hqr
        rcases hpq with rfl | ⟨hp, hq, hx, heq1⟩ | ⟨hp, hq, hy, heq1⟩
        · exact hqr
        · rcases hqr with rfl | ⟨hq', _, _, _⟩ | ⟨_, hr, hz, heq2⟩
          · exact Or.inr (Or.inl ⟨hp, hq, hx, heq1⟩)
          · simp [hq] at hq'
          · have hψ : ψ ⟨p.2.1, hx⟩ = ψ ⟨r.2.1, hz⟩ := Subtype.ext (heq1.symm.trans heq2)
            have h2 : p.2 = r.2 := Subtype.ext <|
              congrArg (Subtype.val : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → _)
                (ψ.injective hψ)
            exact Or.inl (Prod.ext (hp.trans hr.symm) h2)
        · rcases hqr with rfl | ⟨_, hr, hz, heq2⟩ | ⟨hq', _, _, _⟩
          · exact Or.inr (Or.inr ⟨hp, hq, hy, heq1⟩)
          · have h2 : p.2 = r.2 := Subtype.ext (heq1.trans heq2.symm)
            exact Or.inl (Prod.ext (hp.trans hr.symm) h2)
          · simp [hq] at hq' }

/-- The **twisted `n`-sphere** `Dⁿ ∪_ψ Dⁿ`, constructed as the canonical quotient of two closed
unit `n`-balls `Bool × Dⁿ` glued along their boundary `Sⁿ⁻¹` by `(false, x) ~ (true, ψ x)`. -/
@[expose] def TwistedSphere {n : ℕ}
    (ψ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    Type :=
  Quotient (twistedSphereSetoid ψ)

namespace TwistedSphere

variable {n : ℕ}
  {ψ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin n)) 1}

/-- The canonical quotient topology on `TwistedSphere ψ`. -/
instance instTopologicalSpace : TopologicalSpace (TwistedSphere ψ) :=
  inferInstanceAs (TopologicalSpace (Quotient (twistedSphereSetoid ψ)))

/-- The quotient projection `Bool × Dⁿ → TwistedSphere ψ`. -/
@[expose] def mk (p : Bool × closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) : TwistedSphere ψ :=
  Quotient.mk (twistedSphereSetoid ψ) p

/-- Equality of quotient classes in `TwistedSphere ψ` holds iff the representatives are related
by `twistedSphereRel ψ`. -/
theorem mk_eq_mk_iff (p q : Bool × closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) :
    mk (ψ := ψ) p = mk (ψ := ψ) q ↔ twistedSphereRel ψ p q :=
  Quotient.eq

/-- On the boundary sphere `Sⁿ⁻¹`, `mk (false, u) = mk (true, ψ u)` in `TwistedSphere ψ`. -/
theorem mk_false_eq_true (u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    mk (ψ := ψ) (false, ⟨u.1, sphere_subset_closedBall u.2⟩) =
      mk (ψ := ψ) (true, ⟨(ψ u).1, sphere_subset_closedBall (ψ u).2⟩) :=
  Quotient.sound (Or.inr (Or.inl ⟨rfl, rfl, u.2, rfl⟩))

/-- The quotient projection `TwistedSphere.mk` is continuous. -/
theorem continuous_mk : Continuous (mk (ψ := ψ)) :=
  continuous_quot_mk

/-- The quotient projection `TwistedSphere.mk` is a quotient map. -/
theorem isQuotientMap_mk : Topology.IsQuotientMap (mk (ψ := ψ)) :=
  isQuotientMap_quotient_mk'

/-- Every twisted `n`-sphere is compact as a quotient of `Bool × Dⁿ`. -/
instance instCompactSpace : CompactSpace (TwistedSphere ψ) :=
  Quotient.compactSpace

private noncomputable def untwistLift (ψ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ≃ₜ
    sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    Bool × closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 →
      Bool × closedBall (0 : EuclideanSpace ℝ (Fin n)) 1
  | (false, x) => (false, radialConeHomeomorph ψ x)
  | (true, x) => (true, x)

private lemma continuous_untwistLift
    (ψ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    Continuous (untwistLift ψ) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨b, x⟩
  have hopen : IsOpen ({b} ×ˢ (Set.univ : Set (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1))) :=
    (isOpen_discrete {b}).prod isOpen_univ
  have hmem : (b, x) ∈ ({b} ×ˢ (Set.univ : Set _)) := ⟨rfl, trivial⟩
  cases b
  · exact (continuous_const.prodMk
      ((radialConeHomeomorph ψ).continuous.comp continuous_snd)).continuousAt.congr
      (Filter.eventually_of_mem (hopen.mem_nhds hmem) fun ⟨b', _⟩ hp ↦ by
        obtain rfl : b' = false := hp.1
        rfl)
  · exact (continuous_const.prodMk continuous_snd).continuousAt.congr
      (Filter.eventually_of_mem (hopen.mem_nhds hmem) fun ⟨b', _⟩ hp ↦ by
        obtain rfl : b' = true := hp.1
        rfl)

private lemma untwistLift_false_eq_true
    (ψ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin n)) 1)
    {x₁ x₂ : closedBall (0 : EuclideanSpace ℝ (Fin n)) 1}
    (hx : (x₁ : EuclideanSpace ℝ (Fin n)) ∈ sphere 0 1)
    (heq : (x₂ : EuclideanSpace ℝ (Fin n)) = (ψ ⟨x₁.1, hx⟩ : EuclideanSpace ℝ (Fin n))) :
    mk (ψ := Homeomorph.refl _) (untwistLift ψ (false, x₁)) =
      mk (ψ := Homeomorph.refl _) (untwistLift ψ (true, x₂)) := by
  apply Quotient.sound
  refine Or.inr (Or.inl ⟨rfl, rfl, ?_, ?_⟩)
  · rw [untwistLift, mem_sphere_zero_iff_norm, norm_radialConeHomeomorph]
    exact mem_sphere_zero_iff_norm.mp hx
  · change (x₂ : EuclideanSpace ℝ (Fin n)) =
      (radialConeHomeomorph ψ x₁ : EuclideanSpace ℝ (Fin n))
    rw [radialConeHomeomorph_of_mem_sphere ψ x₁ hx]
    exact heq

private lemma untwistLift_symm_false_eq_true
    (ψ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin n)) 1)
    {x₁ x₂ : closedBall (0 : EuclideanSpace ℝ (Fin n)) 1}
    (hx : (x₁ : EuclideanSpace ℝ (Fin n)) ∈ sphere 0 1)
    (heq : (x₂ : EuclideanSpace ℝ (Fin n)) = (x₁ : EuclideanSpace ℝ (Fin n))) :
    mk (ψ := ψ) (untwistLift ψ.symm (false, x₁)) =
      mk (ψ := ψ) (untwistLift ψ.symm (true, x₂)) := by
  apply Quotient.sound
  have hmem : (radialConeHomeomorph ψ.symm x₁ : EuclideanSpace ℝ (Fin n)) ∈ sphere 0 1 := by
    rw [mem_sphere_zero_iff_norm, norm_radialConeHomeomorph]
    exact mem_sphere_zero_iff_norm.mp hx
  refine Or.inr (Or.inl ⟨rfl, rfl, hmem, ?_⟩)
  have hsub : (⟨(radialConeHomeomorph ψ.symm x₁ : EuclideanSpace ℝ (Fin n)), hmem⟩ :
      sphere (0 : EuclideanSpace ℝ (Fin n)) 1) = ψ.symm ⟨x₁.1, hx⟩ :=
    Subtype.ext (radialConeHomeomorph_of_mem_sphere ψ.symm x₁ hx)
  change (x₂ : EuclideanSpace ℝ (Fin n)) =
    (ψ ⟨(radialConeHomeomorph ψ.symm x₁ : EuclideanSpace ℝ (Fin n)), hmem⟩ :
      EuclideanSpace ℝ (Fin n))
  rw [hsub, ψ.apply_symm_apply]
  exact heq

/-- **Alexander untwisting homeomorphism**: extending the boundary gluing `ψ` radially on the
`false` hemisphere collapses `TwistedSphere ψ` homeomorphically to the untwisted double
`TwistedSphere (Homeomorph.refl _)`. -/
noncomputable def equivUntwisted
    (ψ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    TwistedSphere ψ ≃ₜ
      TwistedSphere (Homeomorph.refl (sphere (0 : EuclideanSpace ℝ (Fin n)) 1)) where
  toFun := Quotient.lift (fun p ↦ mk (untwistLift ψ p)) <| by
    rintro ⟨b₁, x₁⟩ ⟨b₂, x₂⟩ (h | ⟨hp, hq, hx, heq⟩ | ⟨hp, hq, hy, heq⟩)
    · rw [h]
    · dsimp only at hp hq hx heq; subst hp; subst hq
      exact untwistLift_false_eq_true ψ hx heq
    · dsimp only at hp hq hy heq; subst hp; subst hq
      exact (untwistLift_false_eq_true ψ hy heq).symm
  invFun := Quotient.lift (fun p ↦ mk (ψ := ψ) (untwistLift ψ.symm p)) <| by
    rintro ⟨b₁, x₁⟩ ⟨b₂, x₂⟩ (h | ⟨hp, hq, hx, heq⟩ | ⟨hp, hq, hy, heq⟩)
    · rw [h]
    · dsimp only at hp hq hx heq; subst hp; subst hq
      exact untwistLift_symm_false_eq_true ψ hx heq
    · dsimp only at hp hq hy heq; subst hp; subst hq
      exact (untwistLift_symm_false_eq_true ψ hy heq).symm
  left_inv q := by
    induction q using Quotient.inductionOn with
    | h p =>
      rcases p with ⟨b, x⟩
      cases b
      · change mk (ψ := ψ) (false, radialConeHomeomorph ψ.symm (radialConeHomeomorph ψ x)) =
          mk (ψ := ψ) (false, x)
        rw [← radialConeHomeomorph_symm, (radialConeHomeomorph ψ).symm_apply_apply]
      · rfl
  right_inv q := by
    induction q using Quotient.inductionOn with
    | h p =>
      rcases p with ⟨b, x⟩
      cases b
      · change mk (false, radialConeHomeomorph ψ (radialConeHomeomorph ψ.symm x)) = mk (false, x)
        rw [← radialConeHomeomorph_symm, (radialConeHomeomorph ψ).apply_symm_apply]
      · rfl
  continuous_toFun := (continuous_mk.comp (continuous_untwistLift ψ)).quotient_lift _
  continuous_invFun := (continuous_mk.comp (continuous_untwistLift ψ.symm)).quotient_lift _

private lemma norm_sq_snoc (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    ‖WithLp.toLp 2 (Fin.snoc (α := fun _ ↦ ℝ) x t)‖ ^ 2 = ‖x‖ ^ 2 + t ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc]
  simp [Fin.snoc_castSucc, Fin.snoc_last]

private noncomputable def doubleToSphereRaw (n : ℕ)
    (p : Bool × closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) :
    sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 :=
  ⟨WithLp.toLp 2 (Fin.snoc (α := fun _ ↦ ℝ) (p.2 : EuclideanSpace ℝ (Fin n))
      ((if p.1 then (1 : ℝ) else -1) * Real.sqrt (1 - ‖(p.2 : EuclideanSpace ℝ (Fin n))‖ ^ 2))),
    by
      have hx : ‖(p.2 : EuclideanSpace ℝ (Fin n))‖ ≤ 1 := mem_closedBall_zero_iff.mp p.2.2
      have hnonneg : 0 ≤ 1 - ‖(p.2 : EuclideanSpace ℝ (Fin n))‖ ^ 2 := by
        nlinarith [norm_nonneg p.2.1]
      have hsign : (if p.1 then (1 : ℝ) else -1) ^ 2 = 1 := by cases p.1 <;> norm_num
      have hsq : ‖WithLp.toLp 2 (Fin.snoc (α := fun _ ↦ ℝ) (p.2 : EuclideanSpace ℝ (Fin n))
          ((if p.1 then (1 : ℝ) else -1) *
            Real.sqrt (1 - ‖(p.2 : EuclideanSpace ℝ (Fin n))‖ ^ 2)))‖ ^ 2 = 1 := by
        rw [norm_sq_snoc, mul_pow, hsign, one_mul, Real.sq_sqrt hnonneg]; ring
      rw [mem_sphere_zero_iff_norm]
      nlinarith [norm_nonneg (WithLp.toLp 2 (Fin.snoc (α := fun _ ↦ ℝ)
        (p.2 : EuclideanSpace ℝ (Fin n))
        ((if p.1 then (1 : ℝ) else -1) *
          Real.sqrt (1 - ‖(p.2 : EuclideanSpace ℝ (Fin n))‖ ^ 2))))]⟩

private lemma continuous_doubleToSphereRaw (n : ℕ) : Continuous (doubleToSphereRaw n) := by
  refine Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)) _
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · simp only [Fin.snoc_last]
    exact ((continuous_of_discreteTopology (f := fun b : Bool ↦ if b then (1 : ℝ) else -1)).comp
      continuous_fst).mul (Real.continuous_sqrt.comp (continuous_const.sub
        (((continuous_subtype_val.comp continuous_snd).norm).pow 2)))
  · simp only [Fin.snoc_castSucc]
    exact (EuclideanSpace.proj j).continuous.comp (continuous_subtype_val.comp continuous_snd)

private noncomputable def doubleToSphere (n : ℕ) :
    TwistedSphere (Homeomorph.refl (sphere (0 : EuclideanSpace ℝ (Fin n)) 1)) →
      sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 :=
  Quotient.lift (doubleToSphereRaw n) <| by
    rintro ⟨b₁, x₁⟩ ⟨b₂, x₂⟩ (h | ⟨_, _, hx, heq⟩ | ⟨_, _, hy, heq⟩)
    · rw [h]
    · have hx1 : ‖(x₁ : EuclideanSpace ℝ (Fin n))‖ = 1 := mem_sphere_zero_iff_norm.mp hx
      obtain rfl : x₁ = x₂ := Subtype.ext heq.symm
      ext i; simp [doubleToSphereRaw, hx1]
    · have hy1 : ‖(x₂ : EuclideanSpace ℝ (Fin n))‖ = 1 := mem_sphere_zero_iff_norm.mp hy
      obtain rfl : x₁ = x₂ := Subtype.ext heq
      ext i; simp [doubleToSphereRaw, hy1]

private lemma bijective_doubleToSphere (n : ℕ) : Function.Bijective (doubleToSphere n) := by
  constructor
  · intro q₁ q₂ h
    induction q₁ using Quotient.inductionOn with
    | h p₁ =>
      induction q₂ using Quotient.inductionOn with
      | h p₂ =>
        rcases p₁ with ⟨b₁, x₁⟩; rcases p₂ with ⟨b₂, x₂⟩
        have hval : (doubleToSphereRaw n (b₁, x₁) : EuclideanSpace ℝ (Fin (n + 1))) =
            (doubleToSphereRaw n (b₂, x₂) : EuclideanSpace ℝ (Fin (n + 1))) :=
          congrArg Subtype.val h
        have hx : x₁ = x₂ := by
          ext j
          simpa [doubleToSphereRaw, Fin.snoc_castSucc] using
            congrFun (congrArg WithLp.ofLp hval) j.castSucc
        subst hx
        by_cases hb : b₁ = b₂
        · subst hb; rfl
        · have hlast := congrFun (congrArg WithLp.ofLp hval) (Fin.last n)
          simp only [doubleToSphereRaw, Fin.snoc_last] at hlast
          have hsqrt : Real.sqrt (1 - ‖(x₁ : EuclideanSpace ℝ (Fin n))‖ ^ 2) = 0 := by
            cases b₁ <;> cases b₂
            · exact absurd rfl hb
            · simp only [Bool.false_eq_true, ↓reduceIte] at hlast; linarith
            · simp only [↓reduceIte, Bool.false_eq_true] at hlast; linarith
            · exact absurd rfl hb
          have hle : ‖(x₁ : EuclideanSpace ℝ (Fin n))‖ ≤ 1 := mem_closedBall_zero_iff.mp x₁.2
          have hnonneg : 0 ≤ 1 - ‖(x₁ : EuclideanSpace ℝ (Fin n))‖ ^ 2 := by
            nlinarith [norm_nonneg x₁.1]
          have hsq : 1 - ‖(x₁ : EuclideanSpace ℝ (Fin n))‖ ^ 2 = 0 := by
            have h0 := congrArg (fun r : ℝ ↦ r ^ 2) hsqrt
            simpa [Real.sq_sqrt hnonneg] using h0
          have hmem : (x₁ : EuclideanSpace ℝ (Fin n)) ∈ sphere 0 1 :=
            mem_sphere_zero_iff_norm.mpr (by nlinarith [norm_nonneg x₁.1])
          apply Quotient.sound
          cases b₁ <;> cases b₂
          · exact absurd rfl hb
          · exact Or.inr (Or.inl ⟨rfl, rfl, hmem, rfl⟩)
          · exact Or.inr (Or.inr ⟨rfl, rfl, hmem, rfl⟩)
          · exact absurd rfl hb
  · intro y
    let x : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun i : Fin n ↦ y.1 i.castSucc)
    let t : ℝ := y.1 (Fin.last n)
    have hy_sq : ‖x‖ ^ 2 + t ^ 2 = 1 := by
      have hsnoc : WithLp.toLp 2 (Fin.snoc (α := fun _ ↦ ℝ) x t) = y.1 := by
        ext i
        refine Fin.lastCases (by simp [t, Fin.snoc_last]) (fun j ↦ by simp [x, Fin.snoc_castSucc]) i
      rw [← norm_sq_snoc, hsnoc, norm_eq_of_mem_sphere, one_pow]
    have hx_mem : x ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 := by
      rw [mem_closedBall_zero_iff]; nlinarith [norm_nonneg x, sq_nonneg t]
    have hsqrt : Real.sqrt (1 - ‖x‖ ^ 2) = |t| := by
      rw [show 1 - ‖x‖ ^ 2 = t ^ 2 by linarith, Real.sqrt_sq_eq_abs]
    refine ⟨mk (decide (0 ≤ t), ⟨x, hx_mem⟩), ?_⟩
    ext i
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · simp only [doubleToSphere, mk, Quotient.lift_mk, doubleToSphereRaw, Fin.snoc_last]
      rw [hsqrt]
      by_cases ht : 0 ≤ t
      · simp [ht, abs_of_nonneg ht, t]
      · push Not at ht; simp [not_le.mpr ht, abs_of_neg ht, t]
    · simp only [doubleToSphere, mk, Quotient.lift_mk, doubleToSphereRaw, Fin.snoc_castSucc]; rfl

/-- The untwisted double `Dⁿ ∪_{id} Dⁿ` is homeomorphic to the standard unit sphere `Sⁿ ⊆ ℝⁿ⁺¹`
via the upper/lower hemisphere parametrization `(x, ±√(1 - ‖x‖²))`. -/
noncomputable def untwistedHomeomorphSphere (n : ℕ) :
    TwistedSphere (Homeomorph.refl (sphere (0 : EuclideanSpace ℝ (Fin n)) 1)) ≃ₜ
      sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 :=
  Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective _ (bijective_doubleToSphere n))
    ((continuous_doubleToSphereRaw n).quotient_lift _)

end TwistedSphere

/-- **Alexander coning theorem for twisted spheres**: for every `n : ℕ` and every boundary
homeomorphism `ψ : Sⁿ⁻¹ ≃ₜ Sⁿ⁻¹`, the twisted `n`-sphere `TwistedSphere ψ = Dⁿ ∪_ψ Dⁿ` is
homeomorphic to the standard unit sphere `Sⁿ ⊆ ℝⁿ⁺¹`. -/
noncomputable def twistedSphereHomeomorphSphere {n : ℕ}
    (ψ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    TwistedSphere ψ ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 :=
  (TwistedSphere.equivUntwisted ψ).trans (TwistedSphere.untwistedHomeomorphSphere n)

/-- Base-case (under standard Lean axioms) witness: every twisted `n`-sphere `Dⁿ ∪_ψ Dⁿ` is
homeomorphic to the
standard sphere `Sⁿ ⊆ ℝⁿ⁺¹`. -/
theorem twistedSphere_homeomorph_sphere {n : ℕ}
    (ψ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    Nonempty (TwistedSphere ψ ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :=
  ⟨twistedSphereHomeomorphSphere ψ⟩

end TwistedSpheres

/-! ### 2. Whitehead Vanishing and Homotopy-Sphere Helpers (under standard Lean axioms) -/

section HomotopySphereHelpers

/-- **Whitehead group vanishing for simply connected spaces**: for every simply connected space `M`
and basepoint `x₀ : M`, the Whitehead group `Wh(π₁(M, x₀))` is trivial. -/
theorem subsingleton_whiteheadGroup_fundamentalGroup_of_simplyConnectedSpace
    {M : Type u} [TopologicalSpace M] [SimplyConnectedSpace M] (x₀ : M) :
    Subsingleton (TauCeti.WhiteheadGroup (FundamentalGroup M x₀)) :=
  TauCeti.instSubsingletonWhiteheadGroup (FundamentalGroup M x₀)

/-- Every retract of a simply connected topological space is simply connected. -/
theorem simplyConnectedSpace_of_retract
    {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    [SimplyConnectedSpace Y] (i : C(X, Y)) (r : C(Y, X)) (hri : ∀ x, r (i x) = x) :
    SimplyConnectedSpace X := by
  have hne : Nonempty X := ⟨r (Classical.arbitrary Y)⟩
  have hpc : PathConnectedSpace X :=
    { nonempty := hne
      joined := fun x₁ x₂ ↦ by
        obtain ⟨p⟩ := PathConnectedSpace.joined (i x₁) (i x₂)
        exact ⟨(p.map r.continuous).cast (hri x₁).symm (hri x₂).symm⟩ }
  rw [simply_connected_iff_loops_nullhomotopic]
  refine ⟨hpc, fun x γ ↦ ?_⟩
  have hmap : Path.Homotopic ((γ.map i.continuous).map r.continuous)
      ((Path.refl (i x)).map r.continuous) :=
    (SimplyConnectedSpace.paths_homotopic (γ.map i.continuous) (Path.refl (i x))).map r
  have hγ : ((γ.map i.continuous).map r.continuous).cast (hri x).symm (hri x).symm = γ := by
    ext t
    exact hri (γ t)
  have hrefl :
      ((Path.refl (i x)).map r.continuous).cast (hri x).symm (hri x).symm = Path.refl x := by
    ext _t
    exact hri x
  rw [← hγ, ← hrefl]
  exact hmap.pathCast (hri x).symm (hri x).symm

/-- Every space homotopy equivalent to `Sⁿ` (`n ≥ 2`) is simply connected. -/
theorem simplyConnectedSpace_of_homotopyEquiv_sphere
    {n : ℕ} (hn : 2 ≤ n) {M : Type u} [TopologicalSpace M]
    (hhe : Nonempty (ContinuousMap.HomotopyEquiv M
      (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1))) :
    SimplyConnectedSpace M := by
  obtain ⟨e⟩ := hhe
  have : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :=
    TauCeti.simplyConnectedSpace_sphere_euclideanSpace hn
  exact e.simplyConnectedSpace

/-- A homotopy equivalence `e : X ≃ₕ Y` induces a `ℤ`-linear equivalence on integral singular
cohomology `Hᵏ(Y; ℤ) ≃ₗ[ℤ] Hᵏ(X; ℤ)` in every degree `k`. -/
noncomputable def integralCohomologyLinearEquivOfHomotopyEquiv
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (e : ContinuousMap.HomotopyEquiv X Y) (k : ℕ) :
    (TopCat.of Y).integralCohomology k ≃ₗ[ℤ] (TopCat.of X).integralCohomology k :=
  have : IsIso (TopCat.singularCohomologyMap (R := ModuleCat.of ℤ (ULift.{0} ℤ))
      (k := ℤ) (M := ModuleCat.of ℤ ℤ) (TopCat.ofHom e.toFun) k) :=
    e.isIso_singularCohomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ (ModuleCat.of ℤ ℤ) k
  (asIso (TopCat.singularCohomologyMap (R := ModuleCat.of ℤ (ULift.{0} ℤ))
      (k := ℤ) (M := ModuleCat.of ℤ ℤ) (TopCat.ofHom e.toFun) k)).toLinearEquiv

/-- Every space homotopy equivalent to the `4`-sphere `S⁴` has trivial second integral singular
cohomology `H²(M; ℤ) = 0`. -/
theorem subsingleton_integralCohomology_two_of_homotopyEquiv_sphere_four
    {M : Type} [TopologicalSpace M]
    (e : ContinuousMap.HomotopyEquiv M (sphere (0 : EuclideanSpace ℝ (Fin 5)) 1)) :
    Subsingleton ((TopCat.of M).integralCohomology 2) := by
  have := PaperLib.LowDimTopology.FourManifold.subsingleton_integralCohomology_two_sphere_four
  exact (integralCohomologyLinearEquivOfHomotopyEquiv e 2).symm.toEquiv.subsingleton

end HomotopySphereHelpers

/-! ### 3. Base-Case (under standard Lean axioms) Witnesses and Hypothesis-Sharpness Counterexamples
-/

section BaseCasesAndSharpness

/-- Base-case (under standard Lean axioms) witness: the unit `n`-sphere `Sⁿ` is homeomorphic to
itself. -/
theorem nonempty_homeomorph_sphere_self (n : ℕ) :
    Nonempty (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 ≃ₜ
      sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :=
  ⟨Homeomorph.refl _⟩

/-- Base-case (under standard Lean axioms) witness: the unit `n`-sphere `Sⁿ` is homotopy equivalent
to itself. -/
theorem nonempty_homotopyEquiv_sphere_self (n : ℕ) :
    Nonempty (ContinuousMap.HomotopyEquiv
      (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)
      (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)) :=
  ⟨ContinuousMap.HomotopyEquiv.refl _⟩

/-- **Compactness sharpness (`ℝⁿ`)**: for every `n ≥ 1`, Euclidean space `ℝⁿ` is noncompact and
hence not homeomorphic to `Sⁿ`. -/
theorem isEmpty_homeomorph_euclideanSpace_sphere (n : ℕ) (hn : 1 ≤ n) :
    IsEmpty (EuclideanSpace ℝ (Fin n) ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) := by
  refine ⟨fun e ↦ ?_⟩
  have hne : (EuclideanSpace.single (⟨0, hn⟩ : Fin n) (1 : ℝ)) ≠ 0 := fun h ↦ by
    have h0 : (EuclideanSpace.single (⟨0, hn⟩ : Fin n) (1 : ℝ)) ⟨0, hn⟩ = 0 :=
      congrFun (congrArg WithLp.ofLp h) ⟨0, hn⟩
    simp at h0
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) := ⟨_, 0, hne⟩
  exact not_compactSpace_iff.mpr inferInstance e.symm.compactSpace

/-- **Connectedness sharpness (`Bool × Sⁿ`)**: for every `n ≥ 1`, `Bool × Sⁿ` is disconnected
while `Sⁿ` is connected, so `Bool × Sⁿ` is not homeomorphic to `Sⁿ`. -/
theorem isEmpty_homeomorph_bool_prod_sphere (n : ℕ) (hn : 1 ≤ n) :
    IsEmpty ((Bool × sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) ≃ₜ
      sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) := by
  refine ⟨fun e ↦ ?_⟩
  have hrank : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin (n + 1))) := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    exact_mod_cast (by omega : 1 < n + 1)
  have _ : ConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :=
    isConnected_iff_connectedSpace.mp (isConnected_sphere hrank 0 zero_le_one)
  have _ : ConnectedSpace (Bool × sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :=
    e.symm.surjective.connectedSpace e.symm.continuous
  have hsurj : Function.Surjective
      (Prod.fst : Bool × sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → Bool) :=
    fun b ↦ ⟨(b, Classical.arbitrary _), rfl⟩
  have _ : ConnectedSpace Bool := hsurj.connectedSpace continuous_fst
  have hclopen : IsClopen ({true} : Set Bool) :=
    ⟨isClosed_discrete _, isOpen_discrete _⟩
  have hsub : (Set.univ : Set Bool) ⊆ {true} :=
    (isClopen_iff.mp hclopen).resolve_left (Set.singleton_nonempty true).ne_empty |> fun h ↦ by
      rw [h]
  exact Bool.false_ne_true (hsub (Set.mem_univ false))

/-- For any nonempty space `Y`, the product `Circle × Y` is not simply connected (since `Circle`
is a retract of `Circle × Y`). -/
theorem not_simplyConnectedSpace_circle_prod {Y : Type u} [TopologicalSpace Y] [Nonempty Y] :
    ¬ SimplyConnectedSpace (Circle × Y) := fun _ ↦
  Circle.not_simplyConnectedSpace <|
    simplyConnectedSpace_of_retract
      ⟨fun z ↦ (z, Classical.arbitrary Y), continuous_id.prodMk continuous_const⟩
      ContinuousMap.fst (fun _ ↦ rfl)

/-- **Homotopy-sphere sharpness (`S¹ × Sⁿ⁻¹`)**: for every `n ≥ 2`, the closed `n`-manifold
`Circle × Sⁿ⁻¹` is not simply connected and hence not homotopy equivalent to `Sⁿ`. -/
theorem isEmpty_homotopyEquiv_circle_prod_sphere_sphere (n : ℕ) (hn : 2 ≤ n) :
    IsEmpty (ContinuousMap.HomotopyEquiv
      (Circle × sphere (0 : EuclideanSpace ℝ (Fin n)) 1)
      (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)) := by
  have hne : Nonempty (sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :=
    ⟨⟨EuclideanSpace.single ⟨0, by omega⟩ 1, by simp⟩⟩
  have : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :=
    TauCeti.simplyConnectedSpace_sphere_euclideanSpace hn
  exact TauCeti.isEmpty_homotopyEquiv_of_not_simplyConnectedSpace
    not_simplyConnectedSpace_circle_prod _

/-- **Homotopy-sphere sharpness (`S¹ × Sⁿ⁻¹`, homeomorphism form)**: for every `n ≥ 2`,
`Circle × Sⁿ⁻¹` is not homeomorphic to `Sⁿ`. -/
theorem isEmpty_homeomorph_circle_prod_sphere_sphere (n : ℕ) (hn : 2 ≤ n) :
    IsEmpty ((Circle × sphere (0 : EuclideanSpace ℝ (Fin n)) 1) ≃ₜ
      sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :=
  ⟨fun e ↦ (isEmpty_homotopyEquiv_circle_prod_sphere_sphere n hn).false e.toHomotopyEquiv⟩

end BaseCasesAndSharpness

/-! ### 4. Canonical Smale–Stallings–Zeeman–Newman Megatheorem (`n ≥ 5`) -/

section Megatheorem

/-- **Generalized Topological Poincaré Theorem in dimensions `n ≥ 5`** (Smale 1961,
Ann. of Math. 74, 391–406; Stallings 1960, Bull. Amer. Math. Soc. 66, 485–488;
Zeeman 1961, Bull. Amer. Math. Soc. 67, 270; Newman 1966, Ann. of Math. 84, 555–571):
every closed topological `n`-manifold (`n ≥ 5`) homotopy equivalent to the standard
`n`-sphere `Sⁿ ⊆ ℝⁿ⁺¹` is homeomorphic to `Sⁿ`.

Justification: Requires high-dimensional topological engulfing and handlebody/`h`-cobordism
theory beyond current Mathlib/TauCeti foundations (> 5,000 LOC). -/
megatheorem smale_newman_poincare_homeomorph
    {n : ℕ} (hn : 5 ≤ n)
    {M : Type u} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    (hhe : Nonempty (ContinuousMap.HomotopyEquiv M
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1))) :
    Nonempty (M ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)

end Megatheorem

/-! ### 5. Corollaries and the Unified Topological Poincaré Theorem (`n ≥ 3`) -/

section Corollaries

/-- Any two closed topological `n`-manifolds (`n ≥ 5`) homotopy equivalent to `Sⁿ` are
homeomorphic. -/
@[megatheorem_corollary]
theorem smale_newman_poincare_nonempty_homeomorph_between
    {n : ℕ} (hn : 5 ≤ n)
    {M : Type u} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    {N : Type v} [TopologicalSpace N] [T2Space N] [CompactSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
    (hM : Nonempty (ContinuousMap.HomotopyEquiv M
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)))
    (hN : Nonempty (ContinuousMap.HomotopyEquiv N
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1))) :
    Nonempty (M ≃ₜ N) := by
  obtain ⟨eM⟩ := smale_newman_poincare_homeomorph hn hM
  obtain ⟨eN⟩ := smale_newman_poincare_homeomorph hn hN
  exact ⟨eM.trans eN.symm⟩

/-- **Unified Topological Poincaré Theorem across all dimensions `n ≥ 3`**: combining Perelman
(`n = 3`), Freedman (`n = 4`), and Smale–Stallings–Zeeman–Newman (`n ≥ 5`), every closed
topological `n`-manifold homotopy equivalent to `Sⁿ` is homeomorphic to `Sⁿ`. -/
@[megatheorem_corollary]
theorem topological_poincare_all_dim_ge_three
    {n : ℕ} (hn : 3 ≤ n)
    {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    (hhe : Nonempty (ContinuousMap.HomotopyEquiv M
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1))) :
    Nonempty (M ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) := by
  by_cases h3 : n = 3
  · subst h3
    have : SimplyConnectedSpace M :=
      simplyConnectedSpace_of_homotopyEquiv_sphere (n := 3) (by omega) hhe
    exact PaperLib.Topology.Manifold.perelman_poincare_homeomorph
  · by_cases h4 : n = 4
    · subst h4
      have : SimplyConnectedSpace M :=
        simplyConnectedSpace_of_homotopyEquiv_sphere (n := 4) (by omega) hhe
      obtain ⟨e⟩ := hhe
      exact PaperLib.LowDimTopology.FourManifold.freedman_poincare_homeomorph
        (subsingleton_integralCohomology_two_of_homotopyEquiv_sphere_four e)
    · exact smale_newman_poincare_homeomorph (by omega) hhe

/-- Any two closed topological `n`-manifolds (`n ≥ 3`) homotopy equivalent to `Sⁿ` are
homeomorphic. -/
@[megatheorem_corollary]
theorem topological_poincare_all_dim_ge_three_between
    {n : ℕ} (hn : 3 ≤ n)
    {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    {N : Type} [TopologicalSpace N] [T2Space N] [CompactSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
    (hM : Nonempty (ContinuousMap.HomotopyEquiv M
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)))
    (hN : Nonempty (ContinuousMap.HomotopyEquiv N
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1))) :
    Nonempty (M ≃ₜ N) := by
  obtain ⟨eM⟩ := topological_poincare_all_dim_ge_three hn hM
  obtain ⟨eN⟩ := topological_poincare_all_dim_ge_three hn hN
  exact ⟨eM.trans eN.symm⟩

end Corollaries

end PaperLib.Topology.Manifold
