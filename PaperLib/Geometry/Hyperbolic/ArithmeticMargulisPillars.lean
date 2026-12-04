/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Meta.Megatheorem
public import PaperLib.NumberTheory.ArithmeticHyperbolic.ArithmeticMargulis

import Mathlib.Tactic.Linarith

/-!
# Arithmetic Hyperbolic Injectivity-Radius and Fibered Finiteness Pillars

Canonical `megatheorem` declarations for two arithmetic hyperbolic geometry pillars on
`TauCeti.ClosedHypManifold`, together with their unconditional corollaries and standard Lean
axioms base-case and sharpness theorems:

1. **Degree-to-Injectivity-Radius Lower Bound** (Frączyk–Hurtado–Raimbault 2026, Proposition 2.3)
   in dimensions $n = m + 1 \ge 2$ (`1 ≤ m`)—note `1 ≤ m` is sharp because at `m = 0` ($n = 1$)
   the statement is equivalent under standard Lean axioms to the open
   `TauCeti.ArithmeticShortGeodesicConjecture 0`, and `M.IsArithmetic` is sharp because
   non-arithmetic closed hyperbolic $1$-manifolds of degree $1$ have arbitrarily small
   injectivity radius.
2. **Bowditch–Maclachlan–Reid Cyclic Commensurability Finiteness** (1995, Corollary 4.4) for
   closed arithmetic hyperbolic $3$-manifolds with surface-by-cyclic holonomy of genus $g \ge 2$
   and bounded adjoint trace field degree.

## Main results

* Canonical megatheorem pillars:
  * `PaperLib.Hyperbolic.fraczyk_hurtado_raimbault_degreeInjRadiusBound`
  * `PaperLib.Hyperbolic.bowditch_maclachlan_reid_cyclicCommensurability_finiteness`
* Unconditional `@[megatheorem_corollary]` consequences:
  * `PaperLib.Hyperbolic.exists_injRadius_lower_bound_of_adjointTraceFieldDegree_lt`
  * `PaperLib.Hyperbolic.exists_finset_cyclicCommensurable_of_hasSurfaceByCyclicHolonomy`
* Unmarked base-case and sharpness theorems (under standard Lean axioms):
  * `PaperLib.Hyperbolic.pellCircleManifold_arithmeticMargulis_base_case`
  * `PaperLib.Hyperbolic.exists_injRadius_lower_bound_degree_lt_one`
  * `PaperLib.Hyperbolic.exists_finset_cyclicCommensurable_degree_lt_one`
  * `PaperLib.Hyperbolic.hasArithmeticDegreeInjRadiusBound_zero_iff_open_conjecture`
  * `PaperLib.Hyperbolic.not_exists_nonArithmetic_injRadius_bound_dim_one`

## References

* M. Frączyk, S. Hurtado, and J. Raimbault (2026), *Topological complexity of arithmetic locally
  symmetric spaces*, *Invent. Math.* 244(1), 143–164.
* B. H. Bowditch, C. Maclachlan, and A. W. Reid (1995), *Arithmetic hyperbolic surface bundles*,
  *Math. Ann.* 302(1), 31–60 (`10.1007/BF01444486`).
* C. Maclachlan and A. W. Reid (2003), *The Arithmetic of Hyperbolic 3-Manifolds*, Graduate Texts
  in Mathematics 219, Springer-Verlag (`10.1007/978-1-4757-6720-9`).
* T. Gelander (2004), *Homotopy type and volume of locally symmetric manifolds*, *Duke Math. J.*
  124(3), 459–515 (`10.1215/s0012-7094-04-12432-7`).
* D. H. Lehmer (1933), *Factorization of certain cyclotomic functions*, *Ann. of Math.* 34(3),
  461–479 (`10.2307/1968172`).
-/

public section

namespace PaperLib.Hyperbolic

open TauCeti

/-! ### Canonical Megatheorem Pillars -/

section MegatheoremPillars

/-- **Degree-to-Injectivity-Radius Lower Bound** (Frączyk–Hurtado–Raimbault 2026,
Proposition 2.3): in every dimension $n = m + 1 \ge 2$ (`1 ≤ m`), for every degree bound
$D > 0$, there exists $\varepsilon = \varepsilon(m, D) > 0$ such that every closed arithmetic
hyperbolic $(m + 1)$-manifold `M : ClosedHypManifold m` with finite-dimensional adjoint trace
field of degree strictly less than $D$ satisfies $\varepsilon < M.\mathrm{injRadius}$.

Note that at `m = 2`,
`ClosedHypManifold.IsKleinianLift.finrank_invariantTraceField_le_two_mul_uncond`
ensures that bounding `M.adjointTraceFieldDegree < D` bounds the Kleinian invariant trace field
degree `[kΓ : ℚ] < 2 * D`. Moreover, `1 ≤ m` is sharp because at `m = 0` ($n = 1$),
`HasArithmeticDegreeInjRadiusBound 0` is equivalent under standard Lean axioms to the open
`TauCeti.ArithmeticShortGeodesicConjecture 0` (see
`hasArithmeticDegreeInjRadiusBound_zero_iff_open_conjecture`).

Justification: Proving this bound from first principles requires > 5,000 LOC of absent
arithmetic-lattice and algebraic-eigenvalue infrastructure: Borel–Harish-Chandra `ℚ`-form
classification of arithmetic subgroups of `SO⁺(m + 1, 1)` (recovering the invariant trace field
from the real adjoint trace field and proving integrality of traces on a `Γ`-invariant lattice),
Mahler-measure / Lehmer-type height bounds for bounded-degree algebraic units (Gelander 2004;
Frączyk–Hurtado–Raimbault 2026, Proposition 2.3), and the geometric translation from eigenvalue
norms to closed-geodesic injectivity radius. Both `1 ≤ m` and `M.IsArithmetic` are sharp (see
`hasArithmeticDegreeInjRadiusBound_zero_iff_open_conjecture` and
`not_exists_nonArithmetic_injRadius_bound_dim_one`).

Reference:
* M. Frączyk, S. Hurtado, and J. Raimbault (2026), *Topological complexity of arithmetic locally
  symmetric spaces*, *Invent. Math.* 244(1), 143–164, Proposition 2.3. -/
megatheorem fraczyk_hurtado_raimbault_degreeInjRadiusBound {m : ℕ} (hm : 1 ≤ m) :
    HasArithmeticDegreeInjRadiusBound m

/-- **Bowditch–Maclachlan–Reid Cyclic Commensurability Finiteness** (1995, Corollary 4.4): for
every fiber genus $g \ge 2$ and degree bound $D > 0$, there exists a finite set
`F : Finset (ClosedHypManifold 2)` such that every closed arithmetic hyperbolic $3$-manifold `M`
with surface-by-cyclic holonomy of genus $g$ (`M.HasSurfaceByCyclicHolonomy g`) and
finite-dimensional real adjoint trace field of degree strictly less than $D$ is cyclically
commensurable (`IsCyclicCommensurable`) with some `N ∈ F`.

Note that by the unconditional bound (under standard Lean axioms)
`ClosedHypManifold.IsKleinianLift.finrank_invariantTraceField_le_two_mul_uncond`, bounding
`M.adjointTraceFieldDegree < D` automatically bounds the Kleinian invariant trace field degree
`[kΓ : ℚ] < 2 * D` for every Kleinian lift `Γ_SL` of `M`.

Justification: Proving this finiteness theorem from first principles requires > 5,000 LOC of
absent arithmetic Kleinian group and 3-manifold fibration infrastructure: the
Borel–Maclachlan–Reid classification of arithmetic Kleinian lattices via invariant trace fields and
ramified quaternion algebras (discriminant and ramification-set bounds at fixed field degree),
hyperbolic surface-bundle monodromy and Teichmüller dilatation theory for genus `g ≥ 2`, and
Bowditch–Maclachlan–Reid's volume/commensurability finiteness argument (1995, Corollary 4.4).

Reference:
* B. H. Bowditch, C. Maclachlan, and A. W. Reid (1995), *Arithmetic hyperbolic surface bundles*,
  *Math. Ann.* 302(1), 31–60, Corollary 4.4. -/
megatheorem bowditch_maclachlan_reid_cyclicCommensurability_finiteness :
    HasBowditchMaclachlanReidFiniteness

end MegatheoremPillars

/-! ### Unconditional Corollaries -/

section UnconditionalCorollaries

/-- Unpacked uniform injectivity-radius lower bound for closed arithmetic hyperbolic
$(m + 1)$-manifolds ($1 \le m$) with adjoint trace field degree strictly below $D > 0$. -/
@[megatheorem_corollary]
theorem exists_injRadius_lower_bound_of_adjointTraceFieldDegree_lt {m : ℕ} (hm : 1 ≤ m)
    {D : ℕ} (hD : 0 < D) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ M : ClosedHypManifold m, M.IsArithmetic →
      FiniteDimensional ℚ M.adjointTraceField → M.adjointTraceFieldDegree < D →
        ε < M.injRadius :=
  fraczyk_hurtado_raimbault_degreeInjRadiusBound hm D hD

/-- Unpacked Bowditch–Maclachlan–Reid cyclic commensurability finiteness for surface-by-cyclic
closed arithmetic hyperbolic $3$-manifolds of genus $g \ge 2$ and adjoint trace field degree
$< D$. -/
@[megatheorem_corollary]
theorem exists_finset_cyclicCommensurable_of_hasSurfaceByCyclicHolonomy {g D : ℕ} (hg : 2 ≤ g)
    (hD : 0 < D) :
    ∃ F : Finset (ClosedHypManifold 2),
      ∀ M : ClosedHypManifold 2, M.IsArithmetic → M.HasSurfaceByCyclicHolonomy g →
        FiniteDimensional ℚ M.adjointTraceField → M.adjointTraceFieldDegree < D →
          ∃ N ∈ F, IsCyclicCommensurable M N :=
  bowditch_maclachlan_reid_cyclicCommensurability_finiteness g D hg hD

end UnconditionalCorollaries

/-! ### Base Case, Witness, and Hypothesis-Sharpness Theorems (Standard Lean Axioms) -/

section StandardLeanAxiomsSharpness

/-- Standard Lean axioms nontrivial base-case witness for `HasArithmeticMargulisLemma 0`: the
Borel–Margulis arithmetic hyperbolic $1$-manifold `pellCircleManifold` satisfies `IsArithmetic`,
`adjointTraceFieldDegree = 1`, and `IsMargulisNumber (1 * adjointTraceFieldDegree)`. -/
theorem pellCircleManifold_arithmeticMargulis_base_case :
    pellCircleManifold.IsArithmetic ∧
      pellCircleManifold.adjointTraceFieldDegree = 1 ∧
      pellCircleManifold.IsMargulisNumber
        (1 * (pellCircleManifold.adjointTraceFieldDegree : ℝ)) := by
  refine ⟨pellCircleManifold_isArithmetic, pellCircleManifold.adjointTraceFieldDegree_dim_one, ?_⟩
  rw [pellCircleManifold.adjointTraceFieldDegree_dim_one, Nat.cast_one, mul_one]
  exact pellCircleManifold.isMargulisNumber_dim_one zero_lt_one

example :
    pellCircleManifold.IsArithmetic ∧
      FiniteDimensional ℚ pellCircleManifold.adjointTraceField ∧
      pellCircleManifold.adjointTraceFieldDegree < 2 ∧
      0 < pellCircleManifold.injRadius := by
  refine ⟨pellCircleManifold_isArithmetic,
    pellCircleManifold.finiteDimensional_adjointTraceField_dim_one, ?_, ?_⟩
  · rw [pellCircleManifold.adjointTraceFieldDegree_dim_one]
    decide
  · rw [pellCircleManifold_injRadius]
    exact half_pos (Real.arcosh_pos (by norm_num))

/-- Base case (`D = 1`) of `HasArithmeticDegreeInjRadiusBound` under standard Lean axioms in every
dimension `m : ℕ`: since `M.adjointTraceField` is an intermediate field of `ℝ / ℚ` (hence
nontrivial), `FiniteDimensional ℚ M.adjointTraceField` forces `0 < M.adjointTraceFieldDegree`. -/
theorem exists_injRadius_lower_bound_degree_lt_one (m : ℕ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ M : ClosedHypManifold m, M.IsArithmetic →
      FiniteDimensional ℚ M.adjointTraceField → M.adjointTraceFieldDegree < 1 →
        ε < M.injRadius := by
  refine ⟨1, zero_lt_one, fun M _ hfin hlt ↦ ?_⟩
  have hpos : 0 < M.adjointTraceFieldDegree := by
    rw [M.adjointTraceFieldDegree_eq_finrank]
    exact Module.finrank_pos
  omega

/-- Base case (`D = 1`) of `HasBowditchMaclachlanReidFiniteness` under standard Lean axioms for
every genus `g : ℕ`: since `FiniteDimensional ℚ M.adjointTraceField` forces
`0 < M.adjointTraceFieldDegree`, the empty finset witnesses the `D = 1` bound. -/
theorem exists_finset_cyclicCommensurable_degree_lt_one (g : ℕ) :
    ∃ F : Finset (ClosedHypManifold 2),
      ∀ M : ClosedHypManifold 2, M.IsArithmetic → M.HasSurfaceByCyclicHolonomy g →
        FiniteDimensional ℚ M.adjointTraceField → M.adjointTraceFieldDegree < 1 →
          ∃ N ∈ F, IsCyclicCommensurable M N := by
  refine ⟨∅, fun M _ _ hfin hlt ↦ ?_⟩
  have hpos : 0 < M.adjointTraceFieldDegree := by
    rw [M.adjointTraceFieldDegree_eq_finrank]
    exact Module.finrank_pos
  omega

/-- Sharpness (under standard Lean axioms) of `1 ≤ m` in
`fraczyk_hurtado_raimbault_degreeInjRadiusBound`: at dimension $n = 1$ ($m = 0$),
`HasArithmeticDegreeInjRadiusBound 0` is equivalent to the open
`ArithmeticShortGeodesicConjecture 0`. -/
theorem hasArithmeticDegreeInjRadiusBound_zero_iff_open_conjecture :
    HasArithmeticDegreeInjRadiusBound 0 ↔ ArithmeticShortGeodesicConjecture 0 :=
  hasArithmeticDegreeInjRadiusBound_zero_iff

/-- Sharpness (under standard Lean axioms) of `IsArithmetic`: dropping arithmeticity allows closed
hyperbolic $1$-manifolds of rank $1$ and adjoint trace field degree $1$ with arbitrarily small
injectivity radius (witnessed by `circleManifold ε hε`). -/
theorem not_exists_nonArithmetic_injRadius_bound_dim_one :
    ¬ ∃ ε : ℝ, 0 < ε ∧ ∀ M : ClosedHypManifold 0,
      FiniteDimensional ℚ M.adjointTraceField → M.adjointTraceFieldDegree < 2 →
        ε < M.injRadius := by
  rintro ⟨ε, hε, hbound⟩
  let M : ClosedHypManifold 0 := circleManifold ε hε
  have hdeg : M.adjointTraceFieldDegree < 2 := by
    rw [M.adjointTraceFieldDegree_dim_one]; decide
  have hinj := hbound M M.finiteDimensional_adjointTraceField_dim_one hdeg
  rw [circleManifold_injRadius ε hε] at hinj
  linarith

end StandardLeanAxiomsSharpness

end PaperLib.Hyperbolic
