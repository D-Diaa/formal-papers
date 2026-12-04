/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.GroupTheory.HyperbolicProjectionHierarchy.SurfaceTopology.Defs
public import PaperLib.Topology.SurfaceMappingClass.HyperbolicRealization

/-!
# Bordered and Punctured Surface Euler Invariants and Schottky Doubling

This module develops bordered and punctured surface Euler invariants, pair-of-pants Euler
additivity, and topological Schottky doubling on top of `TopologicalSpace.surfaceComplexity`
(`PaperLib.GroupTheory.HyperbolicProjectionHierarchy.SurfaceTopology.Defs`),
`TauCeti.SurfaceGroup.Orientable.eulerChar` (`TauCeti.GroupTheory.SurfaceGroup.Basic`), and
`TauCeti.UpperHalfPlane.HyperbolicSurface`
(`PaperLib.Topology.SurfaceMappingClass.HyperbolicRealization`), under standard Lean axioms
(`namespace PaperLib.LowDimTopology`):

- **Bordered and punctured Euler invariants**: `borderedEulerChar`
  ($\chi(\Sigma_{g,b}) = 2 - 2g - b$) and `puncturedBorderedEulerChar`
  ($\chi(S_{g,n,b}) = 2 - 2g - n - b$), monotonicity and upper bound $\chi \le 2$, specialization at
  $n = 0$ and $b = 0$, and bridges to `TauCeti.SurfaceGroup.Orientable.eulerChar`.
- **Negative Euler type and modular complexity**: `IsNegativeEulerType`,
  `IsNegativePuncturedEulerType`, non-abelianness of the orientable surface group
  (`IsNegativeEulerType.not_isMulCommutative_orientable`), exhaustive classification of
  non-hyperbolic types (`not_isNegativeEulerType_iff`, `isNegativeEulerType_iff_cases`),
  pair-of-pants Euler decomposition (`pants_count_mul_borderedEulerChar`), and bridges to
  `TopologicalSpace.surfaceComplexity` (`puncturedBorderedEulerChar_add_surfaceComplexity`,
  `isNegativePuncturedEulerType_of_two_le_surfaceComplexity`).
- **Schottky doubling**: `schottkyDoubleGenus` ($g_{\mathrm{double}}(g, b) = 2g + b - 1$), Euler
  doubling identities (`borderedEulerChar_schottkyDouble`,
  `puncturedBorderedEulerChar_schottkyDouble`), genus threshold `two_le_schottkyDoubleGenus_iff`,
  and closed hyperbolic Riemann surface realization `eulerChar_schottkyDoubleSurface`.

## Main definitions

- `PaperLib.LowDimTopology.borderedEulerChar`
- `PaperLib.LowDimTopology.puncturedBorderedEulerChar`
- `PaperLib.LowDimTopology.IsNegativeEulerType`
- `PaperLib.LowDimTopology.IsNegativePuncturedEulerType`
- `PaperLib.LowDimTopology.schottkyDoubleGenus`

## Main results

- `PaperLib.LowDimTopology.borderedEulerChar_eq_orientable_eulerChar`,
  `PaperLib.LowDimTopology.puncturedBorderedEulerChar_eq_orientable_eulerChar`,
  `PaperLib.LowDimTopology.borderedEulerChar_le_borderedEulerChar`,
  `PaperLib.LowDimTopology.puncturedBorderedEulerChar_le_puncturedBorderedEulerChar`
- `PaperLib.LowDimTopology.not_isNegativeEulerType_iff`,
  `PaperLib.LowDimTopology.isNegativeEulerType_iff_cases`,
  `PaperLib.LowDimTopology.IsNegativeEulerType.not_isMulCommutative_orientable`,
  `PaperLib.LowDimTopology.pants_count_mul_borderedEulerChar`,
  `PaperLib.LowDimTopology.puncturedBorderedEulerChar_add_surfaceComplexity`,
  `PaperLib.LowDimTopology.isNegativePuncturedEulerType_of_two_le_surfaceComplexity`
- `PaperLib.LowDimTopology.borderedEulerChar_schottkyDouble`,
  `PaperLib.LowDimTopology.puncturedBorderedEulerChar_schottkyDouble`,
  `PaperLib.LowDimTopology.two_le_schottkyDoubleGenus_iff`,
  `PaperLib.LowDimTopology.eulerChar_schottkyDoubleSurface`

## References

- B. Farb and D. Margalit, *A Primer on Mapping Class Groups*, Princeton Mathematical Series 49,
  Princeton University Press, Princeton, NJ, 2012, Ch. 1 (§§1.1–1.4).
- L. V. Ahlfors and L. Sario, *Riemann Surfaces*, Princeton Mathematical Series 26, Princeton
  University Press, Princeton, NJ, 1960, Ch. II (§3).
- [A. Hatcher, *Algebraic topology*][hatcher02] (2002), Cambridge: Cambridge University Press,
  Ch. 2–3, ISBN 0-521-79540-0, Zbl 1044.55001.

## Tags

Euler characteristic, bordered surface, punctured surface, Schottky double, hyperbolic surface
-/

public section

namespace PaperLib.LowDimTopology

section BorderedAndPuncturedEulerChar

/-- Topological Euler characteristic $\chi(\Sigma_{g,b}) = 2 - 2g - b$ of a compact connected
orientable surface of genus $g$ with $b$ boundary circles. -/
def borderedEulerChar (g b : ℕ) : ℤ :=
  2 - 2 * (g : ℤ) - (b : ℤ)

/-- Definitional unfolding of `PaperLib.LowDimTopology.borderedEulerChar`. -/
theorem borderedEulerChar_def (g b : ℕ) :
    borderedEulerChar g b = 2 - 2 * (g : ℤ) - (b : ℤ) := by
  rfl

/-- Topological Euler characteristic $\chi(S_{g,n,b}) = 2 - 2g - n - b$ of a finite-type connected
orientable surface of genus $g$ with $n$ punctures and $b$ boundary circles. -/
def puncturedBorderedEulerChar (g n b : ℕ) : ℤ :=
  2 - 2 * (g : ℤ) - (n : ℤ) - (b : ℤ)

/-- Definitional unfolding of `PaperLib.LowDimTopology.puncturedBorderedEulerChar`. -/
theorem puncturedBorderedEulerChar_def (g n b : ℕ) :
    puncturedBorderedEulerChar g n b = 2 - 2 * (g : ℤ) - (n : ℤ) - (b : ℤ) := by
  rfl

/-- Specialization of `puncturedBorderedEulerChar` at $n = 0$ punctures recovers
`borderedEulerChar`. -/
@[simp, grind =]
theorem puncturedBorderedEulerChar_zero_punctures (g b : ℕ) :
    puncturedBorderedEulerChar g 0 b = borderedEulerChar g b := by
  simp [puncturedBorderedEulerChar_def, borderedEulerChar_def]

/-- Specialization of `puncturedBorderedEulerChar` at $b = 0$ boundary circles recovers
`borderedEulerChar g n`. -/
@[simp, grind =]
theorem puncturedBorderedEulerChar_zero_boundary (g n : ℕ) :
    puncturedBorderedEulerChar g n 0 = borderedEulerChar g n := by
  simp [puncturedBorderedEulerChar_def, borderedEulerChar_def]

/-- Combined puncture-and-boundary identity
$\chi(S_{g,n,b}) = \chi(\Sigma_{g, n + b})$. -/
theorem puncturedBorderedEulerChar_eq_borderedEulerChar_add (g n b : ℕ) :
    puncturedBorderedEulerChar g n b = borderedEulerChar g (n + b) := by
  rw [puncturedBorderedEulerChar_def, borderedEulerChar_def]
  push_cast
  ring

/-- `borderedEulerChar g b` agrees with `TauCeti.SurfaceGroup.Orientable.eulerChar g b`. -/
theorem borderedEulerChar_eq_orientable_eulerChar (g b : ℕ) :
    borderedEulerChar g b = TauCeti.SurfaceGroup.Orientable.eulerChar g b := by
  rw [borderedEulerChar_def, TauCeti.SurfaceGroup.Orientable.eulerChar_def]

/-- `puncturedBorderedEulerChar g n b` agrees with
`TauCeti.SurfaceGroup.Orientable.eulerChar g (n + b)`. -/
theorem puncturedBorderedEulerChar_eq_orientable_eulerChar (g n b : ℕ) :
    puncturedBorderedEulerChar g n b = TauCeti.SurfaceGroup.Orientable.eulerChar g (n + b) := by
  rw [puncturedBorderedEulerChar_eq_borderedEulerChar_add,
    borderedEulerChar_eq_orientable_eulerChar]

/-- Every compact connected orientable surface satisfies $\chi(\Sigma_{g,b}) \le 2$. -/
theorem borderedEulerChar_le_two (g b : ℕ) : borderedEulerChar g b ≤ 2 := by
  rw [borderedEulerChar_def]
  omega

/-- Every finite-type orientable surface satisfies $\chi(S_{g,n,b}) \le 2$. -/
theorem puncturedBorderedEulerChar_le_two (g n b : ℕ) :
    puncturedBorderedEulerChar g n b ≤ 2 := by
  rw [puncturedBorderedEulerChar_def]
  omega

/-- `borderedEulerChar` is antitone in both genus and boundary-component count. -/
@[gcongr]
theorem borderedEulerChar_le_borderedEulerChar {g₁ g₂ b₁ b₂ : ℕ} (hg : g₁ ≤ g₂) (hb : b₁ ≤ b₂) :
    borderedEulerChar g₂ b₂ ≤ borderedEulerChar g₁ b₁ := by
  rw [borderedEulerChar_def, borderedEulerChar_def]
  omega

/-- `puncturedBorderedEulerChar` is antitone in genus, puncture count, and boundary count. -/
@[gcongr]
theorem puncturedBorderedEulerChar_le_puncturedBorderedEulerChar {g₁ g₂ n₁ n₂ b₁ b₂ : ℕ}
    (hg : g₁ ≤ g₂) (hn : n₁ ≤ n₂) (hb : b₁ ≤ b₂) :
    puncturedBorderedEulerChar g₂ n₂ b₂ ≤ puncturedBorderedEulerChar g₁ n₁ b₁ := by
  rw [puncturedBorderedEulerChar_def, puncturedBorderedEulerChar_def]
  omega

/-- Euler characteristic of the closed sphere $\Sigma_{0,0}$ is $2$. -/
@[simp, grind =]
theorem borderedEulerChar_zero_zero : borderedEulerChar 0 0 = 2 := by rfl

/-- Euler characteristic of the closed disc $\Sigma_{0,1}$ is $1$. -/
@[simp, grind =]
theorem borderedEulerChar_zero_one : borderedEulerChar 0 1 = 1 := by rfl

/-- Euler characteristic of the compact annulus $\Sigma_{0,2}$ is $0$. -/
@[simp, grind =]
theorem borderedEulerChar_zero_two : borderedEulerChar 0 2 = 0 := by rfl

/-- Euler characteristic of the closed two-torus $\Sigma_{1,0}$ is $0$. -/
@[simp, grind =]
theorem borderedEulerChar_one_zero : borderedEulerChar 1 0 = 0 := by rfl

/-- Euler characteristic of a pair of pants $\Sigma_{0,3}$ is $-1$. -/
@[simp, grind =]
theorem borderedEulerChar_zero_three : borderedEulerChar 0 3 = -1 := by rfl

/-- Euler characteristic of the one-holed torus $\Sigma_{1,1}$ is $-1$. -/
@[simp, grind =]
theorem borderedEulerChar_one_one : borderedEulerChar 1 1 = -1 := by rfl

end BorderedAndPuncturedEulerChar

section NegativeEulerTypeAndComplexity

/-- A compact orientable bordered surface type $(g, b)$ is of *negative Euler type* (hyperbolic
type) if $\chi(\Sigma_{g,b}) < 0$. -/
def IsNegativeEulerType (g b : ℕ) : Prop :=
  borderedEulerChar g b < 0

/-- Definitional unfolding of `PaperLib.LowDimTopology.IsNegativeEulerType`. -/
theorem isNegativeEulerType_def (g b : ℕ) :
    IsNegativeEulerType g b = (borderedEulerChar g b < 0) := by
  rfl

/-- Arithmetic characterization of `IsNegativeEulerType`:
$\chi(\Sigma_{g,b}) < 0 \iff 2 < 2g + b$. -/
@[grind =]
theorem isNegativeEulerType_iff (g b : ℕ) :
    IsNegativeEulerType g b ↔ 2 < 2 * g + b := by
  rw [isNegativeEulerType_def, borderedEulerChar_def]
  omega

/-- Strict negativity projection for `IsNegativeEulerType`. -/
theorem IsNegativeEulerType.borderedEulerChar_lt_zero {g b : ℕ} (h : IsNegativeEulerType g b) :
    borderedEulerChar g b < 0 := by
  rwa [isNegativeEulerType_def] at h

/-- Negative Euler type is upward-closed under increasing genus and boundary count. -/
theorem IsNegativeEulerType.mono {g₁ g₂ b₁ b₂ : ℕ} (hg : g₁ ≤ g₂) (hb : b₁ ≤ b₂)
    (h : IsNegativeEulerType g₁ b₁) : IsNegativeEulerType g₂ b₂ := by
  rw [isNegativeEulerType_def]
  exact lt_of_le_of_lt (borderedEulerChar_le_borderedEulerChar hg hb) h.borderedEulerChar_lt_zero

/-- Exhaustive classification of compact orientable bordered surface types failing negative Euler
characteristic: the sphere $(0, 0)$, closed disc $(0, 1)$, compact annulus $(0, 2)$, and closed
two-torus $(1, 0)$. -/
theorem not_isNegativeEulerType_iff (g b : ℕ) :
    ¬ IsNegativeEulerType g b ↔
      (g = 0 ∧ b = 0) ∨ (g = 0 ∧ b = 1) ∨ (g = 0 ∧ b = 2) ∨ (g = 1 ∧ b = 0) := by
  rw [isNegativeEulerType_iff]
  omega

/-- Positive topological trichotomy for hyperbolic bordered surface types: $g \ge 2$, or $g = 1$
with $b \ge 1$, or $g = 0$ with $b \ge 3$. -/
theorem isNegativeEulerType_iff_cases (g b : ℕ) :
    IsNegativeEulerType g b ↔ 2 ≤ g ∨ (g = 1 ∧ 1 ≤ b) ∨ (g = 0 ∧ 3 ≤ b) := by
  rw [isNegativeEulerType_iff]
  omega

/-- Pair-of-pants Euler characteristic decomposition identity: $2g + b - 2$ pairs of pants
$\Sigma_{0,3}$ (each of Euler characteristic $-1$) sum to $\chi(\Sigma_{g,b})$. -/
theorem pants_count_mul_borderedEulerChar (g b : ℕ) :
    (2 * (g : ℤ) + (b : ℤ) - 2) * borderedEulerChar 0 3 = borderedEulerChar g b := by
  rw [borderedEulerChar_zero_three, borderedEulerChar_def]
  ring

/-- The orientable surface group `TauCeti.SurfaceGroup.Orientable g b` of any negative-Euler
bordered type $(g, b)$ is non-abelian. -/
theorem IsNegativeEulerType.not_isMulCommutative_orientable {g b : ℕ}
    (h : IsNegativeEulerType g b) :
    ¬ IsMulCommutative (TauCeti.SurfaceGroup.Orientable g b) := by
  apply TauCeti.SurfaceGroup.Orientable.not_isMulCommutative_of_eulerChar_neg
  rw [← borderedEulerChar_eq_orientable_eulerChar]
  exact h.borderedEulerChar_lt_zero

/-- A punctured-bordered surface type $(g, n, b)$ has negative Euler characteristic if
$\chi(S_{g,n,b}) < 0$. -/
def IsNegativePuncturedEulerType (g n b : ℕ) : Prop :=
  puncturedBorderedEulerChar g n b < 0

/-- Definitional unfolding of `PaperLib.LowDimTopology.IsNegativePuncturedEulerType`. -/
theorem isNegativePuncturedEulerType_def (g n b : ℕ) :
    IsNegativePuncturedEulerType g n b = (puncturedBorderedEulerChar g n b < 0) := by
  rfl

/-- Arithmetic characterization $\chi(S_{g,n,b}) < 0 \iff 2 < 2g + n + b$. -/
@[grind =]
theorem isNegativePuncturedEulerType_iff (g n b : ℕ) :
    IsNegativePuncturedEulerType g n b ↔ 2 < 2 * g + n + b := by
  rw [isNegativePuncturedEulerType_def, puncturedBorderedEulerChar_def]
  omega

/-- Strict negativity projection for `IsNegativePuncturedEulerType`. -/
theorem IsNegativePuncturedEulerType.puncturedBorderedEulerChar_lt_zero {g n b : ℕ}
    (h : IsNegativePuncturedEulerType g n b) : puncturedBorderedEulerChar g n b < 0 := by
  rwa [isNegativePuncturedEulerType_def] at h

/-- Negative punctured Euler type is upward-closed under increasing genus, punctures, and
boundary circles. -/
theorem IsNegativePuncturedEulerType.mono {g₁ g₂ n₁ n₂ b₁ b₂ : ℕ} (hg : g₁ ≤ g₂) (hn : n₁ ≤ n₂)
    (hb : b₁ ≤ b₂) (h : IsNegativePuncturedEulerType g₁ n₁ b₁) :
    IsNegativePuncturedEulerType g₂ n₂ b₂ := by
  rw [isNegativePuncturedEulerType_def]
  exact lt_of_le_of_lt (puncturedBorderedEulerChar_le_puncturedBorderedEulerChar hg hn hb)
    h.puncturedBorderedEulerChar_lt_zero

/-- Equivalence between `IsNegativeEulerType g b` and `IsNegativePuncturedEulerType g 0 b`. -/
theorem isNegativeEulerType_iff_isNegativePuncturedEulerType (g b : ℕ) :
    IsNegativeEulerType g b ↔ IsNegativePuncturedEulerType g 0 b := by
  rw [isNegativeEulerType_iff, isNegativePuncturedEulerType_iff, add_zero]

/-- Adding punctures preserves negative Euler type. -/
theorem IsNegativeEulerType.isNegativePuncturedEulerType {g b : ℕ} (h : IsNegativeEulerType g b)
    (n : ℕ) : IsNegativePuncturedEulerType g n b :=
  ((isNegativeEulerType_iff_isNegativePuncturedEulerType g b).mp h).mono
    le_rfl (Nat.zero_le n) le_rfl

/-- Relation between `puncturedBorderedEulerChar g n b` and upstream
`TopologicalSpace.surfaceComplexity g b n`: $\chi(S_{g,n,b}) + \xi(g, b, n) = g - 1$. -/
theorem puncturedBorderedEulerChar_add_surfaceComplexity (g n b : ℕ) :
    puncturedBorderedEulerChar g n b + TopologicalSpace.surfaceComplexity g b n = (g : ℤ) - 1 := by
  rw [puncturedBorderedEulerChar_def, TopologicalSpace.surfaceComplexity_def]
  ring

/-- Every higher-complexity surface type ($\xi(g, b, n) \ge 2$) has negative punctured-bordered
Euler characteristic. -/
theorem isNegativePuncturedEulerType_of_two_le_surfaceComplexity {g n b : ℕ}
    (h : 2 ≤ TopologicalSpace.surfaceComplexity g b n) : IsNegativePuncturedEulerType g n b := by
  rw [TopologicalSpace.two_le_surfaceComplexity_iff] at h
  rw [isNegativePuncturedEulerType_iff]
  omega

end NegativeEulerTypeAndComplexity

section SchottkyDouble

/-- Genus $g_{\mathrm{double}}(g, b) = 2g + b - 1$ of the closed orientable Schottky double formed
by gluing two oppositely oriented copies of $\Sigma_{g,b}$ ($b \ge 1$) along their $b$ boundary
circles. -/
def schottkyDoubleGenus (g b : ℕ) : ℕ :=
  2 * g + b - 1

/-- Definitional unfolding of `PaperLib.LowDimTopology.schottkyDoubleGenus`. -/
theorem schottkyDoubleGenus_def (g b : ℕ) :
    schottkyDoubleGenus g b = 2 * g + b - 1 := by
  rfl

/-- Exact evaluation of `schottkyDoubleGenus` when $b = k + 1 \ge 1$. -/
@[simp, grind =]
theorem schottkyDoubleGenus_succ (g k : ℕ) :
    schottkyDoubleGenus g (k + 1) = 2 * g + k := by
  rw [schottkyDoubleGenus_def]
  omega

/-- Monotonicity of `schottkyDoubleGenus` in genus and boundary count. -/
@[gcongr]
theorem schottkyDoubleGenus_mono {g₁ g₂ b₁ b₂ : ℕ} (hg : g₁ ≤ g₂) (hb : b₁ ≤ b₂) :
    schottkyDoubleGenus g₁ b₁ ≤ schottkyDoubleGenus g₂ b₂ := by
  rw [schottkyDoubleGenus_def, schottkyDoubleGenus_def]
  omega

/-- Integer cast of `schottkyDoubleGenus g b` when $b \ge 1$ (guarding truncated `ℕ` subtraction).
-/
theorem intCast_schottkyDoubleGenus {g b : ℕ} (hb : 1 ≤ b) :
    (schottkyDoubleGenus g b : ℤ) = 2 * (g : ℤ) + (b : ℤ) - 1 := by
  rw [schottkyDoubleGenus_def]
  omega

/-- **Schottky Double Euler Doubling Identity** (compact case): for every $b \ge 1$, the closed
Schottky double of $\Sigma_{g,b}$ has Euler characteristic $2\,\chi(\Sigma_{g,b})$. -/
theorem borderedEulerChar_schottkyDouble {g b : ℕ} (hb : 1 ≤ b) :
    borderedEulerChar (schottkyDoubleGenus g b) 0 = 2 * borderedEulerChar g b := by
  rw [borderedEulerChar_def, borderedEulerChar_def, intCast_schottkyDoubleGenus hb]
  ring

/-- **Schottky Double Euler Doubling Identity** (punctured-bordered case): for every $b \ge 1$,
doubling $S_{g,n,b}$ across its $b$ boundary circles produces a boundaryless surface of genus
$2g + b - 1$ with $2n$ punctures and Euler characteristic $2\,\chi(S_{g,n,b})$. -/
theorem puncturedBorderedEulerChar_schottkyDouble {g n b : ℕ} (hb : 1 ≤ b) :
    puncturedBorderedEulerChar (schottkyDoubleGenus g b) (2 * n) 0 =
      2 * puncturedBorderedEulerChar g n b := by
  rw [puncturedBorderedEulerChar_def, puncturedBorderedEulerChar_def,
    intCast_schottkyDoubleGenus hb]
  push_cast
  ring

/-- `schottkyDoubleGenus g b` is at least $2$ if and only if $(g, b)$ is of negative Euler type. -/
theorem two_le_schottkyDoubleGenus_iff (g b : ℕ) :
    2 ≤ schottkyDoubleGenus g b ↔ IsNegativeEulerType g b := by
  rw [schottkyDoubleGenus_def, isNegativeEulerType_iff]
  omega

/-- Connecting bordered hyperbolic surfaces to `TauCeti.UpperHalfPlane.HyperbolicSurface`: for any
negative-Euler bordered surface type $(g, b)$ with $b \ge 1$, the closed hyperbolic Riemann surface
realizing its Schottky double has topological Euler characteristic equal to $2\,\chi(\Sigma_{g,b})$
and homological genus equal to `schottkyDoubleGenus g b`. -/
theorem eulerChar_schottkyDoubleSurface {g b : ℕ} (hb : 1 ≤ b) (hneg : IsNegativeEulerType g b) :
    let hg' : 2 ≤ schottkyDoubleGenus g b := (two_le_schottkyDoubleGenus_iff g b).mpr hneg
    TauCeti.eulerChar (TauCeti.UpperHalfPlane.HyperbolicSurface hg') =
        2 * borderedEulerChar g b ∧
      TauCeti.surfaceGenus (TauCeti.UpperHalfPlane.HyperbolicSurface hg') =
        schottkyDoubleGenus g b := by
  intro hg'
  refine ⟨?_, TauCeti.UpperHalfPlane.surfaceGenus_hyperbolicSurface hg'⟩
  rw [TauCeti.UpperHalfPlane.eulerChar_hyperbolicSurface hg',
    ← borderedEulerChar_schottkyDouble hb, borderedEulerChar_def]
  ring

end SchottkyDouble

-- Non-vacuity and sharpness sanity witnesses on non-degenerate bordered types.
example :
    IsNegativeEulerType 1 1 ∧
      schottkyDoubleGenus 1 1 = 2 ∧
      ∀ hg' : 2 ≤ schottkyDoubleGenus 1 1,
        TauCeti.eulerChar (TauCeti.UpperHalfPlane.HyperbolicSurface hg') = -2 ∧
          TauCeti.surfaceGenus (TauCeti.UpperHalfPlane.HyperbolicSurface hg') = 2 := by
  refine ⟨by rw [isNegativeEulerType_iff]; omega, by simp, fun _ ↦ ?_⟩
  simpa using eulerChar_schottkyDoubleSurface (g := 1) (b := 1) le_rfl
    (by rw [isNegativeEulerType_iff]; omega)

example :
    IsNegativeEulerType 0 3 ∧
      ∀ hg' : 2 ≤ schottkyDoubleGenus 0 3,
        TauCeti.eulerChar (TauCeti.UpperHalfPlane.HyperbolicSurface hg') = -2 ∧
          TauCeti.surfaceGenus (TauCeti.UpperHalfPlane.HyperbolicSurface hg') = 2 := by
  refine ⟨by rw [isNegativeEulerType_iff]; omega, fun _ ↦ ?_⟩
  simpa using eulerChar_schottkyDoubleSurface (g := 0) (b := 3) (by omega)
    (by rw [isNegativeEulerType_iff]; omega)

example :
    IsNegativeEulerType 2 2 ∧
      ∀ hg' : 2 ≤ schottkyDoubleGenus 2 2,
        TauCeti.eulerChar (TauCeti.UpperHalfPlane.HyperbolicSurface hg') = -8 ∧
          TauCeti.surfaceGenus (TauCeti.UpperHalfPlane.HyperbolicSurface hg') = 5 := by
  refine ⟨by rw [isNegativeEulerType_iff]; omega, fun _ ↦ ?_⟩
  simpa [borderedEulerChar_def] using eulerChar_schottkyDoubleSurface (g := 2) (b := 2) (by omega)
    (by rw [isNegativeEulerType_iff]; omega)

example : ¬ IsNegativeEulerType 0 2 ∧ schottkyDoubleGenus 0 2 = 1 := by
  refine ⟨?_, ?_⟩
  · rw [not_isNegativeEulerType_iff]
    exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
  · simp

example : borderedEulerChar (schottkyDoubleGenus 0 0) 0 ≠ 2 * borderedEulerChar 0 0 := by
  simp [schottkyDoubleGenus_def]

example :
    IsNegativePuncturedEulerType 0 1 2 ∧ TopologicalSpace.surfaceComplexity 0 2 1 < 2 := by
  rw [isNegativePuncturedEulerType_iff, TopologicalSpace.surfaceComplexity_def]
  omega

end PaperLib.LowDimTopology
