module

public import PaperLib.GroupTheory.Presentation.FuchsianSignature
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.Order.Field
import TauCeti.Algebra.Order.Field.HurwitzTriangle

/-!
# Extended Conway 2-Orbifold Symbols, NEC Euler Characteristics, and Hurwitz Bounds

This module formalizes extended Conway $2$-orbifold (non-Euclidean crystallographic, NEC) symbols
$\sigma = (g, k, b, p; [A_1, \dots, A_r]; [C_1, \dots, C_s])$ encoding handles ($\circ$),
crosscaps ($\times$), geodesic boundaries ($H_i$), punctures ($P_j$), interior gyration cone orders
($A_i$), and mirror boundary components ($\star c_{i,1}\cdots c_{i,n_i}$).

## Main definitions

- `PaperLib.ConwayOrbifoldSymbol`, `PaperLib.ConwayOrbifoldSymbol.IsAdmissible`,
  `PaperLib.ConwayOrbifoldSymbol.IsOrientable`, `PaperLib.ConwayOrbifoldSymbol.HasNoPunctures`,
  `PaperLib.ConwayOrbifoldSymbol.HasNoBoundariesOrPunctures`,
  `PaperLib.ConwayOrbifoldSymbol.HasMirrors`, `PaperLib.ConwayOrbifoldSymbol.conesToPunctures`.
- `PaperLib.ConwayOrbifoldSymbol.coneDefect`, `PaperLib.ConwayOrbifoldSymbol.kaleidoscopeDefect`,
  `PaperLib.ConwayOrbifoldSymbol.orbifoldEulerChar`,
  `PaperLib.FuchsianSignature.toConwayOrbifoldSymbol`.
- `PaperLib.ConwayOrbifoldSymbol.SpaceFormGeometry`,
  `PaperLib.ConwayOrbifoldSymbol.spaceFormGeometry`, `PaperLib.ConwayOrbifoldSymbol.IsHyperbolic`,
  `PaperLib.ConwayOrbifoldSymbol.IsEuclidean`, `PaperLib.ConwayOrbifoldSymbol.IsSpherical`,
  `PaperLib.ConwayOrbifoldSymbol.hyperbolicArea`.
- `PaperLib.ConwayOrbifoldSymbol.star246`, `PaperLib.ConwayOrbifoldSymbol.star237`,
  `PaperLib.ConwayOrbifoldSymbol.star238`, `PaperLib.ConwayOrbifoldSymbol.star2226`,
  `PaperLib.ConwayOrbifoldSymbol.conway237`, `PaperLib.ConwayOrbifoldSymbol.conway246`,
  `PaperLib.ConwayOrbifoldSymbol.conway22222`, `PaperLib.ConwayOrbifoldSymbol.conway2224`,
  `PaperLib.ConwayOrbifoldSymbol.conway2223`, `PaperLib.ConwayOrbifoldSymbol.closedSurface`.
- `PaperLib.ConwayOrbifoldSymbol.standardizeCrosscaps`,
  `PaperLib.ConwayOrbifoldSymbol.boundaryToPureMirror`, `PaperLib.ConwayOrbifoldSymbol.addCone`,
  `PaperLib.ConwayOrbifoldSymbol.addPuncture`.

## Main results

- `PaperLib.FuchsianSignature.orbifoldEulerChar_toConwayOrbifoldSymbol`.
- `PaperLib.ConwayOrbifoldSymbol.tendsto_orbifoldEulerChar_addCone`.
- `PaperLib.ConwayOrbifoldSymbol.orbifoldEulerChar_le_neg_one_div_84`,
  `PaperLib.ConwayOrbifoldSymbol.orbifoldEulerChar_le_neg_one_div_42_of_isOrientable`.
- `PaperLib.ConwayOrbifoldSymbol.not_exists_supergroup_eulerChar_star246_of_three_le`,
  `PaperLib.ConwayOrbifoldSymbol.not_exists_orientable_supergroup_eulerChar_star246`,
  `PaperLib.ConwayOrbifoldSymbol.not_exists_nat_mul_orbifoldEulerChar_star237_eq_star246`,
  `PaperLib.ConwayOrbifoldSymbol.orbifoldEulerChar_eq_neg_one_div_48_iff_perm_star238`.

## References

- J. H. Conway, H. Burgiel, C. Goodman-Strauss, *The Symmetries of Things*, CRC Press, 2008/2016,
  DOI `10.1201/b21368`.
- A. M. Macbeath, *The Classification of Non-Euclidean Plane Crystallographic Groups*, Canad. J.
  Math. 19 (1967), 1192–1205, DOI `10.4153/cjm-1967-108-5`.
- H. S. M. Coxeter, W. O. J. Moser, *Generators and Relations for Discrete Groups*, 4th ed.,
  Springer, 1980, DOI `10.1007/978-3-662-21943-0`.
- P. Scott, *The Geometries of 3-Manifolds*, Bull. London Math. Soc. 15 (1983), 401–487,
  DOI `10.1112/blms/15.5.401`.
-/

public section

namespace PaperLib

section ExtendedConwaySymbolCarrier

/-- Extended Conway $2$-orbifold / NEC signature encoding the topological and singular features of
a finite-area $2$-orbifold: orientable handles ($\circ$), crosscaps ($\times$), non-mirror boundary
components ($H_i$), punctures ($P_j$), interior gyration cone orders ($A_i$), and mirror boundary
components ($\star c_{i,1}\cdots c_{i,n_i}$) with their dihedral corner orders. -/
@[ext]
structure ConwayOrbifoldSymbol where
  /-- Number $g$ of orientable handles ($\circ$). -/
  handles : ℕ
  /-- Number $k$ of crosscaps ($\times$). -/
  crosscaps : ℕ
  /-- Number $b$ of non-mirror geodesic boundary components ($H_i$). -/
  boundaries : ℕ
  /-- Number $p$ of punctures / cusps ($P_j$). -/
  punctures : ℕ
  /-- List $[A_1, \dots, A_r]$ of interior gyration (cone) point orders. -/
  coneOrders : List ℕ
  /-- List $[C_1, \dots, C_s]$ of mirror boundary components (with `[]` a cornerless mirror). -/
  kaleidoscopes : List (List ℕ)

namespace ConwayOrbifoldSymbol

@[simp] lemma mk_handles (g k b p : ℕ) (cones : List ℕ) (kals : List (List ℕ)) :
    (ConwayOrbifoldSymbol.mk g k b p cones kals).handles = g := rfl

@[simp] lemma mk_crosscaps (g k b p : ℕ) (cones : List ℕ) (kals : List (List ℕ)) :
    (ConwayOrbifoldSymbol.mk g k b p cones kals).crosscaps = k := rfl

@[simp] lemma mk_boundaries (g k b p : ℕ) (cones : List ℕ) (kals : List (List ℕ)) :
    (ConwayOrbifoldSymbol.mk g k b p cones kals).boundaries = b := rfl

@[simp] lemma mk_punctures (g k b p : ℕ) (cones : List ℕ) (kals : List (List ℕ)) :
    (ConwayOrbifoldSymbol.mk g k b p cones kals).punctures = p := rfl

@[simp] lemma mk_coneOrders (g k b p : ℕ) (cones : List ℕ) (kals : List (List ℕ)) :
    (ConwayOrbifoldSymbol.mk g k b p cones kals).coneOrders = cones := rfl

@[simp] lemma mk_kaleidoscopes (g k b p : ℕ) (cones : List ℕ) (kals : List (List ℕ)) :
    (ConwayOrbifoldSymbol.mk g k b p cones kals).kaleidoscopes = kals := rfl

/-- Decidable equality on `ConwayOrbifoldSymbol` by comparing all six fields. -/
@[expose, instance_reducible]
def instDecidableEq : DecidableEq ConwayOrbifoldSymbol := fun x y ↦
  decidable_of_iff
    (x.handles = y.handles ∧ x.crosscaps = y.crosscaps ∧ x.boundaries = y.boundaries ∧
      x.punctures = y.punctures ∧ x.coneOrders = y.coneOrders ∧
      x.kaleidoscopes = y.kaleidoscopes)
    ⟨fun ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ ↦
        ConwayOrbifoldSymbol.ext h₁ h₂ h₃ h₄ h₅ h₆,
      fun h ↦ ⟨congrArg _ h, congrArg _ h, congrArg _ h,
        congrArg _ h, congrArg _ h, congrArg _ h⟩⟩

attribute [instance] instDecidableEq

/-- Default `Inhabited` instance on `ConwayOrbifoldSymbol` given by the $2$-sphere. -/
instance instInhabited : Inhabited ConwayOrbifoldSymbol := ⟨⟨0, 0, 0, 0, [], []⟩⟩

/-- Extended Conway $2$-orbifold symbols form a nontrivial type. -/
instance instNontrivial : Nontrivial ConwayOrbifoldSymbol :=
  ⟨⟨0, 0, 0, 0, [], []⟩, ⟨1, 0, 0, 0, [], []⟩, by decide⟩

/-- Mixin class stating that every interior cone order and every mirror corner order is $\ge 2$. -/
class IsAdmissible (σ : ConwayOrbifoldSymbol) : Prop where
  /-- Every interior gyration (cone) order satisfies $m \ge 2$. -/
  two_le_cone : ∀ m ∈ σ.coneOrders, 2 ≤ m
  /-- Every dihedral corner order along every mirror boundary satisfies $m \ge 2$. -/
  two_le_corner : ∀ cyc ∈ σ.kaleidoscopes, ∀ m ∈ cyc, 2 ≤ m

/-- Unfolding characterization of `ConwayOrbifoldSymbol.IsAdmissible`. -/
@[grind =]
theorem isAdmissible_iff (σ : ConwayOrbifoldSymbol) :
    σ.IsAdmissible ↔
      (∀ m ∈ σ.coneOrders, 2 ≤ m) ∧ ∀ cyc ∈ σ.kaleidoscopes, ∀ m ∈ cyc, 2 ≤ m :=
  ⟨fun h ↦ ⟨h.two_le_cone, h.two_le_corner⟩, fun ⟨h₁, h₂⟩ ↦ ⟨h₁, h₂⟩⟩

/-- Decidability of `ConwayOrbifoldSymbol.IsAdmissible`. -/
@[instance_reducible]
def instDecidableIsAdmissible (σ : ConwayOrbifoldSymbol) : Decidable σ.IsAdmissible :=
  decidable_of_iff
    ((∀ m ∈ σ.coneOrders, 2 ≤ m) ∧ ∀ cyc ∈ σ.kaleidoscopes, ∀ m ∈ cyc, 2 ≤ m)
    (isAdmissible_iff σ).symm

attribute [instance] instDecidableIsAdmissible

/-- An extended Conway $2$-orbifold symbol is orientable if it has no crosscaps and no mirrors. -/
def IsOrientable (σ : ConwayOrbifoldSymbol) : Prop :=
  σ.crosscaps = 0 ∧ σ.kaleidoscopes = []

@[simp, grind =]
lemma isOrientable_iff (σ : ConwayOrbifoldSymbol) :
    σ.IsOrientable ↔ σ.crosscaps = 0 ∧ σ.kaleidoscopes = [] := Iff.rfl

/-- Decidability of `ConwayOrbifoldSymbol.IsOrientable`. -/
instance instDecidableIsOrientable (σ : ConwayOrbifoldSymbol) : Decidable σ.IsOrientable :=
  inferInstanceAs (Decidable (σ.crosscaps = 0 ∧ σ.kaleidoscopes = []))

/-- An extended Conway $2$-orbifold symbol has no punctures if `punctures = 0`. -/
def HasNoPunctures (σ : ConwayOrbifoldSymbol) : Prop := σ.punctures = 0

@[simp, grind =]
lemma hasNoPunctures_iff (σ : ConwayOrbifoldSymbol) :
    σ.HasNoPunctures ↔ σ.punctures = 0 := Iff.rfl

/-- Decidability of `ConwayOrbifoldSymbol.HasNoPunctures`. -/
instance instDecidableHasNoPunctures (σ : ConwayOrbifoldSymbol) : Decidable σ.HasNoPunctures :=
  inferInstanceAs (Decidable (σ.punctures = 0))

/-- An extended Conway $2$-orbifold symbol has neither non-mirror boundaries nor punctures. -/
def HasNoBoundariesOrPunctures (σ : ConwayOrbifoldSymbol) : Prop :=
  σ.boundaries = 0 ∧ σ.punctures = 0

@[simp, grind =]
lemma hasNoBoundariesOrPunctures_iff (σ : ConwayOrbifoldSymbol) :
    σ.HasNoBoundariesOrPunctures ↔ σ.boundaries = 0 ∧ σ.punctures = 0 := Iff.rfl

/-- Decidability of `ConwayOrbifoldSymbol.HasNoBoundariesOrPunctures`. -/
instance instDecidableHasNoBoundariesOrPunctures (σ : ConwayOrbifoldSymbol) :
    Decidable σ.HasNoBoundariesOrPunctures :=
  inferInstanceAs (Decidable (σ.boundaries = 0 ∧ σ.punctures = 0))

/-- An extended Conway $2$-orbifold symbol has mirrors if `kaleidoscopes ≠ []`. -/
def HasMirrors (σ : ConwayOrbifoldSymbol) : Prop := σ.kaleidoscopes ≠ []

@[simp, grind =]
lemma hasMirrors_iff (σ : ConwayOrbifoldSymbol) :
    σ.HasMirrors ↔ σ.kaleidoscopes ≠ [] := Iff.rfl

/-- Decidability of `ConwayOrbifoldSymbol.HasMirrors`. -/
instance instDecidableHasMirrors (σ : ConwayOrbifoldSymbol) : Decidable σ.HasMirrors :=
  inferInstanceAs (Decidable (σ.kaleidoscopes ≠ []))

/-- Convert all interior cone points into punctures, representing the regular locus
$O_0 = O \setminus \Sigma$ for mirror-free orbifolds. -/
@[expose]
def conesToPunctures (σ : ConwayOrbifoldSymbol) : ConwayOrbifoldSymbol where
  handles := σ.handles
  crosscaps := σ.crosscaps
  boundaries := σ.boundaries
  punctures := σ.punctures + σ.coneOrders.length
  coneOrders := []
  kaleidoscopes := σ.kaleidoscopes

/-- Definitional unfolding of `ConwayOrbifoldSymbol.conesToPunctures`. -/
lemma conesToPunctures_def (σ : ConwayOrbifoldSymbol) :
    σ.conesToPunctures =
      ⟨σ.handles, σ.crosscaps, σ.boundaries, σ.punctures + σ.coneOrders.length, [],
        σ.kaleidoscopes⟩ := rfl

@[simp, grind =] lemma handles_conesToPunctures (σ : ConwayOrbifoldSymbol) :
    σ.conesToPunctures.handles = σ.handles := rfl

@[simp, grind =] lemma crosscaps_conesToPunctures (σ : ConwayOrbifoldSymbol) :
    σ.conesToPunctures.crosscaps = σ.crosscaps := rfl

@[simp, grind =] lemma boundaries_conesToPunctures (σ : ConwayOrbifoldSymbol) :
    σ.conesToPunctures.boundaries = σ.boundaries := rfl

@[simp, grind =] lemma punctures_conesToPunctures (σ : ConwayOrbifoldSymbol) :
    σ.conesToPunctures.punctures = σ.punctures + σ.coneOrders.length := rfl

@[simp, grind =] lemma coneOrders_conesToPunctures (σ : ConwayOrbifoldSymbol) :
    σ.conesToPunctures.coneOrders = [] := rfl

@[simp, grind =] lemma kaleidoscopes_conesToPunctures (σ : ConwayOrbifoldSymbol) :
    σ.conesToPunctures.kaleidoscopes = σ.kaleidoscopes := rfl

end ConwayOrbifoldSymbol

end ExtendedConwaySymbolCarrier

section EulerCharacteristicAndGeometry

namespace ConwayOrbifoldSymbol

/-- Totalized-value safe rational cone defect $1 - 1/m \in \mathbb{Q}$ for $m \ge 2$, guarded to
return $0$ for $m < 2$. -/
def coneDefect (m : ℕ) : ℚ := if m < 2 then 0 else 1 - 1 / (m : ℚ)

/-- Definitional unfolding of `ConwayOrbifoldSymbol.coneDefect`. -/
lemma coneDefect_def (m : ℕ) :
    coneDefect m = if m < 2 then 0 else 1 - 1 / (m : ℚ) := by
  rw [coneDefect]

lemma coneDefect_of_lt_two {m : ℕ} (hm : m < 2) : coneDefect m = 0 := by
  simp [coneDefect_def, hm]

@[simp, grind =] lemma coneDefect_zero : coneDefect 0 = 0 := by simp [coneDefect_def]

@[simp, grind =] lemma coneDefect_one : coneDefect 1 = 0 := by simp [coneDefect_def]

@[simp, grind =] lemma coneDefect_two : coneDefect 2 = 1 / 2 := by norm_num [coneDefect_def]

@[grind =]
lemma coneDefect_of_two_le {m : ℕ} (hm : 2 ≤ m) : coneDefect m = 1 - 1 / (m : ℚ) := by
  simp [coneDefect_def, not_lt.mpr hm]

/-- On admissible orders $m \ge 2$, `coneDefect m` agrees with
`PaperLib.FuchsianSignature.ramificationDefect m`. -/
theorem coneDefect_eq_ramificationDefect {m : ℕ} (hm : 2 ≤ m) :
    coneDefect m = PaperLib.FuchsianSignature.ramificationDefect m := by
  rw [coneDefect_of_two_le hm,
    PaperLib.FuchsianSignature.ramificationDefect_of_ne_zero (by omega)]

/-- Every $m \in \mathbb{N}$ has `0 ≤ coneDefect m`. -/
theorem coneDefect_nonneg (m : ℕ) : (0 : ℚ) ≤ coneDefect m := by
  by_cases hm : m < 2
  · rw [coneDefect_of_lt_two hm]
  · rw [coneDefect_of_two_le (not_lt.mp hm)]
    have hm1 : (1 : ℚ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
    have hdiv : (1 : ℚ) / m ≤ 1 := by simpa using one_div_le_one_div_of_le zero_lt_one hm1
    linarith

/-- Every $m \ge 2$ satisfies `1 / 2 ≤ coneDefect m`. -/
theorem one_div_two_le_coneDefect {m : ℕ} (hm : 2 ≤ m) : (1 : ℚ) / 2 ≤ coneDefect m := by
  rw [coneDefect_eq_ramificationDefect hm]
  exact PaperLib.FuchsianSignature.one_div_two_le_ramificationDefect hm

/-- Every $m \in \mathbb{N}$ satisfies `coneDefect m < 1`. -/
theorem coneDefect_lt_one (m : ℕ) : coneDefect m < 1 := by
  by_cases hm : m < 2
  · rw [coneDefect_of_lt_two hm]; norm_num
  · rw [coneDefect_eq_ramificationDefect (not_lt.mp hm)]
    exact PaperLib.FuchsianSignature.ramificationDefect_lt_one (by omega)

/-- Monotonicity of `coneDefect` on admissible orders $2 \le m_1 \le m_2$. -/
theorem coneDefect_mono {m₁ m₂ : ℕ} (hm₁ : 2 ≤ m₁) (hle : m₁ ≤ m₂) :
    coneDefect m₁ ≤ coneDefect m₂ := by
  rw [coneDefect_eq_ramificationDefect hm₁, coneDefect_eq_ramificationDefect (le_trans hm₁ hle)]
  exact PaperLib.FuchsianSignature.ramificationDefect_mono (by omega) hle

/-- Rational Euler-characteristic cost $1 + \frac{1}{2} \sum_{m \in C} \mathrm{coneDefect}(m)$ of
a mirror boundary component with dihedral corner list $C$. -/
def kaleidoscopeDefect (corners : List ℕ) : ℚ :=
  1 + (1 / 2 : ℚ) * (corners.map coneDefect).sum

/-- Definitional unfolding of `ConwayOrbifoldSymbol.kaleidoscopeDefect`. -/
lemma kaleidoscopeDefect_def (corners : List ℕ) :
    kaleidoscopeDefect corners = 1 + (1 / 2 : ℚ) * (corners.map coneDefect).sum := by
  rw [kaleidoscopeDefect]

@[simp, grind =] lemma kaleidoscopeDefect_nil : kaleidoscopeDefect [] = 1 := by
  simp [kaleidoscopeDefect_def]

/-- Every mirror boundary component has kaleidoscope defect at least $1$. -/
theorem one_le_kaleidoscopeDefect (corners : List ℕ) :
    (1 : ℚ) ≤ kaleidoscopeDefect corners := by
  rw [kaleidoscopeDefect_def]
  have hsum : (0 : ℚ) ≤ (corners.map coneDefect).sum :=
    List.sum_nonneg fun x hx ↦ by
      obtain ⟨m, _, rfl⟩ := List.mem_map.mp hx
      exact coneDefect_nonneg m
  linarith

/-- Generalized rational orbifold Euler characteristic of an extended Conway $2$-orbifold symbol:
$$\chi_{\mathrm{orb}}(\sigma) = 2 - 2g - k - b - p - \sum_{m \in \mathrm{cones}} \delta(m)
  - \sum_{C \in \mathrm{kaleidoscopes}} \left(1 + \frac{1}{2} \sum_{m \in C} \delta(m)\right),$$
where $\delta(m) = \mathrm{coneDefect}(m)$. -/
def orbifoldEulerChar (σ : ConwayOrbifoldSymbol) : ℚ :=
  2 - 2 * (σ.handles : ℚ) - (σ.crosscaps : ℚ) - (σ.boundaries : ℚ) - (σ.punctures : ℚ) -
    (σ.coneOrders.map coneDefect).sum - (σ.kaleidoscopes.map kaleidoscopeDefect).sum

/-- Definitional unfolding of `ConwayOrbifoldSymbol.orbifoldEulerChar`. -/
lemma orbifoldEulerChar_def (σ : ConwayOrbifoldSymbol) :
    σ.orbifoldEulerChar =
      2 - 2 * (σ.handles : ℚ) - (σ.crosscaps : ℚ) - (σ.boundaries : ℚ) -
        (σ.punctures : ℚ) - (σ.coneOrders.map coneDefect).sum -
        (σ.kaleidoscopes.map kaleidoscopeDefect).sum := by
  rw [orbifoldEulerChar]

end ConwayOrbifoldSymbol

namespace FuchsianSignature

/-- Embed a cocompact Fuchsian signature $(g_0; [m_1, \dots, m_r])$ into `ConwayOrbifoldSymbol`. -/
@[expose]
def toConwayOrbifoldSymbol (σ : PaperLib.FuchsianSignature) :
    ConwayOrbifoldSymbol :=
  ⟨σ.orbitGenus, 0, 0, 0, σ.branchPeriods, []⟩

/-- Definitional unfolding of `PaperLib.FuchsianSignature.toConwayOrbifoldSymbol`. -/
lemma toConwayOrbifoldSymbol_def (σ : PaperLib.FuchsianSignature) :
    σ.toConwayOrbifoldSymbol = ⟨σ.orbitGenus, 0, 0, 0, σ.branchPeriods, []⟩ := rfl

@[simp, grind =]
lemma handles_toConwayOrbifoldSymbol (σ : PaperLib.FuchsianSignature) :
    σ.toConwayOrbifoldSymbol.handles = σ.orbitGenus := rfl

@[simp, grind =]
lemma crosscaps_toConwayOrbifoldSymbol (σ : PaperLib.FuchsianSignature) :
    σ.toConwayOrbifoldSymbol.crosscaps = 0 := rfl

@[simp, grind =]
lemma boundaries_toConwayOrbifoldSymbol (σ : PaperLib.FuchsianSignature) :
    σ.toConwayOrbifoldSymbol.boundaries = 0 := rfl

@[simp, grind =]
lemma punctures_toConwayOrbifoldSymbol (σ : PaperLib.FuchsianSignature) :
    σ.toConwayOrbifoldSymbol.punctures = 0 := rfl

@[simp, grind =]
lemma coneOrders_toConwayOrbifoldSymbol (σ : PaperLib.FuchsianSignature) :
    σ.toConwayOrbifoldSymbol.coneOrders = σ.branchPeriods := rfl

@[simp, grind =]
lemma kaleidoscopes_toConwayOrbifoldSymbol (σ : PaperLib.FuchsianSignature) :
    σ.toConwayOrbifoldSymbol.kaleidoscopes = [] := rfl

/-- An ordered cocompact Fuchsian signature embeds as an admissible extended Conway symbol. -/
instance instIsAdmissibleToConwayOrbifoldSymbol (σ : PaperLib.FuchsianSignature)
    [hσ : σ.IsOrdered] : σ.toConwayOrbifoldSymbol.IsAdmissible where
  two_le_cone := hσ.two_le_mem
  two_le_corner _ h := nomatch h

/-- For any Fuchsian signature whose branch periods are all $\ge 2$, the generalized orbifold
Euler characteristic of `σ.toConwayOrbifoldSymbol` agrees with
`PaperLib.FuchsianSignature.orbifoldEulerChar σ`. -/
theorem orbifoldEulerChar_toConwayOrbifoldSymbol
    (σ : PaperLib.FuchsianSignature) (h : ∀ m ∈ σ.branchPeriods, 2 ≤ m) :
    σ.toConwayOrbifoldSymbol.orbifoldEulerChar = σ.orbifoldEulerChar := by
  rw [ConwayOrbifoldSymbol.orbifoldEulerChar_def, orbifoldEulerChar_def, eulerMeasure_def]
  simp only [handles_toConwayOrbifoldSymbol, crosscaps_toConwayOrbifoldSymbol,
    boundaries_toConwayOrbifoldSymbol, punctures_toConwayOrbifoldSymbol,
    coneOrders_toConwayOrbifoldSymbol, kaleidoscopes_toConwayOrbifoldSymbol,
    Nat.cast_zero, sub_zero, List.map_nil, List.sum_nil]
  rw [List.map_congr_left fun m hm ↦ ConwayOrbifoldSymbol.coneDefect_eq_ramificationDefect (h m hm)]
  ring

end FuchsianSignature

namespace ConwayOrbifoldSymbol

/-- The three constant-curvature $2$-dimensional space-form geometries: spherical ($\mathbb{S}^2$),
Euclidean ($\mathbb{E}^2$), and hyperbolic ($\mathbb{H}^2$). -/
inductive SpaceFormGeometry : Type
  /-- Positive constant curvature ($\mathbb{S}^2$, $\chi_{\mathrm{orb}} > 0$). -/
  | spherical : SpaceFormGeometry
  /-- Zero constant curvature ($\mathbb{E}^2$, $\chi_{\mathrm{orb}} = 0$). -/
  | euclidean : SpaceFormGeometry
  /-- Negative constant curvature ($\mathbb{H}^2$, $\chi_{\mathrm{orb}} < 0$). -/
  | hyperbolic : SpaceFormGeometry
  deriving DecidableEq, Repr

/-- `SpaceFormGeometry` is nontrivial. -/
instance SpaceFormGeometry.instNontrivial : Nontrivial SpaceFormGeometry :=
  ⟨.spherical, .hyperbolic, by decide⟩

/-- The constant-curvature $2$-dimensional space-form geometry determined by the sign of
`σ.orbifoldEulerChar`. -/
def spaceFormGeometry (σ : ConwayOrbifoldSymbol) : SpaceFormGeometry :=
  if 0 < σ.orbifoldEulerChar then .spherical
  else if σ.orbifoldEulerChar = 0 then .euclidean
  else .hyperbolic

/-- Definitional unfolding of `ConwayOrbifoldSymbol.spaceFormGeometry`. -/
lemma spaceFormGeometry_def (σ : ConwayOrbifoldSymbol) :
    σ.spaceFormGeometry =
      if 0 < σ.orbifoldEulerChar then .spherical
      else if σ.orbifoldEulerChar = 0 then .euclidean
      else .hyperbolic := by
  rw [spaceFormGeometry]

/-- An extended Conway $2$-orbifold symbol is hyperbolic if $\chi_{\mathrm{orb}}(\sigma) < 0$. -/
def IsHyperbolic (σ : ConwayOrbifoldSymbol) : Prop := σ.orbifoldEulerChar < 0

@[simp, grind =] lemma isHyperbolic_iff (σ : ConwayOrbifoldSymbol) :
    σ.IsHyperbolic ↔ σ.orbifoldEulerChar < 0 := Iff.rfl

/-- Decidability of `ConwayOrbifoldSymbol.IsHyperbolic`. -/
instance instDecidableIsHyperbolic (σ : ConwayOrbifoldSymbol) : Decidable σ.IsHyperbolic :=
  inferInstanceAs (Decidable (σ.orbifoldEulerChar < 0))

/-- An extended Conway $2$-orbifold symbol is Euclidean if $\chi_{\mathrm{orb}}(\sigma) = 0$. -/
def IsEuclidean (σ : ConwayOrbifoldSymbol) : Prop := σ.orbifoldEulerChar = 0

@[simp, grind =] lemma isEuclidean_iff (σ : ConwayOrbifoldSymbol) :
    σ.IsEuclidean ↔ σ.orbifoldEulerChar = 0 := Iff.rfl

/-- Decidability of `ConwayOrbifoldSymbol.IsEuclidean`. -/
instance instDecidableIsEuclidean (σ : ConwayOrbifoldSymbol) : Decidable σ.IsEuclidean :=
  inferInstanceAs (Decidable (σ.orbifoldEulerChar = 0))

/-- An extended Conway $2$-orbifold symbol is spherical if $\chi_{\mathrm{orb}}(\sigma) > 0$. -/
def IsSpherical (σ : ConwayOrbifoldSymbol) : Prop := 0 < σ.orbifoldEulerChar

@[simp, grind =] lemma isSpherical_iff (σ : ConwayOrbifoldSymbol) :
    σ.IsSpherical ↔ 0 < σ.orbifoldEulerChar := Iff.rfl

/-- Decidability of `ConwayOrbifoldSymbol.IsSpherical`. -/
instance instDecidableIsSpherical (σ : ConwayOrbifoldSymbol) : Decidable σ.IsSpherical :=
  inferInstanceAs (Decidable (0 < σ.orbifoldEulerChar))

@[simp, grind =]
theorem spaceFormGeometry_eq_spherical_iff (σ : ConwayOrbifoldSymbol) :
    σ.spaceFormGeometry = .spherical ↔ σ.IsSpherical := by
  rw [spaceFormGeometry_def, isSpherical_iff]
  split_ifs with hpos heq <;> simp [hpos]

@[simp, grind =]
theorem spaceFormGeometry_eq_euclidean_iff (σ : ConwayOrbifoldSymbol) :
    σ.spaceFormGeometry = .euclidean ↔ σ.IsEuclidean := by
  rw [spaceFormGeometry_def, isEuclidean_iff]
  split_ifs with hpos heq
  · simp [ne_of_gt hpos]
  · simp [heq]
  · simp [heq]

@[simp, grind =]
theorem spaceFormGeometry_eq_hyperbolic_iff (σ : ConwayOrbifoldSymbol) :
    σ.spaceFormGeometry = .hyperbolic ↔ σ.IsHyperbolic := by
  rw [spaceFormGeometry_def, isHyperbolic_iff]
  split_ifs with hpos heq
  · exact ⟨(fun h ↦ by cases h), fun hlt ↦ absurd hpos (not_lt_of_gt hlt)⟩
  · exact ⟨(fun h ↦ by cases h), fun hlt ↦ absurd heq (ne_of_lt hlt)⟩
  · exact ⟨fun _ ↦ lt_of_le_of_ne (not_lt.mp hpos) heq, fun _ ↦ rfl⟩

/-- Trichotomy of constant-curvature geometries on `ConwayOrbifoldSymbol`. -/
theorem spaceFormGeometry_trichotomy (σ : ConwayOrbifoldSymbol) :
    σ.IsSpherical ∨ σ.IsEuclidean ∨ σ.IsHyperbolic := by
  rcases lt_trichotomy 0 σ.orbifoldEulerChar with h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h.symm)
  · exact Or.inr (Or.inr h)

/-- Uniformized hyperbolic Gauss--Bonnet area $-2\pi \chi_{\mathrm{orb}}(\sigma) \in \mathbb{R}$. -/
noncomputable def hyperbolicArea (σ : ConwayOrbifoldSymbol) : ℝ :=
  -2 * Real.pi * (σ.orbifoldEulerChar : ℝ)

/-- Definitional unfolding of `ConwayOrbifoldSymbol.hyperbolicArea`. -/
lemma hyperbolicArea_def (σ : ConwayOrbifoldSymbol) :
    σ.hyperbolicArea = -2 * Real.pi * (σ.orbifoldEulerChar : ℝ) := by
  rw [hyperbolicArea]

/-- The uniformized hyperbolic area is strictly positive iff $\sigma$ is hyperbolic. -/
theorem hyperbolicArea_pos_iff (σ : ConwayOrbifoldSymbol) :
    0 < σ.hyperbolicArea ↔ σ.IsHyperbolic := by
  rw [hyperbolicArea_def, isHyperbolic_iff]
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  constructor
  · intro h
    have hneg : (σ.orbifoldEulerChar : ℝ) < 0 := by nlinarith
    exact_mod_cast hneg
  · intro h
    have hneg : (σ.orbifoldEulerChar : ℝ) < 0 := by exact_mod_cast h
    nlinarith

end ConwayOrbifoldSymbol

end EulerCharacteristicAndGeometry

section CanonicalExamplesAndTransformations

namespace ConwayOrbifoldSymbol

/-- The kaleidoscopic triangle orbifold $\star 246$ ($\chi_{\mathrm{orb}} = -1/24$). -/
def star246 : ConwayOrbifoldSymbol := ⟨0, 0, 0, 0, [], [[2, 4, 6]]⟩

/-- The minimal-area Siegel--Hurwitz kaleidoscopic triangle orbifold $\star 237$
($\chi_{\mathrm{orb}} = -1/84$, hyperbolic area $\pi / 42$). -/
def star237 : ConwayOrbifoldSymbol := ⟨0, 0, 0, 0, [], [[2, 3, 7]]⟩

/-- The second-smallest-area kaleidoscopic triangle orbifold $\star 238$
($\chi_{\mathrm{orb}} = -1/48$). -/
def star238 : ConwayOrbifoldSymbol := ⟨0, 0, 0, 0, [], [[2, 3, 8]]⟩

/-- The kaleidoscopic orbifold $\star 2226$ ($\chi_{\mathrm{orb}} = -1/6$). -/
def star2226 : ConwayOrbifoldSymbol := ⟨0, 0, 0, 0, [], [[2, 2, 2, 6]]⟩

/-- The Hurwitz orientable triangle orbifold $237$ ($\chi_{\mathrm{orb}} = -1/42$). -/
def conway237 : ConwayOrbifoldSymbol := ⟨0, 0, 0, 0, [2, 3, 7], []⟩

/-- The orientable triangle orbifold $246$ ($\chi_{\mathrm{orb}} = -1/12$). -/
def conway246 : ConwayOrbifoldSymbol := ⟨0, 0, 0, 0, [2, 4, 6], []⟩

/-- The stellate orbifold $22222$ ($\chi_{\mathrm{orb}} = -1/2$). -/
def conway22222 : ConwayOrbifoldSymbol := ⟨0, 0, 0, 0, [2, 2, 2, 2, 2], []⟩

/-- The stellate orbifold $2224$ ($\chi_{\mathrm{orb}} = -1/4$). -/
def conway2224 : ConwayOrbifoldSymbol := ⟨0, 0, 0, 0, [2, 2, 2, 4], []⟩

/-- The stellate orbifold $2223$ ($\chi_{\mathrm{orb}} = -1/6$). -/
def conway2223 : ConwayOrbifoldSymbol := ⟨0, 0, 0, 0, [2, 2, 2, 3], []⟩

/-- The closed orientable surface $\Sigma_g$ of genus $g$ viewed as an extended Conway symbol. -/
def closedSurface (g : ℕ) : ConwayOrbifoldSymbol := ⟨g, 0, 0, 0, [], []⟩

lemma star246_def : star246 = ⟨0, 0, 0, 0, [], [[2, 4, 6]]⟩ := by rw [star246]

lemma star237_def : star237 = ⟨0, 0, 0, 0, [], [[2, 3, 7]]⟩ := by rw [star237]

lemma star238_def : star238 = ⟨0, 0, 0, 0, [], [[2, 3, 8]]⟩ := by rw [star238]

lemma star2226_def : star2226 = ⟨0, 0, 0, 0, [], [[2, 2, 2, 6]]⟩ := by rw [star2226]

lemma conway237_def : conway237 = ⟨0, 0, 0, 0, [2, 3, 7], []⟩ := by rw [conway237]

lemma conway246_def : conway246 = ⟨0, 0, 0, 0, [2, 4, 6], []⟩ := by rw [conway246]

lemma conway22222_def : conway22222 = ⟨0, 0, 0, 0, [2, 2, 2, 2, 2], []⟩ := by rw [conway22222]

lemma conway2224_def : conway2224 = ⟨0, 0, 0, 0, [2, 2, 2, 4], []⟩ := by rw [conway2224]

lemma conway2223_def : conway2223 = ⟨0, 0, 0, 0, [2, 2, 2, 3], []⟩ := by rw [conway2223]

lemma closedSurface_def (g : ℕ) : closedSurface g = ⟨g, 0, 0, 0, [], []⟩ := by rw [closedSurface]

instance instIsAdmissibleStar246 : star246.IsAdmissible := ⟨by decide, by decide⟩

instance instIsAdmissibleStar237 : star237.IsAdmissible := ⟨by decide, by decide⟩

instance instIsAdmissibleStar238 : star238.IsAdmissible := ⟨by decide, by decide⟩

instance instIsAdmissibleStar2226 : star2226.IsAdmissible := ⟨by decide, by decide⟩

instance instIsAdmissibleConway237 : conway237.IsAdmissible := ⟨by decide, by decide⟩

instance instIsAdmissibleConway246 : conway246.IsAdmissible := ⟨by decide, by decide⟩

instance instIsAdmissibleConway22222 : conway22222.IsAdmissible := ⟨by decide, by decide⟩

instance instIsAdmissibleConway2224 : conway2224.IsAdmissible := ⟨by decide, by decide⟩

instance instIsAdmissibleConway2223 : conway2223.IsAdmissible := ⟨by decide, by decide⟩

instance instIsAdmissibleClosedSurface (g : ℕ) : (closedSurface g).IsAdmissible where
  two_le_cone _ h := nomatch h
  two_le_corner _ h := nomatch h

/-- The orbifold Euler characteristic of $\star 246$ equals $-1/24$. -/
@[simp, grind =]
theorem orbifoldEulerChar_star246 : star246.orbifoldEulerChar = -1 / 24 := by
  rw [orbifoldEulerChar_def, star246_def]; norm_num [kaleidoscopeDefect_def, coneDefect_def]

/-- The orbifold Euler characteristic of $\star 237$ equals $-1/84$. -/
@[simp, grind =]
theorem orbifoldEulerChar_star237 : star237.orbifoldEulerChar = -1 / 84 := by
  rw [orbifoldEulerChar_def, star237_def]; norm_num [kaleidoscopeDefect_def, coneDefect_def]

/-- The orbifold Euler characteristic of $\star 238$ equals $-1/48$. -/
@[simp, grind =]
theorem orbifoldEulerChar_star238 : star238.orbifoldEulerChar = -1 / 48 := by
  rw [orbifoldEulerChar_def, star238_def]; norm_num [kaleidoscopeDefect_def, coneDefect_def]

/-- The orbifold Euler characteristic of $\star 2226$ equals $-1/6$. -/
@[simp, grind =]
theorem orbifoldEulerChar_star2226 : star2226.orbifoldEulerChar = -1 / 6 := by
  rw [orbifoldEulerChar_def, star2226_def]; norm_num [kaleidoscopeDefect_def, coneDefect_def]

/-- The orbifold Euler characteristic of $237$ equals $-1/42$. -/
@[simp, grind =]
theorem orbifoldEulerChar_conway237 : conway237.orbifoldEulerChar = -1 / 42 := by
  rw [orbifoldEulerChar_def, conway237_def]; norm_num [coneDefect_def]

/-- The orbifold Euler characteristic of $246$ equals $-1/12$. -/
@[simp, grind =]
theorem orbifoldEulerChar_conway246 : conway246.orbifoldEulerChar = -1 / 12 := by
  rw [orbifoldEulerChar_def, conway246_def]; norm_num [coneDefect_def]

/-- The orbifold Euler characteristic of $22222$ equals $-1/2$. -/
@[simp, grind =]
theorem orbifoldEulerChar_conway22222 : conway22222.orbifoldEulerChar = -1 / 2 := by
  rw [orbifoldEulerChar_def, conway22222_def]; norm_num [coneDefect_def]

/-- The orbifold Euler characteristic of $2224$ equals $-1/4$. -/
@[simp, grind =]
theorem orbifoldEulerChar_conway2224 : conway2224.orbifoldEulerChar = -1 / 4 := by
  rw [orbifoldEulerChar_def, conway2224_def]; norm_num [coneDefect_def]

/-- The orbifold Euler characteristic of $2223$ equals $-1/6$. -/
@[simp, grind =]
theorem orbifoldEulerChar_conway2223 : conway2223.orbifoldEulerChar = -1 / 6 := by
  rw [orbifoldEulerChar_def, conway2223_def]; norm_num [coneDefect_def]

/-- The orbifold Euler characteristic of the closed orientable surface $\Sigma_g$ is $2 - 2g$. -/
@[simp, grind =]
theorem orbifoldEulerChar_closedSurface (g : ℕ) :
    (closedSurface g).orbifoldEulerChar = 2 - 2 * (g : ℚ) := by
  rw [orbifoldEulerChar_def, closedSurface_def]; norm_num

/-- **Dyck standardization**: when `crosscaps ≠ 0`, replace all $g$ handles by $2g$ crosscaps;
otherwise leave the symbol unchanged. -/
def standardizeCrosscaps (σ : ConwayOrbifoldSymbol) : ConwayOrbifoldSymbol :=
  if σ.crosscaps = 0 then σ
  else
    ⟨0, 2 * σ.handles + σ.crosscaps, σ.boundaries, σ.punctures, σ.coneOrders,
      σ.kaleidoscopes⟩

/-- Definitional unfolding of `ConwayOrbifoldSymbol.standardizeCrosscaps`. -/
lemma standardizeCrosscaps_def (σ : ConwayOrbifoldSymbol) :
    σ.standardizeCrosscaps =
      if σ.crosscaps = 0 then σ
      else
        ⟨0, 2 * σ.handles + σ.crosscaps, σ.boundaries, σ.punctures, σ.coneOrders,
          σ.kaleidoscopes⟩ := by
  rw [standardizeCrosscaps]

@[simp]
lemma standardizeCrosscaps_of_crosscaps_eq_zero {σ : ConwayOrbifoldSymbol} (h : σ.crosscaps = 0) :
    σ.standardizeCrosscaps = σ := by
  simp [standardizeCrosscaps_def, h]

lemma standardizeCrosscaps_of_crosscaps_ne_zero {σ : ConwayOrbifoldSymbol}
    (h : σ.crosscaps ≠ 0) :
    σ.standardizeCrosscaps =
      ⟨0, 2 * σ.handles + σ.crosscaps, σ.boundaries, σ.punctures, σ.coneOrders,
        σ.kaleidoscopes⟩ := by
  simp [standardizeCrosscaps_def, h]

/-- Dyck standardization preserves `orbifoldEulerChar` identically. -/
@[simp, grind =]
theorem orbifoldEulerChar_standardizeCrosscaps (σ : ConwayOrbifoldSymbol) :
    σ.standardizeCrosscaps.orbifoldEulerChar = σ.orbifoldEulerChar := by
  by_cases h : σ.crosscaps = 0
  · rw [standardizeCrosscaps_of_crosscaps_eq_zero h]
  · rw [standardizeCrosscaps_of_crosscaps_ne_zero h, orbifoldEulerChar_def, orbifoldEulerChar_def]
    simp only [Nat.cast_zero, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
    ring

/-- Dyck standardization preserves `IsAdmissible`. -/
theorem isAdmissible_standardizeCrosscaps (σ : ConwayOrbifoldSymbol) [hσ : σ.IsAdmissible] :
    σ.standardizeCrosscaps.IsAdmissible := by
  by_cases h : σ.crosscaps = 0
  · rw [standardizeCrosscaps_of_crosscaps_eq_zero h]; exact hσ
  · rw [standardizeCrosscaps_of_crosscaps_ne_zero h, isAdmissible_iff]
    exact ⟨hσ.two_le_cone, hσ.two_le_corner⟩

/-- Dyck standardization preserves `IsHyperbolic`. -/
theorem isHyperbolic_standardizeCrosscaps (σ : ConwayOrbifoldSymbol) :
    σ.standardizeCrosscaps.IsHyperbolic ↔ σ.IsHyperbolic := by
  rw [isHyperbolic_iff, isHyperbolic_iff, orbifoldEulerChar_standardizeCrosscaps]

/-- Replace one non-mirror boundary component by a cornerless mirror boundary $\star$ (`[]`). -/
def boundaryToPureMirror (σ : ConwayOrbifoldSymbol) : ConwayOrbifoldSymbol where
  handles := σ.handles
  crosscaps := σ.crosscaps
  boundaries := σ.boundaries - 1
  punctures := σ.punctures
  coneOrders := σ.coneOrders
  kaleidoscopes := if 0 < σ.boundaries then [] :: σ.kaleidoscopes else σ.kaleidoscopes

/-- Definitional unfolding of `ConwayOrbifoldSymbol.boundaryToPureMirror`. -/
lemma boundaryToPureMirror_def (σ : ConwayOrbifoldSymbol) :
    σ.boundaryToPureMirror =
      ⟨σ.handles, σ.crosscaps, σ.boundaries - 1, σ.punctures, σ.coneOrders,
        if 0 < σ.boundaries then [] :: σ.kaleidoscopes else σ.kaleidoscopes⟩ := by
  rw [boundaryToPureMirror]

/-- Replacing a boundary component (`0 < σ.boundaries`) by a cornerless mirror (`[]`) preserves
`orbifoldEulerChar` identically. -/
theorem orbifoldEulerChar_boundaryToPureMirror (σ : ConwayOrbifoldSymbol)
    (hb : 0 < σ.boundaries) :
    σ.boundaryToPureMirror.orbifoldEulerChar = σ.orbifoldEulerChar := by
  rw [boundaryToPureMirror_def, ite_eq_left_iff.mpr (fun h ↦ absurd hb h),
    orbifoldEulerChar_def, orbifoldEulerChar_def]
  simp only [List.map_cons, List.sum_cons, kaleidoscopeDefect_nil]
  rw [Nat.cast_sub hb]
  push_cast
  ring

/-- Adjoin a single interior cone point of order $n$ to an extended Conway symbol. -/
def addCone (σ : ConwayOrbifoldSymbol) (n : ℕ) : ConwayOrbifoldSymbol :=
  ⟨σ.handles, σ.crosscaps, σ.boundaries, σ.punctures, n :: σ.coneOrders, σ.kaleidoscopes⟩

lemma addCone_def (σ : ConwayOrbifoldSymbol) (n : ℕ) :
    σ.addCone n =
      ⟨σ.handles, σ.crosscaps, σ.boundaries, σ.punctures, n :: σ.coneOrders,
        σ.kaleidoscopes⟩ := by
  rw [addCone]

/-- Adjoin a single puncture to an extended Conway symbol. -/
def addPuncture (σ : ConwayOrbifoldSymbol) : ConwayOrbifoldSymbol :=
  ⟨σ.handles, σ.crosscaps, σ.boundaries, σ.punctures + 1, σ.coneOrders, σ.kaleidoscopes⟩

lemma addPuncture_def (σ : ConwayOrbifoldSymbol) :
    σ.addPuncture =
      ⟨σ.handles, σ.crosscaps, σ.boundaries, σ.punctures + 1, σ.coneOrders,
        σ.kaleidoscopes⟩ := by
  rw [addPuncture]

@[simp, grind =]
theorem orbifoldEulerChar_addCone (σ : ConwayOrbifoldSymbol) (n : ℕ) :
    (σ.addCone n).orbifoldEulerChar = σ.orbifoldEulerChar - coneDefect n := by
  rw [addCone_def, orbifoldEulerChar_def, orbifoldEulerChar_def]
  simp only [List.map_cons, List.sum_cons]; ring

@[simp, grind =]
theorem orbifoldEulerChar_addPuncture (σ : ConwayOrbifoldSymbol) :
    σ.addPuncture.orbifoldEulerChar = σ.orbifoldEulerChar - 1 := by
  rw [addPuncture_def, orbifoldEulerChar_def, orbifoldEulerChar_def]
  simp only [Nat.cast_add, Nat.cast_one]; ring

/-- **Cusp limit**: as the order $n$ of an interior cone point tends to $\infty$, the real-valued
orbifold Euler characteristic $\chi_{\mathrm{orb}}(\sigma \cup \{n\})$ converges to
$\chi_{\mathrm{orb}}(\sigma \cup \{\infty\})$ (a puncture). -/
theorem tendsto_orbifoldEulerChar_addCone (σ : ConwayOrbifoldSymbol) :
    Filter.Tendsto (fun n : ℕ ↦ ((σ.addCone n).orbifoldEulerChar : ℝ)) Filter.atTop
      (nhds (σ.addPuncture.orbifoldEulerChar : ℝ)) := by
  rw [orbifoldEulerChar_addPuncture]
  push_cast
  have hbase : Filter.Tendsto (fun n : ℕ ↦ (σ.orbifoldEulerChar : ℝ) - 1 + 1 / (n : ℝ))
      Filter.atTop (nhds ((σ.orbifoldEulerChar : ℝ) - 1 + 0)) :=
    tendsto_const_nhds.add tendsto_one_div_atTop_nhds_zero_nat
  rw [add_zero] at hbase
  refine hbase.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 2] with n hn
  rw [orbifoldEulerChar_addCone, coneDefect_of_two_le hn]
  push_cast
  ring

end ConwayOrbifoldSymbol

end CanonicalExamplesAndTransformations

section NECHurwitzBoundAndMaximality

namespace ConwayOrbifoldSymbol

private lemma sum_coneDefect_nonneg (l : List ℕ) : (0 : ℚ) ≤ (l.map coneDefect).sum :=
  List.sum_nonneg fun x hx ↦ by
    obtain ⟨m, _, rfl⟩ := List.mem_map.mp hx; exact coneDefect_nonneg m

private lemma length_div_two_le_sum_coneDefect {l : List ℕ} (hl : ∀ m ∈ l, 2 ≤ m) :
    (l.length : ℚ) / 2 ≤ (l.map coneDefect).sum := by
  induction l with
  | nil => simp
  | cons m t ih =>
    simp only [List.length_cons, List.map_cons, List.sum_cons, Nat.cast_add, Nat.cast_one]
    linarith [one_div_two_le_coneDefect (hl m List.mem_cons_self),
      ih fun x hx ↦ hl x (List.mem_cons_of_mem m hx)]

private lemma sum_coneDefect_le_length (l : List ℕ) :
    (l.map coneDefect).sum ≤ (l.length : ℚ) := by
  induction l with
  | nil => simp
  | cons m t ih =>
    simp only [List.length_cons, List.map_cons, List.sum_cons, Nat.cast_add, Nat.cast_one]
    linarith [coneDefect_lt_one m]

private lemma sum_coneDefect_eq_half_length_of_all_two {l : List ℕ} (h : ∀ m ∈ l, m = 2) :
    (l.map coneDefect).sum = (l.length : ℚ) / 2 := by
  induction l with
  | nil => simp
  | cons m t ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    rw [h m List.mem_cons_self, coneDefect_two,
      ih fun x hx ↦ h x (List.mem_cons_of_mem m hx)]
    ring

private lemma sum_kaleidoscopeDefect_eq_length_add_half_flatten (kals : List (List ℕ)) :
    (kals.map kaleidoscopeDefect).sum =
      (kals.length : ℚ) + (1 / 2 : ℚ) * (kals.flatten.map coneDefect).sum := by
  induction kals with
  | nil => simp
  | cons c cs ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, List.flatten_cons, List.map_append,
      List.sum_append, Nat.cast_add, Nat.cast_one, kaleidoscopeDefect_def]
    linarith

private lemma neg_two_mul_orbifoldEulerChar_eq (σ : ConwayOrbifoldSymbol) :
    -2 * σ.orbifoldEulerChar =
      2 * ((2 * σ.handles + σ.crosscaps + σ.boundaries + σ.punctures +
          σ.kaleidoscopes.length : ℕ) : ℚ) - 4 +
        ((σ.coneOrders ++ σ.coneOrders ++ σ.kaleidoscopes.flatten).map coneDefect).sum := by
  rw [orbifoldEulerChar_def, sum_kaleidoscopeDefect_eq_length_add_half_flatten]
  simp only [List.map_append, List.sum_append, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  ring

private lemma two_le_mem_double_list (σ : ConwayOrbifoldSymbol) [hσ : σ.IsAdmissible] :
    ∀ m ∈ σ.coneOrders ++ σ.coneOrders ++ σ.kaleidoscopes.flatten, 2 ≤ m := by
  intro m hm
  simp only [List.mem_append, List.mem_flatten] at hm
  rcases hm with (h1 | h2) | ⟨cyc, hcyc, hm'⟩
  · exact hσ.two_le_cone m h1
  · exact hσ.two_le_cone m h2
  · exact hσ.two_le_corner cyc hcyc m hm'

private lemma one_sixth_le_sum_coneDefect_sub_two_of_four_le {l : List ℕ}
    (hl : ∀ m ∈ l, 2 ≤ m) (hgt2 : (2 : ℚ) < (l.map coneDefect).sum)
    (hlen4 : 4 ≤ l.length) :
    (1 : ℚ) / 6 ≤ (l.map coneDefect).sum - 2 := by
  by_cases hall : ∀ m ∈ l, m = 2
  · have heq := sum_coneDefect_eq_half_length_of_all_two hall
    have hlen5 : 5 ≤ l.length := by
      have : (4 : ℚ) < l.length := by rw [heq] at hgt2; linarith
      have : 4 < l.length := by exact_mod_cast this
      omega
    have h5 : (5 : ℚ) ≤ l.length := by exact_mod_cast hlen5
    rw [heq]; linarith
  · push Not at hall
    obtain ⟨m, hm, hmne⟩ := hall
    have hm3 : 3 ≤ m := by have := hl m hm; omega
    have hmdef : (2 : ℚ) / 3 ≤ coneDefect m := by
      have h3 : coneDefect 3 = 2 / 3 := by norm_num [coneDefect_def]
      rw [← h3]; exact coneDefect_mono (by decide) hm3
    obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem hm
    have hrest : ∀ x ∈ l₁ ++ l₂, 2 ≤ x := fun x hx ↦
      hl x (by
        rcases List.mem_append.mp hx with h1 | h2
        · exact List.mem_append_left _ h1
        · exact List.mem_append_right _ (List.mem_cons_of_mem _ h2))
    have hrest_low := length_div_two_le_sum_coneDefect hrest
    have hrest_len : (3 : ℚ) ≤ (l₁ ++ l₂).length := by
      have : 3 ≤ (l₁ ++ l₂).length := by
        simp only [List.length_append, List.length_cons] at hlen4 ⊢; omega
      exact_mod_cast this
    simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons] at hrest_low ⊢
    linarith

private lemma one_div_42_le_of_pos_weight {W : ℕ} (hW : 1 ≤ W) {l : List ℕ}
    (hl : ∀ m ∈ l, 2 ≤ m) (hpos : 0 < 2 * (W : ℚ) - 4 + (l.map coneDefect).sum) :
    (1 : ℚ) / 42 ≤ 2 * (W : ℚ) - 4 + (l.map coneDefect).sum := by
  have hsum_nn := sum_coneDefect_nonneg l
  rcases (by omega : W ≥ 3 ∨ W = 2 ∨ W = 1) with hW3 | rfl | rfl
  · have hW3' : (3 : ℚ) ≤ W := by exact_mod_cast hW3
    linarith
  · rcases l with _ | ⟨m, t⟩
    · norm_num at hpos
    · have hm := one_div_two_le_coneDefect (hl m List.mem_cons_self)
      have ht := sum_coneDefect_nonneg t
      simp only [List.map_cons, List.sum_cons]; norm_num; linarith
  · have hsum_gt2 : (2 : ℚ) < (l.map coneDefect).sum := by norm_num at hpos; linarith
    have hlen3 : 3 ≤ l.length := by
      have h2 : (2 : ℚ) < l.length := lt_of_lt_of_le hsum_gt2 (sum_coneDefect_le_length l)
      have : 2 < l.length := by exact_mod_cast h2
      omega
    rcases eq_or_lt_of_le hlen3 with hlen3_eq | hlen4
    · obtain ⟨a, b, c, rfl⟩ : ∃ a b c, l = [a, b, c] := by
        rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | _⟩⟩⟩ <;> simp_all
      have ha : 2 ≤ a := hl a (by simp)
      have hb : 2 ≤ b := hl b (by simp)
      have hc : 2 ≤ c := hl c (by simp)
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
        coneDefect_of_two_le ha, coneDefect_of_two_le hb, coneDefect_of_two_le hc] at hsum_gt2 ⊢
      have htri : (1 : ℚ) / a + 1 / b + 1 / c < 1 := by linarith
      have h42 := TauCeti.one_div_forty_two_le_hyperbolic_triangle_deficit htri
      have h1 : (2 : ℚ) * ((1 : ℕ) : ℚ) - 4 = -2 := by norm_num
      linarith
    · have h6 := one_sixth_le_sum_coneDefect_sub_two_of_four_le hl hsum_gt2 hlen4
      have h1 : (2 : ℚ) * ((1 : ℕ) : ℚ) - 4 = -2 := by norm_num
      linarith

private lemma exists_triple_of_small_deficit {W : ℕ} (hW : 1 ≤ W) {E : List ℕ}
    (hE : ∀ m ∈ E, 2 ≤ m) {q : ℚ} (hq0 : 0 < q) (hq6 : q < 1 / 6)
    (heq : 2 * (W : ℚ) - 4 + (E.map coneDefect).sum = q) :
    W = 1 ∧ ∃ a b c, E = [a, b, c] ∧ 2 ≤ a ∧ 2 ≤ b ∧ 2 ≤ c ∧
      (1 : ℚ) / a + 1 / b + 1 / c = 1 - q := by
  have hW1 : W = 1 := by
    by_contra hne
    rcases (by omega : W ≥ 3 ∨ W = 2) with hW3 | hW2
    · have hW3' : (3 : ℚ) ≤ W := by exact_mod_cast hW3
      linarith [sum_coneDefect_nonneg E]
    · rw [hW2] at heq
      rcases hE_eq : E with _ | ⟨m, t⟩
      · rw [hE_eq] at heq; norm_num at heq; linarith
      · have hm := one_div_two_le_coneDefect (hE m (by simp [hE_eq]))
        have ht := sum_coneDefect_nonneg t
        rw [hE_eq, List.map_cons, List.sum_cons] at heq; norm_num at heq; linarith
  subst hW1
  have hsum : (E.map coneDefect).sum = 2 + q := by norm_num at heq; linarith
  have hgt2 : (2 : ℚ) < (E.map coneDefect).sum := by linarith
  have h3 : 3 ≤ E.length := by
    have hlt := lt_of_lt_of_le hgt2 (sum_coneDefect_le_length E)
    have : 2 < E.length := by exact_mod_cast hlt
    omega
  have hlen3 : E.length = 3 := by
    by_contra hne3
    linarith [one_sixth_le_sum_coneDefect_sub_two_of_four_le hE hgt2 (by omega)]
  obtain ⟨a, b, c, hE3⟩ : ∃ a b c, E = [a, b, c] := by
    rcases h : E with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | _⟩⟩⟩
    · simp [h] at hlen3
    · simp [h] at hlen3
    · simp [h] at hlen3
    · exact ⟨a, b, c, rfl⟩
    · simp [h] at hlen3
  have ha : 2 ≤ a := hE a (by simp [hE3])
  have hb : 2 ≤ b := hE b (by simp [hE3])
  have hc : 2 ≤ c := hE c (by simp [hE3])
  rw [hE3] at hsum
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    coneDefect_of_two_le ha, coneDefect_of_two_le hb, coneDefect_of_two_le hc] at hsum
  exact ⟨rfl, a, b, c, hE3, ha, hb, hc, by linarith⟩

private lemma nat_le_of_recip_sum_triple {x y z : ℕ} (hx : 0 < x) (hxy : x ≤ y) (hyz : y ≤ z)
    {s : ℚ} (hs : s ≤ (1 : ℚ) / x + 1 / y + 1 / z) : s * (x : ℚ) ≤ 3 := by
  have hxQ : (0 : ℚ) < x := by exact_mod_cast hx
  have hxyQ : (x : ℚ) ≤ y := by exact_mod_cast hxy
  have hyzQ : (y : ℚ) ≤ z := by exact_mod_cast hyz
  have h1 : (1 : ℚ) / y ≤ 1 / x := one_div_le_one_div_of_le hxQ hxyQ
  have h2 : (1 : ℚ) / z ≤ 1 / x := one_div_le_one_div_of_le hxQ (le_trans hxyQ hyzQ)
  have h3 : (1 : ℚ) / x + 1 / x + 1 / x = 3 / x := by ring
  exact (le_div_iff₀ hxQ).mp (by linarith)

private lemma nat_le_of_recip_sum_pair {y z : ℕ} (hy : 0 < y) (hyz : y ≤ z) {s : ℚ}
    (hs : s ≤ (1 : ℚ) / y + 1 / z) : s * (y : ℚ) ≤ 2 := by
  have hyQ : (0 : ℚ) < y := by exact_mod_cast hy
  have hyzQ : (y : ℚ) ≤ z := by exact_mod_cast hyz
  have h1 : (1 : ℚ) / z ≤ 1 / y := one_div_le_one_div_of_le hyQ hyzQ
  have h2 : (1 : ℚ) / y + 1 / y = 2 / y := by ring
  exact (le_div_iff₀ hyQ).mp (by linarith)

private lemma not_recip_sum_eq_35_div_36 {x y z : ℕ} (hx : 2 ≤ x) (hxy : x ≤ y)
    (hyz : y ≤ z) :
    (1 : ℚ) / x + 1 / y + 1 / z ≠ 35 / 36 := by
  intro hxyz
  have hzQ : (0 : ℚ) < z := by exact_mod_cast (show 0 < z by omega)
  have hx3 : x ≤ 3 := by
    have hle := nat_le_of_recip_sum_triple (by omega) hxy hyz (le_of_eq hxyz.symm)
    have : (x : ℚ) < 4 := by linarith
    have : x < 4 := by exact_mod_cast this
    omega
  interval_cases x
  · have hyz_eq : (1 : ℚ) / y + 1 / z = 17 / 36 := by linarith
    have hy4 : y ≤ 4 := by
      have hle := nat_le_of_recip_sum_pair (by omega) hyz (le_of_eq hyz_eq.symm)
      have : (y : ℚ) < 5 := by linarith
      have : y < 5 := by exact_mod_cast this
      omega
    interval_cases y
    · have : (0 : ℚ) < 1 / z := by positivity
      linarith
    · have : (5 : ℚ) * z = 36 := by
        have hz1 : (1 : ℚ) / z = 5 / 36 := by linarith
        field_simp [ne_of_gt hzQ] at hz1; linarith
      have : 5 * z = 36 := by exact_mod_cast this
      omega
    · have : (2 : ℚ) * z = 9 := by
        have hz1 : (1 : ℚ) / z = 2 / 9 := by linarith
        field_simp [ne_of_gt hzQ] at hz1; linarith
      have : 2 * z = 9 := by exact_mod_cast this
      omega
  · have hyz_eq : (1 : ℚ) / y + 1 / z = 23 / 36 := by linarith
    have hy3 : y = 3 := by
      have hle := nat_le_of_recip_sum_pair (by omega) hyz (le_of_eq hyz_eq.symm)
      have : (y : ℚ) < 4 := by linarith
      have : y < 4 := by exact_mod_cast this
      omega
    subst hy3
    have : (11 : ℚ) * z = 36 := by
      have hz1 : (1 : ℚ) / z = 11 / 36 := by linarith
      field_simp [ne_of_gt hzQ] at hz1; linarith
    have : 11 * z = 36 := by exact_mod_cast this
    omega

private lemma eq_2_3_8_of_recip_sum_eq_23_div_24 {x y z : ℕ} (hx : 2 ≤ x) (hxy : x ≤ y)
    (hyz : y ≤ z) (hxyz : (1 : ℚ) / x + 1 / y + 1 / z = 23 / 24) :
    x = 2 ∧ y = 3 ∧ z = 8 := by
  have hzQ : (0 : ℚ) < z := by exact_mod_cast (show 0 < z by omega)
  have hx3 : x ≤ 3 := by
    have hle := nat_le_of_recip_sum_triple (by omega) hxy hyz (le_of_eq hxyz.symm)
    have : (x : ℚ) < 4 := by linarith
    have : x < 4 := by exact_mod_cast this
    omega
  interval_cases x
  · have hyz_eq : (1 : ℚ) / y + 1 / z = 11 / 24 := by linarith
    have hy4 : y ≤ 4 := by
      have hle := nat_le_of_recip_sum_pair (by omega) hyz (le_of_eq hyz_eq.symm)
      have : (y : ℚ) < 5 := by linarith
      have : y < 5 := by exact_mod_cast this
      omega
    interval_cases y
    · have : (0 : ℚ) < 1 / z := by positivity
      linarith
    · have hz8 : z = 8 := by
        have hz1 : (1 : ℚ) / z = 1 / 8 := by linarith
        field_simp [ne_of_gt hzQ] at hz1
        exact_mod_cast hz1.symm
      exact ⟨rfl, rfl, hz8⟩
    · have : (5 : ℚ) * z = 24 := by
        have hz1 : (1 : ℚ) / z = 5 / 24 := by linarith
        field_simp [ne_of_gt hzQ] at hz1; linarith
      have : 5 * z = 24 := by exact_mod_cast this
      omega
  · have hyz_eq : (1 : ℚ) / y + 1 / z = 5 / 8 := by linarith
    have hy3 : y = 3 := by
      have hle := nat_le_of_recip_sum_pair (by omega) hyz (le_of_eq hyz_eq.symm)
      have : (y : ℚ) < 4 := by linarith
      have : y < 4 := by exact_mod_cast this
      omega
    subst hy3
    have : (7 : ℚ) * z = 24 := by
      have hz1 : (1 : ℚ) / z = 7 / 24 := by linarith
      field_simp [ne_of_gt hzQ] at hz1; linarith
    have : 7 * z = 24 := by exact_mod_cast this
    omega

/-- **General NEC Hurwitz / Siegel `-1/84` Euler-characteristic bound**: every admissible
hyperbolic extended Conway $2$-orbifold symbol satisfies $\chi_{\mathrm{orb}}(\sigma) \le -1/84$
(uniformized hyperbolic area $\ge \pi / 42$), with equality attained at $\star 237$. -/
theorem orbifoldEulerChar_le_neg_one_div_84 {σ : ConwayOrbifoldSymbol} [hσ : σ.IsAdmissible]
    (hhyp : σ.IsHyperbolic) : σ.orbifoldEulerChar ≤ -1 / 84 := by
  have hneg : σ.orbifoldEulerChar < 0 := hhyp
  by_cases hW0 :
      2 * σ.handles + σ.crosscaps + σ.boundaries + σ.punctures + σ.kaleidoscopes.length = 0
  · have hkal : σ.kaleidoscopes = [] := List.eq_nil_of_length_eq_zero (by omega)
    have hchi : σ.orbifoldEulerChar = 2 - (σ.coneOrders.map coneDefect).sum := by
      rw [orbifoldEulerChar_def, show σ.handles = 0 by omega, show σ.crosscaps = 0 by omega,
        show σ.boundaries = 0 by omega, show σ.punctures = 0 by omega, hkal]
      simp
    have hpos : 0 < 2 * ((1 : ℕ) : ℚ) - 4 + (σ.coneOrders.map coneDefect).sum := by
      norm_num; linarith
    have h42 := one_div_42_le_of_pos_weight (le_refl 1) hσ.two_le_cone hpos
    norm_num at h42; linarith
  · let W := 2 * σ.handles + σ.crosscaps + σ.boundaries + σ.punctures + σ.kaleidoscopes.length
    let E := σ.coneOrders ++ σ.coneOrders ++ σ.kaleidoscopes.flatten
    have heq := neg_two_mul_orbifoldEulerChar_eq σ
    have hpos : 0 < 2 * (W : ℚ) - 4 + (E.map coneDefect).sum := by linarith
    have h42 := one_div_42_le_of_pos_weight (Nat.one_le_iff_ne_zero.mpr hW0)
      (two_le_mem_double_list σ) hpos
    linarith

/-- **Orientable Hurwitz `-1/42` Euler-characteristic bound**: every admissible hyperbolic
orientable extended Conway $2$-orbifold symbol satisfies $\chi_{\mathrm{orb}}(\sigma) \le -1/42$,
with equality attained at $237$. -/
theorem orbifoldEulerChar_le_neg_one_div_42_of_isOrientable {σ : ConwayOrbifoldSymbol}
    [hσ : σ.IsAdmissible] (hori : σ.IsOrientable) (hhyp : σ.IsHyperbolic) :
    σ.orbifoldEulerChar ≤ -1 / 42 := by
  have hneg : σ.orbifoldEulerChar < 0 := hhyp
  rcases hori with ⟨hk, hkal⟩
  have hchi : σ.orbifoldEulerChar =
      2 - 2 * (σ.handles : ℚ) - (σ.boundaries : ℚ) - (σ.punctures : ℚ) -
        (σ.coneOrders.map coneDefect).sum := by
    rw [orbifoldEulerChar_def, hk, hkal]; simp
  by_cases hbp : σ.boundaries + σ.punctures = 0
  · let W := σ.handles + 1
    have hWcast : (W : ℚ) = (σ.handles : ℚ) + 1 := by push_cast [W]; ring
    have hchi0 : σ.orbifoldEulerChar =
        2 - 2 * (σ.handles : ℚ) - (σ.coneOrders.map coneDefect).sum := by
      rw [show σ.boundaries = 0 by omega, show σ.punctures = 0 by omega] at hchi
      norm_num at hchi; linarith
    have hpos : 0 < 2 * (W : ℚ) - 4 + (σ.coneOrders.map coneDefect).sum := by linarith
    have h42 := one_div_42_le_of_pos_weight (by omega : 1 ≤ W) hσ.two_le_cone hpos
    linarith
  · let T := 2 * σ.handles + σ.boundaries + σ.punctures
    have hTcast : (T : ℚ) =
        2 * (σ.handles : ℚ) + (σ.boundaries : ℚ) + (σ.punctures : ℚ) := by
      push_cast [T]; ring
    rcases (by omega : T ≥ 3 ∨ T = 2 ∨ T = 1) with hT3 | hT2 | hT1
    · have hT3' : (3 : ℚ) ≤ T := by exact_mod_cast hT3
      linarith [sum_coneDefect_nonneg σ.coneOrders]
    · have hchi' : σ.orbifoldEulerChar = -(σ.coneOrders.map coneDefect).sum := by
        rw [hT2] at hTcast; norm_num at hTcast; linarith
      rcases hco : σ.coneOrders with _ | ⟨m, t⟩
      · rw [hco] at hchi'; simp at hchi'; linarith
      · have hm := one_div_two_le_coneDefect (hσ.two_le_cone m (by simp [hco]))
        have ht := sum_coneDefect_nonneg t
        rw [hco, List.map_cons, List.sum_cons] at hchi'; linarith
    · have hchi' : σ.orbifoldEulerChar = 1 - (σ.coneOrders.map coneDefect).sum := by
        rw [hT1] at hTcast; norm_num at hTcast; linarith
      have hgt1 : (1 : ℚ) < (σ.coneOrders.map coneDefect).sum := by linarith
      rcases hco : σ.coneOrders with _ | ⟨a, _ | ⟨b, t⟩⟩
      · rw [hco] at hgt1; norm_num at hgt1
      · rw [hco, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hgt1
        linarith [coneDefect_lt_one a]
      · rcases t with _ | ⟨c, rest⟩
        · have ha : 2 ≤ a := hσ.two_le_cone a (by simp [hco])
          have hb : 2 ≤ b := hσ.two_le_cone b (by simp [hco])
          rw [hco] at hchi' hgt1
          simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
            at hchi' hgt1
          have hnot22 : ¬ (a = 2 ∧ b = 2) := by
            rintro ⟨rfl, rfl⟩; norm_num [coneDefect_two] at hgt1
          have h3 : coneDefect 3 = 2 / 3 := by norm_num [coneDefect_def]
          rcases (by omega : 3 ≤ a ∨ 3 ≤ b) with ha3 | hb3
          · linarith [coneDefect_mono (by decide) ha3, one_div_two_le_coneDefect hb]
          · linarith [one_div_two_le_coneDefect ha, coneDefect_mono (by decide) hb3]
        · have hlow := length_div_two_le_sum_coneDefect hσ.two_le_cone
          have hlen : (3 : ℚ) ≤ σ.coneOrders.length := by
            rw [hco]; simp only [List.length_cons]; norm_cast; omega
          linarith

/-- **Riemann--Hurwitz index-`≥ 3` obstruction for $\star 246$**: no integer $d \ge 3$ and
admissible hyperbolic extended Conway symbol $\tau$ satisfy
$\chi_{\mathrm{orb}}(\star 246) = d \cdot \chi_{\mathrm{orb}}(\tau)$. -/
theorem not_exists_supergroup_eulerChar_star246_of_three_le :
    ¬ ∃ (d : ℕ) (τ : ConwayOrbifoldSymbol),
      3 ≤ d ∧ τ.IsAdmissible ∧ τ.IsHyperbolic ∧
      star246.orbifoldEulerChar = (d : ℚ) * τ.orbifoldEulerChar := by
  rintro ⟨d, τ, hd, hτ_adm, hτ_hyp, hchi⟩
  have h84 := orbifoldEulerChar_le_neg_one_div_84 (σ := τ) hτ_hyp
  rw [orbifoldEulerChar_star246] at hchi
  have hmul : (d : ℚ) * τ.orbifoldEulerChar ≤ (d : ℚ) * (-1 / 84) :=
    mul_le_mul_of_nonneg_left h84 (Nat.cast_nonneg d)
  have hd_lt4 : d < 4 := by
    have : (d : ℚ) < 4 := by linarith
    exact_mod_cast this
  obtain rfl : d = 3 := by omega
  have hτ_eq : τ.orbifoldEulerChar = -1 / 72 := by linarith
  by_cases hW0 :
      2 * τ.handles + τ.crosscaps + τ.boundaries + τ.punctures + τ.kaleidoscopes.length = 0
  · have hori : τ.IsOrientable := ⟨by omega, List.eq_nil_of_length_eq_zero (by omega)⟩
    linarith [orbifoldEulerChar_le_neg_one_div_42_of_isOrientable hori hτ_hyp]
  · let W := 2 * τ.handles + τ.crosscaps + τ.boundaries + τ.punctures + τ.kaleidoscopes.length
    let E := τ.coneOrders ++ τ.coneOrders ++ τ.kaleidoscopes.flatten
    have heq : 2 * (W : ℚ) - 4 + (E.map coneDefect).sum = 1 / 36 := by
      have h2 := neg_two_mul_orbifoldEulerChar_eq τ
      change -2 * τ.orbifoldEulerChar = 2 * (W : ℚ) - 4 + (E.map coneDefect).sum at h2
      linarith
    obtain ⟨_, a, b, c, _, ha, hb, hc, hinv⟩ :=
      exists_triple_of_small_deficit (Nat.one_le_iff_ne_zero.mpr hW0)
        (two_le_mem_double_list τ) (by norm_num) (by norm_num) heq
    rcases le_total a b with hab | hba
    · rcases le_total b c with hbc | hcb
      · exact not_recip_sum_eq_35_div_36 ha hab hbc (by linarith)
      · rcases le_total a c with hac | hca
        · exact not_recip_sum_eq_35_div_36 ha hac hcb (by linarith)
        · exact not_recip_sum_eq_35_div_36 hc hca hab (by linarith)
    · rcases le_total a c with hac | hca
      · exact not_recip_sum_eq_35_div_36 hb hba hac (by linarith)
      · rcases le_total b c with hbc | hcb
        · exact not_recip_sum_eq_35_div_36 hb hbc hca (by linarith)
        · exact not_recip_sum_eq_35_div_36 hc hcb hba (by linarith)

/-- **Orientable supergroup obstruction for $\star 246$**: no integer $d \ge 2$ and admissible
orientable hyperbolic symbol $\tau$ satisfy
$\chi_{\mathrm{orb}}(\star 246) = d \cdot \chi_{\mathrm{orb}}(\tau)$. -/
theorem not_exists_orientable_supergroup_eulerChar_star246 :
    ¬ ∃ (d : ℕ) (τ : ConwayOrbifoldSymbol),
      2 ≤ d ∧ τ.IsAdmissible ∧ τ.IsOrientable ∧ τ.IsHyperbolic ∧
      star246.orbifoldEulerChar = (d : ℚ) * τ.orbifoldEulerChar := by
  rintro ⟨d, τ, hd, hτ_adm, hτ_ori, hτ_hyp, hchi⟩
  have h42 := orbifoldEulerChar_le_neg_one_div_42_of_isOrientable hτ_ori hτ_hyp
  rw [orbifoldEulerChar_star246] at hchi
  have hd2 : (2 : ℚ) ≤ d := by exact_mod_cast hd
  have hmul : (d : ℚ) * τ.orbifoldEulerChar ≤ (d : ℚ) * (-1 / 42) :=
    mul_le_mul_of_nonneg_left h42 (Nat.cast_nonneg d)
  linarith

/-- **Non-divisibility of $\star 246$ by $\star 237$**: no natural number $d$ satisfies
$\chi_{\mathrm{orb}}(\star 246) = d \cdot \chi_{\mathrm{orb}}(\star 237)$ (ratio $7/2$). -/
theorem not_exists_nat_mul_orbifoldEulerChar_star237_eq_star246 :
    ¬ ∃ d : ℕ, star246.orbifoldEulerChar = (d : ℚ) * star237.orbifoldEulerChar := by
  rintro ⟨d, hd⟩
  rw [orbifoldEulerChar_star246, orbifoldEulerChar_star237] at hd
  have hq : (2 : ℚ) * d = 7 := by linarith
  have hn : 2 * d = 7 := by exact_mod_cast hq
  omega

/-- **Exact classification of $\chi_{\mathrm{orb}}(\tau) = -1/48$ (the unique index-$2$ candidate
supergroup Euler characteristic of $\star 246$)**: an admissible extended Conway symbol $\tau$
satisfies $\chi_{\mathrm{orb}}(\tau) = -1/48$ iff $\tau = (0, 0, 0, 0; []; [C])$ for a permutation
$C$ of $[2, 3, 8]$. -/
theorem orbifoldEulerChar_eq_neg_one_div_48_iff_perm_star238 {τ : ConwayOrbifoldSymbol}
    [hτ : τ.IsAdmissible] :
    τ.orbifoldEulerChar = -1 / 48 ↔
      ∃ C : List ℕ, C.Perm [2, 3, 8] ∧ τ = ⟨0, 0, 0, 0, [], [C]⟩ := by
  constructor
  · intro hchi
    have hτ_hyp : τ.IsHyperbolic := by rw [isHyperbolic_iff, hchi]; norm_num
    by_cases hW0 :
        2 * τ.handles + τ.crosscaps + τ.boundaries + τ.punctures + τ.kaleidoscopes.length = 0
    · have hori : τ.IsOrientable := ⟨by omega, List.eq_nil_of_length_eq_zero (by omega)⟩
      linarith [orbifoldEulerChar_le_neg_one_div_42_of_isOrientable hori hτ_hyp]
    · let W :=
        2 * τ.handles + τ.crosscaps + τ.boundaries + τ.punctures + τ.kaleidoscopes.length
      let E := τ.coneOrders ++ τ.coneOrders ++ τ.kaleidoscopes.flatten
      have heq : 2 * (W : ℚ) - 4 + (E.map coneDefect).sum = 1 / 24 := by
        have h2 := neg_two_mul_orbifoldEulerChar_eq τ
        change -2 * τ.orbifoldEulerChar = 2 * (W : ℚ) - 4 + (E.map coneDefect).sum at h2
        linarith
      obtain ⟨hW1, a, b, c, hE3, ha, hb, hc, hinv⟩ :=
        exists_triple_of_small_deficit (Nat.one_le_iff_ne_zero.mpr hW0)
          (two_le_mem_double_list τ) (by norm_num) (by norm_num) heq
      have hE3' : E = [a, b, c] := hE3
      have hE_perm : E.Perm [2, 3, 8] := by
        rw [hE3']
        rcases le_total a b with hab | hba
        · rcases le_total b c with hbc | hcb
          · obtain ⟨rfl, rfl, rfl⟩ :=
              eq_2_3_8_of_recip_sum_eq_23_div_24 ha hab hbc (by linarith)
            decide
          · rcases le_total a c with hac | hca
            · obtain ⟨rfl, rfl, rfl⟩ :=
                eq_2_3_8_of_recip_sum_eq_23_div_24 ha hac hcb (by linarith)
              decide
            · obtain ⟨rfl, rfl, rfl⟩ :=
                eq_2_3_8_of_recip_sum_eq_23_div_24 hc hca hab (by linarith)
              decide
        · rcases le_total a c with hac | hca
          · obtain ⟨rfl, rfl, rfl⟩ :=
              eq_2_3_8_of_recip_sum_eq_23_div_24 hb hba hac (by linarith)
            decide
          · rcases le_total b c with hbc | hcb
            · obtain ⟨rfl, rfl, rfl⟩ :=
                eq_2_3_8_of_recip_sum_eq_23_div_24 hb hbc hca (by linarith)
              decide
            · obtain ⟨rfl, rfl, rfl⟩ :=
                eq_2_3_8_of_recip_sum_eq_23_div_24 hc hcb hba (by linarith)
              decide
      have hcones_nil : τ.coneOrders = [] := by
        rcases hco : τ.coneOrders with _ | ⟨m, t⟩
        · rfl
        · exfalso
          have hnodup : E.Nodup := hE_perm.nodup_iff.mpr (by decide : ([2, 3, 8] : List ℕ).Nodup)
          have hcount : 2 ≤ E.count m := by
            simp only [E, hco, List.count_append, List.count_cons_self]; omega
          have hcount1 : E.count m ≤ 1 := List.nodup_iff_count_le_one.mp hnodup m
          omega
      have hkal_pos : 1 ≤ τ.kaleidoscopes.length := by
        by_contra h0
        have hnil : τ.kaleidoscopes = [] := List.eq_nil_of_length_eq_zero (by omega)
        have hEnil : E = [] := by simp [E, hcones_nil, hnil]
        rw [hEnil] at hE3'; cases hE3'
      have hkal_len : τ.kaleidoscopes.length = 1 := by omega
      obtain ⟨C, hkalC⟩ : ∃ C, τ.kaleidoscopes = [C] := by
        rcases h : τ.kaleidoscopes with _ | ⟨C, _ | _⟩
        · simp [h] at hkal_len
        · exact ⟨C, rfl⟩
        · simp [h] at hkal_len
      have hEC : E = C := by simp [E, hcones_nil, hkalC]
      refine ⟨C, hEC ▸ hE_perm, ?_⟩
      have hg0 : τ.handles = 0 := by omega
      have hk0 : τ.crosscaps = 0 := by omega
      have hb0 : τ.boundaries = 0 := by omega
      have hp0 : τ.punctures = 0 := by omega
      exact ConwayOrbifoldSymbol.ext hg0 hk0 hb0 hp0 hcones_nil hkalC
  · rintro ⟨C, hperm, rfl⟩
    rw [orbifoldEulerChar_def]
    simp only [Nat.cast_zero, List.map_nil, List.sum_nil, List.map_cons, List.sum_cons,
      add_zero, kaleidoscopeDefect_def]
    rw [(hperm.map coneDefect).sum_eq]
    norm_num [coneDefect_def]

end ConwayOrbifoldSymbol

end NECHurwitzBoundAndMaximality

section NonVacuityWitnesses

namespace ConwayOrbifoldSymbol

/-- An extended Conway symbol with cone order $1$ is not admissible. -/
theorem not_isAdmissible_cone_one :
    ¬ (⟨0, 0, 0, 0, [1], []⟩ : ConwayOrbifoldSymbol).IsAdmissible :=
  fun h ↦ absurd (h.two_le_cone 1 (by simp)) (by decide)

/-- The kaleidoscopic symbol $\star 246$ is not orientable. -/
theorem not_isOrientable_star246 : ¬ star246.IsOrientable := by decide

/-- The stellate symbol $2224$ is orientable. -/
theorem isOrientable_conway2224 : conway2224.IsOrientable := by decide

/-- The closed torus (`closedSurface 1`) is Euclidean, hence not hyperbolic. -/
theorem not_isHyperbolic_closedSurface_one : ¬ (closedSurface 1).IsHyperbolic := by
  rw [isHyperbolic_iff, orbifoldEulerChar_closedSurface]; norm_num

/-- The kaleidoscopic triangle symbol $\star 237$ is hyperbolic. -/
theorem isHyperbolic_star237 : star237.IsHyperbolic := by
  rw [isHyperbolic_iff, orbifoldEulerChar_star237]; norm_num

end ConwayOrbifoldSymbol

end NonVacuityWitnesses

end PaperLib
