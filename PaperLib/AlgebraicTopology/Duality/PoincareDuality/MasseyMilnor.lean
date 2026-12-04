/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.Algebra.MonoidAlgebra.Grading
public import Mathlib.AlgebraicTopology.SingularHomology.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.ExteriorAlgebra.Basis
public import TauCeti.Algebra.Homology.DG.Algebra.Defs
public import TauCeti.Topology.Homotopy.HomotopyGroup.WeakHomotopyEquivalence

import TauCeti.AlgebraicTopology.Singular.Homotopy.WeakHomotopyEquivalence
import TauCeti.AlgebraicTopology.Singular.Sphere
import TauCeti.LinearAlgebra.ExteriorAlgebra.Contraction

/-!
# Triple Massey Products, Milnor's Linking Invariant, and Weak Homotopy Spans

Secondary cohomological operations, link-exterior evaluations, and topological weak homotopy span
constructions underlying Poincaré and Alexander–Lefschetz duality, proved unconditionally under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. `PaperLib.GradedRing.IsDegreeOneDifferential` on $\mathbb{N}$-graded rings, bridged from
   `TauCeti.IsDGAlgebra`, with triple Massey homogeneity, the $2$-cocycle theorem, and coset
   indeterminacy in `PaperLib.GradedRing.masseyIndeterminacy`.
2. `PaperLib.GradedRing.IsLinkExteriorEval` and `PaperLib.GradedRing.milnorTripleLinking` over
   arbitrary `[AddCommGroup M]`, kernel indeterminacy characterization, defining-pair invariance,
   skew reversal, `PaperLib.GradedRing.cupTripleEval` vanishing,
   `PaperLib.ExteriorAlgebra.liftGradedDerivation`, and the integral Heisenberg nilmanifold witness
   (`milnorTripleLinking = (-2 : ℤ) ≠ 0`).
3. Genuine topological weak homotopy spans
   (`PaperLib.ContinuousMap.IsWeakHomotopyEquivalence.singularHomologyIso`,
   `PaperLib.ContinuousMap.IsWeakHomotopyEquivalence.spanSingularHomologyMap`) with universal
   factorization, identity, roof composition, homotopy invariance, and `[Nontrivial R]`
   Euclidean/sphere witnesses, plus `PaperLib.Set.coverFiberGlue`, `PaperLib.Set.IsGluingCover`,
   `PaperLib.LinearMap.IsTreePathMap`, and `PaperLib.LinearMap.treeLiftChain`.

## Main definitions

- `PaperLib.GradedRing.IsDegreeOneDifferential`, `PaperLib.GradedRing.instGradedMonoidNatCast`,
  `PaperLib.GradedRing.degreeOneCocycles`, `PaperLib.GradedRing.IsTripleMasseyPair`,
  `PaperLib.GradedRing.tripleMasseyCochain`, `PaperLib.GradedRing.masseyIndeterminacy`,
  `PaperLib.GradedRing.IsLinkExteriorEval`, `PaperLib.GradedRing.milnorTripleLinking`,
  `PaperLib.GradedRing.cupTripleEval`.
- `PaperLib.ExteriorAlgebra.liftGradedDerivation`, `PaperLib.ExteriorAlgebra.heisenbergDiff`,
  `PaperLib.ExteriorAlgebra.heisenbergLinkEval`.
- `PaperLib.ContinuousMap.IsWeakHomotopyEquivalence.singularHomologyIso`,
  `PaperLib.ContinuousMap.IsWeakHomotopyEquivalence.spanSingularHomologyMap`,
  `PaperLib.Set.coverFiberGlue`, `PaperLib.Set.IsGluingCover`,
  `PaperLib.LinearMap.IsTreePathMap`, `PaperLib.LinearMap.treeLiftChain`.

## Main results

- `PaperLib.GradedRing.isDegreeOneDifferential_of_isDGAlgebra`,
  `PaperLib.GradedRing.IsTripleMasseyPair.tripleMasseyCochain_mem_two`,
  `PaperLib.GradedRing.IsTripleMasseyPair.d_tripleMasseyCochain`,
  `PaperLib.GradedRing.IsTripleMasseyPair.tripleMasseyCochain_sub_mem_masseyIndeterminacy`:
  triple Massey $2$-cocycle theorem and indeterminacy coset structure.
- `PaperLib.GradedRing.isLinkExteriorEval_iff_masseyIndeterminacy_le_ker`,
  `PaperLib.GradedRing.IsLinkExteriorEval.milnorTripleLinking_eq_of_isTripleMasseyPair`,
  `PaperLib.GradedRing.milnorTripleLinking_swap_of_skew`,
  `PaperLib.GradedRing.IsTripleMasseyPair.cupTripleEval_eq_zero`:
  defining-pair invariance, skew-reversal symmetry, and primary cup-form vanishing.
- `PaperLib.ExteriorAlgebra.eq_liftGradedDerivation`,
  `PaperLib.ExteriorAlgebra.isDegreeOneDifferential_liftGradedDerivation_iff`,
  `PaperLib.ExteriorAlgebra.milnorTripleLinking_heisenberg`,
  `PaperLib.ExteriorAlgebra.milnorTripleLinking_heisenberg_ne_zero`:
  graded derivations on exterior algebras and the integral Heisenberg witness (`-2 ≠ 0`).
- `PaperLib.ContinuousMap.IsWeakHomotopyEquivalence.comp_singularHomologyMap_eq_iff`,
  `PaperLib.ContinuousMap.IsWeakHomotopyEquivalence.spanSingularHomologyMap_roof_comp`,
  `PaperLib.ContinuousMap.IsWeakHomotopyEquivalence.spanSingularHomologyMap_comp_of_homotopic`:
  universal factorization, roof composition, and homotopy invariance of weak homotopy spans.
- `PaperLib.Set.IsGluingCover.surjective_fst_coverFiberGlue`,
  `PaperLib.LinearMap.treeLiftChain_eq_sum_step`,
  `PaperLib.LinearMap.map_treeLiftChain_eq_zero`:
  fiber-gluing projection surjectivity and closed cyclic tree-path $1$-cycles.

## References

* W. S. Massey, *Some higher order cohomology operations*, Symposium Internacional de Topología
  Algebraica (1958), 145–154.
* J. Milnor, *Link groups*, Ann. of Math. (2) **59** (1954), 177–195.
* [A. Hatcher, *Algebraic topology*][hatcher02] (2002), Cambridge: Cambridge University Press,
  Sections 3.2, 3.3, and 4.1 (Proposition 4.21), ISBN 0-521-79540-0, Zbl 1044.55001.
* C. A. Weibel, *An Introduction to Homological Algebra*, Cambridge Studies in Advanced
  Mathematics **38**, Cambridge University Press (1994), Chapter 1,
  doi:10.1017/CBO9781139644136, ISBN 0-521-43500-5, MR1269324.

## Tags

Massey product, Milnor linking invariant, differential graded ring, exterior algebra,
weak homotopy equivalence, singular homology, tree-path cocycle
-/

public section

open CategoryTheory Limits AlgebraicTopology
open scoped ContinuousMap

universe w u

namespace PaperLib

/-! ### Graded differentials, `TauCeti.IsDGAlgebra` bridge, and triple Massey products -/

namespace GradedRing

/-- An additive endomorphism $d \colon A \to+ A$ on an $\mathbb{N}$-graded ring $(A, \mathcal{A})$
is a *degree-$1$ graded differential* if $d(\mathcal{A}_n) \subseteq \mathcal{A}_{n+1}$,
$d(d(a)) = 0$, and $d(xy) = d(x)y + (-1)^p x d(y)$ for $x \in \mathcal{A}_p$,
$y \in \mathcal{A}_q$. -/
class IsDegreeOneDifferential {A σ : Type*} [Ring A] [SetLike σ A] [AddSubgroupClass σ A]
    (𝒜 : ℕ → σ) [SetLike.GradedMonoid 𝒜] (d : A →+ A) : Prop where
  /-- The differential raises homogeneous degree by $1$. -/
  map_mem : ∀ {n : ℕ} {x : A}, x ∈ 𝒜 n → d x ∈ 𝒜 (n + 1)
  /-- The differential squares to zero. -/
  d_comp_d : ∀ a : A, d (d a) = 0
  /-- The Koszul graded Leibniz rule on homogeneous elements. -/
  leibniz : ∀ {p q : ℕ} {x y : A}, x ∈ 𝒜 p → y ∈ 𝒜 q →
    d (x * y) = d x * y + (-1 : ℤ) ^ p • (x * d y)

/-- Restricting a $\mathbb{Z}$-indexed `SetLike.GradedMonoid` to $\mathbb{N}$. -/
scoped instance instGradedMonoidNatCast {A σ : Type*} [Monoid A] [SetLike σ A]
    (ℬ : ℤ → σ) [SetLike.GradedMonoid ℬ] : SetLike.GradedMonoid (fun n : ℕ ↦ ℬ (n : ℤ)) where
  one_mem := SetLike.one_mem_graded ℬ
  mul_mem _ _ _ _ hi hj := by rw [Nat.cast_add]; exact SetLike.mul_mem_graded hi hj

/-- **Bridge from `TauCeti.IsDGAlgebra` to
`PaperLib.GradedRing.IsDegreeOneDifferential`**. -/
theorem isDegreeOneDifferential_of_isDGAlgebra {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    {ℬ : ℤ → Submodule R A} [GradedAlgebra ℬ] {d_lin : A →ₗ[R] A}
    (h : TauCeti.IsDGAlgebra ℬ d_lin) :
    IsDegreeOneDifferential (fun n : ℕ ↦ ℬ (n : ℤ)) d_lin.toAddMonoidHom where
  map_mem hx := by rw [Nat.cast_add, Nat.cast_one]; exact h.map_mem hx
  d_comp_d := h.sq_zero
  leibniz {p} _ {x y} hx _ := by
    have hsign : ((p : ℤ).negOnePow : ℤ) = (-1 : ℤ) ^ p := by simp [Int.negOnePow_def]
    simpa only [LinearMap.toAddMonoidHom_coe, Units.smul_def, hsign] using h.leibniz hx y

section DifferentialAndMassey

variable {A σ : Type*} [Ring A] [SetLike σ A] [AddSubgroupClass σ A]

/-- Characterization of `PaperLib.GradedRing.IsDegreeOneDifferential` by degree shift,
square-zero, and the Koszul graded Leibniz rule. -/
@[grind =]
theorem isDegreeOneDifferential_iff (𝒜 : ℕ → σ) [SetLike.GradedMonoid 𝒜]
    (d : A →+ A) : IsDegreeOneDifferential 𝒜 d ↔
      (∀ {n : ℕ} {x : A}, x ∈ 𝒜 n → d x ∈ 𝒜 (n + 1)) ∧ (∀ a : A, d (d a) = 0) ∧
        (∀ {p q : ℕ} {x y : A}, x ∈ 𝒜 p → y ∈ 𝒜 q →
          d (x * y) = d x * y + (-1 : ℤ) ^ p • (x * d y)) :=
  ⟨fun h ↦ ⟨h.map_mem, h.d_comp_d, h.leibniz⟩, fun ⟨hm, hdd, hl⟩ ↦ ⟨hm, hdd, hl⟩⟩

/-- Degree-$1$ Leibniz specialization $d(xy) = d(x)y - x d(y)$ for $x \in \mathcal{A}_1$. -/
theorem IsDegreeOneDifferential.leibniz_one {𝒜 : ℕ → σ} [SetLike.GradedMonoid 𝒜] {d : A →+ A}
    [IsDegreeOneDifferential 𝒜 d] {q : ℕ} {x y : A} (hx : x ∈ 𝒜 1) (hy : y ∈ 𝒜 q) :
    d (x * y) = d x * y - x * d y := by
  rw [IsDegreeOneDifferential.leibniz hx hy, pow_one, neg_one_smul, sub_eq_add_neg]

/-- In any graded ring with a degree-$1$ differential $d$, `d.range ≤ d.ker`. -/
theorem IsDegreeOneDifferential.range_le_ker (𝒜 : ℕ → σ) [SetLike.GradedMonoid 𝒜] (d : A →+ A)
    [IsDegreeOneDifferential 𝒜 d] : d.range ≤ d.ker := by
  rintro _ ⟨x, rfl⟩; exact IsDegreeOneDifferential.d_comp_d (𝒜 := 𝒜) x

/-- Product closure of homogeneous cocycles: $dx = 0$ and $dy = 0$ imply $d(xy) = 0$. -/
theorem IsDegreeOneDifferential.d_mul_eq_zero {𝒜 : ℕ → σ} [SetLike.GradedMonoid 𝒜] {d : A →+ A}
    [IsDegreeOneDifferential 𝒜 d] {p q : ℕ} {x y : A} (hx : x ∈ 𝒜 p) (hy : y ∈ 𝒜 q)
    (hdx : d x = 0) (hdy : d y = 0) : d (x * y) = 0 := by
  rw [IsDegreeOneDifferential.leibniz hx hy, hdx, hdy, zero_mul, mul_zero, smul_zero, add_zero]

/-- The zero additive endomorphism `0 : A →+ A` is a degree-$1$ differential. -/
instance instIsDegreeOneDifferentialZero (𝒜 : ℕ → σ) [SetLike.GradedMonoid 𝒜] :
    IsDegreeOneDifferential 𝒜 (0 : A →+ A) :=
  ⟨fun _ ↦ zero_mem _, fun _ ↦ rfl, fun _ _ ↦ by simp⟩

/-- Additive subgroup $Z^1(\mathcal{A}, d) = \mathcal{A}_1 \cap \ker(d) \le A$ of $1$-cocycles. -/
def degreeOneCocycles (𝒜 : ℕ → σ) (d : A →+ A) : AddSubgroup A := AddSubgroup.ofClass (𝒜 1) ⊓ d.ker

/-- Definitional unfolding of `PaperLib.GradedRing.degreeOneCocycles`. -/
theorem degreeOneCocycles_def (𝒜 : ℕ → σ) (d : A →+ A) :
    degreeOneCocycles 𝒜 d = AddSubgroup.ofClass (𝒜 1) ⊓ d.ker := (rfl)

/-- Membership in `PaperLib.GradedRing.degreeOneCocycles 𝒜 d` means degree $1$ and $d z = 0$. -/
@[grind =]
theorem mem_degreeOneCocycles_iff (𝒜 : ℕ → σ) (d : A →+ A) (z : A) :
    z ∈ degreeOneCocycles 𝒜 d ↔ z ∈ 𝒜 1 ∧ d z = 0 := Iff.rfl

/-- Triple Massey defining pair: $u_i \in Z^1(\mathcal{A}, d)$, $a_{12}, a_{23} \in \mathcal{A}_1$,
$d(a_{12}) = u_1 u_2$, and $d(a_{23}) = u_2 u_3$. -/
def IsTripleMasseyPair (𝒜 : ℕ → σ) (d : A →+ A) (u₁ u₂ u₃ a₁₂ a₂₃ : A) : Prop :=
  u₁ ∈ degreeOneCocycles 𝒜 d ∧ u₂ ∈ degreeOneCocycles 𝒜 d ∧ u₃ ∈ degreeOneCocycles 𝒜 d ∧
    a₁₂ ∈ 𝒜 1 ∧ a₂₃ ∈ 𝒜 1 ∧ d a₁₂ = u₁ * u₂ ∧ d a₂₃ = u₂ * u₃

/-- Unfolding of `PaperLib.GradedRing.IsTripleMasseyPair`. -/
@[grind =]
theorem isTripleMasseyPair_iff (𝒜 : ℕ → σ) (d : A →+ A) (u₁ u₂ u₃ a₁₂ a₂₃ : A) :
    IsTripleMasseyPair 𝒜 d u₁ u₂ u₃ a₁₂ a₂₃ ↔
      u₁ ∈ degreeOneCocycles 𝒜 d ∧ u₂ ∈ degreeOneCocycles 𝒜 d ∧ u₃ ∈ degreeOneCocycles 𝒜 d ∧
        a₁₂ ∈ 𝒜 1 ∧ a₂₃ ∈ 𝒜 1 ∧ d a₁₂ = u₁ * u₂ ∧ d a₂₃ = u₂ * u₃ := Iff.rfl

/-- Shifting $(a_{12}, a_{23})$ by degree-$1$ cocycles preserves `IsTripleMasseyPair`. -/
theorem IsTripleMasseyPair.add_degreeOneCocycles {𝒜 : ℕ → σ} {d : A →+ A}
    {u₁ u₂ u₃ a₁₂ a₂₃ z₁₂ z₂₃ : A} (h : IsTripleMasseyPair 𝒜 d u₁ u₂ u₃ a₁₂ a₂₃)
    (hz₁₂ : z₁₂ ∈ degreeOneCocycles 𝒜 d) (hz₂₃ : z₂₃ ∈ degreeOneCocycles 𝒜 d) :
    IsTripleMasseyPair 𝒜 d u₁ u₂ u₃ (a₁₂ + z₁₂) (a₂₃ + z₂₃) := by
  rw [mem_degreeOneCocycles_iff] at hz₁₂ hz₂₃
  rcases h with ⟨hu₁, hu₂, hu₃, ha₁₂, ha₂₃, hda₁₂, hda₂₃⟩
  exact ⟨hu₁, hu₂, hu₃, add_mem ha₁₂ hz₁₂.1, add_mem ha₂₃ hz₂₃.1,
    by rw [map_add, hda₁₂, hz₁₂.2, add_zero], by rw [map_add, hda₂₃, hz₂₃.2, add_zero]⟩

/-- The *triple Massey cochain* $a_{12} u_3 + u_1 a_{23} \in A$. -/
def tripleMasseyCochain (u₁ u₃ a₁₂ a₂₃ : A) : A := a₁₂ * u₃ + u₁ * a₂₃

/-- Evaluation formula for `PaperLib.GradedRing.tripleMasseyCochain`. -/
@[grind =]
theorem tripleMasseyCochain_apply (u₁ u₃ a₁₂ a₂₃ : A) :
    tripleMasseyCochain u₁ u₃ a₁₂ a₂₃ = a₁₂ * u₃ + u₁ * a₂₃ := (rfl)

/-- Shifting $(a_{12}, a_{23})$ by $(z_{12}, z_{23})$ adds $z_{12} u_3 + u_1 z_{23}$. -/
theorem tripleMasseyCochain_add_bounding (u₁ u₃ a₁₂ a₂₃ z₁₂ z₂₃ : A) :
    tripleMasseyCochain u₁ u₃ (a₁₂ + z₁₂) (a₂₃ + z₂₃) =
      tripleMasseyCochain u₁ u₃ a₁₂ a₂₃ + (z₁₂ * u₃ + u₁ * z₂₃) := by
  simp only [tripleMasseyCochain_apply, add_mul, mul_add]; abel

/-- Homogeneity: `tripleMasseyCochain` of any defining pair lies in `𝒜 2`. -/
theorem IsTripleMasseyPair.tripleMasseyCochain_mem_two {𝒜 : ℕ → σ} [SetLike.GradedMonoid 𝒜]
    {d : A →+ A} {u₁ u₂ u₃ a₁₂ a₂₃ : A} (hM : IsTripleMasseyPair 𝒜 d u₁ u₂ u₃ a₁₂ a₂₃) :
    tripleMasseyCochain u₁ u₃ a₁₂ a₂₃ ∈ 𝒜 2 := by
  rcases hM with ⟨hu₁, -, hu₃, ha₁₂, ha₂₃, -, -⟩; rw [mem_degreeOneCocycles_iff] at hu₁ hu₃
  exact add_mem (SetLike.mul_mem_graded ha₁₂ hu₃.1) (SetLike.mul_mem_graded hu₁.1 ha₂₃)

/-- **Triple Massey $2$-cocycle theorem**: $d(a_{12} u_3 + u_1 a_{23}) = 0$. -/
theorem IsTripleMasseyPair.d_tripleMasseyCochain {𝒜 : ℕ → σ} [SetLike.GradedMonoid 𝒜]
    {d : A →+ A} [IsDegreeOneDifferential 𝒜 d] {u₁ u₂ u₃ a₁₂ a₂₃ : A}
    (hM : IsTripleMasseyPair 𝒜 d u₁ u₂ u₃ a₁₂ a₂₃) :
    d (tripleMasseyCochain u₁ u₃ a₁₂ a₂₃) = 0 := by
  rcases hM with ⟨hu₁, -, hu₃, ha₁₂, ha₂₃, hda₁₂, hda₂₃⟩; rw [mem_degreeOneCocycles_iff] at hu₁ hu₃
  rw [tripleMasseyCochain_apply, map_add, IsDegreeOneDifferential.leibniz_one ha₁₂ hu₃.1,
    IsDegreeOneDifferential.leibniz_one hu₁.1 ha₂₃, hda₁₂, hu₃.2, hu₁.2, hda₂₃, mul_zero, sub_zero,
    zero_mul, zero_sub, mul_assoc, add_neg_cancel]

/-- Difference identity for two triple Massey cochains sharing $(u_1, u_3)$. -/
theorem tripleMasseyCochain_sub (u₁ u₃ a₁₂ a₂₃ a'₁₂ a'₂₃ : A) :
    tripleMasseyCochain u₁ u₃ a'₁₂ a'₂₃ - tripleMasseyCochain u₁ u₃ a₁₂ a₂₃ =
      (a'₁₂ - a₁₂) * u₃ + u₁ * (a'₂₃ - a₂₃) := by
  simp only [tripleMasseyCochain_apply, sub_mul, mul_sub]; abel

/-- *Massey indeterminacy subgroup* $Z^1(\mathcal{A}, d) u_3 + u_1 Z^1(\mathcal{A}, d) \le A$. -/
def masseyIndeterminacy (𝒜 : ℕ → σ) (d : A →+ A) (u₁ u₃ : A) : AddSubgroup A :=
  AddSubgroup.map (AddMonoidHom.mulRight u₃) (degreeOneCocycles 𝒜 d) ⊔
    AddSubgroup.map (AddMonoidHom.mulLeft u₁) (degreeOneCocycles 𝒜 d)

/-- Definitional unfolding of `PaperLib.GradedRing.masseyIndeterminacy`. -/
theorem masseyIndeterminacy_def (𝒜 : ℕ → σ) (d : A →+ A) (u₁ u₃ : A) :
    masseyIndeterminacy 𝒜 d u₁ u₃ =
      AddSubgroup.map (AddMonoidHom.mulRight u₃) (degreeOneCocycles 𝒜 d) ⊔
        AddSubgroup.map (AddMonoidHom.mulLeft u₁) (degreeOneCocycles 𝒜 d) := (rfl)

/-- Membership characterization of `PaperLib.GradedRing.masseyIndeterminacy 𝒜 d u₁ u₃`. -/
@[grind =]
theorem mem_masseyIndeterminacy_iff (𝒜 : ℕ → σ) (d : A →+ A) (u₁ u₃ c : A) :
    c ∈ masseyIndeterminacy 𝒜 d u₁ u₃ ↔
      ∃ z₁ ∈ degreeOneCocycles 𝒜 d, ∃ z₂ ∈ degreeOneCocycles 𝒜 d, z₁ * u₃ + u₁ * z₂ = c := by
  rw [masseyIndeterminacy_def, AddSubgroup.mem_sup]; constructor
  · rintro ⟨_, ⟨z₁, hz₁, rfl⟩, _, ⟨z₂, hz₂, rfl⟩, rfl⟩; exact ⟨z₁, hz₁, z₂, hz₂, rfl⟩
  · rintro ⟨z₁, hz₁, z₂, hz₂, rfl⟩; exact ⟨_, ⟨z₁, hz₁, rfl⟩, _, ⟨z₂, hz₂, rfl⟩, rfl⟩

/-- **Massey indeterminacy difference theorem**: the difference of two triple Massey cochains of
$(u_1, u_2, u_3)$ lies in `PaperLib.GradedRing.masseyIndeterminacy 𝒜 d u₁ u₃`. -/
theorem IsTripleMasseyPair.tripleMasseyCochain_sub_mem_masseyIndeterminacy {𝒜 : ℕ → σ} {d : A →+ A}
    {u₁ u₂ u₃ a₁₂ a₂₃ a'₁₂ a'₂₃ : A} (h : IsTripleMasseyPair 𝒜 d u₁ u₂ u₃ a₁₂ a₂₃)
    (h' : IsTripleMasseyPair 𝒜 d u₁ u₂ u₃ a'₁₂ a'₂₃) :
    tripleMasseyCochain u₁ u₃ a'₁₂ a'₂₃ - tripleMasseyCochain u₁ u₃ a₁₂ a₂₃ ∈
      masseyIndeterminacy 𝒜 d u₁ u₃ := by
  rcases h with ⟨-, -, -, ha₁₂, ha₂₃, hda₁₂, hda₂₃⟩
  rcases h' with ⟨-, -, -, ha'₁₂, ha'₂₃, hda'₁₂, hda'₂₃⟩
  rw [mem_masseyIndeterminacy_iff, tripleMasseyCochain_sub]
  refine ⟨a'₁₂ - a₁₂, ?_, a'₂₃ - a₂₃, ?_, rfl⟩ <;> rw [mem_degreeOneCocycles_iff]
  · exact ⟨sub_mem ha'₁₂ ha₁₂, by rw [map_sub, hda'₁₂, hda₁₂, sub_self]⟩
  · exact ⟨sub_mem ha'₂₃ ha₂₃, by rw [map_sub, hda'₂₃, hda₂₃, sub_self]⟩

end DifferentialAndMassey

/-! ### Milnor's triple linking invariant, skew-reversal, and trilinear cup-form vanishing -/

section SkewCochainSwap

variable {A σ M : Type*} [Ring A] [SetLike σ A] [AddCommGroup M]

/-- *Milnor's triple linking invariant* $-\mathrm{ev}(a_{12} u_3 + u_1 a_{23}) \in M$. -/
def milnorTripleLinking (ev : A →+ M) (u₁ u₃ a₁₂ a₂₃ : A) : M :=
  -ev (tripleMasseyCochain u₁ u₃ a₁₂ a₂₃)

/-- Evaluation formula for `PaperLib.GradedRing.milnorTripleLinking`. -/
@[grind =]
theorem milnorTripleLinking_apply (ev : A →+ M) (u₁ u₃ a₁₂ a₂₃ : A) :
    milnorTripleLinking ev u₁ u₃ a₁₂ a₂₃ = -ev (tripleMasseyCochain u₁ u₃ a₁₂ a₂₃) := (rfl)

/-- Skew-commutativity on $\mathcal{A}_1$ negates `tripleMasseyCochain` under reversal. -/
theorem tripleMasseyCochain_swap_of_skew {𝒜 : ℕ → σ}
    (hskew : ∀ x ∈ 𝒜 1, ∀ y ∈ 𝒜 1, x * y = -(y * x)) {u₁ u₃ a₁₂ a₂₃ : A}
    (hu₁ : u₁ ∈ 𝒜 1) (hu₃ : u₃ ∈ 𝒜 1) (ha₁₂ : a₁₂ ∈ 𝒜 1) (ha₂₃ : a₂₃ ∈ 𝒜 1) :
    tripleMasseyCochain u₃ u₁ a₂₃ a₁₂ = -tripleMasseyCochain u₁ u₃ a₁₂ a₂₃ := by
  simp only [tripleMasseyCochain_apply, hskew a₂₃ ha₂₃ u₁ hu₁, hskew u₃ hu₃ a₁₂ ha₁₂]; abel

/-- Skew-commutativity on $\mathcal{A}_1$ negates `milnorTripleLinking` under reversal. -/
theorem milnorTripleLinking_swap_of_skew {𝒜 : ℕ → σ}
    (hskew : ∀ x ∈ 𝒜 1, ∀ y ∈ 𝒜 1, x * y = -(y * x)) (ev : A →+ M) {u₁ u₃ a₁₂ a₂₃ : A}
    (hu₁ : u₁ ∈ 𝒜 1) (hu₃ : u₃ ∈ 𝒜 1) (ha₁₂ : a₁₂ ∈ 𝒜 1) (ha₂₃ : a₂₃ ∈ 𝒜 1) :
    milnorTripleLinking ev u₃ u₁ a₂₃ a₁₂ = -milnorTripleLinking ev u₁ u₃ a₁₂ a₂₃ := by
  rw [milnorTripleLinking_apply, milnorTripleLinking_apply,
    tripleMasseyCochain_swap_of_skew hskew hu₁ hu₃ ha₁₂ ha₂₃, map_neg, neg_neg]

end SkewCochainSwap

section MilnorAndCup

variable {A σ M : Type*} [Ring A] [SetLike σ A] [AddSubgroupClass σ A] [AddCommGroup M]

/-- Link-exterior evaluation: $\forall z \in Z^1(\mathcal{A}, d),\; \mathrm{ev}(z u_3) = 0 \land
\mathrm{ev}(u_1 z) = 0$. -/
def IsLinkExteriorEval (𝒜 : ℕ → σ) (d : A →+ A) (u₁ u₃ : A) (ev : A →+ M) : Prop :=
  ∀ z ∈ degreeOneCocycles 𝒜 d, ev (z * u₃) = 0 ∧ ev (u₁ * z) = 0

/-- Unfolding of `PaperLib.GradedRing.IsLinkExteriorEval`. -/
@[grind =]
theorem isLinkExteriorEval_iff (𝒜 : ℕ → σ) (d : A →+ A) (u₁ u₃ : A) (ev : A →+ M) :
    IsLinkExteriorEval 𝒜 d u₁ u₃ ev ↔
      ∀ z ∈ degreeOneCocycles 𝒜 d, ev (z * u₃) = 0 ∧ ev (u₁ * z) = 0 := Iff.rfl

/-- **Kernel characterization**: `IsLinkExteriorEval` iff `masseyIndeterminacy ≤ ev.ker`. -/
theorem isLinkExteriorEval_iff_masseyIndeterminacy_le_ker (𝒜 : ℕ → σ) (d : A →+ A) (u₁ u₃ : A)
    (ev : A →+ M) : IsLinkExteriorEval 𝒜 d u₁ u₃ ev ↔ masseyIndeterminacy 𝒜 d u₁ u₃ ≤ ev.ker := by
  rw [isLinkExteriorEval_iff, masseyIndeterminacy_def, sup_le_iff,
    AddSubgroup.map_le_iff_le_comap, AddSubgroup.map_le_iff_le_comap]
  exact ⟨fun h ↦ ⟨fun z hz ↦ (h z hz).1, fun z hz ↦ (h z hz).2⟩,
    fun ⟨h₁, h₂⟩ z hz ↦ ⟨h₁ hz, h₂ hz⟩⟩

/-- **Invariance across defining pairs** of `milnorTripleLinking` under `IsLinkExteriorEval`. -/
theorem IsLinkExteriorEval.milnorTripleLinking_eq_of_isTripleMasseyPair {𝒜 : ℕ → σ} {d : A →+ A}
    {u₁ u₂ u₃ a₁₂ a₂₃ a'₁₂ a'₂₃ : A} {ev : A →+ M} (hev : IsLinkExteriorEval 𝒜 d u₁ u₃ ev)
    (h : IsTripleMasseyPair 𝒜 d u₁ u₂ u₃ a₁₂ a₂₃)
    (h' : IsTripleMasseyPair 𝒜 d u₁ u₂ u₃ a'₁₂ a'₂₃) :
    milnorTripleLinking ev u₁ u₃ a'₁₂ a'₂₃ = milnorTripleLinking ev u₁ u₃ a₁₂ a₂₃ := by
  have hmem : tripleMasseyCochain u₁ u₃ a'₁₂ a'₂₃ - tripleMasseyCochain u₁ u₃ a₁₂ a₂₃ ∈ ev.ker :=
    (isLinkExteriorEval_iff_masseyIndeterminacy_le_ker 𝒜 d u₁ u₃ ev).mp hev
      (h.tripleMasseyCochain_sub_mem_masseyIndeterminacy h')
  rw [AddMonoidHom.mem_ker, map_sub, sub_eq_zero] at hmem
  rw [milnorTripleLinking_apply, milnorTripleLinking_apply, hmem]

/-- Skew-reversal: $(-a_{23}, -a_{12})$ is a triple Massey defining pair for $(u_3, u_2, u_1)$. -/
theorem IsTripleMasseyPair.swap_of_skew {𝒜 : ℕ → σ} {d : A →+ A}
    (hskew : ∀ x ∈ 𝒜 1, ∀ y ∈ 𝒜 1, x * y = -(y * x)) {u₁ u₂ u₃ a₁₂ a₂₃ : A}
    (h : IsTripleMasseyPair 𝒜 d u₁ u₂ u₃ a₁₂ a₂₃) :
    IsTripleMasseyPair 𝒜 d u₃ u₂ u₁ (-a₂₃) (-a₁₂) := by
  rcases h with ⟨hu₁, hu₂, hu₃, ha₁₂, ha₂₃, hda₁₂, hda₂₃⟩
  have hu₁' := (mem_degreeOneCocycles_iff 𝒜 d u₁).mp hu₁
  have hu₂' := (mem_degreeOneCocycles_iff 𝒜 d u₂).mp hu₂
  have hu₃' := (mem_degreeOneCocycles_iff 𝒜 d u₃).mp hu₃
  exact ⟨hu₃, hu₂, hu₁, neg_mem ha₂₃, neg_mem ha₁₂,
    by rw [map_neg, hda₂₃, hskew u₃ hu₃'.1 u₂ hu₂'.1],
    by rw [map_neg, hda₁₂, hskew u₂ hu₂'.1 u₁ hu₁'.1]⟩

/-- Skew-commutativity makes `IsLinkExteriorEval` symmetric in $(u_1, u_3) \in \mathcal{A}_1^2$. -/
theorem isLinkExteriorEval_comm_of_skew {𝒜 : ℕ → σ} {d : A →+ A}
    (hskew : ∀ x ∈ 𝒜 1, ∀ y ∈ 𝒜 1, x * y = -(y * x)) {u₁ u₃ : A}
    (hu₁ : u₁ ∈ 𝒜 1) (hu₃ : u₃ ∈ 𝒜 1) (ev : A →+ M) :
    IsLinkExteriorEval 𝒜 d u₁ u₃ ev ↔ IsLinkExteriorEval 𝒜 d u₃ u₁ ev := by
  have step : ∀ {v₁ v₃ : A}, v₁ ∈ 𝒜 1 → v₃ ∈ 𝒜 1 →
      IsLinkExteriorEval 𝒜 d v₁ v₃ ev → IsLinkExteriorEval 𝒜 d v₃ v₁ ev :=
    fun {v₁ v₃} hv₁ hv₃ h z hz ↦ by
      have hz₁ : z ∈ 𝒜 1 := ((mem_degreeOneCocycles_iff 𝒜 d z).mp hz).1
      exact ⟨by rw [hskew z hz₁ v₁ hv₁, map_neg, (h z hz).2, neg_zero],
        by rw [hskew v₃ hv₃ z hz₁, map_neg, (h z hz).1, neg_zero]⟩
  exact ⟨step hu₁ hu₃, step hu₃ hu₁⟩

end MilnorAndCup

section CupTripleEval

variable {A M : Type*} [Ring A] [AddCommMonoid M]

/-- Primary trilinear cup-product form $\Lambda_{\mathrm{ev}}(x, y, z) = \mathrm{ev}((xy)z)$. -/
def cupTripleEval (ev : A →+ M) (x y z : A) : M := ev ((x * y) * z)

/-- Evaluation formula for `PaperLib.GradedRing.cupTripleEval`. -/
@[grind =]
theorem cupTripleEval_apply (ev : A →+ M) (x y z : A) :
    cupTripleEval ev x y z = ev ((x * y) * z) := (rfl)

/-- Additivity of `cupTripleEval` in each of its three arguments. -/
theorem cupTripleEval_add (ev : A →+ M) (x₁ x₂ y₁ y₂ z₁ z₂ : A) :
    cupTripleEval ev (x₁ + x₂) y₁ z₁ = cupTripleEval ev x₁ y₁ z₁ + cupTripleEval ev x₂ y₁ z₁ ∧
      cupTripleEval ev x₁ (y₁ + y₂) z₁ = cupTripleEval ev x₁ y₁ z₁ + cupTripleEval ev x₁ y₂ z₁ ∧
      cupTripleEval ev x₁ y₁ (z₁ + z₂) = cupTripleEval ev x₁ y₁ z₁ + cupTripleEval ev x₁ y₁ z₂ :=
  ⟨by simp only [cupTripleEval_apply, add_mul, map_add],
    by simp only [cupTripleEval_apply, mul_add, add_mul, map_add],
    by simp only [cupTripleEval_apply, mul_add, map_add]⟩

/-- Associativity identity $\Lambda_{\mathrm{ev}}(x, y, z) = \mathrm{ev}(x(yz))$. -/
theorem cupTripleEval_eq_ev_mul_assoc (ev : A →+ M) (x y z : A) :
    cupTripleEval ev x y z = ev (x * (y * z)) := by rw [cupTripleEval_apply, mul_assoc]

end CupTripleEval

section CupTripleVanishing

variable {A σ M : Type*} [Ring A] [SetLike σ A] [AddSubgroupClass σ A] [AddCommGroup M]

/-- Integer-scalar trilinearity of `cupTripleEval`. -/
theorem cupTripleEval_zsmul (ev : A →+ M) (n : ℤ) (x y z : A) :
    cupTripleEval ev (n • x) y z = n • cupTripleEval ev x y z ∧
      cupTripleEval ev x (n • y) z = n • cupTripleEval ev x y z ∧
      cupTripleEval ev x y (n • z) = n • cupTripleEval ev x y z :=
  ⟨by rw [cupTripleEval_apply, smul_mul_assoc, smul_mul_assoc, map_zsmul, cupTripleEval_apply],
   by rw [cupTripleEval_apply, mul_smul_comm, smul_mul_assoc, map_zsmul, cupTripleEval_apply],
   by rw [cupTripleEval_apply, mul_smul_comm, map_zsmul, cupTripleEval_apply]⟩

/-- **Cup-form vanishing on Massey triples** when $\mathrm{ev}$ kills $d(\mathcal{A}_2)$. -/
theorem IsTripleMasseyPair.cupTripleEval_eq_zero {𝒜 : ℕ → σ} [SetLike.GradedMonoid 𝒜]
    {d : A →+ A} [IsDegreeOneDifferential 𝒜 d] {ev : A →+ M} (hev : ∀ c ∈ 𝒜 2, ev (d c) = 0)
    {u₁ u₂ u₃ a₁₂ a₂₃ : A} (hM : IsTripleMasseyPair 𝒜 d u₁ u₂ u₃ a₁₂ a₂₃) :
    cupTripleEval ev u₁ u₂ u₃ = 0 := by
  rcases hM with ⟨-, -, hu₃, ha₁₂, -, hda₁₂, -⟩; rw [mem_degreeOneCocycles_iff] at hu₃
  have hleib := IsDegreeOneDifferential.leibniz_one (𝒜 := 𝒜) (d := d) ha₁₂ hu₃.1
  rw [hu₃.2, mul_zero, sub_zero] at hleib; rw [cupTripleEval_apply, ← hda₁₂, ← hleib]
  exact hev (a₁₂ * u₃) (SetLike.mul_mem_graded ha₁₂ hu₃.1)

end CupTripleVanishing

end GradedRing

/-! ### Graded derivations on exterior algebras and the Heisenberg nilmanifold witness -/

namespace ExteriorAlgebra

open _root_.ExteriorAlgebra

section LiftGradedDerivation

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

private def liftGradedDerivationStep (δ : M →ₗ[R] ⋀[R]^2 M) :
    M →ₗ[R] (_root_.ExteriorAlgebra R M × _root_.ExteriorAlgebra R M) →ₗ[R]
      _root_.ExteriorAlgebra R M :=
  LinearMap.mk₂ R (fun m p ↦ (δ m : _root_.ExteriorAlgebra R M) * p.1 - ι R m * p.2)
    (fun _ _ _ ↦ by simp only [map_add, Submodule.coe_add, add_mul]; abel)
    (fun _ _ _ ↦ by simp only [map_smul, SetLike.val_smul, smul_mul_assoc, smul_sub])
    (fun _ _ _ ↦ by simp only [Prod.fst_add, Prod.snd_add, mul_add]; abel)
    (fun _ _ _ ↦ by simp only [Prod.smul_fst, Prod.smul_snd, mul_smul_comm, smul_sub])

private lemma liftGradedDerivationStep_cond (δ : M →ₗ[R] ⋀[R]^2 M) (m : M)
    (x fx : _root_.ExteriorAlgebra R M) :
    liftGradedDerivationStep δ m
        (CliffordAlgebra.ι 0 m * x, liftGradedDerivationStep δ m (x, fx)) =
      (0 : QuadraticForm R M) m • fx := by
  have hcomm : ι R m * (δ m : _root_.ExteriorAlgebra R M) =
      (δ m : _root_.ExteriorAlgebra R M) * ι R m := by
    simpa using ι_mul_eq_neg_one_pow_smul_mul (δ m).2 m
  change (δ m : _root_.ExteriorAlgebra R M) * (ι R m * x) -
      ι R m * ((δ m : _root_.ExteriorAlgebra R M) * x - ι R m * fx) = (0 : R) • fx
  rw [mul_sub, ← mul_assoc, ← mul_assoc, ← mul_assoc, ι_sq_zero, zero_mul, sub_zero, hcomm,
    sub_self, zero_smul]

/-- Unique degree-$1$ graded derivation on `_root_.ExteriorAlgebra R M` extending
$\delta \colon M \to \bigwedge^2_R M$. -/
noncomputable def liftGradedDerivation (δ : M →ₗ[R] ⋀[R]^2 M) :
    _root_.ExteriorAlgebra R M →ₗ[R] _root_.ExteriorAlgebra R M :=
  CliffordAlgebra.foldr' 0 (liftGradedDerivationStep δ) (liftGradedDerivationStep_cond δ) 0

/-- `PaperLib.ExteriorAlgebra.liftGradedDerivation` vanishes on scalar elements from `R`. -/
@[simp, grind =]
theorem liftGradedDerivation_algebraMap (δ : M →ₗ[R] ⋀[R]^2 M) (r : R) :
    liftGradedDerivation δ (algebraMap R (_root_.ExteriorAlgebra R M) r) = 0 := by
  simp [liftGradedDerivation, CliffordAlgebra.foldr'_algebraMap]

/-- `PaperLib.ExteriorAlgebra.liftGradedDerivation` vanishes on `1`. -/
@[simp, grind =]
theorem liftGradedDerivation_one (δ : M →ₗ[R] ⋀[R]^2 M) :
    liftGradedDerivation δ 1 = 0 := by simpa using liftGradedDerivation_algebraMap δ 1

/-- Left-generator recursion $d_\delta(\iota(m) x) = \delta(m) x - \iota(m)\,d_\delta(x)$ for
`PaperLib.ExteriorAlgebra.liftGradedDerivation`. -/
theorem liftGradedDerivation_iota_mul (δ : M →ₗ[R] ⋀[R]^2 M) (m : M)
    (x : _root_.ExteriorAlgebra R M) :
    liftGradedDerivation δ (ι R m * x) =
      (δ m : _root_.ExteriorAlgebra R M) * x - ι R m * liftGradedDerivation δ x :=
  CliffordAlgebra.foldr'_ι_mul 0 (liftGradedDerivationStep δ) (liftGradedDerivationStep_cond δ) 0
    m x

/-- `PaperLib.ExteriorAlgebra.liftGradedDerivation δ` extends `δ` on degree-$1$ generators
`ι R m`. -/
@[simp, grind =]
theorem liftGradedDerivation_iota (δ : M →ₗ[R] ⋀[R]^2 M) (m : M) :
    liftGradedDerivation δ (ι R m) = (δ m : _root_.ExteriorAlgebra R M) := by
  simpa using liftGradedDerivation_iota_mul δ m 1

/-- Koszul graded Leibniz rule for `PaperLib.ExteriorAlgebra.liftGradedDerivation` on
$x \in \bigwedge^p_R M$. -/
theorem liftGradedDerivation_mul (δ : M →ₗ[R] ⋀[R]^2 M) {p : ℕ} {x : _root_.ExteriorAlgebra R M}
    (hx : x ∈ ⋀[R]^p M) (y : _root_.ExteriorAlgebra R M) : liftGradedDerivation δ (x * y) =
      liftGradedDerivation δ x * y + (-1 : ℤ) ^ p • (x * liftGradedDerivation δ y) := by
  rw [← ιMulti_span_fixedDegree] at hx; induction hx using Submodule.span_induction with
  | zero => simp
  | add _ _ _ _ ih₁ ih₂ =>
    rw [add_mul, map_add, map_add, ih₁, ih₂, add_mul, add_mul, smul_add]; abel
  | smul r _ _ ih =>
    rw [smul_mul_assoc, map_smul, map_smul, ih, smul_add, smul_mul_assoc, smul_mul_assoc, smul_comm]
  | mem _ hu =>
    obtain ⟨v, rfl⟩ := hu; induction p with
    | zero => simp [ιMulti_zero_apply]
    | succ p ihp =>
      rw [ιMulti_succ_apply, mul_assoc, liftGradedDerivation_iota_mul,
        liftGradedDerivation_iota_mul, sub_mul, ihp (Matrix.vecTail v), mul_add, mul_smul_comm,
        pow_succ', neg_one_mul, neg_zsmul]
      simp only [mul_assoc]; abel

/-- Any $R$-linear endomorphism of `_root_.ExteriorAlgebra R M` vanishing on $1$ and satisfying
$D(\iota(m) x) = \delta(m) x - \iota(m)\,D(x)$ equals `liftGradedDerivation δ`. -/
theorem eq_liftGradedDerivation_of_iota_mul {δ : M →ₗ[R] ⋀[R]^2 M}
    {D : _root_.ExteriorAlgebra R M →ₗ[R] _root_.ExteriorAlgebra R M} (h1 : D 1 = 0)
    (hι : ∀ (m : M) (x : _root_.ExteriorAlgebra R M),
      D (ι R m * x) = (δ m : _root_.ExteriorAlgebra R M) * x - ι R m * D x) :
    D = liftGradedDerivation δ :=
  LinearMap.ext fun x ↦ by
    induction x using CliffordAlgebra.left_induction with
    | algebraMap r =>
      rw [Algebra.algebraMap_eq_smul_one, map_smul, h1, smul_zero,
        ← Algebra.algebraMap_eq_smul_one, liftGradedDerivation_algebraMap]
    | add _ _ ih₁ ih₂ => rw [map_add, map_add, ih₁, ih₂]
    | ι_mul x m ih =>
      change D (ι R m * x) = liftGradedDerivation δ (ι R m * x)
      rw [hι, ih, liftGradedDerivation_iota_mul]

/-- **Uniqueness of `PaperLib.ExteriorAlgebra.liftGradedDerivation`**: any $R$-linear endomorphism
$D$ of `_root_.ExteriorAlgebra R M` extending $\delta$ on $\iota(m)$ and satisfying the Koszul
graded Leibniz rule equals `liftGradedDerivation δ`. -/
theorem eq_liftGradedDerivation {δ : M →ₗ[R] ⋀[R]^2 M}
    {D : _root_.ExteriorAlgebra R M →ₗ[R] _root_.ExteriorAlgebra R M}
    (hι : ∀ m : M, D (ι R m) = (δ m : _root_.ExteriorAlgebra R M))
    (hleib : ∀ {p : ℕ} {x : _root_.ExteriorAlgebra R M}, x ∈ ⋀[R]^p M →
      ∀ y : _root_.ExteriorAlgebra R M, D (x * y) = D x * y + (-1 : ℤ) ^ p • (x * D y)) :
    D = liftGradedDerivation δ := by
  refine eq_liftGradedDerivation_of_iota_mul ?_ fun m y ↦ ?_
  · have h1 := hleib (SetLike.one_mem_graded (fun n : ℕ ↦ ⋀[R]^n M)) 1
    simp only [mul_one, one_mul, pow_zero, one_zsmul] at h1
    exact add_left_cancel (h1.symm.trans (add_zero (D 1)).symm)
  · have hm : ι R m ∈ ⋀[R]^1 M := by
      simpa only [exteriorPower, pow_one] using LinearMap.mem_range_self (ι R) m
    rw [hleib hm y, hι m, pow_one, neg_one_zsmul, sub_eq_add_neg]

/-- `PaperLib.ExteriorAlgebra.liftGradedDerivation` raises exterior degree by $1$. -/
theorem liftGradedDerivation_mem (δ : M →ₗ[R] ⋀[R]^2 M) {n : ℕ} {x : _root_.ExteriorAlgebra R M}
    (hx : x ∈ ⋀[R]^n M) : liftGradedDerivation δ x ∈ ⋀[R]^(n + 1) M := by
  rw [← ιMulti_span_fixedDegree] at hx; induction hx using Submodule.span_induction with
  | zero => simp
  | add _ _ _ _ ih₁ ih₂ => rw [map_add]; exact add_mem ih₁ ih₂
  | smul r _ _ ih => rw [map_smul]; exact Submodule.smul_mem _ r ih
  | mem _ hu =>
    obtain ⟨v, rfl⟩ := hu; induction n with
    | zero => simp [ιMulti_zero_apply]
    | succ n ihn =>
      rw [ιMulti_succ_apply, liftGradedDerivation_iota_mul]; refine sub_mem ?_ ?_
      · have h1 := SetLike.mul_mem_graded (δ (v 0)).2
          (ιMulti_range R n (Set.mem_range_self (Matrix.vecTail v)))
        rwa [show 2 + n = n + 1 + 1 by omega] at h1
      · have hmem₁ : ι R (v 0) ∈ ⋀[R]^1 M := by
          simpa only [exteriorPower, pow_one] using LinearMap.mem_range_self (ι R) (v 0)
        have h2 := SetLike.mul_mem_graded hmem₁ (ihn (Matrix.vecTail v))
        rwa [show 1 + (n + 1) = n + 1 + 1 by omega] at h2

/-- `PaperLib.ExteriorAlgebra.liftGradedDerivation δ` is a degree-$1$ differential iff
$\forall m,\; d(\delta(m)) = 0$. -/
theorem isDegreeOneDifferential_liftGradedDerivation_iff (δ : M →ₗ[R] ⋀[R]^2 M) :
    GradedRing.IsDegreeOneDifferential (fun n : ℕ ↦ ⋀[R]^n M)
        (liftGradedDerivation δ).toAddMonoidHom ↔
      ∀ m : M, liftGradedDerivation δ (δ m : _root_.ExteriorAlgebra R M) = 0 := by
  refine ⟨fun h m ↦ by
    simpa only [LinearMap.toAddMonoidHom_coe, liftGradedDerivation_iota] using h.d_comp_d (ι R m),
    fun hδ ↦ ⟨fun hx ↦ liftGradedDerivation_mem δ hx, fun x ↦ ?_,
      fun hx _ ↦ liftGradedDerivation_mul δ hx _⟩⟩
  change liftGradedDerivation δ (liftGradedDerivation δ x) = 0
  induction x using CliffordAlgebra.left_induction with
  | algebraMap r => simp
  | add _ _ ih₁ ih₂ => rw [map_add, map_add, ih₁, ih₂, add_zero]
  | ι_mul x m ih =>
    change liftGradedDerivation δ (liftGradedDerivation δ (ι R m * x)) = 0
    rw [liftGradedDerivation_iota_mul, map_sub, liftGradedDerivation_mul δ (δ m).2, hδ m, zero_mul,
      zero_add, liftGradedDerivation_iota_mul, ih, mul_zero, sub_zero]; norm_num

end LiftGradedDerivation

section HeisenbergWitness

private noncomputable abbrev heisenbergGen (i : Fin 3) : _root_.ExteriorAlgebra ℤ (Fin 3 → ℤ) :=
  ι ℤ (Pi.basisFun ℤ (Fin 3) i)

private lemma heisenbergGen_mem (i : Fin 3) : heisenbergGen i ∈ ⋀[ℤ]^1 (Fin 3 → ℤ) := by
  simpa only [exteriorPower, pow_one] using LinearMap.mem_range_self (ι ℤ) _

private noncomputable def heisenbergDelta : (Fin 3 → ℤ) →ₗ[ℤ] ⋀[ℤ]^2 (Fin 3 → ℤ) :=
  LinearMap.toSpanSingleton ℤ (⋀[ℤ]^2 (Fin 3 → ℤ))
    ⟨heisenbergGen 0 * heisenbergGen 1,
      SetLike.mul_mem_graded (heisenbergGen_mem 0) (heisenbergGen_mem 1)⟩ ∘ₗ
    LinearMap.proj (2 : Fin 3)

/-- Maurer–Cartan exterior differential $d_{\mathrm{H}}$ on `_root_.ExteriorAlgebra ℤ (Fin 3 → ℤ)`.
-/
noncomputable def heisenbergDiff :
    _root_.ExteriorAlgebra ℤ (Fin 3 → ℤ) →+ _root_.ExteriorAlgebra ℤ (Fin 3 → ℤ) :=
  (liftGradedDerivation heisenbergDelta).toAddMonoidHom

/-- Action of `PaperLib.ExteriorAlgebra.heisenbergDiff` on a degree-$1$ generator `ι ℤ m`. -/
@[simp, grind =]
theorem heisenbergDiff_iota (m : Fin 3 → ℤ) : heisenbergDiff (ι ℤ m) =
    m 2 • (ι ℤ (Pi.basisFun ℤ (Fin 3) 0) * ι ℤ (Pi.basisFun ℤ (Fin 3) 1)) :=
  liftGradedDerivation_iota heisenbergDelta m

/-- `PaperLib.ExteriorAlgebra.heisenbergDiff` is a degree-$1$ graded differential on
$\bigwedge^\bullet \mathbb{Z}^3$. -/
instance instIsDegreeOneDifferentialHeisenbergDiff :
    GradedRing.IsDegreeOneDifferential (fun n : ℕ ↦ ⋀[ℤ]^n (Fin 3 → ℤ)) heisenbergDiff := by
  rw [heisenbergDiff, isDegreeOneDifferential_liftGradedDerivation_iff]; intro m
  change liftGradedDerivation heisenbergDelta (m 2 • (heisenbergGen 0 * heisenbergGen 1)) = 0
  rw [map_zsmul, liftGradedDerivation_iota_mul, liftGradedDerivation_iota]; simp [heisenbergDelta]

private lemma heisenberg_pair_eq {i j : Fin 3} (h : i < j) :
    heisenbergGen i * heisenbergGen j = (Pi.basisFun ℤ (Fin 3)).ExteriorAlgebra {i, j} :=
  (TauCeti.ExteriorAlgebra.basis_pair (Pi.basisFun ℤ (Fin 3)) h).symm

/-- `PaperLib.ExteriorAlgebra.heisenbergDiff` is nonzero on $e_2$. -/
theorem heisenbergDiff_ne_zero : heisenbergDiff (ι ℤ (Pi.basisFun ℤ (Fin 3) 2)) ≠ 0 := by
  rw [heisenbergDiff_iota, Pi.basisFun_apply, Pi.single_eq_same, one_smul,
    heisenberg_pair_eq (show (0 : Fin 3) < 1 by decide)]
  intro h0; have h1 := congrArg ((Pi.basisFun ℤ (Fin 3)).ExteriorAlgebra.coord {0, 1}) h0
  simp [Module.Basis.coord_apply] at h1

private lemma heisenberg_mul_skew {x y : _root_.ExteriorAlgebra ℤ (Fin 3 → ℤ)}
    (hx : x ∈ ⋀[ℤ]^1 (Fin 3 → ℤ)) (hy : y ∈ ⋀[ℤ]^1 (Fin 3 → ℤ)) : x * y = -(y * x) := by
  obtain ⟨u, rfl⟩ : x ∈ LinearMap.range (ι ℤ) := by simpa only [exteriorPower, pow_one] using hx
  obtain ⟨v, rfl⟩ : y ∈ LinearMap.range (ι ℤ) := by simpa only [exteriorPower, pow_one] using hy
  exact eq_neg_of_add_eq_zero_left (ι_add_mul_swap u v)

/-- $(e_2, -e_2)$ is a triple Massey defining pair for $(e_0, e_1, e_0)$. -/
theorem isTripleMasseyPair_heisenberg :
    GradedRing.IsTripleMasseyPair (fun n : ℕ ↦ ⋀[ℤ]^n (Fin 3 → ℤ)) heisenbergDiff
      (ι ℤ (Pi.basisFun ℤ (Fin 3) 0)) (ι ℤ (Pi.basisFun ℤ (Fin 3) 1))
      (ι ℤ (Pi.basisFun ℤ (Fin 3) 0)) (ι ℤ (Pi.basisFun ℤ (Fin 3) 2))
      (-ι ℤ (Pi.basisFun ℤ (Fin 3) 2)) := by
  refine ⟨?_, ?_, ?_, heisenbergGen_mem 2, neg_mem (heisenbergGen_mem 2),
    by rw [heisenbergDiff_iota, Pi.basisFun_apply, Pi.single_eq_same, one_smul], ?_⟩
  · rw [GradedRing.mem_degreeOneCocycles_iff]; exact ⟨heisenbergGen_mem 0, by simp⟩
  · rw [GradedRing.mem_degreeOneCocycles_iff]; exact ⟨heisenbergGen_mem 1, by simp⟩
  · rw [GradedRing.mem_degreeOneCocycles_iff]; exact ⟨heisenbergGen_mem 0, by simp⟩
  · rw [map_neg, heisenbergDiff_iota, Pi.basisFun_apply, Pi.single_eq_same, one_smul,
      heisenberg_mul_skew (heisenbergGen_mem 1) (heisenbergGen_mem 0)]

/-- Bivector link-exterior functional extracting minus the $e_0 \wedge e_2$ coordinate. -/
noncomputable def heisenbergLinkEval : _root_.ExteriorAlgebra ℤ (Fin 3 → ℤ) →+ ℤ :=
  (-((Pi.basisFun ℤ (Fin 3)).ExteriorAlgebra.coord {0, 2})).toAddMonoidHom

/-- Definitional unfolding of `PaperLib.ExteriorAlgebra.heisenbergLinkEval`. -/
theorem heisenbergLinkEval_def : heisenbergLinkEval =
    (-((Pi.basisFun ℤ (Fin 3)).ExteriorAlgebra.coord {0, 2})).toAddMonoidHom := (rfl)

/-- `PaperLib.ExteriorAlgebra.heisenbergLinkEval` is a link-exterior evaluation for $(e_0, e_0)$.
-/
theorem isLinkExteriorEval_heisenbergLinkEval :
    GradedRing.IsLinkExteriorEval (fun n : ℕ ↦ ⋀[ℤ]^n (Fin 3 → ℤ)) heisenbergDiff
      (ι ℤ (Pi.basisFun ℤ (Fin 3) 0)) (ι ℤ (Pi.basisFun ℤ (Fin 3) 0)) heisenbergLinkEval := by
  intro z hz; rw [GradedRing.mem_degreeOneCocycles_iff] at hz; rcases hz with ⟨hz1, hzd⟩
  obtain ⟨m, rfl⟩ : z ∈ LinearMap.range (ι ℤ) := by simpa only [exteriorPower, pow_one] using hz1
  rw [heisenbergDiff_iota, heisenberg_pair_eq (show (0 : Fin 3) < 1 by decide)] at hzd
  have hm2 := congrArg ((Pi.basisFun ℤ (Fin 3)).ExteriorAlgebra.coord {0, 1}) hzd
  rw [map_zsmul, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_eq_same,
    smul_eq_mul, mul_one, map_zero] at hm2
  have hz_eq : ι ℤ m = m 0 • heisenbergGen 0 + m 1 • heisenbergGen 1 := by
    rw [← (ι ℤ).map_smul, ← (ι ℤ).map_smul, ← (ι ℤ).map_add]
    congr 1; ext i; fin_cases i <;> simp [hm2]
  have h10 : heisenbergGen 1 * heisenbergGen 0 =
      -(Pi.basisFun ℤ (Fin 3)).ExteriorAlgebra {0, 1} := by
    rw [heisenberg_mul_skew (heisenbergGen_mem 1) (heisenbergGen_mem 0),
      heisenberg_pair_eq (show (0 : Fin 3) < 1 by decide)]
  rw [hz_eq, add_mul, mul_add, smul_mul_assoc, smul_mul_assoc, mul_smul_comm, mul_smul_comm,
    ι_sq_zero, h10, heisenberg_pair_eq (show (0 : Fin 3) < 1 by decide), smul_zero, zero_add,
    zero_add, smul_neg, map_neg, map_zsmul]
  simp [heisenbergLinkEval_def, Module.Basis.coord_apply,
    (by decide : ({0, 1} : Finset (Fin 3)) ≠ {0, 2})]

/-- **Heisenberg Milnor triple linking evaluation**: `milnorTripleLinking = (-2 : ℤ) ≠ 0`. -/
theorem milnorTripleLinking_heisenberg :
    GradedRing.milnorTripleLinking heisenbergLinkEval
      (ι ℤ (Pi.basisFun ℤ (Fin 3) 0)) (ι ℤ (Pi.basisFun ℤ (Fin 3) 0))
      (ι ℤ (Pi.basisFun ℤ (Fin 3) 2)) (-ι ℤ (Pi.basisFun ℤ (Fin 3) 2)) = (-2 : ℤ) := by
  have h20 : heisenbergGen 2 * heisenbergGen 0 =
      -(Pi.basisFun ℤ (Fin 3)).ExteriorAlgebra {0, 2} := by
    rw [heisenberg_mul_skew (heisenbergGen_mem 2) (heisenbergGen_mem 0),
      heisenberg_pair_eq (show (0 : Fin 3) < 2 by decide)]
  rw [GradedRing.milnorTripleLinking_apply, GradedRing.tripleMasseyCochain_apply, mul_neg, h20,
    heisenberg_pair_eq (show (0 : Fin 3) < 2 by decide), map_add, map_neg]
  simp [heisenbergLinkEval_def, Module.Basis.coord_apply]

/-- Milnor's triple linking invariant on the integral Heisenberg nilmanifold model is nonzero. -/
theorem milnorTripleLinking_heisenberg_ne_zero :
    GradedRing.milnorTripleLinking heisenbergLinkEval
      (ι ℤ (Pi.basisFun ℤ (Fin 3) 0)) (ι ℤ (Pi.basisFun ℤ (Fin 3) 0))
      (ι ℤ (Pi.basisFun ℤ (Fin 3) 2)) (-ι ℤ (Pi.basisFun ℤ (Fin 3) 2)) ≠ 0 := by
  rw [milnorTripleLinking_heisenberg]; decide

end HeisenbergWitness

end ExteriorAlgebra

namespace GradedRing

/-- On $\mathbb{Z}[X]$ with $d = 0$, $(X, X)$ is a triple Massey defining pair for $(X, 0, X)$. -/
theorem isTripleMasseyPair_addMonoidAlgebra :
    IsTripleMasseyPair (AddMonoidAlgebra.grade ℤ : ℕ → Submodule ℤ (AddMonoidAlgebra ℤ ℕ)) 0
      (AddMonoidAlgebra.single 1 1) 0 (AddMonoidAlgebra.single 1 1)
      (AddMonoidAlgebra.single 1 1) (AddMonoidAlgebra.single 1 1) := by
  have h1 : AddMonoidAlgebra.single 1 (1 : ℤ) ∈
      degreeOneCocycles (AddMonoidAlgebra.grade ℤ : ℕ → Submodule ℤ (AddMonoidAlgebra ℤ ℕ)) 0 :=
    (mem_degreeOneCocycles_iff _ 0 _).mpr ⟨AddMonoidAlgebra.single_mem_grade 1 (1 : ℤ), rfl⟩
  exact ⟨h1, (mem_degreeOneCocycles_iff _ 0 0).mpr ⟨zero_mem _, rfl⟩, h1,
    AddMonoidAlgebra.single_mem_grade 1 (1 : ℤ), AddMonoidAlgebra.single_mem_grade 1 (1 : ℤ),
    by simp, by simp⟩

/-- Positive `[Nontrivial]` witness for `IsDegreeOneDifferential` with $d \neq 0$. -/
theorem exists_isDegreeOneDifferential_ne_zero :
    ∃ d : _root_.ExteriorAlgebra ℤ (Fin 3 → ℤ) →+ _root_.ExteriorAlgebra ℤ (Fin 3 → ℤ),
      d ≠ 0 ∧ IsDegreeOneDifferential (fun n : ℕ ↦ ⋀[ℤ]^n (Fin 3 → ℤ)) d :=
  ⟨ExteriorAlgebra.heisenbergDiff,
    fun h ↦ ExteriorAlgebra.heisenbergDiff_ne_zero (DFunLike.congr_fun h _), inferInstance⟩

/-- Negative `[Nontrivial]` witness for `IsDegreeOneDifferential` on $\mathbb{Z}[X]$. -/
theorem exists_not_isDegreeOneDifferential :
    ∃ d : AddMonoidAlgebra ℤ ℕ →+ AddMonoidAlgebra ℤ ℕ,
      ¬ IsDegreeOneDifferential
        (AddMonoidAlgebra.grade ℤ : ℕ → Submodule ℤ (AddMonoidAlgebra ℤ ℕ)) d :=
  ⟨AddMonoidHom.id (AddMonoidAlgebra ℤ ℕ), fun h ↦ one_ne_zero (h.d_comp_d 1)⟩

/-- Positive `[Nontrivial]` witness for `IsTripleMasseyPair` on $\bigwedge^\bullet \mathbb{Z}^3$. -/
theorem exists_isTripleMasseyPair : ∃ u₁ u₂ u₃ a₁₂ a₂₃ : _root_.ExteriorAlgebra ℤ (Fin 3 → ℤ),
    IsTripleMasseyPair (fun n : ℕ ↦ ⋀[ℤ]^n (Fin 3 → ℤ)) ExteriorAlgebra.heisenbergDiff
      u₁ u₂ u₃ a₁₂ a₂₃ := ⟨_, _, _, _, _, ExteriorAlgebra.isTripleMasseyPair_heisenberg⟩

/-- Negative `[Nontrivial]` witness for `IsTripleMasseyPair` on $\mathbb{Z}[X]$ with $d = 0$. -/
theorem exists_not_isTripleMasseyPair : ∃ u₁ u₂ u₃ a₁₂ a₂₃ : AddMonoidAlgebra ℤ ℕ,
    ¬ IsTripleMasseyPair
      (AddMonoidAlgebra.grade ℤ : ℕ → Submodule ℤ (AddMonoidAlgebra ℤ ℕ)) 0 u₁ u₂ u₃ a₁₂ a₂₃ := by
  let X : AddMonoidAlgebra ℤ ℕ := AddMonoidAlgebra.single 1 1
  refine ⟨X, X, X, 0, 0, fun h ↦ ?_⟩
  have ⟨_, _, _, _, _, hda₁₂, _⟩ := h
  have h0 : AddMonoidAlgebra.single (1 + 1) ((1 : ℤ) * 1) = 0 := by
    rw [← AddMonoidAlgebra.single_mul_single]; exact hda₁₂.symm
  have h1 : (1 : ℤ) * 1 = 0 := AddMonoidAlgebra.single_eq_zero.mp h0
  omega

/-- Positive `[Nontrivial]` witness for `IsLinkExteriorEval` on $\bigwedge^\bullet \mathbb{Z}^3$. -/
theorem exists_isLinkExteriorEval :
    ∃ (u₁ u₃ : _root_.ExteriorAlgebra ℤ (Fin 3 → ℤ))
      (ev : _root_.ExteriorAlgebra ℤ (Fin 3 → ℤ) →+ ℤ),
      IsLinkExteriorEval (fun n : ℕ ↦ ⋀[ℤ]^n (Fin 3 → ℤ)) ExteriorAlgebra.heisenbergDiff
        u₁ u₃ ev := ⟨_, _, _, ExteriorAlgebra.isLinkExteriorEval_heisenbergLinkEval⟩

/-- Negative `[Nontrivial]` witness for `IsLinkExteriorEval` on $\mathbb{Z}[X]$ with $d = 0$. -/
theorem exists_not_isLinkExteriorEval :
    ∃ (u₁ u₃ : AddMonoidAlgebra ℤ ℕ) (ev : AddMonoidAlgebra ℤ ℕ →+ ℤ),
      ¬ IsLinkExteriorEval
        (AddMonoidAlgebra.grade ℤ : ℕ → Submodule ℤ (AddMonoidAlgebra ℤ ℕ)) 0 u₁ u₃ ev := by
  let X : AddMonoidAlgebra ℤ ℕ := AddMonoidAlgebra.single 1 1
  let ev : AddMonoidAlgebra ℤ ℕ →+ ℤ :=
    { toFun := fun p ↦ p.coeff 2, map_zero' := by simp, map_add' := fun _ _ ↦ by simp }
  refine ⟨X, X, ev, fun h ↦ ?_⟩
  have hX : X ∈ degreeOneCocycles
      (AddMonoidAlgebra.grade ℤ : ℕ → Submodule ℤ (AddMonoidAlgebra ℤ ℕ)) 0 := by
    rw [mem_degreeOneCocycles_iff]; exact ⟨AddMonoidAlgebra.single_mem_grade 1 1, rfl⟩
  have h0 := (h X hX).1
  have h1 : ev (X * X) = 1 := by
    change (X * X).coeff 2 = 1; simp [X, AddMonoidAlgebra.single_mul_single]
  omega

end GradedRing

/-! ### Genuine topological weak homotopy spans and singular homology invariance -/

noncomputable section WeakHomotopySpans

namespace ContinuousMap

namespace IsWeakHomotopyEquivalence

variable {X N Y Z : Type w} [TopologicalSpace X] [TopologicalSpace N]
  [TopologicalSpace Y] [TopologicalSpace Z] {p₁ : C(N, X)} {R : Type u} [Ring R]

/-- Singular homology isomorphism $H_k(N; A) \cong H_k(X; A)$ of a weak homotopy equivalence. -/
def singularHomologyIso (hp₁ : p₁.IsWeakHomotopyEquivalence) (A : ModuleCat.{w} R) (k : ℕ) :
    ((singularHomologyFunctor (ModuleCat.{w} R) k).obj A).obj (TopCat.of N) ≅
      ((singularHomologyFunctor (ModuleCat.{w} R) k).obj A).obj (TopCat.of X) :=
  have := hp₁.isIso_singularHomologyMap A k
  asIso (((singularHomologyFunctor (ModuleCat.{w} R) k).obj A).map (TopCat.ofHom p₁))

/-- The forward morphism of `singularHomologyIso` is the singular homology map of `p₁`. -/
@[simp, grind =]
theorem singularHomologyIso_hom (hp₁ : p₁.IsWeakHomotopyEquivalence)
    (A : ModuleCat.{w} R) (k : ℕ) : (singularHomologyIso hp₁ A k).hom =
      ((singularHomologyFunctor (ModuleCat.{w} R) k).obj A).map (TopCat.ofHom p₁) := (rfl)

/-- **Span singular homology map** $(p_2)_* \circ (p_1)_*^{-1} \colon H_k(X; A) \to_R H_k(Y; A)$. -/
def spanSingularHomologyMap (hp₁ : p₁.IsWeakHomotopyEquivalence) (p₂ : C(N, Y))
    (A : ModuleCat.{w} R) (k : ℕ) :
    ((singularHomologyFunctor (ModuleCat.{w} R) k).obj A).obj (TopCat.of X) →ₗ[R]
      ((singularHomologyFunctor (ModuleCat.{w} R) k).obj A).obj (TopCat.of Y) :=
  (((singularHomologyFunctor (ModuleCat.{w} R) k).obj A).map (TopCat.ofHom p₂)).hom.comp
    (singularHomologyIso hp₁ A k).inv.hom

/-- Definitional unfolding of
`PaperLib.ContinuousMap.IsWeakHomotopyEquivalence.spanSingularHomologyMap`. -/
theorem spanSingularHomologyMap_def (hp₁ : p₁.IsWeakHomotopyEquivalence) (p₂ : C(N, Y))
    (A : ModuleCat.{w} R) (k : ℕ) : spanSingularHomologyMap hp₁ p₂ A k =
      (((singularHomologyFunctor (ModuleCat.{w} R) k).obj A).map (TopCat.ofHom p₂)).hom.comp
        (singularHomologyIso hp₁ A k).inv.hom := (rfl)

/-- Pointwise evaluation formula for
`PaperLib.ContinuousMap.IsWeakHomotopyEquivalence.spanSingularHomologyMap`. -/
@[grind =]
theorem spanSingularHomologyMap_apply (hp₁ : p₁.IsWeakHomotopyEquivalence)
    (p₂ : C(N, Y)) (A : ModuleCat.{w} R) (k : ℕ)
    (x : ((singularHomologyFunctor (ModuleCat.{w} R) k).obj A).obj (TopCat.of X)) :
    spanSingularHomologyMap hp₁ p₂ A k x =
      ((singularHomologyFunctor (ModuleCat.{w} R) k).obj A).map (TopCat.ofHom p₂)
        ((singularHomologyIso hp₁ A k).inv x) := (rfl)

/-- Universal factorization: $g \circ (p_1)_* = (p_2)_*$ iff $g$ equals
`spanSingularHomologyMap`. -/
theorem comp_singularHomologyMap_eq_iff (hp₁ : p₁.IsWeakHomotopyEquivalence) (p₂ : C(N, Y))
    (A : ModuleCat.{w} R) (k : ℕ)
    (g : ((singularHomologyFunctor (ModuleCat.{w} R) k).obj A).obj (TopCat.of X) →ₗ[R]
      ((singularHomologyFunctor (ModuleCat.{w} R) k).obj A).obj (TopCat.of Y)) :
    g.comp (((singularHomologyFunctor (ModuleCat.{w} R) k).obj A).map (TopCat.ofHom p₁)).hom =
      (((singularHomologyFunctor (ModuleCat.{w} R) k).obj A).map (TopCat.ofHom p₂)).hom ↔
        g = spanSingularHomologyMap hp₁ p₂ A k := by
  let F := (singularHomologyFunctor (ModuleCat.{w} R) k).obj A
  constructor
  · intro hg; ext x
    have hx := LinearMap.congr_fun hg ((singularHomologyIso hp₁ A k).inv x)
    have hinv : F.map (TopCat.ofHom p₁) ((singularHomologyIso hp₁ A k).inv x) = x :=
      ConcreteCategory.congr_hom (singularHomologyIso hp₁ A k).inv_hom_id x
    simpa [F, spanSingularHomologyMap_apply, LinearMap.comp_apply, hinv] using hx
  · rintro rfl; ext z
    have hhom : (singularHomologyIso hp₁ A k).inv (F.map (TopCat.ofHom p₁) z) = z :=
      ConcreteCategory.congr_hom (singularHomologyIso hp₁ A k).hom_inv_id z
    simp [F, spanSingularHomologyMap_apply, LinearMap.comp_apply, hhom]

/-- Applying `spanSingularHomologyMap` after $(p_1)_*$ yields $(p_2)_*$. -/
@[grind =]
theorem spanSingularHomologyMap_singularHomologyMap_apply
    (hp₁ : p₁.IsWeakHomotopyEquivalence) (p₂ : C(N, Y)) (A : ModuleCat.{w} R) (k : ℕ)
    (z : ((singularHomologyFunctor (ModuleCat.{w} R) k).obj A).obj (TopCat.of N)) :
    spanSingularHomologyMap hp₁ p₂ A k
        (((singularHomologyFunctor (ModuleCat.{w} R) k).obj A).map (TopCat.ofHom p₁) z) =
      ((singularHomologyFunctor (ModuleCat.{w} R) k).obj A).map (TopCat.ofHom p₂) z :=
  LinearMap.congr_fun ((comp_singularHomologyMap_eq_iff hp₁ p₂ A k _).mpr rfl) z

/-- When $p_2 = p_1$, `spanSingularHomologyMap` is `LinearMap.id`. -/
@[simp, grind =]
theorem spanSingularHomologyMap_self (hp₁ : p₁.IsWeakHomotopyEquivalence)
    (A : ModuleCat.{w} R) (k : ℕ) : spanSingularHomologyMap hp₁ p₁ A k = LinearMap.id :=
  ((comp_singularHomologyMap_eq_iff hp₁ p₁ A k LinearMap.id).mp (LinearMap.id_comp _)).symm

/-- The identity span $(\mathrm{id}_X, \mathrm{id}_X)$ induces `LinearMap.id` on $H_k(X; A)$. -/
@[grind =]
theorem spanSingularHomologyMap_id (A : ModuleCat.{w} R) (k : ℕ) :
    spanSingularHomologyMap (_root_.ContinuousMap.IsWeakHomotopyEquivalence.id (X := X))
        (_root_.ContinuousMap.id X) A k =
      LinearMap.id :=
  spanSingularHomologyMap_self _root_.ContinuousMap.IsWeakHomotopyEquivalence.id A k

/-- Postcomposing $p_2$ with $h \colon Y \to Z$ composes `spanSingularHomologyMap` with $h_*$. -/
theorem spanSingularHomologyMap_comp_left (hp₁ : p₁.IsWeakHomotopyEquivalence) (p₂ : C(N, Y))
    (h : C(Y, Z)) (A : ModuleCat.{w} R) (k : ℕ) :
    spanSingularHomologyMap hp₁ (h.comp p₂) A k =
      (((singularHomologyFunctor (ModuleCat.{w} R) k).obj A).map (TopCat.ofHom h)).hom.comp
        (spanSingularHomologyMap hp₁ p₂ A k) := by
  symm; rw [← comp_singularHomologyMap_eq_iff hp₁, LinearMap.comp_assoc,
    (comp_singularHomologyMap_eq_iff hp₁ p₂ A k _).mpr rfl, ← ModuleCat.hom_comp,
    ← Functor.map_comp, ← TopCat.ofHom_comp]

/-- **Roof composition of weak homotopy spans** ($q_1 \circ r_2 \simeq p_2 \circ r_1$). -/
theorem spanSingularHomologyMap_roof_comp {M L : Type w} [TopologicalSpace M] [TopologicalSpace L]
    {q₁ : C(M, Y)} {r₁ : C(L, N)} (hp₁ : p₁.IsWeakHomotopyEquivalence) (p₂ : C(N, Y))
    (hq₁ : q₁.IsWeakHomotopyEquivalence) (q₂ : C(M, Z)) (hr₁ : r₁.IsWeakHomotopyEquivalence)
    (r₂ : C(L, M)) (hcomm : (q₁.comp r₂).Homotopic (p₂.comp r₁)) (A : ModuleCat.{w} R) (k : ℕ) :
    spanSingularHomologyMap (hp₁.comp hr₁) (q₂.comp r₂) A k =
      (spanSingularHomologyMap hq₁ q₂ A k).comp (spanSingularHomologyMap hp₁ p₂ A k) := by
  let F := (singularHomologyFunctor (ModuleCat.{w} R) k).obj A
  symm; rw [← comp_singularHomologyMap_eq_iff (hp₁.comp hr₁)]
  have hhom : F.map (TopCat.ofHom (q₁.comp r₂)) = F.map (TopCat.ofHom (p₂.comp r₁)) :=
    TopCat.Homotopy.congr_homologyMap_singularChainComplexFunctor hcomm.some A k
  rw [TopCat.ofHom_comp, TopCat.ofHom_comp, Functor.map_comp, Functor.map_comp] at hhom
  ext z; have hz := ConcreteCategory.congr_hom hhom.symm z
  simp only [F, TopCat.ofHom_comp, Functor.map_comp, ModuleCat.hom_comp,
    LinearMap.comp_apply] at hz ⊢
  rw [spanSingularHomologyMap_singularHomologyMap_apply, hz,
    spanSingularHomologyMap_singularHomologyMap_apply]

/-- **Homotopy invariance of weak homotopy spans under span morphisms**: if
$p_{12} \circ g \simeq f \circ p_{11}$ and $p_{22} \circ g \simeq p_{21}$, then
`spanSingularHomologyMap hp₁₂ p₂₂ ∘ f_* = spanSingularHomologyMap hp₁₁ p₂₁`. -/
theorem spanSingularHomologyMap_comp_of_homotopic
    {X₁ N₁ X₂ N₂ : Type w} [TopologicalSpace X₁] [TopologicalSpace N₁]
    [TopologicalSpace X₂] [TopologicalSpace N₂] {p₁₁ : C(N₁, X₁)} {p₁₂ : C(N₂, X₂)}
    (hp₁₁ : p₁₁.IsWeakHomotopyEquivalence) (p₂₁ : C(N₁, Y))
    (hp₁₂ : p₁₂.IsWeakHomotopyEquivalence) (p₂₂ : C(N₂, Y))
    {f : C(X₁, X₂)} {g : C(N₁, N₂)} (h₁ : (p₁₂.comp g).Homotopic (f.comp p₁₁))
    (h₂ : (p₂₂.comp g).Homotopic p₂₁) (A : ModuleCat.{w} R) (k : ℕ) :
    (spanSingularHomologyMap hp₁₂ p₂₂ A k).comp
        (((singularHomologyFunctor (ModuleCat.{w} R) k).obj A).map (TopCat.ofHom f)).hom =
      spanSingularHomologyMap hp₁₁ p₂₁ A k := by
  let F := (singularHomologyFunctor (ModuleCat.{w} R) k).obj A
  rw [← comp_singularHomologyMap_eq_iff hp₁₁]
  have h₁' : F.map (TopCat.ofHom (p₁₂.comp g)) = F.map (TopCat.ofHom (f.comp p₁₁)) :=
    TopCat.Homotopy.congr_homologyMap_singularChainComplexFunctor h₁.some A k
  have h₂' : F.map (TopCat.ofHom (p₂₂.comp g)) = F.map (TopCat.ofHom p₂₁) :=
    TopCat.Homotopy.congr_homologyMap_singularChainComplexFunctor h₂.some A k
  rw [TopCat.ofHom_comp, TopCat.ofHom_comp, Functor.map_comp, Functor.map_comp] at h₁'
  rw [TopCat.ofHom_comp, Functor.map_comp] at h₂'
  ext z; have hz₁ := ConcreteCategory.congr_hom h₁'.symm z
  have hz₂ := ConcreteCategory.congr_hom h₂' z
  simp only [F, ModuleCat.comp_apply, LinearMap.comp_apply] at hz₁ hz₂ ⊢
  rw [hz₁, spanSingularHomologyMap_singularHomologyMap_apply, hz₂]

end IsWeakHomotopyEquivalence

/-- The second-factor projection $\mathbb{R} \times X \to X$ is a weak homotopy equivalence. -/
theorem isWeakHomotopyEquivalence_snd_real_prod (X : Type*) [TopologicalSpace X] :
    (_root_.ContinuousMap.snd : C(ℝ × X, X)).IsWeakHomotopyEquivalence :=
  _root_.ContinuousMap.HomotopyEquiv.isWeakHomotopyEquivalence
    { toFun := _root_.ContinuousMap.snd
      invFun := _root_.ContinuousMap.prodMk
        (_root_.ContinuousMap.const X 0) (_root_.ContinuousMap.id X)
      left_inv := ⟨{
        toFun := fun p ↦ ((p.1 : ℝ) * p.2.1, p.2.2)
        continuous_toFun := by fun_prop
        map_zero_left := fun x ↦ by simp
        map_one_left := fun x ↦ by simp }⟩
      right_inv := ⟨_root_.ContinuousMap.Homotopy.refl _⟩ }

private lemma nontrivial_singularHomology_one_circle (R : Type) [Ring R] [Nontrivial R] :
    Nontrivial (((singularHomologyFunctor (ModuleCat.{0} R) 1).obj (ModuleCat.of R R)).obj
      (TopCat.of (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1))) :=
  (((TauCeti.reducedSingularHomologySuccIso (ModuleCat.of R R) 0).app _).symm ≪≫
    TauCeti.reducedSingularHomologySphereIso (ModuleCat.of R R)
      (EuclideanSpace.basisFun (Fin 2) ℝ)).toLinearEquiv.toEquiv.nontrivial_congr.mpr inferInstance

/-- Positive `[Nontrivial R]` witness on $\mathbb{R} \times S^1 \to S^1$ in degree $1$. -/
theorem spanSingularHomologyMap_snd_circle_ne_zero (R : Type) [Ring R] [Nontrivial R] :
    IsWeakHomotopyEquivalence.spanSingularHomologyMap
      (isWeakHomotopyEquivalence_snd_real_prod (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1))
        _root_.ContinuousMap.snd (ModuleCat.of R R) 1 ≠ 0 := by
  rw [IsWeakHomotopyEquivalence.spanSingularHomologyMap_self]
  have := nontrivial_singularHomology_one_circle R
  obtain ⟨x, y, hxy⟩ := exists_pair_ne (((singularHomologyFunctor (ModuleCat.{0} R) 1).obj
    (ModuleCat.of R R)).obj (TopCat.of (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)))
  exact fun hid ↦ sub_ne_zero.mpr hxy (by simpa using LinearMap.congr_fun hid (x - y))

/-- On $H_1(S^1; R)$, the constant-map span $(\mathrm{id}_{S^1}, c_{s_0})_\sharp$ vanishes. -/
theorem spanSingularHomologyMap_id_const_circle_eq_zero (R : Type) [Ring R]
    (s₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    IsWeakHomotopyEquivalence.spanSingularHomologyMap
      _root_.ContinuousMap.IsWeakHomotopyEquivalence.id
      (_root_.ContinuousMap.const (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) s₀)
      (ModuleCat.of R R) 1 = 0 := by
  let F := (singularHomologyFunctor (ModuleCat.{0} R) 1).obj (ModuleCat.of R R)
  let p : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, PUnit) := .const _ PUnit.unit
  have hcomp : (_root_.ContinuousMap.const PUnit s₀).comp p =
      _root_.ContinuousMap.const (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) s₀ := rfl
  rw [← hcomp, IsWeakHomotopyEquivalence.spanSingularHomologyMap_comp_left]
  have hSub : Subsingleton (F.obj (TopCat.of PUnit)) := ModuleCat.isZero_iff_subsingleton.mp
    (TauCeti.isZero_singularHomologyFunctor_of_contractibleSpace _
      (TopCat.of PUnit) one_ne_zero)
  ext x
  simp [hSub.elim ((IsWeakHomotopyEquivalence.spanSingularHomologyMap
    _root_.ContinuousMap.IsWeakHomotopyEquivalence.id p (ModuleCat.of R R) 1) x) 0]

/-- Negative `[Nontrivial R]` witness on $\mathbb{R}$ and $S^1$: constant maps $\mathbb{R} \to S^1$
fail `IsWeakHomotopyEquivalence` and $(\mathrm{snd}, \mathrm{snd}) \neq (\mathrm{id},
\mathrm{const})$ on $H_1(S^1; R)$. -/
theorem not_isWeakHomotopyEquivalence_const_real_circle (R : Type) [Ring R] [Nontrivial R]
    (s₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    ¬ (_root_.ContinuousMap.const ℝ s₀).IsWeakHomotopyEquivalence ∧
      IsWeakHomotopyEquivalence.spanSingularHomologyMap
        (isWeakHomotopyEquivalence_snd_real_prod (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1))
          _root_.ContinuousMap.snd (ModuleCat.of R R) 1 ≠
        IsWeakHomotopyEquivalence.spanSingularHomologyMap
          _root_.ContinuousMap.IsWeakHomotopyEquivalence.id
          (_root_.ContinuousMap.const _ s₀) (ModuleCat.of R R) 1 := by
  let F := (singularHomologyFunctor (ModuleCat.{0} R) 1).obj (ModuleCat.of R R)
  refine ⟨fun hw ↦ ?_, ?_⟩
  · have hSubR : Subsingleton (F.obj (TopCat.of ℝ)) := ModuleCat.isZero_iff_subsingleton.mp
      (TauCeti.isZero_singularHomologyFunctor_of_contractibleSpace _ (TopCat.of ℝ) one_ne_zero)
    have := hw.isIso_singularHomologyMap (ModuleCat.of R R) 1
    have hsurj :=
      (ConcreteCategory.bijective_of_isIso (F.map (TopCat.ofHom (.const ℝ s₀)))).surjective
    have := nontrivial_singularHomology_one_circle R
    obtain ⟨x, y, hxy⟩ := exists_pair_ne
      (F.obj (TopCat.of (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)))
    obtain ⟨a, rfl⟩ := hsurj x; obtain ⟨b, rfl⟩ := hsurj y
    exact hxy (congrArg _ (hSubR.elim a b))
  · exact fun heq ↦ spanSingularHomologyMap_snd_circle_ne_zero R
      (heq.trans (spanSingularHomologyMap_id_const_circle_eq_zero R s₀))

end ContinuousMap

end WeakHomotopySpans

/-! ### Open-cover fiber gluing -/

namespace Set

/-- The *open-cover fiber-glued space* $N(U, F) = \bigcup_{i \in I} (U_i \times F_i)$. -/
def coverFiberGlue {X Y I : Type*} (U : I → _root_.Set X) (F : I → _root_.Set Y) :
    _root_.Set (X × Y) :=
  ⋃ i, U i ×ˢ F i

/-- Definitional unfolding of `PaperLib.Set.coverFiberGlue`. -/
theorem coverFiberGlue_def {X Y I : Type*} (U : I → _root_.Set X) (F : I → _root_.Set Y) :
    coverFiberGlue U F = ⋃ i, U i ×ˢ F i := (rfl)

/-- Membership characterization of `PaperLib.Set.coverFiberGlue U F`. -/
@[grind =]
theorem mem_coverFiberGlue_iff {X Y I : Type*} (U : I → _root_.Set X) (F : I → _root_.Set Y)
    (p : X × Y) : p ∈ coverFiberGlue U F ↔ ∃ i, p.1 ∈ U i ∧ p.2 ∈ F i := by
  simp [coverFiberGlue_def]

/-- Gluing cover: $\bigcup_i U_i = X$, $(F_i).\mathrm{Nonempty}$, and overlap fiber nonemptiness. -/
def IsGluingCover {X Y I : Type*} (U : I → _root_.Set X) (F : I → _root_.Set Y) : Prop :=
  (⋃ i, U i) = _root_.Set.univ ∧ (∀ i, (F i).Nonempty) ∧
    ∀ i j, (U i ∩ U j).Nonempty → (F i ∩ F j).Nonempty

/-- Unfolding of `PaperLib.Set.IsGluingCover`. -/
@[grind =]
theorem isGluingCover_iff {X Y I : Type*} (U : I → _root_.Set X) (F : I → _root_.Set Y) :
    IsGluingCover U F ↔ (⋃ i, U i) = _root_.Set.univ ∧ (∀ i, (F i).Nonempty) ∧
      ∀ i j, (U i ∩ U j).Nonempty → (F i ∩ F j).Nonempty := Iff.rfl

/-- First-projection surjectivity $p_1 \colon N(U, F) \to X$ for a gluing cover. -/
theorem IsGluingCover.surjective_fst_coverFiberGlue {X Y I : Type*} {U : I → _root_.Set X}
    {F : I → _root_.Set Y} (hUF : IsGluingCover U F) :
    Function.Surjective (fun p : coverFiberGlue U F ↦ p.1.1) := fun x ↦ by
  rcases hUF with ⟨hU, hF, -⟩
  rcases _root_.Set.mem_iUnion.mp (hU.symm ▸ _root_.Set.mem_univ x) with ⟨i, hxi⟩
  rcases hF i with ⟨y, hyi⟩
  exact ⟨⟨(x, y), (mem_coverFiberGlue_iff U F (x, y)).mpr ⟨i, hxi, hyi⟩⟩, rfl⟩

/-- Overlap common fiber existence: $x \in U_i \cap U_j \implies \exists y \in F_i \cap F_j$. -/
theorem IsGluingCover.exists_common_fiber_of_mem_inter {X Y I : Type*} {U : I → _root_.Set X}
    {F : I → _root_.Set Y} (hUF : IsGluingCover U F) {i j : I} {x : X} (hxi : x ∈ U i)
    (hxj : x ∈ U j) : ∃ y ∈ F i ∩ F j, (x, y) ∈ coverFiberGlue U F := by
  rcases hUF with ⟨-, -, hInter⟩
  rcases hInter i j ⟨x, hxi, hxj⟩ with ⟨y, hyi, hyj⟩
  exact ⟨y, ⟨hyi, hyj⟩, (mem_coverFiberGlue_iff U F (x, y)).mpr ⟨i, hxi, hyi⟩⟩

private def intTwoRayCover : Fin 2 → _root_.Set ℤ
  | ⟨0, _⟩ => _root_.Set.Iic 1
  | ⟨1, _⟩ => _root_.Set.Ici 0

/-- Positive `[Nontrivial]` witness for `PaperLib.Set.IsGluingCover` on $\mathbb{Z}$ over `Fin 2`.
-/
theorem exists_isGluingCover :
    ∃ U F : Fin 2 → _root_.Set ℤ, U 0 ≠ U 1 ∧ IsGluingCover U F := by
  refine ⟨intTwoRayCover, intTwoRayCover, ?_, ?_, ?_, fun _ _ h ↦ h⟩
  · intro h; have h2 : (2 : ℤ) ∈ intTwoRayCover 0 := h ▸ _root_.Set.mem_Ici.mpr (by omega)
    change (2 : ℤ) ≤ 1 at h2; omega
  · ext x; simp only [_root_.Set.mem_iUnion, _root_.Set.mem_univ, iff_true]
    exact if hx : x ≤ 1 then ⟨0, hx⟩ else ⟨1, _root_.Set.mem_Ici.mpr (by omega)⟩
  · intro i; fin_cases i <;> exact ⟨0, by simp [intTwoRayCover]⟩

/-- Negative `[Nontrivial]` witness for `PaperLib.Set.IsGluingCover` on $\mathbb{Z}$. -/
theorem exists_not_isGluingCover :
    ∃ U F : Fin 2 → _root_.Set ℤ, ¬ IsGluingCover U F := by
  refine ⟨intTwoRayCover, fun | ⟨0, _⟩ => _root_.Set.Iic (-1) | ⟨1, _⟩ => _root_.Set.Ici 1,
    fun ⟨_, _, h⟩ ↦ ?_⟩
  rcases h 0 1 ⟨0, _root_.Set.mem_Iic.mpr (by omega), _root_.Set.mem_Ici.mpr (by omega)⟩ with
    ⟨y, hy0, hy1⟩
  rw [_root_.Set.mem_Iic] at hy0; rw [_root_.Set.mem_Ici] at hy1; omega

end Set

/-! ### Piecewise tree-path $1$-cycles -/

namespace LinearMap

section TreePath

variable {R V C₁ C₀ : Type*} [Semiring R] [AddCommGroup C₁] [Module R C₁]
  [AddCommGroup C₀] [Module R C₀]

/-- Tree-path map: $Q(u, v) + Q(v, w) = Q(u, w)$ and $d(Q(u, v)) = \iota(v) - \iota(u)$. -/
def IsTreePathMap (d : C₁ →ₗ[R] C₀) (ι : V → C₀) (Q : V → V → C₁) : Prop :=
  (∀ u v w : V, Q u v + Q v w = Q u w) ∧ ∀ u v : V, d (Q u v) = ι v - ι u

/-- Unfolding of `PaperLib.LinearMap.IsTreePathMap`. -/
@[grind =]
theorem isTreePathMap_iff (d : C₁ →ₗ[R] C₀) (ι : V → C₀) (Q : V → V → C₁) :
    IsTreePathMap d ι Q ↔
      (∀ u v w : V, Q u v + Q v w = Q u w) ∧ ∀ u v : V, d (Q u v) = ι v - ι u := Iff.rfl

/-- Diagonal vanishing $Q(u, u) = 0$ for any tree-path map $Q$. -/
theorem IsTreePathMap.self_eq_zero {d : C₁ →ₗ[R] C₀} {ι : V → C₀} {Q : V → V → C₁}
    (hQ : IsTreePathMap d ι Q) (u : V) : Q u u = 0 := by simpa using hQ.1 u u u

/-- Orientation reversal $Q(v, u) = -Q(u, v)$ for any tree-path map $Q$. -/
theorem IsTreePathMap.swap_eq_neg {d : C₁ →ₗ[R] C₀} {ι : V → C₀} {Q : V → V → C₁}
    (hQ : IsTreePathMap d ι Q) (u v : V) : Q v u = -Q u v :=
  eq_neg_of_add_eq_zero_left ((hQ.1 v u v).trans (hQ.self_eq_zero v))

/-- Overlap vertex independence of $Q_1(i_1, j) - Q_2(i_2, j)$ when $Q_1(j, j') = Q_2(j, j')$. -/
theorem IsTreePathMap.sub_eq_of_overlap {d : C₁ →ₗ[R] C₀} {ι : V → C₀} {Q₁ Q₂ : V → V → C₁}
    (hQ₁ : IsTreePathMap d ι Q₁) (hQ₂ : IsTreePathMap d ι Q₂) (i₁ i₂ j j' : V)
    (hover : Q₁ j j' = Q₂ j j') : Q₁ i₁ j' - Q₂ i₂ j' = Q₁ i₁ j - Q₂ i₂ j := by
  rw [← hQ₁.1 i₁ j j', ← hQ₂.1 i₂ j j', hover, add_sub_add_right_eq_sub]

/-- Partition-of-unity weighted sum reduction on an overlap vertex set $S \subseteq V$. -/
theorem IsTreePathMap.sum_smul_sub_eq_of_overlap {d : C₁ →ₗ[R] C₀} {ι : V → C₀}
    {Q₁ Q₂ : V → V → C₁} (hQ₁ : IsTreePathMap d ι Q₁) (hQ₂ : IsTreePathMap d ι Q₂)
    {S : Finset V} {j₀ : V} (hj₀ : j₀ ∈ S) (i₁ i₂ : V)
    (hover : ∀ u ∈ S, ∀ v ∈ S, Q₁ u v = Q₂ u v) {ρ : V → R} (hρ : ∑ v ∈ S, ρ v = 1) :
    ∑ v ∈ S, ρ v • (Q₁ i₁ v - Q₂ i₂ v) = Q₁ i₁ j₀ - Q₂ i₂ j₀ := by
  have hcongr : ∑ v ∈ S, ρ v • (Q₁ i₁ v - Q₂ i₂ v) = ∑ v ∈ S, ρ v • (Q₁ i₁ j₀ - Q₂ i₂ j₀) :=
    Finset.sum_congr rfl fun v hv ↦ by
      rw [hQ₁.sub_eq_of_overlap hQ₂ i₁ i₂ j₀ v (hover j₀ hj₀ v hv)]
  rw [hcongr, ← Finset.sum_smul, hρ, one_smul]

/-- The cyclic *piecewise tree-lift $1$-chain*
$\sum_{m \in \mathbb{Z}/k\mathbb{Z}} (Q_m(i_m, j_m) - Q_{m+1}(i_{m+1}, j_m))$ (`[NeZero k]`). -/
def treeLiftChain {k : ℕ} [NeZero k] (Q : ZMod k → V → V → C₁) (i j : ZMod k → V) : C₁ :=
  ∑ m : ZMod k, (Q m (i m) (j m) - Q (m + 1) (i (m + 1)) (j m))

/-- Evaluation formula for `PaperLib.LinearMap.treeLiftChain`. -/
@[grind =]
theorem treeLiftChain_apply {k : ℕ} [NeZero k] (Q : ZMod k → V → V → C₁) (i j : ZMod k → V) :
    treeLiftChain Q i j = ∑ m : ZMod k, (Q m (i m) (j m) - Q (m + 1) (i (m + 1)) (j m)) := (rfl)

private lemma sum_zmod_add_one {k : ℕ} [NeZero k] {M : Type*} [AddCommMonoid M]
    (f : ZMod k → M) : (∑ m : ZMod k, f (m + 1)) = ∑ m : ZMod k, f m :=
  Equiv.sum_comp (Equiv.addRight (1 : ZMod k)) f

/-- **Cyclic step formula**: `treeLiftChain Q i j = ∑ m, Q (m + 1) (j m) (j (m + 1))`. -/
theorem treeLiftChain_eq_sum_step {k : ℕ} [NeZero k] {d : C₁ →ₗ[R] C₀} {ι : V → C₀}
    {Q : ZMod k → V → V → C₁} (hQ : ∀ m : ZMod k, IsTreePathMap d ι (Q m)) (i j : ZMod k → V) :
    treeLiftChain Q i j = ∑ m : ZMod k, Q (m + 1) (j m) (j (m + 1)) := by
  rw [treeLiftChain_apply, Finset.sum_sub_distrib,
    ← sum_zmod_add_one (fun m ↦ Q m (i m) (j m)), ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun m _ ↦ by
    rw [← (hQ (m + 1)).1 (i (m + 1)) (j m) (j (m + 1)), add_sub_cancel_left]

/-- **Basepoint independence**: `treeLiftChain Q i j = treeLiftChain Q i' j`. -/
theorem treeLiftChain_eq_of_basepoint_change {k : ℕ} [NeZero k] {d : C₁ →ₗ[R] C₀} {ι : V → C₀}
    {Q : ZMod k → V → V → C₁} (hQ : ∀ m : ZMod k, IsTreePathMap d ι (Q m))
    (i i' j : ZMod k → V) : treeLiftChain Q i j = treeLiftChain Q i' j := by
  rw [treeLiftChain_eq_sum_step hQ i j, treeLiftChain_eq_sum_step hQ i' j]

/-- **Closed $1$-cycle theorem**: `d (treeLiftChain Q i j) = 0`. -/
theorem map_treeLiftChain_eq_zero {k : ℕ} [NeZero k] {d : C₁ →ₗ[R] C₀} {ι : V → C₀}
    {Q : ZMod k → V → V → C₁} (hQ : ∀ m : ZMod k, IsTreePathMap d ι (Q m)) (i j : ZMod k → V) :
    d (treeLiftChain Q i j) = 0 := by
  rw [treeLiftChain_eq_sum_step hQ i j, map_sum]
  have hcongr : (∑ m : ZMod k, d (Q (m + 1) (j m) (j (m + 1)))) =
      ∑ m : ZMod k, (ι (j (m + 1)) - ι (j m)) :=
    Finset.sum_congr rfl fun m _ ↦ (hQ (m + 1)).2 (j m) (j (m + 1))
  rw [hcongr, Finset.sum_sub_distrib, sum_zmod_add_one (fun m ↦ ι (j m)), sub_self]

end TreePath

private def treeThreeBoundary : (ℤ × ℤ) →ₗ[ℤ] (ℤ × ℤ × ℤ) where
  toFun c := (-c.1, c.1 - c.2, c.2)
  map_add' _ _ := Prod.ext (by dsimp; abel) (Prod.ext (by dsimp; abel) rfl)
  map_smul' r c := Prod.ext (by simp) (Prod.ext (smul_sub r c.1 c.2).symm rfl)

private def treeThreeVertex : Fin 3 → ℤ × ℤ × ℤ
  | ⟨0, _⟩ => (1, 0, 0)
  | ⟨1, _⟩ => (0, 1, 0)
  | ⟨2, _⟩ => (0, 0, 1)

private def treeThreeRoot : Fin 3 → ℤ × ℤ
  | ⟨0, _⟩ => (0, 0)
  | ⟨1, _⟩ => (1, 0)
  | ⟨2, _⟩ => (1, 1)

/-- Positive `[Nontrivial]` $3$-vertex tree witness for `PaperLib.LinearMap.IsTreePathMap`. -/
theorem exists_isTreePathMap :
    ∃ (d : (ℤ × ℤ) →ₗ[ℤ] (ℤ × ℤ × ℤ)) (ι : Fin 3 → ℤ × ℤ × ℤ) (Q : Fin 3 → Fin 3 → ℤ × ℤ),
      d ≠ 0 ∧ Q 0 2 ≠ 0 ∧ IsTreePathMap d ι Q := by
  let Q : Fin 3 → Fin 3 → ℤ × ℤ := fun u v ↦ treeThreeRoot v - treeThreeRoot u
  have hroot : ∀ v : Fin 3, treeThreeBoundary (treeThreeRoot v) =
      treeThreeVertex v - treeThreeVertex 0 := fun v ↦ by fin_cases v <;> rfl
  refine ⟨treeThreeBoundary, treeThreeVertex, Q,
    fun h0 ↦ (by decide : treeThreeBoundary (1, 0) ≠ 0) (_root_.LinearMap.congr_fun h0 (1, 0)),
    by decide, ⟨fun _ _ _ ↦ by simp [Q], fun u v ↦ ?_⟩⟩
  rw [map_sub, hroot v, hroot u]; abel

/-- Negative `[Nontrivial]` $3$-vertex tree witness for `PaperLib.LinearMap.IsTreePathMap`. -/
theorem exists_not_isTreePathMap :
    ∃ (d : (ℤ × ℤ) →ₗ[ℤ] (ℤ × ℤ × ℤ)) (ι : Fin 3 → ℤ × ℤ × ℤ) (Q : Fin 3 → Fin 3 → ℤ × ℤ),
      ¬ IsTreePathMap d ι Q :=
  ⟨treeThreeBoundary, treeThreeVertex, fun _ _ ↦ (1, 0), fun ⟨h, _⟩ ↦ by
    have hfst : (1 : ℤ) + 1 = 1 := congrArg Prod.fst (h 0 0 0); omega⟩

end LinearMap

end PaperLib
