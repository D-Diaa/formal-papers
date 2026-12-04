/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.DualNumber
public import Mathlib.Algebra.QuadraticAlgebra.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Complex.UpperHalfPlane.MoebiusAction
public import Mathlib.GroupTheory.Coset.Basic
public import TauCeti.Algebra.QuadraticAlgebra.DualNumber
public import TauCeti.Analysis.SpecialFunctions.Trigonometric.MatrixFinTwo.Basic

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# One-Parameter Subgroups of `SL(2, ℝ)`, Mackey Sections, and Homogeneous Polar Coordinates

This module provides reusable foundations for one-parameter subgroups of
$\mathrm{SL}_2(\mathbb{R})$,
homogeneous-space sections and Mackey cocycles, unified hypercomplex fractional-linear actions over
quadratic algebras `QuadraticAlgebra R σ 0` ($\iota^2 = \sigma$), Cayley matrices, and the
commutative algebra `HomogPolar R` of homogeneous polar coordinates linearizing parabolic rotations,
products, and exotic vector operations on dual numbers. All results are verified under standard
Lean axioms.

## Main declarations

* `PaperLib.Representation.matA`, `matN`, `matK`, `matAPrime`, `matNPrime`, `homA`–`homNPrime`,
  and `subgroupA`–`subgroupNPrime`: the five canonical one-parameter subgroups $A, N, K, A', N'$
  of $\mathrm{SL}_2(\mathbb{R})$ and their commutativity.
* `PaperLib.Representation.cosetAction`, `sectionRMap`, `mackeyIndRep`,
  `existsUnique_section_decomp`, `sectionRMap_cocycle`, `mackeyIndRep_mul`: universe-polymorphic
  homogeneous-space section geometry, Mackey cocycle law, and induced representation composition.
* `PaperLib.Representation.sl2Section`, `sl2BruteAct`, `quadraticDiv`, `hypercomplexMoebius`,
  `dualAlgConj`, `ellipticExp`, `parabolicAlgExp`, `hyperbolicExp`, `ellipticCayley`,
  `hyperbolicCayley`, `parabolicCayley`, `cosp`, `sinp`: upper-half-plane section, hypercomplex
  Möbius actions, algebraic exponentials, and Cayley transforms.
* `PaperLib.Representation.parabolicRotN`, `parabolicRotNPrime`, `parabolicModN`,
  `parabolicModNPrime`, `parabolicArgN`, `parabolicArgNPrime`, `parabolicConj`, `parabolicMulN`,
  `parabolicMulNPrime`, `parabolicSMulN`, `parabolicSMulNPrime`, `parabolicAddN`,
  `parabolicAddNPrime`: geometric parabolic operations on `DualNumber R`.
* `PaperLib.Representation.HomogPolar`, `homogPolarAlgEquivDual`, `homogConj`, `homogRot`,
  `toHomogPolarN`, `toHomogPolarNPrime`, `ofHomogPolarN`, `ofHomogPolarNPrime`,
  `toHomogPolarN_intertwines`: homogeneous polar coordinate algebra isomorphic to `DualNumber R`
  and its intertwining with parabolic operations.
* `PaperLib.Representation.SubgroupCase`, `caseSign`: classification of elliptic ($K$),
  parabolic ($N'$), and hyperbolic ($A'$) subgroup geometries with unit square
  $\sigma \in \{-1, 0, 1\}$.

## References

* A. W. Knapp, *Representation Theory of Semisimple Groups: An Overview Based on Examples*,
  Princeton University Press, 1986.
* S. Lang, *$\mathrm{SL}_2(\mathbb{R})$*, Graduate Texts in Mathematics, Vol. 105, Springer, 1985.
* R. Howe and E. C. Tan, *Non-Abelian Harmonic Analysis: Applications of $\mathrm{SL}(2,
\mathbb{R})$*,
  Universitext, Springer, 1992.
* I. M. Yaglom, *A Simple Non-Euclidean Geometry and Its Physical Basis*, Springer, 1979.
* V. V. Kisil, *Geometry of Möbius Transformations: Elliptic, Parabolic and Hyperbolic Actions of
  $\mathrm{SL}_2(\mathbb{R})$*, Imperial College Press, 2012.
-/

public section

noncomputable section

namespace PaperLib.Representation

open Matrix.SpecialLinearGroup DualNumber TrivSqZeroExt
open scoped MatrixGroups UpperHalfPlane

universe u

/-! ### 1. One-parameter subgroups of `SL(2, ℝ)` -/

/-- Diagonal hyperbolic one-parameter element
$\mathrm{diag}(e^t, e^{-t}) \in \mathrm{SL}_2(\mathbb{R})$. -/
def matA (t : ℝ) : SL(2, ℝ) :=
  ⟨Matrix.of ![![Real.exp t, 0], ![0, Real.exp (-t)]], by
    simp [Matrix.det_fin_two_of, ← Real.exp_add]⟩

@[simp]
theorem coe_matA (t : ℝ) :
    (matA t : Matrix (Fin 2) (Fin 2) ℝ) =
      Matrix.of ![![Real.exp t, 0], ![0, Real.exp (-t)]] := by rfl

@[simp]
theorem matA_zero : matA 0 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

theorem matA_add (s t : ℝ) : matA (s + t) = matA s * matA t := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Real.exp_add, neg_add_rev, mul_comm]

/-- Upper unitriangular parabolic element
$\begin{pmatrix} 1 & t \\ 0 & 1 \end{pmatrix} \in \mathrm{SL}_2(\mathbb{R})$. -/
def matN (t : ℝ) : SL(2, ℝ) :=
  ⟨Matrix.of ![![1, t], ![0, 1]], by simp [Matrix.det_fin_two_of]⟩

@[simp]
theorem coe_matN (t : ℝ) :
    (matN t : Matrix (Fin 2) (Fin 2) ℝ) = Matrix.of ![![1, t], ![0, 1]] := by rfl

@[simp]
theorem matN_zero : matN 0 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

theorem matN_add (s t : ℝ) : matN (s + t) = matN s * matN t := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [add_comm]

/-- Elliptic rotation element
$\begin{pmatrix} \cos t & \sin t \\ -\sin t & \cos t \end{pmatrix} \in
\mathrm{SL}_2(\mathbb{R})$. -/
def matK (t : ℝ) : SL(2, ℝ) :=
  Matrix.SpecialLinearGroup.rotation t

theorem matK_def (t : ℝ) : matK t = Matrix.SpecialLinearGroup.rotation t := by rfl

@[simp]
theorem coe_matK (t : ℝ) :
    (matK t : Matrix (Fin 2) (Fin 2) ℝ) =
      Matrix.of ![![Real.cos t, Real.sin t], ![-Real.sin t, Real.cos t]] := by
  rw [matK_def, Matrix.SpecialLinearGroup.coe_rotation]

@[simp]
theorem matK_zero : matK 0 = 1 := Matrix.SpecialLinearGroup.rotation_zero

theorem matK_add (s t : ℝ) : matK (s + t) = matK s * matK t :=
  Matrix.SpecialLinearGroup.rotation_add s t

/-- Symmetric hyperbolic element
$\begin{pmatrix} \cosh t & \sinh t \\ \sinh t & \cosh t \end{pmatrix} \in
\mathrm{SL}_2(\mathbb{R})$. -/
def matAPrime (t : ℝ) : SL(2, ℝ) :=
  ⟨Matrix.of ![![Real.cosh t, Real.sinh t], ![Real.sinh t, Real.cosh t]], by
    rw [Matrix.det_fin_two_of]
    linear_combination Real.cosh_sq_sub_sinh_sq t⟩

@[simp]
theorem coe_matAPrime (t : ℝ) :
    (matAPrime t : Matrix (Fin 2) (Fin 2) ℝ) =
      Matrix.of ![![Real.cosh t, Real.sinh t], ![Real.sinh t, Real.cosh t]] := by rfl

@[simp]
theorem matAPrime_zero : matAPrime 0 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

theorem matAPrime_add (s t : ℝ) : matAPrime (s + t) = matAPrime s * matAPrime t := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Real.cosh_add, Real.sinh_add] <;> ring

/-- Lower unitriangular parabolic element
$\begin{pmatrix} 1 & 0 \\ t & 1 \end{pmatrix} \in \mathrm{SL}_2(\mathbb{R})$. -/
def matNPrime (t : ℝ) : SL(2, ℝ) :=
  ⟨Matrix.of ![![1, 0], ![t, 1]], by simp [Matrix.det_fin_two_of]⟩

@[simp]
theorem coe_matNPrime (t : ℝ) :
    (matNPrime t : Matrix (Fin 2) (Fin 2) ℝ) = Matrix.of ![![1, 0], ![t, 1]] := by rfl

@[simp]
theorem matNPrime_zero : matNPrime 0 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

theorem matNPrime_add (s t : ℝ) : matNPrime (s + t) = matNPrime s * matNPrime t := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Group homomorphism `Multiplicative ℝ →* SL(2, ℝ)` parametrizing subgroup $A$. -/
def homA : Multiplicative ℝ →* SL(2, ℝ) where
  toFun x := matA (Multiplicative.toAdd x)
  map_one' := matA_zero
  map_mul' _ _ := matA_add _ _

/-- Group homomorphism `Multiplicative ℝ →* SL(2, ℝ)` parametrizing subgroup $N$. -/
def homN : Multiplicative ℝ →* SL(2, ℝ) where
  toFun x := matN (Multiplicative.toAdd x)
  map_one' := matN_zero
  map_mul' _ _ := matN_add _ _

/-- Group homomorphism `Multiplicative ℝ →* SL(2, ℝ)` parametrizing subgroup $K$. -/
def homK : Multiplicative ℝ →* SL(2, ℝ) where
  toFun x := matK (Multiplicative.toAdd x)
  map_one' := matK_zero
  map_mul' _ _ := matK_add _ _

/-- Group homomorphism `Multiplicative ℝ →* SL(2, ℝ)` parametrizing subgroup $A'$. -/
def homAPrime : Multiplicative ℝ →* SL(2, ℝ) where
  toFun x := matAPrime (Multiplicative.toAdd x)
  map_one' := matAPrime_zero
  map_mul' _ _ := matAPrime_add _ _

/-- Group homomorphism `Multiplicative ℝ →* SL(2, ℝ)` parametrizing subgroup $N'$. -/
def homNPrime : Multiplicative ℝ →* SL(2, ℝ) where
  toFun x := matNPrime (Multiplicative.toAdd x)
  map_one' := matNPrime_zero
  map_mul' _ _ := matNPrime_add _ _

/-- The diagonal hyperbolic one-parameter subgroup $A \le \mathrm{SL}_2(\mathbb{R})$. -/
def subgroupA : Subgroup SL(2, ℝ) := homA.range

/-- The upper unitriangular parabolic subgroup $N \le \mathrm{SL}_2(\mathbb{R})$. -/
def subgroupN : Subgroup SL(2, ℝ) := homN.range

/-- The compact rotation subgroup $K = \mathrm{SO}(2) \le \mathrm{SL}_2(\mathbb{R})$. -/
def subgroupK : Subgroup SL(2, ℝ) := homK.range

/-- The symmetric hyperbolic subgroup $A' \le \mathrm{SL}_2(\mathbb{R})$. -/
def subgroupAPrime : Subgroup SL(2, ℝ) := homAPrime.range

/-- The lower unitriangular parabolic subgroup $N' \le \mathrm{SL}_2(\mathbb{R})$. -/
def subgroupNPrime : Subgroup SL(2, ℝ) := homNPrime.range

theorem mem_subgroupA_iff {g : SL(2, ℝ)} : g ∈ subgroupA ↔ ∃ t : ℝ, matA t = g :=
  Multiplicative.ofAdd.surjective.exists

theorem mem_subgroupN_iff {g : SL(2, ℝ)} : g ∈ subgroupN ↔ ∃ t : ℝ, matN t = g :=
  Multiplicative.ofAdd.surjective.exists

theorem mem_subgroupK_iff {g : SL(2, ℝ)} : g ∈ subgroupK ↔ ∃ t : ℝ, matK t = g :=
  Multiplicative.ofAdd.surjective.exists

theorem mem_subgroupAPrime_iff {g : SL(2, ℝ)} : g ∈ subgroupAPrime ↔ ∃ t : ℝ, matAPrime t = g :=
  Multiplicative.ofAdd.surjective.exists

theorem mem_subgroupNPrime_iff {g : SL(2, ℝ)} : g ∈ subgroupNPrime ↔ ∃ t : ℝ, matNPrime t = g :=
  Multiplicative.ofAdd.surjective.exists

/-- The subgroup $A \le \mathrm{SL}_2(\mathbb{R})$ is commutative. -/
theorem subgroupA_mul_comm (x y : subgroupA) : x * y = y * x := by
  obtain ⟨s, hs⟩ := mem_subgroupA_iff.mp x.2
  obtain ⟨t, ht⟩ := mem_subgroupA_iff.mp y.2
  exact Subtype.ext (by simp only [Subgroup.coe_mul, ← hs, ← ht, ← matA_add, add_comm])

/-- The subgroup $N \le \mathrm{SL}_2(\mathbb{R})$ is commutative. -/
theorem subgroupN_mul_comm (x y : subgroupN) : x * y = y * x := by
  obtain ⟨s, hs⟩ := mem_subgroupN_iff.mp x.2
  obtain ⟨t, ht⟩ := mem_subgroupN_iff.mp y.2
  exact Subtype.ext (by simp only [Subgroup.coe_mul, ← hs, ← ht, ← matN_add, add_comm])

/-- The subgroup $K \le \mathrm{SL}_2(\mathbb{R})$ is commutative. -/
theorem subgroupK_mul_comm (x y : subgroupK) : x * y = y * x := by
  obtain ⟨s, hs⟩ := mem_subgroupK_iff.mp x.2
  obtain ⟨t, ht⟩ := mem_subgroupK_iff.mp y.2
  exact Subtype.ext (by simp only [Subgroup.coe_mul, ← hs, ← ht, ← matK_add, add_comm])

/-- The subgroup $A' \le \mathrm{SL}_2(\mathbb{R})$ is commutative. -/
theorem subgroupAPrime_mul_comm (x y : subgroupAPrime) : x * y = y * x := by
  obtain ⟨s, hs⟩ := mem_subgroupAPrime_iff.mp x.2
  obtain ⟨t, ht⟩ := mem_subgroupAPrime_iff.mp y.2
  exact Subtype.ext (by simp only [Subgroup.coe_mul, ← hs, ← ht, ← matAPrime_add, add_comm])

/-- The subgroup $N' \le \mathrm{SL}_2(\mathbb{R})$ is commutative. -/
theorem subgroupNPrime_mul_comm (x y : subgroupNPrime) : x * y = y * x := by
  obtain ⟨s, hs⟩ := mem_subgroupNPrime_iff.mp x.2
  obtain ⟨t, ht⟩ := mem_subgroupNPrime_iff.mp y.2
  exact Subtype.ext (by simp only [Subgroup.coe_mul, ← hs, ← ht, ← matNPrime_add, add_comm])

/-! ### 2. Homogeneous-space sections, Mackey `r`-map, and `SL(2, ℝ)` upper-half-plane section -/

/-- Left action $g \cdot \omega = p(g s(\omega))$ on $G / H$ associated to a section
$s : G / H \to G$. -/
def cosetAction {G : Type*} [Group G] {H : Subgroup G} (s : G ⧸ H → G) (g : G) (ω : G ⧸ H) :
    G ⧸ H :=
  QuotientGroup.mk (g * s ω)

theorem cosetAction_def {G : Type*} [Group G] {H : Subgroup G} (s : G ⧸ H → G) (g : G)
    (ω : G ⧸ H) : cosetAction s g ω = QuotientGroup.mk (g * s ω) := by rfl

/-- The Mackey $H$-factor map $r(g) = s(p(g))^{-1} g \in H$ associated to a section
$s : G / H \to G$. -/
def sectionRMap {G : Type*} [Group G] (H : Subgroup G) (s : G ⧸ H → G)
    (hs : Function.LeftInverse (QuotientGroup.mk (s := H)) s) (g : G) : H :=
  ⟨(s (QuotientGroup.mk g))⁻¹ * g, by
    rw [← QuotientGroup.eq]
    exact hs (QuotientGroup.mk g)⟩

@[simp]
theorem coe_sectionRMap {G : Type*} [Group G] (H : Subgroup G) (s : G ⧸ H → G)
    (hs : Function.LeftInverse (QuotientGroup.mk (s := H)) s) (g : G) :
    (sectionRMap H s hs g : G) = (s (QuotientGroup.mk g))⁻¹ * g := by rfl

/-- Mackey's induced representation formula
$[\rho_\chi(g) f](\omega) = \chi(r(g^{-1} s(\omega))) f(g^{-1} \cdot \omega)$
on functions $G / H \to V$. -/
def mackeyIndRep {G 𝕜 V : Type*} [Group G] [Semiring 𝕜] [AddCommMonoid V] [Module 𝕜 V]
    (H : Subgroup G) (s : G ⧸ H → G)
    (hs : Function.LeftInverse (QuotientGroup.mk (s := H)) s)
    (χ : H →* (V →ₗ[𝕜] V)) (g : G) (f : G ⧸ H → V) (ω : G ⧸ H) : V :=
  χ (sectionRMap H s hs (g⁻¹ * s ω)) (f (cosetAction s g⁻¹ ω))

theorem mackeyIndRep_apply {G 𝕜 V : Type*} [Group G] [Semiring 𝕜] [AddCommMonoid V] [Module 𝕜 V]
    (H : Subgroup G) (s : G ⧸ H → G)
    (hs : Function.LeftInverse (QuotientGroup.mk (s := H)) s)
    (χ : H →* (V →ₗ[𝕜] V)) (g : G) (f : G ⧸ H → V) (ω : G ⧸ H) :
    mackeyIndRep H s hs χ g f ω = χ (sectionRMap H s hs (g⁻¹ * s ω)) (f (cosetAction s g⁻¹ ω)) :=
  by rfl

section HomogeneousSpace

variable {G : Type*} [Group G] (H : Subgroup G) (s : G ⧸ H → G)
  (hs : Function.LeftInverse (QuotientGroup.mk (s := H)) s)

/-- Every group element factors as $g = s(p(g)) r(g)$ along a section $s : G / H \to G$. -/
theorem section_mul_sectionRMap (g : G) : s (QuotientGroup.mk g) * (sectionRMap H s hs g : G) = g :=
  by rw [coe_sectionRMap, mul_inv_cancel_left]

include hs in
/-- Every element $g \in G$ admits a unique factorization $g = s(\omega) h$ with $\omega \in G / H$
and $h \in H$. -/
theorem existsUnique_section_decomp (g : G) : ∃! p : (G ⧸ H) × H, s p.1 * (p.2 : G) = g := by
  refine ⟨(QuotientGroup.mk g, sectionRMap H s hs g), section_mul_sectionRMap H s hs g, ?_⟩
  rintro ⟨q, h⟩ hgh
  dsimp only at hgh
  have hq : q = QuotientGroup.mk g := by
    rw [← hs q, ← hgh, QuotientGroup.eq, inv_mul_cancel_left]; exact h.2
  subst hq
  exact Prod.ext rfl (Subtype.ext
    (mul_left_cancel (hgh.trans (section_mul_sectionRMap H s hs g).symm)))

include hs in
/-- The section-defined action $p(g s(\omega))$ agrees with the canonical left $G$-action on
$G / H$. -/
theorem cosetAction_eq_smul (g : G) (q : G ⧸ H) : cosetAction s g q = g • q := by
  conv_rhs => rw [← hs q]
  rfl

include hs in
/-- Commutative diagram $p(g x) = g \cdot p(x)$ intertwining left translation on $G$ with
`cosetAction` on $G / H$. -/
theorem mk_mul_eq_cosetAction (g x : G) :
    QuotientGroup.mk (s := H) (g * x) = cosetAction s g (QuotientGroup.mk x) :=
  (cosetAction_eq_smul H s hs g (QuotientGroup.mk x)).symm

/-- On section images $s(\omega)$, the Mackey factor $r(s(\omega))$ is the identity of $H$. -/
@[simp]
theorem sectionRMap_self (q : G ⧸ H) : sectionRMap H s hs (s q) = 1 :=
  Subtype.ext (by rw [coe_sectionRMap, hs q, inv_mul_cancel]; rfl)

/-- Mackey cocycle identity $r((g_1 g_2)^{-1} s(\omega)) = r(g_2^{-1} s(g_1^{-1} \cdot \omega))
r(g_1^{-1} s(\omega))$ for a section $s : G / H \to G$. -/
theorem sectionRMap_cocycle (g₁ g₂ : G) (q : G ⧸ H) :
    sectionRMap H s hs ((g₁ * g₂)⁻¹ * s q) =
      sectionRMap H s hs (g₂⁻¹ * s (g₁⁻¹ • q)) * sectionRMap H s hs (g₁⁻¹ * s q) := by
  apply Subtype.ext
  have hmk1 : QuotientGroup.mk (s := H) (g₁⁻¹ * s q) = g₁⁻¹ • q :=
    cosetAction_eq_smul H s hs g₁⁻¹ q
  have hmk12 : QuotientGroup.mk (s := H) ((g₁ * g₂)⁻¹ * s q) = (g₁ * g₂)⁻¹ • q :=
    cosetAction_eq_smul H s hs (g₁ * g₂)⁻¹ q
  have hmk2 : QuotientGroup.mk (s := H) (g₂⁻¹ * s (g₁⁻¹ • q)) = (g₁ * g₂)⁻¹ • q := by
    change cosetAction s g₂⁻¹ (g₁⁻¹ • q) = (g₁ * g₂)⁻¹ • q
    rw [cosetAction_eq_smul H s hs, smul_smul, mul_inv_rev]
  rw [Subgroup.coe_mul, coe_sectionRMap, coe_sectionRMap, coe_sectionRMap, hmk1, hmk12, hmk2]
  group

/-- The Mackey induced operator of the identity element $1 \in G$ is the identity on functions
$G / H \to V$. -/
@[simp]
theorem mackeyIndRep_one {𝕜 V : Type*} [Semiring 𝕜] [AddCommMonoid V] [Module 𝕜 V]
    (χ : H →* (V →ₗ[𝕜] V)) (f : G ⧸ H → V) :
    mackeyIndRep H s hs χ 1 f = f := by
  funext q
  rw [mackeyIndRep_apply, inv_one, one_mul, sectionRMap_self H s hs q, map_one,
    cosetAction_eq_smul H s hs 1 q, one_smul]
  rfl

/-- For any commutative subgroup $H \le G$, Mackey's induced formula satisfies the representation
composition law $\rho_\chi(g_1 g_2) f = \rho_\chi(g_1)(\rho_\chi(g_2) f)$. -/
theorem mackeyIndRep_mul {𝕜 V : Type*} [Semiring 𝕜] [AddCommMonoid V] [Module 𝕜 V]
    (hcomm : ∀ x y : H, x * y = y * x) (χ : H →* (V →ₗ[𝕜] V)) (g₁ g₂ : G) (f : G ⧸ H → V) :
    mackeyIndRep H s hs χ (g₁ * g₂) f = mackeyIndRep H s hs χ g₁ (mackeyIndRep H s hs χ g₂ f) := by
  funext q
  simp only [mackeyIndRep_apply, cosetAction_eq_smul H s hs]
  rw [sectionRMap_cocycle H s hs g₁ g₂ q, hcomm, map_mul, mul_inv_rev, mul_smul]
  rfl

end HomogeneousSpace

/-- The upper-half-plane section
$s(u, v) = \frac{1}{\sqrt{v}} \begin{pmatrix} v & u \\ 0 & 1 \end{pmatrix} \in
\mathrm{SL}_2(\mathbb{R})$ for $v > 0$, realized via `UpperHalfPlane.toSL2R`. -/
def sl2Section (u v : ℝ) (hv : 0 < v) : SL(2, ℝ) :=
  UpperHalfPlane.toSL2R ⟨⟨u, v⟩, hv⟩

@[simp]
theorem coe_sl2Section (u v : ℝ) (hv : 0 < v) :
    (sl2Section u v hv : Matrix (Fin 2) (Fin 2) ℝ) =
      Matrix.of ![![Real.sqrt v, u / Real.sqrt v], ![0, 1 / Real.sqrt v]] := by rfl

theorem coe_sl2Section_eq_smul (u v : ℝ) (hv : 0 < v) :
    (sl2Section u v hv : Matrix (Fin 2) (Fin 2) ℝ) =
      (1 / Real.sqrt v) • Matrix.of ![![v, u], ![0, 1]] := by
  have hsq : Real.sqrt v ≠ 0 := (Real.sqrt_pos.mpr hv).ne'
  ext i j
  fin_cases i <;> fin_cases j
  · simp
    field_simp [hsq]
    exact Real.sq_sqrt hv.le
  · simp [div_eq_inv_mul]
  · simp
  · simp

/-- Coordinate action of $\mathrm{SL}_2(R)$ on $R \times R$ parametrized by $\sigma \in R$. -/
def sl2BruteAct {R : Type*} [Field R] (σ : R) (g : SL(2, R)) (p : R × R) : R × R :=
  let a := g 0 0
  let b := g 0 1
  let c := g 1 0
  let d := g 1 1
  let den := (c * p.1 + d) ^ 2 - σ * (c * p.2) ^ 2
  (((a * p.1 + b) * (c * p.1 + d) - σ * c * a * p.2 ^ 2) / den, p.2 / den)

theorem sl2BruteAct_def {R : Type*} [Field R] (σ : R) (g : SL(2, R)) (p : R × R) :
    sl2BruteAct σ g p =
      ((((g 0 0 * p.1 + g 0 1) * (g 1 0 * p.1 + g 1 1) - σ * g 1 0 * g 0 0 * p.2 ^ 2) /
          ((g 1 0 * p.1 + g 1 1) ^ 2 - σ * (g 1 0 * p.2) ^ 2)),
        p.2 / ((g 1 0 * p.1 + g 1 1) ^ 2 - σ * (g 1 0 * p.2) ^ 2)) := by rfl

/-! ### 3. Unified hypercomplex algebras, algebraic exponentials, and Cayley transforms -/

/-- Division $(w.\mathrm{norm})^{-1} \cdot (z \bar{w})$ in `QuadraticAlgebra R σ 0`. -/
def quadraticDiv {R : Type*} [Field R] {σ : R} (z w : QuadraticAlgebra R σ 0) :
    QuadraticAlgebra R σ 0 :=
  (w.norm)⁻¹ • (z * star w)

theorem quadraticDiv_def {R : Type*} [Field R] {σ : R} (z w : QuadraticAlgebra R σ 0) :
    quadraticDiv z w = (w.norm)⁻¹ • (z * star w) := by rfl

/-- Fractional-linear Möbius transformation $w \mapsto \frac{a w + b}{c w + d}$ on
`QuadraticAlgebra R σ 0`. -/
def hypercomplexMoebius {R : Type*} [Field R] (σ : R) (g : SL(2, R))
    (w : QuadraticAlgebra R σ 0) : QuadraticAlgebra R σ 0 :=
  quadraticDiv (g 0 0 • w + algebraMap R _ (g 0 1)) (g 1 0 • w + algebraMap R _ (g 1 1))

theorem hypercomplexMoebius_def {R : Type*} [Field R] (σ : R) (g : SL(2, R))
    (w : QuadraticAlgebra R σ 0) :
    hypercomplexMoebius σ g w =
      quadraticDiv (g 0 0 • w + algebraMap R _ (g 0 1)) (g 1 0 • w + algebraMap R _ (g 1 1)) := by
        rfl

/-- Algebraic involution $x + \varepsilon y \mapsto x - \varepsilon y$ on `DualNumber R` as an
$R$-algebra equivalence. -/
def dualAlgConj (R : Type*) [CommRing R] : DualNumber R ≃ₐ[R] DualNumber R :=
  QuadraticAlgebra.algEquivDualNumber.symm.trans
    (QuadraticAlgebra.starAlgEquiv.trans QuadraticAlgebra.algEquivDualNumber)

@[simp]
theorem fst_dualAlgConj {R : Type*} [CommRing R] (w : DualNumber R) :
    (dualAlgConj R w).fst = w.fst := by
  simp [dualAlgConj]

@[simp]
theorem snd_dualAlgConj {R : Type*} [CommRing R] (w : DualNumber R) :
    (dualAlgConj R w).snd = -w.snd := by
  simp [dualAlgConj]

/-- Elliptic algebraic exponential $e^{\mathrm{i} t} = \cos t + \mathrm{i} \sin t \in
\mathbb{C}$. -/
def ellipticExp (t : ℝ) : ℂ := Complex.exp (Complex.I * t)

theorem ellipticExp_def (t : ℝ) : ellipticExp t = Complex.exp (Complex.I * t) := by rfl

/-- Parabolic algebraic exponential
$e^{\varepsilon t} = 1 + \varepsilon t \in R[\varepsilon]$. -/
def parabolicAlgExp {R : Type*} [CommSemiring R] (t : R) : DualNumber R :=
  1 + t • DualNumber.eps

theorem parabolicAlgExp_def {R : Type*} [CommSemiring R] (t : R) :
    parabolicAlgExp t = 1 + t • DualNumber.eps := by rfl

@[simp]
theorem fst_parabolicAlgExp {R : Type*} [CommSemiring R] (t : R) :
    (parabolicAlgExp t).fst = 1 := by
  simp [parabolicAlgExp]

@[simp]
theorem snd_parabolicAlgExp {R : Type*} [CommSemiring R] (t : R) :
    (parabolicAlgExp t).snd = t := by
  simp [parabolicAlgExp]

/-- Hyperbolic algebraic exponential $e^{\epsilon t} = \cosh t + \epsilon \sinh t$ in
`QuadraticAlgebra ℝ 1 0`. -/
def hyperbolicExp (t : ℝ) : QuadraticAlgebra ℝ 1 0 := ⟨Real.cosh t, Real.sinh t⟩

@[simp]
theorem re_hyperbolicExp (t : ℝ) : (hyperbolicExp t).re = Real.cosh t := by rfl

@[simp]
theorem im_hyperbolicExp (t : ℝ) : (hyperbolicExp t).im = Real.sinh t := by rfl

/-- Elliptic Cayley matrix
$\begin{pmatrix} 1 & -\mathrm{i} \\ -\mathrm{i} & 1 \end{pmatrix}$ over $\mathbb{C}$. -/
def ellipticCayley : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of ![![1, -Complex.I], ![-Complex.I, 1]]

theorem ellipticCayley_def :
    ellipticCayley = Matrix.of ![![1, -Complex.I], ![-Complex.I, 1]] := by rfl

/-- Unscaled inverse elliptic Cayley matrix
$\begin{pmatrix} 1 & \mathrm{i} \\ \mathrm{i} & 1 \end{pmatrix}$ over $\mathbb{C}$. -/
def ellipticCayleyRight : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of ![![1, Complex.I], ![Complex.I, 1]]

theorem ellipticCayleyRight_def :
    ellipticCayleyRight = Matrix.of ![![1, Complex.I], ![Complex.I, 1]] := by rfl

/-- Hyperbolic Cayley matrix
$\begin{pmatrix} 1 & \epsilon \\ -\epsilon & 1 \end{pmatrix}$ over `QuadraticAlgebra R 1 0`. -/
def hyperbolicCayley {R : Type*} [CommRing R] : Matrix (Fin 2) (Fin 2) (QuadraticAlgebra R 1 0) :=
  Matrix.of ![![1, QuadraticAlgebra.omega], ![-QuadraticAlgebra.omega, 1]]

theorem hyperbolicCayley_def {R : Type*} [CommRing R] :
    (hyperbolicCayley : Matrix (Fin 2) (Fin 2) (QuadraticAlgebra R 1 0)) =
      Matrix.of ![![1, QuadraticAlgebra.omega], ![-QuadraticAlgebra.omega, 1]] := by rfl

/-- Unscaled inverse hyperbolic Cayley matrix
$\begin{pmatrix} 1 & -\epsilon \\ \epsilon & 1 \end{pmatrix}$ over `QuadraticAlgebra R 1 0`. -/
def hyperbolicCayleyRight {R : Type*} [CommRing R] :
    Matrix (Fin 2) (Fin 2) (QuadraticAlgebra R 1 0) :=
  Matrix.of ![![1, -QuadraticAlgebra.omega], ![QuadraticAlgebra.omega, 1]]

theorem hyperbolicCayleyRight_def {R : Type*} [CommRing R] :
    (hyperbolicCayleyRight : Matrix (Fin 2) (Fin 2) (QuadraticAlgebra R 1 0)) =
      Matrix.of ![![1, -QuadraticAlgebra.omega], ![QuadraticAlgebra.omega, 1]] := by rfl

/-- Parabolic Cayley matrix
$C_\varepsilon = \begin{pmatrix} 1 & -\varepsilon \\ -\varepsilon & 1 \end{pmatrix}$ over
`DualNumber R`. -/
def parabolicCayley {R : Type*} [CommRing R] : Matrix (Fin 2) (Fin 2) (DualNumber R) :=
  Matrix.of ![![1, -DualNumber.eps], ![-DualNumber.eps, 1]]

theorem parabolicCayley_def {R : Type*} [CommRing R] :
    (parabolicCayley : Matrix (Fin 2) (Fin 2) (DualNumber R)) =
      Matrix.of ![![1, -DualNumber.eps], ![-DualNumber.eps, 1]] := by rfl

/-- Inverse parabolic Cayley matrix
$C_\varepsilon^{-1} = \begin{pmatrix} 1 & \varepsilon \\ \varepsilon & 1 \end{pmatrix}$ over
`DualNumber R`. -/
def parabolicCayleyInv {R : Type*} [CommRing R] : Matrix (Fin 2) (Fin 2) (DualNumber R) :=
  Matrix.of ![![1, DualNumber.eps], ![DualNumber.eps, 1]]

theorem parabolicCayleyInv_def {R : Type*} [CommRing R] :
    (parabolicCayleyInv : Matrix (Fin 2) (Fin 2) (DualNumber R)) =
      Matrix.of ![![1, DualNumber.eps], ![DualNumber.eps, 1]] := by rfl

/-- Right inverse identity $C_\varepsilon C_\varepsilon^{-1} = I_2$ for the parabolic Cayley
matrices over `DualNumber R`. -/
@[simp]
theorem parabolicCayley_mul_inv {R : Type*} [CommRing R] :
    (parabolicCayley : Matrix (Fin 2) (Fin 2) (DualNumber R)) * parabolicCayleyInv = 1 := by
  rw [parabolicCayley_def, parabolicCayleyInv_def]
  refine Matrix.ext fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;> refine TrivSqZeroExt.ext ?_ ?_ <;> simp

/-- Left inverse identity $C_\varepsilon^{-1} C_\varepsilon = I_2$ for the parabolic Cayley
matrices over `DualNumber R`. -/
@[simp]
theorem parabolicCayleyInv_mul {R : Type*} [CommRing R] :
    (parabolicCayleyInv : Matrix (Fin 2) (Fin 2) (DualNumber R)) * parabolicCayley = 1 := by
  rw [parabolicCayley_def, parabolicCayleyInv_def]
  refine Matrix.ext fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;> refine TrivSqZeroExt.ext ?_ ?_ <;> simp

/-- Geometric parabolic cosine $\mathrm{cosp}\,t = 1 - t^2$. -/
@[expose]
def cosp {R : Type*} [Ring R] (t : R) : R := 1 - t ^ 2

/-- Geometric parabolic sine $\mathrm{sinp}\,t = t$. -/
@[expose]
def sinp {R : Type*} (t : R) : R := t

@[simp]
theorem cosp_apply {R : Type*} [Ring R] (t : R) : cosp t = 1 - t ^ 2 := by rfl

@[simp]
theorem sinp_apply {R : Type*} (t : R) : sinp t = t := by rfl

/-! ### 4. Parabolic geometric operations and homogeneous polar coordinate algebra -/

/-- Geometric $N$-parabolic Möbius rotation
$w \mapsto \frac{(1 + \varepsilon t) w + t}{1 - \varepsilon t}$ on `DualNumber R`. -/
def parabolicRotN {R : Type*} [Field R] (t : R) (w : DualNumber R) : DualNumber R :=
  ((1 + t • DualNumber.eps) * w + TrivSqZeroExt.inl t) * (1 - t • DualNumber.eps)⁻¹

theorem parabolicRotN_def {R : Type*} [Field R] (t : R) (w : DualNumber R) :
    parabolicRotN t w =
      ((1 + t • DualNumber.eps) * w + TrivSqZeroExt.inl t) * (1 - t • DualNumber.eps)⁻¹ := by rfl

@[simp]
theorem fst_parabolicRotN {R : Type*} [Field R] (t : R) (w : DualNumber R) :
    (parabolicRotN t w).fst = w.fst + t := by
  simp [parabolicRotN]

@[simp]
theorem snd_parabolicRotN {R : Type*} [Field R] (t : R) (w : DualNumber R) :
    (parabolicRotN t w).snd = w.snd + 2 * w.fst * t + t ^ 2 := by
  simp [parabolicRotN, TrivSqZeroExt.snd_inv]
  ring

/-- Geometric $N'$-parabolic Möbius rotation
$w \mapsto \frac{(1 - \varepsilon t) w}{t w + (1 + \varepsilon t)}$ on `DualNumber R`. -/
def parabolicRotNPrime {R : Type*} [Field R] (t : R) (w : DualNumber R) : DualNumber R :=
  ((1 - t • DualNumber.eps) * w) * (TrivSqZeroExt.inl t * w + (1 + t • DualNumber.eps))⁻¹

theorem parabolicRotNPrime_def {R : Type*} [Field R] (t : R) (w : DualNumber R) :
    parabolicRotNPrime t w =
      ((1 - t • DualNumber.eps) * w) * (TrivSqZeroExt.inl t * w + (1 + t • DualNumber.eps))⁻¹ :=
  by rfl

/-- Parabolic modulus $|u + \varepsilon v| = u^2 - v$ for subgroup $N$. -/
def parabolicModN {R : Type*} [Ring R] (w : DualNumber R) : R := w.fst ^ 2 - w.snd

/-- Parabolic modulus $|u + \varepsilon v|' = \frac{u^2}{v + 1}$ for subgroup $N'$. -/
def parabolicModNPrime {R : Type*} [Field R] (w : DualNumber R) : R := w.fst ^ 2 / (w.snd + 1)

/-- Parabolic argument $\arg(u + \varepsilon v) = u$ for subgroup $N$. -/
def parabolicArgN {R : Type*} (w : DualNumber R) : R := w.fst

/-- Parabolic argument $\arg'(u + \varepsilon v) = \frac{1}{u}$ for subgroup $N'$. -/
def parabolicArgNPrime {R : Type*} [Field R] (w : DualNumber R) : R := 1 / w.fst

@[simp]
theorem parabolicModN_apply {R : Type*} [Ring R] (w : DualNumber R) :
    parabolicModN w = w.fst ^ 2 - w.snd := by rfl

@[simp]
theorem parabolicModNPrime_apply {R : Type*} [Field R] (w : DualNumber R) :
    parabolicModNPrime w = w.fst ^ 2 / (w.snd + 1) := by rfl

@[simp]
theorem parabolicArgN_apply {R : Type*} (w : DualNumber R) : parabolicArgN w = w.fst := by rfl

@[simp]
theorem parabolicArgNPrime_apply {R : Type*} [Field R] (w : DualNumber R) :
    parabolicArgNPrime w = 1 / w.fst := by rfl

/-- Geometric parabolic conjugation $\overline{u + \varepsilon v} = -u + \varepsilon v$. -/
def parabolicConj {R : Type*} [Neg R] (w : DualNumber R) : DualNumber R := ⟨-w.fst, w.snd⟩

@[simp]
theorem fst_parabolicConj {R : Type*} [Neg R] (w : DualNumber R) :
    (parabolicConj w).fst = -w.fst := by rfl

@[simp]
theorem snd_parabolicConj {R : Type*} [Neg R] (w : DualNumber R) :
    (parabolicConj w).snd = w.snd := by rfl

/-- Geometric parabolic product for subgroup $N$:
$(u, v) * (u', v') = (u + u', (u + u')^2 - (u^2 - v)(u'^2 - v'))$. -/
def parabolicMulN {R : Type*} [Ring R] (w w' : DualNumber R) : DualNumber R :=
  ⟨w.fst + w'.fst, (w.fst + w'.fst) ^ 2 - (w.fst ^ 2 - w.snd) * (w'.fst ^ 2 - w'.snd)⟩

/-- Geometric parabolic product for subgroup $N'$:
$(u, v) * (u', v') = \left(\frac{u u'}{u + u'}, \frac{(v + 1)(v' + 1)}{(u + u')^2} - 1\right)$. -/
def parabolicMulNPrime {R : Type*} [Field R] (w w' : DualNumber R) : DualNumber R :=
  ⟨w.fst * w'.fst / (w.fst + w'.fst),
    (w.snd + 1) * (w'.snd + 1) / (w.fst + w'.fst) ^ 2 - 1⟩

@[simp]
theorem fst_parabolicMulN {R : Type*} [Ring R] (w w' : DualNumber R) :
    (parabolicMulN w w').fst = w.fst + w'.fst := by rfl

@[simp]
theorem snd_parabolicMulN {R : Type*} [Ring R] (w w' : DualNumber R) :
    (parabolicMulN w w').snd =
      (w.fst + w'.fst) ^ 2 - (w.fst ^ 2 - w.snd) * (w'.fst ^ 2 - w'.snd) := by rfl

@[simp]
theorem fst_parabolicMulNPrime {R : Type*} [Field R] (w w' : DualNumber R) :
    (parabolicMulNPrime w w').fst = w.fst * w'.fst / (w.fst + w'.fst) := by rfl

@[simp]
theorem snd_parabolicMulNPrime {R : Type*} [Field R] (w w' : DualNumber R) :
    (parabolicMulNPrime w w').snd =
      (w.snd + 1) * (w'.snd + 1) / (w.fst + w'.fst) ^ 2 - 1 := by rfl

/-- Parabolic scalar multiplication $a \cdot (u, v) = (u, a v + u^2 (1 - a))$ for subgroup $N$. -/
def parabolicSMulN {R : Type*} [Ring R] (a : R) (w : DualNumber R) : DualNumber R :=
  ⟨w.fst, a * w.snd + w.fst ^ 2 * (1 - a)⟩

/-- Parabolic scalar multiplication $a \cdot (u, v) = \left(u, \frac{v + 1}{a} - 1\right)$ for
subgroup $N'$. -/
def parabolicSMulNPrime {R : Type*} [Field R] (a : R) (w : DualNumber R) : DualNumber R :=
  ⟨w.fst, (w.snd + 1) / a - 1⟩

@[simp]
theorem fst_parabolicSMulN {R : Type*} [Ring R] (a : R) (w : DualNumber R) :
    (parabolicSMulN a w).fst = w.fst := by rfl

@[simp]
theorem snd_parabolicSMulN {R : Type*} [Ring R] (a : R) (w : DualNumber R) :
    (parabolicSMulN a w).snd = a * w.snd + w.fst ^ 2 * (1 - a) := by rfl

@[simp]
theorem fst_parabolicSMulNPrime {R : Type*} [Field R] (a : R) (w : DualNumber R) :
    (parabolicSMulNPrime a w).fst = w.fst := by rfl

@[simp]
theorem snd_parabolicSMulNPrime {R : Type*} [Field R] (a : R) (w : DualNumber R) :
    (parabolicSMulNPrime a w).snd = (w.snd + 1) / a - 1 := by rfl

/-- Exotic vector addition for subgroup $N$ determined by $|w_1 + w_2| = |w_1| + |w_2|$ and
$\arg(w_1 + w_2) = \frac{\arg w_1 |w_1| + \arg w_2 |w_2|}{|w_1 + w_2|}$. -/
def parabolicAddN {R : Type*} [Field R] (w₁ w₂ : DualNumber R) : DualNumber R :=
  let r := parabolicModN w₁ + parabolicModN w₂
  let u := (parabolicArgN w₁ * parabolicModN w₁ + parabolicArgN w₂ * parabolicModN w₂) / r
  ⟨u, u ^ 2 - r⟩

/-- Exotic vector addition for subgroup $N'$ determined by $|w_1 + w_2|' = |w_1|' + |w_2|'$ and
$\arg'(w_1 + w_2) = \frac{\arg' w_1 |w_1|' + \arg' w_2 |w_2|'}{|w_1 + w_2|'}$. -/
def parabolicAddNPrime {R : Type*} [Field R] (w₁ w₂ : DualNumber R) : DualNumber R :=
  let r := parabolicModNPrime w₁ + parabolicModNPrime w₂
  let arg :=
    (parabolicArgNPrime w₁ * parabolicModNPrime w₁ +
      parabolicArgNPrime w₂ * parabolicModNPrime w₂) / r
  let u := 1 / arg
  ⟨u, u ^ 2 / r - 1⟩

theorem parabolicAddN_def {R : Type*} [Field R] (w₁ w₂ : DualNumber R) :
    parabolicAddN w₁ w₂ =
      let r := parabolicModN w₁ + parabolicModN w₂
      let u := (parabolicArgN w₁ * parabolicModN w₁ + parabolicArgN w₂ * parabolicModN w₂) / r
      ⟨u, u ^ 2 - r⟩ := by rfl

theorem parabolicAddNPrime_def {R : Type*} [Field R] (w₁ w₂ : DualNumber R) :
    parabolicAddNPrime w₁ w₂ =
      let r := parabolicModNPrime w₁ + parabolicModNPrime w₂
      let arg :=
        (parabolicArgNPrime w₁ * parabolicModNPrime w₁ +
          parabolicArgNPrime w₂ * parabolicModNPrime w₂) / r
      let u := 1 / arg
      ⟨u, u ^ 2 / r - 1⟩ := by rfl

/-- Homogeneous polar coordinate pair $[a, r] = [|w|^{(\prime)} \arg^{(\prime)} w, |w|^{(\prime)}]$
linearizing exotic addition and parabolic multiplication across denominator zeros. -/
@[ext]
structure HomogPolar (R : Type u) where
  /-- Weighted angular coordinate $a = |w|^{(\prime)} \arg^{(\prime)} w$. -/
  angProd : R
  /-- Parabolic modulus coordinate $r = |w|^{(\prime)}$. -/
  modCoord : R

/-- Zero $[0, 0]$ in `HomogPolar R`. -/
instance instZeroHomogPolar {R : Type u} [Zero R] : Zero (HomogPolar R) := ⟨⟨0, 0⟩⟩

/-- Multiplicative unit $[0, 1]$ in `HomogPolar R`. -/
instance instOneHomogPolar {R : Type u} [Zero R] [One R] : One (HomogPolar R) := ⟨⟨0, 1⟩⟩

/-- Componentwise addition $[a_1 + a_2, r_1 + r_2]$ on `HomogPolar R`. -/
instance instAddHomogPolar {R : Type u} [Add R] : Add (HomogPolar R) :=
  ⟨fun p q ↦ ⟨p.angProd + q.angProd, p.modCoord + q.modCoord⟩⟩

/-- Componentwise negation $[-a, -r]$ on `HomogPolar R`. -/
instance instNegHomogPolar {R : Type u} [Neg R] : Neg (HomogPolar R) :=
  ⟨fun p ↦ ⟨-p.angProd, -p.modCoord⟩⟩

/-- Componentwise subtraction $[a_1 - a_2, r_1 - r_2]$ on `HomogPolar R`. -/
instance instSubHomogPolar {R : Type u} [Sub R] : Sub (HomogPolar R) :=
  ⟨fun p q ↦ ⟨p.angProd - q.angProd, p.modCoord - q.modCoord⟩⟩

/-- Homogeneous polar multiplication $[a_1 r_2 + a_2 r_1, r_1 r_2]$ on `HomogPolar R`. -/
instance instMulHomogPolar {R : Type u} [Add R] [Mul R] : Mul (HomogPolar R) :=
  ⟨fun p q ↦ ⟨p.angProd * q.modCoord + q.angProd * p.modCoord, p.modCoord * q.modCoord⟩⟩

@[simp]
theorem HomogPolar.angProd_zero {R : Type u} [Zero R] :
    (0 : HomogPolar R).angProd = 0 := by rfl

@[simp]
theorem HomogPolar.modCoord_zero {R : Type u} [Zero R] :
    (0 : HomogPolar R).modCoord = 0 := by rfl

@[simp]
theorem HomogPolar.angProd_one {R : Type u} [Zero R] [One R] :
    (1 : HomogPolar R).angProd = 0 := by rfl

@[simp]
theorem HomogPolar.modCoord_one {R : Type u} [Zero R] [One R] :
    (1 : HomogPolar R).modCoord = 1 := by rfl

@[simp]
theorem HomogPolar.angProd_add {R : Type u} [Add R] (p q : HomogPolar R) :
    (p + q).angProd = p.angProd + q.angProd := by rfl

@[simp]
theorem HomogPolar.modCoord_add {R : Type u} [Add R] (p q : HomogPolar R) :
    (p + q).modCoord = p.modCoord + q.modCoord := by rfl

@[simp]
theorem HomogPolar.angProd_neg {R : Type u} [Neg R] (p : HomogPolar R) :
    (-p).angProd = -p.angProd := by rfl

@[simp]
theorem HomogPolar.modCoord_neg {R : Type u} [Neg R] (p : HomogPolar R) :
    (-p).modCoord = -p.modCoord := by rfl

@[simp]
theorem HomogPolar.angProd_sub {R : Type u} [Sub R] (p q : HomogPolar R) :
    (p - q).angProd = p.angProd - q.angProd := by rfl

@[simp]
theorem HomogPolar.modCoord_sub {R : Type u} [Sub R] (p q : HomogPolar R) :
    (p - q).modCoord = p.modCoord - q.modCoord := by rfl

@[simp]
theorem HomogPolar.angProd_mul {R : Type u} [Add R] [Mul R] (p q : HomogPolar R) :
    (p * q).angProd = p.angProd * q.modCoord + q.angProd * p.modCoord := by rfl

@[simp]
theorem HomogPolar.modCoord_mul {R : Type u} [Add R] [Mul R] (p q : HomogPolar R) :
    (p * q).modCoord = p.modCoord * q.modCoord := by rfl

/-- Commutative ring structure on `HomogPolar R` with $[a_1, r_1] + [a_2, r_2] = [a_1 + a_2,
r_1 + r_2]$, $[a_1, r_1] \cdot [a_2, r_2] = [a_1 r_2 + a_2 r_1, r_1 r_2]$, $0 = [0, 0]$, and
$1 = [0, 1]$. -/
instance instCommRingHomogPolar {R : Type u} [CommRing R] : CommRing (HomogPolar R) where
  nsmul n p := ⟨n • p.angProd, n • p.modCoord⟩
  nsmul_zero _ := by ext <;> exact zero_nsmul _
  nsmul_succ _ _ := by ext <;> exact succ_nsmul _ _
  zsmul n p := ⟨n • p.angProd, n • p.modCoord⟩
  zsmul_zero' _ := by ext <;> exact zero_zsmul _
  zsmul_succ' _ _ := by ext <;> exact SubNegMonoid.zsmul_succ' _ _
  zsmul_neg' _ _ := by ext <;> exact SubNegMonoid.zsmul_neg' _ _
  add_assoc _ _ _ := by ext <;> exact add_assoc _ _ _
  zero_add _ := by ext <;> exact zero_add _
  add_zero _ := by ext <;> exact add_zero _
  add_comm _ _ := by ext <;> exact add_comm _ _
  sub_eq_add_neg _ _ := by ext <;> exact sub_eq_add_neg _ _
  neg_add_cancel _ := by ext <;> exact neg_add_cancel _
  mul_assoc _ _ _ := by ext <;> simp <;> ring
  one_mul _ := by ext <;> simp
  mul_one _ := by ext <;> simp
  left_distrib _ _ _ := by ext <;> simp <;> ring
  right_distrib _ _ _ := by ext <;> simp <;> ring
  zero_mul _ := by ext <;> simp
  mul_zero _ := by ext <;> simp
  mul_comm _ _ := by ext <;> simp <;> ring

/-- Scalar module structure $c \cdot [a, r] = [c a, c r]$ on `HomogPolar R`. -/
instance instModuleHomogPolar {R : Type u} [CommRing R] : Module R (HomogPolar R) where
  smul c p := ⟨c * p.angProd, c * p.modCoord⟩
  one_smul _ := by ext <;> exact one_mul _
  mul_smul _ _ _ := by ext <;> exact mul_assoc _ _ _
  smul_zero _ := by ext <;> exact mul_zero _
  smul_add _ _ _ := by ext <;> exact mul_add _ _ _
  add_smul _ _ _ := by ext <;> exact add_mul _ _ _
  zero_smul _ := by ext <;> exact zero_mul _

@[simp]
theorem HomogPolar.angProd_smul {R : Type u} [CommRing R] (c : R) (p : HomogPolar R) :
    (c • p).angProd = c * p.angProd := by rfl

@[simp]
theorem HomogPolar.modCoord_smul {R : Type u} [CommRing R] (c : R) (p : HomogPolar R) :
    (c • p).modCoord = c * p.modCoord := by rfl

/-- $R$-algebra structure on `HomogPolar R` with scalar embedding $c \mapsto [0, c]$. -/
instance instAlgebraHomogPolar {R : Type u} [CommRing R] : Algebra R (HomogPolar R) where
  algebraMap :=
    { toFun c := ⟨0, c⟩
      map_one' := rfl
      map_mul' _ _ := by ext <;> simp
      map_zero' := rfl
      map_add' _ _ := by ext <;> simp }
  commutes' _ _ := mul_comm _ _
  smul_def' _ _ := by ext <;> simp [mul_comm]

/-- $R$-algebra isomorphism `HomogPolar R ≃ₐ[R] DualNumber R` sending $[a, r] \mapsto
r + \varepsilon a$. -/
def homogPolarAlgEquivDual {R : Type u} [CommRing R] : HomogPolar R ≃ₐ[R] DualNumber R where
  toFun p := TrivSqZeroExt.inl p.modCoord + TrivSqZeroExt.inr p.angProd
  invFun w := ⟨w.snd, w.fst⟩
  left_inv _ := by ext <;> simp
  right_inv w := TrivSqZeroExt.inl_fst_add_inr_snd_eq w
  map_mul' _ _ := by refine TrivSqZeroExt.ext ?_ ?_ <;> simp; ring
  map_add' _ _ := by refine TrivSqZeroExt.ext ?_ ?_ <;> simp
  commutes' _ := by refine TrivSqZeroExt.ext ?_ ?_ <;> simp [Algebra.algebraMap_eq_smul_one]

/-- Conjugation $[a, r] \mapsto [-a, r]$ on homogeneous polar coordinates. -/
@[expose]
def homogConj {R : Type u} [Neg R] (p : HomogPolar R) : HomogPolar R :=
  ⟨-p.angProd, p.modCoord⟩

/-- Parabolic rotation $[a, r] \mapsto [a + t r, r] = [a, r] \cdot [t, 1]$ on `HomogPolar R`. -/
@[expose]
def homogRot {R : Type u} [Add R] [Mul R] (t : R) (p : HomogPolar R) : HomogPolar R :=
  ⟨p.angProd + t * p.modCoord, p.modCoord⟩

@[simp]
theorem angProd_homogConj {R : Type u} [Neg R] (p : HomogPolar R) :
    (homogConj p).angProd = -p.angProd := by rfl

@[simp]
theorem modCoord_homogConj {R : Type u} [Neg R] (p : HomogPolar R) :
    (homogConj p).modCoord = p.modCoord := by rfl

@[simp]
theorem angProd_homogRot {R : Type u} [Add R] [Mul R] (t : R) (p : HomogPolar R) :
    (homogRot t p).angProd = p.angProd + t * p.modCoord := by rfl

@[simp]
theorem modCoord_homogRot {R : Type u} [Add R] [Mul R] (t : R) (p : HomogPolar R) :
    (homogRot t p).modCoord = p.modCoord := by rfl

/-- `homogRot t` is multiplication by $[t, 1]$ in `HomogPolar R`, hence $R$-linear and
norm-preserving, and satisfies $(p \bar{p}).\mathrm{modCoord} = p.\mathrm{modCoord}^2$. -/
theorem homogPolar_algebraic_properties {R : Type u} [CommRing R] (t c : R)
    (p q : HomogPolar R) :
    homogRot t p = p * ⟨t, 1⟩ ∧
      homogRot t (p + q) = homogRot t p + homogRot t q ∧
      homogRot t (c • p) = c • homogRot t p ∧
      homogRot t p * homogConj (homogRot t q) = p * homogConj q ∧
      (p * homogConj p).modCoord = p.modCoord ^ 2 := by
  refine ⟨by ext <;> simp, ?_, ?_, ?_, by simp [sq]⟩
  · ext <;> simp; ring
  · ext <;> simp; ring
  · ext <;> simp; ring

/-- Map from $N$-coordinates $(u, v)$ to homogeneous polar coordinates $[u(u^2 - v), u^2 - v]$. -/
def toHomogPolarN {R : Type u} [Ring R] (w : DualNumber R) : HomogPolar R :=
  ⟨parabolicArgN w * parabolicModN w, parabolicModN w⟩

theorem toHomogPolarN_def {R : Type u} [Ring R] (w : DualNumber R) :
    toHomogPolarN w = ⟨parabolicArgN w * parabolicModN w, parabolicModN w⟩ := by rfl

/-- Map from $N'$-coordinates $(u, v)$ to homogeneous polar coordinates
$[\frac{u}{v + 1}, \frac{u^2}{v + 1}]$. -/
def toHomogPolarNPrime {R : Type u} [Field R] (w : DualNumber R) : HomogPolar R :=
  ⟨parabolicArgNPrime w * parabolicModNPrime w, parabolicModNPrime w⟩

theorem toHomogPolarNPrime_def {R : Type u} [Field R] (w : DualNumber R) :
    toHomogPolarNPrime w = ⟨parabolicArgNPrime w * parabolicModNPrime w, parabolicModNPrime w⟩ :=
  by rfl

/-- Partial inverse from `HomogPolar R` to $N$-coordinates $(u, v) = (a / r, (a / r)^2 - r)$. -/
@[expose]
def ofHomogPolarN {R : Type u} [Field R] (p : HomogPolar R) : DualNumber R :=
  ⟨p.angProd / p.modCoord, (p.angProd / p.modCoord) ^ 2 - p.modCoord⟩

/-- Partial inverse from `HomogPolar R` to $N'$-coordinates
$(u, v) = \left(\frac{1}{a / r}, \frac{u^2}{r} - 1\right)$. -/
@[expose]
def ofHomogPolarNPrime {R : Type u} [Field R] (p : HomogPolar R) : DualNumber R :=
  let arg := p.angProd / p.modCoord
  let u := 1 / arg
  ⟨u, u ^ 2 / p.modCoord - 1⟩

@[simp]
theorem fst_ofHomogPolarN {R : Type u} [Field R] (p : HomogPolar R) :
    (ofHomogPolarN p).fst = p.angProd / p.modCoord := by rfl

@[simp]
theorem snd_ofHomogPolarN {R : Type u} [Field R] (p : HomogPolar R) :
    (ofHomogPolarN p).snd = (p.angProd / p.modCoord) ^ 2 - p.modCoord := by rfl

@[simp]
theorem fst_ofHomogPolarNPrime {R : Type u} [Field R] (p : HomogPolar R) :
    (ofHomogPolarNPrime p).fst = p.modCoord / p.angProd := by
  change 1 / (p.angProd / p.modCoord) = _
  exact one_div_div _ _

@[simp]
theorem snd_ofHomogPolarNPrime {R : Type u} [Field R] (p : HomogPolar R) :
    (ofHomogPolarNPrime p).snd = (p.modCoord / p.angProd) ^ 2 / p.modCoord - 1 := by
  change (1 / (p.angProd / p.modCoord)) ^ 2 / p.modCoord - 1 = _
  rw [one_div_div]

@[simp]
theorem angProd_toHomogPolarN {R : Type u} [Ring R] (w : DualNumber R) :
    (toHomogPolarN w).angProd = w.fst * parabolicModN w := by
  rw [toHomogPolarN_def, parabolicArgN_apply]

@[simp]
theorem modCoord_toHomogPolarN {R : Type u} [Ring R] (w : DualNumber R) :
    (toHomogPolarN w).modCoord = parabolicModN w := by
  rw [toHomogPolarN_def]

@[simp]
theorem angProd_toHomogPolarNPrime {R : Type u} [Field R] (w : DualNumber R) :
    (toHomogPolarNPrime w).angProd = w.fst / (w.snd + 1) := by
  rw [toHomogPolarNPrime_def, parabolicArgNPrime_apply, parabolicModNPrime_apply]
  rcases eq_or_ne w.fst 0 with h | h
  · simp [h]
  · rw [mul_div_assoc', sq, ← mul_assoc, one_div_mul_cancel h, one_mul]

@[simp]
theorem modCoord_toHomogPolarNPrime {R : Type u} [Field R] (w : DualNumber R) :
    (toHomogPolarNPrime w).modCoord = parabolicModNPrime w := by
  rw [toHomogPolarNPrime_def]

/-- Right inverse `toHomogPolarN (ofHomogPolarN p) = p` when $r \ne 0$. -/
theorem toHomogPolarN_ofHomogPolarN {R : Type u} [Field R] {p : HomogPolar R}
    (hr : p.modCoord ≠ 0) : toHomogPolarN (ofHomogPolarN p) = p := by
  ext
  · simp [div_mul_cancel₀ _ hr]
  · simp

/-- Left inverse `ofHomogPolarN (toHomogPolarN w) = w` when $|w| \ne 0$. -/
theorem ofHomogPolarN_toHomogPolarN {R : Type u} [Field R] {w : DualNumber R}
    (hw : parabolicModN w ≠ 0) : ofHomogPolarN (toHomogPolarN w) = w := by
  have hw' : w.fst ^ 2 - w.snd ≠ 0 := hw
  refine TrivSqZeroExt.ext ?_ ?_ <;> simp [mul_div_cancel_right₀ _ hw']

/-- `toHomogPolarN` maps `parabolicAddN w₁ w₂` to `toHomogPolarN w₁ + toHomogPolarN w₂` when
$|w_1| + |w_2| \ne 0$. -/
theorem toHomogPolarN_add {R : Type u} [Field R] {w₁ w₂ : DualNumber R}
    (hr : parabolicModN w₁ + parabolicModN w₂ ≠ 0) :
    toHomogPolarN (parabolicAddN w₁ w₂) = toHomogPolarN w₁ + toHomogPolarN w₂ := by
  have h : parabolicAddN w₁ w₂ = ofHomogPolarN (toHomogPolarN w₁ + toHomogPolarN w₂) := by
    rw [parabolicAddN_def, ofHomogPolarN, HomogPolar.angProd_add, HomogPolar.modCoord_add,
      toHomogPolarN_def, toHomogPolarN_def]
  rw [h]
  exact toHomogPolarN_ofHomogPolarN (p := toHomogPolarN w₁ + toHomogPolarN w₂) hr

/-- `toHomogPolarN` intertwines `parabolicMulN`, `parabolicConj`, `parabolicRotN`, and
`parabolicSMulN` globally, and `parabolicAddN` whenever $|w_1| + |w_2| \ne 0$. -/
theorem toHomogPolarN_intertwines {R : Type u} [Field R] (t a : R) (w w₁ w₂ : DualNumber R) :
    toHomogPolarN (parabolicMulN w₁ w₂) = toHomogPolarN w₁ * toHomogPolarN w₂ ∧
      toHomogPolarN (parabolicConj w) = homogConj (toHomogPolarN w) ∧
      toHomogPolarN (parabolicRotN t w) = homogRot t (toHomogPolarN w) ∧
      toHomogPolarN (parabolicSMulN a w) = a • toHomogPolarN w ∧
      (parabolicModN w₁ + parabolicModN w₂ ≠ 0 →
        toHomogPolarN (parabolicAddN w₁ w₂) = toHomogPolarN w₁ + toHomogPolarN w₂) := by
  refine ⟨?_, by ext <;> simp, ?_, ?_, fun hr ↦ toHomogPolarN_add hr⟩
  · ext <;> simp; ring
  · ext <;> simp <;> ring
  · ext <;> simp <;> ring

/-- Right inverse `toHomogPolarNPrime (ofHomogPolarNPrime p) = p` when $a \ne 0$ and $r \ne 0$. -/
theorem toHomogPolarNPrime_ofHomogPolarNPrime {R : Type u} [Field R] {p : HomogPolar R}
    (ha : p.angProd ≠ 0) (hr : p.modCoord ≠ 0) :
    toHomogPolarNPrime (ofHomogPolarNPrime p) = p := by
  ext
  · simp only [angProd_toHomogPolarNPrime, fst_ofHomogPolarNPrime, snd_ofHomogPolarNPrime,
      sub_add_cancel]
    field_simp [ha, hr]
  · simp only [modCoord_toHomogPolarNPrime, parabolicModNPrime_apply, fst_ofHomogPolarNPrime,
      snd_ofHomogPolarNPrime, sub_add_cancel]
    field_simp [ha, hr]

/-- Left inverse `ofHomogPolarNPrime (toHomogPolarNPrime w) = w` when $u \ne 0$ and $v + 1 \ne 0$.
-/
theorem ofHomogPolarNPrime_toHomogPolarNPrime {R : Type u} [Field R] {w : DualNumber R}
    (hu : w.fst ≠ 0) (hv : w.snd + 1 ≠ 0) :
    ofHomogPolarNPrime (toHomogPolarNPrime w) = w := by
  refine TrivSqZeroExt.ext ?_ ?_
  · simp only [fst_ofHomogPolarNPrime, angProd_toHomogPolarNPrime, modCoord_toHomogPolarNPrime,
      parabolicModNPrime_apply]
    field_simp [hu, hv]
  · simp only [snd_ofHomogPolarNPrime, angProd_toHomogPolarNPrime, modCoord_toHomogPolarNPrime,
      parabolicModNPrime_apply]
    field_simp [hu, hv]
    ring

/-- `toHomogPolarNPrime` maps `parabolicAddNPrime w₁ w₂` to the homogeneous sum when $a_1 + a_2
\ne 0$ and $r_1 + r_2 \ne 0$. -/
theorem toHomogPolarNPrime_add {R : Type u} [Field R] {w₁ w₂ : DualNumber R}
    (ha : (toHomogPolarNPrime w₁ + toHomogPolarNPrime w₂).angProd ≠ 0)
    (hr : parabolicModNPrime w₁ + parabolicModNPrime w₂ ≠ 0) :
    toHomogPolarNPrime (parabolicAddNPrime w₁ w₂) =
      toHomogPolarNPrime w₁ + toHomogPolarNPrime w₂ := by
  have h : parabolicAddNPrime w₁ w₂ =
      ofHomogPolarNPrime (toHomogPolarNPrime w₁ + toHomogPolarNPrime w₂) := by
    rw [parabolicAddNPrime_def, ofHomogPolarNPrime, HomogPolar.angProd_add,
      HomogPolar.modCoord_add, toHomogPolarNPrime_def, toHomogPolarNPrime_def]
  rw [h]
  exact toHomogPolarNPrime_ofHomogPolarNPrime (p := toHomogPolarNPrime w₁ + toHomogPolarNPrime w₂)
    ha hr

/-- Both $N$- and $N'$-homogeneous polar norms satisfy $|w \bar{w}| = |w|^2$ unconditionally. -/
theorem modCoord_toHomogPolar_mul_conj {R : Type u} [Field R] (w : DualNumber R) :
    (toHomogPolarN w * homogConj (toHomogPolarN w)).modCoord = parabolicModN w ^ 2 ∧
      (toHomogPolarNPrime w * homogConj (toHomogPolarNPrime w)).modCoord =
        parabolicModNPrime w ^ 2 := by
  simp [sq]

/-! ### 5. Classification of one-parameter subgroup geometries of `SL(2, ℝ)` -/

/-- The three one-parameter subgroup geometries of $\mathrm{SL}_2(\mathbb{R})$: elliptic ($K$),
parabolic ($N'$), and hyperbolic ($A'$). -/
inductive SubgroupCase
  /-- Compact elliptic rotation subgroup $K$. -/
  | elliptic
  /-- Nilpotent parabolic subgroup $N'$. -/
  | parabolic
  /-- Split hyperbolic subgroup $A'$. -/
  | hyperbolic
  deriving DecidableEq, Repr

/-- Hypercomplex unit square $\sigma = \iota^2 \in \{-1, 0, 1\}$ associated to each subgroup
geometry. -/
@[expose]
def caseSign : SubgroupCase → ℝ
  | .elliptic => -1
  | .parabolic => 0
  | .hyperbolic => 1

@[simp]
theorem caseSign_elliptic : caseSign .elliptic = -1 := by rfl

@[simp]
theorem caseSign_parabolic : caseSign .parabolic = 0 := by rfl

@[simp]
theorem caseSign_hyperbolic : caseSign .hyperbolic = 1 := by rfl

end PaperLib.Representation

end
