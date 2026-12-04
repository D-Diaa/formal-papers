/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.KnotTheory.Grid.Bennequin
public import PaperLib.LowDimTopology.Cork.Surgery
public import PaperLib.Topology.SurfaceMappingClass.BaseCases

import Mathlib.Tactic.Ring
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.ModularGroup

/-!
# Lefschetz Fibrations, Stein Handlebodies, and Trisection Handle Decompositions

This module formalizes trisection handle decompositions and Euler characteristic invariants built
on `PaperLib.LowDimTopology.Cork.HandleDecomposition`, positive Dehn-twist Lefschetz monodromy
factorizations in surface mapping class groups, and Gompf–Eliashberg Legendrian Stein
$2$-handlebodies under standard Lean axioms:

1. **Trisection handle decompositions and Euler characteristic laws**
   (`trisectionHandleDecomposition`, `trisectionEulerChar`): induced handle decompositions
   $(1, k_1, g - k_2, k_3, 1)$ of $(g; k_1, k_2, k_3)$-trisections, inclusion-exclusion Euler
   characteristic $2 + g - k_1 - k_2 - k_3$, connected-sum additivity, $(3; 1, 1, 1)$ interior
   stabilization invariance, and identifications with standard $4$-manifolds ($S^4$,
   $\mathbb{CP}^2$, $S^2 \times S^2$).
2. **Positive Lefschetz monodromy factorizations and the elliptic surface $E(1)$ witness**
   (`PositiveLefschetzFactorization`, `positiveTorusTwistSet`, `ellipticSurfaceE1Factorization`):
   ordered factorizations of $1 \in \mathrm{Mod}(\Sigma)$ into positive Dehn twists, Gompf
   symplectic fiber sums and cyclic Hurwitz shifts, orientation-preserving
   $\mathrm{SL}_2(\mathbb{Z})$ conjugacy characterization of right-handed torus Dehn twists (with
   chirality sharpness ruling out left-handed `torusLongitudeTwist`), and the explicit length-$12$
   positive torus Dehn-twist factorization $(D_1 D_2^{-1})^6 = 1$ modeling
   $E(1) = \mathbb{CP}^2 \# 9\overline{\mathbb{CP}}^2$ with $\chi(E(1)) = 12$ and $E(n)$ fiber
   sums.
3. **Gompf–Eliashberg Stein Legendrian $2$-handlebodies** (`gompfSteinFraming`,
   `steinKnotIntersectionForm`, `gompfChernEval`, `SteinLegendrianLinkDiagram`):
   Thurston–Bennequin framing $f(G) = \mathrm{tb}(G) - 1$, integral $2$-handle intersection forms,
   rotation-number Chern class evaluation $\langle c_1(J), [\Sigma_K]\rangle = \mathrm{rot}(K)$,
   universal characteristic parity $Q_W(x, x) \equiv \langle c_1(J), x\rangle \pmod 2$ over knot
   and link grids, and concrete Legendrian evaluations on `unknot 0` ($D^*S^2$) and
   `torusLink 1 2`.
4. **Unified Euler/Chern theorem and concrete witness** (`trisection_and_lefschetz_euler`): joint
   Euler characteristic identities for trisections and Lefschetz fibrations together with Chern
   class characteristic parity on Legendrian knot grids.

## Main declarations

* `PaperLib.LowDimTopology.FourManifold.trisectionHandleDecomposition`,
  `PaperLib.LowDimTopology.FourManifold.trisectionEulerChar`.
* `PaperLib.LowDimTopology.FourManifold.PositiveLefschetzFactorization`,
  `PaperLib.LowDimTopology.FourManifold.lefschetzEulerChar`,
  `PaperLib.LowDimTopology.FourManifold.positiveTorusTwistSet`,
  `PaperLib.LowDimTopology.FourManifold.ellipticSurfaceE1Factorization`.
* `PaperLib.LowDimTopology.FourManifold.gompfSteinFraming`,
  `PaperLib.LowDimTopology.FourManifold.steinKnotIntersectionForm`,
  `PaperLib.LowDimTopology.FourManifold.gompfChernEval`,
  `PaperLib.LowDimTopology.FourManifold.SteinLegendrianLinkDiagram`.
* `PaperLib.LowDimTopology.FourManifold.trisection_and_lefschetz_euler`.

## References

* B. Farb and D. Margalit, *A Primer on Mapping Class Groups*, Princeton Mathematical Series 49,
  Princeton University Press, 2011.
* D. Gay and R. Kirby, *Trisecting 4-manifolds*, *Geom. Topol.* **20** (2016), 3097–3132.
* R. E. Gompf, *A new construction of symplectic manifolds*, *Ann. of Math.* (2) **142** (1995),
  527–595.
* R. E. Gompf, *Handlebody construction of Stein surfaces*, *Ann. of Math.* (2) **148** (1998),
  619–693.
* R. E. Gompf and A. I. Stipsicz, *4-Manifolds and Kirby Calculus*, Graduate Studies in
  Mathematics 20, American Mathematical Society, 1999.
-/

public section

noncomputable section

open CategoryTheory Matrix Metric Module Set Topology
open scoped ContDiff Manifold MatrixGroups

namespace PaperLib.LowDimTopology.FourManifold

/-! ### 1. Trisection Handle Decompositions and Euler Characteristic Laws -/

section Trisections

/-- The handle decomposition associated to a $(g; k_1, k_2, k_3)$-trisection (Gay and Kirby 2016,
Lemma 13): one $0$-handle, $k_1$ $1$-handles, $g - k_2$ $2$-handles, $k_3$ $3$-handles, and one
$4$-handle. -/
def trisectionHandleDecomposition (g k₁ k₂ k₃ : ℕ) :
    PaperLib.LowDimTopology.Cork.HandleDecomposition where
  c0 := 1
  c1 := k₁
  c2 := g - k₂
  c3 := k₃
  c4 := 1

/-- Euler characteristic $2 + g - k_1 - k_2 - k_3$ of a $(g; k_1, k_2, k_3)$-trisected closed
$4$-manifold. -/
def trisectionEulerChar (g k₁ k₂ k₃ : ℕ) : ℤ :=
  2 + (g : ℤ) - k₁ - k₂ - k₃

/-- Definitional expansion of `trisectionEulerChar`. -/
theorem trisectionEulerChar_def (g k₁ k₂ k₃ : ℕ) :
    trisectionEulerChar g k₁ k₂ k₃ = 2 + (g : ℤ) - k₁ - k₂ - k₃ := by
  rfl

/-- Inclusion-exclusion Euler identity $\sum_{i=1}^3 (1 - k_i) - 3(1 - g) + (2 - 2g) =
2 + g - k_1 - k_2 - k_3$. -/
theorem trisectionEulerChar_inclusion_exclusion (g k₁ k₂ k₃ : ℕ) :
    (1 - (k₁ : ℤ)) + (1 - k₂) + (1 - k₃) - 3 * (1 - (g : ℤ)) + (2 - 2 * (g : ℤ)) =
      trisectionEulerChar g k₁ k₂ k₃ := by
  rw [trisectionEulerChar_def]
  ring

/-- When $k_2 \le g$, the handle Euler characteristic of `trisectionHandleDecomposition g k₁ k₂ k₃`
equals `trisectionEulerChar g k₁ k₂ k₃`. -/
theorem eulerChar_trisectionHandleDecomposition {g k₁ k₂ k₃ : ℕ} (hk₂ : k₂ ≤ g) :
    (trisectionHandleDecomposition g k₁ k₂ k₃).eulerChar = trisectionEulerChar g k₁ k₂ k₃ := by
  simp only [trisectionHandleDecomposition,
    PaperLib.LowDimTopology.Cork.HandleDecomposition.eulerChar_def, trisectionEulerChar_def]
  omega

/-- Connected-sum additivity of trisection Euler characteristics:
$\chi(g_1 + g_2; k_1 + k_1', k_2 + k_2', k_3 + k_3') = \chi_1 + \chi_2 - 2$. -/
theorem trisectionEulerChar_connectedSum (g₁ k₁ k₂ k₃ g₂ k₁' k₂' k₃' : ℕ) :
    trisectionEulerChar (g₁ + g₂) (k₁ + k₁') (k₂ + k₂') (k₃ + k₃') =
      trisectionEulerChar g₁ k₁ k₂ k₃ + trisectionEulerChar g₂ k₁' k₂' k₃' - 2 := by
  simp only [trisectionEulerChar_def]
  push_cast
  ring

/-- Gay–Kirby interior $(3; 1, 1, 1)$-stabilization preserves `trisectionEulerChar`. -/
@[simp]
theorem trisectionEulerChar_stabilize (g k₁ k₂ k₃ : ℕ) :
    trisectionEulerChar (g + 3) (k₁ + 1) (k₂ + 1) (k₃ + 1) = trisectionEulerChar g k₁ k₂ k₃ := by
  simp only [trisectionEulerChar_def]
  push_cast
  ring

/-- The $(0; 0, 0, 0)$-trisection handle decomposition coincides with `sphereFour`. -/
@[simp]
theorem trisectionHandleDecomposition_sphereFour :
    trisectionHandleDecomposition 0 0 0 0 =
      PaperLib.LowDimTopology.Cork.HandleDecomposition.sphereFour := by
  rfl

/-- The $(1; 0, 0, 0)$-trisection handle decomposition coincides with `complexProjectivePlane`. -/
@[simp]
theorem trisectionHandleDecomposition_cp2 :
    trisectionHandleDecomposition 1 0 0 0 =
      PaperLib.LowDimTopology.Cork.HandleDecomposition.complexProjectivePlane := by
  rfl

/-- The $(2; 0, 0, 0)$-trisection handle decomposition coincides with `sphereTwoProd`. -/
@[simp]
theorem trisectionHandleDecomposition_s2xs2 :
    trisectionHandleDecomposition 2 0 0 0 =
      PaperLib.LowDimTopology.Cork.HandleDecomposition.sphereTwoProd := by
  rfl

end Trisections

/-! ### 2. Positive Lefschetz Monodromy Factorizations and Elliptic Surface $E(1)$ -/

section LefschetzFactorizations

universe u

/-- **Positive Lefschetz fibration monodromy factorization** over $S^2$ with regular fiber $F$
and designated positive Dehn-twist family `posTwists`: a word of mapping classes in `posTwists`
(a subset of `dehnTwistGeneratorSet F`) whose ordered product equals $1$ in
$\mathrm{Mod}(F)$. -/
@[ext]
structure PositiveLefschetzFactorization (F : Type u) [TopologicalSpace F]
    (posTwists : Set (Homeomorph.MappingClassGroup F)) where
  /-- Ordered tuple of vanishing-cycle monodromy Dehn twists. -/
  factors : List (Homeomorph.MappingClassGroup F)
  /-- `posTwists` consists of implanted Dehn twists on $F$. -/
  posTwists_subset : posTwists ⊆ Homeomorph.MappingClassGroup.dehnTwistGeneratorSet F
  /-- Every vanishing-cycle monodromy lies in `posTwists`. -/
  mem_posTwists : ∀ f ∈ factors, f ∈ posTwists
  /-- Global monodromy around $\partial D^2$ is trivial in `MappingClassGroup F`. -/
  prod_eq_one : factors.prod = 1

namespace PositiveLefschetzFactorization

variable {F : Type u} [TopologicalSpace F] {posTwists : Set (Homeomorph.MappingClassGroup F)}

/-- Number $m$ of nodal singular fibers in a Lefschetz monodromy factorization. -/
def numSingularFibers (L : PositiveLefschetzFactorization F posTwists) : ℕ :=
  L.factors.length

/-- Definitional expansion of `PositiveLefschetzFactorization.numSingularFibers`. -/
theorem numSingularFibers_def (L : PositiveLefschetzFactorization F posTwists) :
    L.numSingularFibers = L.factors.length := by
  rfl

/-- Every monodromy factor belongs to `dehnTwistGeneratorSet F`. -/
theorem mem_dehnTwistGeneratorSet (L : PositiveLefschetzFactorization F posTwists)
    {f : Homeomorph.MappingClassGroup F} (hf : f ∈ L.factors) :
    f ∈ Homeomorph.MappingClassGroup.dehnTwistGeneratorSet F :=
  L.posTwists_subset (L.mem_posTwists f hf)

/-- The trivial product fibration $F \times S^2 \to S^2$ with zero singular fibers. -/
def trivial (hsub : posTwists ⊆ Homeomorph.MappingClassGroup.dehnTwistGeneratorSet F) :
    PositiveLefschetzFactorization F posTwists where
  factors := []
  posTwists_subset := hsub
  mem_posTwists _ h := nomatch h
  prod_eq_one := rfl

/-- **Gompf symplectic fiber sum** of two Lefschetz monodromy factorizations: concatenates the
vanishing-cycle words and sums the numbers of singular fibers. -/
def fiberSum (L₁ L₂ : PositiveLefschetzFactorization F posTwists) :
    PositiveLefschetzFactorization F posTwists where
  factors := L₁.factors ++ L₂.factors
  posTwists_subset := L₁.posTwists_subset
  mem_posTwists f hf := by
    rcases List.mem_append.mp hf with h1 | h2
    · exact L₁.mem_posTwists f h1
    · exact L₂.mem_posTwists f h2
  prod_eq_one := by
    rw [List.prod_append, L₁.prod_eq_one, L₂.prod_eq_one, mul_one]

/-- Fiber sums add the numbers of nodal singular fibers. -/
theorem numSingularFibers_fiberSum (L₁ L₂ : PositiveLefschetzFactorization F posTwists) :
    (L₁.fiberSum L₂).numSingularFibers = L₁.numSingularFibers + L₂.numSingularFibers :=
  List.length_append

/-- Cyclic shift of a Lefschetz monodromy factorization: if $u \cdot v = 1$ in a group, then
$v \cdot u = 1$. -/
def cyclicShift (u v : List (Homeomorph.MappingClassGroup F))
    (L : PositiveLefschetzFactorization F posTwists) (huv : L.factors = u ++ v) :
    PositiveLefschetzFactorization F posTwists where
  factors := v ++ u
  posTwists_subset := L.posTwists_subset
  mem_posTwists f hf := L.mem_posTwists f (by
    rw [huv, List.mem_append]
    exact (List.mem_append.mp hf).symm)
  prod_eq_one := by
    have hp : u.prod * v.prod = 1 := by
      rw [← List.prod_append, ← huv]
      exact L.prod_eq_one
    rw [List.prod_append]
    exact mul_eq_one_iff_inv_eq.mpr (mul_eq_one_iff_eq_inv.mp hp).symm

end PositiveLefschetzFactorization

/-- Euler characteristic $4 - 4h + m$ of a genus-$h$ Lefschetz fibration over $S^2$ with $m$ nodal
critical fibers. -/
def lefschetzEulerChar (h m : ℕ) : ℤ :=
  4 - 4 * (h : ℤ) + m

/-- Definitional expansion of `lefschetzEulerChar`. -/
theorem lefschetzEulerChar_def (h m : ℕ) :
    lefschetzEulerChar h m = 4 - 4 * (h : ℤ) + m := by
  rfl

/-- Topological decomposition $(2 - m)(2 - 2h) + m(3 - 2h) = 4 - 4h + m$ of a genus-$h$ Lefschetz
fibration into the punctured-sphere bundle and $m$ nodal fibers of Euler characteristic $3 - 2h$. -/
theorem lefschetzEulerChar_decomposition (h m : ℕ) :
    (2 - (m : ℤ)) * (2 - 2 * (h : ℤ)) + (m : ℤ) * (3 - 2 * (h : ℤ)) =
      lefschetzEulerChar h m := by
  rw [lefschetzEulerChar_def]
  ring

/-- Gompf fiber-sum Euler characteristic formula $\chi(X_1 \#_F X_2) = \chi(X_1) + \chi(X_2) -
2\chi(F)$ for genus-$h$ Lefschetz fibrations. -/
theorem lefschetzEulerChar_fiberSum (h m₁ m₂ : ℕ) :
    lefschetzEulerChar h (m₁ + m₂) =
      lefschetzEulerChar h m₁ + lefschetzEulerChar h m₂ - 2 * (2 - 2 * (h : ℤ)) := by
  simp only [lefschetzEulerChar_def]
  push_cast
  ring

/-- The set of **positive (right-handed) Dehn twists** on `Circle × Circle`, defined as the
orientation-preserving $\mathrm{SL}_2(\mathbb{Z})$-conjugacy orbit of `[torusMeridianTwist]`. -/
def positiveTorusTwistSet : Set (Homeomorph.MappingClassGroup (Circle × Circle)) :=
  {x | ∃ g : SL(2, ℤ),
    x = Homeomorph.MappingClassGroup.congr
      (Matrix.SpecialLinearGroup.toGL g).torusHomeomorph
      (Homeomorph.MappingClassGroup.mk Homeomorph.torusMeridianTwist)}

/-- Every positive torus twist belongs to `dehnTwistGeneratorSet (Circle × Circle)`. -/
theorem positiveTorusTwistSet_subset_dehnTwistGeneratorSet :
    positiveTorusTwistSet ⊆
      Homeomorph.MappingClassGroup.dehnTwistGeneratorSet (Circle × Circle) := by
  rintro _ ⟨g, rfl⟩
  rw [← Homeomorph.MappingClassGroup.congr_dehnTwistGeneratorSet
    (Matrix.SpecialLinearGroup.toGL g).torusHomeomorph]
  exact ⟨Homeomorph.MappingClassGroup.mk Homeomorph.torusMeridianTwist,
    Homeomorph.mk_torusMeridianTwist_mem_dehnTwistGeneratorSet, rfl⟩

/-- `[torusMeridianTwist]` ($D_1$) is a positive torus Dehn twist. -/
theorem mk_torusMeridianTwist_mem_positiveTorusTwistSet :
    Homeomorph.MappingClassGroup.mk Homeomorph.torusMeridianTwist ∈ positiveTorusTwistSet := by
  refine ⟨1, ?_⟩
  have h1 :
      (Matrix.SpecialLinearGroup.toGL (1 : SL(2, ℤ))).torusHomeomorph = Homeomorph.refl _ := by
    ext ⟨a, b⟩ <;> simp
  rw [h1, Homeomorph.MappingClassGroup.congr_refl, MulEquiv.refl_apply]

/-- Orientation-preserving quarter-turn homeomorphism $J(a, b) = (b^{-1}, a)$ of `Circle × Circle`,
corresponding to $S = \begin{psmallmatrix} 0 & -1 \\ 1 & 0 \end{psmallmatrix} \in
\mathrm{SL}_2(\mathbb{Z})$. -/
def torusQuarterTurn : Circle × Circle ≃ₜ Circle × Circle :=
  (Matrix.SpecialLinearGroup.toGL ModularGroup.S).torusHomeomorph

@[simp]
theorem torusQuarterTurn_apply (a b : Circle) :
    torusQuarterTurn (a, b) = (b⁻¹, a) := by
  rw [torusQuarterTurn, Matrix.GeneralLinearGroup.torusHomeomorph_apply]
  have h (i j : Fin 2) :
      (Matrix.SpecialLinearGroup.toGL ModularGroup.S : Matrix (Fin 2) (Fin 2) ℤ) i j =
        (ModularGroup.S : Matrix (Fin 2) (Fin 2) ℤ) i j :=
    rfl
  rw [h 0 0, h 0 1, h 1 0, h 1 1]
  have e00 : (ModularGroup.S : Matrix (Fin 2) (Fin 2) ℤ) 0 0 = 0 := by
    simp [ModularGroup.coe_S]
  have e01 : (ModularGroup.S : Matrix (Fin 2) (Fin 2) ℤ) 0 1 = -1 := by
    simp [ModularGroup.coe_S]
  have e10 : (ModularGroup.S : Matrix (Fin 2) (Fin 2) ℤ) 1 0 = 1 := by
    simp [ModularGroup.coe_S]
  have e11 : (ModularGroup.S : Matrix (Fin 2) (Fin 2) ℤ) 1 1 = 0 := by
    simp [ModularGroup.coe_S]
  rw [e00, e01, e10, e11]
  simp

/-- Conjugating `torusMeridianTwist` by `torusQuarterTurn` yields `torusLongitudeTwist⁻¹`
($D_2^{-1}(a, b) = (a, a^{-1} b)$, the positive right-handed longitude Dehn twist). -/
theorem homeoCongr_torusQuarterTurn_torusMeridianTwist :
    Homeomorph.homeoCongr torusQuarterTurn Homeomorph.torusMeridianTwist =
      Homeomorph.torusLongitudeTwist⁻¹ := by
  apply Homeomorph.ext
  rintro ⟨a, b⟩
  have hsymm (x y : Circle) : torusQuarterTurn.symm (x, y) = (y, x⁻¹) :=
    torusQuarterTurn.injective (by simp)
  rw [Homeomorph.homeoCongr_apply_apply, Homeomorph.inv_def, hsymm,
    Homeomorph.torusMeridianTwist_apply, torusQuarterTurn_apply,
    Homeomorph.torusLongitudeTwist_symm_apply, mul_comm]
  simp

/-- `[torusLongitudeTwist⁻¹]` ($D_2^{-1}$) belongs to `positiveTorusTwistSet`. -/
theorem mk_inv_torusLongitudeTwist_mem_positiveTorusTwistSet :
    Homeomorph.MappingClassGroup.mk Homeomorph.torusLongitudeTwist⁻¹ ∈ positiveTorusTwistSet := by
  refine ⟨ModularGroup.S, ?_⟩
  rw [Homeomorph.MappingClassGroup.congr_mk]
  exact congrArg Homeomorph.MappingClassGroup.mk
    homeoCongr_torusQuarterTurn_torusMeridianTwist.symm

/-- **Chirality sharpness**: the left-handed twist `[torusLongitudeTwist]` ($D_2$, matrix
$\begin{psmallmatrix} 1 & 0 \\ 1 & 1 \end{psmallmatrix}$) lies in `dehnTwistGeneratorSet` yet NOT
in `positiveTorusTwistSet`, because $-r^2 = 1$ has no solution in $\mathbb{Z}$. -/
theorem mk_torusLongitudeTwist_notMem_positiveTorusTwistSet :
    Homeomorph.MappingClassGroup.mk Homeomorph.torusLongitudeTwist ∉ positiveTorusTwistSet := by
  rintro ⟨g, hg⟩
  have hconj :
      (Matrix.SpecialLinearGroup.toGL g).torusHomeomorph.homeoCongr
        Homeomorph.torusMeridianTwist =
      (Matrix.SpecialLinearGroup.toGL g).torusHomeomorph *
        Homeomorph.torusMeridianTwist *
        ((Matrix.SpecialLinearGroup.toGL g).torusHomeomorph)⁻¹ := by
    apply Homeomorph.ext
    intro p
    simp [Homeomorph.homeoCongr_apply_apply, Homeomorph.mul_apply, Homeomorph.inv_def]
  have hgl := congrArg Homeomorph.MappingClassGroup.torusGLHom hg
  rw [Homeomorph.MappingClassGroup.congr_mk, Homeomorph.MappingClassGroup.torusGLHom_mk,
    Homeomorph.MappingClassGroup.torusGLHom_mk, hconj,
    map_mul, map_mul, map_inv, Homeomorph.torusMatrixHom_torusHomeomorph,
    Homeomorph.torusLongitudeTwist_eq_torusHomeomorph,
    Homeomorph.torusMeridianTwist_eq_torusHomeomorph,
    Homeomorph.torusMatrixHom_torusHomeomorph,
    Homeomorph.torusMatrixHom_torusHomeomorph] at hgl
  have hgl' :
      Matrix.SpecialLinearGroup.toGL (Homeomorph.torusLongitudeSL * g) =
        Matrix.SpecialLinearGroup.toGL (g * Homeomorph.torusMeridianSL) := by
    rw [map_mul, map_mul, hgl, mul_assoc, inv_mul_cancel, mul_one]
  have hmat := congrArg (fun M : GL (Fin 2) ℤ ↦ (M : Matrix (Fin 2) (Fin 2) ℤ)) hgl'
  rw [Matrix.SpecialLinearGroup.coe_GL_coe_matrix,
    Matrix.SpecialLinearGroup.coe_GL_coe_matrix,
    Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul] at hmat
  have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℤ ↦ M 0 1) hmat
  have h11 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℤ ↦ M 1 1) hmat
  have hdet : (g : Matrix (Fin 2) (Fin 2) ℤ).det = 1 := g.prop
  rw [Matrix.det_fin_two] at hdet
  simp only [Homeomorph.torusLongitudeSL_def, Homeomorph.torusMeridianSL_def,
    Matrix.SpecialLinearGroup.transvection_coe, Matrix.mul_apply, Fin.sum_univ_two,
    Matrix.add_apply, Matrix.one_apply, Matrix.single_apply] at h01 h11
  norm_num at h01 h11
  rw [h01, h11, zero_mul, zero_sub] at hdet
  have hsq : 0 ≤ (g : Matrix (Fin 2) (Fin 2) ℤ) 1 0 *
      (g : Matrix (Fin 2) (Fin 2) ℤ) 1 0 := mul_self_nonneg _
  omega

/-- Exact homeomorphism relation $(D_1 D_2^{-1})^6 = 1$ in `Circle × Circle ≃ₜ Circle × Circle`. -/
theorem torusMeridian_mul_inv_longitude_pow_six :
    (Homeomorph.torusMeridianTwist * Homeomorph.torusLongitudeTwist⁻¹) ^ 6 = 1 := by
  apply Homeomorph.ext
  rintro ⟨a, b⟩
  have hstep (x y : Circle) :
      (Homeomorph.torusMeridianTwist * Homeomorph.torusLongitudeTwist⁻¹) (x, y) = (y, x⁻¹ * y) := by
    simp [Homeomorph.mul_apply, Homeomorph.inv_def, mul_comm]
  change ((Homeomorph.torusMeridianTwist * Homeomorph.torusLongitudeTwist⁻¹)^[6]) (a, b) = (a, b)
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, hstep]
  ext <;> simp [mul_assoc, mul_comm]

/-- Exact modular-group relation $(A B)^6 = 1$ in $\mathrm{SL}_2(\mathbb{Z})$ for
$A = \begin{psmallmatrix} 1 & 1 \\ 0 & 1 \end{psmallmatrix}$ and
$B = \begin{psmallmatrix} 1 & 0 \\ -1 & 1 \end{psmallmatrix}$. -/
theorem torusMeridianSL_mul_inv_longitudeSL_pow_six :
    (Homeomorph.torusMeridianSL * Homeomorph.torusLongitudeSL⁻¹) ^ 6 = 1 := by
  have h := congrArg Homeomorph.torusMatrixHom torusMeridian_mul_inv_longitude_pow_six
  rw [map_pow, map_mul, map_inv, map_one,
    Homeomorph.torusMeridianTwist_eq_torusHomeomorph,
    Homeomorph.torusLongitudeTwist_eq_torusHomeomorph,
    Homeomorph.torusMatrixHom_torusHomeomorph,
    Homeomorph.torusMatrixHom_torusHomeomorph,
    ← map_inv, ← map_mul, ← map_pow] at h
  have hmat := congrArg (fun M : GL (Fin 2) ℤ ↦ (M : Matrix (Fin 2) (Fin 2) ℤ)) h
  rw [Matrix.SpecialLinearGroup.coe_GL_coe_matrix] at hmat
  exact Subtype.ext hmat

/-- **Standard-axiom Lefschetz monodromy witness for the rational elliptic surface
$E(1) = \mathbb{CP}^2 \# 9\overline{\mathbb{CP}}^2$**: $12$ alternating positive torus Dehn twists
$([D_1][D_2^{-1}])^6 = 1$ in `MappingClassGroup (Circle × Circle)`. -/
def ellipticSurfaceE1Factorization :
    PositiveLefschetzFactorization (Circle × Circle) positiveTorusTwistSet where
  factors := (List.replicate 6
    [Homeomorph.MappingClassGroup.mk Homeomorph.torusMeridianTwist,
      Homeomorph.MappingClassGroup.mk Homeomorph.torusLongitudeTwist⁻¹]).flatten
  posTwists_subset := positiveTorusTwistSet_subset_dehnTwistGeneratorSet
  mem_posTwists f hf := by
    rw [List.mem_flatten] at hf
    obtain ⟨l, hl, hfl⟩ := hf
    rw [List.mem_replicate] at hl
    rw [hl.2, List.mem_cons, List.mem_singleton] at hfl
    rcases hfl with rfl | rfl
    · exact mk_torusMeridianTwist_mem_positiveTorusTwistSet
    · exact mk_inv_torusLongitudeTwist_mem_positiveTorusTwistSet
  prod_eq_one := by
    have hpair :
        [Homeomorph.MappingClassGroup.mk Homeomorph.torusMeridianTwist,
          Homeomorph.MappingClassGroup.mk Homeomorph.torusLongitudeTwist⁻¹].prod =
        Homeomorph.MappingClassGroup.mk
          (Homeomorph.torusMeridianTwist * Homeomorph.torusLongitudeTwist⁻¹) := by
      simp [map_mul]
    rw [List.prod_flatten, List.map_replicate, hpair, List.prod_replicate, ← map_pow,
      torusMeridian_mul_inv_longitude_pow_six, map_one]

/-- The $E(1)$ Lefschetz monodromy factorization has exactly $12$ nodal singular fibers. -/
theorem numSingularFibers_ellipticSurfaceE1Factorization :
    ellipticSurfaceE1Factorization.numSingularFibers = 12 := by
  decide

/-- Gompf fiber sum of $n$ copies of $E(1)$ yields the elliptic surface $E(n)$ Lefschetz
monodromy factorization with $12n$ positive torus Dehn twists and Euler characteristic $12n$. -/
def ellipticSurfaceEnFactorization :
    ℕ → PositiveLefschetzFactorization (Circle × Circle) positiveTorusTwistSet
  | 0 => PositiveLefschetzFactorization.trivial positiveTorusTwistSet_subset_dehnTwistGeneratorSet
  | n + 1 => (ellipticSurfaceEnFactorization n).fiberSum ellipticSurfaceE1Factorization

/-- The $n$-fold fiber-sum elliptic surface $E(n)$ has $12n$ nodal singular fibers. -/
theorem numSingularFibers_ellipticSurfaceEnFactorization (n : ℕ) :
    (ellipticSurfaceEnFactorization n).numSingularFibers = 12 * n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [ellipticSurfaceEnFactorization,
      PositiveLefschetzFactorization.numSingularFibers_fiberSum, ih,
      numSingularFibers_ellipticSurfaceE1Factorization]
    omega

/-- Euler characteristic $\chi(E(n)) = 12n$ for the elliptic surface fibration $E(n) \to S^2$. -/
theorem lefschetzEulerChar_ellipticSurfaceEn (n : ℕ) :
    lefschetzEulerChar 1 (ellipticSurfaceEnFactorization n).numSingularFibers = 12 * (n : ℤ) := by
  rw [numSingularFibers_ellipticSurfaceEnFactorization, lefschetzEulerChar_def]
  push_cast
  ring

end LefschetzFactorizations

/-! ### 3. Gompf–Eliashberg Stein Legendrian $2$-Handlebodies -/

section SteinLegendrianHandlebodies

/-- **Gompf's canonical Stein $2$-handle framing** $f(G) = \mathrm{tb}(G) - 1$ associated to an
$n \times n$ toroidal grid diagram `G`. -/
def gompfSteinFraming {n : ℕ} (G : TauCeti.GridDiagram n) : ℤ :=
  G.thurstonBennequin - 1

/-- Definitional expansion of `gompfSteinFraming`. -/
theorem gompfSteinFraming_def {n : ℕ} (G : TauCeti.GridDiagram n) :
    gompfSteinFraming G = G.thurstonBennequin - 1 := by
  rfl

/-- Integral intersection bilinear form $(\mathrm{tb}(G) - 1) \langle 1 \rangle$ on
$H_2(W(G); \mathbb{Z}) \cong \mathbb{Z}$ for the single-$2$-handle Stein trace along `G`. -/
def steinKnotIntersectionForm {n : ℕ} (G : TauCeti.GridDiagram n) : LinearMap.BilinForm ℤ ℤ :=
  gompfSteinFraming G • LinearMap.mul ℤ ℤ

/-- Explicit evaluation of `steinKnotIntersectionForm`. -/
@[simp]
theorem steinKnotIntersectionForm_apply {n : ℕ} (G : TauCeti.GridDiagram n) (x y : ℤ) :
    steinKnotIntersectionForm G x y = gompfSteinFraming G * x * y := by
  simp only [steinKnotIntersectionForm, LinearMap.smul_apply, smul_eq_mul, LinearMap.mul_apply']
  ring

/-- Gompf's first Chern class functional
$\langle c_1(J), -\rangle \colon \mathbb{Z} \toₗ[\mathbb{Z}] \mathbb{Z}$, evaluating to
$\mathrm{rot}(G)$ on the capped surface generator $1 \in \mathbb{Z}$. -/
def gompfChernEval {n : ℕ} (G : TauCeti.GridDiagram n) : ℤ →ₗ[ℤ] ℤ :=
  G.rotationNumber • LinearMap.id

/-- Explicit evaluation of `gompfChernEval`. -/
@[simp, grind =]
theorem gompfChernEval_apply {n : ℕ} (G : TauCeti.GridDiagram n) (x : ℤ) :
    gompfChernEval G x = G.rotationNumber * x := by
  simp [gompfChernEval]

/-- Evaluation of `gompfChernEval` on the generator $1 \in \mathbb{Z}$. -/
theorem gompfChernEval_one {n : ℕ} (G : TauCeti.GridDiagram n) :
    gompfChernEval G 1 = G.rotationNumber := by
  simp

/-- On every knot grid `hG : G.IsKnot`, $(\mathrm{tb}(G) - 1) - \mathrm{rot}(G)$ is even (since
$\mathrm{tb}(G) - \mathrm{rot}(G)$ is odd by Ozsváth–Szabó–Thurston). -/
theorem even_gompfSteinFraming_sub_rotationNumber {n : ℕ} {G : TauCeti.GridDiagram n}
    (hG : G.IsKnot) :
    Even (gompfSteinFraming G - G.rotationNumber) := by
  have h2 := hG.toOddComponentGridDiagram.two_mul_alexanderℤ G.X
  change 2 * hG.toOddComponentGridDiagram.alexanderℤ G.X = G.alexanderTwoℤ G.X at h2
  have host := G.alexanderTwoℤ_X_eq_thurstonBennequin_sub_rotationNumber
  exact ⟨hG.toOddComponentGridDiagram.alexanderℤ G.X - 1, by
    rw [gompfSteinFraming_def]
    omega⟩

/-- **Characteristic parity of Gompf's Chern class** ($c_1(J) \equiv w_2(W) \pmod 2$, Gompf 1998,
Proposition 2.3): for every knot grid `hG : G.IsKnot` and every $x \in \mathbb{Z}$,
$Q_{W(G)}(x, x) - \langle c_1(J), x\rangle$ is even. -/
theorem even_steinKnotIntersectionForm_sub_gompfChernEval {n : ℕ} {G : TauCeti.GridDiagram n}
    (hG : G.IsKnot) (x : ℤ) :
    Even (steinKnotIntersectionForm G x x - gompfChernEval G x) := by
  obtain ⟨a, ha⟩ := even_gompfSteinFraming_sub_rotationNumber hG
  rw [steinKnotIntersectionForm_apply, gompfChernEval_apply]
  rcases Int.even_or_odd x with ⟨q, rfl⟩ | ⟨q, rfl⟩
  · exact ⟨2 * gompfSteinFraming G * q ^ 2 - G.rotationNumber * q, by ring⟩
  · refine ⟨a + 2 * gompfSteinFraming G * (q ^ 2 + q) - G.rotationNumber * q, ?_⟩
    linear_combination (1 : ℤ) * ha

/-- Multi-component **Stein Legendrian link diagram** of $m$ Legendrian knot components with
symmetric off-diagonal linking matrix `linking`. -/
structure SteinLegendrianLinkDiagram (m : ℕ) where
  /-- Grid sizes of the $m$ Legendrian knot components. -/
  gridSize : Fin m → ℕ
  /-- Toroidal grid diagram for each Legendrian knot component. -/
  grid : ∀ i : Fin m, TauCeti.GridDiagram (gridSize i)
  /-- Each component is a single knot. -/
  isKnot : ∀ i : Fin m, (grid i).IsKnot
  /-- Symmetric off-diagonal linking numbers $\mathrm{lk}(L_i, L_j)$ ($i \neq j$). -/
  linking : Matrix (Fin m) (Fin m) ℤ
  /-- Symmetry $\mathrm{lk}(L_i, L_j) = \mathrm{lk}(L_j, L_i)$. -/
  linking_symm : linking.IsSymm
  /-- Diagonal entries of `linking` vanish (framings are supplied by `gompfSteinFraming`). -/
  linking_diag : ∀ i : Fin m, linking i i = 0

namespace SteinLegendrianLinkDiagram

variable {m : ℕ} (D : SteinLegendrianLinkDiagram m)

/-- Framing-and-linking intersection matrix of a `SteinLegendrianLinkDiagram`, equal to
$\mathrm{tb}(L_i) - 1$ on the diagonal and $\mathrm{lk}(L_i, L_j)$ off the diagonal. -/
def intersectionMatrix : Matrix (Fin m) (Fin m) ℤ :=
  Matrix.diagonal (fun i ↦ gompfSteinFraming (D.grid i)) + D.linking

/-- First Chern class evaluation $\sum_{i=1}^m \mathrm{rot}(L_i) x_i$ on `Fin m → ℤ`. -/
def chernEval : (Fin m → ℤ) →ₗ[ℤ] ℤ where
  toFun x := ∑ i : Fin m, (D.grid i).rotationNumber * x i
  map_add' x y := by
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' r x := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Evaluation of `chernEval` on the $i$-th standard basis generator. -/
@[simp]
theorem chernEval_single (i : Fin m) :
    D.chernEval (Pi.single i 1) = (D.grid i).rotationNumber := by
  let v : Fin m → ℤ := Pi.single i 1
  change ∑ j : Fin m, (D.grid j).rotationNumber * v j = (D.grid i).rotationNumber
  rw [Finset.sum_eq_single i
    (fun j _ hji ↦ by dsimp [v]; rw [Pi.single_eq_of_ne hji, mul_zero])
    (fun hi ↦ absurd (Finset.mem_univ i) hi)]
  dsimp [v]
  rw [Pi.single_eq_same, mul_one]

/-- Multi-component characteristic parity: for every homology vector `x : Fin m → ℤ`,
$\sum_{i, j} Q_{ij} x_i x_j - \langle c_1(J), x\rangle$ is even. -/
theorem even_quadForm_sub_chernEval (x : Fin m → ℤ) :
    Even ((∑ i : Fin m, ∑ j : Fin m, D.intersectionMatrix i j * x i * x j) - D.chernEval x) := by
  have hdiag :
      (∑ i : Fin m, ∑ j : Fin m, Matrix.diagonal (fun k ↦ gompfSteinFraming (D.grid k)) i j *
          x i * x j) - D.chernEval x =
        ∑ i : Fin m,
          (steinKnotIntersectionForm (D.grid i) (x i) (x i) - gompfChernEval (D.grid i) (x i)) := by
    simp only [chernEval, LinearMap.coe_mk, AddHom.coe_mk, ← Finset.sum_sub_distrib,
      steinKnotIntersectionForm_apply, gompfChernEval_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_eq_single i
      (fun j _ hji ↦ by rw [Matrix.diagonal_apply_ne _ hji.symm, zero_mul, zero_mul])
      (fun hi ↦ absurd (Finset.mem_univ i) hi), Matrix.diagonal_apply_eq]
  have hoff : Even (∑ i : Fin m, ∑ j : Fin m, D.linking i j * x i * x j) := by
    rw [← Fintype.sum_prod_type']
    have hpart := (Finset.sum_filter_add_sum_filter_not
      (s := (Finset.univ : Finset (Fin m × Fin m)))
      (fun p ↦ p.1 < p.2) (fun p ↦ D.linking p.1 p.2 * x p.1 * x p.2)).symm
    have hnot :
        ∑ p ∈ Finset.univ.filter (fun p : Fin m × Fin m ↦ ¬ p.1 < p.2),
            D.linking p.1 p.2 * x p.1 * x p.2 =
          ∑ p ∈ Finset.univ.filter (fun p : Fin m × Fin m ↦ p.1 < p.2),
            D.linking p.1 p.2 * x p.1 * x p.2 := by
      have hsplit := (Finset.sum_filter_add_sum_filter_not
        (s := Finset.univ.filter (fun p : Fin m × Fin m ↦ ¬ p.1 < p.2))
        (fun p ↦ p.1 = p.2) (fun p ↦ D.linking p.1 p.2 * x p.1 * x p.2)).symm
      have heq0 :
          ∑ p ∈ (Finset.univ.filter (fun p : Fin m × Fin m ↦ ¬ p.1 < p.2)).filter
              (fun p ↦ p.1 = p.2), D.linking p.1 p.2 * x p.1 * x p.2 = 0 := by
        refine Finset.sum_eq_zero fun p hp ↦ ?_
        have hp2 := (Finset.mem_filter.mp hp).2
        rw [hp2, D.linking_diag, zero_mul, zero_mul]
      rw [hsplit, heq0, zero_add]
      refine Finset.sum_bij (fun p _ ↦ p.swap) (fun p hp ↦ ?_)
        (fun _ _ _ _ h ↦ Prod.swap_injective h)
        (fun q hq ↦ ⟨q.swap, ?_, Prod.swap_swap q⟩)
        (fun p _ ↦ ?_)
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
        exact lt_of_le_of_ne (not_lt.mp hp.1) (Ne.symm hp.2)
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.fst_swap,
          Prod.snd_swap] at hq ⊢
        exact ⟨not_lt_of_gt hq, ne_of_gt hq⟩
      · simp only [Prod.fst_swap, Prod.snd_swap]
        rw [D.linking_symm.apply]
        ring
    rw [hpart, hnot]
    exact ⟨_, rfl⟩
  have hsum :
      (∑ i : Fin m, ∑ j : Fin m, D.intersectionMatrix i j * x i * x j) - D.chernEval x =
        ((∑ i : Fin m, ∑ j : Fin m, Matrix.diagonal (fun k ↦ gompfSteinFraming (D.grid k)) i j *
            x i * x j) - D.chernEval x) +
          ∑ i : Fin m, ∑ j : Fin m, D.linking i j * x i * x j := by
    simp only [intersectionMatrix, Matrix.add_apply, add_mul, Finset.sum_add_distrib]
    ring
  rw [hsum, hdiag]
  exact Even.add
    (Finset.even_sum _ fun i _ ↦
      even_steinKnotIntersectionForm_sub_gompfChernEval (D.isKnot i) (x i))
    hoff

end SteinLegendrianLinkDiagram

end SteinLegendrianHandlebodies

/-! ### 4. Unified Euler/Chern Theorem and Concrete Non-Degenerate Witnesses -/

section UnifiedTheoremsAndWitnesses

/-- **Exact Euler Characteristic Formulas for Trisections and Lefschetz Fibrations, and Gompf
Stein Chern Evaluation**:
1. Every $(g; k_1, k_2, k_3)$-trisection with $k_2 \le g$ has handle Euler characteristic
   $2 + g - k_1 - k_2 - k_3$ (so $b_2 \le g$ when $k_1 = k_2 = k_3 = 0$ and $\chi = 2 + b_2$).
2. Every genus-$h$ Lefschetz fibration over $S^2$ with $m$ nodal fibers has decomposed Euler
   characteristic $(2 - m)(2 - 2h) + m(3 - 2h) = 4 - 4h + m$.
3. Every Legendrian knot grid `hG : G.IsKnot` attached with Gompf Stein framing
   $\mathrm{tb}(G) - 1$ evaluates $\langle c_1(J), [\Sigma_K]\rangle = \mathrm{rot}(G)$ with
   characteristic parity $Q_W(x, x) \equiv \langle c_1(J), x\rangle \pmod 2$. -/
theorem trisection_and_lefschetz_euler :
    (∀ {g k₁ k₂ k₃ : ℕ}, k₂ ≤ g →
      (trisectionHandleDecomposition g k₁ k₂ k₃).eulerChar = 2 + (g : ℤ) - k₁ - k₂ - k₃) ∧
      (∀ {g b₂ : ℕ}, (trisectionHandleDecomposition g 0 0 0).eulerChar = 2 + (b₂ : ℤ) → b₂ ≤ g) ∧
      (∀ h m : ℕ,
        (2 - (m : ℤ)) * (2 - 2 * (h : ℤ)) + (m : ℤ) * (3 - 2 * (h : ℤ)) =
          lefschetzEulerChar h m) ∧
      (∀ {n : ℕ} {G : TauCeti.GridDiagram n}, G.IsKnot →
        gompfChernEval G 1 = G.rotationNumber ∧
          ∀ x : ℤ, Even (steinKnotIntersectionForm G x x - gompfChernEval G x)) := by
  refine ⟨fun hk₂ ↦ eulerChar_trisectionHandleDecomposition hk₂, ?_,
    lefschetzEulerChar_decomposition, fun hG ↦
      ⟨gompfChernEval_one _, even_steinKnotIntersectionForm_sub_gompfChernEval hG⟩⟩
  intro g b₂ heq
  rw [eulerChar_trisectionHandleDecomposition (Nat.zero_le g), trisectionEulerChar_def] at heq
  omega

/-- **Concrete Witness ($S^4$, $\mathbb{CP}^2$, $S^2 \times S^2$, $S^1 \times S^3$, $E(1)$, and
Stein Legendrian Knots)**:
verifies minimal trisections $(0; 0, 0, 0)$ ($\chi = 2$), $(1; 0, 0, 0)$ ($\chi = 3$),
$(2; 0, 0, 0)$ ($\chi = 4$), and $(1; 1, 1, 1)$ ($\chi = 0$), the length-$12$ positive torus
Dehn-twist factorization $(D_1 D_2^{-1})^6 = 1$ for $E(1)$ with $\chi(E(1)) = 12$ and chirality
sharpness `mk torusLongitudeTwist ∉ positiveTorusTwistSet`, and Gompf Stein framings $-2$ on
`unknot 0` ($D^*S^2$) and $0$ on `torusLink 1 2` (right-handed trefoil). -/
private theorem trisection_cp2_and_e1_lefschetz_witness :
    (trisectionHandleDecomposition 0 0 0 0).eulerChar = 2 ∧
      (trisectionHandleDecomposition 1 0 0 0).eulerChar = 3 ∧
      (trisectionHandleDecomposition 2 0 0 0).eulerChar = 4 ∧
      (trisectionHandleDecomposition 1 1 1 1).eulerChar = 0 ∧
      ellipticSurfaceE1Factorization.numSingularFibers = 12 ∧
      lefschetzEulerChar 1 ellipticSurfaceE1Factorization.numSingularFibers = 12 ∧
      (Homeomorph.torusMeridianSL * Homeomorph.torusLongitudeSL⁻¹) ^ 6 = 1 ∧
      (Homeomorph.torusMeridianTwist * Homeomorph.torusLongitudeTwist⁻¹) ^ 6 = 1 ∧
      Homeomorph.MappingClassGroup.mk Homeomorph.torusLongitudeTwist ∉ positiveTorusTwistSet ∧
      gompfSteinFraming (TauCeti.GridDiagram.unknot 0) = -2 ∧
      gompfSteinFraming (TauCeti.GridDiagram.torusLink 1 2) = 0 :=
  ⟨rfl, rfl, rfl, rfl,
    numSingularFibers_ellipticSurfaceE1Factorization,
    by rw [numSingularFibers_ellipticSurfaceE1Factorization, lefschetzEulerChar_def]; norm_num,
    torusMeridianSL_mul_inv_longitudeSL_pow_six,
    torusMeridian_mul_inv_longitude_pow_six,
    mk_torusLongitudeTwist_notMem_positiveTorusTwistSet,
    by simp [gompfSteinFraming],
    by simp [gompfSteinFraming]⟩

end UnifiedTheoremsAndWitnesses

end PaperLib.LowDimTopology.FourManifold

