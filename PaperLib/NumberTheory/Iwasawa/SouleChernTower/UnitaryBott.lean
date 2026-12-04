/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.ContinuousMap
public import Mathlib.Analysis.CStarAlgebra.Unitization
public import Mathlib.Topology.Homotopy.HomotopyGroup
public import Mathlib.Topology.Instances.Matrix
public import PaperLib.Analysis.OperatorAlgebraClassification.BottPeriodicity
public import PaperLib.Analysis.OperatorAlgebraClassification.KTheorySuspension
public import PaperLib.Analysis.OperatorAlgebraClassification.MatrixK0
public import PaperLib.Analysis.OperatorAlgebraClassification.ReducedKTheory
public import PaperLib.Analysis.OperatorAlgebraClassification.UnitaryK1
public import TauCeti.Topology.Grassmannian.ForgetLast
public import TauCeti.Topology.Grassmannian.Orthonormal
public import TauCeti.Topology.Grassmannian.StiefelFibration.Unitary
public import TauCeti.Topology.Homotopy.HomotopyGroup.ConnectedMap.Basic

import Mathlib.Analysis.Complex.Polynomial.Basic
import TauCeti.AlgebraicTopology.Sphere.HomotopyGroup
import TauCeti.Analysis.CStarAlgebra.CStarMatrix
import TauCeti.Topology.Algebra.GroupAction.OrbitTrivialization
import TauCeti.Topology.Homotopy.Cube.Basic
import TauCeti.Topology.Homotopy.HomotopyGroup.Basic
import TauCeti.Topology.Homotopy.HomotopyGroup.Homeomorph
import TauCeti.Topology.Homotopy.HomotopyGroup.TransAt
import TauCeti.Topology.Homotopy.SerreFibration.Connected

/-!
# Unconditional Topological Complex Bott Periodicity on Finite Unitary Groups `U(n)`

Derives topological complex Bott periodicity on the finite unitary groups `U(n)` unconditionally
(under standard Lean axioms `[propext, Classical.choice, Quot.sound]`, with zero GEM substitution)
from the operator-algebraic Bott periodicity and suspension isomorphisms in
`PaperLib.Analysis.OperatorAlgebraClassification` together with the complex Stiefel Serre
fibrations in `TauCeti.Topology.Grassmannian`:

## Main definitions

* `UnitaryBott.iterSusp`, `UnitaryBott.CubeZeroCStar`:
  iterated suspension $C^*$-algebras $S^k \mathbb{C}$ and boundary-vanishing cube algebras
  $C_0((0,1)^k, \mathbb{C})$.
* `UnitaryBott.unitaryPiToNonUnitalK1`:
  canonical stabilization homomorphism $\pi_{d+1}(U(n), 1) \to K_1(C_0((0,1)^{d+1}, \mathbb{C}))$.
* `UnitaryBott.unitaryPadOne`, `UnitaryBott.reindexUnitaryHomeomorph`:
  upper-left identity padding $U(m) \hookrightarrow U(N)$ and index-reindexing homeomorphisms.

## Main results

* `UnitaryBott.subsingleton_homotopyGroup_complexStiefel`,
  `UnitaryBott.isNConnected_unitary_fromBlocksOne`:
  complex Stiefel connectivity and unitary stability $U(m) \hookrightarrow U(r + m)$ is
  $(2m)$-connected.
* `UnitaryBott.unitaryPiEquivNonUnitalK1`:
  stable comparison $\pi_{d+1}(U(n), 1) \simeq_+ K_1(C_0((0,1)^{d+1}, \mathbb{C}))$ for
  $d + 1 < 2 n$.
* `UnitaryBott.subsingleton_homotopyGroup_even_unitaryGroup`,
  `UnitaryBott.homotopyGroupOddUnitaryEquivInt`:
  unconditional Bott periodicity on $U(n)$ in the sharp stable range $m < n$:
  $\pi_{2m}(U(n)) = 0$ and $\pi_{2m+1}(U(n)) \simeq \mathbb{Z}$.

## References

* R. Bott, *The stable homotopy of the classical groups*, Ann. of Math. (2) **70** (1959), 313–337,
  doi:10.2307/1970106.
* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, ISBN 978-0-521-79540-1, §4.2.
* M. Rørdam, F. Larsen, and N. J. Laustsen, *An Introduction to $K$-Theory for $C^*$-Algebras*,
  London Math. Soc. Student Texts **49**, Cambridge University Press, 2000, ISBN 978-0-521-78944-8.
-/

public noncomputable section

open CategoryTheory Matrix Metric Set Topology TauCeti
open CStarAlgebra StarProjection
open TauCeti.finiteOrthonormalFrame
open scoped ComplexOrder CStarAlgebra Topology Topology.Homotopy unitInterval

namespace PaperLib.NumberTheory.Iwasawa.SouleChernTower.UnitaryBott

/-! ### 1. Iterated Suspension $C^*$-Algebras and $C^*$-Algebraic Bott Periodicity -/

section CStarIteratedSusp

/-- Bundled $k$-fold suspension $C^*$-algebra $(S^k \mathbb{C}, \text{NonUnitalCStarAlgebra})$
(`\label{def:sct-ub-itersusp}`). -/
@[expose] def iterSuspBundle : ℕ → Σ A : Type, NonUnitalCStarAlgebra A
  | 0 => ⟨ℂ, inferInstance⟩
  | k + 1 =>
    let ⟨A, hA⟩ := iterSuspBundle k
    ⟨@SuspCStar A hA, inferInstance⟩

/-- The $k$-fold suspension $C^*$-algebra $S^k \mathbb{C}$ (`\label{def:sct-ub-itersusp}`). -/
abbrev iterSusp (k : ℕ) : Type := (iterSuspBundle k).1

/-- Canonical `NonUnitalCStarAlgebra` structure on `iterSusp k`
(`\label{def:sct-ub-itersusp}`). -/
instance instNonUnitalCStarAlgebraIterSusp (k : ℕ) :
    NonUnitalCStarAlgebra (iterSusp k) :=
  (iterSuspBundle k).2

/-- `NonUnitalK0 ℂ ≃+ ℤ` (`\label{thm:sct-ub-cstar-bott}`). -/
def nonUnitalK0ComplexEquivInt : NonUnitalK0 ℂ ≃+ ℤ :=
  (NonUnitalK0.unitalEquiv ℂ).symm.trans
    (orderedK0EquivIntOfEquivNat projectionMonoidComplexEquivNat)

/-- `NonUnitalK1 ℂ = 0` (`\label{thm:sct-ub-cstar-bott}`). -/
theorem subsingleton_nonUnitalK1_complex : Subsingleton (NonUnitalK1 ℂ) := by
  have h0 : ∀ x : NonUnitalK1 ℂ, x = 0 := fun x ↦
    (NonUnitalK1.unitalEquiv ℂ).injective
      ((NonUnitalK1.k1Group_complex_eq_zero _).trans (map_zero _).symm)
  exact ⟨fun a b ↦ (h0 a).trans (h0 b).symm⟩

/-- Two-step Bott periodicity `NonUnitalK1 (iterSusp (k + 2)) ≃+ NonUnitalK1 (iterSusp k)`
(`\label{thm:sct-ub-cstar-bott}`). -/
def nonUnitalK1IterSuspAddTwo (k : ℕ) :
    NonUnitalK1 (iterSusp (k + 2)) ≃+ NonUnitalK1 (iterSusp k) :=
  (bottEquiv (iterSusp (k + 1))).trans (NonUnitalK1.suspEquiv (iterSusp k)).symm

/-- Even iterated suspensions have trivial $K_1$: `Subsingleton (NonUnitalK1 (iterSusp (2 * m)))`
(`\label{thm:sct-ub-cstar-bott}`). -/
theorem subsingleton_nonUnitalK1_iterSusp_even (m : ℕ) :
    Subsingleton (NonUnitalK1 (iterSusp (2 * m))) := by
  induction m with
  | zero => exact subsingleton_nonUnitalK1_complex
  | succ m ih =>
    exact (nonUnitalK1IterSuspAddTwo (2 * m)).toEquiv.subsingleton

/-- Odd iterated suspensions have $K_1(S^{2m+1} \mathbb{C}) \simeq_+ \mathbb{Z}$
(`\label{thm:sct-ub-cstar-bott}`). -/
def nonUnitalK1IterSuspOddEquivInt : ∀ m : ℕ, NonUnitalK1 (iterSusp (2 * m + 1)) ≃+ ℤ
  | 0 => (bottEquiv ℂ).trans nonUnitalK0ComplexEquivInt
  | m + 1 => (nonUnitalK1IterSuspAddTwo (2 * m + 1)).trans (nonUnitalK1IterSuspOddEquivInt m)

end CStarIteratedSusp

/-! ### 2. Boundary-Vanishing Cube $C^*$-Algebras and Identification with `iterSusp` -/

section CubeZeroAlgebra

/-- The closed non-unital $*$-subalgebra of $C(I^k, \mathbb{C})$ vanishing on $\partial I^k$
(`\label{def:sct-ub-cubezero}`). -/
@[expose] def cubeZeroSubalgebra (k : ℕ) : NonUnitalStarSubalgebra ℂ C(I^(Fin k), ℂ) where
  carrier := {f | ∀ y ∈ Cube.boundary (Fin k), f y = 0}
  add_mem' {f g} hf hg y hy := by change f y + g y = 0; rw [hf y hy, hg y hy, add_zero]
  zero_mem' _ _ := rfl
  mul_mem' {f g} hf _ y hy := by change f y * g y = 0; rw [hf y hy, zero_mul]
  smul_mem' c {f} hf y hy := by change c • f y = 0; rw [hf y hy, smul_zero]
  star_mem' {f} hf y hy := by change star (f y) = 0; rw [hf y hy, star_zero]

/-- Membership characterization for `cubeZeroSubalgebra k` (`\label{def:sct-ub-cubezero}`). -/
@[simp] theorem mem_cubeZeroSubalgebra {k : ℕ} {f : C(I^(Fin k), ℂ)} :
    f ∈ cubeZeroSubalgebra k ↔ ∀ y ∈ Cube.boundary (Fin k), f y = 0 := Iff.rfl

private lemma continuous_eval_cube {k : ℕ} (y : I^(Fin k)) :
    Continuous (fun f : C(I^(Fin k), ℂ) ↦ f y) :=
  LipschitzWith.continuous (K := 1) fun f g ↦ by
    simpa [edist_dist] using
      ENNReal.ofReal_le_ofReal (ContinuousMap.dist_apply_le_dist (f := f) (g := g) y)

/-- `cubeZeroSubalgebra k` is closed in $C(I^k, \mathbb{C})$ (`\label{def:sct-ub-cubezero}`). -/
instance isClosed_cubeZeroSubalgebra (k : ℕ) :
    IsClosed (cubeZeroSubalgebra k : Set C(I^(Fin k), ℂ)) := by
  have h : (cubeZeroSubalgebra k : Set C(I^(Fin k), ℂ)) =
      ⋂ y ∈ Cube.boundary (Fin k), {f : C(I^(Fin k), ℂ) | f y = 0} := by
    ext f; simp only [SetLike.mem_coe, mem_cubeZeroSubalgebra, Set.mem_iInter, Set.mem_ofPred_eq]
  rw [h]
  exact isClosed_biInter fun y _ ↦ isClosed_eq (continuous_eval_cube y) continuous_const

/-- The $C^*$-algebra $C_0((0,1)^k, \mathbb{C})$ of continuous maps on $I^k$ vanishing on
$\partial I^k$ (`\label{def:sct-ub-cubezero}`). -/
@[expose] def CubeZeroCStar (k : ℕ) : Type := cubeZeroSubalgebra k

/-- Direct `NonUnitalCStarAlgebra` instance on `CubeZeroCStar k` avoiding commutative-subalgebra
search loops (`\label{def:sct-ub-cubezero}`). -/
instance instNonUnitalCStarAlgebraCubeZeroCStar (k : ℕ) :
    NonUnitalCStarAlgebra (CubeZeroCStar k) :=
  @NonUnitalStarSubalgebra.nonUnitalCStarAlgebra _ C(I^(Fin k), ℂ) _ _ _ _ _
    (cubeZeroSubalgebra k) (isClosed_cubeZeroSubalgebra k)

private def CubeZeroCStar.toCMap {k : ℕ} (f : CubeZeroCStar k) : C(I^(Fin k), ℂ) := f.1

private def CubeZeroCStar.mk {k : ℕ} (f : C(I^(Fin k), ℂ))
    (hf : ∀ y ∈ Cube.boundary (Fin k), f y = 0) : CubeZeroCStar k := ⟨f, hf⟩

private lemma CubeZeroCStar.boundary {k : ℕ} (f : CubeZeroCStar k) {y : I^(Fin k)}
    (hy : y ∈ Cube.boundary (Fin k)) : f.toCMap y = 0 := f.2 y hy

private lemma CubeZeroCStar.ext {k : ℕ} {f g : CubeZeroCStar k}
    (h : ∀ y, f.toCMap y = g.toCMap y) : f = g :=
  Subtype.ext (ContinuousMap.ext h)

@[simp] private lemma CubeZeroCStar.toCMap_mk {k : ℕ} (f : C(I^(Fin k), ℂ))
    (hf : ∀ y ∈ Cube.boundary (Fin k), f y = 0) : (CubeZeroCStar.mk f hf).toCMap = f := rfl

@[simp] private lemma CubeZeroCStar.toCMap_zero {k : ℕ} :
    (0 : CubeZeroCStar k).toCMap = 0 := rfl

@[simp] private lemma CubeZeroCStar.toCMap_add {k : ℕ} (f g : CubeZeroCStar k) :
    (f + g).toCMap = f.toCMap + g.toCMap := rfl

@[simp] private lemma CubeZeroCStar.toCMap_mul {k : ℕ} (f g : CubeZeroCStar k) :
    (f * g).toCMap = f.toCMap * g.toCMap := rfl

@[simp] private lemma CubeZeroCStar.toCMap_smul {k : ℕ} (c : ℂ) (f : CubeZeroCStar k) :
    (c • f).toCMap = c • f.toCMap := rfl

@[simp] private lemma CubeZeroCStar.toCMap_star {k : ℕ} (f : CubeZeroCStar k) :
    (star f).toCMap = star f.toCMap := rfl

private lemma CubeZeroCStar.isometry_toCMap {k : ℕ} :
    Isometry (CubeZeroCStar.toCMap (k := k)) := fun _ _ ↦ rfl

private lemma CubeZeroCStar.continuous_toCMap {k : ℕ} :
    Continuous (CubeZeroCStar.toCMap (k := k)) :=
  CubeZeroCStar.isometry_toCMap.continuous

private lemma CubeZeroCStar.continuous_mk {X : Type*} [TopologicalSpace X] {k : ℕ}
    {g : X → CubeZeroCStar k} (hg : Continuous fun x ↦ (g x).toCMap) : Continuous g :=
  continuous_iff_continuousAt.mpr fun _ ↦
    Metric.tendsto_nhds.mpr fun ε hε ↦ Metric.tendsto_nhds.mp hg.continuousAt ε hε

private lemma continuous_curry_cube {X Y : Type*} [MetricSpace X] [CompactSpace X]
    [MetricSpace Y] [CompactSpace Y] {f : C(X × Y, ℂ)} :
    Continuous (fun x : X ↦ (⟨fun y : Y ↦ f (x, y),
      f.continuous.comp (continuous_const.prodMk continuous_id)⟩ : C(Y, ℂ))) := by
  rw [Metric.continuous_iff]
  intro x ε hε
  have huc : UniformContinuous f := CompactSpace.uniformContinuous_of_continuous f.continuous
  obtain ⟨δ, hδ, hdist⟩ := Metric.uniformContinuous_iff.mp huc (ε / 2) (half_pos hε)
  refine ⟨δ, hδ, fun x' hx' ↦ ?_⟩
  have hle : dist (⟨fun y ↦ f (x', y),
        f.continuous.comp (continuous_const.prodMk continuous_id)⟩ : C(Y, ℂ))
      ⟨fun y ↦ f (x, y),
        f.continuous.comp (continuous_const.prodMk continuous_id)⟩ ≤ ε / 2 := by
    rw [ContinuousMap.dist_le (le_of_lt (half_pos hε))]
    intro y
    exact le_of_lt (hdist (show dist (x', y) (x, y) < δ by
      rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]; exact hx'))
  exact lt_of_le_of_lt hle (half_lt_self hε)

private lemma continuous_uncurry_cube {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    [CompactSpace Y] {g : C(X, C(Y, ℂ))} :
    Continuous (fun p : X × Y ↦ g p.1 p.2) := by
  rw [Metric.continuous_iff]
  intro ⟨x, y⟩ ε hε
  obtain ⟨δ₁, hδ₁, h1⟩ := Metric.continuous_iff.mp g.continuous x (ε / 2) (half_pos hε)
  obtain ⟨δ₂, hδ₂, h2⟩ := Metric.continuous_iff.mp (g x).continuous y (ε / 2) (half_pos hε)
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun ⟨x', y'⟩ hxy ↦ ?_⟩
  rw [Prod.dist_eq, max_lt_iff] at hxy
  have ha : dist (g x' y') (g x y') < ε / 2 :=
    lt_of_le_of_lt (ContinuousMap.dist_apply_le_dist y')
      (h1 x' (lt_of_lt_of_le hxy.1 (min_le_left _ _)))
  have hb : dist (g x y') (g x y) < ε / 2 := h2 y' (lt_of_lt_of_le hxy.2 (min_le_right _ _))
  calc dist (g x' y') (g x y)
      ≤ dist (g x' y') (g x y') + dist (g x y') (g x y) := dist_triangle _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add ha hb
    _ = ε := add_halves ε

/-- Degree-zero identification `CubeZeroCStar 0 ≃⋆ₐ[ℂ] ℂ` (`\label{thm:sct-ub-cube-equiv}`). -/
def cubeZeroZeroEquivComplex : CubeZeroCStar 0 ≃⋆ₐ[ℂ] ℂ where
  toFun f := f.toCMap Fin.elim0
  invFun c := CubeZeroCStar.mk (ContinuousMap.const _ c) fun _ hy ↦ by
    rw [Cube.boundary_eq_empty] at hy; exact hy.elim
  left_inv f := CubeZeroCStar.ext fun y ↦ congrArg f.toCMap (Subsingleton.elim _ y)
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
  map_smul' c f := by simp
  map_star' _ := rfl

/-- Currying equivalence `CubeZeroCStar (k + 1) ≃⋆ₐ[ℂ] SuspCStar (CubeZeroCStar k)`
(`\label{thm:sct-ub-cube-equiv}`). -/
def cubeZeroSuccEquivSusp (k : ℕ) :
    CubeZeroCStar (k + 1) ≃⋆ₐ[ℂ] SuspCStar (CubeZeroCStar k) where
  toFun f :=
    let g : C(I × I^(Fin k), ℂ) :=
      f.toCMap.comp ⟨(cubeSplitHomeomorph k).symm, (cubeSplitHomeomorph k).symm.continuous⟩
    ⟨⟨fun t ↦ CubeZeroCStar.mk
        ⟨fun y ↦ g (t, y), g.continuous.comp (continuous_const.prodMk continuous_id)⟩
        fun y hy ↦ f.boundary (cubeSplitHomeomorph_symm_mem_boundary
          (Cube.mem_prodBoundary_iff.2 (Or.inr hy))),
      CubeZeroCStar.continuous_mk (continuous_curry_cube (f := g))⟩,
      ⟨CubeZeroCStar.ext fun _ ↦
          f.boundary (cubeSplitHomeomorph_symm_mem_boundary
            (Cube.mem_prodBoundary_iff.2 (Or.inl (Or.inl rfl)))),
       CubeZeroCStar.ext fun _ ↦
          f.boundary (cubeSplitHomeomorph_symm_mem_boundary
            (Cube.mem_prodBoundary_iff.2 (Or.inl (Or.inr rfl))))⟩⟩
  invFun h :=
    let g : C(I, C(I^(Fin k), ℂ)) :=
      ⟨fun t ↦ (h.1 t).toCMap, CubeZeroCStar.continuous_toCMap.comp h.1.continuous⟩
    CubeZeroCStar.mk
      ⟨fun z ↦ g (cubeSplitHomeomorph k z).1 (cubeSplitHomeomorph k z).2,
        (continuous_uncurry_cube (g := g)).comp (cubeSplitHomeomorph k).continuous⟩
      fun z hz ↦ by
        have hbd := Cube.mem_prodBoundary_iff.1
          ((cubeSplitHomeomorph_mem_prodBoundary_iff (n := k) (y := z)).2 hz)
        rcases hbd with (h0 | h1) | hy
        · change (h.1 (cubeSplitHomeomorph k z).1).toCMap (cubeSplitHomeomorph k z).2 = 0
          rw [h0, h.2.1]; rfl
        · change (h.1 (cubeSplitHomeomorph k z).1).toCMap (cubeSplitHomeomorph k z).2 = 0
          rw [h1, h.2.2]; rfl
        · exact (h.1 (cubeSplitHomeomorph k z).1).boundary hy
  left_inv f := CubeZeroCStar.ext fun z ↦ by
    change f.toCMap ((cubeSplitHomeomorph k).symm (cubeSplitHomeomorph k z)) = f.toCMap z
    rw [Homeomorph.symm_apply_apply]
  right_inv h :=
    Subtype.ext <| ContinuousMap.ext fun t ↦ CubeZeroCStar.ext fun y ↦ by
      change (h.1 (cubeSplitHomeomorph k ((cubeSplitHomeomorph k).symm (t, y))).1).toCMap
        (cubeSplitHomeomorph k ((cubeSplitHomeomorph k).symm (t, y))).2 = (h.1 t).toCMap y
      rw [Homeomorph.apply_symm_apply]
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  map_star' _ := rfl

private def suspStarAlgEquiv {A B : Type} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
    (e : A ≃⋆ₐ[ℂ] B) : SuspCStar A ≃⋆ₐ[ℂ] SuspCStar B where
  toFun f := SuspCStar.map (starAlgEquivToNonUnital e) f
  invFun g := SuspCStar.map (starAlgEquivToNonUnital e.symm) g
  left_inv f := Subtype.ext <| ContinuousMap.ext fun t ↦ e.symm_apply_apply (f.1 t)
  right_inv g := Subtype.ext <| ContinuousMap.ext fun t ↦ e.apply_symm_apply (g.1 t)
  map_mul' f g := Subtype.ext <| ContinuousMap.ext fun t ↦ map_mul e (f.1 t) (g.1 t)
  map_add' f g := Subtype.ext <| ContinuousMap.ext fun t ↦ map_add e (f.1 t) (g.1 t)
  map_smul' c f := Subtype.ext <| ContinuousMap.ext fun t ↦ map_smul e c (f.1 t)
  map_star' f := Subtype.ext <| ContinuousMap.ext fun t ↦ map_star e (f.1 t)

/-- Inductive $*$-algebra isomorphism `CubeZeroCStar k ≃⋆ₐ[ℂ] iterSusp k`
(`\label{thm:sct-ub-cube-equiv}`). -/
def cubeZeroEquivIterSusp : ∀ k : ℕ, CubeZeroCStar k ≃⋆ₐ[ℂ] iterSusp k
  | 0 => cubeZeroZeroEquivComplex
  | k + 1 => (cubeZeroSuccEquivSusp k).trans (suspStarAlgEquiv (cubeZeroEquivIterSusp k))

/-- Even cube algebras have trivial $K_1$: `Subsingleton (NonUnitalK1 (CubeZeroCStar (2 * m)))`
(`\label{thm:sct-ub-cube-equiv}`). -/
theorem subsingleton_nonUnitalK1_cubeZero_even (m : ℕ) :
    Subsingleton (NonUnitalK1 (CubeZeroCStar (2 * m))) := by
  have _ := subsingleton_nonUnitalK1_iterSusp_even m
  exact (NonUnitalK1.congr (cubeZeroEquivIterSusp (2 * m))).toEquiv.subsingleton

/-- Odd cube algebras satisfy `NonUnitalK1 (CubeZeroCStar (2 * m + 1)) ≃+ ℤ`
(`\label{thm:sct-ub-cube-equiv}`). -/
def nonUnitalK1CubeZeroOddEquivInt (m : ℕ) :
    NonUnitalK1 (CubeZeroCStar (2 * m + 1)) ≃+ ℤ :=
  (NonUnitalK1.congr (cubeZeroEquivIterSusp (2 * m + 1))).trans
    (nonUnitalK1IterSuspOddEquivInt m)

end CubeZeroAlgebra

/-! ### 3. Unitary Loop Group Homomorphism `π_{d+1}(U(n), 1) →+ K_1(C_0((0,1)^{d+1}, ℂ))` -/

section UnitaryLoopsToK1

private def evalCubeUnitization (d : ℕ) (y : I^(Fin (d + 1))) :
    Unitization ℂ (CubeZeroCStar (d + 1)) →⋆ₐ[ℂ] ℂ where
  toFun z := z.fst + z.snd.toCMap y
  map_one' := by simp
  map_mul' z w := by
    simp only [Unitization.fst_mul, Unitization.snd_mul]
    change z.fst * w.fst +
        (z.fst * w.snd.toCMap y + w.fst * z.snd.toCMap y + z.snd.toCMap y * w.snd.toCMap y) =
      (z.fst + z.snd.toCMap y) * (w.fst + w.snd.toCMap y)
    ring
  map_zero' := by simp
  map_add' z w := by
    simp only [Unitization.fst_add, Unitization.snd_add]
    change z.fst + w.fst + (z.snd.toCMap y + w.snd.toCMap y) =
      (z.fst + z.snd.toCMap y) + (w.fst + w.snd.toCMap y)
    ring
  commutes' c := by simp [Unitization.algebraMap_eq_inl]
  map_star' z := by
    simp only [Unitization.fst_star, Unitization.snd_star]
    change star z.fst + star (z.snd.toCMap y) = star (z.fst + z.snd.toCMap y)
    rw [star_add]

private lemma evalCubeUnitization_apply (d : ℕ) (y : I^(Fin (d + 1)))
    (z : Unitization ℂ (CubeZeroCStar (d + 1))) :
    evalCubeUnitization d y z = z.fst + z.snd.toCMap y := rfl

private lemma evalCubeUnitization_boundary (d : ℕ) {y : I^(Fin (d + 1))}
    (hy : y ∈ Cube.boundary (Fin (d + 1))) (z : Unitization ℂ (CubeZeroCStar (d + 1))) :
    evalCubeUnitization d y z = z.fst := by
  rw [evalCubeUnitization_apply, z.snd.boundary hy, add_zero]

private lemma unitization_cubeZero_ext {d : ℕ} {z w : Unitization ℂ (CubeZeroCStar (d + 1))}
    (h : ∀ y : I^(Fin (d + 1)), evalCubeUnitization d y z = evalCubeUnitization d y w) :
    z = w := by
  have hfst : z.fst = w.fst := by
    have h0 := h 0
    rw [evalCubeUnitization_boundary d zero_mem_cubeBoundary,
      evalCubeUnitization_boundary d zero_mem_cubeBoundary] at h0
    exact h0
  refine Unitization.ext hfst (CubeZeroCStar.ext fun y ↦ ?_)
  have hy := h y
  rw [evalCubeUnitization_apply, evalCubeUnitization_apply, hfst] at hy
  exact add_left_cancel hy

private def loopToUnitaryMatrix {d n : ℕ} (F : Ω^ (Fin (d + 1)) (unitaryGroup (Fin n) ℂ) 1) :
    unitary (CStarMatrix (Fin n) (Fin n) (Unitization ℂ (CubeZeroCStar (d + 1)))) :=
  let M : CStarMatrix (Fin n) (Fin n) (Unitization ℂ (CubeZeroCStar (d + 1))) :=
    CStarMatrix.ofMatrix fun i j ↦
      Unitization.inl (if i = j then (1 : ℂ) else 0) +
      Unitization.inr (CubeZeroCStar.mk
        ⟨fun y ↦ (F y).1 i j - (if i = j then (1 : ℂ) else 0),
          have hval : Continuous (fun y : I^(Fin (d + 1)) ↦ (F y).1) :=
            continuous_subtype_val.comp F.1.continuous
          (((continuous_apply j).comp ((continuous_apply i).comp hval)).sub continuous_const)⟩
        fun y hy ↦ by
          have h1 : F y = 1 := GenLoop.boundary F y hy
          change (F y).1 i j - (if i = j then (1 : ℂ) else 0) = 0
          rw [h1]; simp [Matrix.one_apply])
  have hEval (y : I^(Fin (d + 1))) (i j : Fin n) :
      evalCubeUnitization d y (M i j) = (F y).1 i j := by
    rw [evalCubeUnitization_apply]
    change (if i = j then (1 : ℂ) else 0) + 0 +
      (0 + ((F y).1 i j - if i = j then 1 else 0)) = _
    ring
  ⟨M, by
    rw [Unitary.mem_iff]
    refine ⟨CStarMatrix.ext fun i j ↦ unitization_cubeZero_ext fun y ↦ ?_,
      CStarMatrix.ext fun i j ↦ unitization_cubeZero_ext fun y ↦ ?_⟩
    · rw [CStarMatrix.mul_apply, CStarMatrix.one_apply, map_sum]
      have hL : ∑ k : Fin n, evalCubeUnitization d y ((star M) i k * M k j) =
          (star (F y).1 * (F y).1) i j := by
        rw [Matrix.mul_apply]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [map_mul, CStarMatrix.star_apply, map_star, hEval y k i, hEval y k j]
        rfl
      rw [hL, (Unitary.mem_iff.mp (F y).2).1, Matrix.one_apply]
      split_ifs <;> simp [evalCubeUnitization]
    · rw [CStarMatrix.mul_apply, CStarMatrix.one_apply, map_sum]
      have hR : ∑ k : Fin n, evalCubeUnitization d y (M i k * (star M) k j) =
          ((F y).1 * star (F y).1) i j := by
        rw [Matrix.mul_apply]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [map_mul, CStarMatrix.star_apply, map_star, hEval y i k, hEval y j k]
        rfl
      rw [hR, (Unitary.mem_iff.mp (F y).2).2, Matrix.one_apply]
      split_ifs <;> simp [evalCubeUnitization]⟩

private lemma evalCubeUnitization_loopToUnitaryMatrix {d n : ℕ}
    (F : Ω^ (Fin (d + 1)) (unitaryGroup (Fin n) ℂ) 1) (y : I^(Fin (d + 1))) (i j : Fin n) :
    evalCubeUnitization d y ((loopToUnitaryMatrix F).1 i j) = (F y).1 i j := by
  rw [evalCubeUnitization_apply]
  change (if i = j then (1 : ℂ) else 0) + 0 +
    (0 + ((F y).1 i j - if i = j then 1 else 0)) = _
  ring

private lemma fst_loopToUnitaryMatrix {d n : ℕ}
    (F : Ω^ (Fin (d + 1)) (unitaryGroup (Fin n) ℂ) 1) :
    mapMatrixUnitary n (unitizationFst (CubeZeroCStar (d + 1))) (loopToUnitaryMatrix F) = 1 := by
  refine Subtype.ext (CStarMatrix.ext fun i j ↦ ?_)
  rw [coe_mapMatrixUnitary_apply, unitizationFst_apply,
    ← evalCubeUnitization_boundary d zero_mem_cubeBoundary,
    evalCubeUnitization_loopToUnitaryMatrix, GenLoop.boundary F 0 zero_mem_cubeBoundary]
  simp [CStarMatrix.one_apply, Matrix.one_apply]

private def pointwiseMulLoop {d : ℕ} {G : Type*} [TopologicalSpace G] [Group G]
    [IsTopologicalGroup G] (F₁ F₂ : Ω^ (Fin (d + 1)) G 1) : Ω^ (Fin (d + 1)) G 1 :=
  ⟨⟨fun y ↦ F₁ y * F₂ y, F₁.1.continuous.mul F₂.1.continuous⟩, fun y hy ↦ by
    change F₁ y * F₂ y = 1
    rw [GenLoop.boundary F₁ y hy, GenLoop.boundary F₂ y hy, mul_one]⟩

private lemma loopToUnitaryMatrix_pointwiseMul {d n : ℕ}
    (F₁ F₂ : Ω^ (Fin (d + 1)) (unitaryGroup (Fin n) ℂ) 1) :
    loopToUnitaryMatrix (pointwiseMulLoop F₁ F₂) =
      loopToUnitaryMatrix F₁ * loopToUnitaryMatrix F₂ := by
  refine Subtype.ext (CStarMatrix.ext fun i j ↦ unitization_cubeZero_ext fun y ↦ ?_)
  rw [evalCubeUnitization_loopToUnitaryMatrix]
  change (F₁ y * F₂ y).1 i j =
    evalCubeUnitization d y (((loopToUnitaryMatrix F₁).1 * (loopToUnitaryMatrix F₂).1) i j)
  rw [CStarMatrix.mul_apply, map_sum, Submonoid.coe_mul, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_mul, evalCubeUnitization_loopToUnitaryMatrix, evalCubeUnitization_loopToUnitaryMatrix]

private lemma loopToUnitaryMatrix_const {d n : ℕ} :
    loopToUnitaryMatrix (d := d) (n := n) GenLoop.const = 1 := by
  refine Subtype.ext (CStarMatrix.ext fun i j ↦ unitization_cubeZero_ext fun y ↦ ?_)
  rw [evalCubeUnitization_loopToUnitaryMatrix]
  change (1 : Matrix (Fin n) (Fin n) ℂ) i j =
    evalCubeUnitization d y ((1 : CStarMatrix (Fin n) (Fin n) _) i j)
  rw [Matrix.one_apply, CStarMatrix.one_apply]
  split_ifs <;> simp [evalCubeUnitization]

private def unitaryMatrixToLoop {d n : ℕ}
    (u : unitary (CStarMatrix (Fin n) (Fin n) (Unitization ℂ (CubeZeroCStar (d + 1)))))
    (hu : mapMatrixUnitary n (unitizationFst (CubeZeroCStar (d + 1))) u = 1) :
    Ω^ (Fin (d + 1)) (unitaryGroup (Fin n) ℂ) 1 :=
  let hMem : ∀ y : I^(Fin (d + 1)),
      (fun i j ↦ evalCubeUnitization d y (u.1 i j) : Matrix (Fin n) (Fin n) ℂ) ∈
        unitaryGroup (Fin n) ℂ := fun y ↦ by
    let A : Matrix (Fin n) (Fin n) ℂ := fun i j ↦ evalCubeUnitization d y (u.1 i j)
    change A ∈ unitaryGroup (Fin n) ℂ
    rw [mem_unitaryGroup_iff]
    refine Matrix.ext fun i j ↦ ?_
    have h2 := congrArg
      (fun M : CStarMatrix (Fin n) (Fin n) (Unitization ℂ (CubeZeroCStar (d + 1))) ↦
        evalCubeUnitization d y (M i j)) u.2.2
    rw [CStarMatrix.mul_apply, map_sum, CStarMatrix.one_apply] at h2
    rw [Matrix.mul_apply, Matrix.one_apply]
    have hLHS : ∑ k : Fin n, A i k * star A k j =
        ∑ k : Fin n, evalCubeUnitization d y (u.1 i k * (star u.1) k j) :=
      Finset.sum_congr rfl fun k _ ↦ by
        rw [map_mul, CStarMatrix.star_apply, map_star]; rfl
    rw [hLHS, h2]
    split_ifs <;> simp [evalCubeUnitization]
  ⟨⟨fun y ↦ ⟨fun i j ↦ evalCubeUnitization d y (u.1 i j), hMem y⟩,
    Continuous.subtype_mk (continuous_pi fun i ↦ continuous_pi fun j ↦ by
      change Continuous fun y ↦ (u.1 i j).fst + (u.1 i j).snd.toCMap y
      exact continuous_add.comp (continuous_const.prodMk (u.1 i j).snd.toCMap.continuous)) hMem⟩,
    fun y hy ↦ Subtype.ext <| Matrix.ext fun i j ↦ by
      change evalCubeUnitization d y (u.1 i j) = (1 : Matrix (Fin n) (Fin n) ℂ) i j
      rw [evalCubeUnitization_boundary d hy]
      have h1 := congrArg (fun v : unitary (CStarMatrix (Fin n) (Fin n) ℂ) ↦ v.1 i j) hu
      rw [coe_mapMatrixUnitary_apply, unitizationFst_apply] at h1
      simpa [CStarMatrix.one_apply, Matrix.one_apply] using h1⟩

private lemma loopToUnitaryMatrix_unitaryMatrixToLoop {d n : ℕ}
    (u : unitary (CStarMatrix (Fin n) (Fin n) (Unitization ℂ (CubeZeroCStar (d + 1)))))
    (hu : mapMatrixUnitary n (unitizationFst (CubeZeroCStar (d + 1))) u = 1) :
    loopToUnitaryMatrix (unitaryMatrixToLoop u hu) = u := by
  refine Subtype.ext (CStarMatrix.ext fun i j ↦ unitization_cubeZero_ext fun y ↦ ?_)
  rw [evalCubeUnitization_loopToUnitaryMatrix]; rfl

private lemma unitaryMatrixToLoop_loopToUnitaryMatrix {d n : ℕ}
    (F : Ω^ (Fin (d + 1)) (unitaryGroup (Fin n) ℂ) 1) :
    unitaryMatrixToLoop (loopToUnitaryMatrix F) (fst_loopToUnitaryMatrix F) = F := by
  refine GenLoop.ext _ _ fun y ↦ Subtype.ext <| Matrix.ext fun i j ↦ ?_
  exact evalCubeUnitization_loopToUnitaryMatrix F y i j

private def leftHalfDeform (s t : I) : I :=
  ⟨min 1 ((1 + (s : ℝ)) * (t : ℝ)), by
    have hs0 : (0 : ℝ) ≤ s := s.2.1; have ht0 : (0 : ℝ) ≤ t := t.2.1
    exact ⟨le_min zero_le_one (mul_nonneg (by linarith) ht0), min_le_left _ _⟩⟩

private def rightHalfDeform (s t : I) : I :=
  ⟨max 0 ((1 + (s : ℝ)) * (t : ℝ) - (s : ℝ)), by
    have hs1 : (s : ℝ) ≤ 1 := s.2.2; have ht1 : (t : ℝ) ≤ 1 := t.2.2
    have hs0 : (0 : ℝ) ≤ s := s.2.1
    exact ⟨le_max_left _ _, max_le zero_le_one (by nlinarith)⟩⟩

private lemma continuous_leftHalfDeform : Continuous (fun p : I × I ↦ leftHalfDeform p.1 p.2) :=
  Continuous.subtype_mk (continuous_const.min
    ((continuous_const.add (continuous_subtype_val.comp continuous_fst)).mul
      (continuous_subtype_val.comp continuous_snd))) _

private lemma continuous_rightHalfDeform : Continuous (fun p : I × I ↦ rightHalfDeform p.1 p.2) :=
  Continuous.subtype_mk (continuous_const.max
    (((continuous_const.add (continuous_subtype_val.comp continuous_fst)).mul
      (continuous_subtype_val.comp continuous_snd)).sub
      (continuous_subtype_val.comp continuous_fst))) _

private lemma homotopyGroup_mul_eq_pointwiseMul {d : ℕ} {G : Type*} [TopologicalSpace G]
    [Group G] [IsTopologicalGroup G] (F₁ F₂ : Ω^ (Fin (d + 1)) G 1) :
    Mul.mul (α := π_ (d + 1) G 1) ⟦F₁⟧ ⟦F₂⟧ =
      (⟦pointwiseMulLoop F₂ F₁⟧ : π_ (d + 1) G 1) := by
  change (fun x1 x2 : π_ (d + 1) G 1 ↦ x1 * x2) ⟦F₁⟧ ⟦F₂⟧ = _
  rw [HomotopyGroup.mul_spec (i := (0 : Fin (d + 1))) (p := F₁) (q := F₂)]
  refine Quotient.sound (GenLoop.Homotopic.symm ?_)
  let φL : C(I × I^(Fin (d + 1)), I^(Fin (d + 1))) :=
    ⟨fun p ↦ Function.update p.2 0 (leftHalfDeform p.1 (p.2 0)), by
      refine continuous_pi fun j ↦ ?_
      by_cases hj : j = 0
      · subst hj
        simpa only [Function.update_self, Function.comp_def] using continuous_leftHalfDeform.comp
          (continuous_fst.prodMk ((continuous_apply 0).comp continuous_snd))
      · simpa only [Function.update_of_ne hj, Function.comp_def] using
          (continuous_apply j).comp continuous_snd⟩
  let φR : C(I × I^(Fin (d + 1)), I^(Fin (d + 1))) :=
    ⟨fun p ↦ Function.update p.2 0 (rightHalfDeform p.1 (p.2 0)), by
      refine continuous_pi fun j ↦ ?_
      by_cases hj : j = 0
      · subst hj
        simpa only [Function.update_self, Function.comp_def] using continuous_rightHalfDeform.comp
          (continuous_fst.prodMk ((continuous_apply 0).comp continuous_snd))
      · simpa only [Function.update_of_ne hj, Function.comp_def] using
          (continuous_apply j).comp continuous_snd⟩
  refine ⟨{
    toFun := fun p ↦ F₂ (φL p) * F₁ (φR p)
    continuous_toFun :=
      (F₂.1.continuous.comp φL.continuous).mul (F₁.1.continuous.comp φR.continuous)
    map_zero_left := fun y ↦ by
      have hL : leftHalfDeform 0 (y 0) = y 0 := Subtype.ext (by simp [leftHalfDeform, (y 0).2.2])
      have hR : rightHalfDeform 0 (y 0) = y 0 := Subtype.ext (by simp [rightHalfDeform, (y 0).2.1])
      simp [φL, φR, hL, hR, pointwiseMulLoop]
    map_one_left := fun y ↦ by
      change F₂ (Function.update y 0 (leftHalfDeform 1 (y 0))) *
          F₁ (Function.update y 0 (rightHalfDeform 1 (y 0))) =
        GenLoop.transAt (0 : Fin (d + 1)) F₂ F₁ y
      by_cases h : (y 0 : ℝ) ≤ 1 / 2
      · have hR : rightHalfDeform 1 (y 0) = 0 := Subtype.ext (by
          change max (0 : ℝ) ((1 + 1) * (y 0 : ℝ) - 1) = 0; exact max_eq_left (by linarith))
        have hL : (leftHalfDeform 1 (y 0) : ℝ) = 2 * (y 0 : ℝ) := by
          change min (1 : ℝ) ((1 + 1) * (y 0 : ℝ)) = 2 * (y 0 : ℝ)
          exact (min_eq_right (by linarith)).trans (by ring)
        have h1 : F₁ (Function.update y 0 (rightHalfDeform 1 (y 0))) = 1 :=
          GenLoop.boundary F₁ _ ⟨0, Or.inl (by simp [hR])⟩
        rw [h1, mul_one, GenLoop.transAt_apply_of_le 0 F₂ F₁ h hL]
      · have hgt : 1 / 2 < (y 0 : ℝ) := lt_of_not_ge h
        have hL : leftHalfDeform 1 (y 0) = 1 := Subtype.ext (by
          change min (1 : ℝ) ((1 + 1) * (y 0 : ℝ)) = 1; exact min_eq_left (by linarith))
        have hR : (rightHalfDeform 1 (y 0) : ℝ) = 2 * (y 0 : ℝ) - 1 := by
          change max (0 : ℝ) ((1 + 1) * (y 0 : ℝ) - 1) = 2 * (y 0 : ℝ) - 1
          exact (max_eq_right (by linarith)).trans (by ring)
        have h2 : F₂ (Function.update y 0 (leftHalfDeform 1 (y 0))) = 1 :=
          GenLoop.boundary F₂ _ ⟨0, Or.inr (by simp [hL])⟩
        rw [h2, one_mul, GenLoop.transAt_apply_of_lt 0 F₂ F₁ hgt hR]
    prop' := fun s y hy ↦ by
      have hLbd : φL (s, y) ∈ Cube.boundary (Fin (d + 1)) :=
        Cube.update_mem_boundary hy fun h01 ↦ by
          rcases h01 with h0 | h1
          · exact Or.inl (Subtype.ext (by simp [leftHalfDeform, h0]))
          · exact Or.inr (Subtype.ext (by
              change (leftHalfDeform s (y 0) : ℝ) = 1
              rw [h1]
              change min (1 : ℝ) ((1 + (s : ℝ)) * 1) = 1
              exact min_eq_left (by linarith [s.2.1])))
      have hRbd : φR (s, y) ∈ Cube.boundary (Fin (d + 1)) :=
        Cube.update_mem_boundary hy fun h01 ↦ by
          rcases h01 with h0 | h1
          · exact Or.inl (Subtype.ext (by
              change (rightHalfDeform s (y 0) : ℝ) = 0
              rw [h0]
              change max (0 : ℝ) ((1 + (s : ℝ)) * 0 - (s : ℝ)) = 0
              exact max_eq_left (by linarith [s.2.1])))
          · exact Or.inr (Subtype.ext (by
              change (rightHalfDeform s (y 0) : ℝ) = 1
              rw [h1]
              change max (0 : ℝ) ((1 + (s : ℝ)) * 1 - (s : ℝ)) = 1
              rw [mul_one, add_sub_cancel_right]; exact max_eq_right zero_le_one))
      change F₂ (φL (s, y)) * F₁ (φR (s, y)) = F₂ y * F₁ y
      rw [GenLoop.boundary F₂ _ hLbd, GenLoop.boundary F₁ _ hRbd,
        GenLoop.boundary F₂ _ hy, GenLoop.boundary F₁ _ hy] }⟩

private lemma joined_loopToUnitaryMatrix_of_homotopic {d n : ℕ}
    {F G : Ω^ (Fin (d + 1)) (unitaryGroup (Fin n) ℂ) 1} (hFG : GenLoop.Homotopic F G) :
    Joined (loopToUnitaryMatrix F) (loopToUnitaryMatrix G) := by
  obtain ⟨H⟩ := hFG
  let slice : I → Ω^ (Fin (d + 1)) (unitaryGroup (Fin n) ℂ) 1 := fun t ↦
    ⟨⟨fun y ↦ H (t, y), H.continuous.comp (continuous_const.prodMk continuous_id)⟩,
      fun y hy ↦ (H.prop' t y hy).trans (GenLoop.boundary F y hy)⟩
  have hCont : Continuous (fun t : I ↦ loopToUnitaryMatrix (slice t)) := by
    refine Continuous.subtype_mk (CStarMatrix.ofMatrixL.continuous.comp
      (continuous_pi fun i ↦ continuous_pi fun j ↦ ?_)) _
    refine continuous_const.add
      (Unitization.continuous_inr.comp (CubeZeroCStar.continuous_mk ?_))
    let f : C(I × I^(Fin (d + 1)), ℂ) :=
      ⟨fun p ↦ (H p).1 i j - (if i = j then (1 : ℂ) else 0),
        have hval : Continuous (fun p : I × I^(Fin (d + 1)) ↦ (H p).1) :=
          continuous_subtype_val.comp H.continuous
        (((continuous_apply j).comp ((continuous_apply i).comp hval)).sub continuous_const)⟩
    exact continuous_curry_cube (f := f)
  refine ⟨⟨⟨fun t ↦ loopToUnitaryMatrix (slice t), hCont⟩, ?_, ?_⟩⟩
  · change loopToUnitaryMatrix (slice 0) = loopToUnitaryMatrix F
    congr 1; exact GenLoop.ext _ _ fun y ↦ H.apply_zero y
  · change loopToUnitaryMatrix (slice 1) = loopToUnitaryMatrix G
    congr 1; exact GenLoop.ext _ _ fun y ↦ H.apply_one y

private lemma k1OfUnitary_loopToUnitaryMatrix_eq_of_homotopic {d n : ℕ}
    {F G : Ω^ (Fin (d + 1)) (unitaryGroup (Fin n) ℂ) 1} (hFG : GenLoop.Homotopic F G) :
    let _ : PartialOrder (Unitization ℂ (CubeZeroCStar (d + 1))) := CStarAlgebra.spectralOrder _
    let _ : StarOrderedRing (Unitization ℂ (CubeZeroCStar (d + 1))) :=
      CStarAlgebra.spectralOrderedRing _
    (k1OfUnitary (loopToUnitaryMatrix F) : NonUnitalK1 (CubeZeroCStar (d + 1))) =
      k1OfUnitary (loopToUnitaryMatrix G) := by
  let _ : PartialOrder (Unitization ℂ (CubeZeroCStar (d + 1))) := CStarAlgebra.spectralOrder _
  let _ : StarOrderedRing (Unitization ℂ (CubeZeroCStar (d + 1))) :=
    CStarAlgebra.spectralOrderedRing _
  rw [k1OfUnitary_eq_k1OfUnitary_iff]
  refine ⟨n, le_refl n, le_refl n, ?_⟩
  rw [padOne_refl, padOne_refl]
  have hj := joined_loopToUnitaryMatrix_of_homotopic hFG
  change Joined 1 (loopToUnitaryMatrix F * (loopToUnitaryMatrix G)⁻¹)
  rw [← mul_inv_cancel (loopToUnitaryMatrix G)]
  exact hj.symm.map (continuous_id.mul continuous_const)

/-- Canonical group homomorphism `Additive (π_{d+1}(U(n), 1)) →+ NonUnitalK1 (CubeZeroCStar (d+1))`
(`\label{def:sct-ub-loop-k1}`). -/
def unitaryPiToNonUnitalK1 (d n : ℕ) :
    Additive (π_ (d + 1) (unitaryGroup (Fin n) ℂ) 1) →+ NonUnitalK1 (CubeZeroCStar (d + 1)) :=
  let _ : PartialOrder (Unitization ℂ (CubeZeroCStar (d + 1))) := CStarAlgebra.spectralOrder _
  let _ : StarOrderedRing (Unitization ℂ (CubeZeroCStar (d + 1))) :=
    CStarAlgebra.spectralOrderedRing _
  { toFun := fun a ↦ Quotient.liftOn a.toMul (fun F ↦ k1OfUnitary (loopToUnitaryMatrix F))
      (fun _ _ h ↦ k1OfUnitary_loopToUnitaryMatrix_eq_of_homotopic h)
    map_zero' := by
      change k1OfUnitary (loopToUnitaryMatrix (d := d) (n := n) GenLoop.const) = 0
      rw [loopToUnitaryMatrix_const]
      exact k1OfUnitary_one n
    map_add' := fun a b ↦ by
      obtain ⟨F, hF⟩ := Quotient.exists_rep a.toMul
      obtain ⟨G, hG⟩ := Quotient.exists_rep b.toMul
      have hmul : (a + b).toMul =
          (⟦pointwiseMulLoop G F⟧ : π_ (d + 1) (unitaryGroup (Fin n) ℂ) 1) := by
        change a.toMul * b.toMul = _
        rw [← hF, ← hG]
        exact homotopyGroup_mul_eq_pointwiseMul (G := unitaryGroup (Fin n) ℂ) F G
      change Quotient.liftOn (a + b).toMul _ _ =
        Quotient.liftOn a.toMul _ _ + Quotient.liftOn b.toMul _ _
      rw [hmul, ← hF, ← hG]
      change k1OfUnitary (loopToUnitaryMatrix (pointwiseMulLoop G F)) =
        k1OfUnitary (loopToUnitaryMatrix F) + k1OfUnitary (loopToUnitaryMatrix G)
      rw [loopToUnitaryMatrix_pointwiseMul, k1OfUnitary_mul]
      exact add_comm _ _ }

/-- Upper-left identity padding `U(m) → U(N)` for `m ≤ N` (`\label{def:sct-ub-pad}`). -/
def unitaryPadOne {m N : ℕ} (h : m ≤ N) (A : unitaryGroup (Fin m) ℂ) :
    unitaryGroup (Fin N) ℂ :=
  ⟨fun i j ↦
      if hi : i.1 < m then
        if hj : j.1 < m then A.1 ⟨i.1, hi⟩ ⟨j.1, hj⟩ else 0
      else if i = j then 1 else 0, by
    let uA : unitary (CStarMatrix (Fin m) (Fin m) ℂ) :=
      ⟨CStarMatrix.ofMatrix A.1, by
        rw [Unitary.mem_iff]
        refine ⟨CStarMatrix.ofMatrix.symm.injective ?_, CStarMatrix.ofMatrix.symm.injective ?_⟩
        · rw [CStarMatrix.ofMatrix_symm_mul, CStarMatrix.ofMatrix_symm_star,
            Equiv.symm_apply_apply]
          exact mem_unitaryGroup_iff'.mp A.2
        · rw [CStarMatrix.ofMatrix_symm_mul, CStarMatrix.ofMatrix_symm_star,
            Equiv.symm_apply_apply]
          exact mem_unitaryGroup_iff.mp A.2⟩
    have hEq : (fun i j : Fin N ↦
        if hi : i.1 < m then
          if hj : j.1 < m then A.1 ⟨i.1, hi⟩ ⟨j.1, hj⟩ else 0
        else if i = j then (1 : ℂ) else 0) =
        CStarMatrix.ofMatrix.symm (padOne h uA).1 :=
      Matrix.ext fun i j ↦ (coe_padOne_apply h uA i j).symm
    rw [hEq, mem_unitaryGroup_iff]
    have h2 := congrArg CStarMatrix.ofMatrix.symm (padOne h uA).2.2
    rw [CStarMatrix.ofMatrix_symm_mul, CStarMatrix.ofMatrix_symm_star] at h2
    exact h2⟩

/-- Entry formula for `unitaryPadOne` (`\label{def:sct-ub-pad}`). -/
@[simp] theorem coe_unitaryPadOne_apply {m N : ℕ} (h : m ≤ N) (A : unitaryGroup (Fin m) ℂ)
    (i j : Fin N) :
    (unitaryPadOne h A).1 i j =
      if hi : i.1 < m then
        if hj : j.1 < m then A.1 ⟨i.1, hi⟩ ⟨j.1, hj⟩ else 0
      else if i = j then 1 else 0 := (rfl)

/-- Continuity of `unitaryPadOne` (`\label{def:sct-ub-pad}`). -/
@[fun_prop] theorem continuous_unitaryPadOne {m N : ℕ} (h : m ≤ N) :
    Continuous (unitaryPadOne h) := by
  refine Continuous.subtype_mk (continuous_pi fun i ↦ continuous_pi fun j ↦ ?_) _
  by_cases hi : i.1 < m <;> by_cases hj : j.1 < m
  · have hval : Continuous (fun A : unitaryGroup (Fin m) ℂ ↦ A.1) := continuous_subtype_val
    have hcont : Continuous (fun A : unitaryGroup (Fin m) ℂ ↦ A.1 ⟨i.1, hi⟩ ⟨j.1, hj⟩) :=
      (continuous_apply (⟨j.1, hj⟩ : Fin m)).comp ((continuous_apply (⟨i.1, hi⟩ : Fin m)).comp hval)
    simpa [coe_unitaryPadOne_apply, hi, hj] using hcont
  all_goals simpa [coe_unitaryPadOne_apply, hi, hj] using continuous_const

/-- `unitaryPadOne` preserves the identity matrix (`\label{def:sct-ub-pad}`). -/
@[simp] theorem unitaryPadOne_one {m N : ℕ} (h : m ≤ N) : unitaryPadOne h 1 = 1 :=
  Subtype.ext <| Matrix.ext fun i j ↦ by
    rw [coe_unitaryPadOne_apply]
    by_cases hi : i.1 < m <;> by_cases hj : j.1 < m
    · simp [hi, hj, Matrix.one_apply, Fin.ext_iff]
    · have hij : i ≠ j := fun hEq ↦ hj (hEq ▸ hi)
      simp [hi, hj, hij]
    · have hij : i ≠ j := fun hEq ↦ hi (hEq ▸ hj)
      simp [hi, hij]
    · simp [hi, Matrix.one_apply]

private lemma loopToUnitaryMatrix_map_unitaryPadOne {d m N : ℕ} (h : m ≤ N)
    (F : Ω^ (Fin (d + 1)) (unitaryGroup (Fin m) ℂ) 1) :
    loopToUnitaryMatrix (GenLoop.map ⟨unitaryPadOne h, continuous_unitaryPadOne h⟩
        (unitaryPadOne_one h) F) =
      padOne h (loopToUnitaryMatrix F) := by
  refine Subtype.ext (CStarMatrix.ext fun i j ↦ unitization_cubeZero_ext fun y ↦ ?_)
  rw [evalCubeUnitization_loopToUnitaryMatrix, coe_padOne_apply, GenLoop.map_apply]
  simp only [ContinuousMap.coe_mk, coe_unitaryPadOne_apply]
  split_ifs with hi hj hij
  · rw [evalCubeUnitization_loopToUnitaryMatrix]
  · simp [evalCubeUnitization]
  · simp [evalCubeUnitization]
  · simp [evalCubeUnitization]

private lemma unitaryPiToNonUnitalK1_natural_padOne {d m N : ℕ} (h : m ≤ N)
    (a : Additive (π_ (d + 1) (unitaryGroup (Fin m) ℂ) 1)) :
    unitaryPiToNonUnitalK1 d N (Additive.ofMul (HomotopyGroup.map
        ⟨unitaryPadOne h, continuous_unitaryPadOne h⟩ (unitaryPadOne_one h) a.toMul)) =
      unitaryPiToNonUnitalK1 d m a := by
  let _ : PartialOrder (Unitization ℂ (CubeZeroCStar (d + 1))) := CStarAlgebra.spectralOrder _
  let _ : StarOrderedRing (Unitization ℂ (CubeZeroCStar (d + 1))) :=
    CStarAlgebra.spectralOrderedRing _
  obtain ⟨F, hF⟩ := Quotient.exists_rep a.toMul
  change Quotient.liftOn (HomotopyGroup.map _ _ a.toMul) _ _ = Quotient.liftOn a.toMul _ _
  rw [← hF, HomotopyGroup.map_mk]
  change k1OfUnitary (loopToUnitaryMatrix (GenLoop.map _ _ F)) =
    k1OfUnitary (loopToUnitaryMatrix F)
  rw [loopToUnitaryMatrix_map_unitaryPadOne, k1OfUnitary_padOne]

private lemma path_homotopic_loop_of_mem_pathComponentOne {d N : ℕ}
    {F : Ω^ (Fin (d + 1)) (unitaryGroup (Fin N) ℂ) 1}
    (hmem : loopToUnitaryMatrix F ∈
      Subgroup.pathComponentOne
        (unitary (CStarMatrix (Fin N) (Fin N) (Unitization ℂ (CubeZeroCStar (d + 1)))))) :
    GenLoop.Homotopic GenLoop.const F := by
  obtain ⟨γ⟩ := hmem
  let normPath :
      I → unitary (CStarMatrix (Fin N) (Fin N) (Unitization ℂ (CubeZeroCStar (d + 1)))) :=
    fun t ↦ γ t *
      (mapMatrixUnitary N (unitizationInl (CubeZeroCStar (d + 1)))
        (mapMatrixUnitary N (unitizationFst (CubeZeroCStar (d + 1))) (γ t)))⁻¹
  have hNormFst (t : I) :
      mapMatrixUnitary N (unitizationFst (CubeZeroCStar (d + 1))) (normPath t) = 1 := by
    rw [map_mul, map_inv]
    have hcomp : mapMatrixUnitary N (unitizationFst (CubeZeroCStar (d + 1)))
        (mapMatrixUnitary N (unitizationInl (CubeZeroCStar (d + 1)))
          (mapMatrixUnitary N (unitizationFst (CubeZeroCStar (d + 1))) (γ t))) =
        mapMatrixUnitary N (unitizationFst (CubeZeroCStar (d + 1))) (γ t) :=
      Subtype.ext <| CStarMatrix.ext fun i j ↦ by simp [coe_mapMatrixUnitary_apply]
    rw [hcomp, mul_inv_cancel]
  have hNormCont : Continuous normPath :=
    γ.continuous.mul (((continuous_mapMatrixUnitary N _).comp
      ((continuous_mapMatrixUnitary N _).comp γ.continuous)).inv)
  have hEntryCont (i j : Fin N) :
      Continuous fun p : I × I^(Fin (d + 1)) ↦
        evalCubeUnitization d p.2 ((normPath p.1).1 i j) := by
    have hZ : Continuous fun t : I ↦ (normPath t).1 i j :=
      (continuous_apply j).comp ((continuous_apply i).comp
        (CStarMatrix.ofMatrixL.symm.continuous.comp (continuous_subtype_val.comp hNormCont)))
    have hFst : Continuous fun t : I ↦ ((normPath t).1 i j).fst :=
      Unitization.continuous_fst.comp hZ
    have hSnd : Continuous fun t : I ↦ ((normPath t).1 i j).snd.toCMap :=
      CubeZeroCStar.continuous_toCMap.comp (Unitization.continuous_snd.comp hZ)
    exact (hFst.comp continuous_fst).add
      (continuous_uncurry_cube (g := ⟨fun t ↦ ((normPath t).1 i j).snd.toCMap, hSnd⟩))
  refine ⟨{
    toFun := fun p ↦ unitaryMatrixToLoop (normPath p.1) (hNormFst p.1) p.2
    continuous_toFun := by
      dsimp only [unitaryMatrixToLoop]
      exact Continuous.subtype_mk
        (continuous_pi fun i ↦ continuous_pi fun j ↦ hEntryCont i j) _
    map_zero_left := fun y ↦ by
      have h0 : normPath 0 = 1 := by simp [normPath, γ.source]
      change unitaryMatrixToLoop (normPath 0) (hNormFst 0) y = 1
      refine Subtype.ext <| Matrix.ext fun i j ↦ ?_
      dsimp only [unitaryMatrixToLoop]
      change evalCubeUnitization d y ((normPath 0).1 i j) = (1 : Matrix (Fin N) (Fin N) ℂ) i j
      rw [h0]
      change evalCubeUnitization d y ((1 : CStarMatrix (Fin N) (Fin N) _) i j) = _
      rw [CStarMatrix.one_apply, Matrix.one_apply]
      split_ifs <;> simp [evalCubeUnitization]
    map_one_left := fun y ↦ by
      have h1 : normPath 1 = loopToUnitaryMatrix F := by
        dsimp only [normPath]
        rw [γ.target, fst_loopToUnitaryMatrix, map_one, inv_one, mul_one]
      refine Subtype.ext <| Matrix.ext fun i j ↦ ?_
      dsimp only [unitaryMatrixToLoop]
      change evalCubeUnitization d y ((normPath 1).1 i j) = (F y).1 i j
      rw [h1, evalCubeUnitization_loopToUnitaryMatrix]
    prop' := fun t y hy ↦ GenLoop.boundary (unitaryMatrixToLoop (normPath t) (hNormFst t)) y hy }⟩

end UnitaryLoopsToK1

/-! ### 4. Complex Stiefel Fibration, Unitary Stability, and Bott Periodicity on `U(n)` -/

section ComplexStiefelAndUnitaryBott

/-- For `r < N`, forgetting the last vector of a complex orthonormal frame has a local
trivialization with fibre $S^{2(N-r)-1}$ (`\label{thm:sct-ub-stiefel}`). -/
theorem exists_trivialization_forgetLast_complex {r N : ℕ} (h : r < N)
    (b : finiteOrthonormalFrame ℂ r N) :
    ∃ e : Bundle.Trivialization (sphere (0 : EuclideanSpace ℂ (Fin (N - r))) 1)
      (forgetLast : finiteOrthonormalFrame ℂ (r + 1) N → finiteOrthonormalFrame ℂ r N),
      b ∈ e.baseSet := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt h
  obtain ⟨c, hb⟩ := exists_trivialization_unitaryFrameMap (𝕜 := ℂ) (r := r) (m := m + 1) b
  let _ := unitaryMulAction ℂ (r + 1) (r + m + 1)
  let _ := unitaryMulAction ℂ r (r + m + 1)
  have _ : ContinuousSMul (unitaryGroup (Fin (r + m + 1)) ℂ)
      (finiteOrthonormalFrame ℂ (r + 1) (r + m + 1)) := ⟨continuous_unitaryMap⟩
  obtain ⟨e₀, he₀⟩ := forgetLast_surjective h (standard ℂ h.le)
  let e := equivariantLocalSectionTrivialization forgetLast continuous_forgetLast
    (fun A g ↦ forgetLast_unitaryMap A g) _ ⟨e₀, he₀⟩
    c.baseSet c.open_baseSet
    (fun f ↦ c.toOpenPartialHomeomorph.symm (f, 1)) c.continuousOn_symm_prodMk_left
    fun f hf ↦ by
      have hproj : unitaryFrameMap r (m + 1) (c.toOpenPartialHomeomorph.symm (f, 1)) = f :=
        c.proj_symm_apply' hf
      have hact :
          unitaryMap (c.toOpenPartialHomeomorph.symm (f, 1))
              (standard ℂ (Nat.le_add_right r (m + 1))) =
            unitaryFrameMap r (m + 1) (c.toOpenPartialHomeomorph.symm (f, 1)) := by
        rw [← unitaryFrameMap_one, ← unitaryFrameMap_mul, mul_one]
      exact hact.trans hproj
  refine ⟨e.transFiberHomeomorph (forgetLastFiberSphere _), ?_⟩
  simpa only [Bundle.Trivialization.transFiberHomeomorph, e,
    equivariantLocalSectionTrivialization_baseSet] using hb

/-- For `r < N`, `forgetLast : V_{r+1}(ℂ^N) → V_r(ℂ^N)` is a Serre fibration
(`\label{thm:sct-ub-stiefel}`). -/
theorem forgetLast_mem_serreFibrations_complex {r N : ℕ} (h : r < N) :
    TauCeti.TopCat.serreFibrations
      (TopCat.ofHom ⟨forgetLast, continuous_forgetLast⟩ :
        TopCat.of (finiteOrthonormalFrame ℂ (r + 1) N) ⟶
          TopCat.of (finiteOrthonormalFrame ℂ r N)) :=
  TauCeti.TopCat.mem_serreFibrations_of_exists_trivialization
    (exists_trivialization_forgetLast_complex h)

/-- For `r < N`, `forgetLast : V_{r+1}(ℂ^N) → V_r(ℂ^N)` is `(2 * (N - r) - 1)`-connected
(`\label{thm:sct-ub-stiefel}`). -/
theorem isNConnected_forgetLast_complex {r N : ℕ} (h : r < N) :
    (⟨forgetLast, continuous_forgetLast⟩ :
      C(finiteOrthonormalFrame ℂ (r + 1) N, finiteOrthonormalFrame ℂ r N)).IsNConnected
        (2 * (N - r) - 1) := by
  refine (TauCeti.TopCat.isNConnected_iff_of_mem_serreFibrations
    (forgetLast_mem_serreFibrations_complex h) _).2 fun b ↦ ⟨?_, fun e k hk ↦ ?_⟩
  · obtain ⟨g, hg⟩ := forgetLast_surjective h b
    exact ⟨⟨g, hg⟩⟩
  · let φ := ((Homeomorph.refl _).subtype fun _ ↦ Iff.rfl).trans (forgetLastFiberSphere b)
    have hfin : Module.finrank ℝ (EuclideanSpace ℂ (Fin (N - r))) =
        (2 * (N - r) - 1) + 1 := by
      have hc : Module.finrank ℂ (EuclideanSpace ℂ (Fin (N - r))) = N - r :=
        finrank_euclideanSpace_fin
      have hmul := Module.finrank_mul_finrank ℝ ℂ (EuclideanSpace ℂ (Fin (N - r)))
      rw [Complex.finrank_real_complex, hc] at hmul
      omega
    have _ := subsingleton_homotopyGroup_sphere_of_lt hfin (N := Fin k) (by simpa using hk) (φ e)
    exact (HomotopyGroup.homeomorphEquiv φ e).subsingleton

/-- **Connectivity of Complex Stiefel Manifolds**: $\pi_k(V_r(\mathbb{C}^N)) = 0$ for
$k + 2 r < 2 N + 1$, i.e. $V_r(\mathbb{C}^N)$ is $(2(N - r))$-connected
(`\label{thm:sct-ub-stiefel}`). -/
theorem subsingleton_homotopyGroup_complexStiefel {r N : ℕ} {M : Type*} [Finite M]
    (h : Nat.card M < 2 * (N - r) + 1) (hrN : r ≤ N) (f : finiteOrthonormalFrame ℂ r N) :
    Subsingleton (HomotopyGroup M (finiteOrthonormalFrame ℂ r N) f) := by
  induction r with
  | zero => infer_instance
  | succ r ih =>
    have _ := ih (by omega) (by omega) (forgetLast f)
    exact ((isNConnected_forgetLast_complex (by omega)).map_injective M (by omega) f).subsingleton

/-- Every complex unitary group $U(n)$ is path-connected (`\label{thm:sct-ub-stability}`). -/
theorem pathConnectedSpace_unitaryGroup_complex (n : ℕ) :
    PathConnectedSpace (unitaryGroup (Fin n) ℂ) := by
  let e : unitary (CStarMatrix (Fin n) (Fin n) ℂ) ≃ₜ unitaryGroup (Fin n) ℂ :=
    { toFun := fun u ↦ ⟨CStarMatrix.ofMatrix.symm u.1, by
        rw [mem_unitaryGroup_iff]
        have h := congrArg CStarMatrix.ofMatrix.symm u.2.2
        rw [CStarMatrix.ofMatrix_symm_mul, CStarMatrix.ofMatrix_symm_star] at h
        exact h⟩
      invFun := fun A ↦ ⟨CStarMatrix.ofMatrix A.1, by
        rw [Unitary.mem_iff]
        refine ⟨CStarMatrix.ofMatrix.symm.injective ?_, CStarMatrix.ofMatrix.symm.injective ?_⟩
        · rw [CStarMatrix.ofMatrix_symm_mul, CStarMatrix.ofMatrix_symm_star,
            Equiv.symm_apply_apply]
          exact mem_unitaryGroup_iff'.mp A.2
        · rw [CStarMatrix.ofMatrix_symm_mul, CStarMatrix.ofMatrix_symm_star,
            Equiv.symm_apply_apply]
          exact mem_unitaryGroup_iff.mp A.2⟩
      left_inv u := Subtype.ext (Equiv.apply_symm_apply CStarMatrix.ofMatrix u.1)
      right_inv A := Subtype.ext (Equiv.symm_apply_apply CStarMatrix.ofMatrix A.1)
      continuous_toFun := by
        exact Continuous.subtype_mk
          (CStarMatrix.ofMatrixL.symm.continuous.comp continuous_subtype_val) _
      continuous_invFun := by
        exact Continuous.subtype_mk
          (CStarMatrix.ofMatrixL.continuous.comp continuous_subtype_val) _ }
  have he1 : e 1 = 1 := Subtype.ext <| Matrix.ext fun i j ↦ by
    change CStarMatrix.ofMatrix.symm (1 : CStarMatrix (Fin n) (Fin n) ℂ) i j =
      (1 : Matrix (Fin n) (Fin n) ℂ) i j
    rw [CStarMatrix.ofMatrix_symm_apply, CStarMatrix.one_apply, Matrix.one_apply]
  refine ⟨⟨1⟩, fun A B ↦ ?_⟩
  have hA : Joined 1 A := by
    have h1 := unitary_mem_pathComponentOne_cstarMatrix_complex n (e.symm A)
    have h2 : Joined (e 1) (e (e.symm A)) := h1.map e.continuous
    rwa [he1, Homeomorph.apply_symm_apply] at h2
  have hB : Joined 1 B := by
    have h1 := unitary_mem_pathComponentOne_cstarMatrix_complex n (e.symm B)
    have h2 : Joined (e 1) (e (e.symm B)) := h1.map e.continuous
    rwa [he1, Homeomorph.apply_symm_apply] at h2
  exact hA.symm.trans hB

/-- **Stability of the Unitary Groups**: the block embedding `U(m) → U(r + m)` is
`(2 * m)`-connected (`\label{thm:sct-ub-stability}`). -/
theorem isNConnected_unitary_fromBlocksOne (r m : ℕ) :
    (⟨UnitaryGroup.fromBlocksOne ℂ r m, UnitaryGroup.continuous_fromBlocksOne m⟩ :
      C(unitaryGroup (Fin m) ℂ, unitaryGroup (Fin (r + m)) ℂ)).IsNConnected (2 * m) := by
  let p : TopCat.of (unitaryGroup (Fin (r + m)) ℂ) ⟶
      TopCat.of (finiteOrthonormalFrame ℂ r (r + m)) :=
    TopCat.ofHom ⟨unitaryFrameMap r m, continuous_unitaryFrameMap ℂ r m⟩
  have hfib : (p.fiberι (unitaryFrameMap r m 1)).hom.IsNConnected (2 * m) :=
    TauCeti.TopCat.isNConnected_fiberι_of_mem_serreFibrations
      unitaryFrameMap_mem_serreFibrations fun k hk ↦
        subsingleton_homotopyGroup_complexStiefel (by simp; omega) (Nat.le_add_right r m) _
  let φ := unitaryFrameFiberHomeomorph ℂ r m
  convert hfib.comp (φ.toHomotopyEquiv.isWeakHomotopyEquivalence.isNConnected (2 * m)) using 1
  ext B : 1
  exact (coe_unitaryFrameFiberHomeomorph_apply B).symm.trans
    (TopCat.Hom.fiberι_apply p _ (φ B)).symm

private def swapBlocksEquiv {m N : ℕ} (h : m ≤ N) : Fin ((N - m) + m) ≃ Fin N :=
  (finSumFinEquiv.symm.trans (Equiv.sumComm (Fin (N - m)) (Fin m))).trans
    (finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le h)))

/-- Reindexing homeomorphism `U(n₁) ≃ₜ U(n₂)` along an index equivalence `Fin n₁ ≃ Fin n₂`
(`\label{def:sct-ub-pad}`). -/
def reindexUnitaryHomeomorph {n₁ n₂ : ℕ} (e : Fin n₁ ≃ Fin n₂) :
    unitaryGroup (Fin n₁) ℂ ≃ₜ unitaryGroup (Fin n₂) ℂ where
  toFun A := ⟨Matrix.reindex e e A.1, by
    rw [mem_unitaryGroup_iff]
    refine Matrix.ext fun i j ↦ ?_
    rw [Matrix.mul_apply, Matrix.one_apply]
    have hA := congrFun (congrFun (mem_unitaryGroup_iff.mp A.2) (e.symm i)) (e.symm j)
    rw [Matrix.mul_apply, Matrix.one_apply] at hA
    have hsum : ∑ k : Fin n₂,
        (Matrix.reindex e e A.1) i k * (star (Matrix.reindex e e A.1)) k j =
        ∑ k : Fin n₁, A.1 (e.symm i) k * (star A.1) k (e.symm j) :=
      Fintype.sum_equiv e.symm _ _ fun k ↦ by
        simp [Matrix.reindex_apply, Matrix.star_apply]
    rw [hsum, hA]; simp [e.symm.injective.eq_iff]⟩
  invFun B := ⟨Matrix.reindex e.symm e.symm B.1, by
    rw [mem_unitaryGroup_iff]
    refine Matrix.ext fun i j ↦ ?_
    rw [Matrix.mul_apply, Matrix.one_apply]
    have hB := congrFun (congrFun (mem_unitaryGroup_iff.mp B.2) (e i)) (e j)
    rw [Matrix.mul_apply, Matrix.one_apply] at hB
    have hsum : ∑ k : Fin n₁,
        (Matrix.reindex e.symm e.symm B.1) i k * (star (Matrix.reindex e.symm e.symm B.1)) k j =
        ∑ k : Fin n₂, B.1 (e i) k * (star B.1) k (e j) :=
      Fintype.sum_equiv e _ _ fun k ↦ by
        simp [Matrix.reindex_apply, Matrix.star_apply]
    rw [hsum, hB]; simp [e.injective.eq_iff]⟩
  left_inv A := Subtype.ext <| Matrix.ext fun i j ↦ by simp [Matrix.reindex_apply]
  right_inv B := Subtype.ext <| Matrix.ext fun i j ↦ by simp [Matrix.reindex_apply]
  continuous_toFun := by
    refine Continuous.subtype_mk (continuous_pi fun i ↦ continuous_pi fun j ↦ ?_) _
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply]
    exact (continuous_apply (e.symm j)).comp
      ((continuous_apply (e.symm i)).comp
        (continuous_subtype_val : Continuous fun A : unitaryGroup (Fin n₁) ℂ ↦ A.1))
  continuous_invFun := by
    refine Continuous.subtype_mk (continuous_pi fun i ↦ continuous_pi fun j ↦ ?_) _
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm]
    exact (continuous_apply (e j)).comp
      ((continuous_apply (e i)).comp
        (continuous_subtype_val : Continuous fun B : unitaryGroup (Fin n₂) ℂ ↦ B.1))

/-- Entry formula for `reindexUnitaryHomeomorph` (`\label{def:sct-ub-pad}`). -/
@[simp] theorem coe_reindexUnitaryHomeomorph_apply {n₁ n₂ : ℕ} (e : Fin n₁ ≃ Fin n₂)
    (A : unitaryGroup (Fin n₁) ℂ) (i j : Fin n₂) :
    (reindexUnitaryHomeomorph e A).1 i j = A.1 (e.symm i) (e.symm j) := by
  simp [reindexUnitaryHomeomorph, Matrix.reindex_apply]

/-- `reindexUnitaryHomeomorph` preserves the identity matrix (`\label{def:sct-ub-pad}`). -/
@[simp] theorem reindexUnitaryHomeomorph_one {n₁ n₂ : ℕ} (e : Fin n₁ ≃ Fin n₂) :
    reindexUnitaryHomeomorph e 1 = 1 :=
  Subtype.ext <| Matrix.ext fun i j ↦ by
    simp [coe_reindexUnitaryHomeomorph_apply, Matrix.one_apply, e.symm.injective.eq_iff]

private lemma unitaryPadOne_eq_reindex_comp_fromBlocksOne {m N : ℕ} (h : m ≤ N) :
    (⟨unitaryPadOne h, continuous_unitaryPadOne h⟩ :
      C(unitaryGroup (Fin m) ℂ, unitaryGroup (Fin N) ℂ)) =
      (⟨reindexUnitaryHomeomorph (swapBlocksEquiv h),
        (reindexUnitaryHomeomorph (swapBlocksEquiv h)).continuous⟩ :
        C(unitaryGroup (Fin ((N - m) + m)) ℂ, unitaryGroup (Fin N) ℂ)).comp
        ⟨UnitaryGroup.fromBlocksOne ℂ (N - m) m, UnitaryGroup.continuous_fromBlocksOne m⟩ := by
  ext A i j
  simp only [ContinuousMap.comp_apply, ContinuousMap.coe_mk, coe_reindexUnitaryHomeomorph_apply]
  have hSwap : ∀ k : Fin N,
      (swapBlocksEquiv h).symm k =
        if hk : k.1 < m then Fin.natAdd (N - m) ⟨k.1, hk⟩
        else Fin.castAdd m ⟨k.1 - m, by omega⟩ := fun k ↦ by
    apply Fin.ext
    dsimp only [swapBlocksEquiv, Equiv.trans_apply, Equiv.symm_trans_apply, Equiv.symm_symm,
      finCongr_symm, Equiv.sumComm_symm]
    by_cases hk : k.1 < m
    · simp only [hk, ↓reduceDIte, Fin.val_natAdd]
      have h1 : finSumFinEquiv.symm (finCongr (Nat.add_sub_of_le h).symm k) =
          Sum.inl ⟨k.1, hk⟩ := by
        apply finSumFinEquiv.injective; apply Fin.ext; simp [finSumFinEquiv_apply_left]
      rw [h1]; simp [finSumFinEquiv_apply_right]
    · simp only [hk, ↓reduceDIte, Fin.val_castAdd]
      have h1 : finSumFinEquiv.symm (finCongr (Nat.add_sub_of_le h).symm k) =
          Sum.inr ⟨k.1 - m, by omega⟩ := by
        apply finSumFinEquiv.injective; apply Fin.ext
        simp only [Equiv.apply_symm_apply, finSumFinEquiv_apply_right, Fin.val_natAdd,
          finCongr_apply, Fin.val_cast]
        omega
      rw [h1]; simp [finSumFinEquiv_apply_left]
  rw [hSwap i, hSwap j, coe_unitaryPadOne_apply]
  by_cases hi : i.1 < m <;> by_cases hj : j.1 < m
  · simp only [hi, hj, ↓reduceDIte, UnitaryGroup.fromBlocksOne_apply_natAdd_natAdd]
  · simp only [hi, hj, ↓reduceDIte, UnitaryGroup.fromBlocksOne_apply_natAdd_castAdd]
  · have hij : i ≠ j := fun hEq ↦ hi (hEq ▸ hj)
    simp only [hi, hj, hij, ↓reduceDIte, ↓reduceIte,
      UnitaryGroup.fromBlocksOne_apply_castAdd_natAdd]
  · simp only [hi, hj, ↓reduceDIte, UnitaryGroup.fromBlocksOne_apply_castAdd_castAdd]
    have hEq : (⟨i.1 - m, by omega⟩ : Fin (N - m)) = ⟨j.1 - m, by omega⟩ ↔ i = j := by
      simp only [Fin.ext_iff]; omega
    simp [hEq]

/-- Upper-left identity padding `unitaryPadOne h : U(m) → U(N)` is `(2 * m)`-connected
(`\label{thm:sct-ub-stability}`). -/
theorem isNConnected_unitaryPadOne {m N : ℕ} (h : m ≤ N) :
    (⟨unitaryPadOne h, continuous_unitaryPadOne h⟩ :
      C(unitaryGroup (Fin m) ℂ, unitaryGroup (Fin N) ℂ)).IsNConnected (2 * m) := by
  rw [unitaryPadOne_eq_reindex_comp_fromBlocksOne h]
  have hRe :=
    (reindexUnitaryHomeomorph (swapBlocksEquiv h)).toHomotopyEquiv.isWeakHomotopyEquivalence
  exact (hRe.isNConnected (2 * m)).comp (isNConnected_unitary_fromBlocksOne (N - m) m)

/-- **Stable Comparison Theorem**: in the stable range `d + 1 < 2 * n`,
`unitaryPiToNonUnitalK1 d n` is an additive group isomorphism
`Additive (π_{d+1}(U(n), 1)) ≃+ NonUnitalK1 (CubeZeroCStar (d + 1))`
(`\label{thm:sct-ub-unitary-bott}`). -/
def unitaryPiEquivNonUnitalK1 {d n : ℕ} (hn : d + 1 < 2 * n) :
    Additive (π_ (d + 1) (unitaryGroup (Fin n) ℂ) 1) ≃+ NonUnitalK1 (CubeZeroCStar (d + 1)) :=
  AddEquiv.ofBijective (unitaryPiToNonUnitalK1 d n) <| by
    let _ : PartialOrder (Unitization ℂ (CubeZeroCStar (d + 1))) := CStarAlgebra.spectralOrder _
    let _ : StarOrderedRing (Unitization ℂ (CubeZeroCStar (d + 1))) :=
      CStarAlgebra.spectralOrderedRing _
    constructor
    · rw [injective_iff_map_eq_zero]
      intro a ha
      obtain ⟨F, hF⟩ := Quotient.exists_rep a.toMul
      have h0 :
          (k1OfUnitary (loopToUnitaryMatrix F) :
              K1Group (Unitization ℂ (CubeZeroCStar (d + 1)))) =
            k1OfUnitary (1 : unitary (CStarMatrix (Fin 0) (Fin 0)
              (Unitization ℂ (CubeZeroCStar (d + 1))))) := by
        rw [k1OfUnitary_one]
        change Quotient.liftOn a.toMul _ _ = 0 at ha
        rw [← hF] at ha
        exact ha
      rw [k1OfUnitary_eq_k1OfUnitary_iff] at h0
      rcases h0 with ⟨N, hnN, _, hmem⟩
      rw [padOne_one, inv_one, mul_one, ← loopToUnitaryMatrix_map_unitaryPadOne hnN F] at hmem
      have hNull := path_homotopic_loop_of_mem_pathComponentOne hmem
      have hMap1 : HomotopyGroup.map ⟨unitaryPadOne hnN, continuous_unitaryPadOne hnN⟩
          (unitaryPadOne_one hnN) (⟦F⟧ : π_ (d + 1) (unitaryGroup (Fin n) ℂ) 1) =
          HomotopyGroup.map ⟨unitaryPadOne hnN, continuous_unitaryPadOne hnN⟩
            (unitaryPadOne_one hnN) ⟦GenLoop.const⟧ := by
        rw [HomotopyGroup.map_mk, HomotopyGroup.map_mk, GenLoop.map_const]
        exact Quotient.sound hNull.symm
      have hInj := (HomotopyGroup.injective_map_congr rfl rfl (unitaryPadOne_one hnN)).mp
        ((isNConnected_unitaryPadOne hnN).injective (d + 1) hn 1)
      have hF1 : a.toMul = 1 := by
        rw [← hF, hInj hMap1]; exact HomotopyGroup.mk_const_eq_one
      exact Additive.toMul.injective hF1
    · intro x
      obtain ⟨N, u, hu, rfl⟩ := NonUnitalK1.exists_unitary_fst_eq_one x
      let M := max n N
      have huM : mapMatrixUnitary M (unitizationFst (CubeZeroCStar (d + 1)))
          (padOne (le_max_right n N) u) = 1 := by
        rw [mapMatrixUnitary_padOne, hu, padOne_one]
      let G := unitaryMatrixToLoop (padOne (le_max_right n N) u) huM
      have hSurj := (HomotopyGroup.surjective_map_congr rfl rfl
          (unitaryPadOne_one (le_max_left n N))).mp
        ((isNConnected_unitaryPadOne (le_max_left n N)).surjective (d + 1) (le_of_lt hn) 1)
      obtain ⟨a, ha⟩ := hSurj ⟦G⟧
      refine ⟨Additive.ofMul a, ?_⟩
      rw [← unitaryPiToNonUnitalK1_natural_padOne (le_max_left n N) (Additive.ofMul a)]
      change Quotient.liftOn (HomotopyGroup.map _ _ a) _ _ = _
      rw [ha]
      change k1OfUnitary (loopToUnitaryMatrix G) = k1OfUnitary u
      rw [loopToUnitaryMatrix_unitaryMatrixToLoop, k1OfUnitary_padOne]

/-- **Unconditional Topological Complex Bott Periodicity (Even Unitary Vanishing)**:
for all `m < n`, $\pi_{2m}(U(n), 1) = 0$ (`\label{thm:sct-ub-unitary-bott}`). -/
theorem subsingleton_homotopyGroup_even_unitaryGroup {m n : ℕ} (hmn : m < n) :
    Subsingleton (π_ (2 * m) (unitaryGroup (Fin n) ℂ) 1) := by
  cases m with
  | zero =>
    exact (pathConnectedSpace_iff_subsingleton_homotopyGroup_zero (1 : unitaryGroup (Fin n) ℂ)).mp
      (pathConnectedSpace_unitaryGroup_complex n)
  | succ m =>
    have _ := subsingleton_nonUnitalK1_cubeZero_even (m + 1)
    let e : Additive (π_ (2 * (m + 1)) (unitaryGroup (Fin n) ℂ) 1) ≃+
        NonUnitalK1 (CubeZeroCStar (2 * (m + 1))) :=
      unitaryPiEquivNonUnitalK1 (d := 2 * m + 1) (by omega)
    exact (Additive.ofMul.trans e.toEquiv).subsingleton

/-- **Unconditional Topological Complex Bott Periodicity (Odd Unitary Group $\mathbb{Z}$)**:
for all `m < n`, $\pi_{2m+1}(U(n), 1) \simeq_+ \mathbb{Z}$ (`\label{thm:sct-ub-unitary-bott}`). -/
def homotopyGroupOddUnitaryEquivInt {m n : ℕ} (hmn : m < n) :
    Additive (π_ (2 * m + 1) (unitaryGroup (Fin n) ℂ) 1) ≃+ ℤ :=
  (unitaryPiEquivNonUnitalK1 (d := 2 * m) (by omega)).trans (nonUnitalK1CubeZeroOddEquivInt m)

/-- Concrete ground witnesses for `UnitaryBott` on `U(2)` and `U(3)`
(`\label{prop:sct-ub-ground}`). -/
theorem ground_unitaryBott :
    Subsingleton (π_ 0 (unitaryGroup (Fin 2) ℂ) 1) ∧
      Nonempty (Additive (π_ 1 (unitaryGroup (Fin 2) ℂ) 1) ≃+ ℤ) ∧
      Subsingleton (π_ 2 (unitaryGroup (Fin 2) ℂ) 1) ∧
      Nonempty (Additive (π_ 3 (unitaryGroup (Fin 2) ℂ) 1) ≃+ ℤ) ∧
      Subsingleton (π_ 4 (unitaryGroup (Fin 3) ℂ) 1) ∧
      Nonempty (Additive (π_ 5 (unitaryGroup (Fin 3) ℂ) 1) ≃+ ℤ) :=
  ⟨subsingleton_homotopyGroup_even_unitaryGroup (m := 0) (n := 2) (by decide),
   ⟨homotopyGroupOddUnitaryEquivInt (m := 0) (n := 2) (by decide)⟩,
   subsingleton_homotopyGroup_even_unitaryGroup (m := 1) (n := 2) (by decide),
   ⟨homotopyGroupOddUnitaryEquivInt (m := 1) (n := 2) (by decide)⟩,
   subsingleton_homotopyGroup_even_unitaryGroup (m := 2) (n := 3) (by decide),
   ⟨homotopyGroupOddUnitaryEquivInt (m := 2) (n := 3) (by decide)⟩⟩

/-- Sharpness: `U(0)` is a point (trivial $\pi_1$), showing `m < n` is necessary in
`homotopyGroupOddUnitaryEquivInt` (`\label{prop:sct-ub-ground}`). -/
theorem sharpness_unitaryBott_rank_zero :
    Subsingleton (π_ 1 (unitaryGroup (Fin 0) ℂ) 1) ∧
      ¬ Nonempty (Additive (π_ 1 (unitaryGroup (Fin 0) ℂ) 1) ≃+ ℤ) := by
  have hSubU0 : Subsingleton (unitaryGroup (Fin 0) ℂ) :=
    ⟨fun A B ↦ Subtype.ext <| Matrix.ext fun i _ ↦ Fin.elim0 i⟩
  have hSubPi : Subsingleton (π_ 1 (unitaryGroup (Fin 0) ℂ) 1) :=
    ⟨Quotient.ind₂ fun F G ↦ congrArg Quotient.mk'' (GenLoop.ext F G fun _ ↦ Subsingleton.elim _ _)⟩
  refine ⟨hSubPi, fun ⟨e⟩ ↦ ?_⟩
  have h01 : (0 : ℤ) = 1 := by
    simpa only [map_zero, AddEquiv.apply_symm_apply] using
      congrArg e (Subsingleton.elim (0 : Additive _) (e.symm 1))
  omega

end ComplexStiefelAndUnitaryBott

end PaperLib.NumberTheory.Iwasawa.SouleChernTower.UnitaryBott
