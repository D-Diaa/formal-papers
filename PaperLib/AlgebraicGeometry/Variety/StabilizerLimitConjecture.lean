/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.Variety.ModuleZariski
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.LinearAlgebra.Semisimple
public import Mathlib.RingTheory.LaurentSeries
public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Points
public import TauCeti.Algebra.AlgebraicGroup.FiniteType.CommHopfAlgCat
public import TauCeti.Algebra.AlgebraicGroup.Reductive.Basic
public import TauCeti.Algebra.AlgebraicGroup.Representation.Differential
public import TauCeti.Algebra.AlgebraicGroup.Representation.Faithful.Basic
public import TauCeti.Algebra.AlgebraicGroup.Representation.PointsAction.Basic
public import TauCeti.LinearAlgebra.SymmetricAlgebra.BasisComparison
public import TauCeti.LinearAlgebra.SymmetricAlgebra.Derivation.OfEnd

import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.SymmetricAlgebra.Basis
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.FunctorOfPoints
import TauCeti.Algebra.AlgebraicGroup.Smooth.CharZero
import TauCeti.Algebra.AlgebraicGroup.Tangent.Dimension
import TauCeti.Algebra.AlgebraicGroup.Tangent.FiniteType
import TauCeti.Algebra.AlgebraicGroup.Tangent.Lie.Basic
import TauCeti.LinearAlgebra.SymmetricAlgebra.Evaluation

/-!
# Orbit-Closure Intermediate Varieties and Levi-Stable Co-Limit Alignment

This module formalizes textbook GIT primitives and two open structural conjectures concerning orbit
closures, normal-slice stabilizer limits, and Levi-stable co-limits under reductive and general
linear group actions over an algebraically closed field of characteristic zero, together with
proved inductive-chain and Levi-alignment results under standard Lean axioms.

## Main declarations

* `PaperLib.AlgebraicGeometry.HopfLieAlg`, `PaperLib.AlgebraicGeometry.repOrbit`,
  `PaperLib.AlgebraicGeometry.repOrbitClosure`, `PaperLib.AlgebraicGeometry.repVanishingIdeal`,
  `PaperLib.AlgebraicGeometry.repStabLie`, `PaperLib.AlgebraicGeometry.repOrbitTangent`,
  `PaperLib.AlgebraicGeometry.stabNormalSliceLie`: GIT orbit, vanishing ideal, stabilizer Lie
  subalgebra, orbit tangent space, and normal-slice stabilizer Lie subalgebra primitives.
* `PaperLib.AlgebraicGeometry.IsCentralScalarCocharacter`: central scalar cocharacter acting by a
  nonzero weight $c \neq 0$.
* `PaperLib.AlgebraicGeometry.IsOnePFLimitWithTangent`: formal Laurent-series
  one-parameter-family limit $y(t) = z + t^e y_e + \dots$ with $z \neq 0$,
  $y_e \notin \mathcal{G} \cdot z$, and $e > 0$.
* `PaperLib.AlgebraicGeometry.IntermediateOrbitClosureConjectureFor`,
  `PaperLib.AlgebraicGeometry.IntermediateOrbitClosureConjecture`: the intermediate orbit-closure
  variety conjecture asserting that whenever $\dim_k \mathcal{G}_y <
  \dim_k (\mathcal{G}_z)_{\overline{y_e}} < \dim_k \mathcal{G}_z$, there exists an irreducible
  strict closed $G$-stable variety $\overline{O(z)} \subsetneq W \subsetneq \overline{O(y)}$ of
  Krull dimension $\dim_k \mathcal{G} - \dim_k (\mathcal{G}_z)_{\overline{y_e}}$.
* `PaperLib.AlgebraicGeometry.LeviStableCoLimitAlignmentConjectureFor`,
  `PaperLib.AlgebraicGeometry.LeviStableCoLimitAlignmentConjecture`: the Levi-stable co-limit
  alignment conjecture for $X = Y \oplus Z$ ($r \ge 2$, $s \ge 1$) and a non-vanishing
  degree-$n$ ($n \ge 2$) form $f \in \mathrm{Sym}^n(X^*)$ with stabilizer-characterized $f$ and
  closed-$SL(Y)$-orbit stabilizer-characterized $f_0 \in \mathrm{Sym}^n(Y^*)$.
* Unconditional and conditional theorems proved under standard Lean axioms:
  `IntermediateOrbitClosureConjecture.exists_strictIntermediate_and_finrank_drop`,
  `IntermediateOrbitClosureConjecture.exists_bounded_chain`,
  `leviStableCoLimitAlignmentConjectureFor_of_levi_semisimple`, and
  `leviStableCoLimitAlignmentConjectureFor_of_levi_semisimple_self`.
-/

public section

namespace PaperLib.AlgebraicGeometry

open TauCeti WithConv
open scoped TensorProduct

universe u

noncomputable section

section IntermediateOrbitClosure

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The affine algebraic group Lie algebra $\mathcal{G} = \mathrm{Der}_k(H, k)$ of counit
derivations on a commutative Hopf algebra `H` over `k`. -/
abbrev HopfLieAlg (k H : Type*) [CommRing k] [CommRing H] [HopfAlgebra k H] :=
  Derivation k H (Bialgebra.CounitAlgebra k H k)

/-- The $k$-rational orbit $O_G(v) \subseteq V$ of a vector $v$ in a finite-type $H$-comodule
representation $V$. -/
def repOrbit (k H : Type*) [CommRing k] [CommRing H] [HopfAlgebra k H]
    {V : Type*} [AddCommMonoid V] [Module k V] [Comodule k H V] (v : V) : Set V :=
  Set.range fun g : WithConv (H →ₐ[k] k) ↦ Comodule.basePointsRepresentation (H := H) V g v

/-- Membership characterization for `repOrbit`. -/
theorem mem_repOrbit_iff {k H : Type*} [CommRing k] [CommRing H] [HopfAlgebra k H]
    {V : Type*} [AddCommMonoid V] [Module k V] [Comodule k H V] {v w : V} :
    w ∈ repOrbit k H v ↔
      ∃ g : WithConv (H →ₐ[k] k), Comodule.basePointsRepresentation (H := H) V g v = w :=
  Iff.rfl

/-- Zariski closure $\overline{O_G(v)} \subseteq V$ in the module Zariski topology
`Module.zariskiTopology k V`. -/
def repOrbitClosure (k H : Type*) [Field k] [CommRing H] [HopfAlgebra k H]
    {V : Type*} [AddCommGroup V] [Module k V] [FiniteDimensional k V] [Comodule k H V]
    (v : V) : Set V :=
  @closure V (Module.zariskiTopology k V) (repOrbit k H v)

/-- Vanishing ideal $I(W) \subseteq \mathrm{Sym}_k(V^*)$ of a subset $W \subseteq V$ under the
canonical basis-free polynomial evaluation $\mathrm{Sym}_k(V^*) \to k$. -/
def repVanishingIdeal (k : Type*) [CommRing k] {V : Type*} [AddCommGroup V] [Module k V]
    (W : Set V) : Ideal (SymmetricAlgebra k (Module.Dual k V)) :=
  ⨅ x ∈ W, RingHom.ker (SymmetricAlgebra.lift (Module.Dual.eval k V x)).toRingHom

/-- Membership characterization for `repVanishingIdeal`. -/
theorem mem_repVanishingIdeal_iff {k : Type*} [CommRing k] {V : Type*} [AddCommGroup V]
    [Module k V] {W : Set V} {p : SymmetricAlgebra k (Module.Dual k V)} :
    p ∈ repVanishingIdeal k W ↔
      ∀ x ∈ W, SymmetricAlgebra.lift (Module.Dual.eval k V x) p = 0 := by
  simp [repVanishingIdeal, RingHom.mem_ker]

/-- Stabilizer Lie subalgebra $\mathcal{G}_v = \{\mathfrak{d} \in \mathcal{G} \mid
\mathfrak{d} \cdot v = 0\}$ of a vector $v \in V$. -/
def repStabLie (k H : Type*) [CommRing k] [CommRing H] [HopfAlgebra k H]
    {V : Type*} [AddCommGroup V] [Module k V] [Comodule k H V] (v : V) :
    LieSubalgebra k (HopfLieAlg k H) where
  toSubmodule :=
    LinearMap.ker ((Comodule.differential (R := k) (H := H) (M := V)).toLinearMap.flip v)
  lie_mem' {d₁ d₂} h₁ h₂ := by
    change Comodule.differential (R := k) (H := H) (M := V) ⁅d₁, d₂⁆ v = 0
    have h₁' : Comodule.differential (R := k) (H := H) (M := V) d₁ v = 0 := h₁
    have h₂' : Comodule.differential (R := k) (H := H) (M := V) d₂ v = 0 := h₂
    rw [LieHom.map_lie, LieRing.of_associative_ring_bracket, LinearMap.sub_apply,
      mul_apply_eq_comp, mul_apply_eq_comp, h₁', h₂', map_zero, map_zero, sub_zero]

/-- Membership characterization for `repStabLie`. -/
@[simp]
theorem mem_repStabLie_iff {k H : Type*} [CommRing k] [CommRing H] [HopfAlgebra k H]
    {V : Type*} [AddCommGroup V] [Module k V] [Comodule k H V] {v : V} {d : HopfLieAlg k H} :
    d ∈ repStabLie k H v ↔ Comodule.differential (R := k) (H := H) (M := V) d v = 0 :=
  Iff.rfl

/-- Orbit tangent space $T_z O_G(z) = \mathcal{G} \cdot z \subseteq V$. -/
def repOrbitTangent (k H : Type*) [CommRing k] [CommRing H] [HopfAlgebra k H]
    {V : Type*} [AddCommGroup V] [Module k V] [Comodule k H V] (z : V) : Submodule k V :=
  LinearMap.range ((Comodule.differential (R := k) (H := H) (M := V)).toLinearMap.flip z)

/-- Membership characterization for `repOrbitTangent`. -/
theorem mem_repOrbitTangent_iff {k H : Type*} [CommRing k] [CommRing H] [HopfAlgebra k H]
    {V : Type*} [AddCommGroup V] [Module k V] [Comodule k H V] {z w : V} :
    w ∈ repOrbitTangent k H z ↔
      ∃ d : HopfLieAlg k H, Comodule.differential (R := k) (H := H) (M := V) d z = w :=
  LinearMap.mem_range

private theorem differential_mem_repOrbitTangent_of_mem_repStabLie
    {k H : Type*} [CommRing k] [CommRing H] [HopfAlgebra k H]
    {V : Type*} [AddCommGroup V] [Module k V] [Comodule k H V]
    {z : V} {h : HopfLieAlg k H} (hh : h ∈ repStabLie k H z)
    {w : V} (hw : w ∈ repOrbitTangent k H z) :
    Comodule.differential (R := k) (H := H) (M := V) h w ∈ repOrbitTangent k H z := by
  rcases mem_repOrbitTangent_iff.1 hw with ⟨g, rfl⟩
  have hbr := LinearMap.congr_fun
    ((Comodule.differential (R := k) (H := H) (M := V)).map_lie h g) z
  change Comodule.differential (R := k) (H := H) (M := V) ⁅h, g⁆ z =
    Comodule.differential (R := k) (H := H) (M := V) h
        (Comodule.differential (R := k) (H := H) (M := V) g z) -
      Comodule.differential (R := k) (H := H) (M := V) g
        (Comodule.differential (R := k) (H := H) (M := V) h z) at hbr
  rw [mem_repStabLie_iff.1 hh, map_zero, sub_zero] at hbr
  exact hbr ▸ mem_repOrbitTangent_iff.2 ⟨⁅h, g⁆, rfl⟩

/-- The normal-slice stabilizer Lie subalgebra
$\mathcal{H}_{\overline{y_e}} = \{\mathfrak{h} \in \mathcal{G}_z \mid \mathfrak{h} \cdot y_e
\in \mathcal{G} \cdot z\} \subseteq \mathcal{G}$ of the class
$\overline{y_e} \in V / \mathcal{G} \cdot z$. -/
def stabNormalSliceLie (k H : Type*) [CommRing k] [CommRing H] [HopfAlgebra k H]
    {V : Type*} [AddCommGroup V] [Module k V] [Comodule k H V] (z y_e : V) :
    LieSubalgebra k (HopfLieAlg k H) where
  carrier := {d | d ∈ repStabLie k H z ∧
    Comodule.differential (R := k) (H := H) (M := V) d y_e ∈ repOrbitTangent k H z}
  zero_mem' :=
    ⟨(repStabLie k H z).zero_mem, by rw [map_zero, LinearMap.zero_apply]; exact zero_mem _⟩
  add_mem' {d₁ d₂} h₁ h₂ :=
    ⟨(repStabLie k H z).add_mem h₁.1 h₂.1, by
      rw [map_add, LinearMap.add_apply]
      exact (repOrbitTangent k H z).add_mem h₁.2 h₂.2⟩
  smul_mem' c d h :=
    ⟨(repStabLie k H z).smul_mem c h.1, by
      rw [map_smul, LinearMap.smul_apply]
      exact (repOrbitTangent k H z).smul_mem c h.2⟩
  lie_mem' {d₁ d₂} h₁ h₂ :=
    ⟨(repStabLie k H z).lie_mem h₁.1 h₂.1, by
      rw [LieHom.map_lie, LieRing.of_associative_ring_bracket, LinearMap.sub_apply,
        mul_apply_eq_comp, mul_apply_eq_comp]
      exact (repOrbitTangent k H z).sub_mem
        (differential_mem_repOrbitTangent_of_mem_repStabLie h₁.1 h₂.2)
        (differential_mem_repOrbitTangent_of_mem_repStabLie h₂.1 h₁.2)⟩

/-- Membership characterization for `stabNormalSliceLie`. -/
theorem mem_stabNormalSliceLie_iff {k H : Type*} [CommRing k] [CommRing H] [HopfAlgebra k H]
    {V : Type*} [AddCommGroup V] [Module k V] [Comodule k H V]
    {z y_e : V} {d : HopfLieAlg k H} :
    d ∈ stabNormalSliceLie k H z y_e ↔
      d ∈ repStabLie k H z ∧
        Comodule.differential (R := k) (H := H) (M := V) d y_e ∈ repOrbitTangent k H z :=
  Iff.rfl

/-- Inclusion $\mathcal{H}_{\overline{y_e}} \subseteq \mathcal{G}_z$. -/
theorem stabNormalSliceLie_le_repStabLie (k H : Type*) [CommRing k] [CommRing H] [HopfAlgebra k H]
    {V : Type*} [AddCommGroup V] [Module k V] [Comodule k H V] (z y_e : V) :
    stabNormalSliceLie k H z y_e ≤ repStabLie k H z :=
  fun _ h ↦ h.1

/-- Central scalar cocharacter $\zeta : H \to k[T, T^{-1}]$ commuting with all $A$-points
of $G$ and acting on $V$ by $t \mapsto t^c \cdot \mathrm{id}_V$ for a nonzero weight
$c \in \mathbb{Z}$. -/
structure IsCentralScalarCocharacter (k : Type u) [CommRing k] (H : Type u) [CommRing H]
    [HopfAlgebra k H] (V : Type u) [AddCommGroup V] [Module k V] [Comodule k H V]
    (ζ : H →ₐc[k] LaurentPolynomial k) (c : ℤ) : Prop where
  c_ne_zero : c ≠ 0
  commute_points :
    ∀ {A : Type u} [CommRing A] [Algebra k A] (t : Aˣ) (g : WithConv (H →ₐ[k] A)),
      Commute (Cocharacter.pointsHom A ζ t) g
  act_eq :
    ∀ (t : kˣ) (v : V),
      Comodule.basePointsRepresentation (H := H) V (Cocharacter.pointsHom k ζ t) v =
        ((t ^ c : kˣ) : k) • v

/-- Linear extraction of the $t^i$-coefficient from a formal Laurent series over $k$. -/
private def laurentSeriesCoeffLM (k : Type*) [Field k] (i : ℤ) : LaurentSeries k →ₗ[k] k where
  toFun f := f.coeff i
  map_add' _ _ := HahnSeries.coeff_add
  map_smul' c f := by
    change (c • f).coeff i = c * f.coeff i
    rw [HahnSeries.coeff_smul, smul_eq_mul]

/-- Linear extraction of the $t^i$-coefficient from a formal Laurent-series vector in
$k((t)) \otimes_k V$. -/
def laurentCoeffVec (k V : Type*) [Field k] [AddCommGroup V] [Module k V] (i : ℤ) :
    LaurentSeries k ⊗[k] V →ₗ[k] V :=
  (TensorProduct.lid k V).toLinearMap ∘ₗ LinearMap.rTensor V (laurentSeriesCoeffLM k i)

@[simp]
theorem laurentCoeffVec_tmul {k V : Type*} [Field k] [AddCommGroup V] [Module k V]
    (i : ℤ) (f : LaurentSeries k) (v : V) :
    laurentCoeffVec k V i (f ⊗ₜ[k] v) = f.coeff i • v := by
  rw [laurentCoeffVec, LinearMap.comp_apply, LinearMap.rTensor_tmul]
  change (TensorProduct.lid k V) (f.coeff i ⊗ₜ[k] v) = f.coeff i • v
  exact TensorProduct.lid_tmul v (f.coeff i)

private def laurentSeriesAlgebraCoeffLM (k : Type*) [Field k] (i : ℤ) :
    let : Module k (LaurentSeries k) := Algebra.toModule
    LaurentSeries k →ₗ[k] k :=
  let : Module k (LaurentSeries k) := Algebra.toModule
  { toFun := fun f : LaurentSeries k ↦ f.coeff i
    map_add' := fun _ _ ↦ HahnSeries.coeff_add
    map_smul' := fun c f ↦ by
      change (algebraMap k (LaurentSeries k) c * f).coeff i = c * f.coeff i
      rw [LaurentSeries.algebraMap_apply, HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul,
        smul_eq_mul] }

/-- One-parameter family Laurent-series trajectory coefficient $v_i \in V$ of $\gamma(t) \cdot y$
for $\gamma \in G(k((t)))$. -/
def onePFTrajectoryCoeff (k H : Type*) [Field k] [CommRing H] [HopfAlgebra k H]
    {V : Type*} [AddCommGroup V] [Module k V] [Comodule k H V]
    (γ : WithConv (H →ₐ[k] LaurentSeries k)) (y : V) (i : ℤ) : V :=
  let : Module k (LaurentSeries k) := Algebra.toModule
  ((TensorProduct.lid k V).toLinearMap ∘ₗ
    LinearMap.rTensor V (laurentSeriesAlgebraCoeffLM k i))
      (Comodule.endOfPoint V γ.ofConv (1 ⊗ₜ[k] y))

/-- Standing 1-PF limit hypothesis $\gamma(t) \cdot y = z + t^e y_e + \cdots$ with leading term
$z \neq 0$, nontrivial normal-slice class $\overline{y_e} \neq 0$ (i.e. $y_e \notin
\mathcal{G} \cdot z$), and $e > 0$. -/
structure IsOnePFLimitWithTangent (k H : Type*) [Field k] [CommRing H] [HopfAlgebra k H]
    (V : Type*) [AddCommGroup V] [Module k V] [Comodule k H V]
    (γ : WithConv (H →ₐ[k] LaurentSeries k)) (y : V) (e : ℕ) (z y_e : V) : Prop where
  z_ne_zero : z ≠ 0
  ye_not_mem_tangent : y_e ∉ repOrbitTangent k H z
  pos_deg : 0 < e
  coeff_neg : ∀ i : ℤ, i < 0 → onePFTrajectoryCoeff k H γ y i = 0
  coeff_zero : onePFTrajectoryCoeff k H γ y 0 = z
  coeff_between : ∀ j : ℕ, 0 < j → j < e → onePFTrajectoryCoeff k H γ y j = 0
  coeff_deg : onePFTrajectoryCoeff k H γ y e = y_e

/-- Non-vanishing of the tangent-of-approach vector $y_e$ from
`ye_not_mem_tangent : y_e ∉ repOrbitTangent k H z`. -/
theorem IsOnePFLimitWithTangent.ye_ne_zero {k H : Type*} [Field k] [CommRing H] [HopfAlgebra k H]
    {V : Type*} [AddCommGroup V] [Module k V] [Comodule k H V]
    {γ : WithConv (H →ₐ[k] LaurentSeries k)} {y : V} {e : ℕ} {z y_e : V}
    (hlim : IsOnePFLimitWithTangent k H V γ y e z y_e) : y_e ≠ 0 :=
  fun h ↦ hlim.ye_not_mem_tangent (h ▸ (repOrbitTangent k H z).zero_mem)

/-- **Intermediate Orbit-Closure Variety Conjecture (instance predicate)**:
for a connected reductive algebraic group `H` acting faithfully on `V` with central scalar
character `ζ` and a one-parameter-family degeneration $y(t) = \gamma(t) y = z + t^e y_e + \cdots$
with $y_e \notin \mathcal{G} \cdot z$, whenever $\dim_k \mathcal{G}_y <
\dim_k (\mathcal{G}_z)_{\overline{y_e}} < \dim_k \mathcal{G}_z$, there exists an irreducible
Zariski-closed $G$-stable variety $W \subseteq V$ strictly between $\overline{O(z)}$ and
$\overline{O(y)}$ of Krull dimension
$\dim_k \mathcal{G} - \dim_k (\mathcal{G}_z)_{\overline{y_e}}$. -/
def IntermediateOrbitClosureConjectureFor
    (k : Type u) [Field k]
    (H : FiniteTypeCommHopfAlgCat.{u, u} k) (_hH : reductiveCommHopfAlgProperty k H)
    (V : Type u) [AddCommGroup V] [Module k V] [FiniteDimensional k V] [Comodule k H V]
    (_hV : Comodule.IsFaithful (k := k) (H := H) (V := V))
    (ζ : H →ₐc[k] LaurentPolynomial k) (c : ℤ)
    (_hZ : IsCentralScalarCocharacter k H V ζ c)
    (γ : WithConv (H →ₐ[k] LaurentSeries k)) (y z y_e : V) (e : ℕ)
    (_hlim : IsOnePFLimitWithTangent k H V γ y e z y_e) : Prop :=
  Module.finrank k (repStabLie k H y) < Module.finrank k (stabNormalSliceLie k H z y_e) →
    Module.finrank k (stabNormalSliceLie k H z y_e) < Module.finrank k (repStabLie k H z) →
    ∃ W : Set V,
      @IsClosed V (Module.zariskiTopology k V) W ∧
      @IsIrreducible V (Module.zariskiTopology k V) W ∧
      (∀ g : WithConv (H →ₐ[k] k), ∀ w ∈ W,
        Comodule.basePointsRepresentation (H := H) V g w ∈ W) ∧
      (repOrbitClosure k H z ⊂ W ∧ W ⊂ repOrbitClosure k H y) ∧
      ringKrullDim (SymmetricAlgebra k (Module.Dual k V) ⧸ repVanishingIdeal k W) =
        ((Module.finrank k (HopfLieAlg k H) -
          Module.finrank k (stabNormalSliceLie k H z y_e) : ℕ) : WithBot ℕ∞)

/-- Unfolding characterization for `IntermediateOrbitClosureConjectureFor`. -/
theorem intermediateOrbitClosureConjectureFor_iff
    (k : Type u) [Field k]
    (H : FiniteTypeCommHopfAlgCat.{u, u} k) (hH : reductiveCommHopfAlgProperty k H)
    (V : Type u) [AddCommGroup V] [Module k V] [FiniteDimensional k V] [Comodule k H V]
    (hV : Comodule.IsFaithful (k := k) (H := H) (V := V))
    (ζ : H →ₐc[k] LaurentPolynomial k) (c : ℤ)
    (hZ : IsCentralScalarCocharacter k H V ζ c)
    (γ : WithConv (H →ₐ[k] LaurentSeries k)) (y z y_e : V) (e : ℕ)
    (hlim : IsOnePFLimitWithTangent k H V γ y e z y_e) :
    IntermediateOrbitClosureConjectureFor k H hH V hV ζ c hZ γ y z y_e e hlim ↔
      (Module.finrank k (repStabLie k H y) < Module.finrank k (stabNormalSliceLie k H z y_e) →
        Module.finrank k (stabNormalSliceLie k H z y_e) < Module.finrank k (repStabLie k H z) →
        ∃ W : Set V,
          @IsClosed V (Module.zariskiTopology k V) W ∧
          @IsIrreducible V (Module.zariskiTopology k V) W ∧
          (∀ g : WithConv (H →ₐ[k] k), ∀ w ∈ W,
            Comodule.basePointsRepresentation (H := H) V g w ∈ W) ∧
          (repOrbitClosure k H z ⊂ W ∧ W ⊂ repOrbitClosure k H y) ∧
          ringKrullDim (SymmetricAlgebra k (Module.Dual k V) ⧸ repVanishingIdeal k W) =
            ((Module.finrank k (HopfLieAlg k H) -
              Module.finrank k (stabNormalSliceLie k H z y_e) : ℕ) : WithBot ℕ∞)) :=
  Iff.rfl

/-- **Intermediate Orbit-Closure Variety Conjecture**:
for every connected reductive linear algebraic group $G$ over an algebraically closed field $k$
of characteristic zero acting faithfully on a finite-dimensional $k$-vector space $V$ with a
nontrivial central scalar character $\zeta$, and every 1-PF degeneration
$y(t) = \gamma(t) y = z + t^e y_e + \cdots$ with $z \neq 0$ and $y_e \notin \mathcal{G} \cdot z$,
whenever $\dim_k \mathcal{G}_y < \dim_k (\mathcal{G}_z)_{\overline{y_e}} < \dim_k \mathcal{G}_z$
there exists an irreducible strictly intermediate closed $G$-variety
$\overline{O(z)} \subsetneq W \subsetneq \overline{O(y)}$ of dimension
$\dim_k \mathcal{G} - \dim_k (\mathcal{G}_z)_{\overline{y_e}}$. -/
def IntermediateOrbitClosureConjecture : Prop :=
  ∀ (k : Type u) [Field k] [IsAlgClosed k] [CharZero k]
    (H : FiniteTypeCommHopfAlgCat.{u, u} k) (hH : reductiveCommHopfAlgProperty k H)
    (V : Type u) [AddCommGroup V] [Module k V] [FiniteDimensional k V] [Comodule k H V]
    (hV : Comodule.IsFaithful (k := k) (H := H) (V := V))
    (ζ : H →ₐc[k] LaurentPolynomial k) (c : ℤ)
    (hZ : IsCentralScalarCocharacter k H V ζ c)
    (γ : WithConv (H →ₐ[k] LaurentSeries k)) (y z y_e : V) (e : ℕ)
    (hlim : IsOnePFLimitWithTangent k H V γ y e z y_e),
    IntermediateOrbitClosureConjectureFor k H hH V hV ζ c hZ γ y z y_e e hlim

/-- Unfolding characterization for `IntermediateOrbitClosureConjecture`. -/
theorem intermediateOrbitClosureConjecture_iff :
    IntermediateOrbitClosureConjecture.{u} ↔
      ∀ (k : Type u) [Field k] [IsAlgClosed k] [CharZero k]
        (H : FiniteTypeCommHopfAlgCat.{u, u} k) (hH : reductiveCommHopfAlgProperty k H)
        (V : Type u) [AddCommGroup V] [Module k V] [FiniteDimensional k V] [Comodule k H V]
        (hV : Comodule.IsFaithful (k := k) (H := H) (V := V))
        (ζ : H →ₐc[k] LaurentPolynomial k) (c : ℤ)
        (hZ : IsCentralScalarCocharacter k H V ζ c)
        (γ : WithConv (H →ₐ[k] LaurentSeries k)) (y z y_e : V) (e : ℕ)
        (hlim : IsOnePFLimitWithTangent k H V γ y e z y_e),
        IntermediateOrbitClosureConjectureFor k H hH V hV ζ c hZ γ y z y_e e hlim :=
  Iff.rfl

/-- Single-step extraction from `IntermediateOrbitClosureConjecture`: when
$\dim_k \mathcal{G}_y < \dim_k (\mathcal{G}_z)_{\overline{y_e}} < \dim_k \mathcal{G}_z$, the
conjecture furnishes an irreducible strict intermediate closed $G$-variety $W$ together with a
strictly positive drop in the remaining stabilizer gap
$\dim_k \mathcal{G}_z - \dim_k \mathcal{G}_y$. -/
theorem IntermediateOrbitClosureConjecture.exists_strictIntermediate_and_finrank_drop
    (hconj : IntermediateOrbitClosureConjecture.{u})
    (k : Type u) [Field k] [IsAlgClosed k] [CharZero k]
    (H : FiniteTypeCommHopfAlgCat.{u, u} k) (hH : reductiveCommHopfAlgProperty k H)
    (V : Type u) [AddCommGroup V] [Module k V] [FiniteDimensional k V] [Comodule k H V]
    (hV : Comodule.IsFaithful (k := k) (H := H) (V := V))
    (ζ : H →ₐc[k] LaurentPolynomial k) (c : ℤ)
    (hZ : IsCentralScalarCocharacter k H V ζ c)
    (γ : WithConv (H →ₐ[k] LaurentSeries k)) (y z y_e : V) (e : ℕ)
    (hlim : IsOnePFLimitWithTangent k H V γ y e z y_e)
    (hlt : Module.finrank k (repStabLie k H y) <
      Module.finrank k (stabNormalSliceLie k H z y_e))
    (hlt_z : Module.finrank k (stabNormalSliceLie k H z y_e) <
      Module.finrank k (repStabLie k H z)) :
    ∃ W : Set V,
      @IsClosed V (Module.zariskiTopology k V) W ∧
      @IsIrreducible V (Module.zariskiTopology k V) W ∧
      (∀ g : WithConv (H →ₐ[k] k), ∀ w ∈ W,
        Comodule.basePointsRepresentation (H := H) V g w ∈ W) ∧
      (repOrbitClosure k H z ⊂ W ∧ W ⊂ repOrbitClosure k H y) ∧
      ringKrullDim (SymmetricAlgebra k (Module.Dual k V) ⧸ repVanishingIdeal k W) =
        ((Module.finrank k (HopfLieAlg k H) -
          Module.finrank k (stabNormalSliceLie k H z y_e) : ℕ) : WithBot ℕ∞) ∧
      Module.finrank k (repStabLie k H z) -
          Module.finrank k (stabNormalSliceLie k H z y_e) <
        Module.finrank k (repStabLie k H z) - Module.finrank k (repStabLie k H y) := by
  obtain ⟨W, hcl, hirr, hstab, hsub, hdim⟩ :=
    hconj k H hH V hV ζ c hZ γ y z y_e e hlim hlt hlt_z
  exact ⟨W, hcl, hirr, hstab, hsub, hdim, by omega⟩

/-- **Finite-step descending tower from `IntermediateOrbitClosureConjecture`**:
given any transition rule producing a successor vector $y_{i+1} \in W_{i+1}$ from a non-tight
intermediate step (with strict dimension gain $\dim \mathcal{G}_{y_i} <
\dim (\mathcal{G}_z)_{\overline{y_{e,i}}} \le \dim \mathcal{G}_{y_{i+1}}$ and proper slice
stabilizer $\dim (\mathcal{G}_z)_{\overline{y_{e,i}}} < \dim \mathcal{G}_z$), induction on
$\dim_k \mathcal{G}_z - \dim_k \mathcal{G}_y$ under `IntermediateOrbitClosureConjecture` produces a
finite descending chain of irreducible closed $G$-stable varieties ending at a tight step (where
$\dim_k \mathcal{G}_{y_m} \ge \dim_k (\mathcal{G}_z)_{\overline{y_{e,m}}}$), of length $m$ at
most $\dim_k \mathcal{G}_z - \dim_k \mathcal{G}_y$. -/
theorem IntermediateOrbitClosureConjecture.exists_bounded_chain
    (hconj : IntermediateOrbitClosureConjecture.{u})
    (k : Type u) [Field k] [IsAlgClosed k] [CharZero k]
    (H : FiniteTypeCommHopfAlgCat.{u, u} k) (hH : reductiveCommHopfAlgProperty k H)
    (V : Type u) [AddCommGroup V] [Module k V] [FiniteDimensional k V] [Comodule k H V]
    (hV : Comodule.IsFaithful (k := k) (H := H) (V := V))
    (ζ : H →ₐc[k] LaurentPolynomial k) (c : ℤ)
    (hZ : IsCentralScalarCocharacter k H V ζ c) (z : V)
    (γOf : V → WithConv (H →ₐ[k] LaurentSeries k))
    (yeOf : V → V) (eOf : V → ℕ)
    (hlim : ∀ y : V, Module.finrank k (repStabLie k H y) ≤ Module.finrank k (repStabLie k H z) →
      IsOnePFLimitWithTangent k H V (γOf y) y (eOf y) z (yeOf y))
    (hproper : ∀ y : V,
      Module.finrank k (repStabLie k H y) <
        Module.finrank k (stabNormalSliceLie k H z (yeOf y)) →
      Module.finrank k (stabNormalSliceLie k H z (yeOf y)) <
        Module.finrank k (repStabLie k H z))
    (step : ∀ (y : V) (W : Set V),
      Module.finrank k (repStabLie k H y) <
        Module.finrank k (stabNormalSliceLie k H z (yeOf y)) →
      @IsClosed V (Module.zariskiTopology k V) W →
      @IsIrreducible V (Module.zariskiTopology k V) W →
      (∀ g : WithConv (H →ₐ[k] k), ∀ w ∈ W,
        Comodule.basePointsRepresentation (H := H) V g w ∈ W) →
      (repOrbitClosure k H z ⊂ W ∧ W ⊂ repOrbitClosure k H y) →
      ∃ y' ∈ W,
        repOrbitClosure k H y' = W ∧
        Module.finrank k (stabNormalSliceLie k H z (yeOf y)) ≤
          Module.finrank k (repStabLie k H y') ∧
        Module.finrank k (repStabLie k H y') ≤ Module.finrank k (repStabLie k H z))
    (y₀ : V) (hle₀ : Module.finrank k (repStabLie k H y₀) ≤ Module.finrank k (repStabLie k H z)) :
    ∃ (m : ℕ) (ys : Fin (m + 1) → V) (Ws : Fin (m + 1) → Set V),
      m ≤ Module.finrank k (repStabLie k H z) - Module.finrank k (repStabLie k H y₀) ∧
      ys 0 = y₀ ∧
      Ws 0 = repOrbitClosure k H y₀ ∧
      (∀ i : Fin m,
        @IsClosed V (Module.zariskiTopology k V) (Ws i.succ) ∧
        @IsIrreducible V (Module.zariskiTopology k V) (Ws i.succ) ∧
        (∀ g : WithConv (H →ₐ[k] k), ∀ w ∈ Ws i.succ,
          Comodule.basePointsRepresentation (H := H) V g w ∈ Ws i.succ) ∧
        repOrbitClosure k H z ⊂ Ws i.succ ∧
        Ws i.succ ⊂ Ws i.castSucc ∧
        Ws i.succ = repOrbitClosure k H (ys i.succ)) ∧
      ¬ Module.finrank k (repStabLie k H (ys (Fin.last m))) <
        Module.finrank k (stabNormalSliceLie k H z (yeOf (ys (Fin.last m)))) := by
  have haux : ∀ (gap : ℕ) (y : V),
      Module.finrank k (repStabLie k H z) - Module.finrank k (repStabLie k H y) ≤ gap →
      Module.finrank k (repStabLie k H y) ≤ Module.finrank k (repStabLie k H z) →
      ∃ (m : ℕ) (ys : Fin (m + 1) → V) (Ws : Fin (m + 1) → Set V),
        m ≤ Module.finrank k (repStabLie k H z) - Module.finrank k (repStabLie k H y) ∧
        ys 0 = y ∧
        Ws 0 = repOrbitClosure k H y ∧
        (∀ i : Fin m,
          @IsClosed V (Module.zariskiTopology k V) (Ws i.succ) ∧
          @IsIrreducible V (Module.zariskiTopology k V) (Ws i.succ) ∧
          (∀ g : WithConv (H →ₐ[k] k), ∀ w ∈ Ws i.succ,
            Comodule.basePointsRepresentation (H := H) V g w ∈ Ws i.succ) ∧
          repOrbitClosure k H z ⊂ Ws i.succ ∧
          Ws i.succ ⊂ Ws i.castSucc ∧
          Ws i.succ = repOrbitClosure k H (ys i.succ)) ∧
        ¬ Module.finrank k (repStabLie k H (ys (Fin.last m))) <
          Module.finrank k (stabNormalSliceLie k H z (yeOf (ys (Fin.last m)))) := by
    intro gap
    induction gap with
    | zero =>
      intro y hgap hle
      have : Algebra.FiniteType k H.obj := H.finiteType
      have hfinite : FiniteDimensional k (HopfLieAlg k H) := inferInstance
      have hle_z :
          Module.finrank k (stabNormalSliceLie k H z (yeOf y)) ≤
            Module.finrank k (repStabLie k H z) :=
        Submodule.finrank_mono
          ((LieSubalgebra.toSubmodule_le_toSubmodule _ _).2
            (stabNormalSliceLie_le_repStabLie k H z (yeOf y)))
      refine ⟨0, fun _ ↦ y, fun _ ↦ repOrbitClosure k H y, Nat.zero_le _, rfl, rfl,
        fun i ↦ Fin.elim0 i, ?_⟩
      change ¬ Module.finrank k (repStabLie k H y) <
        Module.finrank k (stabNormalSliceLie k H z (yeOf y))
      omega
    | succ gap ih =>
      intro y hgap hle
      by_cases hlt :
          Module.finrank k (repStabLie k H y) <
            Module.finrank k (stabNormalSliceLie k H z (yeOf y))
      · obtain ⟨W, hWcl, hWirr, hWstab, ⟨hWz, hWy⟩, _, hdrop⟩ :=
          hconj.exists_strictIntermediate_and_finrank_drop
            k H hH V hV ζ c hZ (γOf y) y z (yeOf y) (eOf y) (hlim y hle) hlt (hproper y hlt)
        obtain ⟨y', _, hy'W, hy'ge, hy'le⟩ := step y W hlt hWcl hWirr hWstab ⟨hWz, hWy⟩
        have hgap' : Module.finrank k (repStabLie k H z) -
            Module.finrank k (repStabLie k H y') ≤ gap := by
          have : Module.finrank k (repStabLie k H y) <
              Module.finrank k (repStabLie k H y') := lt_of_lt_of_le hlt hy'ge
          omega
        obtain ⟨m, ys, Ws, hm_le, hys0, hWs0, hchain, hlast⟩ := ih y' hgap' hy'le
        refine ⟨m + 1, Fin.cons y ys, Fin.cons (repOrbitClosure k H y) Ws, ?_,
          rfl, rfl, fun i ↦ ?_, hlast⟩
        · have : Module.finrank k (repStabLie k H y) <
              Module.finrank k (repStabLie k H y') := lt_of_lt_of_le hlt hy'ge
          omega
        · refine Fin.cases ?_ (fun j ↦ ?_) i
          · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
            · simpa [Fin.cons_succ, hWs0, hy'W] using hWcl
            · simpa [Fin.cons_succ, hWs0, hy'W] using hWirr
            · intro g w hw
              simp only [Fin.cons_succ, hWs0, hy'W] at hw ⊢
              exact hWstab g w hw
            · simpa [Fin.cons_succ, hWs0, hy'W] using hWz
            · simpa [Fin.cons_succ, Fin.castSucc_zero, Fin.cons_zero, hWs0, hy'W] using hWy
            · simp [hWs0, hy'W, hys0]
          · simpa [Fin.cons_succ, Fin.castSucc_succ] using hchain j
      · exact ⟨0, fun _ ↦ y, fun _ ↦ repOrbitClosure k H y, Nat.zero_le _, rfl, rfl,
          fun i ↦ Fin.elim0 i, hlt⟩
  exact haux (Module.finrank k (repStabLie k H z) - Module.finrank k (repStabLie k H y₀))
    y₀ le_rfl hle₀

end IntermediateOrbitClosure

section LeviStableCoLimitAlignment

attribute [local instance 100] LieRing.ofAssociativeRing

/-- Canonical inclusion $Y = k^r \hookrightarrow X = k^{r+s}$ onto the first $r$ coordinates. -/
def splitInclusion (k : Type*) [Field k] (r s : ℕ) : (Fin r → k) →ₗ[k] (Fin (r + s) → k) where
  toFun v i := Fin.addCases v (fun _ ↦ 0) i
  map_add' u v := by
    ext i
    refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) i
    · simp [Fin.addCases]
    · simp [Fin.addCases]
  map_smul' c v := by
    ext i
    refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) i
    · simp [Fin.addCases]
    · simp [Fin.addCases]

/-- Canonical projection $X = k^{r+s} \twoheadrightarrow Y = k^r$ onto the first $r$ coordinates. -/
def splitProjection (k : Type*) [Field k] (r s : ℕ) : (Fin (r + s) → k) →ₗ[k] (Fin r → k) where
  toFun x i := x (Fin.castAdd s i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
theorem splitProjection_comp_splitInclusion (k : Type*) [Field k] (r s : ℕ) :
    (splitProjection k r s).comp (splitInclusion k r s) = LinearMap.id := by
  ext v i
  simp [splitProjection, splitInclusion, Fin.addCases]

/-- Restriction of a homogeneous degree-$n$ form on $X = k^{r+s}$ along $Y \hookrightarrow X$ to
$\mathrm{Sym}^n(Y^*)$ (the degree-$0$ leading term under the weight cocharacter $(0^r, 1^s)$). -/
def splitRestrictForm (k : Type*) [Field k] (r s n : ℕ)
    (f : TauCeti.SymmetricAlgebra.homogeneousSubmodule k
      (Module.Dual k (Fin (r + s) → k)) n) :
    TauCeti.SymmetricAlgebra.homogeneousSubmodule k (Module.Dual k (Fin r → k)) n :=
  ⟨SymmetricAlgebra.map k (splitInclusion k r s).dualMap f.1,
    TauCeti.SymmetricAlgebra.map_mem_homogeneousSubmodule _ f.2⟩

/-- Lift of a homogeneous degree-$n$ form on $Y = k^r$ along the projection
$X = k^{r+s} \twoheadrightarrow Y$ to $\mathrm{Sym}^n(X^*)$. -/
def splitLiftForm (k : Type*) [Field k] (r s n : ℕ)
    (h : TauCeti.SymmetricAlgebra.homogeneousSubmodule k (Module.Dual k (Fin r → k)) n) :
    TauCeti.SymmetricAlgebra.homogeneousSubmodule k
      (Module.Dual k (Fin (r + s) → k)) n :=
  ⟨SymmetricAlgebra.map k (splitProjection k r s).dualMap h.1,
    TauCeti.SymmetricAlgebra.map_mem_homogeneousSubmodule _ h.2⟩

/-- Contragredient action of $g \in GL(m, k)$ on homogeneous degree-$n$ forms
$\mathrm{Sym}^n((k^m)^*)$. -/
def glFormAction (k : Type*) [Field k] {m n : ℕ} (g : Matrix.GeneralLinearGroup (Fin m) k)
    (f : TauCeti.SymmetricAlgebra.homogeneousSubmodule k (Module.Dual k (Fin m → k)) n) :
    TauCeti.SymmetricAlgebra.homogeneousSubmodule k (Module.Dual k (Fin m → k)) n :=
  ⟨SymmetricAlgebra.map k
      (Matrix.GeneralLinearGroup.toLin g)⁻¹.toLinearEquiv.dualMap.toLinearMap f.1,
    TauCeti.SymmetricAlgebra.map_mem_homogeneousSubmodule _ f.2⟩

/-- Contragredient action of $SL(m, k)$ on $\mathrm{Sym}^n((k^m)^*)$ obtained by restricting
`glFormAction` along `Matrix.SpecialLinearGroup.toGL`. -/
def slSubFormAction (k : Type*) [Field k] {m n : ℕ} (g : Matrix.SpecialLinearGroup (Fin m) k)
    (f : TauCeti.SymmetricAlgebra.homogeneousSubmodule k (Module.Dual k (Fin m → k)) n) :
    TauCeti.SymmetricAlgebra.homogeneousSubmodule k (Module.Dual k (Fin m → k)) n :=
  glFormAction k (Matrix.SpecialLinearGroup.toGL g) f

/-- Infinitesimal contragredient action of $\mathfrak{a} \in \mathfrak{gl}(V)$ on
$\mathrm{Sym}_k(V^*)$, induced by `-a.dualMap` via `SymmetricAlgebra.derivationOfEnd`. -/
def derivEndSymmetricDual (k : Type*) [Field k] (V : Type*) [AddCommGroup V] [Module k V]
    (a : Module.End k V) :
    Derivation k (SymmetricAlgebra k (Module.Dual k V))
      (SymmetricAlgebra k (Module.Dual k V)) :=
  SymmetricAlgebra.derivationOfEnd k (Module.Dual k V) (-a.dualMap)

/-- Characterization of `derivEndSymmetricDual` on linear generators $\iota(\varphi)$. -/
@[simp]
theorem derivEndSymmetricDual_ι (k : Type*) [Field k] (V : Type*) [AddCommGroup V] [Module k V]
    (a : Module.End k V) (φ : Module.Dual k V) :
    derivEndSymmetricDual k V a (SymmetricAlgebra.ι k (Module.Dual k V) φ) =
      SymmetricAlgebra.ι k (Module.Dual k V) (-a.dualMap φ) := by
  rw [derivEndSymmetricDual, SymmetricAlgebra.derivationOfEnd_ι, LinearMap.neg_apply]

/-- **Levi-Stable Co-Limit Alignment Conjecture (instance predicate)**:
for $X = k^{r+s}$, $Y = k^r$ ($r \ge 2$, $s \ge 1$), and a homogeneous degree-$n$ ($n \ge 2$)
form $f \in \mathrm{Sym}^n(X^*)$ with non-vanishing leading $Y$-restriction
$f_0 \in \mathrm{Sym}^n(Y^*)$, if:
1. $f_0$ has Zariski-closed $SL(Y)$-orbit in $\mathrm{Sym}^n(Y^*)$,
2. $f_0$ is characterized up to scalar by its $GL(Y)$-stabilizer and annihilated by a nonzero
   semisimple endomorphism $\mathfrak{k}_Y \in \mathfrak{gl}(Y)$, and
3. $f$ is characterized up to scalar by its $GL(X)$-stabilizer and annihilated by a nonzero
   semisimple endomorphism $\mathfrak{k}_X \in \mathfrak{gl}(X)$,
then there exist $g \in GL(X)$ and a nonzero semisimple endomorphism
$\mathfrak{k} \in \mathfrak{gl}(X)$ annihilating both the lifted form
$\widetilde{f_0} \in \mathrm{Sym}^n(X^*)$ and the conjugate $g \cdot f$. -/
def LeviStableCoLimitAlignmentConjectureFor
    (k : Type u) [Field k] (r s n : ℕ)
    (f : TauCeti.SymmetricAlgebra.homogeneousSubmodule k
      (Module.Dual k (Fin (r + s) → k)) n) :
    Prop :=
  let f0 := splitRestrictForm k r s n f
  2 ≤ r → 0 < s → 2 ≤ n → f0 ≠ 0 →
    @IsClosed
        (TauCeti.SymmetricAlgebra.homogeneousSubmodule k (Module.Dual k (Fin r → k)) n)
        (Module.zariskiTopology k
          (TauCeti.SymmetricAlgebra.homogeneousSubmodule k (Module.Dual k (Fin r → k)) n))
        (Set.range fun u : Matrix.SpecialLinearGroup (Fin r) k ↦ slSubFormAction k u f0) →
      (∀ h : TauCeti.SymmetricAlgebra.homogeneousSubmodule k (Module.Dual k (Fin r → k)) n,
        (∀ u : Matrix.GeneralLinearGroup (Fin r) k,
          glFormAction k u h = h ↔ glFormAction k u f0 = f0) →
        ∃ c : k, h = c • f0) →
      (∃ kY : Module.End k (Fin r → k),
        kY ≠ 0 ∧ Module.End.IsSemisimple kY ∧
        derivEndSymmetricDual k (Fin r → k) kY f0.1 = 0) →
      (∀ h : TauCeti.SymmetricAlgebra.homogeneousSubmodule k
          (Module.Dual k (Fin (r + s) → k)) n,
        (∀ u : Matrix.GeneralLinearGroup (Fin (r + s)) k,
          glFormAction k u h = h ↔ glFormAction k u f = f) →
        ∃ c : k, h = c • f) →
      (∃ kF : Module.End k (Fin (r + s) → k),
        kF ≠ 0 ∧ Module.End.IsSemisimple kF ∧
        derivEndSymmetricDual k (Fin (r + s) → k) kF f.1 = 0) →
      ∃ (g : Matrix.GeneralLinearGroup (Fin (r + s)) k)
        (kEl : Module.End k (Fin (r + s) → k)),
        kEl ≠ 0 ∧
        Module.End.IsSemisimple kEl ∧
        derivEndSymmetricDual k (Fin (r + s) → k) kEl (splitLiftForm k r s n f0).1 = 0 ∧
        derivEndSymmetricDual k (Fin (r + s) → k) kEl (glFormAction k g f).1 = 0

/-- Unfolding characterization for `LeviStableCoLimitAlignmentConjectureFor`. -/
theorem leviStableCoLimitAlignmentConjectureFor_iff
    (k : Type u) [Field k] (r s n : ℕ)
    (f : TauCeti.SymmetricAlgebra.homogeneousSubmodule k
      (Module.Dual k (Fin (r + s) → k)) n) :
    LeviStableCoLimitAlignmentConjectureFor k r s n f ↔
      (let f0 := splitRestrictForm k r s n f
      2 ≤ r → 0 < s → 2 ≤ n → f0 ≠ 0 →
        @IsClosed
            (TauCeti.SymmetricAlgebra.homogeneousSubmodule k (Module.Dual k (Fin r → k)) n)
            (Module.zariskiTopology k
              (TauCeti.SymmetricAlgebra.homogeneousSubmodule k
                (Module.Dual k (Fin r → k)) n))
            (Set.range fun u : Matrix.SpecialLinearGroup (Fin r) k ↦
              slSubFormAction k u f0) →
          (∀ h : TauCeti.SymmetricAlgebra.homogeneousSubmodule k
              (Module.Dual k (Fin r → k)) n,
            (∀ u : Matrix.GeneralLinearGroup (Fin r) k,
              glFormAction k u h = h ↔ glFormAction k u f0 = f0) →
            ∃ c : k, h = c • f0) →
          (∃ kY : Module.End k (Fin r → k),
            kY ≠ 0 ∧ Module.End.IsSemisimple kY ∧
            derivEndSymmetricDual k (Fin r → k) kY f0.1 = 0) →
          (∀ h : TauCeti.SymmetricAlgebra.homogeneousSubmodule k
              (Module.Dual k (Fin (r + s) → k)) n,
            (∀ u : Matrix.GeneralLinearGroup (Fin (r + s)) k,
              glFormAction k u h = h ↔ glFormAction k u f = f) →
            ∃ c : k, h = c • f) →
          (∃ kF : Module.End k (Fin (r + s) → k),
            kF ≠ 0 ∧ Module.End.IsSemisimple kF ∧
            derivEndSymmetricDual k (Fin (r + s) → k) kF f.1 = 0) →
          ∃ (g : Matrix.GeneralLinearGroup (Fin (r + s)) k)
            (kEl : Module.End k (Fin (r + s) → k)),
            kEl ≠ 0 ∧
            Module.End.IsSemisimple kEl ∧
            derivEndSymmetricDual k (Fin (r + s) → k) kEl (splitLiftForm k r s n f0).1 = 0 ∧
            derivEndSymmetricDual k (Fin (r + s) → k) kEl (glFormAction k g f).1 = 0) :=
  Iff.rfl

/-- **Levi-Stable Co-Limit Alignment Conjecture**:
for every algebraically closed field $k$ of characteristic zero, $r \ge 2$, $s \ge 1$, $n \ge 2$,
and homogeneous degree-$n$ form $f \in \mathrm{Sym}^n((k^{r+s})^*)$ satisfying the stabilizer
characterization and non-degeneracy hypotheses for $f$ and its restriction $f_0$ to $k^r$, there
exists an alignment $(g, \mathfrak{k})$ between $\widetilde{f_0}$ and $g \cdot f$. -/
def LeviStableCoLimitAlignmentConjecture : Prop :=
  ∀ (k : Type u) [Field k] [IsAlgClosed k] [CharZero k] (r s n : ℕ)
    (f : TauCeti.SymmetricAlgebra.homogeneousSubmodule k
      (Module.Dual k (Fin (r + s) → k)) n),
    LeviStableCoLimitAlignmentConjectureFor k r s n f

/-- Unfolding characterization for `LeviStableCoLimitAlignmentConjecture`. -/
theorem leviStableCoLimitAlignmentConjecture_iff :
    LeviStableCoLimitAlignmentConjecture.{u} ↔
      ∀ (k : Type u) [Field k] [IsAlgClosed k] [CharZero k] (r s n : ℕ)
        (f : TauCeti.SymmetricAlgebra.homogeneousSubmodule k
          (Module.Dual k (Fin (r + s) → k)) n),
        LeviStableCoLimitAlignmentConjectureFor k r s n f :=
  Iff.rfl

private theorem glFormAction_one (k : Type*) [Field k] {m n : ℕ}
    (f : TauCeti.SymmetricAlgebra.homogeneousSubmodule k (Module.Dual k (Fin m → k)) n) :
    glFormAction k 1 f = f := by
  apply Subtype.ext
  dsimp [glFormAction]
  have h1 :
      (Matrix.GeneralLinearGroup.toLin
        (1 : Matrix.GeneralLinearGroup (Fin m) k))⁻¹.toLinearEquiv.dualMap.toLinearMap =
        LinearMap.id := by
    ext φ v
    simp
  rw [h1, SymmetricAlgebra.map_id]
  rfl

private theorem derivEndSymmetricDual_map_dualMap
    (k : Type*) [Field k] {V W : Type*} [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W]
    (π : V →ₗ[k] W) {aV : Module.End k V} {aW : Module.End k W}
    (hcomm : π ∘ₗ aV = aW ∘ₗ π) (p : SymmetricAlgebra k (Module.Dual k W)) :
    SymmetricAlgebra.map k π.dualMap (derivEndSymmetricDual k W aW p) =
      derivEndSymmetricDual k V aV (SymmetricAlgebra.map k π.dualMap p) := by
  rw [derivEndSymmetricDual, derivEndSymmetricDual]
  apply SymmetricAlgebra.map_apply_derivationOfEnd
  ext φ x
  have hx := LinearMap.congr_fun hcomm x
  simp only [LinearMap.comp_apply, LinearMap.neg_apply, LinearMap.dualMap_apply]
  exact congrArg (fun y ↦ -φ y) hx.symm

/-- **Unconditional Levi-semisimple alignment theorem**: whenever $f$ is annihilated by a nonzero
semisimple endomorphism $\mathfrak{k}$ lying in the Levi subalgebra of the split cocharacter
(i.e. intertwining both the inclusion $Y \hookrightarrow X$ and the projection
$X \twoheadrightarrow Y$ with an endomorphism $\mathfrak{k}_Y \in \mathfrak{gl}(Y)$),
$\mathfrak{k}$ also annihilates the lifted leading form $f_0$, so
`LeviStableCoLimitAlignmentConjectureFor` holds unconditionally with $g = 1$ under standard
Lean axioms. -/
theorem leviStableCoLimitAlignmentConjectureFor_of_levi_semisimple
    (k : Type u) [Field k] (r s n : ℕ)
    (f : TauCeti.SymmetricAlgebra.homogeneousSubmodule k
      (Module.Dual k (Fin (r + s) → k)) n)
    (kEl : Module.End k (Fin (r + s) → k)) (kY : Module.End k (Fin r → k))
    (hkne : kEl ≠ 0) (hkss : Module.End.IsSemisimple kEl)
    (hinter_incl : kEl ∘ₗ splitInclusion k r s = splitInclusion k r s ∘ₗ kY)
    (hinter_proj : splitProjection k r s ∘ₗ kEl = kY ∘ₗ splitProjection k r s)
    (hann : derivEndSymmetricDual k (Fin (r + s) → k) kEl f.1 = 0) :
    LeviStableCoLimitAlignmentConjectureFor k r s n f := by
  intro _ _ _ _ _ _ _ _ _
  refine ⟨1, kEl, hkne, hkss, ?_, ?_⟩
  · have hstep1 :
        derivEndSymmetricDual k (Fin r → k) kY (splitRestrictForm k r s n f).1 = 0 := by
      change derivEndSymmetricDual k (Fin r → k) kY
        (SymmetricAlgebra.map k (splitInclusion k r s).dualMap f.1) = 0
      rw [← derivEndSymmetricDual_map_dualMap k (splitInclusion k r s) hinter_incl.symm f.1,
        hann, map_zero]
    change derivEndSymmetricDual k (Fin (r + s) → k) kEl
      (SymmetricAlgebra.map k (splitProjection k r s).dualMap
        (splitRestrictForm k r s n f).1) = 0
    rw [← derivEndSymmetricDual_map_dualMap k (splitProjection k r s) hinter_proj, hstep1,
      map_zero]
  · rw [glFormAction_one, hann]

/-- **Unconditional Levi-semisimple alignment theorem (self-stabilizing $Y$-action form)**:
if $f$ is annihilated by a nonzero semisimple endomorphism $\mathfrak{k}$ commuting with the
coordinate block projection $(v, w) \mapsto (v, 0)$, then
`LeviStableCoLimitAlignmentConjectureFor` holds unconditionally with $g = 1$. -/
theorem leviStableCoLimitAlignmentConjectureFor_of_levi_semisimple_self
    (k : Type u) [Field k] (r s n : ℕ)
    (f : TauCeti.SymmetricAlgebra.homogeneousSubmodule k
      (Module.Dual k (Fin (r + s) → k)) n)
    (kEl : Module.End k (Fin (r + s) → k))
    (hkne : kEl ≠ 0) (hkss : Module.End.IsSemisimple kEl)
    (hblock_incl : kEl ∘ₗ splitInclusion k r s =
      splitInclusion k r s ∘ₗ (splitProjection k r s ∘ₗ kEl ∘ₗ splitInclusion k r s))
    (hblock_proj : splitProjection k r s ∘ₗ kEl =
      (splitProjection k r s ∘ₗ kEl ∘ₗ splitInclusion k r s) ∘ₗ splitProjection k r s)
    (hann : derivEndSymmetricDual k (Fin (r + s) → k) kEl f.1 = 0) :
    LeviStableCoLimitAlignmentConjectureFor k r s n f :=
  leviStableCoLimitAlignmentConjectureFor_of_levi_semisimple k r s n f kEl
    (splitProjection k r s ∘ₗ kEl ∘ₗ splitInclusion k r s) hkne hkss hblock_incl hblock_proj hann

end LeviStableCoLimitAlignment

end

end PaperLib.AlgebraicGeometry
