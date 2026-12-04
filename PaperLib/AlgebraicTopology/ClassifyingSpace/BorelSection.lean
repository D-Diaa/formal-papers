/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicTopology.ClassifyingSpace.HomotopyQuotient
public import PaperLib.AlgebraicTopology.Cohomology.ModTwoRing

/-!
# Borel Equivariant Section Lifts, Pullback Factorization, and Mapping-Space Fixed Points

For a group homomorphism $\varphi : G \to^* H$, a $\varphi$-equivariant continuous map
$f : C(X, Y)$, and a $G$-fixed point $x_0 \in X^G$, composing the induced Borel map
$f_{h\varphi} : X_{hG} \to Y_{hH}$ with the fixed-point section $s_{x_0} : BG \to X_{hG}$
produces a continuous lift `PaperLib.AlgebraicTopology.ClassifyingSpace.homotopyQuotientFixedLift`
of $B\varphi : BG \to BH$ along $p_{H, Y} : Y_{hH} \to BH$.

This module establishes, unconditionally under standard Lean axioms:

1. **Borel equivariant section lifts**: strict commutativity of the classifying square
   $p_{H, Y} \circ \Lambda_{\varphi, f, x_0} = B\varphi$ (`homotopyQuotientProj_comp_fixedLift`),
   orbit-representative evaluation (`homotopyQuotientFixedLift_proj`), and basepoint preservation
   (`homotopyQuotientFixedLift_basepoint`).
2. **Pullback factorization and cohomology-isomorphism descent**:
   - Degreewise transfer of injectivity, surjectivity, and bijectivity from
     `TopCat.singularCohomologyMap` to `TopCat.singularCohomologyRingMap`
     (`singularCohomologyRingMap_bijective_of_degreewise`).
   - Degreewise and graded-ring pullback factorization for both `homotopyQuotientFixedLift` and
     arbitrary homotopy-commutative sections $s : BG \to Y_{hH}$ satisfying
     $p_{H, Y} \circ s \simeq B\varphi$.
   - Non-vanishing descent along any map $\beta : Z \to Y_{hH}$ inducing an injection on
     cohomology with $p_{H, Y} \circ \beta \simeq \eta$.
3. **Constant-map fixed points**: any monoid action on a mapping space $C(M, Z)$ acting pointwise
   by domain evaluation fixes every constant map `ContinuousMap.const M z`
   (`const_mem_fixedPoints_of_precomp`).

## Main definitions

* `PaperLib.AlgebraicTopology.ClassifyingSpace.homotopyQuotientFixedLift`: the Borel equivariant
  section lift $f_{h\varphi} \circ s_{x_0} \colon BG \to Y_{hH}$.

## Main results

* `PaperLib.AlgebraicTopology.ClassifyingSpace.homotopyQuotientFixedLift_def`,
  `PaperLib.AlgebraicTopology.ClassifyingSpace.homotopyQuotientFixedLift_apply`,
  `PaperLib.AlgebraicTopology.ClassifyingSpace.homotopyQuotientFixedLift_proj`,
  `PaperLib.AlgebraicTopology.ClassifyingSpace.homotopyQuotientFixedLift_basepoint`,
  `PaperLib.AlgebraicTopology.ClassifyingSpace.homotopyQuotientProj_fixedLift`,
  `PaperLib.AlgebraicTopology.ClassifyingSpace.homotopyQuotientProj_comp_fixedLift`
* `PaperLib.AlgebraicTopology.ClassifyingSpace.singularCohomologyRingMap_injective_of_degreewise`,
  `PaperLib.AlgebraicTopology.ClassifyingSpace.singularCohomologyRingMap_surjective_of_degreewise`,
  `PaperLib.AlgebraicTopology.ClassifyingSpace.singularCohomologyRingMap_bijective_of_degreewise`
* `PaperLib.AlgebraicTopology.ClassifyingSpace.singularCohomologyMap_homotopicLift_comp_proj`,
  `PaperLib.AlgebraicTopology.ClassifyingSpace.singularCohomologyMap_fixedLift_comp_proj`,
  `PaperLib.AlgebraicTopology.ClassifyingSpace.singularCohomologyRingMap_homotopicLift_comp_proj`,
  `PaperLib.AlgebraicTopology.ClassifyingSpace.singularCohomologyRingMap_fixedLift_comp_proj`
* `PaperLib.AlgebraicTopology.ClassifyingSpace.singularCohomologyMap_eq_comp_of_homotopic`,
  `PaperLib.AlgebraicTopology.ClassifyingSpace.singularCohomologyRingMap_eq_comp_of_homotopic`,
  `PaperLib.AlgebraicTopology.ClassifyingSpace.singularCohomologyMap_ne_zero_of_homotopicLift`,
  `PaperLib.AlgebraicTopology.ClassifyingSpace.singularCohomologyMap_ne_zero_of_fixedLift`,
  `PaperLib.AlgebraicTopology.ClassifyingSpace.singularCohomologyRingMap_ne_zero_of_homotopicLift`,
  `PaperLib.AlgebraicTopology.ClassifyingSpace.singularCohomologyRingMap_ne_zero_of_fixedLift`
* `PaperLib.AlgebraicTopology.ClassifyingSpace.const_mem_fixedPoints_of_precomp`

## References

* [A. Hatcher, *Algebraic topology*][hatcher02] (2002), Cambridge: Cambridge University Press,
  Ch. 1, §1.B and Ch. 3, §§3.1–3.2, ISBN 0-521-79540-0, Zbl 1044.55001.
* J. Milnor, *Construction of universal bundles, II*, Ann. of Math. **63** (1956), 430–436.
* A. Borel, *Seminar on Transformation Groups*, Ann. of Math. Stud. **46**, Princeton University
  Press, 1960.

## Tags

classifying space, Borel construction, homotopy quotient, singular cohomology, fixed point
-/

public section

namespace PaperLib.AlgebraicTopology.ClassifyingSpace

open CategoryTheory Limits TauCeti Topology
open scoped ContinuousMap

noncomputable section

/-! ### Section 1: Borel equivariant section lifts -/

section FixedLift

variable {G H X Y : Type*} [Group G] [Group H] [TopologicalSpace X] [TopologicalSpace Y]
  [MulAction G X] [MulAction H Y]

/-- Given a group homomorphism `φ : G →* H`, a `φ`-equivariant continuous map `f : C(X, Y)`, and
a `G`-fixed point `x₀ ∈ MulAction.fixedPoints G X`, the **Borel equivariant section lift**
`classifyingSpace G → homotopyQuotient H Y` obtained by composing `homotopyQuotientMap φ f hf`
with `homotopyQuotientSection hx₀`. -/
def homotopyQuotientFixedLift (φ : G →* H) (f : C(X, Y))
    (hf : ∀ (g : G) (x : X), f (g • x) = φ g • f x) {x₀ : X}
    (hx₀ : x₀ ∈ MulAction.fixedPoints G X) :
    C(classifyingSpace G, homotopyQuotient H Y) :=
  (homotopyQuotientMap φ f hf).comp (homotopyQuotientSection hx₀)

/-- Defining expression for `homotopyQuotientFixedLift`. -/
theorem homotopyQuotientFixedLift_def (φ : G →* H) (f : C(X, Y))
    (hf : ∀ (g : G) (x : X), f (g • x) = φ g • f x) {x₀ : X}
    (hx₀ : x₀ ∈ MulAction.fixedPoints G X) :
    homotopyQuotientFixedLift φ f hf hx₀ =
      (homotopyQuotientMap φ f hf).comp (homotopyQuotientSection hx₀) := by
  rfl

/-- Pointwise evaluation of `homotopyQuotientFixedLift`. -/
@[grind =]
theorem homotopyQuotientFixedLift_apply (φ : G →* H) (f : C(X, Y))
    (hf : ∀ (g : G) (x : X), f (g • x) = φ g • f x) {x₀ : X}
    (hx₀ : x₀ ∈ MulAction.fixedPoints G X) (b : classifyingSpace G) :
    homotopyQuotientFixedLift φ f hf hx₀ b =
      homotopyQuotientMap φ f hf (homotopyQuotientSection hx₀ b) := by
  rfl

/-- Evaluating `homotopyQuotientFixedLift` on `classifyingSpaceProj G e` yields
`[Eφ(e), f(x₀)]_H`. -/
@[simp, grind =]
theorem homotopyQuotientFixedLift_proj (φ : G →* H) (f : C(X, Y))
    (hf : ∀ (g : G) (x : X), f (g • x) = φ g • f x) {x₀ : X}
    (hx₀ : x₀ ∈ MulAction.fixedPoints G X) (e : universalGSpace G) :
    homotopyQuotientFixedLift φ f hf hx₀ (classifyingSpaceProj G e) =
      homotopyQuotientMk H (φ.universalGSpaceMap e) (f x₀) := by
  rw [homotopyQuotientFixedLift_apply, homotopyQuotientSection_proj, homotopyQuotientMap_mk]

/-- `homotopyQuotientFixedLift` sends `classifyingSpaceBasepoint G` to
`homotopyQuotientFiberIncl H Y (f x₀)`. -/
@[simp, grind =]
theorem homotopyQuotientFixedLift_basepoint (φ : G →* H) (f : C(X, Y))
    (hf : ∀ (g : G) (x : X), f (g • x) = φ g • f x) {x₀ : X}
    (hx₀ : x₀ ∈ MulAction.fixedPoints G X) :
    homotopyQuotientFixedLift φ f hf hx₀ (classifyingSpaceBasepoint G) =
      homotopyQuotientFiberIncl H Y (f x₀) := by
  rw [homotopyQuotientFixedLift_apply, homotopyQuotientSection_basepoint,
    homotopyQuotientMap_fiberIncl]

/-- Pointwise commutativity of the classifying square for `homotopyQuotientFixedLift`. -/
@[simp, grind =]
theorem homotopyQuotientProj_fixedLift (φ : G →* H) (f : C(X, Y))
    (hf : ∀ (g : G) (x : X), f (g • x) = φ g • f x) {x₀ : X}
    (hx₀ : x₀ ∈ MulAction.fixedPoints G X) (b : classifyingSpace G) :
    homotopyQuotientProj H Y (homotopyQuotientFixedLift φ f hf hx₀ b) =
      φ.classifyingSpaceMap b := by
  rw [homotopyQuotientFixedLift_apply, homotopyQuotientProj_map, homotopyQuotientProj_section]

/-- **Strict commutativity of the classifying square**: composing `homotopyQuotientProj H Y` with
`homotopyQuotientFixedLift φ f hf hx₀` equals `φ.classifyingSpaceMap`. -/
@[simp]
theorem homotopyQuotientProj_comp_fixedLift (φ : G →* H) (f : C(X, Y))
    (hf : ∀ (g : G) (x : X), f (g • x) = φ g • f x) {x₀ : X}
    (hx₀ : x₀ ∈ MulAction.fixedPoints G X) :
    (homotopyQuotientProj H Y).comp (homotopyQuotientFixedLift φ f hf hx₀) =
      φ.classifyingSpaceMap := by
  rw [homotopyQuotientFixedLift_def, ← ContinuousMap.comp_assoc, homotopyQuotientProj_comp_map,
    ContinuousMap.comp_assoc, homotopyQuotientProj_comp_section, ContinuousMap.comp_id]

end FixedLift

/-! ### Section 2: Cohomology pullback factorization and descent -/

section CohomologyFactorization

universe u v w

section DegreewiseRingMap

private theorem singularCohomologyRingMap_toAddMonoidHom_eq_directSumMap (K : Type u)
    [CommRing K] {Z W : TopCat.{u}} (β : Z ⟶ W) :
    (TopCat.singularCohomologyRingMap K β).toAddMonoidHom =
      DirectSum.map fun n : ℕ ↦
        (TopCat.singularCohomologyMap (R := ModuleCat.of K K) (k := K)
          (M := ModuleCat.of K K) β n).hom.toAddMonoidHom := by
  apply DirectSum.addHom_ext
  intro n a
  change TopCat.singularCohomologyRingMap K β
      (DirectSum.of (fun m ↦
        (W.singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) m : Type u)) n a) =
    DirectSum.map (fun m : ℕ ↦
        (TopCat.singularCohomologyMap (R := ModuleCat.of K K) (k := K)
          (M := ModuleCat.of K K) β m).hom.toAddMonoidHom)
      (DirectSum.of (fun m ↦
        (W.singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) m : Type u)) n a)
  rw [TopCat.singularCohomologyRingMap_of, DirectSum.map_of]
  rfl

/-- If `TopCat.singularCohomologyMap β n` is injective in every degree `n`, then the graded
`K`-algebra pullback `TopCat.singularCohomologyRingMap K β` is injective. -/
theorem singularCohomologyRingMap_injective_of_degreewise (K : Type u) [CommRing K]
    {Z W : TopCat.{u}} (β : Z ⟶ W)
    (hβ : ∀ n : ℕ, Function.Injective (TopCat.singularCohomologyMap (R := ModuleCat.of K K)
      (k := K) (M := ModuleCat.of K K) β n)) :
    Function.Injective (TopCat.singularCohomologyRingMap K β) := by
  change Function.Injective (TopCat.singularCohomologyRingMap K β).toAddMonoidHom
  rw [singularCohomologyRingMap_toAddMonoidHom_eq_directSumMap, DirectSum.map_injective]
  exact hβ

/-- If `TopCat.singularCohomologyMap β n` is surjective in every degree `n`, then the graded
`K`-algebra pullback `TopCat.singularCohomologyRingMap K β` is surjective. -/
theorem singularCohomologyRingMap_surjective_of_degreewise (K : Type u) [CommRing K]
    {Z W : TopCat.{u}} (β : Z ⟶ W)
    (hβ : ∀ n : ℕ, Function.Surjective (TopCat.singularCohomologyMap (R := ModuleCat.of K K)
      (k := K) (M := ModuleCat.of K K) β n)) :
    Function.Surjective (TopCat.singularCohomologyRingMap K β) := by
  change Function.Surjective (TopCat.singularCohomologyRingMap K β).toAddMonoidHom
  rw [singularCohomologyRingMap_toAddMonoidHom_eq_directSumMap, DirectSum.map_surjective]
  exact hβ

/-- If `TopCat.singularCohomologyMap β n` is bijective in every degree `n`, then the graded
`K`-algebra pullback `TopCat.singularCohomologyRingMap K β` is bijective. -/
theorem singularCohomologyRingMap_bijective_of_degreewise (K : Type u) [CommRing K]
    {Z W : TopCat.{u}} (β : Z ⟶ W)
    (hβ : ∀ n : ℕ, Function.Bijective (TopCat.singularCohomologyMap (R := ModuleCat.of K K)
      (k := K) (M := ModuleCat.of K K) β n)) :
    Function.Bijective (TopCat.singularCohomologyRingMap K β) :=
  ⟨singularCohomologyRingMap_injective_of_degreewise K β fun n ↦ (hβ n).injective,
    singularCohomologyRingMap_surjective_of_degreewise K β fun n ↦ (hβ n).surjective⟩

end DegreewiseRingMap

section GeneralCoefficients

variable {C : Type v} [Category.{w} C] [HasCoproducts.{u} C] [Abelian C]
  {R : C} {k : Type*} [Ring k] [Linear k C] {M : C}
  {G H X Y : Type u} [Group G] [Group H] [TopologicalSpace X] [TopologicalSpace Y]
  [MulAction G X] [MulAction H Y]

/-- **Degreewise pullback factorization for any homotopy-commutative lift** `s` of
`φ.classifyingSpaceMap` along `homotopyQuotientProj H Y`. -/
theorem singularCohomologyMap_homotopicLift_comp_proj (φ : G →* H)
    (s : C(classifyingSpace G, homotopyQuotient H Y))
    (hs : ((homotopyQuotientProj H Y).comp s).Homotopic φ.classifyingSpaceMap) (n : ℕ) :
    TopCat.singularCohomologyMap (R := R) (k := k) (M := M)
        (TopCat.ofHom (homotopyQuotientProj H Y)) n ≫
      TopCat.singularCohomologyMap (R := R) (k := k) (M := M) (TopCat.ofHom s) n =
      TopCat.singularCohomologyMap (R := R) (k := k) (M := M)
        (TopCat.ofHom φ.classifyingSpaceMap) n := by
  obtain ⟨htpy⟩ := hs
  rw [← TopCat.singularCohomologyMap_comp]
  exact TopCat.Homotopy.congr_singularCohomologyMap
    (f := TopCat.ofHom s ≫ TopCat.ofHom (homotopyQuotientProj H Y))
    (g := TopCat.ofHom φ.classifyingSpaceMap) htpy R k M n

/-- **Degreewise pullback factorization for `homotopyQuotientFixedLift`** on singular cohomology
with arbitrary coefficients. -/
theorem singularCohomologyMap_fixedLift_comp_proj (φ : G →* H) (f : C(X, Y))
    (hf : ∀ (g : G) (x : X), f (g • x) = φ g • f x) {x₀ : X}
    (hx₀ : x₀ ∈ MulAction.fixedPoints G X) (n : ℕ) :
    TopCat.singularCohomologyMap (R := R) (k := k) (M := M)
        (TopCat.ofHom (homotopyQuotientProj H Y)) n ≫
      TopCat.singularCohomologyMap (R := R) (k := k) (M := M)
        (TopCat.ofHom (homotopyQuotientFixedLift φ f hf hx₀)) n =
      TopCat.singularCohomologyMap (R := R) (k := k) (M := M)
        (TopCat.ofHom φ.classifyingSpaceMap) n :=
  singularCohomologyMap_homotopicLift_comp_proj φ (homotopyQuotientFixedLift φ f hf hx₀)
    (by rw [homotopyQuotientProj_comp_fixedLift]) n

/-- Factorization on degree-`n` singular cohomology for a homotopy-commutative triangle
`homotopyQuotientProj H Y ∘ β ≃ η`. -/
theorem singularCohomologyMap_eq_comp_of_homotopic {Z : TopCat.{u}}
    {η : Z ⟶ TopCat.of (classifyingSpace H)} {β : Z ⟶ TopCat.of (homotopyQuotient H Y)}
    (hη : ((homotopyQuotientProj H Y).comp β.hom).Homotopic η.hom) (n : ℕ) :
    TopCat.singularCohomologyMap (R := R) (k := k) (M := M) η n =
      TopCat.singularCohomologyMap (R := R) (k := k) (M := M)
          (TopCat.ofHom (homotopyQuotientProj H Y)) n ≫
        TopCat.singularCohomologyMap (R := R) (k := k) (M := M) β n := by
  obtain ⟨htpy⟩ := hη
  rw [← TopCat.singularCohomologyMap_comp]
  exact (TopCat.Homotopy.congr_singularCohomologyMap
    (f := β ≫ TopCat.ofHom (homotopyQuotientProj H Y)) (g := η) htpy R k M n).symm

/-- **Non-vanishing descent along a homotopy-commutative lift and cohomology-injective map**: if
`β^*` is injective in degree `n`, `homotopyQuotientProj H Y ∘ β ≃ η`, and `s` lifts
`φ.classifyingSpaceMap` up to homotopy, then every cohomology class `c` with `(Bφ)^* c ≠ 0`
satisfies `η^* c ≠ 0`. -/
theorem singularCohomologyMap_ne_zero_of_homotopicLift {Z : TopCat.{u}}
    {η : Z ⟶ TopCat.of (classifyingSpace H)} {β : Z ⟶ TopCat.of (homotopyQuotient H Y)}
    (φ : G →* H) (s : C(classifyingSpace G, homotopyQuotient H Y))
    (hs : ((homotopyQuotientProj H Y).comp s).Homotopic φ.classifyingSpaceMap)
    (hη : ((homotopyQuotientProj H Y).comp β.hom).Homotopic η.hom) {n : ℕ}
    (hβ : Function.Injective (TopCat.singularCohomologyMap (R := R) (k := k) (M := M) β n))
    {c : (TopCat.of (classifyingSpace H)).singularCohomology R k M n}
    (hc : TopCat.singularCohomologyMap (R := R) (k := k) (M := M)
      (TopCat.ofHom φ.classifyingSpaceMap) n c ≠ 0) :
    TopCat.singularCohomologyMap (R := R) (k := k) (M := M) η n c ≠ 0 := by
  intro h0
  rw [singularCohomologyMap_eq_comp_of_homotopic hη n, ConcreteCategory.comp_apply] at h0
  have hp0 : TopCat.singularCohomologyMap (R := R) (k := k) (M := M)
      (TopCat.ofHom (homotopyQuotientProj H Y)) n c = 0 :=
    hβ (h0.trans (map_zero _).symm)
  apply hc
  rw [← singularCohomologyMap_homotopicLift_comp_proj (R := R) (k := k) (M := M) φ s hs n,
    ConcreteCategory.comp_apply, hp0, map_zero]

/-- **Non-vanishing descent for `homotopyQuotientFixedLift`** on degree-`n` singular cohomology. -/
theorem singularCohomologyMap_ne_zero_of_fixedLift {Z : TopCat.{u}}
    {η : Z ⟶ TopCat.of (classifyingSpace H)} {β : Z ⟶ TopCat.of (homotopyQuotient H Y)}
    (φ : G →* H) (f : C(X, Y)) (hf : ∀ (g : G) (x : X), f (g • x) = φ g • f x) {x₀ : X}
    (hx₀ : x₀ ∈ MulAction.fixedPoints G X)
    (hη : ((homotopyQuotientProj H Y).comp β.hom).Homotopic η.hom) {n : ℕ}
    (hβ : Function.Injective (TopCat.singularCohomologyMap (R := R) (k := k) (M := M) β n))
    {c : (TopCat.of (classifyingSpace H)).singularCohomology R k M n}
    (hc : TopCat.singularCohomologyMap (R := R) (k := k) (M := M)
      (TopCat.ofHom φ.classifyingSpaceMap) n c ≠ 0) :
    TopCat.singularCohomologyMap (R := R) (k := k) (M := M) η n c ≠ 0 :=
  singularCohomologyMap_ne_zero_of_homotopicLift φ (homotopyQuotientFixedLift φ f hf hx₀)
    (by rw [homotopyQuotientProj_comp_fixedLift]) hη hβ hc

end GeneralCoefficients

section GradedRing

variable (K : Type u) [CommRing K] {G H X Y : Type u} [Group G] [Group H]
  [TopologicalSpace X] [TopologicalSpace Y] [MulAction G X] [MulAction H Y]

/-- **Graded-ring pullback factorization for any homotopy-commutative lift** `s` of
`φ.classifyingSpaceMap` along `homotopyQuotientProj H Y`. -/
theorem singularCohomologyRingMap_homotopicLift_comp_proj (φ : G →* H)
    (s : C(classifyingSpace G, homotopyQuotient H Y))
    (hs : ((homotopyQuotientProj H Y).comp s).Homotopic φ.classifyingSpaceMap) :
    (TopCat.singularCohomologyRingMap K (TopCat.ofHom s)).comp
        (TopCat.singularCohomologyRingMap K (TopCat.ofHom (homotopyQuotientProj H Y))) =
      TopCat.singularCohomologyRingMap K (TopCat.ofHom φ.classifyingSpaceMap) := by
  obtain ⟨htpy⟩ := hs
  rw [← TopCat.singularCohomologyRingMap_comp]
  exact TopCat.singularCohomologyRingMap_eq_of_homotopy K
    (f := TopCat.ofHom s ≫ TopCat.ofHom (homotopyQuotientProj H Y))
    (g := TopCat.ofHom φ.classifyingSpaceMap) htpy

/-- **Graded-ring pullback factorization for `homotopyQuotientFixedLift`** on
`TopCat.SingularCohomologyRing`. -/
theorem singularCohomologyRingMap_fixedLift_comp_proj (φ : G →* H) (f : C(X, Y))
    (hf : ∀ (g : G) (x : X), f (g • x) = φ g • f x) {x₀ : X}
    (hx₀ : x₀ ∈ MulAction.fixedPoints G X) :
    (TopCat.singularCohomologyRingMap K
        (TopCat.ofHom (homotopyQuotientFixedLift φ f hf hx₀))).comp
        (TopCat.singularCohomologyRingMap K (TopCat.ofHom (homotopyQuotientProj H Y))) =
      TopCat.singularCohomologyRingMap K (TopCat.ofHom φ.classifyingSpaceMap) :=
  singularCohomologyRingMap_homotopicLift_comp_proj K φ (homotopyQuotientFixedLift φ f hf hx₀)
    (by rw [homotopyQuotientProj_comp_fixedLift])

/-- Factorization on `TopCat.SingularCohomologyRing` for a homotopy-commutative triangle
`homotopyQuotientProj H Y ∘ β ≃ η`. -/
theorem singularCohomologyRingMap_eq_comp_of_homotopic {Z : TopCat.{u}}
    {η : Z ⟶ TopCat.of (classifyingSpace H)} {β : Z ⟶ TopCat.of (homotopyQuotient H Y)}
    (hη : ((homotopyQuotientProj H Y).comp β.hom).Homotopic η.hom) :
    TopCat.singularCohomologyRingMap K η =
      (TopCat.singularCohomologyRingMap K β).comp
        (TopCat.singularCohomologyRingMap K (TopCat.ofHom (homotopyQuotientProj H Y))) := by
  obtain ⟨htpy⟩ := hη
  rw [← TopCat.singularCohomologyRingMap_comp]
  exact (TopCat.singularCohomologyRingMap_eq_of_homotopy K
    (f := β ≫ TopCat.ofHom (homotopyQuotientProj H Y)) (g := η) htpy).symm

/-- **Non-vanishing descent on `TopCat.SingularCohomologyRing`** along a homotopy-commutative lift
and degreewise cohomology-injective map `β`. -/
theorem singularCohomologyRingMap_ne_zero_of_homotopicLift {Z : TopCat.{u}}
    {η : Z ⟶ TopCat.of (classifyingSpace H)} {β : Z ⟶ TopCat.of (homotopyQuotient H Y)}
    (φ : G →* H) (s : C(classifyingSpace G, homotopyQuotient H Y))
    (hs : ((homotopyQuotientProj H Y).comp s).Homotopic φ.classifyingSpaceMap)
    (hη : ((homotopyQuotientProj H Y).comp β.hom).Homotopic η.hom)
    (hβ : ∀ n : ℕ, Function.Injective (TopCat.singularCohomologyMap (R := ModuleCat.of K K)
      (k := K) (M := ModuleCat.of K K) β n))
    {c : (TopCat.of (classifyingSpace H)).SingularCohomologyRing K}
    (hc : TopCat.singularCohomologyRingMap K (TopCat.ofHom φ.classifyingSpaceMap) c ≠ 0) :
    TopCat.singularCohomologyRingMap K η c ≠ 0 := by
  intro h0
  rw [singularCohomologyRingMap_eq_comp_of_homotopic K hη, AlgHom.comp_apply] at h0
  have hp0 : TopCat.singularCohomologyRingMap K
      (TopCat.ofHom (homotopyQuotientProj H Y)) c = 0 :=
    singularCohomologyRingMap_injective_of_degreewise K β hβ (h0.trans (map_zero _).symm)
  apply hc
  rw [← singularCohomologyRingMap_homotopicLift_comp_proj K φ s hs, AlgHom.comp_apply, hp0,
    map_zero]

/-- **Non-vanishing descent on `TopCat.SingularCohomologyRing` for `homotopyQuotientFixedLift`**. -/
theorem singularCohomologyRingMap_ne_zero_of_fixedLift {Z : TopCat.{u}}
    {η : Z ⟶ TopCat.of (classifyingSpace H)} {β : Z ⟶ TopCat.of (homotopyQuotient H Y)}
    (φ : G →* H) (f : C(X, Y)) (hf : ∀ (g : G) (x : X), f (g • x) = φ g • f x) {x₀ : X}
    (hx₀ : x₀ ∈ MulAction.fixedPoints G X)
    (hη : ((homotopyQuotientProj H Y).comp β.hom).Homotopic η.hom)
    (hβ : ∀ n : ℕ, Function.Injective (TopCat.singularCohomologyMap (R := ModuleCat.of K K)
      (k := K) (M := ModuleCat.of K K) β n))
    {c : (TopCat.of (classifyingSpace H)).SingularCohomologyRing K}
    (hc : TopCat.singularCohomologyRingMap K (TopCat.ofHom φ.classifyingSpaceMap) c ≠ 0) :
    TopCat.singularCohomologyRingMap K η c ≠ 0 :=
  singularCohomologyRingMap_ne_zero_of_homotopicLift K φ (homotopyQuotientFixedLift φ f hf hx₀)
    (by rw [homotopyQuotientProj_comp_fixedLift]) hη hβ hc

end GradedRing

end CohomologyFactorization

/-! ### Section 3: Constant-map fixed points in mapping spaces -/

section MappingSpaceFixedPoints

/-- If a monoid action `[MulAction G C(M, Z)]` acts pointwise by evaluating at some domain point
(such as precomposition along an action on `M`), then every constant map `ContinuousMap.const M z`
lies in `MulAction.fixedPoints G C(M, Z)`. -/
theorem const_mem_fixedPoints_of_precomp {G M Z : Type*} [Monoid G] [TopologicalSpace M]
    [TopologicalSpace Z] [MulAction G C(M, Z)]
    (hact : ∀ (g : G) (f : C(M, Z)) (m : M), ∃ m' : M, (g • f) m = f m') (z : Z) :
    ContinuousMap.const M z ∈ MulAction.fixedPoints G C(M, Z) := by
  intro g
  ext m
  obtain ⟨_, hm'⟩ := hact g (ContinuousMap.const M z) m
  exact hm'

end MappingSpaceFixedPoints

/-! ### Section 4: Sanity and contrast checks over `ℚ` -/

section Witnesses

@[instance_reducible]
private def zmod2SwapMulAction : MulAction (Multiplicative (ZMod 2)) Bool where
  smul g b := if g = 1 then b else !b
  one_smul _ := ite_eq_left_iff.mpr fun h ↦ absurd rfl h
  mul_smul g₁ g₂ b := by
    have h2 : ∀ g : Multiplicative (ZMod 2),
        g = 1 ∨ g = Multiplicative.ofAdd (1 : ZMod 2) := fun g ↦ by
      have hlt : (Multiplicative.toAdd g).val < 2 := ZMod.val_lt (Multiplicative.toAdd g)
      have hval : (Multiplicative.toAdd g).val = 0 ∨ (Multiplicative.toAdd g).val = 1 := by
        omega
      rcases hval with h0 | h1
      · left; exact Multiplicative.toAdd.injective (ZMod.val_injective 2 (by simpa using h0))
      · right; exact Multiplicative.toAdd.injective
          (ZMod.val_injective 2 (by simpa [ZMod.val_one] using h1))
    rcases h2 g₁ with rfl | rfl <;> rcases h2 g₂ with rfl | rfl <;> cases b <;> decide

private theorem fixedPoints_zmod2SwapMulAction_eq_empty :
    @MulAction.fixedPoints (Multiplicative (ZMod 2)) Bool _ zmod2SwapMulAction = ∅ := by
  let _ : MulAction (Multiplicative (ZMod 2)) Bool := zmod2SwapMulAction
  ext b
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hb
  have h1 := hb (Multiplicative.ofAdd (1 : ZMod 2))
  cases b <;> exact absurd h1 (by decide)

private theorem bijective_singularCohomologyMap_section_punit (G : Type) [Group G]
    (hpt : PUnit.unit ∈ MulAction.fixedPoints G PUnit.{1}) (n : ℕ) :
    Function.Bijective (TopCat.singularCohomologyMap (R := ModuleCat.of ℚ ℚ)
      (k := ℚ) (M := ModuleCat.of ℚ ℚ)
      (TopCat.ofHom (homotopyQuotientSection hpt)) n) := by
  let Z := TopCat.of (classifyingSpace G)
  let β : Z ⟶ TopCat.of (homotopyQuotient G PUnit.{1}) :=
    TopCat.ofHom (homotopyQuotientSection hpt)
  let p : TopCat.of (homotopyQuotient G PUnit.{1}) ⟶ Z :=
    TopCat.ofHom (homotopyQuotientProj G PUnit.{1})
  have hpβ : β ≫ p = 𝟙 Z := by
    ext b
    exact homotopyQuotientProj_section hpt b
  have hβp : p ≫ β = 𝟙 (TopCat.of (homotopyQuotient G PUnit.{1})) := by
    ext z
    exact Quotient.inductionOn z fun ⟨e, _⟩ ↦ by
      change homotopyQuotientSection hpt (homotopyQuotientProj G PUnit.{1}
        (homotopyQuotientMk G e PUnit.unit)) = homotopyQuotientMk G e PUnit.unit
      rw [homotopyQuotientProj_mk, homotopyQuotientSection_proj]
  refine ⟨fun a b hab ↦ ?_, fun y ↦ ⟨TopCat.singularCohomologyMap p n y, ?_⟩⟩
  · have h := congrArg (TopCat.singularCohomologyMap (R := ModuleCat.of ℚ ℚ) (k := ℚ)
      (M := ModuleCat.of ℚ ℚ) p n) hab
    change (TopCat.singularCohomologyMap (R := ModuleCat.of ℚ ℚ) (k := ℚ)
        (M := ModuleCat.of ℚ ℚ) p n)
        (TopCat.singularCohomologyMap (R := ModuleCat.of ℚ ℚ) (k := ℚ)
          (M := ModuleCat.of ℚ ℚ) β n a) =
      (TopCat.singularCohomologyMap (R := ModuleCat.of ℚ ℚ) (k := ℚ)
        (M := ModuleCat.of ℚ ℚ) p n)
        (TopCat.singularCohomologyMap (R := ModuleCat.of ℚ ℚ) (k := ℚ)
          (M := ModuleCat.of ℚ ℚ) β n b) at h
    simp only [← ConcreteCategory.comp_apply, ← TopCat.singularCohomologyMap_comp, hβp,
      TopCat.singularCohomologyMap_id, ConcreteCategory.id_apply] at h
    exact h
  · rw [← ConcreteCategory.comp_apply, ← TopCat.singularCohomologyMap_comp, hpβ,
      TopCat.singularCohomologyMap_id, ConcreteCategory.id_apply]

-- Non-vacuity and fixed-point contrast check over `ℚ` on `G = Multiplicative (ZMod 2)`:
-- (1) the swap action on `Bool` has empty fixed-point set;
-- (2) the precomposition action on `C(Bool, Bool)` fixes `const Bool false` while moving `id Bool`;
-- (3) lifting `C(Bool, Bool) → PUnit` gives a strict section with non-vanishing pullback in `H⁰`
--     and `SingularCohomologyRing`.
example :
    let G := Multiplicative (ZMod 2)
    let _ : TopologicalSpace Bool := ⊥
    let _ : MulAction G Bool := zmod2SwapMulAction
    let _ : MulAction G C(Bool, Bool) :=
      { smul := fun g h ↦ ⟨fun b ↦ h (g⁻¹ • b), continuous_of_discreteTopology⟩
        one_smul := fun h ↦ by ext b; change h ((1 : G)⁻¹ • b) = h b; rw [inv_one, one_smul]
        mul_smul := fun g₁ g₂ h ↦ by
          ext b
          change h ((g₁ * g₂)⁻¹ • b) = h (g₂⁻¹ • g₁⁻¹ • b)
          rw [mul_inv_rev, mul_smul] }
    let x₀ : C(Bool, Bool) := ContinuousMap.const Bool false
    let _ : TopologicalSpace C(Bool, Bool) := ⊥
    let f : C(C(Bool, Bool), PUnit.{1}) := ContinuousMap.const _ PUnit.unit
    let hf : ∀ (g : G) (x : C(Bool, Bool)), f (g • x) = (MonoidHom.id G g) • f x :=
      fun _ _ ↦ rfl
    let hx₀ : x₀ ∈ MulAction.fixedPoints G C(Bool, Bool) :=
      const_mem_fixedPoints_of_precomp (fun g h b ↦ ⟨g⁻¹ • b, rfl⟩) false
    let Z := TopCat.of (classifyingSpace G)
    let hpt : PUnit.unit ∈ MulAction.fixedPoints G PUnit.{1} := fun _ ↦ rfl
    let β : Z ⟶ TopCat.of (homotopyQuotient G PUnit.{1}) :=
      TopCat.ofHom (homotopyQuotientSection hpt)
    let η : Z ⟶ TopCat.of (classifyingSpace G) := 𝟙 Z
    let c₀ := (TopCat.of (classifyingSpace G)).singularCohomologyOne ℚ
    let c₁ := (1 : (TopCat.of (classifyingSpace G)).SingularCohomologyRing ℚ)
    MulAction.fixedPoints G Bool = ∅ ∧
      x₀ ∈ MulAction.fixedPoints G C(Bool, Bool) ∧
      ContinuousMap.id Bool ∉ MulAction.fixedPoints G C(Bool, Bool) ∧
      (homotopyQuotientProj G PUnit.{1}).comp
        (homotopyQuotientFixedLift (MonoidHom.id G) f hf hx₀) =
        (MonoidHom.id G).classifyingSpaceMap ∧
      (∀ n : ℕ, Function.Bijective (TopCat.singularCohomologyMap (R := ModuleCat.of ℚ ℚ)
        (k := ℚ) (M := ModuleCat.of ℚ ℚ) β n)) ∧
      Function.Bijective (TopCat.singularCohomologyRingMap ℚ β) ∧
      TopCat.singularCohomologyMap (R := ModuleCat.of ℚ ℚ)
        (k := ℚ) (M := ModuleCat.of ℚ ℚ) η 0 c₀ ≠ 0 ∧
      TopCat.singularCohomologyRingMap ℚ η c₁ ≠ 0 := by
  extract_lets G _ _ _ x₀ _ f hf hx₀ Z hpt β η c₀ c₁
  have hgen : (Multiplicative.ofAdd (1 : ZMod 2) : G)⁻¹ = Multiplicative.ofAdd (1 : ZMod 2) := by
    apply Multiplicative.toAdd.injective
    decide
  have hid_not_fixed : ContinuousMap.id Bool ∉ MulAction.fixedPoints G C(Bool, Bool) := by
    intro hid
    have h1 := congrArg (fun h : C(Bool, Bool) ↦ h false)
      (hid (Multiplicative.ofAdd (1 : ZMod 2)))
    change (Multiplicative.ofAdd (1 : ZMod 2) : G)⁻¹ • false = false at h1
    rw [hgen] at h1
    exact absurd h1 (by decide)
  have hβ_iso : ∀ n : ℕ, Function.Bijective (TopCat.singularCohomologyMap
      (R := ModuleCat.of ℚ ℚ) (k := ℚ) (M := ModuleCat.of ℚ ℚ) β n) :=
    bijective_singularCohomologyMap_section_punit G hpt
  have hη : ((homotopyQuotientProj G PUnit.{1}).comp β.hom).Homotopic η.hom := by
    change ((homotopyQuotientProj G PUnit.{1}).comp (homotopyQuotientSection hpt)).Homotopic
      (ContinuousMap.id (classifyingSpace G))
    rw [homotopyQuotientProj_comp_section]
  have hc1_ne : c₁ ≠ 0 := by
    have := TopCat.nontrivial_singularCohomologyRing_of_nonempty ℚ Z
    exact one_ne_zero
  have hc0_ne : c₀ ≠ 0 := by
    intro hc0
    apply hc1_ne
    have hc0' : Z.singularCohomologyOne ℚ = 0 := hc0
    change (1 : Z.SingularCohomologyRing ℚ) = 0
    rw [TopCat.singularCohomologyRing_one, hc0', map_zero]
  have hmap_c1 : TopCat.singularCohomologyRingMap ℚ
      (TopCat.ofHom (MonoidHom.id G).classifyingSpaceMap) c₁ ≠ 0 := by
    rw [map_one]
    exact hc1_ne
  have hmap_c0 : TopCat.singularCohomologyMap (R := ModuleCat.of ℚ ℚ)
      (k := ℚ) (M := ModuleCat.of ℚ ℚ)
      (TopCat.ofHom (MonoidHom.id G).classifyingSpaceMap) 0 c₀ ≠ 0 := by
    rw [MonoidHom.classifyingSpaceMap_id]
    change TopCat.singularCohomologyMap (𝟙 Z) 0 c₀ ≠ 0
    rw [TopCat.singularCohomologyMap_id, ConcreteCategory.id_apply]
    exact hc0_ne
  exact ⟨fixedPoints_zmod2SwapMulAction_eq_empty, hx₀, hid_not_fixed,
    homotopyQuotientProj_comp_fixedLift (MonoidHom.id G) f hf hx₀,
    hβ_iso,
    singularCohomologyRingMap_bijective_of_degreewise ℚ β hβ_iso,
    singularCohomologyMap_ne_zero_of_fixedLift (MonoidHom.id G) f hf hx₀ hη
      (hβ_iso 0).injective hmap_c0,
    singularCohomologyRingMap_ne_zero_of_fixedLift ℚ (MonoidHom.id G) f hf hx₀ hη
      (fun m ↦ (hβ_iso m).injective) hmap_c1⟩

end Witnesses

end

end PaperLib.AlgebraicTopology.ClassifyingSpace
