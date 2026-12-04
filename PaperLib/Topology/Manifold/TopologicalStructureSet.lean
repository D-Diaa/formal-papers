module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Manifold.ChartedSpace
public import Mathlib.Logic.Small.Defs
public import Mathlib.Topology.Homotopy.Equiv

import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Logic.Small.Basic
import Mathlib.Topology.Connected.Clopen

/-!
# Topological Manifold Structure Sets and the Borel Conjecture Predicate

For a dimension `n : ℕ` and a target topological space `M : Type u`, this module constructs the
topological manifold structure set `PaperLib.TopologicalSpace.TopologicalStructureSet n M`
($\mathcal{S}^{\mathrm{TOP}}(M)$) in the sense of surgery theory (Wall, Kirby--Siebenmann,
Ranicki, Bartels--Lück, Lück--Macko) together with the topological Borel rigidity predicate
`PaperLib.TopologicalSpace.SatisfiesBorelConjecture n M`, and proves their foundational
structural properties under standard Lean axioms.

An $n$-dimensional topological manifold structure on $M$
(`PaperLib.TopologicalSpace.ManifoldStructure n M`) consists of a closed (compact Hausdorff)
topological $n$-manifold $N$ modeled without boundary on `EuclideanSpace ℝ (Fin n)` together with
a homotopy equivalence $f : N \simeq_h M$. Two manifold structures $(N_1, f_1)$ and $(N_2, f_2)$
are equivalent (`PaperLib.TopologicalSpace.ManifoldStructure.Rel`) if there exists a homeomorphism
$h : N_1 \simeq_t N_2$ such that $f_2 \circ h$ is homotopic to $f_1$. Taking the quotient yields
`PaperLib.TopologicalSpace.TopologicalStructureSet n M`, pointed by the identity structure
`PaperLib.TopologicalSpace.TopologicalStructureSet.basepoint n M` whenever $M$ is itself a
closed topological $n$-manifold.

We establish under standard Lean axioms:
1. **Structure-set triviality characterization**: for any closed topological $n$-manifold $M$,
   `Subsingleton (PaperLib.TopologicalSpace.TopologicalStructureSet n M)` is equivalent to
   `PaperLib.TopologicalSpace.SatisfiesBorelConjecture n M`
   (`PaperLib.TopologicalSpace.subsingleton_topologicalStructureSet_iff_satisfiesBorelConjecture`).
2. **Smallness and universe-polymorphic transfer**: every compact space charted over
   `EuclideanSpace ℝ (Fin n)` in an arbitrary universe `Type v` is `Small.{u}` via finite chart
   subcovers and local chart injectivity
   (`PaperLib.TopologicalSpace.small_of_compactSpace_chartedSpace`), allowing
   `PaperLib.TopologicalSpace.SatisfiesBorelConjecture n M` to promote homotopy equivalences
   $N \simeq_h M$ from closed $n$-manifolds $N : \mathrm{Type}\ v$ in any universe to
   homeomorphisms $N \simeq_t M$
   (`PaperLib.TopologicalSpace.SatisfiesBorelConjecture.exists_homeomorph_homotopic`,
   `PaperLib.TopologicalSpace.SatisfiesBorelConjecture.exists_homeomorph_homotopic_of_homotopyInv`),
   and yielding universe-polymorphic homeomorphism invariance
   (`PaperLib.Homeomorph.satisfiesBorelConjecture_iff` and
   `PaperLib.Homeomorph.topologicalStructureSetEquiv`).
3. **Zero-dimensional rigidity and compactness sharpness**: every topological $0$-manifold carries
   the discrete topology and unconditionally satisfies
   `PaperLib.TopologicalSpace.SatisfiesBorelConjecture 0 M`
   (`PaperLib.TopologicalSpace.satisfiesBorelConjecture_zero`,
   `PaperLib.TopologicalSpace.subsingleton_topologicalStructureSet_zero`), whereas for $n \ge 1$
   Euclidean space $\mathbb{R}^n$ is homotopy equivalent to `PUnit` yet not homeomorphic to
   `PUnit` (`PaperLib.TopologicalSpace.compactness_sharpness_euclideanSpace_punit`).

## Main definitions

* `PaperLib.TopologicalSpace.ManifoldStructure`,
  `PaperLib.TopologicalSpace.ManifoldStructure.refl`,
  `PaperLib.TopologicalSpace.ManifoldStructure.ofHomeomorph`
* `PaperLib.TopologicalSpace.ManifoldStructure.Rel`,
  `PaperLib.TopologicalSpace.ManifoldStructure.instSetoid`
* `PaperLib.TopologicalSpace.TopologicalStructureSet`,
  `PaperLib.TopologicalSpace.TopologicalStructureSet.mk`,
  `PaperLib.TopologicalSpace.TopologicalStructureSet.lift`,
  `PaperLib.TopologicalSpace.TopologicalStructureSet.basepoint`,
  `PaperLib.TopologicalSpace.TopologicalStructureSet.instInhabited`,
  `PaperLib.Homeomorph.topologicalStructureSetEquiv`
* `PaperLib.TopologicalSpace.SatisfiesBorelConjecture`

## Main results

* `PaperLib.TopologicalSpace.TopologicalStructureSet.eq_basepoint_of_satisfiesBorelConjecture`,
  `PaperLib.TopologicalSpace.subsingleton_topologicalStructureSet_iff_satisfiesBorelConjecture`
* `PaperLib.TopologicalSpace.small_of_compactSpace_chartedSpace`,
  `PaperLib.TopologicalSpace.SatisfiesBorelConjecture.exists_homeomorph_homotopic`,
  `PaperLib.TopologicalSpace.SatisfiesBorelConjecture.exists_homeomorph_homotopic_of_homotopyInv`,
  `PaperLib.TopologicalSpace.SatisfiesBorelConjecture.of_homeomorph_iff`,
  `PaperLib.Homeomorph.satisfiesBorelConjecture_iff`
* `PaperLib.TopologicalSpace.discreteTopology_of_chartedSpace_zero`,
  `PaperLib.TopologicalSpace.subsingleton_of_preconnectedSpace_chartedSpace_zero`,
  `PaperLib.TopologicalSpace.satisfiesBorelConjecture_zero`,
  `PaperLib.TopologicalSpace.subsingleton_topologicalStructureSet_zero`
* `PaperLib.TopologicalSpace.nonempty_homotopyEquiv_euclideanSpace_punit`,
  `PaperLib.TopologicalSpace.isEmpty_homeomorph_euclideanSpace_punit`,
  `PaperLib.TopologicalSpace.compactness_sharpness_euclideanSpace_punit`

## References

* A. A. Ranicki, *Algebraic L-Theory and Topological Manifolds*, Cambridge Tracts in Mathematics
  **102**, Cambridge University Press, 1992.
* C. T. C. Wall, *Surgery on Compact Manifolds*, 2nd ed., Mathematical Surveys and Monographs
  **69**, American Mathematical Society, Providence, RI, 1999, `doi:10.1090/surv/069`.
* R. C. Kirby and L. C. Siebenmann, *Foundational Essays on Topological Manifolds, Smoothings,
  and Triangulations*, Annals of Mathematics Studies **88**, Princeton University Press,
  Princeton, NJ, 1977.
* A. Bartels and W. Lück, *The Borel Conjecture for hyperbolic and CAT(0)-groups*, Annals of
  Mathematics **175** (2012), no. 2, 631--689, `doi:10.4007/annals.2012.175.2.5`.
* W. Lück and T. Macko, *Surgery Theory: Foundations*, Springer, 2024.

## Tags

topological manifold, structure set, Borel conjecture, surgery theory, topological rigidity
-/

public section

open Set Topology

universe u v

namespace PaperLib

namespace TopologicalSpace

private lemma homotopic_comp_right {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] {f₁ f₂ : C(Y, Z)} (hf : f₁.Homotopic f₂) (g : C(X, Y)) :
    (f₁.comp g).Homotopic (f₂.comp g) := by
  obtain ⟨H⟩ := hf
  exact ⟨{
    toContinuousMap := ⟨fun p ↦ H (p.1, g p.2),
      H.continuous.comp (continuous_fst.prodMk (g.continuous.comp continuous_snd))⟩
    map_zero_left := fun x ↦ H.map_zero_left (g x)
    map_one_left := fun x ↦ H.map_one_left (g x) }⟩

private lemma homotopic_comp_left {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] (g : C(Y, Z)) {f₁ f₂ : C(X, Y)} (hf : f₁.Homotopic f₂) :
    (g.comp f₁).Homotopic (g.comp f₂) := by
  obtain ⟨H⟩ := hf
  exact ⟨{
    toContinuousMap := g.comp H.toContinuousMap
    map_zero_left := fun x ↦ congrArg g (H.map_zero_left x)
    map_one_left := fun x ↦ congrArg g (H.map_one_left x) }⟩

/-! ### 1. Closed Topological Manifold Structures and the Structure Equivalence Relation -/

/-- A closed $n$-dimensional topological manifold structure on a target space `M : Type u`: a
compact Hausdorff carrier `N : Type u` charted without boundary over `EuclideanSpace ℝ (Fin n)`
equipped with a homotopy equivalence `equiv : ContinuousMap.HomotopyEquiv carrier M`. -/
structure ManifoldStructure (n : ℕ) (M : Type u) [TopologicalSpace M] : Type (u + 1) where
  /-- Underlying closed manifold carrier. -/
  carrier : Type u
  /-- Topology on the manifold carrier. -/
  [top : TopologicalSpace carrier]
  /-- Hausdorff separation on the manifold carrier. -/
  [t2 : T2Space carrier]
  /-- Compactness of the manifold carrier. -/
  [compact : CompactSpace carrier]
  /-- Boundaryless topological `n`-manifold atlas modeled on `EuclideanSpace ℝ (Fin n)`. -/
  [charted : ChartedSpace (EuclideanSpace ℝ (Fin n)) carrier]
  /-- Marking homotopy equivalence from the manifold carrier to `M`. -/
  equiv : ContinuousMap.HomotopyEquiv carrier M

attribute [instance] ManifoldStructure.top ManifoldStructure.t2 ManifoldStructure.compact
  ManifoldStructure.charted

namespace ManifoldStructure

/-- The canonical basepoint manifold structure `(M, id)` on a closed topological `n`-manifold
`M`. -/
@[expose]
def refl (n : ℕ) (M : Type u) [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] : ManifoldStructure.{u} n M where
  carrier := M
  equiv := ContinuousMap.HomotopyEquiv.refl M

/-- Carrier of the canonical basepoint manifold structure
`PaperLib.TopologicalSpace.ManifoldStructure.refl n M`. -/
@[simp]
theorem refl_carrier (n : ℕ) (M : Type u) [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] :
    (refl n M).carrier = M := by
  rfl

/-- Underlying homotopy equivalence of `PaperLib.TopologicalSpace.ManifoldStructure.refl n M`. -/
@[simp]
theorem refl_equiv (n : ℕ) (M : Type u) [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] :
    (refl n M).equiv = ContinuousMap.HomotopyEquiv.refl M := by
  rfl

section Basic

variable {n : ℕ} {M : Type u} [TopologicalSpace M]

/-- Pushforward of a manifold structure along a homeomorphism `e : M ≃ₜ M'` of target spaces. -/
@[expose]
def ofHomeomorph {M' : Type u} [TopologicalSpace M'] (e : M ≃ₜ M')
    (S : ManifoldStructure.{u} n M) : ManifoldStructure.{u} n M' where
  carrier := S.carrier
  equiv := S.equiv.trans e.toHomotopyEquiv

/-- Carrier of `PaperLib.TopologicalSpace.ManifoldStructure.ofHomeomorph e S`. -/
@[simp]
theorem ofHomeomorph_carrier {M' : Type u} [TopologicalSpace M'] (e : M ≃ₜ M')
    (S : ManifoldStructure.{u} n M) :
    (S.ofHomeomorph e).carrier = S.carrier := by
  rfl

/-- Underlying forward map of `PaperLib.TopologicalSpace.ManifoldStructure.ofHomeomorph e S`. -/
@[simp]
theorem ofHomeomorph_equiv_toFun {M' : Type u} [TopologicalSpace M'] (e : M ≃ₜ M')
    (S : ManifoldStructure.{u} n M) :
    (S.ofHomeomorph e).equiv.toFun = (e : C(M, M')).comp S.equiv.toFun := by
  rfl

/-- Equivalence relation on `PaperLib.TopologicalSpace.ManifoldStructure n M`: two closed
manifold structures `S₁` and `S₂` are equivalent when there exists a homeomorphism
`h : S₁.carrier ≃ₜ S₂.carrier` such that `S₂.equiv.toFun ∘ h` is homotopic to
`S₁.equiv.toFun`. -/
def Rel (S₁ S₂ : ManifoldStructure.{u} n M) : Prop :=
  ∃ h : S₁.carrier ≃ₜ S₂.carrier,
    (S₂.equiv.toFun.comp (h : C(S₁.carrier, S₂.carrier))).Homotopic S₁.equiv.toFun

/-- Unapplied definitional equation for `PaperLib.TopologicalSpace.ManifoldStructure.Rel`. -/
theorem rel_def :
    Rel (n := n) (M := M) = fun S₁ S₂ ↦
      ∃ h : S₁.carrier ≃ₜ S₂.carrier,
        (S₂.equiv.toFun.comp (h : C(S₁.carrier, S₂.carrier))).Homotopic S₁.equiv.toFun := by
  rfl

/-- Logical unfolding characterization of `PaperLib.TopologicalSpace.ManifoldStructure.Rel`. -/
@[grind =]
theorem rel_iff {S₁ S₂ : ManifoldStructure.{u} n M} :
    S₁.Rel S₂ ↔
      ∃ h : S₁.carrier ≃ₜ S₂.carrier,
        (S₂.equiv.toFun.comp (h : C(S₁.carrier, S₂.carrier))).Homotopic S₁.equiv.toFun := by
  rfl

/-- Reflexivity of `PaperLib.TopologicalSpace.ManifoldStructure.Rel` via `Homeomorph.refl`. -/
theorem Rel.refl (S : ManifoldStructure.{u} n M) : S.Rel S := by
  rw [rel_iff]
  refine ⟨_root_.Homeomorph.refl S.carrier, ?_⟩
  have hcomp :
      S.equiv.toFun.comp (_root_.Homeomorph.refl S.carrier : C(S.carrier, S.carrier)) =
        S.equiv.toFun := by
    ext x; rfl
  rw [hcomp]

/-- Symmetry of `PaperLib.TopologicalSpace.ManifoldStructure.Rel` via inverse homeomorphism
`h.symm`. -/
theorem Rel.symm {S₁ S₂ : ManifoldStructure.{u} n M} (hrel : S₁.Rel S₂) : S₂.Rel S₁ := by
  rw [rel_iff] at hrel ⊢
  obtain ⟨h, hh⟩ := hrel
  refine ⟨h.symm, ?_⟩
  have hcomp :
      (S₂.equiv.toFun.comp (h : C(S₁.carrier, S₂.carrier))).comp
        (h.symm : C(S₂.carrier, S₁.carrier)) = S₂.equiv.toFun := by
    ext x; simp
  have hhom := homotopic_comp_right hh (h.symm : C(S₂.carrier, S₁.carrier))
  rw [hcomp] at hhom
  exact hhom.symm

/-- Transitivity of `PaperLib.TopologicalSpace.ManifoldStructure.Rel` via composition of
homeomorphisms `h₁₂.trans h₂₃`. -/
theorem Rel.trans {S₁ S₂ S₃ : ManifoldStructure.{u} n M}
    (h₁₂ : S₁.Rel S₂) (h₂₃ : S₂.Rel S₃) : S₁.Rel S₃ := by
  rw [rel_iff] at h₁₂ h₂₃ ⊢
  obtain ⟨h₁, hh₁⟩ := h₁₂
  obtain ⟨h₂, hh₂⟩ := h₂₃
  refine ⟨h₁.trans h₂, ?_⟩
  have hcomp :
      S₃.equiv.toFun.comp (h₁.trans h₂ : C(S₁.carrier, S₃.carrier)) =
        (S₃.equiv.toFun.comp (h₂ : C(S₂.carrier, S₃.carrier))).comp
          (h₁ : C(S₁.carrier, S₂.carrier)) := by
    ext x; rfl
  rw [hcomp]
  exact (homotopic_comp_right hh₂ (h₁ : C(S₁.carrier, S₂.carrier))).trans hh₁

/-- Pushing forward equivalent manifold structures along `e : M ≃ₜ M'` preserves
`PaperLib.TopologicalSpace.ManifoldStructure.Rel`. -/
theorem Rel.ofHomeomorph {M' : Type u} [TopologicalSpace M'] (e : M ≃ₜ M')
    {S₁ S₂ : ManifoldStructure.{u} n M} (hrel : S₁.Rel S₂) :
    (S₁.ofHomeomorph e).Rel (S₂.ofHomeomorph e) := by
  rw [rel_iff] at hrel ⊢
  obtain ⟨h, hh⟩ := hrel
  refine ⟨h, ?_⟩
  have hcomp :
      ((e : C(M, M')).comp S₂.equiv.toFun).comp (h : C(S₁.carrier, S₂.carrier)) =
        (e : C(M, M')).comp (S₂.equiv.toFun.comp (h : C(S₁.carrier, S₂.carrier))) := by
    ext x; rfl
  change (((e : C(M, M')).comp S₂.equiv.toFun).comp (h : C(S₁.carrier, S₂.carrier))).Homotopic
    ((e : C(M, M')).comp S₁.equiv.toFun)
  rw [hcomp]
  exact homotopic_comp_left (e : C(M, M')) hh

end Basic

/-- `PaperLib.TopologicalSpace.ManifoldStructure.Rel` is an equivalence relation on
`PaperLib.TopologicalSpace.ManifoldStructure n M`. -/
theorem equivalence_rel (n : ℕ) (M : Type u) [TopologicalSpace M] :
    Equivalence (Rel (n := n) (M := M)) :=
  ⟨Rel.refl, Rel.symm, Rel.trans⟩

/-- Canonical setoid on `PaperLib.TopologicalSpace.ManifoldStructure n M` identifying
homeomorphic markings up to homotopy. -/
instance instSetoid (n : ℕ) (M : Type u) [TopologicalSpace M] :
    Setoid (ManifoldStructure.{u} n M) where
  r := Rel
  iseqv := equivalence_rel n M

end ManifoldStructure

/-! ### 2. The Topological Manifold Structure Set $\mathcal{S}^{\mathrm{TOP}}(M)$ -/

/-- The topological manifold structure set $\mathcal{S}^{\mathrm{TOP}}(M)$ of `M` in dimension
`n`, defined as the quotient of `PaperLib.TopologicalSpace.ManifoldStructure n M` by
`PaperLib.TopologicalSpace.ManifoldStructure.instSetoid n M`. -/
def TopologicalStructureSet (n : ℕ) (M : Type u) [TopologicalSpace M] : Type (u + 1) :=
  Quotient (ManifoldStructure.instSetoid n M)

/-- Definitional equation for `PaperLib.TopologicalSpace.TopologicalStructureSet`. -/
theorem topologicalStructureSet_def (n : ℕ) (M : Type u) [TopologicalSpace M] :
    TopologicalStructureSet.{u} n M = Quotient (ManifoldStructure.instSetoid n M) := by
  rfl

namespace TopologicalStructureSet

/-- Quotient projection sending a manifold structure
`S : PaperLib.TopologicalSpace.ManifoldStructure n M` to its class in
`PaperLib.TopologicalSpace.TopologicalStructureSet n M`. -/
def mk {n : ℕ} {M : Type u} [TopologicalSpace M] (S : ManifoldStructure.{u} n M) :
    TopologicalStructureSet.{u} n M :=
  Quotient.mk (ManifoldStructure.instSetoid n M) S

/-- Characterization of `PaperLib.TopologicalSpace.TopologicalStructureSet.mk` via
`PaperLib.TopologicalSpace.ManifoldStructure.Rel`. -/
@[simp, grind =]
theorem mk_eq_mk_iff {n : ℕ} {M : Type u} [TopologicalSpace M]
    {S₁ S₂ : ManifoldStructure.{u} n M} :
    mk S₁ = mk S₂ ↔ S₁.Rel S₂ :=
  Quotient.eq

/-- Quotient induction principle for `PaperLib.TopologicalSpace.TopologicalStructureSet n M`. -/
theorem ind {n : ℕ} {M : Type u} [TopologicalSpace M]
    {motive : TopologicalStructureSet.{u} n M → Prop}
    (hmk : ∀ S : ManifoldStructure.{u} n M, motive (mk S))
    (x : TopologicalStructureSet.{u} n M) : motive x :=
  Quotient.ind hmk x

/-- Quotient-lift eliminator out of `PaperLib.TopologicalSpace.TopologicalStructureSet n M`. -/
def lift {n : ℕ} {M : Type u} [TopologicalSpace M] {α : Sort*}
    (f : ManifoldStructure.{u} n M → α)
    (hf : ∀ S₁ S₂ : ManifoldStructure.{u} n M, S₁.Rel S₂ → f S₁ = f S₂) :
    TopologicalStructureSet.{u} n M → α :=
  Quotient.lift f hf

/-- Computation rule for `PaperLib.TopologicalSpace.TopologicalStructureSet.lift` on
`PaperLib.TopologicalSpace.TopologicalStructureSet.mk`. -/
@[simp]
theorem lift_mk {n : ℕ} {M : Type u} [TopologicalSpace M] {α : Sort*}
    (f : ManifoldStructure.{u} n M → α)
    (hf : ∀ S₁ S₂ : ManifoldStructure.{u} n M, S₁.Rel S₂ → f S₁ = f S₂)
    (S : ManifoldStructure.{u} n M) :
    lift f hf (mk S) = f S := by
  rfl

/-- Distinguished basepoint `[ManifoldStructure.refl n M]` in
`PaperLib.TopologicalSpace.TopologicalStructureSet n M` when `M` is a closed topological
`n`-manifold. -/
def basepoint (n : ℕ) (M : Type u) [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] : TopologicalStructureSet.{u} n M :=
  mk (ManifoldStructure.refl n M)

/-- Definitional equation for `PaperLib.TopologicalSpace.TopologicalStructureSet.basepoint`. -/
theorem basepoint_def (n : ℕ) (M : Type u) [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] :
    basepoint n M = mk (ManifoldStructure.refl n M) := by
  rfl

/-- `PaperLib.TopologicalSpace.TopologicalStructureSet n M` is inhabited by `basepoint n M`
whenever `M` is a closed topological `n`-manifold. -/
instance instInhabited (n : ℕ) (M : Type u) [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] :
    Inhabited (TopologicalStructureSet.{u} n M) :=
  ⟨basepoint n M⟩

end TopologicalStructureSet

/-! ### 3. The Borel Conjecture Predicate and Structure-Set Triviality -/

/-- **Topological Borel Rigidity Predicate**: a topological space `M : Type u` satisfies the
`n`-dimensional Borel conjecture (`PaperLib.TopologicalSpace.SatisfiesBorelConjecture n M`) if
for every closed topological `n`-manifold `N : Type u` and every homotopy equivalence `f : N ≃ₕ M`,
there exists a homeomorphism `h : N ≃ₜ M` whose underlying continuous map is homotopic to
`f.toFun`. -/
def SatisfiesBorelConjecture (n : ℕ) (M : Type u) [TopologicalSpace M] : Prop :=
  ∀ (N : Type u) [TopologicalSpace N] [T2Space N] [CompactSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) N] (f : ContinuousMap.HomotopyEquiv N M),
    ∃ h : N ≃ₜ M, f.toFun.Homotopic (h : C(N, M))

/-- Definitional equation for `PaperLib.TopologicalSpace.SatisfiesBorelConjecture`. -/
theorem satisfiesBorelConjecture_def (n : ℕ) (M : Type u) [TopologicalSpace M] :
    SatisfiesBorelConjecture n M =
      ∀ (N : Type u) [TopologicalSpace N] [T2Space N] [CompactSpace N]
        [ChartedSpace (EuclideanSpace ℝ (Fin n)) N] (f : ContinuousMap.HomotopyEquiv N M),
        ∃ h : N ≃ₜ M, f.toFun.Homotopic (h : C(N, M)) := by
  rfl

/-- Logical unfolding characterization of
`PaperLib.TopologicalSpace.SatisfiesBorelConjecture`. -/
@[grind =]
theorem satisfiesBorelConjecture_iff {n : ℕ} {M : Type u} [TopologicalSpace M] :
    SatisfiesBorelConjecture n M ↔
      ∀ (N : Type u) [TopologicalSpace N] [T2Space N] [CompactSpace N]
        [ChartedSpace (EuclideanSpace ℝ (Fin n)) N] (f : ContinuousMap.HomotopyEquiv N M),
        ∃ h : N ≃ₜ M, f.toFun.Homotopic (h : C(N, M)) := by
  rfl

/-- If a closed topological `n`-manifold `M` satisfies
`PaperLib.TopologicalSpace.SatisfiesBorelConjecture n M`, every element of
`PaperLib.TopologicalSpace.TopologicalStructureSet n M` equals
`PaperLib.TopologicalSpace.TopologicalStructureSet.basepoint n M`. -/
theorem TopologicalStructureSet.eq_basepoint_of_satisfiesBorelConjecture {n : ℕ} {M : Type u}
    [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] (hB : SatisfiesBorelConjecture n M)
    (x : TopologicalStructureSet.{u} n M) :
    x = TopologicalStructureSet.basepoint n M := by
  rw [satisfiesBorelConjecture_iff] at hB
  induction x using TopologicalStructureSet.ind with | hmk S =>
  rw [TopologicalStructureSet.basepoint_def, TopologicalStructureSet.mk_eq_mk_iff,
    ManifoldStructure.rel_iff]
  obtain ⟨h, hh⟩ := hB S.carrier S.equiv
  exact ⟨h, hh.symm⟩

/-- **Structure-Set Triviality Characterization**: for any closed topological `n`-manifold `M`,
the topological structure set $\mathcal{S}^{\mathrm{TOP}}(M)$ is a subsingleton if and only if
`PaperLib.TopologicalSpace.SatisfiesBorelConjecture n M` holds. -/
theorem subsingleton_topologicalStructureSet_iff_satisfiesBorelConjecture {n : ℕ} {M : Type u}
    [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] :
    Subsingleton (TopologicalStructureSet.{u} n M) ↔ SatisfiesBorelConjecture n M := by
  constructor
  · intro hsub
    rw [satisfiesBorelConjecture_iff]
    intro N _ _ _ _ f
    let S : ManifoldStructure.{u} n M := { carrier := N, equiv := f }
    have heq : TopologicalStructureSet.mk S = TopologicalStructureSet.basepoint n M :=
      hsub.elim _ _
    rw [TopologicalStructureSet.basepoint_def, TopologicalStructureSet.mk_eq_mk_iff,
      ManifoldStructure.rel_iff] at heq
    obtain ⟨h, hh⟩ := heq
    exact ⟨h, hh.symm⟩
  · intro hB
    refine ⟨fun x y ↦ ?_⟩
    rw [TopologicalStructureSet.eq_basepoint_of_satisfiesBorelConjecture hB x,
      TopologicalStructureSet.eq_basepoint_of_satisfiesBorelConjecture hB y]

/-! ### 4. Smallness of Compact Manifolds and Universe-Polymorphic Rigidity Transfer -/

/-- Every compact topological space `N : Type v` charted over `EuclideanSpace ℝ (Fin n)` is
`Small.{u}` in every universe `u`: compactness yields a finite subcover by chart domains, and
local injectivity of each chart embeds `N` into `Fin k × EuclideanSpace ℝ (Fin n) : Type 0`. -/
theorem small_of_compactSpace_chartedSpace (n : ℕ) (N : Type v) [TopologicalSpace N]
    [CompactSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N] : Small.{u} N := by
  classical
  have hcov : (univ : Set N) ⊆ ⋃ x : N, (chartAt (EuclideanSpace ℝ (Fin n)) x).source :=
    fun y _ ↦ mem_iUnion.mpr ⟨y, mem_chart_source (EuclideanSpace ℝ (Fin n)) y⟩
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover
    (fun x : N ↦ (chartAt (EuclideanSpace ℝ (Fin n)) x).source)
    (fun x ↦ (chartAt (EuclideanSpace ℝ (Fin n)) x).open_source) hcov
  have hmem : ∀ y : N, ∃ x : {x // x ∈ t},
      y ∈ (chartAt (EuclideanSpace ℝ (Fin n)) x.1).source := by
    intro y
    have hy := ht (mem_univ y)
    rw [mem_iUnion₂] at hy
    obtain ⟨x, hx, hyx⟩ := hy
    exact ⟨⟨x, hx⟩, hyx⟩
  let eFin : {x // x ∈ t} ≃ Fin (Fintype.card {x // x ∈ t}) := Fintype.equivFin _
  let idx : N → {x // x ∈ t} := fun y ↦ (hmem y).choose
  let φ : N → ULift.{u} (Fin (Fintype.card {x // x ∈ t}) × EuclideanSpace ℝ (Fin n)) :=
    fun y ↦ ULift.up (eFin (idx y), chartAt (EuclideanSpace ℝ (Fin n)) (idx y).1 y)
  have hinj : Function.Injective φ := by
    intro y₁ y₂ hφ
    have hpair := ULift.up.inj hφ
    have hidx : idx y₁ = idx y₂ := eFin.injective (Prod.ext_iff.mp hpair).1
    have hval : chartAt (EuclideanSpace ℝ (Fin n)) (idx y₁).1 y₁ =
        chartAt (EuclideanSpace ℝ (Fin n)) (idx y₁).1 y₂ := by
      have hval' := (Prod.ext_iff.mp hpair).2
      rwa [← hidx] at hval'
    have hy₁ : y₁ ∈ (chartAt (EuclideanSpace ℝ (Fin n)) (idx y₁).1).source :=
      (hmem y₁).choose_spec
    have hy₂ : y₂ ∈ (chartAt (EuclideanSpace ℝ (Fin n)) (idx y₁).1).source := by
      rw [hidx]; exact (hmem y₂).choose_spec
    exact (chartAt (EuclideanSpace ℝ (Fin n)) (idx y₁).1).injOn hy₁ hy₂ hval
  exact small_of_injective hinj

/-- **Universe-Polymorphic Borel Promotion**: if `M : Type u` satisfies
`PaperLib.TopologicalSpace.SatisfiesBorelConjecture n M`, then for every closed topological
`n`-manifold `N : Type v` in *any* universe `v` and every homotopy equivalence `f : N ≃ₕ M`, there
exists a homeomorphism `h : N ≃ₜ M` with `f.toFun.Homotopic (h : C(N, M))`. -/
theorem SatisfiesBorelConjecture.exists_homeomorph_homotopic {n : ℕ} {M : Type u}
    [TopologicalSpace M] (hB : SatisfiesBorelConjecture n M)
    {N : Type v} [TopologicalSpace N] [T2Space N] [CompactSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) N] (f : ContinuousMap.HomotopyEquiv N M) :
    ∃ h : N ≃ₜ M, f.toFun.Homotopic (h : C(N, M)) := by
  rw [satisfiesBorelConjecture_iff] at hB
  have : Small.{u} N := small_of_compactSpace_chartedSpace n N
  let N' : Type u := Shrink.{u} N
  let eEq : N' ≃ N := (equivShrink.{u} N).symm
  let _ : TopologicalSpace N' := _root_.TopologicalSpace.induced eEq inferInstance
  have hInd : Topology.IsInducing eEq := ⟨rfl⟩
  let eN : N' ≃ₜ N := eEq.toHomeomorphOfIsInducing hInd
  have : T2Space N' := eN.symm.t2Space
  have : CompactSpace N' := eN.symm.compactSpace
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin n)) N' := eN.symm.chartedSpace
  obtain ⟨h', hh'⟩ := hB N' (eN.toHomotopyEquiv.trans f)
  refine ⟨eN.symm.trans h', ?_⟩
  have hcomp₁ :
      ((eN.toHomotopyEquiv.trans f).toFun.comp (eN.symm : C(N, N'))) = f.toFun := by
    ext y
    change f.toFun (eN (eN.symm y)) = f.toFun y
    simp
  have hcomp₂ :
      (h' : C(N', M)).comp (eN.symm : C(N, N')) = (eN.symm.trans h' : C(N, M)) := by
    ext y; rfl
  have hhom := homotopic_comp_right hh' (eN.symm : C(N, N'))
  rwa [hcomp₁, hcomp₂] at hhom

/-- **Unbundled Homotopy-Equivalence Borel Promotion**: if `M : Type u` satisfies
`PaperLib.TopologicalSpace.SatisfiesBorelConjecture n M` and `f : C(N, M)` from a closed
topological `n`-manifold `N : Type v` admits a two-sided homotopy inverse `g : C(M, N)`, then `f`
is homotopic to a homeomorphism `h : N ≃ₜ M`. -/
theorem SatisfiesBorelConjecture.exists_homeomorph_homotopic_of_homotopyInv {n : ℕ} {M : Type u}
    [TopologicalSpace M] (hB : SatisfiesBorelConjecture n M)
    {N : Type v} [TopologicalSpace N] [T2Space N] [CompactSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) N] (f : C(N, M))
    (hf : ∃ g : C(M, N),
      (g.comp f).Homotopic (ContinuousMap.id N) ∧ (f.comp g).Homotopic (ContinuousMap.id M)) :
    ∃ h : N ≃ₜ M, f.Homotopic (h : C(N, M)) := by
  obtain ⟨g, hgf, hfg⟩ := hf
  exact hB.exists_homeomorph_homotopic
    { toFun := f, invFun := g, left_inv := hgf, right_inv := hfg }

private lemma satisfiesBorelConjecture_of_homeomorph {n : ℕ} {M : Type u} {M' : Type v}
    [TopologicalSpace M] [TopologicalSpace M'] (e : M ≃ₜ M')
    (hB : SatisfiesBorelConjecture n M) : SatisfiesBorelConjecture n M' := by
  rw [satisfiesBorelConjecture_iff]
  intro N _ _ _ _ f
  obtain ⟨h₀, hh₀⟩ := hB.exists_homeomorph_homotopic (f.trans e.symm.toHomotopyEquiv)
  refine ⟨h₀.trans e, ?_⟩
  have hcomp₁ :
      (e : C(M, M')).comp (f.trans e.symm.toHomotopyEquiv).toFun = f.toFun := by
    ext y
    change e (e.symm (f.toFun y)) = f.toFun y
    simp
  have hcomp₂ :
      (e : C(M, M')).comp (h₀ : C(N, M)) = (h₀.trans e : C(N, M')) := by
    ext y; rfl
  have hhom := homotopic_comp_left (e : C(M, M')) hh₀
  rwa [hcomp₁, hcomp₂] at hhom

/-- **Homeomorphism Invariance of the Borel Conjecture** (across arbitrary universes `u` and `v`):
homeomorphic spaces satisfy `PaperLib.TopologicalSpace.SatisfiesBorelConjecture n`
simultaneously. -/
theorem SatisfiesBorelConjecture.of_homeomorph_iff {n : ℕ} {M : Type u} {M' : Type v}
    [TopologicalSpace M] [TopologicalSpace M'] (e : M ≃ₜ M') :
    SatisfiesBorelConjecture n M ↔ SatisfiesBorelConjecture n M' :=
  ⟨satisfiesBorelConjecture_of_homeomorph e, satisfiesBorelConjecture_of_homeomorph e.symm⟩

/-! ### 5. Zero-Dimensional Rigidity and Non-Compactness Sharpness -/

/-- Every topological `0`-manifold modeled on `EuclideanSpace ℝ (Fin 0)` has the discrete
topology, since each chart source is an open singleton. -/
theorem discreteTopology_of_chartedSpace_zero (M : Type*) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 0)) M] : DiscreteTopology M := by
  rw [discreteTopology_iff_isOpen_singleton]
  intro x
  let e := chartAt (EuclideanSpace ℝ (Fin 0)) x
  have hx : x ∈ e.source := mem_chart_source (EuclideanSpace ℝ (Fin 0)) x
  have hsrc : e.source = {x} := by
    ext z
    constructor
    · intro hz
      have heq : e z = e x := Subsingleton.elim (e z) (e x)
      exact (e.left_inv hz).symm.trans ((congrArg e.symm heq).trans (e.left_inv hx))
    · rintro rfl; exact hx
  exact hsrc ▸ e.open_source

/-- Every preconnected topological `0`-manifold modeled on `EuclideanSpace ℝ (Fin 0)` is a
subsingleton. -/
theorem subsingleton_of_preconnectedSpace_chartedSpace_zero (M : Type*) [TopologicalSpace M]
    [PreconnectedSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 0)) M] : Subsingleton M := by
  have : DiscreteTopology M := discreteTopology_of_chartedSpace_zero M
  refine ⟨fun x y ↦ ?_⟩
  have hclopen : IsClopen ({x} : Set M) := ⟨isClosed_discrete _, isOpen_discrete _⟩
  rcases isClopen_iff.mp hclopen with hempty | huniv
  · exact (singleton_ne_empty x hempty).elim
  · exact (mem_singleton_iff.mp (huniv ▸ mem_univ y)).symm

private lemma eq_of_continuous_unitInterval_discrete {Y : Type*} [TopologicalSpace Y]
    [DiscreteTopology Y] {g : unitInterval → Y} (hg : Continuous g) : g 0 = g 1 :=
  (isPreconnected_univ.image g hg.continuousOn).subsingleton
    (mem_image_of_mem g (mem_univ 0)) (mem_image_of_mem g (mem_univ 1))

/-- **Unconditional Zero-Dimensional Borel Rigidity**: every topological `0`-manifold `M`
unconditionally satisfies `PaperLib.TopologicalSpace.SatisfiesBorelConjecture 0 M` under standard
Lean axioms, because homotopies into discrete spaces are constant and hence every homotopy
equivalence `N ≃ₕ M` from a `0`-manifold `N` is already a homeomorphism. -/
theorem satisfiesBorelConjecture_zero (M : Type u) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 0)) M] : SatisfiesBorelConjecture 0 M := by
  rw [satisfiesBorelConjecture_iff]
  have : DiscreteTopology M := discreteTopology_of_chartedSpace_zero M
  intro N _ _ _ _ f
  have : DiscreteTopology N := discreteTopology_of_chartedSpace_zero N
  have hleft : Function.LeftInverse f.invFun f.toFun := fun y ↦ by
    obtain ⟨H⟩ := f.left_inv
    have h01 := eq_of_continuous_unitInterval_discrete
      (g := fun t ↦ H (t, y)) (H.continuous.comp (continuous_id.prodMk continuous_const))
    exact (H.apply_zero y).symm.trans (h01.trans (H.apply_one y))
  have hright : Function.RightInverse f.invFun f.toFun := fun x ↦ by
    obtain ⟨H⟩ := f.right_inv
    have h01 := eq_of_continuous_unitInterval_discrete
      (g := fun t ↦ H (t, x)) (H.continuous.comp (continuous_id.prodMk continuous_const))
    exact (H.apply_zero x).symm.trans (h01.trans (H.apply_one x))
  let h : N ≃ₜ M :=
    { toFun := f.toFun
      invFun := f.invFun
      left_inv := hleft
      right_inv := hright
      continuous_toFun := f.toFun.continuous
      continuous_invFun := f.invFun.continuous }
  refine ⟨h, ?_⟩
  have heq : (h : C(N, M)) = f.toFun := rfl
  rw [heq]

/-- **Unconditional Zero-Dimensional Structure-Set Triviality**: for every compact topological
`0`-manifold `M`, `PaperLib.TopologicalSpace.TopologicalStructureSet 0 M` is a subsingleton under
standard Lean axioms. -/
theorem subsingleton_topologicalStructureSet_zero (M : Type u) [TopologicalSpace M]
    [CompactSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 0)) M] :
    Subsingleton (TopologicalStructureSet.{u} 0 M) := by
  have : DiscreteTopology M := discreteTopology_of_chartedSpace_zero M
  exact subsingleton_topologicalStructureSet_iff_satisfiesBorelConjecture.mpr
    (satisfiesBorelConjecture_zero M)

/-- Euclidean space `EuclideanSpace ℝ (Fin n)` is contractible and hence homotopy equivalent to
`PUnit`. -/
theorem nonempty_homotopyEquiv_euclideanSpace_punit (n : ℕ) :
    Nonempty (ContinuousMap.HomotopyEquiv (EuclideanSpace ℝ (Fin n)) PUnit.{u + 1}) :=
  ⟨{ toFun := ⟨fun _ ↦ PUnit.unit, continuous_const⟩
     invFun := ⟨fun _ ↦ 0, continuous_const⟩
     left_inv := ⟨{
       toContinuousMap :=
         ⟨fun p ↦ (p.1 : ℝ) • p.2,
           (continuous_subtype_val.comp continuous_fst).smul continuous_snd⟩
       map_zero_left := fun x ↦ zero_smul ℝ x
       map_one_left := fun x ↦ one_smul ℝ x }⟩
     right_inv := ⟨ContinuousMap.Homotopy.refl (ContinuousMap.id PUnit.{u + 1})⟩ }⟩

/-- For `n ≥ 1`, `EuclideanSpace ℝ (Fin n)` is noncompact and therefore admits no homeomorphism to
`PUnit`. -/
theorem isEmpty_homeomorph_euclideanSpace_punit {n : ℕ} (hn : 1 ≤ n) :
    IsEmpty (EuclideanSpace ℝ (Fin n) ≃ₜ PUnit.{u + 1}) := by
  refine ⟨fun e ↦ ?_⟩
  have hne : EuclideanSpace.single (⟨0, hn⟩ : Fin n) (1 : ℝ) ≠ 0 := fun h ↦ by
    have h0 : EuclideanSpace.single (⟨0, hn⟩ : Fin n) (1 : ℝ) ⟨0, hn⟩ = 0 :=
      congrFun (congrArg WithLp.ofLp h) ⟨0, hn⟩
    simp at h0
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) := ⟨_, 0, hne⟩
  exact not_compactSpace_iff.mpr inferInstance e.symm.compactSpace

/-- **Compactness Sharpness Witness (`ℝⁿ` vs. `PUnit`, `n ≥ 1`)**: `EuclideanSpace ℝ (Fin n)` is a
boundaryless Hausdorff manifold modeled on `ℝⁿ` that is homotopy equivalent to the compact
contractible space `PUnit`, yet admits no homeomorphism to `PUnit`. -/
theorem compactness_sharpness_euclideanSpace_punit {n : ℕ} (hn : 1 ≤ n) :
    Nonempty (ContinuousMap.HomotopyEquiv (EuclideanSpace ℝ (Fin n)) PUnit.{u + 1}) ∧
      IsEmpty (EuclideanSpace ℝ (Fin n) ≃ₜ PUnit.{u + 1}) :=
  ⟨nonempty_homotopyEquiv_euclideanSpace_punit n, isEmpty_homeomorph_euclideanSpace_punit hn⟩

end TopologicalSpace

namespace Homeomorph

/-- Bijection between topological structure sets induced by a homeomorphism `e : M ≃ₜ M'`. -/
def topologicalStructureSetEquiv (n : ℕ) {M M' : Type u}
    [TopologicalSpace M] [TopologicalSpace M'] (e : M ≃ₜ M') :
    TopologicalSpace.TopologicalStructureSet.{u} n M ≃
      TopologicalSpace.TopologicalStructureSet.{u} n M' where
  toFun := TopologicalSpace.TopologicalStructureSet.lift
    (fun S : TopologicalSpace.ManifoldStructure.{u} n M ↦
      TopologicalSpace.TopologicalStructureSet.mk (S.ofHomeomorph e))
    fun _ _ hrel ↦ TopologicalSpace.TopologicalStructureSet.mk_eq_mk_iff.mpr
      (TopologicalSpace.ManifoldStructure.Rel.ofHomeomorph e hrel)
  invFun := TopologicalSpace.TopologicalStructureSet.lift
    (fun S : TopologicalSpace.ManifoldStructure.{u} n M' ↦
      TopologicalSpace.TopologicalStructureSet.mk (S.ofHomeomorph e.symm))
    fun _ _ hrel ↦ TopologicalSpace.TopologicalStructureSet.mk_eq_mk_iff.mpr
      (TopologicalSpace.ManifoldStructure.Rel.ofHomeomorph e.symm hrel)
  left_inv x := by
    induction x using TopologicalSpace.TopologicalStructureSet.ind with | hmk S =>
    rw [TopologicalSpace.TopologicalStructureSet.lift_mk,
      TopologicalSpace.TopologicalStructureSet.lift_mk,
      TopologicalSpace.TopologicalStructureSet.mk_eq_mk_iff,
      TopologicalSpace.ManifoldStructure.rel_iff]
    refine ⟨_root_.Homeomorph.refl S.carrier, ?_⟩
    have heq :
        ((S.ofHomeomorph e).ofHomeomorph e.symm).equiv.toFun = S.equiv.toFun := by
      ext y
      exact e.symm_apply_apply (S.equiv.toFun y)
    exact heq ▸ ContinuousMap.Homotopic.refl S.equiv.toFun
  right_inv x := by
    induction x using TopologicalSpace.TopologicalStructureSet.ind with | hmk S =>
    rw [TopologicalSpace.TopologicalStructureSet.lift_mk,
      TopologicalSpace.TopologicalStructureSet.lift_mk,
      TopologicalSpace.TopologicalStructureSet.mk_eq_mk_iff,
      TopologicalSpace.ManifoldStructure.rel_iff]
    refine ⟨_root_.Homeomorph.refl S.carrier, ?_⟩
    have heq :
        ((S.ofHomeomorph e.symm).ofHomeomorph e).equiv.toFun = S.equiv.toFun := by
      ext y
      exact e.apply_symm_apply (S.equiv.toFun y)
    exact heq ▸ ContinuousMap.Homotopic.refl S.equiv.toFun

/-- Action of `PaperLib.Homeomorph.topologicalStructureSetEquiv` on a quotient class `mk S`. -/
@[simp]
theorem topologicalStructureSetEquiv_mk (n : ℕ) {M M' : Type u}
    [TopologicalSpace M] [TopologicalSpace M'] (e : M ≃ₜ M')
    (S : TopologicalSpace.ManifoldStructure.{u} n M) :
    topologicalStructureSetEquiv n e (TopologicalSpace.TopologicalStructureSet.mk S) =
      TopologicalSpace.TopologicalStructureSet.mk (S.ofHomeomorph e) := by
  rfl

/-- **Homeomorphism Invariance of `PaperLib.TopologicalSpace.SatisfiesBorelConjecture`**:
dot-notation alias on `e : M ≃ₜ M'`. -/
theorem satisfiesBorelConjecture_iff {n : ℕ} {M : Type u} {M' : Type v}
    [TopologicalSpace M] [TopologicalSpace M'] (e : M ≃ₜ M') :
    TopologicalSpace.SatisfiesBorelConjecture n M ↔
      TopologicalSpace.SatisfiesBorelConjecture n M' :=
  TopologicalSpace.SatisfiesBorelConjecture.of_homeomorph_iff e

end Homeomorph

end PaperLib
