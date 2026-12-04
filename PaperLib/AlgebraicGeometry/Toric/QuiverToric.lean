module

public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic
public import Mathlib.AlgebraicGeometry.Pullbacks
public import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
public import TauCeti.RingTheory.GradedAlgebra.DirectSum

import Mathlib.LinearAlgebra.FreeModule.PID

/-!
# Toric Quiver Varieties and Loop Splitting

Lattice-theoretic and algebro-geometric foundations of affine and semiprojective toric quiver
varieties over a commutative ring $R$: zero-sum vertex lattice and Gale rank identity, torus-weight
grading and $X(Q, 0) = \mathrm{Spec}\,S_0$, loop-splitting theorem
$S_0(Q) \simeq_R S_0(Q') \otimes_R R[z_l : l \in L]$ and
$X(Q, 0) \cong X(Q', 0) \times_{\mathrm{Spec}\,R} \mathbb{A}^L_R$, stability-graded ring
$S_\theta = \bigoplus_{k \ge 0} S_{k\theta}$ and $X(Q, \theta) \to X(Q, 0)$, and concrete
`[Nontrivial]` witnesses.

## Main definitions

- `PaperLib.AlgebraicGeometry.zeroSumSubmodule`,
  `PaperLib.AlgebraicGeometry.zeroSumSubmoduleEquiv`,
  `PaperLib.AlgebraicGeometry.quiverBoundaryMap`,
  `PaperLib.AlgebraicGeometry.IsConnectedQuiver`,
  `PaperLib.AlgebraicGeometry.quiverBoundaryToZeroSum`,
  `PaperLib.AlgebraicGeometry.quiverCycleLattice`: zero-sum vertex lattice, quiver boundary map,
  connectedness predicate, and cycle lattice.
- `PaperLib.AlgebraicGeometry.edgeQuiverWeight`,
  `PaperLib.AlgebraicGeometry.monomialQuiverWeight`,
  `PaperLib.AlgebraicGeometry.quiverWeightSubmodule`,
  `PaperLib.AlgebraicGeometry.quiverInvariantSubalgebra`,
  `PaperLib.AlgebraicGeometry.affineToricQuiverScheme`: torus-weight grading and affine toric
  quiver variety $X(Q, 0)$.
- `PaperLib.AlgebraicGeometry.NonLoopEdge`, `PaperLib.AlgebraicGeometry.LoopEdge`,
  `PaperLib.AlgebraicGeometry.quiverEdgeSplitEquiv`,
  `PaperLib.AlgebraicGeometry.quiverLoopSplitAmbientEquiv`,
  `PaperLib.AlgebraicGeometry.quiverInvariantToLoopMvAlgHom`: edge splitting into non-loops and
  self-loops.
- `PaperLib.AlgebraicGeometry.quiverStabilityComponent`,
  `PaperLib.AlgebraicGeometry.quiverStabilityRing`,
  `PaperLib.AlgebraicGeometry.quiverStabilityGrading`,
  `PaperLib.AlgebraicGeometry.quiverStabilityGradeZeroAlgEquiv`,
  `PaperLib.AlgebraicGeometry.semiprojectiveToricQuiverScheme`,
  `PaperLib.AlgebraicGeometry.semiprojectiveToricQuiverToAffine`: $\theta$-stability-graded ring
  and semiprojective toric quiver variety $X(Q, \theta) \to X(Q, 0)$.

## Main results

- `PaperLib.AlgebraicGeometry.finrank_zeroSumSubmodule`,
  `PaperLib.AlgebraicGeometry.quiverBoundaryToZeroSum_surjective_of_isConnectedQuiver`,
  `PaperLib.AlgebraicGeometry.finrank_quiverCycleLattice_add_card`,
  `PaperLib.AlgebraicGeometry.card_le_card_add_one_of_isConnectedQuiver`,
  `PaperLib.AlgebraicGeometry.finrank_quiverCycleLattice`: surjectivity of $\partial_0$ and Gale
  rank identity $\mathrm{rank}_{\mathbb{Z}}(M_Q) + |V| = |E| + 1$.
- `PaperLib.AlgebraicGeometry.quiverInvariantLoopSplitAlgEquiv`,
  `PaperLib.AlgebraicGeometry.affineToricQuiverSchemeLoopSplitIso`,
  `PaperLib.AlgebraicGeometry.semiprojectiveToricQuiverToAffine_comp_base`: loop-splitting
  isomorphisms and compatibility with $\mathrm{Spec}\,R$.
- `PaperLib.AlgebraicGeometry.isConnectedQuiver_twoVertexTwoEdge`,
  `PaperLib.AlgebraicGeometry.finrank_quiverCycleLattice_twoVertexTwoEdge`,
  `PaperLib.AlgebraicGeometry.nontrivial_quiverInvariantSubalgebra_twoVertexTwoEdge`,
  `PaperLib.AlgebraicGeometry.not_isConnectedQuiver_twoVertexZeroEdge`,
  `PaperLib.AlgebraicGeometry.quiverInvariantOneVertexOneLoopAlgEquiv`: concrete `[Nontrivial]`
  and negative connectedness witnesses.

## References

- K. Altmann and L. Hille, *Strong Exceptional Sequences Provided by Quivers*, Algebras and
  Representation Theory (1999), DOI `10.1023/a:1009990727521`.
- T. Hausel and B. Sturmfels, *Toric hyperkähler varieties*, Documenta Mathematica (2002),
  DOI `10.4171/dm/130`.
- D. A. Cox, J. B. Little, and H. K. Schenck, *Toric Varieties*, American Mathematical Society,
  Providence, RI (2011), DOI `10.1090/gsm/124`.
- J. Oxley, *Matroid Theory*, Oxford University Press (2011),
  DOI `10.1093/acprof:oso/9780198566946.001.0001`.
-/

public section

open _root_.AlgebraicGeometry CategoryTheory
open scoped DirectSum TensorProduct

namespace PaperLib

namespace AlgebraicGeometry

universe u

/-! ### 1. Zero-Sum Vertex Lattice and Quiver Boundary Map -/

section ZeroSumLattice

/-- The $\mathbb{Z}$-submodule $Z_V = \{f : V \to \mathbb{Z} \mid \sum_{v \in V} f(v) = 0\}$. -/
def zeroSumSubmodule (V : Type*) [Fintype V] : Submodule ℤ (V → ℤ) :=
  LinearMap.ker (∑ v : V, LinearMap.proj (R := ℤ) v)

lemma zeroSumSubmodule_def (V : Type*) [Fintype V] :
    zeroSumSubmodule V = LinearMap.ker (∑ v : V, LinearMap.proj (R := ℤ) v) := by rfl

variable {V : Type*} [Fintype V]

@[simp, grind =]
lemma mem_zeroSumSubmodule_iff {f : V → ℤ} : f ∈ zeroSumSubmodule V ↔ ∑ v : V, f v = 0 := by
  simp [zeroSumSubmodule_def]

/-- Explicit $\mathbb{Z}$-linear equivalence identifying `zeroSumSubmodule V` with the free lattice
on vertices distinct from a chosen basepoint $v_0 \in V$. -/
noncomputable def zeroSumSubmoduleEquiv (v₀ : V) :
    zeroSumSubmodule V ≃ₗ[ℤ] ({v : V // v ≠ v₀} → ℤ) where
  toFun f v := f.1 v.1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun g :=
    let _ := Classical.decEq V
    ⟨fun v ↦ if h : v = v₀ then -∑ w : {w : V // w ≠ v₀}, g w else g ⟨v, h⟩, by
      rw [mem_zeroSumSubmodule_iff, Fintype.sum_eq_add_sum_subtype_ne _ v₀]; simp only [dite_true]
      apply neg_add_eq_zero.mpr; refine Finset.sum_congr rfl fun w _ ↦ ?_; rw [dite_eq_right w.2]⟩
  left_inv f := by
    classical
    apply Subtype.ext; funext v; dsimp only; split
    · rename_i h; subst h; have hf := mem_zeroSumSubmodule_iff.mp f.2
      rw [Fintype.sum_eq_add_sum_subtype_ne _ v] at hf; exact neg_eq_of_add_eq_zero_left hf
    · rfl
  right_inv g := by classical funext w; exact dite_eq_right w.2

@[simp, grind =]
lemma zeroSumSubmoduleEquiv_apply (v₀ : V) (f : zeroSumSubmodule V) (v : {v : V // v ≠ v₀}) :
    zeroSumSubmoduleEquiv v₀ f v = f.1 v.1 := by rfl

@[simp, grind =]
lemma zeroSumSubmoduleEquiv_symm_apply_of_ne (v₀ : V) (g : {v : V // v ≠ v₀} → ℤ)
    {v : V} (hv : v ≠ v₀) : ((zeroSumSubmoduleEquiv v₀).symm g).1 v = g ⟨v, hv⟩ :=
  congrFun ((zeroSumSubmoduleEquiv v₀).apply_symm_apply g) ⟨v, hv⟩

@[simp, grind =]
lemma zeroSumSubmoduleEquiv_symm_apply_self [DecidableEq V] (v₀ : V) (g : {v : V // v ≠ v₀} → ℤ) :
    ((zeroSumSubmoduleEquiv v₀).symm g).1 v₀ = -∑ w : {w : V // w ≠ v₀}, g w := by
  have hf := mem_zeroSumSubmodule_iff.mp ((zeroSumSubmoduleEquiv v₀).symm g).2
  rw [Fintype.sum_eq_add_sum_subtype_ne _ v₀] at hf
  simp only [fun w : {w : V // w ≠ v₀} ↦ zeroSumSubmoduleEquiv_symm_apply_of_ne v₀ g w.2] at hf
  exact (neg_eq_of_add_eq_zero_left hf).symm

/-- `zeroSumSubmodule V` is a free $\mathbb{Z}$-module for any finite vertex set $V$. -/
instance instModuleFreeZeroSumSubmodule : Module.Free ℤ (zeroSumSubmodule V) := by
  classical
  rcases isEmpty_or_nonempty V with hV | ⟨⟨v₀⟩⟩
  · infer_instance
  · exact Module.Free.of_equiv (zeroSumSubmoduleEquiv v₀).symm

/-- `zeroSumSubmodule V` is a finitely generated $\mathbb{Z}$-module for any finite $V$. -/
instance instModuleFiniteZeroSumSubmodule : Module.Finite ℤ (zeroSumSubmodule V) := by
  classical
  rcases isEmpty_or_nonempty V with hV | ⟨⟨v₀⟩⟩
  · infer_instance
  · exact Module.Finite.equiv (zeroSumSubmoduleEquiv v₀).symm

/-- The $\mathbb{Z}$-rank of `zeroSumSubmodule V` equals $|V| - 1$. -/
theorem finrank_zeroSumSubmodule :
    Module.finrank ℤ (zeroSumSubmodule V) = Fintype.card V - 1 := by
  classical
  rcases isEmpty_or_nonempty V with hV | ⟨⟨v₀⟩⟩
  · have : Subsingleton (zeroSumSubmodule V) := inferInstance
    simp [Module.finrank_zero_of_subsingleton, Fintype.card_eq_zero]
  · rw [(zeroSumSubmoduleEquiv v₀).finrank_eq, Module.finrank_pi, Fintype.card_subtype_compl,
      Fintype.card_unique (α := {x : V // x = v₀})]

end ZeroSumLattice

section QuiverBoundary

variable {V E : Type*} [Fintype E]

/-- The quiver boundary map $\partial : \mathbb{Z}^E \to \mathbb{Z}^V$ sending $x$ to
$\sum_{e \in E} x(e) \cdot (\delta_{\mathrm{src}(e)} - \delta_{\mathrm{tgt}(e)})$. -/
noncomputable def quiverBoundaryMap (src tgt : E → V) : (E → ℤ) →ₗ[ℤ] (V → ℤ) where
  toFun x v :=
    let _ := Classical.decEq V
    ∑ e : E, ((if src e = v then x e else 0) - (if tgt e = v then x e else 0))
  map_add' x y := by
    classical funext v; simp only [Pi.add_apply, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun e _ ↦ by split_ifs <;> ring
  map_smul' c x := by
    classical funext v; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun e _ ↦ by split_ifs <;> ring

lemma quiverBoundaryMap_def (src tgt : E → V) [DecidableEq V] (x : E → ℤ) (v : V) :
    quiverBoundaryMap src tgt x v =
      ∑ e : E, ((if src e = v then x e else 0) - (if tgt e = v then x e else 0)) := by
  classical dsimp only [quiverBoundaryMap, LinearMap.coe_mk, AddHom.coe_mk]
  exact Finset.sum_congr rfl fun e _ ↦ by
    by_cases hs : src e = v <;> by_cases ht : tgt e = v <;> simp [hs, ht]

/-- Expansion of `quiverBoundaryMap` as a sum over edges. -/
lemma quiverBoundaryMap_eq_sum (src tgt : E → V) [DecidableEq V] (x : E → ℤ) :
    quiverBoundaryMap src tgt x =
      ∑ e : E, x e • (Pi.single (src e) (1 : ℤ) - Pi.single (tgt e) (1 : ℤ)) := by
  funext v; rw [quiverBoundaryMap_def, Finset.sum_apply]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Pi.single_apply]
  by_cases hs : src e = v <;> by_cases ht : tgt e = v <;>
    simp [hs, ht, eq_comm (a := v)]

@[simp, grind =]
lemma quiverBoundaryMap_single (src tgt : E → V) [DecidableEq E] [DecidableEq V] (e : E) :
    quiverBoundaryMap src tgt (Pi.single e (1 : ℤ)) =
      Pi.single (src e) (1 : ℤ) - Pi.single (tgt e) (1 : ℤ) := by
  rw [quiverBoundaryMap_eq_sum, Finset.sum_eq_single e]
  · simp
  · intro _ _ he'; simp [Pi.single_eq_of_ne he']
  · exact fun he ↦ absurd (Finset.mem_univ e) he

/-- A quiver $(V, E, \mathrm{src}, \mathrm{tgt})$ is connected when every pair of vertices is
joined by an undirected path of edges. -/
def IsConnectedQuiver {V E : Type*} (src tgt : E → V) : Prop :=
  ∀ u v : V, Relation.ReflTransGen
    (fun a b ↦ ∃ e : E, (src e = a ∧ tgt e = b) ∨ (src e = b ∧ tgt e = a)) u v

lemma isConnectedQuiver_def {V E : Type*} (src tgt : E → V) :
    IsConnectedQuiver src tgt ↔
      ∀ u v : V, Relation.ReflTransGen
        (fun a b ↦ ∃ e : E, (src e = a ∧ tgt e = b) ∨ (src e = b ∧ tgt e = a)) u v := by rfl

private lemma exists_boundary_eq_single_sub_of_reflTransGen (src tgt : E → V) [DecidableEq V]
    {u v : V} (h : Relation.ReflTransGen
      (fun a b ↦ ∃ e : E, (src e = a ∧ tgt e = b) ∨ (src e = b ∧ tgt e = a)) u v) :
    ∃ x : E → ℤ, quiverBoundaryMap src tgt x = Pi.single u (1 : ℤ) - Pi.single v (1 : ℤ) := by
  classical
  induction h with
  | refl => exact ⟨0, by simp⟩
  | @tail b c _ hbc ih =>
    obtain ⟨x, hx⟩ := ih; rcases hbc with ⟨e, ⟨hs, ht⟩ | ⟨hs, ht⟩⟩
    · exact ⟨x + Pi.single e 1, by rw [map_add, hx, quiverBoundaryMap_single, hs, ht]; abel⟩
    · exact ⟨x - Pi.single e 1, by rw [map_sub, hx, quiverBoundaryMap_single, hs, ht]; abel⟩

variable [Fintype V]

/-- Every image of `quiverBoundaryMap` has zero vertex sum. -/
theorem quiverBoundaryMap_mem_zeroSumSubmodule (src tgt : E → V) (x : E → ℤ) :
    quiverBoundaryMap src tgt x ∈ zeroSumSubmodule V := by
  classical
  rw [mem_zeroSumSubmodule_iff]; simp_rw [quiverBoundaryMap_def, Finset.sum_sub_distrib]
  rw [Finset.sum_comm]; conv_lhs => arg 2; rw [Finset.sum_comm]
  simp

/-- The quiver boundary map restricted in codomain to `zeroSumSubmodule V`. -/
noncomputable def quiverBoundaryToZeroSum (src tgt : E → V) : (E → ℤ) →ₗ[ℤ] zeroSumSubmodule V :=
  (quiverBoundaryMap src tgt).codRestrict _ (quiverBoundaryMap_mem_zeroSumSubmodule src tgt)

@[simp, grind =]
lemma coe_quiverBoundaryToZeroSum_apply (src tgt : E → V) (x : E → ℤ) :
    (quiverBoundaryToZeroSum src tgt x : V → ℤ) = quiverBoundaryMap src tgt x := by rfl

/-- For any connected finite quiver, $\partial : \mathbb{Z}^E \to Z_V$ is surjective. -/
theorem quiverBoundaryToZeroSum_surjective_of_isConnectedQuiver {src tgt : E → V}
    (hconn : IsConnectedQuiver src tgt) :
    Function.Surjective (quiverBoundaryToZeroSum src tgt) := by
  classical
  intro y; rcases isEmpty_or_nonempty V with hV | ⟨⟨v₀⟩⟩
  · exact ⟨0, Subtype.ext (funext fun v ↦ IsEmpty.elim hV v)⟩
  · choose xs hxs using fun v : V ↦
      exists_boundary_eq_single_sub_of_reflTransGen src tgt (hconn v v₀)
    refine ⟨∑ v : V, y.1 v • xs v, Subtype.ext ?_⟩
    rw [coe_quiverBoundaryToZeroSum_apply, map_sum]; simp_rw [map_smul, hxs]
    funext w; rw [Finset.sum_apply]
    simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, mul_sub, Finset.sum_sub_distrib]
    have h1 : ∑ v : V, y.1 v * Pi.single (M := fun _ ↦ ℤ) v 1 w = y.1 w := by
      rw [Finset.sum_eq_single w]
      · simp
      · intro _ _ hvw; simp [Pi.single_eq_of_ne (Ne.symm hvw)]
      · exact fun hw ↦ absurd (Finset.mem_univ w) hw
    rw [h1, ← Finset.sum_mul, mem_zeroSumSubmodule_iff.mp y.2, zero_mul, sub_zero]

/-- The cycle lattice $M_Q = \ker(\partial : \mathbb{Z}^E \to Z_V)$ of a finite quiver. -/
noncomputable def quiverCycleLattice (src tgt : E → V) : Submodule ℤ (E → ℤ) :=
  LinearMap.ker (quiverBoundaryToZeroSum src tgt)

@[simp, grind =]
lemma mem_quiverCycleLattice_iff (src tgt : E → V) {x : E → ℤ} :
    x ∈ quiverCycleLattice src tgt ↔ quiverBoundaryMap src tgt x = 0 := by
  rw [quiverCycleLattice, LinearMap.mem_ker, Subtype.ext_iff, coe_quiverBoundaryToZeroSum_apply,
    Submodule.coe_zero]

/-- `quiverCycleLattice src tgt` is a finitely generated $\mathbb{Z}$-module. -/
instance instModuleFiniteQuiverCycleLattice (src tgt : E → V) :
    Module.Finite ℤ (quiverCycleLattice src tgt) :=
  Module.Finite.of_injective (quiverCycleLattice src tgt).subtype Subtype.val_injective

/-- `quiverCycleLattice src tgt` is a free $\mathbb{Z}$-module. -/
instance instModuleFreeQuiverCycleLattice (src tgt : E → V) :
    Module.Free ℤ (quiverCycleLattice src tgt) :=
  Module.free_of_finite_type_torsion_free'

/-- Gale rank / first Betti number identity for a nonempty connected finite quiver:
$\mathrm{rank}_{\mathbb{Z}}(\ker \partial) + |V| = |E| + 1$. -/
theorem finrank_quiverCycleLattice_add_card [Nonempty V] {src tgt : E → V}
    (hconn : IsConnectedQuiver src tgt) :
    Module.finrank ℤ (quiverCycleLattice src tgt) + Fintype.card V = Fintype.card E + 1 := by
  obtain ⟨s, hs⟩ := Module.projective_lifting_property (quiverBoundaryToZeroSum src tgt)
    LinearMap.id (quiverBoundaryToZeroSum_surjective_of_isConnectedQuiver hconn)
  have hsec (y : zeroSumSubmodule V) : quiverBoundaryToZeroSum src tgt (s y) = y :=
    DFunLike.congr_fun hs y
  let hsplit : (E → ℤ) ≃ₗ[ℤ] quiverCycleLattice src tgt × zeroSumSubmodule V :=
    { toFun := fun x ↦
        (⟨x - s (quiverBoundaryToZeroSum src tgt x), by
            rw [quiverCycleLattice, LinearMap.mem_ker, map_sub, hsec, sub_self]⟩,
         quiverBoundaryToZeroSum src tgt x)
      map_add' := fun _ _ ↦ by ext <;> simp [sub_add_sub_comm]
      map_smul' := fun c x ↦ by
        refine Prod.ext (Subtype.ext ?_) (map_smul (quiverBoundaryToZeroSum src tgt) c x)
        change c • x - s (quiverBoundaryToZeroSum src tgt (c • x)) =
          c • (x - s (quiverBoundaryToZeroSum src tgt x))
        rw [map_smul, map_smul, smul_sub]
      invFun := fun p ↦ p.1.1 + s p.2
      left_inv := fun _ ↦ sub_add_cancel _ _
      right_inv := fun ⟨k, _⟩ ↦ by
        have hk : quiverBoundaryToZeroSum src tgt k.1 = 0 := k.2
        ext <;> simp [map_add, hk, hsec] }
  have hfin := hsplit.finrank_eq.trans (Module.finrank_prod (R := ℤ))
  rw [Module.finrank_pi, finrank_zeroSumSubmodule] at hfin
  have : 1 ≤ Fintype.card V := Fintype.card_pos; omega

/-- Every nonempty connected finite quiver satisfies $|V| \le |E| + 1$. -/
theorem card_le_card_add_one_of_isConnectedQuiver [Nonempty V] {src tgt : E → V}
    (hconn : IsConnectedQuiver src tgt) : Fintype.card V ≤ Fintype.card E + 1 := by
  have := finrank_quiverCycleLattice_add_card hconn; omega

/-- Closed-form Betti number formula $\mathrm{rank}_{\mathbb{Z}}(\ker \partial) = |E| + 1 - |V|$
for any nonempty connected finite quiver. -/
theorem finrank_quiverCycleLattice [Nonempty V] {src tgt : E → V}
    (hconn : IsConnectedQuiver src tgt) :
    Module.finrank ℤ (quiverCycleLattice src tgt) = Fintype.card E + 1 - Fintype.card V := by
  have := finrank_quiverCycleLattice_add_card hconn; omega

end QuiverBoundary

/-! ### 2. Torus-Weight Grading on `MvPolynomial E R` and Affine Toric Quiver Variety -/

section MonomialWeights

variable {V E : Type*} (src tgt : E → V)

/-- The vertex torus weight $\delta_{\mathrm{src}(e)} - \delta_{\mathrm{tgt}(e)} \in \mathbb{Z}^V$
of a single edge $e \in E$. -/
noncomputable def edgeQuiverWeight (e : E) : V → ℤ :=
  let _ := Classical.decEq V
  Pi.single (src e) (1 : ℤ) - Pi.single (tgt e) (1 : ℤ)

@[simp, grind =]
lemma edgeQuiverWeight_eq_single_sub [DecidableEq V] (e : E) :
    edgeQuiverWeight src tgt e = Pi.single (src e) (1 : ℤ) - Pi.single (tgt e) (1 : ℤ) := by
  classical
  funext v; dsimp only [edgeQuiverWeight, Pi.sub_apply]
  by_cases hs : v = src e <;> by_cases ht : v = tgt e <;> simp [hs, ht, Pi.single_apply]

/-- A loop edge $e$ with $\mathrm{src}(e) = \mathrm{tgt}(e)$ has zero torus weight. -/
@[simp, grind =]
lemma edgeQuiverWeight_eq_zero_of_eq {e : E} (h : src e = tgt e) :
    edgeQuiverWeight src tgt e = 0 := by
  classical
  rw [edgeQuiverWeight_eq_single_sub, h, sub_self]

/-- The torus weight $\sum_e m(e)(\delta_{\mathrm{src}(e)} - \delta_{\mathrm{tgt}(e)}) \in
\mathbb{Z}^V$ of a monomial exponent $m : E \to_0 \mathbb{N}$. -/
noncomputable def monomialQuiverWeight (m : E →₀ ℕ) : V → ℤ :=
  Finsupp.weight (edgeQuiverWeight src tgt) m

lemma monomialQuiverWeight_def (m : E →₀ ℕ) :
    monomialQuiverWeight src tgt m = Finsupp.weight (edgeQuiverWeight src tgt) m := by rfl

@[simp, grind =]
lemma monomialQuiverWeight_zero : monomialQuiverWeight src tgt 0 = 0 := by
  exact map_zero (Finsupp.weight (edgeQuiverWeight src tgt))

@[simp, grind =]
lemma monomialQuiverWeight_add (m₁ m₂ : E →₀ ℕ) :
    monomialQuiverWeight src tgt (m₁ + m₂) =
      monomialQuiverWeight src tgt m₁ + monomialQuiverWeight src tgt m₂ := by
  exact map_add (Finsupp.weight (edgeQuiverWeight src tgt)) m₁ m₂

@[simp, grind =]
lemma monomialQuiverWeight_single [DecidableEq V] (e : E) (n : ℕ) :
    monomialQuiverWeight src tgt (Finsupp.single e n) =
      (n : ℤ) • (Pi.single (src e) (1 : ℤ) - Pi.single (tgt e) (1 : ℤ)) := by
  rw [monomialQuiverWeight_def, Finsupp.weight_single, edgeQuiverWeight_eq_single_sub,
    natCast_zsmul]

/-- For finite $E$, `monomialQuiverWeight` agrees with `quiverBoundaryMap` on $(m(e))_{e \in E}$. -/
lemma monomialQuiverWeight_eq_quiverBoundaryMap [Fintype E] (m : E →₀ ℕ) :
    monomialQuiverWeight src tgt m = quiverBoundaryMap src tgt (fun e ↦ (m e : ℤ)) := by
  classical
  rw [monomialQuiverWeight_def, Finsupp.weight_eq_sum, quiverBoundaryMap_eq_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [edgeQuiverWeight_eq_single_sub, natCast_zsmul]

end MonomialWeights

section WeightGrading

variable (R : Type*) [CommSemiring R] {V E : Type*} (src tgt : E → V)

/-- The $R$-submodule of polynomials in `MvPolynomial E R` homogeneous of torus weight $w$. -/
noncomputable def quiverWeightSubmodule (w : V → ℤ) : Submodule R (MvPolynomial E R) :=
  MvPolynomial.weightedHomogeneousSubmodule R (edgeQuiverWeight src tgt) w

lemma quiverWeightSubmodule_def (w : V → ℤ) :
    quiverWeightSubmodule R src tgt w =
      MvPolynomial.weightedHomogeneousSubmodule R (edgeQuiverWeight src tgt) w := by rfl

@[grind =]
lemma mem_quiverWeightSubmodule_iff {w : V → ℤ} {p : MvPolynomial E R} :
    p ∈ quiverWeightSubmodule R src tgt w ↔
      ∀ m ∈ p.support, monomialQuiverWeight src tgt m = w := by
  rw [quiverWeightSubmodule_def, MvPolynomial.mem_weightedHomogeneousSubmodule,
    MvPolynomial.IsWeightedHomogeneous]
  exact forall_congr' fun _ ↦ by rw [MvPolynomial.mem_support_iff, monomialQuiverWeight_def]

/-- Multiplicative `SetLike.GradedMonoid` instance on `quiverWeightSubmodule R src tgt`. -/
noncomputable instance instGradedMonoidQuiverWeightSubmodule :
    SetLike.GradedMonoid (quiverWeightSubmodule R src tgt) :=
  MvPolynomial.WeightedHomogeneousSubmodule.gradedMonoid

/-- The product of polynomials of torus weights $w_1$ and $w_2$ has torus weight $w_1 + w_2$. -/
theorem mul_mem_quiverWeightSubmodule {w₁ w₂ : V → ℤ} {p q : MvPolynomial E R}
    (hp : p ∈ quiverWeightSubmodule R src tgt w₁) (hq : q ∈ quiverWeightSubmodule R src tgt w₂) :
    p * q ∈ quiverWeightSubmodule R src tgt (w₁ + w₂) := SetLike.mul_mem_graded hp hq

/-- Every scalar polynomial $C(r)$ has torus weight $0$. -/
theorem C_mem_quiverWeightSubmodule_zero (r : R) :
    MvPolynomial.C r ∈ quiverWeightSubmodule R src tgt 0 :=
  SetLike.algebraMap_mem_graded (quiverWeightSubmodule R src tgt) r

/-- Every monomial $r \cdot z^m$ has torus weight `monomialQuiverWeight src tgt m`. -/
theorem monomial_mem_quiverWeightSubmodule (m : E →₀ ℕ) (r : R) :
    MvPolynomial.monomial m r ∈ quiverWeightSubmodule R src tgt (monomialQuiverWeight src tgt m)
      := by
  exact MvPolynomial.isWeightedHomogeneous_monomial (edgeQuiverWeight src tgt) m r rfl

/-- Each edge coordinate variable $X_e$ has torus weight `edgeQuiverWeight src tgt e`. -/
theorem X_mem_quiverWeightSubmodule (e : E) :
    MvPolynomial.X e ∈ quiverWeightSubmodule R src tgt (edgeQuiverWeight src tgt e) := by
  exact MvPolynomial.isWeightedHomogeneous_X R (edgeQuiverWeight src tgt) e

/-- The torus-invariant $R$-subalgebra $S_0 = R[z_e : e \in E]^T$ of weight-$0$ polynomials. -/
@[expose] noncomputable def quiverInvariantSubalgebra : Subalgebra R (MvPolynomial E R) :=
  SetLike.GradeZero.subalgebra (quiverWeightSubmodule R src tgt)

lemma quiverInvariantSubalgebra_def :
    quiverInvariantSubalgebra R src tgt =
      SetLike.GradeZero.subalgebra (quiverWeightSubmodule R src tgt) := by rfl

@[grind =]
lemma mem_quiverInvariantSubalgebra_iff {p : MvPolynomial E R} :
    p ∈ quiverInvariantSubalgebra R src tgt ↔
      ∀ m ∈ p.support, monomialQuiverWeight src tgt m = 0 := by
  exact mem_quiverWeightSubmodule_iff R src tgt

/-- Every monomial of torus weight $0$ lies in `quiverInvariantSubalgebra R src tgt`. -/
theorem monomial_mem_quiverInvariantSubalgebra {m : E →₀ ℕ}
    (hm : monomialQuiverWeight src tgt m = 0) (r : R) :
    MvPolynomial.monomial m r ∈ quiverInvariantSubalgebra R src tgt := by
  have h := monomial_mem_quiverWeightSubmodule R src tgt m r; rwa [hm] at h

end WeightGrading

/-- The affine toric quiver variety $X(Q, 0) = \mathrm{Spec}(R[z_e : e \in E]^T)$ over $R$. -/
@[expose] noncomputable def affineToricQuiverScheme (R : Type u) [CommRing R] {V : Type*}
    {E : Type u} (src tgt : E → V) : Scheme :=
  Spec (.of (quiverInvariantSubalgebra R src tgt))

/-! ### 3. Loop-Splitting Theorem -/

section LoopSplitting

/-- The subtype of non-loop edges $\{e \in E \mid \mathrm{src}(e) \ne \mathrm{tgt}(e)\}$. -/
abbrev NonLoopEdge {V E : Type*} (src tgt : E → V) : Type _ := {e : E // src e ≠ tgt e}

/-- The subtype of loop edges $\{e \in E \mid \mathrm{src}(e) = \mathrm{tgt}(e)\}$. -/
abbrev LoopEdge {V E : Type*} (src tgt : E → V) : Type _ := {e : E // src e = tgt e}

/-- Canonical equivalence splitting the edge set $E$ into non-loop edges and loops. -/
noncomputable def quiverEdgeSplitEquiv {V E : Type*} (src tgt : E → V) :
    E ≃ NonLoopEdge src tgt ⊕ LoopEdge src tgt :=
  let _ := Classical.decPred (fun e : E ↦ src e = tgt e)
  { toFun := fun e ↦ if h : src e = tgt e then Sum.inr ⟨e, h⟩ else Sum.inl ⟨e, h⟩
    invFun := Sum.elim Subtype.val Subtype.val
    left_inv := fun _ ↦ by dsimp only; split_ifs <;> rfl
    right_inv := fun x ↦ by rcases x with ⟨_, he⟩ | ⟨_, he⟩ <;> simp [he] }

variable (R : Type*) [CommSemiring R] {V E : Type*} (src tgt : E → V)

/-- Ambient $R$-algebra isomorphism separating loop variables from non-loop variables:
$R[z_e : e \in E] \simeq_R (R[z_e : e \in E'])[z_l : l \in L]$. -/
noncomputable def quiverLoopSplitAmbientEquiv :
    MvPolynomial E R ≃ₐ[R]
      MvPolynomial (LoopEdge src tgt) (MvPolynomial (NonLoopEdge src tgt) R) :=
  (MvPolynomial.renameEquiv R (quiverEdgeSplitEquiv src tgt)).trans
    ((MvPolynomial.renameEquiv R (Equiv.sumComm (NonLoopEdge src tgt) (LoopEdge src tgt))).trans
      (MvPolynomial.sumAlgEquiv R (LoopEdge src tgt) (NonLoopEdge src tgt)))

@[simp, grind =]
lemma quiverLoopSplitAmbientEquiv_X_nonLoop (e : NonLoopEdge src tgt) :
    quiverLoopSplitAmbientEquiv R src tgt (MvPolynomial.X e.1) =
      MvPolynomial.C (MvPolynomial.X e) := by
  classical simp [quiverLoopSplitAmbientEquiv, quiverEdgeSplitEquiv, e.2,
    MvPolynomial.sumAlgEquiv_X_inr]

@[simp, grind =]
lemma quiverLoopSplitAmbientEquiv_X_loop (l : LoopEdge src tgt) :
    quiverLoopSplitAmbientEquiv R src tgt (MvPolynomial.X l.1) = MvPolynomial.X l := by
  classical simp [quiverLoopSplitAmbientEquiv, quiverEdgeSplitEquiv, l.2,
    MvPolynomial.sumAlgEquiv_X_inl]

@[simp, grind =]
lemma quiverLoopSplitAmbientEquiv_rename_nonLoop (p : MvPolynomial (NonLoopEdge src tgt) R) :
    quiverLoopSplitAmbientEquiv R src tgt (MvPolynomial.rename Subtype.val p) =
      MvPolynomial.C p := by
  induction p using MvPolynomial.induction_on with
  | C _ => simp [quiverLoopSplitAmbientEquiv, MvPolynomial.sumAlgEquiv_C_inl]
  | add _ _ h₁ h₂ => simp [map_add, h₁, h₂]
  | mul_X _ _ hp => simp [map_mul, hp]

@[simp, grind =]
lemma quiverLoopSplitAmbientEquiv_rename_loop (q : MvPolynomial (LoopEdge src tgt) R) :
    quiverLoopSplitAmbientEquiv R src tgt (MvPolynomial.rename Subtype.val q) =
      MvPolynomial.map MvPolynomial.C q := by
  induction q using MvPolynomial.induction_on with
  | C _ => simp [quiverLoopSplitAmbientEquiv, MvPolynomial.sumAlgEquiv_C_inl]
  | add _ _ h₁ h₂ => simp [map_add, h₁, h₂]
  | mul_X _ _ hq => simp [map_mul, hq]

private lemma quiverLoopSplitAmbientEquiv_monomial (m : E →₀ ℕ) (r : R) :
    ∃ (mN : NonLoopEdge src tgt →₀ ℕ) (mL : LoopEdge src tgt →₀ ℕ),
      m = Finsupp.mapDomain Subtype.val mN + Finsupp.mapDomain Subtype.val mL ∧
      quiverLoopSplitAmbientEquiv R src tgt (MvPolynomial.monomial m r) =
        MvPolynomial.monomial mL (MvPolynomial.monomial mN r) := by
  classical
  let mN : NonLoopEdge src tgt →₀ ℕ := m.comapDomain Subtype.val Subtype.val_injective.injOn
  let mL : LoopEdge src tgt →₀ ℕ := m.comapDomain Subtype.val Subtype.val_injective.injOn
  have hm : m = Finsupp.mapDomain Subtype.val mN + Finsupp.mapDomain Subtype.val mL := by
    ext e; simp only [Finsupp.add_apply]; by_cases h : src e = tgt e
    · rw [show Finsupp.mapDomain Subtype.val mN e = 0 by
        rw [Finsupp.mapDomain_of_notMem_range]; rintro ⟨⟨_, he'⟩, rfl⟩; exact he' h, zero_add]
      simpa [mL] using (Finsupp.mapDomain_apply_of_injective
        (f := (Subtype.val : LoopEdge src tgt → E)) Subtype.val_injective mL ⟨e, h⟩).symm
    · rw [show Finsupp.mapDomain Subtype.val mL e = 0 by
        rw [Finsupp.mapDomain_of_notMem_range]; rintro ⟨⟨_, he'⟩, rfl⟩; exact h he', add_zero]
      simpa [mN] using (Finsupp.mapDomain_apply_of_injective
        (f := (Subtype.val : NonLoopEdge src tgt → E)) Subtype.val_injective mN ⟨e, h⟩).symm
  refine ⟨mN, mL, hm, ?_⟩
  have hprod : MvPolynomial.monomial m r =
      MvPolynomial.rename Subtype.val (MvPolynomial.monomial mN r) *
        MvPolynomial.rename Subtype.val (MvPolynomial.monomial mL (1 : R)) := by
    rw [MvPolynomial.rename_monomial, MvPolynomial.rename_monomial,
      MvPolynomial.monomial_mul_monomial, mul_one, ← hm]
  rw [hprod, map_mul, quiverLoopSplitAmbientEquiv_rename_nonLoop,
    quiverLoopSplitAmbientEquiv_rename_loop, MvPolynomial.map_monomial, map_one,
    MvPolynomial.C_mul_monomial, mul_one]

/-- Every loop variable $X_l$ lies in `quiverInvariantSubalgebra R src tgt`. -/
theorem X_loop_mem_quiverInvariantSubalgebra (l : LoopEdge src tgt) :
    MvPolynomial.X l.1 ∈ quiverInvariantSubalgebra R src tgt := by
  have hx := X_mem_quiverWeightSubmodule R src tgt l.1
  rwa [edgeQuiverWeight_eq_zero_of_eq src tgt l.2] at hx

private lemma monomialQuiverWeight_mapDomain_nonLoop (m : NonLoopEdge src tgt →₀ ℕ) :
    monomialQuiverWeight src tgt (Finsupp.mapDomain Subtype.val m) =
      monomialQuiverWeight (src ∘ Subtype.val) (tgt ∘ Subtype.val) m := by
  classical
  rw [monomialQuiverWeight_def, monomialQuiverWeight_def, Finsupp.weight_apply,
    Finsupp.weight_apply, Finsupp.sum_mapDomain_index_inj Subtype.val_injective]
  exact Finsupp.sum_congr fun _ _ ↦ by simp [edgeQuiverWeight_eq_single_sub]

private lemma monomialQuiverWeight_mapDomain_loop (m : LoopEdge src tgt →₀ ℕ) :
    monomialQuiverWeight src tgt (Finsupp.mapDomain Subtype.val m) = 0 := by
  classical
  rw [monomialQuiverWeight_def, Finsupp.weight_apply,
    Finsupp.sum_mapDomain_index_inj Subtype.val_injective]
  exact Finset.sum_eq_zero fun l _ ↦ by dsimp only; rw [edgeQuiverWeight_eq_zero_of_eq _ _ l.2,
    smul_zero]

/-- Renaming a torus-invariant polynomial on the non-loop subquiver yields a torus-invariant
polynomial on the ambient quiver. -/
theorem rename_nonLoop_mem_quiverInvariantSubalgebra
    (p : quiverInvariantSubalgebra R (src ∘ Subtype.val : NonLoopEdge src tgt → V)
      (tgt ∘ Subtype.val)) :
    MvPolynomial.rename (Subtype.val : NonLoopEdge src tgt → E) p.1 ∈
      quiverInvariantSubalgebra R src tgt := by
  rw [p.1.as_sum, map_sum]; refine sum_mem fun m hm ↦ ?_
  rw [MvPolynomial.rename_monomial]
  exact monomial_mem_quiverInvariantSubalgebra R src tgt
    (by rw [monomialQuiverWeight_mapDomain_nonLoop]
        exact (mem_quiverInvariantSubalgebra_iff R _ _).mp p.2 m hm) _

/-- Renaming any polynomial in the loop variables yields a torus-invariant polynomial. -/
theorem rename_loop_mem_quiverInvariantSubalgebra (q : MvPolynomial (LoopEdge src tgt) R) :
    MvPolynomial.rename (Subtype.val : LoopEdge src tgt → E) q ∈
      quiverInvariantSubalgebra R src tgt := by
  induction q using MvPolynomial.induction_on with
  | C r => rw [MvPolynomial.rename_C]; exact algebraMap_mem _ r
  | add _ _ h₁ h₂ => rw [map_add]; exact add_mem h₁ h₂
  | mul_X _ l hq =>
    rw [map_mul, MvPolynomial.rename_X]
    exact mul_mem hq (X_loop_mem_quiverInvariantSubalgebra R src tgt l)

/-- Each loop-monomial coefficient of `quiverLoopSplitAmbientEquiv` on an invariant polynomial
belongs to the non-loop invariant subalgebra. -/
theorem coeff_quiverLoopSplitAmbientEquiv_mem
    (p : quiverInvariantSubalgebra R src tgt) (d : LoopEdge src tgt →₀ ℕ) :
    (quiverLoopSplitAmbientEquiv R src tgt p.1).coeff d ∈
      quiverInvariantSubalgebra R (src ∘ Subtype.val : NonLoopEdge src tgt → V)
        (tgt ∘ Subtype.val) := by
  classical
  rw [p.1.as_sum, map_sum, MvPolynomial.coeff_sum]; refine sum_mem fun m hm ↦ ?_
  obtain ⟨mN, mL, hm_eq, hmon⟩ := quiverLoopSplitAmbientEquiv_monomial R src tgt m (p.1.coeff m)
  rw [hmon, MvPolynomial.coeff_monomial]; split_ifs with h
  · have hm0 := (mem_quiverInvariantSubalgebra_iff R src tgt).mp p.2 m hm
    rw [hm_eq, monomialQuiverWeight_add, monomialQuiverWeight_mapDomain_nonLoop,
      monomialQuiverWeight_mapDomain_loop, add_zero] at hm0
    exact monomial_mem_quiverInvariantSubalgebra R _ _ hm0 _
  · exact zero_mem _

end LoopSplitting

section LoopSplittingAlg

variable (R : Type*) [CommRing R] {V E : Type*} (src tgt : E → V)

/-- Canonical $R$-algebra homomorphism $S_0(Q) \to S_0(Q')[z_l : l \in L]$. -/
noncomputable def quiverInvariantToLoopMvAlgHom :
    quiverInvariantSubalgebra R src tgt →ₐ[R]
      MvPolynomial (LoopEdge src tgt)
        (quiverInvariantSubalgebra R (src ∘ Subtype.val : NonLoopEdge src tgt → V)
          (tgt ∘ Subtype.val)) where
  toFun p := AddMonoidAlgebra.ofCoeff <| Finsupp.ofSupportFinite
    (fun d ↦ ⟨(quiverLoopSplitAmbientEquiv R src tgt p.1).coeff d,
      coeff_quiverLoopSplitAmbientEquiv_mem R src tgt p d⟩)
    (Set.Finite.subset (quiverLoopSplitAmbientEquiv R src tgt p.1).support.finite_toSet
      fun d hd ↦ MvPolynomial.mem_support_iff.mpr fun h0 ↦ hd (Subtype.ext h0))
  map_one' := by
    classical
    apply MvPolynomial.ext; intro d; apply Subtype.ext
    simp only [Finsupp.ofSupportFinite_coe, Subalgebra.coe_one, map_one, MvPolynomial.coeff_one]
    split_ifs <;> rfl
  map_mul' p q := by
    classical
    apply MvPolynomial.ext; intro d; apply Subtype.ext
    simp only [Finsupp.ofSupportFinite_coe, Subalgebra.coe_mul, map_mul, MvPolynomial.coeff_mul,
      AddSubmonoidClass.coe_finsetSum]
  map_zero' := by
    apply MvPolynomial.ext; intro d; apply Subtype.ext
    simp only [Finsupp.ofSupportFinite_coe, ZeroMemClass.coe_zero, map_zero,
      AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply]
  map_add' p q := by
    apply MvPolynomial.ext; intro d; apply Subtype.ext
    simp only [Finsupp.ofSupportFinite_coe, Subalgebra.coe_add, map_add,
      AddMonoidAlgebra.coeff_add, Finsupp.coe_add, Pi.add_apply]
  commutes' r := by
    classical
    set S₀' := quiverInvariantSubalgebra R (src ∘ Subtype.val : NonLoopEdge src tgt → V)
      (tgt ∘ Subtype.val)
    apply MvPolynomial.ext; intro d; apply Subtype.ext
    simp only [Finsupp.ofSupportFinite_coe, Subalgebra.coe_algebraMap, AlgEquiv.commutes]
    rw [IsScalarTower.algebraMap_apply R (MvPolynomial (NonLoopEdge src tgt) R)
        (MvPolynomial (LoopEdge src tgt) (MvPolynomial (NonLoopEdge src tgt) R)),
      IsScalarTower.algebraMap_apply R S₀' (MvPolynomial (LoopEdge src tgt) S₀'),
      MvPolynomial.algebraMap_eq, MvPolynomial.algebraMap_eq, MvPolynomial.algebraMap_eq,
      MvPolynomial.coeff_C, MvPolynomial.coeff_C]
    split_ifs <;> rfl

@[simp, grind =]
lemma coeff_quiverInvariantToLoopMvAlgHom (p : quiverInvariantSubalgebra R src tgt)
    (d : LoopEdge src tgt →₀ ℕ) :
    ((quiverInvariantToLoopMvAlgHom R src tgt p).coeff d : MvPolynomial (NonLoopEdge src tgt) R) =
      (quiverLoopSplitAmbientEquiv R src tgt p.1).coeff d := by
  simp only [quiverInvariantToLoopMvAlgHom, AlgHom.coe_mk, RingHom.coe_mk, MonoidHom.coe_mk,
    OneHom.coe_mk, Finsupp.ofSupportFinite_coe]

/-- **Loop-Splitting Theorem** (algebra level): over any commutative ring $R$, splitting a quiver
$Q$ into its non-loop subquiver $Q'$ and its loop set $L$ gives an explicit $R$-algebra isomorphism
$S_0(Q) \simeq_R S_0(Q') \otimes_R R[z_l : l \in L]$. -/
noncomputable def quiverInvariantLoopSplitAlgEquiv :
    quiverInvariantSubalgebra R src tgt ≃ₐ[R]
      TensorProduct R
        (quiverInvariantSubalgebra R (src ∘ Subtype.val : NonLoopEdge src tgt → V)
          (tgt ∘ Subtype.val))
        (MvPolynomial (LoopEdge src tgt) R) :=
  let S₀' := quiverInvariantSubalgebra R (src ∘ Subtype.val : NonLoopEdge src tgt → V)
    (tgt ∘ Subtype.val)
  let g : TensorProduct R S₀' (MvPolynomial (LoopEdge src tgt) R) →ₐ[R]
      quiverInvariantSubalgebra R src tgt :=
    Algebra.TensorProduct.lift
      (((MvPolynomial.rename (Subtype.val : NonLoopEdge src tgt → E)).comp S₀'.val).codRestrict
        (quiverInvariantSubalgebra R src tgt)
        (rename_nonLoop_mem_quiverInvariantSubalgebra R src tgt))
      ((MvPolynomial.rename (Subtype.val : LoopEdge src tgt → E)).codRestrict
        (quiverInvariantSubalgebra R src tgt)
        (rename_loop_mem_quiverInvariantSubalgebra R src tgt))
      (fun _ _ ↦ Commute.all _ _)
  have hgtmul (p : S₀') (q : MvPolynomial (LoopEdge src tgt) R) :
      (g (p ⊗ₜ[R] q) : MvPolynomial E R) =
        MvPolynomial.rename Subtype.val p.1 * MvPolynomial.rename Subtype.val q := rfl
  AlgEquiv.ofAlgHom
    (((MvPolynomial.algebraTensorAlgEquiv R _).symm.toAlgHom.restrictScalars R).comp
      (quiverInvariantToLoopMvAlgHom R src tgt))
    g
    (by
      classical
      apply Algebra.TensorProduct.ext
      · apply AlgHom.ext; intro p
        apply (MvPolynomial.algebraTensorAlgEquiv R _).injective
        apply MvPolynomial.ext; intro d; apply Subtype.ext
        simp only [AlgHom.comp_apply, AlgHom.id_apply, AlgHom.coe_restrictScalars',
          AlgEquiv.coe_toAlgHom, AlgEquiv.apply_symm_apply, Algebra.TensorProduct.includeLeft_apply,
          MvPolynomial.algebraTensorAlgEquiv_tmul, map_one, coeff_quiverInvariantToLoopMvAlgHom,
          hgtmul, mul_one, quiverLoopSplitAmbientEquiv_rename_nonLoop, MvPolynomial.coeff_C,
          Algebra.smul_def, MvPolynomial.algebraMap_eq]
        split_ifs <;> rfl
      · apply MvPolynomial.algHom_ext; intro l
        apply (MvPolynomial.algebraTensorAlgEquiv R _).injective
        apply MvPolynomial.ext; intro d; apply Subtype.ext
        simp only [AlgHom.comp_apply, AlgHom.id_apply, AlgHom.coe_restrictScalars',
          AlgEquiv.coe_toAlgHom, AlgEquiv.apply_symm_apply,
          Algebra.TensorProduct.includeRight_apply, MvPolynomial.algebraTensorAlgEquiv_tmul,
          one_smul, MvPolynomial.map_X, coeff_quiverInvariantToLoopMvAlgHom, hgtmul,
          Subalgebra.coe_one, map_one, one_mul, MvPolynomial.rename_X,
          quiverLoopSplitAmbientEquiv_X_loop, MvPolynomial.coeff_X]
        split_ifs <;> rfl)
    (by
      classical
      apply AlgHom.ext; intro p; apply Subtype.ext
      have haux : ∀ z : MvPolynomial (LoopEdge src tgt) S₀',
          quiverLoopSplitAmbientEquiv R src tgt
            (g ((MvPolynomial.algebraTensorAlgEquiv R S₀').symm z)).1 =
            MvPolynomial.map S₀'.val.toRingHom z := by
        intro z; induction z using MvPolynomial.induction_on with
        | C a =>
          have hC : (MvPolynomial.algebraTensorAlgEquiv R S₀').symm (MvPolynomial.C a) =
              a ⊗ₜ[R] (1 : MvPolynomial (LoopEdge src tgt) R) := by
            apply (MvPolynomial.algebraTensorAlgEquiv R S₀').injective
            simp [Algebra.smul_def, MvPolynomial.algebraMap_eq]
          rw [hC, MvPolynomial.map_C, hgtmul, map_one, mul_one,
            quiverLoopSplitAmbientEquiv_rename_nonLoop]; rfl
        | add _ _ h₁ h₂ => simp only [map_add, Subalgebra.coe_add, h₁, h₂]
        | mul_X _ _ hz =>
          rw [map_mul, MvPolynomial.algebraTensorAlgEquiv_symm_X, map_mul, Subalgebra.coe_mul,
            map_mul, hz, map_mul, MvPolynomial.map_X, hgtmul, Subalgebra.coe_one, map_one, one_mul,
            MvPolynomial.rename_X, quiverLoopSplitAmbientEquiv_X_loop]
      refine (quiverLoopSplitAmbientEquiv R src tgt).injective ?_
      simp only [AlgHom.comp_apply, AlgHom.id_apply, AlgHom.coe_restrictScalars',
        AlgEquiv.coe_toAlgHom]
      rw [haux]; apply MvPolynomial.ext; intro d
      rw [MvPolynomial.coeff_map]; exact coeff_quiverInvariantToLoopMvAlgHom R src tgt p d)

lemma quiverInvariantLoopSplitAlgEquiv_apply (p : quiverInvariantSubalgebra R src tgt) :
    quiverInvariantLoopSplitAlgEquiv R src tgt p =
      (MvPolynomial.algebraTensorAlgEquiv R _).symm (quiverInvariantToLoopMvAlgHom R src tgt p)
        := by
  rfl

@[simp, grind =]
lemma quiverInvariantLoopSplitAlgEquiv_symm_tmul
    (p : quiverInvariantSubalgebra R (src ∘ Subtype.val : NonLoopEdge src tgt → V)
      (tgt ∘ Subtype.val))
    (q : MvPolynomial (LoopEdge src tgt) R) :
    ((quiverInvariantLoopSplitAlgEquiv R src tgt).symm (p ⊗ₜ[R] q) : MvPolynomial E R) =
      MvPolynomial.rename Subtype.val p.1 * MvPolynomial.rename Subtype.val q := by rfl

@[simp, grind =]
lemma quiverInvariantLoopSplitAlgEquiv_rename_nonLoop
    (p : quiverInvariantSubalgebra R (src ∘ Subtype.val : NonLoopEdge src tgt → V)
      (tgt ∘ Subtype.val)) :
    quiverInvariantLoopSplitAlgEquiv R src tgt
        ⟨MvPolynomial.rename Subtype.val p.1,
          rename_nonLoop_mem_quiverInvariantSubalgebra R src tgt p⟩ =
      p ⊗ₜ[R] 1 := by
  apply (quiverInvariantLoopSplitAlgEquiv R src tgt).symm.injective; apply Subtype.ext
  rw [AlgEquiv.symm_apply_apply, quiverInvariantLoopSplitAlgEquiv_symm_tmul]; simp

@[simp, grind =]
lemma quiverInvariantLoopSplitAlgEquiv_X_loop (l : LoopEdge src tgt) :
    quiverInvariantLoopSplitAlgEquiv R src tgt
        ⟨MvPolynomial.X l.1, X_loop_mem_quiverInvariantSubalgebra R src tgt l⟩ =
      1 ⊗ₜ[R] MvPolynomial.X l := by
  apply (quiverInvariantLoopSplitAlgEquiv R src tgt).symm.injective; apply Subtype.ext
  rw [AlgEquiv.symm_apply_apply, quiverInvariantLoopSplitAlgEquiv_symm_tmul]; simp

end LoopSplittingAlg

/-- **Loop-Splitting Theorem** (scheme level): over any commutative ring $R$, the affine toric
quiver variety splits as $X(Q, 0) \cong X(Q', 0) \times_{\mathrm{Spec}\,R} \mathbb{A}^L_R$. -/
noncomputable def affineToricQuiverSchemeLoopSplitIso (R : Type u) [CommRing R]
    {V : Type*} {E : Type u} (src tgt : E → V) :
    affineToricQuiverScheme R src tgt ≅
      Limits.pullback
        (Spec.map (CommRingCat.ofHom (algebraMap R (quiverInvariantSubalgebra R
          (src ∘ Subtype.val : NonLoopEdge src tgt → V) (tgt ∘ Subtype.val)))))
        (Spec.map (CommRingCat.ofHom (algebraMap R (MvPolynomial (LoopEdge src tgt) R)))) :=
  (Scheme.Spec.mapIso
      (quiverInvariantLoopSplitAlgEquiv R src tgt).symm.toRingEquiv.toCommRingCatIso.op) ≪≫
    (pullbackSpecIso R
      (quiverInvariantSubalgebra R (src ∘ Subtype.val : NonLoopEdge src tgt → V)
        (tgt ∘ Subtype.val))
      (MvPolynomial (LoopEdge src tgt) R)).symm

/-! ### 4. Stability-Graded Ring and Semiprojective Toric Quiver Variety -/

section SemiprojectiveToricQuiver

variable (R : Type*) [CommSemiring R] {V E : Type*} (src tgt : E → V) (θ : V → ℤ)

/-- The degree-$k$ homogeneous component $S_{k\theta} \subseteq R[z_e : e \in E]$ associated to a
stability parameter $\theta : V \to \mathbb{Z}$. -/
@[expose] noncomputable def quiverStabilityComponent (k : ℕ) : Submodule R (MvPolynomial E R) :=
  quiverWeightSubmodule R src tgt (k • θ)

@[grind =]
lemma mem_quiverStabilityComponent_iff (k : ℕ) {p : MvPolynomial E R} :
    p ∈ quiverStabilityComponent R src tgt θ k ↔
      ∀ m ∈ p.support, monomialQuiverWeight src tgt m = k • θ := by
  exact mem_quiverWeightSubmodule_iff R src tgt

/-- The degree-$0$ stability component equals the torus-invariant subalgebra. -/
@[simp, grind =]
lemma quiverStabilityComponent_zero :
    quiverStabilityComponent R src tgt θ 0 =
      (quiverInvariantSubalgebra R src tgt).toSubmodule := by
  ext p
  simp only [Subalgebra.mem_toSubmodule, mem_quiverStabilityComponent_iff,
    mem_quiverInvariantSubalgebra_iff, zero_smul]

/-- Multiplicative `SetLike.GradedMonoid` instance on `quiverStabilityComponent`. -/
noncomputable instance instGradedMonoidQuiverStabilityComponent :
    SetLike.GradedMonoid (quiverStabilityComponent R src tgt θ) where
  one_mem := by
    rw [quiverStabilityComponent, zero_smul]; exact one_mem (quiverInvariantSubalgebra R src tgt)
  mul_mem i j p q hp hq := by
    rw [quiverStabilityComponent, add_smul]; exact mul_mem_quiverWeightSubmodule R src tgt hp hq

end SemiprojectiveToricQuiver

section SemiprojectiveToricQuiverRing

variable (R : Type*) [CommRing R] {V E : Type*} (src tgt : E → V) (θ : V → ℤ)

/-- The $\mathbb{N}$-graded ring $S_\theta = \bigoplus_{k \ge 0} S_{k\theta}$ of
$\theta$-semi-invariant polynomials. -/
abbrev quiverStabilityRing : Type _ := ⨁ k : ℕ, quiverStabilityComponent R src tgt θ k

/-- The internal $\mathbb{N}$-grading of `quiverStabilityRing` by its direct summands. -/
noncomputable abbrev quiverStabilityGrading : ℕ → Submodule R (quiverStabilityRing R src tgt θ) :=
  DirectSum.summand R (fun n : ℕ ↦ quiverStabilityComponent R src tgt θ n)

/-- Canonical $R$-algebra isomorphism identifying the degree-$0$ piece of
`quiverStabilityGrading` with `quiverInvariantSubalgebra`. -/
noncomputable def quiverStabilityGradeZeroAlgEquiv :
    quiverStabilityGrading R src tgt θ 0 ≃ₐ[R] quiverInvariantSubalgebra R src tgt where
  toFun x := ⟨(x.1 0 : MvPolynomial E R), by
    rw [← Subalgebra.mem_toSubmodule, ← quiverStabilityComponent_zero R src tgt θ]
    exact (x.1 0).2⟩
  invFun p :=
    ⟨DirectSum.of (fun k : ℕ ↦ quiverStabilityComponent R src tgt θ k) 0
        ⟨p.1, by rw [quiverStabilityComponent_zero]; exact p.2⟩,
      DirectSum.of_mem_summand 0 _⟩
  left_inv x := by
    rcases x with ⟨x, hx⟩; obtain ⟨m, rfl⟩ := DirectSum.mem_summand.mp hx
    apply Subtype.ext; simp
  right_inv p := by apply Subtype.ext; simp
  map_mul' x y := by
    rcases x with ⟨x, hx⟩; rcases y with ⟨y, hy⟩
    obtain ⟨m, rfl⟩ := DirectSum.mem_summand.mp hx; obtain ⟨n, rfl⟩ := DirectSum.mem_summand.mp hy
    apply Subtype.ext
    change (((DirectSum.of (fun k : ℕ ↦ quiverStabilityComponent R src tgt θ k) 0 m *
      DirectSum.of (fun k : ℕ ↦ quiverStabilityComponent R src tgt θ k) 0 n) 0 :
      quiverStabilityComponent R src tgt θ 0) : MvPolynomial E R) =
      ((DirectSum.of (fun k : ℕ ↦ quiverStabilityComponent R src tgt θ k) 0 m 0 :
        quiverStabilityComponent R src tgt θ 0) : MvPolynomial E R) *
      ((DirectSum.of (fun k : ℕ ↦ quiverStabilityComponent R src tgt θ k) 0 n 0 :
        quiverStabilityComponent R src tgt θ 0) : MvPolynomial E R)
    rw [DirectSum.of_mul_of, DirectSum.of_eq_same, DirectSum.of_eq_same, DirectSum.of_eq_same]; rfl
  map_add' _ _ := Subtype.ext rfl
  commutes' r := by
    apply Subtype.ext
    change (((algebraMap R (quiverStabilityGrading R src tgt θ 0) r :
      quiverStabilityRing R src tgt θ) 0 : quiverStabilityComponent R src tgt θ 0) :
      MvPolynomial E R) = MvPolynomial.C r
    rw [SetLike.GradeZero.coe_algebraMap, DirectSum.algebraMap_apply, DirectSum.of_eq_same]; rfl

@[simp, grind =]
lemma quiverStabilityGradeZeroAlgEquiv_apply (x : quiverStabilityGrading R src tgt θ 0) :
    ((quiverStabilityGradeZeroAlgEquiv R src tgt θ x : quiverInvariantSubalgebra R src tgt) :
      MvPolynomial E R) = (x.1 0 : MvPolynomial E R) := by rfl

@[simp, grind =]
lemma quiverStabilityGradeZeroAlgEquiv_symm_apply (p : quiverInvariantSubalgebra R src tgt) :
    (((quiverStabilityGradeZeroAlgEquiv R src tgt θ).symm p :
        quiverStabilityGrading R src tgt θ 0) : quiverStabilityRing R src tgt θ) =
      DirectSum.of (fun k : ℕ ↦ quiverStabilityComponent R src tgt θ k) 0
        ⟨p.1, by rw [quiverStabilityComponent_zero]; exact p.2⟩ := by rfl

end SemiprojectiveToricQuiverRing

section SemiprojectiveToricQuiverScheme

variable (R : Type u) [CommRing R] {V : Type*} {E : Type u} (src tgt : E → V) (θ : V → ℤ)

/-- The semiprojective toric quiver variety
$X(Q, \theta) = \mathrm{Proj}(\bigoplus_{k \ge 0} S_{k\theta})$ over a commutative ring $R$. -/
@[expose] noncomputable def semiprojectiveToricQuiverScheme : Scheme :=
  _root_.AlgebraicGeometry.Proj (quiverStabilityGrading R src tgt θ)

/-- The canonical morphism $X(Q, \theta) \to X(Q, 0)$ induced by `Proj.toSpecZero` and
`quiverStabilityGradeZeroAlgEquiv`. -/
noncomputable def semiprojectiveToricQuiverToAffine :
    semiprojectiveToricQuiverScheme R src tgt θ ⟶ affineToricQuiverScheme R src tgt :=
  Proj.toSpecZero (quiverStabilityGrading R src tgt θ) ≫
    Spec.map (CommRingCat.ofHom (quiverStabilityGradeZeroAlgEquiv R src tgt θ).symm.toRingHom)

/-- `semiprojectiveToricQuiverToAffine` is a morphism over $\mathrm{Spec}\,R$. -/
theorem semiprojectiveToricQuiverToAffine_comp_base :
    semiprojectiveToricQuiverToAffine R src tgt θ ≫
        Spec.map (CommRingCat.ofHom (algebraMap R (quiverInvariantSubalgebra R src tgt))) =
      Proj.toSpecZero (quiverStabilityGrading R src tgt θ) ≫
        Spec.map (CommRingCat.ofHom (algebraMap R (quiverStabilityGrading R src tgt θ 0))) := by
  change (Proj.toSpecZero (quiverStabilityGrading R src tgt θ) ≫
      Spec.map (CommRingCat.ofHom
        (quiverStabilityGradeZeroAlgEquiv R src tgt θ).symm.toRingHom)) ≫ _ = _
  rw [Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  have hcomp :
      (quiverStabilityGradeZeroAlgEquiv R src tgt θ).symm.toRingHom.comp
          (algebraMap R (quiverInvariantSubalgebra R src tgt)) =
        algebraMap R (quiverStabilityGrading R src tgt θ 0) :=
    (quiverStabilityGradeZeroAlgEquiv R src tgt θ).symm.toAlgHom.comp_algebraMap
  rw [hcomp]

end SemiprojectiveToricQuiverScheme

/-! ### 5. Concrete `[Nontrivial]` Witnesses -/

section Witnesses

/-- Positive connectedness witness: the 2-vertex 2-parallel-edge quiver is connected. -/
theorem isConnectedQuiver_twoVertexTwoEdge :
    IsConnectedQuiver (fun _ : Fin 2 ↦ (0 : Fin 2)) (fun _ : Fin 2 ↦ (1 : Fin 2)) := by
  intro u v; fin_cases u <;> fin_cases v
  · exact .refl
  · exact .single ⟨0, Or.inl ⟨rfl, rfl⟩⟩
  · exact .single ⟨0, Or.inr ⟨rfl, rfl⟩⟩
  · exact .refl

/-- Cycle-lattice rank witness: the 2-vertex 2-parallel-edge quiver has cycle lattice rank $1$. -/
theorem finrank_quiverCycleLattice_twoVertexTwoEdge :
    Module.finrank ℤ
      (quiverCycleLattice (fun _ : Fin 2 ↦ (0 : Fin 2)) (fun _ : Fin 2 ↦ (1 : Fin 2))) = 1 := by
  rw [finrank_quiverCycleLattice isConnectedQuiver_twoVertexTwoEdge]; simp

/-- The invariant subalgebra of the 2-vertex 2-parallel-edge quiver over any nontrivial commutative
ring $R$ is nontrivial. -/
theorem nontrivial_quiverInvariantSubalgebra_twoVertexTwoEdge (R : Type*) [CommRing R]
    [Nontrivial R] :
    Nontrivial (quiverInvariantSubalgebra R
      (fun _ : Fin 2 ↦ (0 : Fin 2)) (fun _ : Fin 2 ↦ (1 : Fin 2))) := inferInstance

/-- Negative connectedness witness: the 2-vertex 0-edge quiver is not connected. -/
theorem not_isConnectedQuiver_twoVertexZeroEdge :
    ¬ IsConnectedQuiver (Empty.elim : Empty → Fin 2) Empty.elim := by
  intro hconn
  have heq : ∀ {a b : Fin 2}, Relation.ReflTransGen
      (fun x y : Fin 2 ↦ ∃ e : Empty,
        (Empty.elim e = x ∧ Empty.elim e = y) ∨ (Empty.elim e = y ∧ Empty.elim e = x))
      a b → a = b := fun hab ↦ by
    induction hab with
    | refl => rfl
    | tail _ h _ => rcases h with ⟨e, _⟩; exact Empty.elim e
  exact absurd (heq (hconn (0 : Fin 2) (1 : Fin 2))) (by decide)

/-- One-vertex one-loop witness: every polynomial in $R[X_{()}]$ is torus-invariant, yielding
an explicit $R$-algebra isomorphism with `MvPolynomial Unit R`. -/
noncomputable def quiverInvariantOneVertexOneLoopAlgEquiv (R : Type*) [CommRing R] :
    quiverInvariantSubalgebra R (fun _ : Unit ↦ ()) (fun _ : Unit ↦ ()) ≃ₐ[R]
      MvPolynomial Unit R :=
  (Subalgebra.equivOfEq _ ⊤ (by
    ext p; rw [mem_quiverInvariantSubalgebra_iff]
    refine ⟨fun _ ↦ Algebra.mem_top, fun _ m _ ↦ ?_⟩
    rw [monomialQuiverWeight_def, Finsupp.weight_apply]
    exact Finset.sum_eq_zero fun e _ ↦ by simp)).trans Subalgebra.topEquiv

@[simp, grind =]
lemma quiverInvariantOneVertexOneLoopAlgEquiv_apply (R : Type*) [CommRing R]
    (p : quiverInvariantSubalgebra R (fun _ : Unit ↦ ()) (fun _ : Unit ↦ ())) :
    quiverInvariantOneVertexOneLoopAlgEquiv R p = p.1 := by rfl

@[simp, grind =]
lemma quiverInvariantOneVertexOneLoopAlgEquiv_symm_apply (R : Type*) [CommRing R]
    (p : MvPolynomial Unit R) :
    ((quiverInvariantOneVertexOneLoopAlgEquiv R).symm p : MvPolynomial Unit R) = p := by rfl

end Witnesses

end AlgebraicGeometry

end PaperLib
