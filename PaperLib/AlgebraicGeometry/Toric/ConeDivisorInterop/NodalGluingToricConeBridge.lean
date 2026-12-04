module

public import TauCeti.AlgebraicGeometry.Curves.NodalGluing.Basic
public import TauCeti.AlgebraicGeometry.WeilDivisor.Principal.Basic
public import TauCeti.Geometry.Toric.Algebraic.Ray.Generation

import PaperLib.AlgebraicGeometry.Toric.InvariantDivisor
import PaperLib.AlgebraicGeometry.Toric.SupportFunction.Basic
import Mathlib.Data.Finsupp.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.LinearAlgebra.Dual.Basis
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.AlgebraicGeometry.Curves.DualGraph.Basic
import TauCeti.AlgebraicGeometry.Curves.NodalGluing.Connected
import TauCeti.AlgebraicGeometry.WeilDivisor.Basic
import TauCeti.AlgebraicGeometry.WeilDivisor.FiniteSum
import TauCeti.Geometry.Toric.Algebraic.Cone.Basic
import TauCeti.Geometry.Toric.Algebraic.DualSemigroup.Finiteness
import TauCeti.Geometry.Toric.Algebraic.DualSemigroup.Regular
import TauCeti.Geometry.Toric.Algebraic.Examples.AffinePlane.Basic
import TauCeti.Geometry.Toric.Algebraic.Examples.AffineRay

/-!
# Nodal Curve Gluings, Normalization Pullbacks, and Affine Toric Cone Cartier-Weil Theory

This module establishes the interoperability bridge between nodal curve gluings
(`TauCeti.NodalGluing.FlagPairData`), Weil divisors on glued nodal curves and their
normalizations (`TauCeti.AlgebraicGeometry.WeilDivisor`), and the Cartier-Weil divisor theory of
rational polyhedral cones (`TauCeti.Toric.IsToricCone`, `TauCeti.Toric.IsRegularCone`).

## Main declarations

- **Arithmetic genus and dual graphs**: `nodalGluingFirstBetti`, `nodalGluingArithmeticGenus`,
  `nodalGluingConnected`, `nodalGluing_card_components_le_card_flags_add_one`,
  `nodalGluing_arithmeticGenus_formula`, `nodalGluing_arithmeticGenus_formula_of_connectedSpace`,
  `nodalGluingValence`, `nodalGluing_sum_valence`, and `nodalGluing_logCanonicalDegree_sum`.
- **Normalization pullback and degree splitting**: `nodalGluingNormMap`,
  `nodalGluingDivisorPullback`, `nodalGluingComponentDivisor`,
  `nodalGluingDivisorPullback_ofPoint_node`, `nodalGluingDivisorPullback_ofPoint_smooth`,
  `nodalGluing_divisorPullback_degree_formula`, `nodalGluing_divisorPullback_degree`,
  `nodalGluing_divisorPullback_degree_eq_sum_components`, and `nodalGluing_pushforward_degree`.
- **Gordan finite generation**: `toricCone_dualMonoid_finitelyGenerated`,
  `toricCone_dualMonoid_exists_finset_generators`, `toricCone_dualMonoid_fg_of_isFaceOf`,
  `toricCone_dualMonoid_fg_sup`, `toricCone_dualMonoid_fg_prod`, and
  `toricCone_dualMonoid_fg_map`.
- **Affine toric cone Cartier-Weil theory**: `toricConeOrderSystem`, `toricConeCartierGroup`,
  `toricConeCartierToWeilHom`, `smoothToricCone_cartierEquivWeil_cone`,
  `subsingleton_toricConeClassGroup_of_isRegular`, and
  `smoothFullDimToricConeCharacterEquivWeil`.
- **Witnesses**: `bananaNodalData`, `affineRayCone_isRegularCone`,
  `affinePlaneBlowUpUpperCone_isRegularCone`, and `singularToricCone_not_isRegularCone`.
-/

public section

open TauCeti.NodalGluing
open TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.WeilDivisor
open TauCeti.Toric

namespace AlgebraicGeometry.WeilToricInterop

section NodalGenus

variable {ι Flag : Type*} {X : ι → Type*}

/-- First Betti number `b₁(Γ) = |Flag| + 1 - |ι|` of a nodal curve gluing. -/
def nodalGluingFirstBetti (_d : FlagPairData ι Flag X) [Fintype ι] [Fintype Flag] : ℕ :=
  Fintype.card Flag + 1 - Fintype.card ι

/-- Definitional unfolding of `nodalGluingFirstBetti`. -/
theorem nodalGluingFirstBetti_def (d : FlagPairData ι Flag X) [Fintype ι] [Fintype Flag] :
    nodalGluingFirstBetti d = Fintype.card Flag + 1 - Fintype.card ι := (rfl)

/-- Arithmetic genus `p_a = ∑ i, g(i) + |Flag| + 1 - |ι|` of a nodal curve gluing. -/
def nodalGluingArithmeticGenus (d : FlagPairData ι Flag X) [Fintype ι] [Fintype Flag]
    (g : ι → ℕ) : ℕ :=
  (∑ i : ι, g i) + nodalGluingFirstBetti d

/-- Definitional unfolding of `nodalGluingArithmeticGenus`. -/
theorem nodalGluingArithmeticGenus_def (d : FlagPairData ι Flag X) [Fintype ι] [Fintype Flag]
    (g : ι → ℕ) :
    nodalGluingArithmeticGenus d g = (∑ i : ι, g i) + nodalGluingFirstBetti d := (rfl)

/-- When all components have genus zero, `nodalGluingArithmeticGenus` equals
`nodalGluingFirstBetti`. -/
@[simp]
theorem nodalGluingArithmeticGenus_zero_genera (d : FlagPairData ι Flag X)
    [Fintype ι] [Fintype Flag] :
    nodalGluingArithmeticGenus d (fun _ ↦ 0) = nodalGluingFirstBetti d := by
  simp [nodalGluingArithmeticGenus_def]

/-- Monotonicity of `nodalGluingArithmeticGenus` in the component genera. -/
theorem nodalGluingArithmeticGenus_mono (d : FlagPairData ι Flag X) [Fintype ι] [Fintype Flag]
    {g₁ g₂ : ι → ℕ} (hg : ∀ i, g₁ i ≤ g₂ i) :
    nodalGluingArithmeticGenus d g₁ ≤ nodalGluingArithmeticGenus d g₂ :=
  Nat.add_le_add_right (Finset.sum_le_sum fun i _ ↦ hg i) _

/-- Combinatorial connectedness of a nodal gluing datum. -/
def nodalGluingConnected (d : FlagPairData ι Flag X) : Prop :=
  ∀ i j : ι, Relation.ReflTransGen
    (fun u v ↦ ∃ f : Flag, (d.fst f = u ∧ d.snd f = v) ∨ (d.fst f = v ∧ d.snd f = u)) i j

/-- Definitional unfolding of `nodalGluingConnected`. -/
theorem nodalGluingConnected_def (d : FlagPairData ι Flag X) :
    nodalGluingConnected d ↔ ∀ i j : ι, Relation.ReflTransGen
      (fun u v ↦ ∃ f : Flag, (d.fst f = u ∧ d.snd f = v) ∨ (d.fst f = v ∧ d.snd f = u)) i j :=
  Iff.rfl

/-- Topological connectedness of `GluedCurve d` implies `nodalGluingConnected d`. -/
theorem nodalGluingConnected_of_connectedSpace (d : FlagPairData ι Flag X)
    [∀ i, TopologicalSpace (X i)] [∀ i, PreconnectedSpace (X i)] [∀ i, Nonempty (X i)]
    [ConnectedSpace (GluedCurve d)] :
    nodalGluingConnected d :=
  TauCeti.NodalGluing.reflTransGen_of_connectedSpace d

private def toDualGraph {ι : Type u_1} {Flag : Type u_2} {X : ι → Type*}
    (d : FlagPairData ι Flag X) [Fintype ι] [DecidableEq ι] [Nonempty ι]
    [Fintype Flag] [DecidableEq Flag] (g : ι → ℕ) (hconn : nodalGluingConnected d) :
    TauCeti.DualGraph PEmpty.{1} where
  Vertex := ULift.{u_2} ι
  Edge := ULift.{u_1} Flag
  endpoint e k := ULift.up (if k = 0 then d.fst e.down else d.snd e.down)
  genus v := g v.down
  marking x := x.elim
  connected v w := by
    obtain ⟨v⟩ := v; obtain ⟨w⟩ := w
    induction hconn v w with
    | refl => exact Relation.ReflTransGen.refl
    | @tail b c _ hbc ih =>
      rcases hbc with ⟨f, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;> exact ih.tail ⟨ULift.up f, by simp⟩

/-- In a connected nodal gluing, `Fintype.card ι ≤ Fintype.card Flag + 1`. -/
theorem nodalGluing_card_components_le_card_flags_add_one (d : FlagPairData ι Flag X)
    [Fintype ι] [Nonempty ι] [Fintype Flag] (hconn : nodalGluingConnected d) :
    Fintype.card ι ≤ Fintype.card Flag + 1 := by
  classical
  have hcard := (toDualGraph d (fun _ ↦ 0) hconn).card_vertex_le_card_edge_add_one
  change Fintype.card (ULift ι) ≤ Fintype.card (ULift Flag) + 1 at hcard
  rwa [Fintype.card_ulift, Fintype.card_ulift] at hcard

/-- Natural-number identity `nodalGluingFirstBetti d + Fintype.card ι = Fintype.card Flag + 1`. -/
theorem nodalGluingFirstBetti_add_card_components (d : FlagPairData ι Flag X)
    [Fintype ι] [Nonempty ι] [Fintype Flag] (hconn : nodalGluingConnected d) :
    nodalGluingFirstBetti d + Fintype.card ι = Fintype.card Flag + 1 :=
  Nat.sub_add_cancel (nodalGluing_card_components_le_card_flags_add_one d hconn)

/-- Natural-number arithmetic genus identity for a connected nodal gluing. -/
theorem nodalGluing_arithmeticGenus_add_card_components (d : FlagPairData ι Flag X)
    [Fintype ι] [Nonempty ι] [Fintype Flag] (g : ι → ℕ) (hconn : nodalGluingConnected d) :
    nodalGluingArithmeticGenus d g + Fintype.card ι = (∑ i : ι, g i) + Fintype.card Flag + 1 := by
  rw [nodalGluingArithmeticGenus_def, Nat.add_assoc,
    nodalGluingFirstBetti_add_card_components d hconn, Nat.add_assoc]

/-- Arithmetic genus formula for a connected nodal curve gluing:
`(nodalGluingArithmeticGenus d g : ℤ) = (∑ i, (g i : ℤ)) + |Flag| - |ι| + 1`. -/
theorem nodalGluing_arithmeticGenus_formula (d : FlagPairData ι Flag X)
    [Fintype ι] [Nonempty ι] [Fintype Flag] (g : ι → ℕ) (hconn : nodalGluingConnected d) :
    (nodalGluingArithmeticGenus d g : ℤ) =
      (∑ i : ι, (g i : ℤ)) + (Fintype.card Flag : ℤ) - (Fintype.card ι : ℤ) + 1 := by
  have hnat : (nodalGluingArithmeticGenus d g + Fintype.card ι : ℤ) =
      ((∑ i : ι, g i) + Fintype.card Flag + 1 : ℕ) :=
    congrArg Nat.cast (nodalGluing_arithmeticGenus_add_card_components d g hconn)
  push_cast at hnat; linarith

/-- Arithmetic genus formula for a topologically connected nodal curve `GluedCurve d`. -/
theorem nodalGluing_arithmeticGenus_formula_of_connectedSpace (d : FlagPairData ι Flag X)
    [Fintype ι] [Nonempty ι] [Fintype Flag] [∀ i, TopologicalSpace (X i)]
    [∀ i, PreconnectedSpace (X i)] [∀ i, Nonempty (X i)] [ConnectedSpace (GluedCurve d)]
    (g : ι → ℕ) :
    (nodalGluingArithmeticGenus d g : ℤ) =
      (∑ i : ι, (g i : ℤ)) + (Fintype.card Flag : ℤ) - (Fintype.card ι : ℤ) + 1 :=
  nodalGluing_arithmeticGenus_formula d g (nodalGluingConnected_of_connectedSpace d)

/-- Valence (number of incident node branches) of component `i`. -/
def nodalGluingValence (d : FlagPairData ι Flag X) [DecidableEq ι] [Fintype Flag]
    (i : ι) : ℕ :=
  (Finset.univ.filter fun f : Flag ↦ d.fst f = i).card +
    (Finset.univ.filter fun f : Flag ↦ d.snd f = i).card

/-- Handshaking lemma for nodal curves: `∑ i, nodalGluingValence d i = 2 * Fintype.card Flag`. -/
theorem nodalGluing_sum_valence (d : FlagPairData ι Flag X)
    [Fintype ι] [DecidableEq ι] [Fintype Flag] :
    ∑ i : ι, nodalGluingValence d i = 2 * Fintype.card Flag := by
  simp only [nodalGluingValence, Finset.sum_add_distrib]
  have h1 : (∑ i : ι, (Finset.univ.filter fun f : Flag ↦ d.fst f = i).card) = Fintype.card Flag :=
    (Finset.card_eq_sum_card_fiberwise (fun f _ ↦ Finset.mem_univ (d.fst f))).symm.trans
      Finset.card_univ
  have h2 : (∑ i : ι, (Finset.univ.filter fun f : Flag ↦ d.snd f = i).card) = Fintype.card Flag :=
    (Finset.card_eq_sum_card_fiberwise (fun f _ ↦ Finset.mem_univ (d.snd f))).symm.trans
      Finset.card_univ
  omega

/-- Dualizing degree identity `2 * p_a - 2 = ∑ i, (2 * g(i) - 2 + valence(i))`. -/
theorem nodalGluing_logCanonicalDegree_sum (d : FlagPairData ι Flag X)
    [Fintype ι] [DecidableEq ι] [Nonempty ι] [Fintype Flag]
    (g : ι → ℕ) (hconn : nodalGluingConnected d) :
    2 * (nodalGluingArithmeticGenus d g : ℤ) - 2 =
      ∑ i : ι, (2 * (g i : ℤ) - 2 + (nodalGluingValence d i : ℤ)) := by
  have hpa := nodalGluing_arithmeticGenus_formula d g hconn
  have hval : (∑ i : ι, (nodalGluingValence d i : ℤ)) = 2 * (Fintype.card Flag : ℤ) := by
    exact_mod_cast nodalGluing_sum_valence d
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, ← Finset.mul_sum]
  linarith

end NodalGenus

section NormalizationDivisors

variable {ι Flag : Type*} {X : ι → Type*}

/-- Normalization quotient map `ν : (Σ i, X i) → GluedCurve d`. -/
def nodalGluingNormMap (d : FlagPairData ι Flag X) : (Σ i, X i) → GluedCurve d :=
  Quotient.mk (gluedRelSetoid d)

/-- Pointwise evaluation of `nodalGluingNormMap`. -/
theorem nodalGluingNormMap_apply (d : FlagPairData ι Flag X) (x : Σ i, X i) :
    nodalGluingNormMap d x = Quotient.mk (gluedRelSetoid d) x := (rfl)

/-- `nodalGluingNormMap d (fstPoint d f) = nodeOfFlag d f`. -/
@[simp]
theorem nodalGluingNormMap_fstPoint (d : FlagPairData ι Flag X) (f : Flag) :
    nodalGluingNormMap d (fstPoint d f) = nodeOfFlag d f :=
  mk_fstPoint d f

/-- `nodalGluingNormMap d (sndPoint d f) = nodeOfFlag d f`. -/
@[simp]
theorem nodalGluingNormMap_sndPoint (d : FlagPairData ι Flag X) (f : Flag) :
    nodalGluingNormMap d (sndPoint d f) = nodeOfFlag d f :=
  mk_sndPoint d f

/-- The normalization map `nodalGluingNormMap d` is surjective. -/
theorem nodalGluingNormMap_surjective (d : FlagPairData ι Flag X) :
    Function.Surjective (nodalGluingNormMap d) :=
  Quotient.mk_surjective

/-- Characterization of preimages of `nodeOfFlag d f` under `nodalGluingNormMap d`. -/
theorem nodalGluingNormMap_eq_nodeOfFlag_iff (d : FlagPairData ι Flag X)
    (x : Σ i, X i) (f : Flag) :
    nodalGluingNormMap d x = nodeOfFlag d f ↔ x = fstPoint d f ∨ x = sndPoint d f := by
  constructor
  · intro hx
    rw [nodalGluingNormMap_apply, ← mk_fstPoint d f] at hx
    have hrel : gluedRelSetoid d (fstPoint d f) x :=
      (gluedRelSetoid_r d _ _).2 (gluedRel_symm d ((gluedRelSetoid_r d _ _).1 (Quotient.exact hx)))
    exact eq_or_eq_of_gluedRelSetoid_fstPoint d hrel
  · rintro (rfl | rfl)
    · exact nodalGluingNormMap_fstPoint d f
    · exact nodalGluingNormMap_sndPoint d f

/-- Fiber of `nodalGluingNormMap d` over `nodeOfFlag d f`. -/
theorem nodalGluingNormMap_preimage_nodeOfFlag (d : FlagPairData ι Flag X) (f : Flag) :
    nodalGluingNormMap d ⁻¹' {nodeOfFlag d f} = {fstPoint d f, sndPoint d f} := by
  ext x; exact nodalGluingNormMap_eq_nodeOfFlag_iff d x f

/-- Unique preimage over smooth points `q ∉ nodeSet d`. -/
theorem nodalGluingNormMap_preimage_of_notMem_nodeSet (d : FlagPairData ι Flag X)
    {q : GluedCurve d} (hq : q ∉ nodeSet d) :
    ∃! x : Σ i, X i, nodalGluingNormMap d x = q := by
  obtain ⟨x, rfl⟩ := nodalGluingNormMap_surjective d q
  have hx : x ∉ flagPointSet d := by rwa [← preimage_nodeSet d]
  refine ⟨x, rfl, fun y hy ↦ (eq_of_mk_eq_of_notMem_flagPointSet hx hy.symm).symm⟩

private lemma nodalGluingNormMap_fiber_eq_singleton (d : FlagPairData ι Flag X)
    {q : GluedCurve d} (hq : q ∉ nodeSet d) :
    ∃ x : Σ i, X i, nodalGluingNormMap d ⁻¹' {q} = {x} := by
  obtain ⟨x, hx0, hx⟩ := nodalGluingNormMap_preimage_of_notMem_nodeSet d hq
  exact ⟨x, by ext y; exact ⟨fun hy ↦ hx y hy, fun hy ↦ hy ▸ hx0⟩⟩

/-- Every fiber of `nodalGluingNormMap d` is finite. -/
theorem nodalGluingNormMap_fiber_finite (d : FlagPairData ι Flag X) (q : GluedCurve d) :
    ((nodalGluingNormMap d) ⁻¹' {q}).Finite := by
  by_cases hq : q ∈ nodeSet d
  · obtain ⟨f, rfl⟩ := (mem_nodeSet d q).1 hq
    rw [nodalGluingNormMap_preimage_nodeOfFlag]; exact Set.toFinite _
  · obtain ⟨x, hsub⟩ := nodalGluingNormMap_fiber_eq_singleton d hq
    rw [hsub]; exact Set.finite_singleton x

/-- Every fiber of `nodalGluingNormMap d` has cardinality at most `2`. -/
theorem nodalGluingNormMap_ncard_fiber_le_two (d : FlagPairData ι Flag X) (q : GluedCurve d) :
    Set.ncard ((nodalGluingNormMap d) ⁻¹' {q}) ≤ 2 := by
  by_cases hq : q ∈ nodeSet d
  · obtain ⟨f, rfl⟩ := (mem_nodeSet d q).1 hq
    rw [nodalGluingNormMap_preimage_nodeOfFlag, Set.ncard_pair (fstPoint_ne_sndPoint d f f)]
  · obtain ⟨x, hsub⟩ := nodalGluingNormMap_fiber_eq_singleton d hq
    rw [hsub, Set.ncard_singleton]; omega

private lemma finite_support_pullback (d : FlagPairData ι Flag X)
    (D : WeilDivisor (GluedCurve d)) :
    (Function.support fun x : Σ i, X i ↦ coeff D (nodalGluingNormMap d x)).Finite := by
  have hunion : (⋃ q ∈ D.support, (nodalGluingNormMap d ⁻¹' {q})).Finite :=
    D.support.finite_toSet.biUnion fun q _ ↦ nodalGluingNormMap_fiber_finite d q
  refine hunion.subset fun x hx ↦ ?_
  rw [Function.mem_support, ← mem_support_iff] at hx
  exact Set.mem_biUnion hx rfl

private noncomputable def pullbackDivisorFun (d : FlagPairData ι Flag X)
    (D : WeilDivisor (GluedCurve d)) : WeilDivisor (Σ i, X i) :=
  Finsupp.onFinset (finite_support_pullback d D).toFinset
    (fun x ↦ coeff D (nodalGluingNormMap d x))
    (fun _ hx ↦ (finite_support_pullback d D).mem_toFinset.2 hx)

private lemma coeff_pullbackDivisorFun (d : FlagPairData ι Flag X)
    (D : WeilDivisor (GluedCurve d)) (x : Σ i, X i) :
    coeff (pullbackDivisorFun d D) x = coeff D (nodalGluingNormMap d x) :=
  Finsupp.onFinset_apply

/-- Total normalization pullback homomorphism
`WeilDivisor (GluedCurve d) →+ WeilDivisor (Σ i, X i)`. -/
noncomputable def nodalGluingDivisorPullback (d : FlagPairData ι Flag X) :
    WeilDivisor (GluedCurve d) →+ WeilDivisor (Σ i, X i) where
  toFun := pullbackDivisorFun d
  map_zero' := by ext x; simp only [coeff_pullbackDivisorFun, coeff_zero]
  map_add' D₁ D₂ := by ext x; simp only [coeff_pullbackDivisorFun, coeff_add]

/-- Coefficient formula for `nodalGluingDivisorPullback`. -/
@[simp]
theorem coeff_nodalGluingDivisorPullback (d : FlagPairData ι Flag X)
    (D : WeilDivisor (GluedCurve d)) (x : Σ i, X i) :
    coeff (nodalGluingDivisorPullback d D) x = coeff D (nodalGluingNormMap d x) :=
  coeff_pullbackDivisorFun d D x

/-- Normalization pullback preserves effective Weil divisors (`0 ≤ D`). -/
theorem nodalGluingDivisorPullback_nonneg (d : FlagPairData ι Flag X)
    {D : WeilDivisor (GluedCurve d)} (hD : 0 ≤ D) :
    0 ≤ nodalGluingDivisorPullback d D := by
  rw [WeilDivisor.nonneg_iff] at hD ⊢
  intro x; rw [coeff_nodalGluingDivisorPullback]; exact hD _

/-- Pulling back a node point divisor splits into the two branch point divisors. -/
theorem nodalGluingDivisorPullback_ofPoint_node (d : FlagPairData ι Flag X) (f : Flag) :
    nodalGluingDivisorPullback d (ofPoint (nodeOfFlag d f)) =
      ofPoint (fstPoint d f) + ofPoint (sndPoint d f) := by
  ext x
  rw [coeff_nodalGluingDivisorPullback, coeff_add]
  by_cases h1 : x = fstPoint d f
  · subst h1
    rw [nodalGluingNormMap_fstPoint, coeff_ofPoint_self, coeff_ofPoint_self,
      coeff_ofPoint_of_ne (fstPoint_ne_sndPoint d f f), add_zero]
  · by_cases h2 : x = sndPoint d f
    · subst h2
      rw [nodalGluingNormMap_sndPoint, coeff_ofPoint_self, coeff_ofPoint_of_ne h1,
        coeff_ofPoint_self, zero_add]
    · have hne : nodalGluingNormMap d x ≠ nodeOfFlag d f := fun h ↦ by
        rcases (nodalGluingNormMap_eq_nodeOfFlag_iff d x f).1 h with rfl | rfl <;> tauto
      rw [coeff_ofPoint_of_ne hne, coeff_ofPoint_of_ne h1, coeff_ofPoint_of_ne h2, add_zero]

/-- Pulling back a smooth point divisor `ofPoint (nodalGluingNormMap d x)` yields `ofPoint x`. -/
theorem nodalGluingDivisorPullback_ofPoint_smooth (d : FlagPairData ι Flag X)
    {x : Σ i, X i} (hx : x ∉ flagPointSet d) :
    nodalGluingDivisorPullback d (ofPoint (nodalGluingNormMap d x)) = ofPoint x := by
  ext y
  rw [coeff_nodalGluingDivisorPullback]
  by_cases hy : y = x
  · subst hy; rw [coeff_ofPoint_self, coeff_ofPoint_self]
  · have hne : nodalGluingNormMap d y ≠ nodalGluingNormMap d x := fun h ↦
      hy (eq_of_mk_eq_of_notMem_flagPointSet (x := x) (y := y) hx h.symm).symm
    rw [coeff_ofPoint_of_ne hne, coeff_ofPoint_of_ne hy]

/-- Component restriction homomorphism `WeilDivisor (GluedCurve d) →+ WeilDivisor (X i)`. -/
noncomputable def nodalGluingComponentDivisor (d : FlagPairData ι Flag X) (i : ι) :
    WeilDivisor (GluedCurve d) →+ WeilDivisor (X i) :=
  (WeilDivisor.pullback (sigma_mk_injective (i := i))).comp (nodalGluingDivisorPullback d)

/-- Coefficient formula for `nodalGluingComponentDivisor`. -/
@[simp]
theorem coeff_nodalGluingComponentDivisor (d : FlagPairData ι Flag X) (i : ι)
    (D : WeilDivisor (GluedCurve d)) (x : X i) :
    coeff (nodalGluingComponentDivisor d i D) x = coeff D (nodalGluingNormMap d ⟨i, x⟩) := by
  simp [nodalGluingComponentDivisor]

/-- For divisors supported away from `nodeSet d`, pushforward is left-inverse to pullback. -/
theorem nodalGluing_pushforward_pullback_of_disjoint (d : FlagPairData ι Flag X)
    {D : WeilDivisor (GluedCurve d)} (hD : ∀ q ∈ D.support, q ∉ nodeSet d) :
    pushforward (nodalGluingNormMap d) (nodalGluingDivisorPullback d D) = D := by
  classical
  ext q
  rw [coeff_pushforward]
  by_cases hq : q ∈ D.support
  · obtain ⟨x, hx0, hxuniq⟩ := nodalGluingNormMap_preimage_of_notMem_nodeSet d (hD q hq)
    have hxsupp : x ∈ (nodalGluingDivisorPullback d D).support := by
      rw [mem_support_iff, coeff_nodalGluingDivisorPullback, hx0]; exact (mem_support_iff).1 hq
    have hfilt : (nodalGluingDivisorPullback d D).support.filter
        (fun y ↦ nodalGluingNormMap d y = q) = {x} := by
      ext y; simp only [Finset.mem_filter, Finset.mem_singleton]
      exact ⟨fun ⟨_, hy⟩ ↦ hxuniq y hy, fun hy ↦ hy ▸ ⟨hxsupp, hx0⟩⟩
    rw [hfilt, Finset.sum_singleton, coeff_nodalGluingDivisorPullback, hx0]
  · have hfilt : (nodalGluingDivisorPullback d D).support.filter
        (fun y ↦ nodalGluingNormMap d y = q) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro y hy hyq
      rw [mem_support_iff, coeff_nodalGluingDivisorPullback, hyq, ← mem_support_iff] at hy
      exact hq hy
    rw [hfilt, Finset.sum_empty]
    exact (not_ne_iff.1 ((mem_support_iff).not.1 hq)).symm

/-- General degree formula for normalization pullback (including nodes in support). -/
theorem nodalGluing_divisorPullback_degree_formula (d : FlagPairData ι Flag X)
    (D : WeilDivisor (GluedCurve d)) :
    degree (nodalGluingDivisorPullback d D) =
      degree D +
        ∑ q ∈ @Finset.filter _ (· ∈ nodeSet d) (Classical.decPred _) D.support, coeff D q := by
  classical
  have hmaps : ∀ x ∈ (nodalGluingDivisorPullback d D).support,
      nodalGluingNormMap d x ∈ D.support := fun x hx ↦ by
    rwa [mem_support_iff, coeff_nodalGluingDivisorPullback, ← mem_support_iff] at hx
  rw [degree_apply]
  change ∑ x ∈ (nodalGluingDivisorPullback d D).support,
      coeff (nodalGluingDivisorPullback d D) x = _
  rw [← Finset.sum_fiberwise_of_maps_to (g := nodalGluingNormMap d) hmaps]
  have hfiber : ∀ q ∈ D.support,
      (∑ x ∈ (nodalGluingDivisorPullback d D).support with nodalGluingNormMap d x = q,
        coeff (nodalGluingDivisorPullback d D) x) =
      if q ∈ nodeSet d then 2 * coeff D q else coeff D q := by
    intro q hq
    split_ifs with hnode
    · obtain ⟨f, rfl⟩ := (mem_nodeSet d q).1 hnode
      have h1 : fstPoint d f ∈ (nodalGluingDivisorPullback d D).support := by
        rw [mem_support_iff, coeff_nodalGluingDivisorPullback, nodalGluingNormMap_fstPoint]
        exact (mem_support_iff).1 hq
      have h2 : sndPoint d f ∈ (nodalGluingDivisorPullback d D).support := by
        rw [mem_support_iff, coeff_nodalGluingDivisorPullback, nodalGluingNormMap_sndPoint]
        exact (mem_support_iff).1 hq
      have hfilt : (nodalGluingDivisorPullback d D).support.filter
          (fun x ↦ nodalGluingNormMap d x = nodeOfFlag d f) = {fstPoint d f, sndPoint d f} := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton,
          nodalGluingNormMap_eq_nodeOfFlag_iff]
        exact ⟨fun ⟨_, hx⟩ ↦ hx, by rintro (rfl | rfl) <;> simp [h1, h2]⟩
      rw [hfilt, Finset.sum_pair (fstPoint_ne_sndPoint d f f), coeff_nodalGluingDivisorPullback,
        coeff_nodalGluingDivisorPullback, nodalGluingNormMap_fstPoint,
        nodalGluingNormMap_sndPoint]
      ring
    · obtain ⟨x, hx0, hxuniq⟩ := nodalGluingNormMap_preimage_of_notMem_nodeSet d hnode
      have hxsupp : x ∈ (nodalGluingDivisorPullback d D).support := by
        rw [mem_support_iff, coeff_nodalGluingDivisorPullback, hx0]; exact (mem_support_iff).1 hq
      have hfilt : (nodalGluingDivisorPullback d D).support.filter
          (fun y ↦ nodalGluingNormMap d y = q) = {x} := by
        ext y; simp only [Finset.mem_filter, Finset.mem_singleton]
        exact ⟨fun ⟨_, hy⟩ ↦ hxuniq y hy, fun hy ↦ hy ▸ ⟨hxsupp, hx0⟩⟩
      rw [hfilt, Finset.sum_singleton, coeff_nodalGluingDivisorPullback, hx0]
  rw [Finset.sum_congr rfl hfiber]
  have hite : ∀ q : GluedCurve d,
      (if q ∈ nodeSet d then 2 * coeff D q else coeff D q) =
      coeff D q + if q ∈ nodeSet d then coeff D q else 0 := fun q ↦ by split_ifs <;> ring
  simp_rw [hite, Finset.sum_add_distrib, ← Finset.sum_filter]
  change degree D + _ = _
  rfl

/-- Normalization-node degree conservation for divisors supported away from `nodeSet d`. -/
theorem nodalGluing_divisorPullback_degree (d : FlagPairData ι Flag X)
    {D : WeilDivisor (GluedCurve d)} (hD : ∀ q ∈ D.support, q ∉ nodeSet d) :
    degree (nodalGluingDivisorPullback d D) = degree D := by
  rw [← degree_pushforward (nodalGluingNormMap d),
    nodalGluing_pushforward_pullback_of_disjoint d hD]

/-- Normalization pullback distributes over the finite point decomposition of `D`. -/
theorem nodalGluingDivisorPullback_eq_sum (d : FlagPairData ι Flag X)
    (D : WeilDivisor (GluedCurve d)) :
    nodalGluingDivisorPullback d D =
      ∑ q ∈ D.support, coeff D q • nodalGluingDivisorPullback d (ofPoint q) := by
  conv_lhs => rw [eq_sum_coeff_smul_ofPoint D]
  simp only [map_sum, map_zsmul]

/-- Degree decomposition across finitely many components `[Fintype ι]`. -/
theorem nodalGluing_degree_sigma_eq_sum_components [Fintype ι] (E : WeilDivisor (Σ i, X i)) :
    degree E = ∑ i : ι, degree (WeilDivisor.pullback (sigma_mk_injective (i := i)) E) := by
  classical
  let lhs : WeilDivisor (Σ i, X i) →+ ℤ := degree
  let rhs : WeilDivisor (Σ i, X i) →+ ℤ :=
    ∑ i : ι, degree.comp (WeilDivisor.pullback (sigma_mk_injective (i := i)))
  have hfg : lhs = rhs := Finsupp.addHom_ext' fun ⟨i₀, x₀⟩ ↦ AddMonoidHom.ext fun c ↦ by
    have hcomp : ∀ i : ι,
        degree (WeilDivisor.pullback (sigma_mk_injective (i := i))
          (ofPoint (⟨i₀, x₀⟩ : Σ i, X i))) = if i = i₀ then 1 else 0 := fun i ↦ by
      split_ifs with hi
      · subst hi; rw [pullback_ofPoint, degree_ofPoint]
      · have hnot : (⟨i₀, x₀⟩ : Σ i, X i) ∉ Set.range (Sigma.mk i : X i → Σ j, X j) :=
          fun ⟨_, hy⟩ ↦ hi (congrArg Sigma.fst hy)
        rw [pullback_ofPoint_of_notMem_range (sigma_mk_injective (i := i)) hnot, degree_zero]
    simp [lhs, rhs, single_eq_zsmul_ofPoint, degree_ofPoint, hcomp]
  simpa [lhs, rhs] using DFunLike.congr_fun hfg E

/-- Degree of `nodalGluingDivisorPullback d D` as the sum of component pullback degrees. -/
theorem nodalGluing_divisorPullback_degree_eq_sum_components (d : FlagPairData ι Flag X)
    [Fintype ι] (D : WeilDivisor (GluedCurve d)) :
    degree (nodalGluingDivisorPullback d D) =
      ∑ i : ι, degree (nodalGluingComponentDivisor d i D) :=
  nodalGluing_degree_sigma_eq_sum_components (nodalGluingDivisorPullback d D)

/-- Normalization pushforward degree formula across components. -/
theorem nodalGluing_pushforward_degree (d : FlagPairData ι Flag X) [Fintype ι]
    (D : WeilDivisor (Σ i, X i)) :
    degree (pushforward (nodalGluingNormMap d) D) =
      ∑ i : ι, degree (WeilDivisor.pullback (sigma_mk_injective (i := i)) D) := by
  rw [degree_pushforward, nodalGluing_degree_sigma_eq_sum_components]

end NormalizationDivisors

section GordanFiniteness

variable {N V N' V' : Type*} [AddCommGroup N] [AddCommGroup V] [Module ℝ V]
  [AddCommGroup N'] [AddCommGroup V'] [Module ℝ V'] {i : N →+ V} {i' : N' →+ V'}

/-- Gordan's lemma: `dualSemigroup hi σ` is finitely generated for a lattice-rational cone. -/
theorem toricCone_dualMonoid_finitelyGenerated {σ : PointedCone ℝ V}
    (hi : IsIntegralLattice i) (hσ : IsLatticeRational i σ) :
    AddMonoid.FG (dualSemigroup hi σ) :=
  hσ.fg_dualSemigroup hi

/-- Gordan's lemma for toric cones (`IsToricCone i σ`). -/
theorem toricCone_dualMonoid_finitelyGenerated_of_isToricCone {σ : PointedCone ℝ V}
    (hi : IsIntegralLattice i) (hσ : IsToricCone i σ) :
    AddMonoid.FG (dualSemigroup hi σ) :=
  hσ.fg_dualSemigroup hi

/-- Explicit `Finset` generator form of Gordan's lemma. -/
theorem toricCone_dualMonoid_exists_finset_generators {σ : PointedCone ℝ V}
    (hi : IsIntegralLattice i) (hσ : IsLatticeRational i σ) :
    ∃ S : Finset (N →+ ℤ),
      (∀ m ∈ S, m ∈ dualSemigroup hi σ) ∧
      AddSubmonoid.closure (S : Set (N →+ ℤ)) = dualSemigroup hi σ := by
  classical
  obtain ⟨Tset, hTclosure, hTfin⟩ :=
    (AddSubmonoid.fg_iff _).1 (AddMonoid.fg_def.1 (toricCone_dualMonoid_finitelyGenerated hi hσ))
  let T := hTfin.toFinset
  refine ⟨T.image Subtype.val, ?_, le_antisymm (AddSubmonoid.closure_le.2 ?_) ?_⟩
  · rintro m hm; rw [Finset.mem_image] at hm; obtain ⟨m', _, rfl⟩ := hm; exact m'.2
  · rintro m hm; rw [Finset.mem_coe, Finset.mem_image] at hm; obtain ⟨m', _, rfl⟩ := hm; exact m'.2
  · have hsub : ∀ z ∈ AddSubmonoid.closure (T : Set (dualSemigroup hi σ)),
        z.1 ∈ AddSubmonoid.closure
          ((T.image Subtype.val : Finset (N →+ ℤ)) : Set (N →+ ℤ)) := by
      intro z hz
      induction hz using AddSubmonoid.closure_induction with
      | mem x hx =>
        exact AddSubmonoid.subset_closure (Finset.mem_coe.2 (Finset.mem_image_of_mem _ hx))
      | zero => exact AddSubmonoid.zero_mem _
      | add x y _ _ hx hy => exact AddSubmonoid.add_mem _ hx hy
    intro m hm
    exact hsub ⟨m, hm⟩ (by rw [Set.Finite.coe_toFinset, hTclosure]; exact AddSubmonoid.mem_top _)

/-- Gordan finite generation is inherited by faces of lattice-rational cones. -/
theorem toricCone_dualMonoid_fg_of_isFaceOf {σ τ : PointedCone ℝ V}
    (hi : IsIntegralLattice i) (hσ : IsLatticeRational i σ) (hτ : τ.IsFaceOf σ) :
    AddMonoid.FG (dualSemigroup hi τ) :=
  (hσ.of_isFaceOf hτ).fg_dualSemigroup hi

/-- Gordan finite generation is closed under cone joins `σ ⊔ τ`. -/
theorem toricCone_dualMonoid_fg_sup {σ τ : PointedCone ℝ V}
    (hi : IsIntegralLattice i) (hσ : IsLatticeRational i σ) (hτ : IsLatticeRational i τ) :
    AddMonoid.FG (dualSemigroup hi (σ ⊔ τ)) :=
  (hσ.sup hτ).fg_dualSemigroup hi

/-- Gordan finite generation is closed under Cartesian products `σ.prod τ`. -/
theorem toricCone_dualMonoid_fg_prod {σ : PointedCone ℝ V} {τ : PointedCone ℝ V'}
    (hi : IsIntegralLattice i) (hi' : IsIntegralLattice i')
    (hσ : IsLatticeRational i σ) (hτ : IsLatticeRational i' τ) :
    AddMonoid.FG (dualSemigroup (hi.prod hi') (σ.prod τ)) :=
  (hσ.prod hτ).fg_dualSemigroup (hi.prod hi')

/-- Gordan finite generation is preserved under lattice-compatible linear images. -/
theorem toricCone_dualMonoid_fg_map {σ : PointedCone ℝ V}
    (hi' : IsIntegralLattice i')
    {f : N →+ N'} {g : V →ₗ[ℝ] V'} (hfg : ∀ n, g (i n) = i' (f n))
    (hσ : IsLatticeRational i σ) :
    AddMonoid.FG (dualSemigroup hi' (PointedCone.map g σ)) :=
  (hσ.map hfg).fg_dualSemigroup hi'

end GordanFiniteness

section SmoothToricConeCartierWeil

variable {N V : Type*} [AddCommGroup N] [AddCommGroup V] [Module ℝ V]
  {i : N →+ V} {σ : PointedCone ℝ V}

/-- Weil divisor order system on the rays `ToricRay σ` of an affine toric cone `σ`. -/
noncomputable def toricConeOrderSystem (hi : IsIntegralLattice i) (hσ : IsToricCone i σ) :
    OrderSystem (ToricRay σ) (N →+ ℤ) where
  ord ρ :=
    { toFun := fun m ↦ m (primitiveGenerator hi hσ ρ)
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl }
  finite_support _ :=
    have : Finite (ToricRay σ) := ToricRay.finite_of_fg hσ.fg
    Set.toFinite _

/-- Evaluation of `(toricConeOrderSystem hi hσ).ord ρ m`. -/
@[simp]
theorem toricConeOrderSystem_ord_apply (hi : IsIntegralLattice i) (hσ : IsToricCone i σ)
    (ρ : ToricRay σ) (m : N →+ ℤ) :
    (toricConeOrderSystem hi hσ).ord ρ m = m (primitiveGenerator hi hσ ρ) := (rfl)

/-- Coefficient of `(toricConeOrderSystem hi hσ).principalDivisor m` at `ρ`. -/
theorem coeff_toricConePrincipalDivisor (hi : IsIntegralLattice i) (hσ : IsToricCone i σ)
    (m : N →+ ℤ) (ρ : ToricRay σ) :
    coeff ((toricConeOrderSystem hi hσ).principalDivisor m) ρ =
      m (primitiveGenerator hi hσ ρ) := by
  rw [OrderSystem.coeff_principalDivisor, toricConeOrderSystem_ord_apply]

/-- Coefficient of `(toricConeOrderSystem hi hσ).principalHom m` at `ρ`. -/
theorem coeff_toricConePrincipalHom (hi : IsIntegralLattice i) (hσ : IsToricCone i σ)
    (m : N →+ ℤ) (ρ : ToricRay σ) :
    coeff ((toricConeOrderSystem hi hσ).principalHom m) ρ =
      m (primitiveGenerator hi hσ ρ) := by
  rw [OrderSystem.principalHom_apply, coeff_toricConePrincipalDivisor]

/-- Dual monoid membership `m ∈ dualSemigroup hi σ` iff `0 ≤ principalDivisor m`. -/
theorem mem_dualSemigroup_iff_toricConePrincipalDivisor_nonneg
    (hi : IsIntegralLattice i) (hσ : IsToricCone i σ) (m : N →+ ℤ) :
    m ∈ dualSemigroup hi σ ↔ 0 ≤ (toricConeOrderSystem hi hσ).principalDivisor m := by
  rw [mem_dualSemigroup_iff_primitiveGenerator hi hσ, WeilDivisor.nonneg_iff]
  simp only [coeff_toricConePrincipalDivisor]

/-- Group of torus-invariant Cartier divisors on an affine toric cone `U_σ`. -/
abbrev toricConeCartierGroup (hi : IsIntegralLattice i) (hσ : IsToricCone i σ) : Type _ :=
  (N →+ ℤ) ⧸ (toricConeOrderSystem hi hσ).principalHom.ker

/-- Quotient homomorphism from `N →+ ℤ` to `toricConeCartierGroup hi hσ`. -/
noncomputable def toToricConeCartierGroup (hi : IsIntegralLattice i) (hσ : IsToricCone i σ) :
    (N →+ ℤ) →+ toricConeCartierGroup hi hσ :=
  QuotientAddGroup.mk' (toricConeOrderSystem hi hσ).principalHom.ker

/-- Canonical injective Cartier-to-Weil homomorphism
`toricConeCartierGroup hi hσ →+ WeilDivisor (ToricRay σ)`. -/
noncomputable def toricConeCartierToWeilHom (hi : IsIntegralLattice i) (hσ : IsToricCone i σ) :
    toricConeCartierGroup hi hσ →+ WeilDivisor (ToricRay σ) :=
  QuotientAddGroup.kerLift (toricConeOrderSystem hi hσ).principalHom

/-- Action of `toricConeCartierToWeilHom` on `QuotientAddGroup.mk m`. -/
@[simp]
theorem toricConeCartierToWeilHom_mk (hi : IsIntegralLattice i) (hσ : IsToricCone i σ)
    (m : N →+ ℤ) :
    toricConeCartierToWeilHom hi hσ (QuotientAddGroup.mk m) =
      (toricConeOrderSystem hi hσ).principalDivisor m := by
  rw [toricConeCartierToWeilHom, QuotientAddGroup.kerLift_mk, OrderSystem.principalHom_apply]

/-- For every toric cone `σ`, `toricConeCartierToWeilHom hi hσ` is injective. -/
theorem toricConeCartierToWeilHom_injective (hi : IsIntegralLattice i) (hσ : IsToricCone i σ) :
    Function.Injective (toricConeCartierToWeilHom hi hσ) :=
  QuotientAddGroup.kerLift_injective _

/-- On any regular toric cone `hσ : IsRegularCone i σ`, `(toricConeOrderSystem ...).principalHom`
is surjective onto `WeilDivisor (ToricRay σ)`. -/
theorem toricConePrincipalHom_surjective_of_isRegular
    (hi : IsIntegralLattice i) (hσ : IsRegularCone i σ) :
    Function.Surjective (toricConeOrderSystem hi hσ.toIsToricCone).principalHom := by
  intro D
  obtain ⟨l, b, hb⟩ := hσ.exists_basis_sum
  have : Finite (ToricRay σ) := ToricRay.finite_of_fg hσ.fg
  let _ : Fintype (ToricRay σ) := Fintype.ofFinite (ToricRay σ)
  let mLin : N →ₗ[ℤ] ℤ := ∑ ρ : ToricRay σ, coeff D ρ • b.coord (Sum.inl ρ)
  refine ⟨mLin.toAddMonoidHom, ?_⟩
  ext ρ₀
  rw [coeff_toricConePrincipalHom,
    ((hb ρ₀).eq_primitiveGenerator hi hσ.toIsToricCone).symm]
  simp only [mLin, LinearMap.toAddMonoidHom_coe, LinearMap.sum_apply, LinearMap.smul_apply,
    Module.Basis.coord_apply, Module.Basis.repr_self, smul_eq_mul]
  rw [Finset.sum_eq_single ρ₀]
  · simp
  · intro ρ _ hne
    have hsum : (Sum.inl ρ : ToricRay σ ⊕ Fin l) ≠ Sum.inl ρ₀ := fun h ↦ hne (Sum.inl.inj h)
    simp [hsum]
  · intro hmem; exact (hmem (Finset.mem_univ ρ₀)).elim

/-- Every smooth affine toric cone has trivial divisor class group (`Subsingleton ClassGroup`). -/
theorem subsingleton_toricConeClassGroup_of_isRegular
    (hi : IsIntegralLattice i) (hσ : IsRegularCone i σ) :
    Subsingleton (toricConeOrderSystem hi hσ.toIsToricCone).ClassGroup := by
  refine ⟨fun a b ↦ ?_⟩
  obtain ⟨D₁, rfl⟩ := (toricConeOrderSystem hi hσ.toIsToricCone).divisorClass_surjective a
  obtain ⟨D₂, rfl⟩ := (toricConeOrderSystem hi hσ.toIsToricCone).divisorClass_surjective b
  obtain ⟨m₁, rfl⟩ := toricConePrincipalHom_surjective_of_isRegular hi hσ D₁
  obtain ⟨m₂, rfl⟩ := toricConePrincipalHom_surjective_of_isRegular hi hσ D₂
  simp [OrderSystem.principalHom_apply]

/-- Smooth affine toric cone Cartier-Weil equivalence:
`toricConeCartierGroup hi hσ.toIsToricCone ≃+ WeilDivisor (ToricRay σ)`. -/
@[nolint defsWithUnderscore]
noncomputable def smoothToricCone_cartierEquivWeil_cone
    (hi : IsIntegralLattice i) (hσ : IsRegularCone i σ) :
    toricConeCartierGroup hi hσ.toIsToricCone ≃+ WeilDivisor (ToricRay σ) :=
  AddEquiv.ofBijective (toricConeCartierToWeilHom hi hσ.toIsToricCone)
    ⟨toricConeCartierToWeilHom_injective hi hσ.toIsToricCone, fun D ↦ by
      obtain ⟨m, rfl⟩ := toricConePrincipalHom_surjective_of_isRegular hi hσ D
      exact ⟨QuotientAddGroup.mk m, rfl⟩⟩

/-- Forward evaluation of `smoothToricCone_cartierEquivWeil_cone` on
`QuotientAddGroup.mk m`. -/
@[simp]
theorem smoothToricCone_cartierEquivWeil_cone_mk
    (hi : IsIntegralLattice i) (hσ : IsRegularCone i σ) (m : N →+ ℤ) :
    smoothToricCone_cartierEquivWeil_cone hi hσ (QuotientAddGroup.mk m) =
      (toricConeOrderSystem hi hσ.toIsToricCone).principalDivisor m :=
  toricConeCartierToWeilHom_mk hi hσ.toIsToricCone m

/-- Inverse characterization for `smoothToricCone_cartierEquivWeil_cone`. -/
theorem smoothToricCone_cartierEquivWeil_cone_symm_eq_iff
    (hi : IsIntegralLattice i) (hσ : IsRegularCone i σ)
    (D : WeilDivisor (ToricRay σ)) (c : toricConeCartierGroup hi hσ.toIsToricCone) :
    (smoothToricCone_cartierEquivWeil_cone hi hσ).symm D = c ↔
      toricConeCartierToWeilHom hi hσ.toIsToricCone c = D := by
  rw [(smoothToricCone_cartierEquivWeil_cone hi hσ).symm_apply_eq, eq_comm]; rfl

/-- Inverse of `smoothToricCone_cartierEquivWeil_cone` on a principal divisor. -/
@[simp]
theorem smoothToricCone_cartierEquivWeil_cone_symm_principalDivisor
    (hi : IsIntegralLattice i) (hσ : IsRegularCone i σ) (m : N →+ ℤ) :
    (smoothToricCone_cartierEquivWeil_cone hi hσ).symm
        ((toricConeOrderSystem hi hσ.toIsToricCone).principalDivisor m) =
      QuotientAddGroup.mk m := by
  rw [smoothToricCone_cartierEquivWeil_cone_symm_eq_iff, toricConeCartierToWeilHom_mk]

/-- Dual character witness for `(smoothToricCone_cartierEquivWeil_cone hi hσ).symm (ofPoint ρ)`. -/
theorem exists_character_smoothToricCone_cartierEquivWeil_cone_symm_ofPoint
    (hi : IsIntegralLattice i) (hσ : IsRegularCone i σ) (ρ : ToricRay σ) :
    ∃ m : N →+ ℤ,
      (smoothToricCone_cartierEquivWeil_cone hi hσ).symm (ofPoint ρ) = QuotientAddGroup.mk m ∧
      m (primitiveGenerator hi hσ.toIsToricCone ρ) = 1 ∧
      ∀ ρ' : ToricRay σ, ρ' ≠ ρ → m (primitiveGenerator hi hσ.toIsToricCone ρ') = 0 := by
  obtain ⟨m, hm⟩ := toricConePrincipalHom_surjective_of_isRegular hi hσ (ofPoint ρ)
  refine ⟨m, ?_, ?_, ?_⟩
  · rw [smoothToricCone_cartierEquivWeil_cone_symm_eq_iff, toricConeCartierToWeilHom_mk,
      ← OrderSystem.principalHom_apply, hm]
  · simpa using congrArg (fun D ↦ coeff D ρ) hm
  · intro ρ' hne; simpa [coeff_ofPoint_of_ne hne] using congrArg (fun D ↦ coeff D ρ') hm

/-- Full-dimensional regular cones have trivial `principalHom.ker`. -/
theorem toricConePrincipalHom_ker_eq_bot_of_isRegular_of_fullDim
    (hi : IsIntegralLattice i) (hσ : IsRegularCone i σ)
    (hfull : Nat.card (ToricRay σ) = Module.finrank ℤ N) :
    (toricConeOrderSystem hi hσ.toIsToricCone).principalHom.ker = ⊥ := by
  rw [AddSubgroup.eq_bot_iff_forall]
  intro m hm
  rw [AddMonoidHom.mem_ker, DFunLike.ext_iff] at hm
  obtain ⟨l, b, hb⟩ := hσ.exists_basis_sum
  have : Finite (ToricRay σ) := ToricRay.finite_of_fg hσ.fg
  let _ : Fintype (ToricRay σ) := Fintype.ofFinite (ToricRay σ)
  have hcard : Module.finrank ℤ N = Nat.card (ToricRay σ) + l := by
    rw [Module.finrank_eq_nat_card_basis b, Nat.card_sum, Nat.card_fin]
  have hl : l = 0 := by omega
  subst hl
  have hzero : ∀ c : ToricRay σ ⊕ Fin 0, m (b c) = 0 := by
    rintro (ρ | j)
    · have hmρ : coeff ((toricConeOrderSystem hi hσ.toIsToricCone).principalHom m) ρ = 0 := hm ρ
      rw [coeff_toricConePrincipalHom] at hmρ
      rwa [(hb ρ).eq_primitiveGenerator hi hσ.toIsToricCone]
    · exact j.elim0
  ext n; rw [← b.sum_repr n, map_sum]
  exact Finset.sum_eq_zero fun c _ ↦ by rw [map_zsmul, hzero c, smul_zero]

/-- Character-to-Weil-divisor bijection for a full-dimensional regular toric cone. -/
noncomputable def smoothFullDimToricConeCharacterEquivWeil
    (hi : IsIntegralLattice i) (hσ : IsRegularCone i σ)
    (hfull : Nat.card (ToricRay σ) = Module.finrank ℤ N) :
    (N →+ ℤ) ≃+ WeilDivisor (ToricRay σ) :=
  AddEquiv.ofBijective (toricConeOrderSystem hi hσ.toIsToricCone).principalHom
    ⟨(AddMonoidHom.ker_eq_bot_iff _).1
        (toricConePrincipalHom_ker_eq_bot_of_isRegular_of_fullDim hi hσ hfull),
      toricConePrincipalHom_surjective_of_isRegular hi hσ⟩

/-- Forward evaluation of `smoothFullDimToricConeCharacterEquivWeil`. -/
@[simp]
theorem smoothFullDimToricConeCharacterEquivWeil_apply
    (hi : IsIntegralLattice i) (hσ : IsRegularCone i σ)
    (hfull : Nat.card (ToricRay σ) = Module.finrank ℤ N) (m : N →+ ℤ) :
    smoothFullDimToricConeCharacterEquivWeil hi hσ hfull m =
      (toricConeOrderSystem hi hσ.toIsToricCone).principalDivisor m :=
  OrderSystem.principalHom_apply _ m

/-- Character-to-ray-function bijection for a full-dimensional regular toric cone. -/
noncomputable def smoothFullDimToricConeCharacterEquivFun
    (hi : IsIntegralLattice i) (hσ : IsRegularCone i σ)
    (hfull : Nat.card (ToricRay σ) = Module.finrank ℤ N) :
    (N →+ ℤ) ≃+ (ToricRay σ → ℤ) :=
  have : Finite (ToricRay σ) := ToricRay.finite_of_fg hσ.fg
  (smoothFullDimToricConeCharacterEquivWeil hi hσ hfull).trans
    (Finsupp.linearEquivFunOnFinite ℤ ℤ (ToricRay σ)).toAddEquiv

/-- Forward evaluation of `smoothFullDimToricConeCharacterEquivFun`. -/
@[simp]
theorem smoothFullDimToricConeCharacterEquivFun_apply
    (hi : IsIntegralLattice i) (hσ : IsRegularCone i σ)
    (hfull : Nat.card (ToricRay σ) = Module.finrank ℤ N) (m : N →+ ℤ) (ρ : ToricRay σ) :
    smoothFullDimToricConeCharacterEquivFun hi hσ hfull m ρ =
      m (primitiveGenerator hi hσ.toIsToricCone ρ) := by
  rw [smoothFullDimToricConeCharacterEquivFun, AddEquiv.trans_apply,
    smoothFullDimToricConeCharacterEquivWeil_apply]
  exact coeff_toricConePrincipalDivisor hi hσ.toIsToricCone m ρ

/-- Cone membership for regular toric cones via nonnegativity of dual semigroup characters. -/
theorem mem_of_forall_realCharacter_nonneg_of_isRegular
    (hi : IsIntegralLattice i) (hσ : IsRegularCone i σ) {v : V} :
    v ∈ σ ↔ ∀ m ∈ dualSemigroup hi σ, 0 ≤ hi.realCharacter m v :=
  hσ.mem_iff_forall_realCharacter_nonneg hi

private lemma toricConePrincipalDivisor_eq_divisorOfSupportFunction_ofCone
    (hi : IsIntegralLattice i) (hσ : IsToricCone i σ) (m : N →+ ℤ) (ρ : ToricRay σ) :
    coeff ((toricConeOrderSystem hi hσ).principalDivisor m) ρ =
      (Fan.ofCone hi hσ).divisorOfSupportFunction ((Fan.ofCone hi hσ).ofCharacter m)
        (Fan.Ray.ofToricRay (Fan.ofCone hi hσ)
          ⟨σ, (Fan.mem_ofCone_cones hi hσ).2 (PointedCone.IsFaceOf.refl σ)⟩ ρ) := by
  rw [Fan.divisorOfSupportFunction_ofCharacter, Fan.principalDivisorHom_apply,
    Fan.rayGenerator_ofToricRay, coeff_toricConePrincipalDivisor]

end SmoothToricConeCartierWeil

section Witnesses

/-- Concrete 2-component nodal curve gluing datum (`bananaNodalData`): two `Fin 3` components
glued along two flag pairs `(0, 0) ~ (1, 0)` and `(0, 1) ~ (1, 1)`. -/
def bananaNodalData : FlagPairData (Fin 2) (Fin 2) (fun _ ↦ Fin 3) where
  fst _ := 0
  snd _ := 1
  fstPt f := ⟨f.val, by omega⟩
  sndPt f := ⟨f.val, by omega⟩
  flagPointOf_injective' := by
    rintro ⟨f, b⟩ ⟨g, c⟩ h
    fin_cases f <;> fin_cases g <;> cases b <;> cases c <;>
      simp_all [flagPointOf_false, flagPointOf_true]

/-- `bananaNodalData` is combinatorially connected. -/
theorem bananaNodalData_connected : nodalGluingConnected bananaNodalData := by
  intro i j; fin_cases i <;> fin_cases j
  · exact Relation.ReflTransGen.refl
  · exact Relation.ReflTransGen.single ⟨0, Or.inl ⟨rfl, rfl⟩⟩
  · exact Relation.ReflTransGen.single ⟨0, Or.inr ⟨rfl, rfl⟩⟩
  · exact Relation.ReflTransGen.refl

/-- With component genera `![1, 2]`, `bananaNodalData` has arithmetic genus `4`. -/
theorem bananaNodalData_arithmeticGenus :
    nodalGluingArithmeticGenus bananaNodalData ![1, 2] = 4 := by decide

/-- The points `(0, 2)` and `(1, 2)` on `bananaNodalData` lie outside `flagPointSet`. -/
theorem bananaNodalData_smoothPoint_notMem_flagPointSet :
    (⟨0, 2⟩ : Σ i : Fin 2, (fun _ : Fin 2 ↦ Fin 3) i) ∉ flagPointSet bananaNodalData ∧
    (⟨1, 2⟩ : Σ i : Fin 2, (fun _ : Fin 2 ↦ Fin 3) i) ∉ flagPointSet bananaNodalData := by
  constructor <;>
  · rw [mem_flagPointSet]
    rintro ⟨f, h | h⟩ <;> fin_cases f <;> simp [bananaNodalData, fstPoint_def, sndPoint_def] at h

/-- Smooth-locus divisor `2 • ofPoint ν(0, 2) + ofPoint ν(1, 2)` conserves degree `3`. -/
theorem bananaNodalData_smoothDivisor_pullback_degree :
    let D : WeilDivisor (GluedCurve bananaNodalData) :=
      (2 : ℤ) • ofPoint (nodalGluingNormMap bananaNodalData ⟨0, 2⟩) +
        ofPoint (nodalGluingNormMap bananaNodalData ⟨1, 2⟩)
    nodalGluingDivisorPullback bananaNodalData D =
      (2 : ℤ) • ofPoint (⟨0, 2⟩ : Σ i : Fin 2, (fun _ : Fin 2 ↦ Fin 3) i) +
        ofPoint (⟨1, 2⟩ : Σ i : Fin 2, (fun _ : Fin 2 ↦ Fin 3) i) ∧
    degree D = 3 ∧
    degree (nodalGluingDivisorPullback bananaNodalData D) = 3 := by
  intro D
  have hs := bananaNodalData_smoothPoint_notMem_flagPointSet
  have hpull : nodalGluingDivisorPullback bananaNodalData D =
      (2 : ℤ) • ofPoint (⟨0, 2⟩ : Σ i : Fin 2, (fun _ : Fin 2 ↦ Fin 3) i) +
        ofPoint (⟨1, 2⟩ : Σ i : Fin 2, (fun _ : Fin 2 ↦ Fin 3) i) := by
    simp only [D, map_add, map_zsmul, nodalGluingDivisorPullback_ofPoint_smooth _ hs.1,
      nodalGluingDivisorPullback_ofPoint_smooth _ hs.2]
  exact ⟨hpull, by simp [D, degree_add, map_zsmul, degree_ofPoint],
    by rw [hpull]; simp [degree_add, map_zsmul, degree_ofPoint]⟩

/-- Node divisor `ofPoint (nodeOfFlag bananaNodalData 0)` splits from degree `1` to degree `2`. -/
theorem bananaNodalData_nodeDivisor_pullback_splitting :
    let D : WeilDivisor (GluedCurve bananaNodalData) := ofPoint (nodeOfFlag bananaNodalData 0)
    nodalGluingDivisorPullback bananaNodalData D =
      ofPoint (⟨0, 0⟩ : Σ i : Fin 2, (fun _ : Fin 2 ↦ Fin 3) i) +
        ofPoint (⟨1, 0⟩ : Σ i : Fin 2, (fun _ : Fin 2 ↦ Fin 3) i) ∧
    degree D = 1 ∧ degree (nodalGluingDivisorPullback bananaNodalData D) = 2 := by
  intro D
  have hpull : nodalGluingDivisorPullback bananaNodalData D =
      ofPoint (⟨0, 0⟩ : Σ i : Fin 2, (fun _ : Fin 2 ↦ Fin 3) i) +
        ofPoint (⟨1, 0⟩ : Σ i : Fin 2, (fun _ : Fin 2 ↦ Fin 3) i) := by
    simpa [D, bananaNodalData, fstPoint_def, sndPoint_def] using
      nodalGluingDivisorPullback_ofPoint_node bananaNodalData 0
  have hdegP : degree (nodalGluingDivisorPullback bananaNodalData D) = 2 := by
    rw [hpull, degree_add, degree_ofPoint, degree_ofPoint]; norm_num
  exact ⟨hpull, degree_ofPoint _, hdegP⟩

/-- Positive 1D smooth toric cone witness (`affineRayCone` in `ℝ¹`): regularity. -/
theorem affineRayCone_isRegularCone :
    IsRegularCone ((Int.castAddHom ℝ).compLeft (Fin 1))
      (PointedCone.hull ℝ {(1 : Fin 1 → ℝ)}) := by
  rw [← affineRayCone_def]; exact isRegularCone_affineRayCone

/-- Positive 1D smooth toric cone witness (`affineRayCone` in `ℝ¹`): Gordan finite generation. -/
theorem affineRayCone_dualMonoid_fg :
    AddMonoid.FG (dualSemigroup (isIntegralLattice_intCast 1)
      (PointedCone.hull ℝ {(1 : Fin 1 → ℝ)})) :=
  toricCone_dualMonoid_finitelyGenerated_of_isToricCone
    (isIntegralLattice_intCast 1) affineRayCone_isRegularCone.toIsToricCone

private lemma affineRayCone_fullDim :
    Nat.card (ToricRay (PointedCone.hull ℝ {(1 : Fin 1 → ℝ)})) =
      Module.finrank ℤ (Fin 1 → ℤ) := by
  have hle := affineRayCone_isRegularCone.card_toricRay_le_finrank
  have hne : (PointedCone.hull ℝ {(1 : Fin 1 → ℝ)}) ≠ ⊥ := fun hbot ↦ by
    have hmem : (1 : Fin 1 → ℝ) ∈ (⊥ : PointedCone ℝ (Fin 1 → ℝ)) :=
      hbot ▸ PointedCone.subset_hull (Set.mem_singleton _)
    simp at hmem
  have : Finite (ToricRay (PointedCone.hull ℝ {(1 : Fin 1 → ℝ)})) :=
    ToricRay.finite_of_fg affineRayCone_isRegularCone.fg
  have : Nonempty (ToricRay (PointedCone.hull ℝ {(1 : Fin 1 → ℝ)})) :=
    ToricRay.nonempty_of_ne_bot affineRayCone_isRegularCone.fg
      affineRayCone_isRegularCone.salient hne
  have hpos : 0 < Nat.card (ToricRay (PointedCone.hull ℝ {(1 : Fin 1 → ℝ)})) := Nat.card_pos
  simp only [Module.finrank_fin_fun] at hle ⊢; omega

/-- Positive 1D smooth toric cone witness: unimodular character-to-Weil bijection. -/
noncomputable def affineRayConeCharacterEquivWeil :
    ((Fin 1 → ℤ) →+ ℤ) ≃+ WeilDivisor (ToricRay (PointedCone.hull ℝ {(1 : Fin 1 → ℝ)})) :=
  smoothFullDimToricConeCharacterEquivWeil
    (isIntegralLattice_intCast 1) affineRayCone_isRegularCone affineRayCone_fullDim

/-- Positive 1D smooth toric cone witness: trivial class group. -/
theorem affineRayCone_subsingleton_classGroup :
    Subsingleton (toricConeOrderSystem (isIntegralLattice_intCast 1)
      affineRayCone_isRegularCone.toIsToricCone).ClassGroup :=
  subsingleton_toricConeClassGroup_of_isRegular
    (isIntegralLattice_intCast 1) affineRayCone_isRegularCone

/-- Positive 2D smooth toric cone witness (`affinePlaneBlowUpUpperCone` in `ℝ²`): regularity. -/
theorem affinePlaneBlowUpUpperCone_isRegularCone :
    IsRegularCone
      (((Int.castAddHom ℝ).compLeft (Fin 1)).prodMap ((Int.castAddHom ℝ).compLeft (Fin 1)))
      (PointedCone.hull ℝ
        {((0 : Fin 1 → ℝ), (1 : Fin 1 → ℝ)), ((1 : Fin 1 → ℝ), (1 : Fin 1 → ℝ))}) := by
  rw [← affinePlaneBlowUpUpperCone_def]; exact isRegularCone_affinePlaneBlowUpUpperCone

/-- Positive 2D smooth toric cone witness: Gordan finite generation. -/
theorem affinePlaneBlowUpUpperCone_dualMonoid_fg :
    AddMonoid.FG (dualSemigroup
      ((isIntegralLattice_intCast 1).prod (isIntegralLattice_intCast 1))
      (PointedCone.hull ℝ
        {((0 : Fin 1 → ℝ), (1 : Fin 1 → ℝ)), ((1 : Fin 1 → ℝ), (1 : Fin 1 → ℝ))})) :=
  toricCone_dualMonoid_finitelyGenerated_of_isToricCone
    ((isIntegralLattice_intCast 1).prod (isIntegralLattice_intCast 1))
    affinePlaneBlowUpUpperCone_isRegularCone.toIsToricCone

/-- Positive 2D smooth toric cone witness: Cartier-Weil group isomorphism. -/
noncomputable def affinePlaneBlowUpUpperConeCartierEquivWeil :
    toricConeCartierGroup
        ((isIntegralLattice_intCast 1).prod (isIntegralLattice_intCast 1))
        affinePlaneBlowUpUpperCone_isRegularCone.toIsToricCone ≃+
      WeilDivisor (ToricRay (PointedCone.hull ℝ
        {((0 : Fin 1 → ℝ), (1 : Fin 1 → ℝ)), ((1 : Fin 1 → ℝ), (1 : Fin 1 → ℝ))})) :=
  smoothToricCone_cartierEquivWeil_cone
    ((isIntegralLattice_intCast 1).prod (isIntegralLattice_intCast 1))
    affinePlaneBlowUpUpperCone_isRegularCone

/-- Positive 2D smooth toric cone witness: trivial class group. -/
theorem affinePlaneBlowUpUpperCone_subsingleton_classGroup :
    Subsingleton (toricConeOrderSystem
      ((isIntegralLattice_intCast 1).prod (isIntegralLattice_intCast 1))
      affinePlaneBlowUpUpperCone_isRegularCone.toIsToricCone).ClassGroup :=
  subsingleton_toricConeClassGroup_of_isRegular
    ((isIntegralLattice_intCast 1).prod (isIntegralLattice_intCast 1))
    affinePlaneBlowUpUpperCone_isRegularCone

private lemma singularCone_eq_divisorSingularCone :
    PointedCone.hull ℝ
      {((Int.castAddHom ℝ).compLeft (Fin 2)) (fun j : Fin 2 ↦ if j = 0 then 2 else -1),
       ((Int.castAddHom ℝ).compLeft (Fin 2)) (fun j : Fin 2 ↦ if j = 0 then 0 else 1)} =
    divisorSingularCone := by
  rw [show (fun j : Fin 2 ↦ if j = 0 then (2 : ℤ) else -1) = divisorSingularVec 0 from
      funext fun j ↦ (divisorSingularVec_zero j).symm,
    show (fun j : Fin 2 ↦ if j = 0 then (0 : ℤ) else 1) = divisorSingularVec 1 from
      funext fun j ↦ (divisorSingularVec_one j).symm, divisorSingularCone_def]
  congr 1; ext x; simp [Fin.exists_fin_two, eq_comm]

private lemma divisorSingularCone_principalHom_not_surjective :
    ¬ Function.Surjective
      (toricConeOrderSystem (isIntegralLattice_intCast 2)
        isToricCone_divisorSingularCone).principalHom := by
  let ρ₀ := divisorSingularFstRay.toToricRay
    divisorSingularFan divisorSingularTopCone divisorSingularFstRay_le_topCone
  let ρ₁ := divisorSingularSndRay.toToricRay
    divisorSingularFan divisorSingularTopCone divisorSingularSndRay_le_topCone
  have hgen0 : primitiveGenerator (isIntegralLattice_intCast 2)
      isToricCone_divisorSingularCone ρ₀ = divisorSingularVec 0 :=
    (divisorSingularFan.primitiveGenerator_toToricRay divisorSingularTopCone
      divisorSingularFstRay divisorSingularFstRay_le_topCone).trans
      rayGenerator_divisorSingularFstRay
  have hgen1 : primitiveGenerator (isIntegralLattice_intCast 2)
      isToricCone_divisorSingularCone ρ₁ = divisorSingularVec 1 :=
    (divisorSingularFan.primitiveGenerator_toToricRay divisorSingularTopCone
      divisorSingularSndRay divisorSingularSndRay_le_topCone).trans
      rayGenerator_divisorSingularSndRay
  have hne : ρ₀ ≠ ρ₁ := fun heq ↦ by
    have h0 := congrFun (hgen0.symm.trans ((congrArg _ heq).trans hgen1)) 0
    simp [divisorSingularVec_zero, divisorSingularVec_one] at h0
  intro hsurj; obtain ⟨m, hm⟩ := hsurj (ofPoint ρ₀)
  have hm0 : m (divisorSingularVec 0) = 1 := by
    simpa [hgen0] using congrArg (fun D ↦ coeff D ρ₀) hm
  have hm1 : m (divisorSingularVec 1) = 0 := by
    simpa [hgen1, coeff_ofPoint_of_ne hne.symm] using congrArg (fun D ↦ coeff D ρ₁) hm
  let e₀ : Fin 2 → ℤ := fun j ↦ if j = 0 then 1 else 0
  have hsum : divisorSingularVec 0 + divisorSingularVec 1 = 2 • e₀ := by
    ext j; fin_cases j <;> simp [e₀]
  have heven : m (divisorSingularVec 0 + divisorSingularVec 1) = 2 * m e₀ := by
    rw [hsum, map_nsmul]; simp
  rw [map_add, hm0, hm1] at heven; omega

/-- Negative sharpness witness: the singular 2D cone `cone{(2, -1), (0, 1)}` is a toric cone. -/
theorem singularToricCone_isToricCone :
    IsToricCone ((Int.castAddHom ℝ).compLeft (Fin 2))
      (PointedCone.hull ℝ
        {((Int.castAddHom ℝ).compLeft (Fin 2)) (fun j : Fin 2 ↦ if j = 0 then 2 else -1),
         ((Int.castAddHom ℝ).compLeft (Fin 2)) (fun j : Fin 2 ↦ if j = 0 then 0 else 1)}) := by
  rw [singularCone_eq_divisorSingularCone]; exact isToricCone_divisorSingularCone

/-- Negative sharpness witness: on `cone{(2, -1), (0, 1)}`, `principalHom` is NOT surjective. -/
theorem singularToricCone_principalHom_not_surjective :
    ¬ Function.Surjective
      (toricConeOrderSystem (isIntegralLattice_intCast 2)
        singularToricCone_isToricCone).principalHom := by
  have haux : ∀ (σ' : PointedCone ℝ (Fin 2 → ℝ))
      (hσ' : IsToricCone ((Int.castAddHom ℝ).compLeft (Fin 2)) σ'), σ' = divisorSingularCone →
      ¬ Function.Surjective (toricConeOrderSystem (isIntegralLattice_intCast 2) hσ').principalHom :=
    by rintro _ hσ' rfl; exact divisorSingularCone_principalHom_not_surjective
  exact haux _ singularToricCone_isToricCone singularCone_eq_divisorSingularCone

/-- Negative sharpness witness: `cone{(2, -1), (0, 1)}` is NOT regular. -/
theorem singularToricCone_not_isRegularCone :
    ¬ IsRegularCone ((Int.castAddHom ℝ).compLeft (Fin 2))
      (PointedCone.hull ℝ
        {((Int.castAddHom ℝ).compLeft (Fin 2)) (fun j : Fin 2 ↦ if j = 0 then 2 else -1),
         ((Int.castAddHom ℝ).compLeft (Fin 2)) (fun j : Fin 2 ↦ if j = 0 then 0 else 1)}) :=
  fun hreg ↦ singularToricCone_principalHom_not_surjective
    (toricConePrincipalHom_surjective_of_isRegular (isIntegralLattice_intCast 2) hreg)

/-- Existential sharpness witness for non-regularity and non-surjectivity of `principalHom`. -/
theorem exists_singularToricCone_not_isRegularCone_and_not_surjective :
    ∃ (σ : PointedCone ℝ (Fin 2 → ℝ))
      (hσ : IsToricCone ((Int.castAddHom ℝ).compLeft (Fin 2)) σ),
      ¬ IsRegularCone ((Int.castAddHom ℝ).compLeft (Fin 2)) σ ∧
      ¬ Function.Surjective (toricConeOrderSystem (isIntegralLattice_intCast 2) hσ).principalHom :=
  ⟨_, singularToricCone_isToricCone,
    singularToricCone_not_isRegularCone, singularToricCone_principalHom_not_surjective⟩

end Witnesses

end AlgebraicGeometry.WeilToricInterop
