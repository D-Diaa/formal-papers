module

public import PaperLib.Algebra.Lie.Color.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import TauCeti.Algebra.DirectSum.Component

import Mathlib.LinearAlgebra.Dimension.Finite
import TauCeti.Algebra.DirectSum.Internal

/-!
# Graded Dual Spaces and Dual Representations of Color Algebras

This module develops the graded dual decomposition $V^* = \bigoplus_{a \in G} V^*_a$ and dual
color representations for internally $G$-graded modules and color algebras over a commutative
ring `K`:

1. **Graded dual subspaces (`PaperLib.LieColor.dualGrading`)**: for an internally `G`-graded
   `K`-module `(V, 𝒱)`, the degree-`a` dual subspace `dualGrading 𝒱 a ≤ Module.Dual K V` consists
   of linear functionals vanishing on `𝒱 b` for all `b ≠ -a`.
2. **Internal direct-sum decomposition
   (`PaperLib.LieColor.decompositionDualGradingOfFiniteSupport`,
   `PaperLib.LieColor.instDecompositionDualGrading`)**: whenever `{g : G // 𝒱 g ≠ ⊥}` is
   finite—and in particular for every finite-dimensional `G`-graded vector space over a field
   `K`—the dual projections `dualProj 𝒱 a` yield an internal direct-sum decomposition
   `Module.Dual K V ≃ ⨁ a : G, dualGrading 𝒱 a`.
3. **Dual color actions and representations (`PaperLib.LieColor.dualAction`)**: for a graded
   action `φ : A →ₗ[K] Module.End K V`, the twisted dual action `φ^*` defined on homogeneous
   `x ∈ 𝒜 a`, `α ∈ V^*_c` by `⟨φ^*(x)α, v⟩ = -ε(a, c) ⟨α, φ(x)v⟩` is graded, makes
   `(V^*, -μ^*)` a representation of an `ε`-commutative associative algebra `(A, ·, ε)` when
   `(V, μ)` is one, and makes `(V^*, ρ^*)` a representation of a Lie color algebra
   `(A, [·, ·], ε)` when `(V, ρ)` is one.
4. **Separation witnesses**: nontrivial `ZMod 2`-graded Koszul witnesses showing `(V^*, -μ^*)`
   succeeds while untwisted `(V^*, μ^*)` fails associativity when `2 ≠ 0`.

## Main definitions

- `PaperLib.LieColor.dualGrading`, `PaperLib.LieColor.dualProj`,
  `PaperLib.LieColor.decompositionDualGradingOfFiniteSupport`,
  `PaperLib.LieColor.instDecompositionDualGrading`.
- `PaperLib.LieColor.dualAction`, `PaperLib.LieColor.koszulDualWitnessMul`.

## Main results

- `PaperLib.LieColor.sum_homogeneousComponent_of_finite_support`,
  `PaperLib.LieColor.finite_support_of_finiteDimensional`.
- `PaperLib.LieColor.dualAction_of_mem`, `PaperLib.LieColor.IsGradedAction.dualAction`,
  `PaperLib.LieColor.IsEpsCommAssocRepr.neg_dualAction`,
  `PaperLib.LieColor.IsLieColorRepr.dualAction`.
- `PaperLib.LieColor.isEpsCommAssocRepr_neg_dualAction_koszulWitness`,
  `PaperLib.LieColor.not_isEpsCommAssocRepr_dualAction_koszulWitness`.

## References

- M. Scheunert, *Generalized Lie algebras*, J. Math. Phys. 20 (1979), no. 4, 712–720,
  DOI `10.1063/1.524113`.
- V. Rittenberg and D. Wyler, *Generalized superalgebras*, Nuclear Phys. B 139 (1978), no. 3,
  189–202, DOI `10.1016/0550-3213(78)90186-4`.
- L. E. Ross, *Representations of graded Lie algebras*, Trans. Amer. Math. Soc. 120 (1965),
  no. 1, 17–23, DOI `10.1090/s0002-9947-1965-0185043-1`.
- Y. A. Bahturin, A. A. Mikhalev, V. M. Petrogradsky, and M. V. Zaicev,
  *Infinite Dimensional Lie Superalgebras*, De Gruyter Expositions in Mathematics 7,
  De Gruyter, 1992, DOI `10.1515/9783110851205`.
- I. M. Musson, *Lie Superalgebras and Enveloping Algebras*, Graduate Studies in Mathematics 131,
  American Mathematical Society, 2012, DOI `10.1090/gsm/131`.
-/

public section

open scoped DirectSum

namespace PaperLib.LieColor

/-! ### 1. Graded Dual Subspaces and Component Projections -/

section HomogeneousSupport

variable {K G V : Type*} [CommRing K] [DecidableEq G] [AddCommGroup V] [Module K V]
  (𝒱 : G → Submodule K V) [_root_.DirectSum.Decomposition 𝒱]

/-- Summing homogeneous component projections over a finite set `S` covering the nonzero summands
of `𝒱` reconstructs every vector `v : V`. -/
theorem sum_homogeneousComponent_of_finite_support {S : Finset G}
    (hS : ∀ g : G, 𝒱 g ≠ ⊥ → g ∈ S) (v : V) :
    ∑ g ∈ S, TauCeti.homogeneousComponent 𝒱 g v = v := by
  classical
  have hsub : (_root_.DirectSum.decompose 𝒱 v).support ⊆ S := by
    intro g hg
    refine hS g fun hbot ↦ ?_
    have hmem : (_root_.DirectSum.decompose 𝒱 v g : V) = 0 :=
      (Submodule.mem_bot K).mp (by rw [← hbot]; exact (_root_.DirectSum.decompose 𝒱 v g).2)
    exact (DFinsupp.mem_support_iff.mp hg) (Subtype.ext hmem)
  conv_rhs => rw [← _root_.DirectSum.sum_support_decompose 𝒱 v]
  rw [← Finset.sum_subset hsub (f := fun g ↦ TauCeti.homogeneousComponent 𝒱 g v) (fun g _ hg ↦ by
    rw [TauCeti.homogeneousComponent_apply]
    have h0 : _root_.DirectSum.decompose 𝒱 v g = 0 := DFinsupp.notMem_support_iff.mp hg
    exact congrArg (fun z : 𝒱 g ↦ (z : V)) h0)]
  exact Finset.sum_congr rfl fun g _ ↦ TauCeti.homogeneousComponent_apply 𝒱 g v

end HomogeneousSupport

section DualGrading

variable {K G V : Type*} [CommRing K] [AddCommGroup G] [AddCommGroup V] [Module K V]

/-- The degree-`a` graded dual subspace
`V^*_a = {α ∈ V^* | ∀ b ≠ -a, ∀ v ∈ 𝒱 b, α v = 0}`. -/
def dualGrading (𝒱 : G → Submodule K V) (a : G) : Submodule K (Module.Dual K V) where
  carrier := {α | ∀ b : G, b ≠ -a → ∀ v ∈ 𝒱 b, α v = 0}
  zero_mem' _ _ _ _ := rfl
  add_mem' h₁ h₂ b hb v hv := by
    simp only [LinearMap.add_apply, h₁ b hb v hv, h₂ b hb v hv, add_zero]
  smul_mem' c _ h b hb v hv := by
    simp only [LinearMap.smul_apply, smul_eq_mul, h b hb v hv, mul_zero]

/-- Membership characterization for `PaperLib.LieColor.dualGrading`. -/
theorem mem_dualGrading_iff {𝒱 : G → Submodule K V} {a : G} {α : Module.Dual K V} :
    α ∈ dualGrading 𝒱 a ↔ ∀ b : G, b ≠ -a → ∀ v ∈ 𝒱 b, α v = 0 := by
  rfl

section DualProj

variable [DecidableEq G] (𝒱 : G → Submodule K V) [_root_.DirectSum.Decomposition 𝒱]

/-- Canonical degree-`a` projection on `Module.Dual K V` sending `α` to `α ∘ π_{-a}`. -/
noncomputable def dualProj (a : G) : Module.Dual K V →ₗ[K] Module.Dual K V where
  toFun α := α.comp (TauCeti.homogeneousComponent 𝒱 (-a))
  map_add' α₁ α₂ := by ext v; simp
  map_smul' c α := by ext v; simp

/-- Pointwise evaluation of `PaperLib.LieColor.dualProj`. -/
@[simp, grind =]
theorem dualProj_apply (a : G) (α : Module.Dual K V) (v : V) :
    dualProj 𝒱 a α v = α (TauCeti.homogeneousComponent 𝒱 (-a) v) := by
  unfold dualProj; rfl

/-- `PaperLib.LieColor.dualProj 𝒱 a` lands inside `dualGrading 𝒱 a`. -/
theorem dualProj_mem (a : G) (α : Module.Dual K V) :
    dualProj 𝒱 a α ∈ dualGrading 𝒱 a := fun b hb v hv ↦ by
  rw [dualProj_apply, TauCeti.homogeneousComponent_apply_of_mem_ne 𝒱 hv hb, map_zero]

/-- If `𝒱 (-a) = ⊥`, then `dualProj 𝒱 a = 0`. -/
theorem dualProj_eq_zero_of_eq_bot {a : G} (hbot : 𝒱 (-a) = ⊥) :
    dualProj 𝒱 a = 0 := by
  ext α v
  have hmem : TauCeti.homogeneousComponent 𝒱 (-a) v ∈ 𝒱 (-a) :=
    TauCeti.homogeneousComponent_mem 𝒱 (-a) v
  rw [hbot, Submodule.mem_bot] at hmem
  simp [hmem]

/-- On an element `β ∈ dualGrading 𝒱 c`, `dualProj 𝒱 a` vanishes for `a ≠ c`. -/
theorem dualProj_of_mem_ne {a c : G} {β : Module.Dual K V}
    (hβ : β ∈ dualGrading 𝒱 c) (hac : a ≠ c) : dualProj 𝒱 a β = 0 := by
  ext v
  have hne : -a ≠ -c := fun h ↦ hac (neg_inj.mp h)
  exact hβ (-a) hne _ (TauCeti.homogeneousComponent_mem 𝒱 (-a) v)

/-- On an element `β ∈ dualGrading 𝒱 c`, `dualProj 𝒱 c β = β`. -/
theorem dualProj_of_mem_same {c : G} {β : Module.Dual K V} (hβ : β ∈ dualGrading 𝒱 c) :
    dualProj 𝒱 c β = β := by
  ext v
  classical
  have hsum := _root_.DirectSum.sum_support_decompose 𝒱 v
  conv_rhs => rw [← hsum]
  rw [map_sum]
  by_cases hmem : -c ∈ (_root_.DirectSum.decompose 𝒱 v).support
  · rw [Finset.sum_eq_single (-c)]
    · rw [dualProj_apply, TauCeti.homogeneousComponent_apply]
    · intro b _ hbc
      exact hβ b hbc _ (_root_.DirectSum.decompose 𝒱 v b).2
    · intro habs; exact absurd hmem habs
  · have hzero : (_root_.DirectSum.decompose 𝒱 v (-c) : V) = 0 := by
      have h0 : _root_.DirectSum.decompose 𝒱 v (-c) = 0 := DFinsupp.notMem_support_iff.mp hmem
      exact congrArg (fun z : 𝒱 (-c) ↦ (z : V)) h0
    rw [dualProj_apply, TauCeti.homogeneousComponent_apply, hzero, map_zero]
    symm
    refine Finset.sum_eq_zero fun b hb ↦ ?_
    have hbc : b ≠ -c := fun heq ↦ hmem (heq ▸ hb)
    exact hβ b hbc _ (_root_.DirectSum.decompose 𝒱 v b).2

end DualProj

/-! ### 2. Internal Direct-Sum Decomposition of `Module.Dual K V` -/

section DualDecomposition

variable [DecidableEq G] (𝒱 : G → Submodule K V) [_root_.DirectSum.Decomposition 𝒱]

/-- Whenever only finitely many graded pieces `𝒱 g` are nonzero, `Module.Dual K V` decomposes
internally into the direct sum of `dualGrading 𝒱 a` over `a : G`. -/
@[instance_reducible]
noncomputable def decompositionDualGradingOfFiniteSupport
    (hfin : Finite {g : G // 𝒱 g ≠ ⊥}) :
    _root_.DirectSum.Decomposition (dualGrading (K := K) 𝒱) := by
  classical
  have : Fintype {g : G // 𝒱 g ≠ ⊥} := Fintype.ofFinite _
  let S : Finset G := Finset.univ.image (fun p : {g : G // 𝒱 g ≠ ⊥} ↦ p.1)
  have hS : ∀ g : G, 𝒱 g ≠ ⊥ → g ∈ S := fun g hg ↦
    Finset.mem_image.mpr ⟨⟨g, hg⟩, Finset.mem_univ _, rfl⟩
  let T : Finset G := S.image (fun g ↦ -g)
  let piece : ∀ a : G, Module.Dual K V →ₗ[K] ↥(dualGrading (K := K) 𝒱 a) := fun a ↦
    (dualProj 𝒱 a).codRestrict (dualGrading 𝒱 a) (dualProj_mem 𝒱 a)
  let dec : Module.Dual K V →ₗ[K] ⨁ a : G, ↥(dualGrading (K := K) 𝒱 a) :=
    ∑ a ∈ T, (_root_.DirectSum.lof K G (fun a ↦ ↥(dualGrading (K := K) 𝒱 a)) a).comp (piece a)
  refine _root_.DirectSum.Decomposition.ofLinearMap (dualGrading (K := K) 𝒱) dec ?_ ?_
  · ext α v
    simp only [LinearMap.comp_apply, LinearMap.sum_apply, map_sum,
      _root_.DirectSum.coeLinearMap_lof, LinearMap.id_apply, dec, piece,
      LinearMap.codRestrict_apply, dualProj_apply]
    rw [← map_sum]
    congr 1
    rw [Finset.sum_image (f := fun g ↦ TauCeti.homogeneousComponent 𝒱 (-g) v)
      (fun x _ y _ hxy ↦ neg_inj.mp hxy)]
    simp only [neg_neg]
    exact sum_homogeneousComponent_of_finite_support 𝒱 hS v
  · refine _root_.DirectSum.linearMap_ext K fun c ↦
      LinearMap.ext fun β ↦ _root_.DirectSum.ext fun a ↦ ?_
    apply Subtype.ext
    simp only [LinearMap.comp_apply, LinearMap.id_apply, dec,
      LinearMap.sum_apply, _root_.DirectSum.lof_eq_of, _root_.DirectSum.coeLinearMap_of]
    rw [_root_.DirectSum.sum_apply, AddSubmonoidClass.coe_finsetSum]
    by_cases hac : a = c
    · subst hac
      rw [_root_.DirectSum.of_eq_same]
      by_cases haT : a ∈ T
      · rw [Finset.sum_eq_single a]
        · rw [_root_.DirectSum.of_eq_same]
          exact dualProj_of_mem_same 𝒱 β.2
        · intro b _ hba
          rw [_root_.DirectSum.of_eq_of_ne _ _ _ (Ne.symm hba), ZeroMemClass.coe_zero]
        · intro hne; exact absurd haT hne
      · rw [Finset.sum_eq_zero]
        · symm
          ext v
          rw [← sum_homogeneousComponent_of_finite_support 𝒱 hS v, map_sum]
          refine Finset.sum_eq_zero fun g hg ↦ ?_
          have hga : g ≠ -a := fun heq ↦ haT (Finset.mem_image.mpr ⟨g, hg, by rw [heq, neg_neg]⟩)
          exact β.2 g hga _ (TauCeti.homogeneousComponent_mem 𝒱 g v)
        · intro b hb
          have hba : b ≠ a := fun heq ↦ haT (heq ▸ hb)
          rw [_root_.DirectSum.of_eq_of_ne _ _ _ (Ne.symm hba), ZeroMemClass.coe_zero]
    · rw [_root_.DirectSum.of_eq_of_ne (i := c) (j := a) _ hac, ZeroMemClass.coe_zero]
      refine Finset.sum_eq_zero fun b _ ↦ ?_
      by_cases hba : b = a
      · subst hba
        rw [_root_.DirectSum.of_eq_same]
        exact dualProj_of_mem_ne 𝒱 β.2 hac
      · rw [_root_.DirectSum.of_eq_of_ne _ _ _ (Ne.symm hba), ZeroMemClass.coe_zero]

end DualDecomposition

end DualGrading

section FiniteSupportField

variable {K G V : Type*} [Field K] [DecidableEq G]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  (𝒱 : G → Submodule K V) [_root_.DirectSum.Decomposition 𝒱]

/-- On any finite-dimensional `G`-graded vector space `(V, 𝒱)` over a field `K`, only finitely
many homogeneous pieces `𝒱 g` are nonzero. -/
theorem finite_support_of_finiteDimensional :
    Finite {g : G // 𝒱 g ≠ ⊥} := by
  choose v hv_mem hv_ne using fun p : {g : G // 𝒱 g ≠ ⊥} ↦
    Submodule.exists_mem_ne_zero_of_ne_bot p.2
  have hli : LinearIndependent K v := by
    rw [linearIndependent_iff']
    intro s c hc p hp
    have hcomp := congrArg (fun z : V ↦ (_root_.DirectSum.decompose 𝒱 z p.1 : V)) hc
    rw [_root_.DirectSum.decompose_sum] at hcomp
    rw [_root_.DirectSum.sum_apply, AddSubmonoidClass.coe_finsetSum] at hcomp
    simp only [_root_.DirectSum.decompose_smul, _root_.DirectSum.smul_apply, SetLike.val_smul,
      _root_.DirectSum.decompose_zero, _root_.DirectSum.zero_apply,
      ZeroMemClass.coe_zero] at hcomp
    rw [Finset.sum_eq_single p] at hcomp
    · rw [_root_.DirectSum.decompose_of_mem_same 𝒱 (hv_mem p)] at hcomp
      exact (smul_eq_zero.mp hcomp).resolve_right (hv_ne p)
    · intro q _ hqp
      have hne : q.1 ≠ p.1 := fun h ↦ hqp (Subtype.ext h)
      rw [_root_.DirectSum.decompose_of_mem_ne 𝒱 (hv_mem q) hne, smul_zero]
    · intro habs; exact absurd hp habs
  exact hli.finite

end FiniteSupportField

section DualField

variable {K G V : Type*} [Field K] [AddCommGroup G] [DecidableEq G]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  (𝒱 : G → Submodule K V) [_root_.DirectSum.Decomposition 𝒱]

/-- Every finite-dimensional `G`-graded vector space `(V, 𝒱)` over a field `K` equips its dual
`Module.Dual K V` with a canonical internal direct-sum decomposition into `dualGrading 𝒱`. -/
noncomputable instance instDecompositionDualGrading :
    _root_.DirectSum.Decomposition (dualGrading (K := K) 𝒱) :=
  decompositionDualGradingOfFiniteSupport 𝒱 (finite_support_of_finiteDimensional 𝒱)

end DualField

/-! ### 3. Dual Color Action and Dual Representations -/

section DualAction

variable {K G A V : Type*} [CommRing K] [AddCommGroup G] [DecidableEq G]
  [AddCommGroup A] [Module K A] [AddCommGroup V] [Module K V]
  (𝒜 : G → Submodule K A) [_root_.DirectSum.Decomposition 𝒜]
  (𝒱 : G → Submodule K V) [_root_.DirectSum.Decomposition (dualGrading (K := K) 𝒱)]
  (ε : SkewBicharacter G K) (φ : A →ₗ[K] Module.End K V)

/-- Dual color action `φ^* : A →ₗ[K] Module.End K (Module.Dual K V)` defined on homogeneous
`x ∈ 𝒜 a` and `α ∈ dualGrading 𝒱 c` by `⟨φ^*(x)α, v⟩ = -ε(a, c) ⟨α, φ(x)v⟩`. -/
noncomputable def dualAction : A →ₗ[K] Module.End K (Module.Dual K V) :=
  PaperLib.DirectSum.bilinearExtend 𝒜 (dualGrading (K := K) 𝒱) fun a c ↦
    LinearMap.mk₂ K
      (fun x α ↦ (-((ε a c : K))) • ((α : Module.Dual K V).comp (φ (x : A))))
      (fun x₁ x₂ α ↦ by
        ext v
        simp only [Submodule.coe_add, map_add, LinearMap.add_apply, LinearMap.smul_apply,
          LinearMap.comp_apply, smul_eq_mul]
        ring)
      (fun r x α ↦ by
        ext v
        simp only [SetLike.val_smul, map_smul, LinearMap.smul_apply, LinearMap.comp_apply,
          smul_eq_mul]
        ring)
      (fun x α₁ α₂ ↦ by
        ext v
        simp only [Submodule.coe_add, LinearMap.add_apply, LinearMap.smul_apply,
          LinearMap.comp_apply, smul_eq_mul]
        ring)
      (fun r x α ↦ by
        ext v
        simp only [SetLike.val_smul, LinearMap.smul_apply, LinearMap.comp_apply,
          smul_eq_mul]
        ring)

/-- Evaluation of `PaperLib.LieColor.dualAction` on homogeneous elements `x ∈ 𝒜 a` and
`α ∈ dualGrading 𝒱 c`. -/
theorem dualAction_of_mem {a c : G} {x : A} {α : Module.Dual K V}
    (hx : x ∈ 𝒜 a) (hα : α ∈ dualGrading (K := K) 𝒱 c) (v : V) :
    dualAction 𝒜 𝒱 ε φ x α v = -((ε a c : K) * α (φ x v)) := by
  unfold dualAction
  rw [PaperLib.DirectSum.bilinearExtend_of_mem 𝒜 (dualGrading (K := K) 𝒱) _ hx hα]
  simp

/-- Evaluation of `PaperLib.LieColor.dualAction` on homogeneous subtype elements. -/
@[simp, grind =]
theorem dualAction_coe {a c : G} (x : 𝒜 a) (α : dualGrading (K := K) 𝒱 c) (v : V) :
    dualAction 𝒜 𝒱 ε φ (x : A) (α : Module.Dual K V) v =
      -((ε a c : K) * (α : Module.Dual K V) (φ x v)) :=
  dualAction_of_mem 𝒜 𝒱 ε φ x.2 α.2 v

end DualAction

section DualActionThms

variable {K G A V : Type*} [CommRing K] [AddCommGroup G] [DecidableEq G]
  [AddCommGroup A] [Module K A] [AddCommGroup V] [Module K V]
  {𝒜 : G → Submodule K A} [_root_.DirectSum.Decomposition 𝒜]
  {𝒱 : G → Submodule K V} [_root_.DirectSum.Decomposition (dualGrading (K := K) 𝒱)]

/-- The dual color action of a graded action is graded with respect to `dualGrading 𝒱`. -/
theorem IsGradedAction.dualAction (ε : SkewBicharacter G K) {φ : A →ₗ[K] Module.End K V}
    (hφ : IsGradedAction 𝒜 𝒱 φ) :
    IsGradedAction 𝒜 (dualGrading (K := K) 𝒱) (dualAction 𝒜 𝒱 ε φ) := by
  rw [isGradedAction_iff]
  intro a c x α hx hα b hb v hv
  rw [dualAction_of_mem 𝒜 𝒱 ε φ hx hα]
  have hne : a + b ≠ -c := fun heq ↦ hb <| by
    have h0 : a + b + c = 0 := add_eq_zero_iff_eq_neg.mpr heq
    have hba : b + (a + c) = 0 := by rw [← h0]; abel
    exact eq_neg_of_add_eq_zero_left hba
  rw [hα (a + b) hne _ (hφ.map_mem hx hv), mul_zero, neg_zero]

/-- If `(V, μ)` is a representation of an `ε`-commutative associative algebra `(A, mul, ε)`, then
`(V^*, -μ^*)` is a representation of `(A, mul, ε)`. -/
theorem IsEpsCommAssocRepr.neg_dualAction {ε : SkewBicharacter G K} {mul : A →ₗ[K] A →ₗ[K] A}
    {μ : A →ₗ[K] Module.End K V}
    (hV : IsEpsCommAssocRepr 𝒜 𝒱 ε mul μ) (hA : IsEpsCommAssocAlgebra 𝒜 ε mul) :
    IsEpsCommAssocRepr 𝒜 (dualGrading (K := K) 𝒱) ε mul (-dualAction 𝒜 𝒱 ε μ) where
  graded := (hV.graded.dualAction ε).neg
  map_mul x y := by
    refine LinearMap.ext fun α ↦ LinearMap.ext fun v ↦ ?_
    induction x using _root_.DirectSum.Decomposition.inductionOn 𝒜 with
    | zero => simp
    | add x₁ x₂ hx₁ hx₂ =>
      simp only [map_add, LinearMap.add_apply, LinearMap.comp_apply, hx₁, hx₂]
    | @homogeneous a xh =>
      induction y using _root_.DirectSum.Decomposition.inductionOn 𝒜 with
      | zero => simp
      | add y₁ y₂ hy₁ hy₂ =>
        simp only [map_add, LinearMap.add_apply, LinearMap.comp_apply, hy₁, hy₂]
      | @homogeneous b yh =>
        induction α using _root_.DirectSum.Decomposition.inductionOn (dualGrading (K := K) 𝒱) with
        | zero => simp
        | add α₁ α₂ hα₁ hα₂ =>
          simp only [map_add, LinearMap.add_apply, LinearMap.comp_apply, hα₁, hα₂]
        | @homogeneous c αh =>
          have hxy := hA.graded.map_mem xh.2 yh.2
          have hyα : dualAction 𝒜 𝒱 ε μ (yh : A) (αh : Module.Dual K V) ∈
              dualGrading (K := K) 𝒱 (b + c) :=
            (hV.graded.dualAction ε).map_mem yh.2 αh.2
          have hl : ((-dualAction 𝒜 𝒱 ε μ) (mul (xh : A) (yh : A))) (αh : Module.Dual K V) v =
              -(dualAction 𝒜 𝒱 ε μ (mul (xh : A) (yh : A)) (αh : Module.Dual K V) v) := rfl
          have hr : (((-dualAction 𝒜 𝒱 ε μ) (xh : A)) ∘ₗ
              ((-dualAction 𝒜 𝒱 ε μ) (yh : A))) (αh : Module.Dual K V) v =
              dualAction 𝒜 𝒱 ε μ (xh : A)
                (dualAction 𝒜 𝒱 ε μ (yh : A) (αh : Module.Dual K V)) v := by
            rw [LinearMap.comp_apply, LinearMap.neg_apply,
              show ((-dualAction 𝒜 𝒱 ε μ) (yh : A)) (αh : Module.Dual K V) =
                -(dualAction 𝒜 𝒱 ε μ (yh : A) (αh : Module.Dual K V)) from rfl,
              LinearMap.neg_apply, map_neg, LinearMap.neg_apply, LinearMap.neg_apply, neg_neg]
          rw [hl, hr, dualAction_of_mem 𝒜 𝒱 ε μ hxy αh.2,
            dualAction_of_mem 𝒜 𝒱 ε μ xh.2 hyα,
            dualAction_of_mem 𝒜 𝒱 ε μ yh.2 αh.2, mul_neg, neg_neg, neg_neg]
          have hcomm : mul (xh : A) (yh : A) = (ε a b : K) • mul (yh : A) (xh : A) :=
            hA.eps_comm xh.2 yh.2
          have hyx : μ (mul (xh : A) (yh : A)) v = (ε a b : K) • μ (yh : A) (μ (xh : A) v) := by
            rw [hcomm, map_smul, hV.map_mul]; rfl
          rw [hyx, map_smul, smul_eq_mul]
          simp only [ε.val_map_add_left, ε.val_map_add_right]
          ring

/-- If `(V, ρ)` is a representation of a Lie color algebra `(A, bracket, ε)`, then `(V^*, ρ^*)`
is a representation of `(A, bracket, ε)`. -/
theorem IsLieColorRepr.dualAction {ε : SkewBicharacter G K} {bracket : A →ₗ[K] A →ₗ[K] A}
    {ρ : A →ₗ[K] Module.End K V}
    (hV : IsLieColorRepr 𝒜 𝒱 ε bracket ρ) (hA : IsLieColorAlgebra 𝒜 ε bracket) :
    IsLieColorRepr 𝒜 (dualGrading (K := K) 𝒱) ε bracket (dualAction 𝒜 𝒱 ε ρ) where
  graded := hV.graded.dualAction ε
  map_bracket {a b x y} hx hy := LinearMap.ext fun α ↦ LinearMap.ext fun v ↦ by
    induction α using _root_.DirectSum.Decomposition.inductionOn (dualGrading (K := K) 𝒱) with
    | zero => simp
    | add α₁ α₂ hα₁ hα₂ =>
      simp only [map_add, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply,
        LinearMap.comp_apply, hα₁, hα₂]
    | @homogeneous c αh =>
      have hxy := hA.graded.map_mem hx hy
      have hyα := (hV.graded.dualAction ε).map_mem hy αh.2
      have hxα := (hV.graded.dualAction ε).map_mem hx αh.2
      simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.comp_apply,
        dualAction_of_mem 𝒜 𝒱 ε ρ hxy αh.2,
        dualAction_of_mem 𝒜 𝒱 ε ρ hx hyα,
        dualAction_of_mem 𝒜 𝒱 ε ρ hy hxα,
        dualAction_of_mem 𝒜 𝒱 ε ρ hy αh.2,
        dualAction_of_mem 𝒜 𝒱 ε ρ hx αh.2]
      have hbr : ρ (bracket x y) = ρ x ∘ₗ ρ y - (ε a b : K) • (ρ y ∘ₗ ρ x) :=
        hV.map_bracket hx hy
      rw [hbr, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.comp_apply,
        LinearMap.comp_apply, smul_eq_mul, map_sub, map_smul, smul_eq_mul]
      simp only [ε.val_map_add_left, ε.val_map_add_right]
      have hsw : (ε a b : K) * (ε b a : K) = 1 := ε.val_mul_swap a b
      calc -(((ε a c : K) * (ε b c : K)) *
            ((αh : Module.Dual K V) (ρ x (ρ y v)) -
              (ε a b : K) * (αh : Module.Dual K V) (ρ y (ρ x v))))
          = -((ε a c : K) * (ε b c : K) * (αh : Module.Dual K V) (ρ x (ρ y v))) +
              ((ε a b : K) * (ε a c : K) * (ε b c : K)) *
                (αh : Module.Dual K V) (ρ y (ρ x v)) := by
            ring
        _ = ((ε a b : K) * (ε a c : K)) * ((ε b c : K) * (αh : Module.Dual K V) (ρ y (ρ x v))) -
              (ε a b : K) * (((ε b a : K) * (ε b c : K)) *
                ((ε a c : K) * (αh : Module.Dual K V) (ρ x (ρ y v)))) := by
            have h1 : (ε a b : K) * ((ε b a : K) * (ε b c : K) *
                ((ε a c : K) * (αh : Module.Dual K V) (ρ x (ρ y v)))) =
                ((ε a b : K) * (ε b a : K)) *
                  ((ε a c : K) * (ε b c : K) * (αh : Module.Dual K V) (ρ x (ρ y v))) := by ring
            rw [h1, hsw, one_mul]; ring
        _ = -(((ε a b : K) * (ε a c : K)) * -((ε b c : K) *
              (αh : Module.Dual K V) (ρ y (ρ x v)))) -
              (ε a b : K) * -(((ε b a : K) * (ε b c : K)) *
                -((ε a c : K) * (αh : Module.Dual K V) (ρ x (ρ y v)))) := by
            ring

end DualActionThms

/-! ### 4. Separation Witnesses -/

section WitnessesRing

variable (K : Type*) [CommRing K]

/-- Commutative `ZMod 2`-graded Koszul product `(x₁, x₂) * (y₁, y₂) = (x₁ * y₁, 0)` on
`K × K`, used as a nontrivial associative algebra witness for dual color representations. -/
def koszulDualWitnessMul : (K × K) →ₗ[K] (K × K) →ₗ[K] (K × K) :=
  LinearMap.mk₂ K (fun x y ↦ (x.1 * y.1, 0))
    (fun _ _ _ ↦ Prod.ext (add_mul _ _ _) (by simp))
    (fun _ _ _ ↦ Prod.ext (smul_mul_assoc _ _ _) (by simp))
    (fun _ _ _ ↦ Prod.ext (mul_add _ _ _) (by simp))
    (fun _ _ _ ↦ Prod.ext (mul_smul_comm _ _ _) (by simp))

@[simp, grind =]
theorem koszulDualWitnessMul_apply (x y : K × K) :
    koszulDualWitnessMul K x y = (x.1 * y.1, 0) := by
  unfold koszulDualWitnessMul; rfl

private theorem isEpsCommAssocAlgebra_koszulDualWitnessMul :
    IsEpsCommAssocAlgebra (Superalgebra.prodGrading K K K) (SkewBicharacter.koszul K)
      (koszulDualWitnessMul K) := by
  refine ⟨isGradedBilinearMap_iff.mpr fun a b x y hx hy ↦ ?_,
    fun x y z ↦ ?_, fun {a b x y} hx hy ↦ ?_⟩
  · rcases Superalgebra.eq_zero_or_eq_one a with rfl | rfl <;>
      rcases Superalgebra.eq_zero_or_eq_one b with rfl | rfl
    · simp [Superalgebra.mem_prodGrading_zero_iff]
    · have hy1 : y.1 = 0 := (Superalgebra.mem_prodGrading_one_iff K K K).mp hy
      simp [hy1]
    · have hx1 : x.1 = 0 := (Superalgebra.mem_prodGrading_one_iff K K K).mp hx
      simp [hx1]
    · have hx1 : x.1 = 0 := (Superalgebra.mem_prodGrading_one_iff K K K).mp hx
      simp only [koszulDualWitnessMul_apply, hx1, zero_mul]
      exact zero_mem _
  · ext <;> simp [mul_assoc]
  · rcases Superalgebra.eq_zero_or_eq_one a with rfl | rfl <;>
      rcases Superalgebra.eq_zero_or_eq_one b with rfl | rfl
    · simp [mul_comm]
    · have hy1 : y.1 = 0 := (Superalgebra.mem_prodGrading_one_iff K K K).mp hy
      simp [hy1]
    · have hx1 : x.1 = 0 := (Superalgebra.mem_prodGrading_one_iff K K K).mp hx
      simp [hx1]
    · have hx1 : x.1 = 0 := (Superalgebra.mem_prodGrading_one_iff K K K).mp hx
      simp [hx1]

end WitnessesRing

section WitnessesField

variable (K : Type*) [Field K]

/-- Over any field `K`, `(V^*, -μ^*)` is a representation of `(K × K, koszulDualWitnessMul K)`
for its regular representation. -/
theorem isEpsCommAssocRepr_neg_dualAction_koszulWitness :
    IsEpsCommAssocRepr (Superalgebra.prodGrading K K K)
      (dualGrading (K := K) (Superalgebra.prodGrading K K K))
      (SkewBicharacter.koszul K) (koszulDualWitnessMul K)
      (-dualAction (Superalgebra.prodGrading K K K) (Superalgebra.prodGrading K K K)
        (SkewBicharacter.koszul K) (koszulDualWitnessMul K)) := by
  have hA := isEpsCommAssocAlgebra_koszulDualWitnessMul K
  exact hA.isEpsCommAssocRepr_leftMul.neg_dualAction hA

/-- Over any field `K` with `2 ≠ 0`, untwisted `μ^*` (without the minus sign) fails to be a
representation of `(K × K, koszulDualWitnessMul K)`. -/
theorem not_isEpsCommAssocRepr_dualAction_koszulWitness [NeZero (2 : K)] :
    ¬ IsEpsCommAssocRepr (Superalgebra.prodGrading K K K)
      (dualGrading (K := K) (Superalgebra.prodGrading K K K))
      (SkewBicharacter.koszul K) (koszulDualWitnessMul K)
      (dualAction (Superalgebra.prodGrading K K K) (Superalgebra.prodGrading K K K)
        (SkewBicharacter.koszul K) (koszulDualWitnessMul K)) := by
  intro h
  let 𝒜 := Superalgebra.prodGrading K K K
  let α : Module.Dual K (K × K) := LinearMap.fst K K K
  have hα : α ∈ dualGrading (K := K) 𝒜 0 := fun b hb v hv ↦ by
    have hb1 : b = 1 := by
      rcases Superalgebra.eq_zero_or_eq_one b with rfl | rfl
      · exact absurd rfl hb
      · rfl
    subst hb1
    exact (Superalgebra.mem_prodGrading_one_iff K K K).mp hv
  have hx0 : ((1 : K), (0 : K)) ∈ 𝒜 0 := (Superalgebra.mem_prodGrading_zero_iff K K K).mpr rfl
  have hm := LinearMap.congr_fun
    (LinearMap.congr_fun (h.map_mul ((1 : K), (0 : K)) ((1 : K), (0 : K))) α) ((1 : K), (0 : K))
  have hmul :
      koszulDualWitnessMul K ((1 : K), (0 : K)) ((1 : K), (0 : K)) = ((1 : K), (0 : K)) := by
    ext <;> simp
  rw [hmul] at hm
  have hact1 : dualAction 𝒜 𝒜 (SkewBicharacter.koszul K)
      (koszulDualWitnessMul K) ((1 : K), (0 : K)) α ∈
      dualGrading (K := K) 𝒜 (0 + 0) :=
    ((isEpsCommAssocAlgebra_koszulDualWitnessMul K).isEpsCommAssocRepr_leftMul.graded.dualAction
      (SkewBicharacter.koszul K)).map_mem hx0 hα
  rw [LinearMap.comp_apply,
    dualAction_of_mem 𝒜 𝒜 (SkewBicharacter.koszul K) _ hx0 hα,
    dualAction_of_mem 𝒜 𝒜 (SkewBicharacter.koszul K) _ hx0 hact1,
    dualAction_of_mem 𝒜 𝒜 (SkewBicharacter.koszul K) _ hx0 hα] at hm
  simp only [SkewBicharacter.val_koszul, Superalgebra.koszulSign_zero_left, Units.val_one,
    Int.cast_one, one_mul, koszulDualWitnessMul_apply, mul_one,
    LinearMap.fst_apply, α] at hm
  rw [neg_neg] at hm
  have h2 : (2 : K) = 0 := by
    calc (2 : K) = 1 + 1 := one_add_one_eq_two.symm
      _ = 1 + (-1) := by conv_lhs => rhs; rw [← hm]
      _ = 0 := add_neg_cancel 1
  exact NeZero.ne (2 : K) h2

end WitnessesField

end PaperLib.LieColor
