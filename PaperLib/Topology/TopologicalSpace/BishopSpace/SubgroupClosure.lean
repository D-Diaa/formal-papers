module

public import PaperLib.Topology.TopologicalSpace.BishopSpace.TopologicalGroup
public import Mathlib.Data.Finite.Perm

import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Topology.Algebra.Order.Archimedean

/-!
# Subgroup Closure, Normalizers, Centralizers, Open/Closed Subgroups, and Sharpness Witnesses

This module establishes the subgroup structure and separation-dependent invariants of Bishop
topological groups, open/closed/clopen subgroup characterizations, and non-vacuity and
hypothesis-sharpness witnesses, following Bishop (1967) and Bridges and Petrakis.

In any Bishop topological group `(G, F)`, the group commutator map `(x, y) ↦ x * y * x⁻¹ * y⁻¹`,
inner automorphisms `conjBy x : y ↦ x * y * x⁻¹`, and conjugation orbit maps
`conjAt x : y ↦ y * x * y⁻¹` are Bishop morphisms (with subspace restrictions to invariant subsets).
For every subgroup `H : Subgroup G`, its positive closure `F.closure H` forms a subgroup
`Subgroup.bishopClosure H F`, which inherits normality from `H` unconditionally and inherits
commutativity from `H` whenever `F` is separating. Furthermore, conjugation transporters and
normalizers of `F`-closed subgroups are `F`-closed, centralizers of arbitrary subsets are `F`-closed
when `F` is separating, and kernels of Bishop group homomorphisms into separating targets are
`F`-closed normal subgroups.

We then prove local-to-global characterizations of `F`-closed and `F`-open subgroups, deduce that
complements `Cᶜ` that are subgroups with nonempty affirmative `F`-complement satisfy
`Cᶜ = F.fCompl C` and are clopen, and construct two concrete witnesses:
1. the non-abelian separating non-discrete product group `S₃ × Multiplicative ℝ` with Bishop
   topology `top S₃ × bicReal.toMultiplicative`, containing the non-open, non-closed normal
   commutative subgroup `{1} × ℚ` whose Bishop closure `{1} × ℝ` is a proper closed normal
   commutative subgroup coinciding with the centralizer `Z(S₃ × {1})`;
2. the non-abelian group `S₃` equipped with `const S₃`, where the commutative cyclic subgroup
   `⟨(0 1)⟩` has non-abelian closure `S₃`, witnessing sharpness of `F.IsSeparating` for
   commutativity preservation under subgroup closure.

## Main declarations

- `PaperLib.BishopTopology.commutatorMap`, `PaperLib.BishopTopology.commutatorLeft`,
  `PaperLib.BishopTopology.isMor_commutatorMap`, `PaperLib.BishopTopology.isMor_commutatorLeft`,
  `PaperLib.BishopTopology.conjBy`, `PaperLib.BishopTopology.conjAt`,
  `PaperLib.BishopTopology.isMor_conjBy`, `PaperLib.BishopTopology.isMor_conjAt`,
  `PaperLib.BishopTopology.isMor_subspace_conjBy`, `PaperLib.BishopTopology.isMor_subspace_conjAt`
- `PaperLib.Subgroup.bishopClosure`, `PaperLib.Subgroup.bishopClosure_mul_comm`,
  `PaperLib.Subgroup.bishopClosure_normal`, `PaperLib.AddSubgroup.bishopClosure`,
  `PaperLib.AddSubgroup.bishopClosure_add_comm`, `PaperLib.AddSubgroup.bishopClosure_normal`
- `PaperLib.BishopTopology.conjTransporter`, `PaperLib.BishopTopology.IsClosed.conjTransporter`,
  `PaperLib.BishopTopology.isClosed_normalizer`, `PaperLib.BishopTopology.isClosed_centralizer`,
  `PaperLib.BishopTopology.isClosed_subgroupCentralizer`, `PaperLib.BishopGroupHom.isClosed_ker`,
  `PaperLib.BishopAddGroupHom.isClosed_ker`
- `PaperLib.BishopTopology.subgroup_isClosed_iff_exists_open_inter_closed`,
  `PaperLib.BishopTopology.subgroup_isOpen_iff_exists_open_nonempty_subset`,
  `PaperLib.BishopTopology.compl_eq_fCompl_and_clopen_of_compl_subgroup`,
  `PaperLib.BishopTopology.subgroup_isClopen_of_open_nonempty_subset`
- `PaperLib.BishopTopology.Sym3RealGroup`, `PaperLib.BishopTopology.sym3RealTopology`,
  `PaperLib.BishopTopology.sym3RatSubgroup`,
  `PaperLib.BishopTopology.coe_bishopClosure_sym3RatSubgroup`,
  `PaperLib.BishopTopology.not_isOpen_sym3RatSubgroup`,
  `PaperLib.BishopTopology.not_isClosed_sym3RatSubgroup`,
  `PaperLib.BishopTopology.centralizer_sym3FirstFactor_eq`,
  `PaperLib.BishopTopology.exists_mul_ne_in_const_closure_zpowers_swap_perm_fin3`
-/

public section

open Function Set
open scoped Pointwise

universe u v

namespace PaperLib

/-! ### Commutators, conjugations, and subspace restrictions -/

namespace BishopTopology

section CommutatorAndConj
variable {G : Type u} [Group G]

/-- Uncurried group commutator map `p ↦ p.1 * p.2 * p.1⁻¹ * p.2⁻¹` on `G × G`. -/
@[expose]
def commutatorMap (p : G × G) : G := p.1 * p.2 * p.1⁻¹ * p.2⁻¹

theorem commutatorMap_def (p : G × G) : commutatorMap p = p.1 * p.2 * p.1⁻¹ * p.2⁻¹ := rfl

@[simp, grind =] theorem commutatorMap_apply (p : G × G) :
    commutatorMap p = p.1 * p.2 * p.1⁻¹ * p.2⁻¹ := rfl

/-- Curried group commutator `commutatorLeft x y = x * y * x⁻¹ * y⁻¹`. -/
@[expose]
def commutatorLeft (x y : G) : G := commutatorMap (x, y)

theorem commutatorLeft_def (x y : G) : commutatorLeft x y = commutatorMap (x, y) := rfl

@[simp, grind =] theorem commutatorLeft_apply (x y : G) :
    commutatorLeft x y = x * y * x⁻¹ * y⁻¹ := rfl

/-- `commutatorLeft x y = 1` if and only if `x` and `y` commute (`x * y = y * x`). -/
theorem commutatorLeft_eq_one_iff {x y : G} : commutatorLeft x y = 1 ↔ x * y = y * x := by
  rw [commutatorLeft_apply, mul_inv_eq_iff_eq_mul, one_mul, mul_inv_eq_iff_eq_mul]

/-- Inversion swaps the arguments of `commutatorLeft`:
`(commutatorLeft y x)⁻¹ = commutatorLeft x y`. -/
theorem commutatorLeft_inv (x y : G) : (commutatorLeft y x)⁻¹ = commutatorLeft x y := by
  simp only [commutatorLeft_apply, mul_inv_rev, inv_inv, mul_assoc]

/-- Symmetry of vanishing commutator: `commutatorLeft x y = 1 ↔ commutatorLeft y x = 1`. -/
theorem commutatorLeft_eq_one_comm {x y : G} :
    commutatorLeft x y = 1 ↔ commutatorLeft y x = 1 := by
  rw [commutatorLeft_eq_one_iff, commutatorLeft_eq_one_iff, eq_comm]

/-- Inner conjugation map `conjBy x y = x * y * x⁻¹` by a fixed element `x : G`. -/
@[expose]
def conjBy (x y : G) : G := x * y * x⁻¹

theorem conjBy_def (x y : G) : conjBy x y = x * y * x⁻¹ := rfl

@[simp, grind =] theorem conjBy_apply (x y : G) : conjBy x y = x * y * x⁻¹ := rfl

/-- Conjugation orbit map `conjAt x y = y * x * y⁻¹` at a fixed basepoint `x : G`. -/
@[expose]
def conjAt (x y : G) : G := y * x * y⁻¹

theorem conjAt_def (x y : G) : conjAt x y = y * x * y⁻¹ := rfl

@[simp, grind =] theorem conjAt_apply (x y : G) : conjAt x y = y * x * y⁻¹ := rfl

/-- `conjBy` and `conjAt` are transposes of each other: `conjBy x y = conjAt y x`. -/
theorem conjBy_eq_conjAt (x y : G) : conjBy x y = conjAt y x := rfl

/-- In a Bishop topological group, `commutatorMap` is a Bishop morphism `(F.prod F) → F`. -/
theorem isMor_commutatorMap (F : BishopTopology G) [IsBishopGroup F] :
    (F.prod F).IsMor F commutatorMap := by
  have h12 : (F.prod F).IsMor F (fun p : G × G ↦ p.1 * p.2) := F.isMor_mul
  have hinv1 : (F.prod F).IsMor F (fun p : G × G ↦ p.1⁻¹) := F.isMor_inv.comp (isMor_fst F F)
  have hinv2 : (F.prod F).IsMor F (fun p : G × G ↦ p.2⁻¹) := F.isMor_inv.comp (isMor_snd F F)
  have h12i : (F.prod F).IsMor F (fun p : G × G ↦ p.1 * p.2 * p.1⁻¹) :=
    F.isMor_mul.comp (isMor_prodMk_iff.mpr ⟨h12, hinv1⟩)
  exact F.isMor_mul.comp (isMor_prodMk_iff.mpr ⟨h12i, hinv2⟩)

/-- For every `x : G`, `y ↦ commutatorLeft x y` is a Bishop morphism `F → F`. -/
theorem isMor_commutatorLeft (F : BishopTopology G) [IsBishopGroup F] (x : G) :
    F.IsMor F (commutatorLeft x) :=
  F.isMor_commutatorMap.sliceRight x

/-- For every `y : G`, `x ↦ commutatorLeft x y` is a Bishop morphism `F → F`. -/
theorem isMor_commutatorRight (F : BishopTopology G) [IsBishopGroup F] (y : G) :
    F.IsMor F (fun x ↦ commutatorLeft x y) :=
  F.isMor_commutatorMap.sliceLeft y

/-- Inner conjugation `conjBy x` (`y ↦ x * y * x⁻¹`) is a Bishop morphism `F → F`. -/
theorem isMor_conjBy (F : BishopTopology G) [IsBishopGroup F] (x : G) :
    F.IsMor F (conjBy x) :=
  (F.isMor_mulRight x⁻¹).comp (F.isMor_mulLeft x)

/-- The conjugation orbit map `conjAt x` (`y ↦ y * x * y⁻¹`) is a Bishop morphism `F → F`. -/
theorem isMor_conjAt (F : BishopTopology G) [IsBishopGroup F] (x : G) :
    F.IsMor F (conjAt x) :=
  F.isMor_mul.comp (isMor_prodMk_iff.mpr ⟨F.isMor_mulRight x, F.isMor_inv⟩)

/-- If `H ⊆ G` is invariant under `conjBy x`, the restriction of `conjBy x` to `H` is a Bishop
endomorphism of `F.subspace H`. -/
theorem isMor_subspace_conjBy (F : BishopTopology G) [IsBishopGroup F] {H : Set G} {x : G}
    (hx : ∀ v ∈ H, conjBy x v ∈ H) :
    (F.subspace H).IsMor (F.subspace H) (fun v : H ↦ ⟨conjBy x v.1, hx v.1 v.2⟩) :=
  isMor_subspace_iff.mpr ((F.isMor_conjBy x).comp (F.isMor_subspace_val H))

/-- For any normal subgroup `H : Subgroup G` and `x : G`, `conjBy x` restricts to a Bishop
endomorphism of `F.subspace H`. -/
theorem isMor_subspace_conjBy_of_normal (F : BishopTopology G) [IsBishopGroup F] (H : Subgroup G)
    [H.Normal] (x : G) :
    (F.subspace (H : Set G)).IsMor (F.subspace (H : Set G))
      (fun v : (H : Set G) ↦ ⟨conjBy x v.1, ‹H.Normal›.conj_mem v.1 v.2 x⟩) :=
  F.isMor_subspace_conjBy fun v hv ↦ ‹H.Normal›.conj_mem v hv x

/-- If `H ⊆ G` is invariant under `conjAt x`, the restriction of `conjAt x` to `H` is a Bishop
endomorphism of `F.subspace H`. -/
theorem isMor_subspace_conjAt (F : BishopTopology G) [IsBishopGroup F] {H : Set G} {x : G}
    (hx : ∀ v ∈ H, conjAt x v ∈ H) :
    (F.subspace H).IsMor (F.subspace H) (fun v : H ↦ ⟨conjAt x v.1, hx v.1 v.2⟩) :=
  isMor_subspace_iff.mpr ((F.isMor_conjAt x).comp (F.isMor_subspace_val H))

end CommutatorAndConj

end BishopTopology

/-! ### Closure of multiplicative and additive subgroups -/

namespace Subgroup
variable {G : Type u} [Group G]

/-- The positive `F`-closure `F.closure H` of a subgroup `H : Subgroup G` in a Bishop topological
group `(G, F)` as a subgroup of `G`. -/
@[expose]
def bishopClosure (H : _root_.Subgroup G) (F : BishopTopology G) [IsBishopGroup F] :
    _root_.Subgroup G where
  carrier := F.closure (H : Set G)
  one_mem' := F.subset_closure (H : Set G) H.one_mem
  mul_mem' {x y} hx hy := by
    refine BishopTopology.mem_closure_iff.mpr fun f hf hfxy ↦ ?_
    have hcomp : (fun p : G × G ↦ f (p.1 * p.2)) ∈ F.prod F :=
      BishopTopology.isMor_iff.mp F.isMor_mul f hf
    have hg : (fun u : G ↦ f (u * y)) ∈ F := BishopTopology.sliceLeft_mem hcomp y
    obtain ⟨u, huH, hfuy⟩ := BishopTopology.mem_closure_iff.mp hx _ hg hfxy
    have hh : (fun v : G ↦ f (u * v)) ∈ F := F.mulLeft_comp_mem hf u
    obtain ⟨v, hvH, hfuv⟩ := BishopTopology.mem_closure_iff.mp hy _ hh hfuy
    exact ⟨u * v, H.mul_mem huH hvH, hfuv⟩
  inv_mem' {x} hx := by
    have hinv : (H : Set G)⁻¹ = (H : Set G) := by ext g; simp
    have hx' : x⁻¹ ∈ (F.closure (H : Set G))⁻¹ := by simpa only [Set.mem_inv, inv_inv] using hx
    rwa [← F.closure_inv (H : Set G), hinv] at hx'

theorem bishopClosure_def (H : _root_.Subgroup G) (F : BishopTopology G) [IsBishopGroup F] :
    (bishopClosure H F : Set G) = F.closure (H : Set G) := rfl

@[simp] theorem coe_bishopClosure (H : _root_.Subgroup G) (F : BishopTopology G)
    [IsBishopGroup F] :
    ((bishopClosure H F : _root_.Subgroup G) : Set G) = F.closure (H : Set G) := rfl

@[simp, grind =] theorem mem_bishopClosure_iff {H : _root_.Subgroup G} {F : BishopTopology G}
    [IsBishopGroup F] {x : G} : x ∈ bishopClosure H F ↔ x ∈ F.closure (H : Set G) := Iff.rfl

/-- Every subgroup `H` is contained in its Bishop closure `bishopClosure H F`. -/
theorem le_bishopClosure (H : _root_.Subgroup G) (F : BishopTopology G) [IsBishopGroup F] :
    H ≤ bishopClosure H F := F.subset_closure (H : Set G)

/-- The Bishop closure `bishopClosure H F` of any subgroup `H` is `F`-closed in `G`. -/
theorem isClosed_bishopClosure (H : _root_.Subgroup G) (F : BishopTopology G) [IsBishopGroup F] :
    F.IsClosed (bishopClosure H F : Set G) := F.isClosed_closure (H : Set G)

/-- In a separating Bishop topological group `(G, F)`, the Bishop closure `bishopClosure H F` of a
commutative subgroup `H` is commutative. -/
theorem bishopClosure_mul_comm {H : _root_.Subgroup G} {F : BishopTopology G} [IsBishopGroup F]
    (hsep : F.IsSeparating) (hcomm : ∀ x ∈ H, ∀ y ∈ H, x * y = y * x) :
    ∀ x ∈ bishopClosure H F, ∀ y ∈ bishopClosure H F, x * y = y * x := by
  intro x hx y hy
  rw [← BishopTopology.commutatorLeft_eq_one_iff]
  refine BishopTopology.isSeparating_iff_apart_tight.mp hsep
    (BishopTopology.commutatorLeft x y) 1 fun hap ↦ ?_
  obtain ⟨f, hf, _, hfxy, hf1⟩ := BishopTopology.apart_iff_exists_unit_sep.mp hap
  have hslice₁ : (fun u : G ↦ f (BishopTopology.commutatorLeft u y)) ∈ F :=
    BishopTopology.isMor_iff.mp (F.isMor_commutatorRight y) f hf
  obtain ⟨u, huH, hfuy⟩ := BishopTopology.mem_closure_iff.mp
    (mem_bishopClosure_iff.mp hx) _ hslice₁ (by linarith)
  have hslice₂ : (fun v : G ↦ f (BishopTopology.commutatorLeft u v)) ∈ F :=
    BishopTopology.isMor_iff.mp (F.isMor_commutatorLeft u) f hf
  obtain ⟨v, hvH, hfuv⟩ := BishopTopology.mem_closure_iff.mp
    (mem_bishopClosure_iff.mp hy) _ hslice₂ hfuy
  rw [BishopTopology.commutatorLeft_eq_one_iff.mpr (hcomm u huH v hvH), hf1] at hfuv
  exact lt_irrefl 0 hfuv

/-- If `H` is a normal subgroup of `G`, then `bishopClosure H F` is normal in `G`. -/
theorem bishopClosure_normal (H : _root_.Subgroup G) (F : BishopTopology G) [IsBishopGroup F]
    [H.Normal] : (bishopClosure H F).Normal := by
  refine ⟨fun n hn g ↦ mem_bishopClosure_iff.mpr ?_⟩
  have himg : BishopTopology.conjBy g n ∈ F.closure (BishopTopology.conjBy g '' (H : Set G)) :=
    (F.isMor_conjBy g).image_closure_subset (H : Set G) ⟨n, mem_bishopClosure_iff.mp hn, rfl⟩
  have hsub : BishopTopology.conjBy g '' (H : Set G) ⊆ (H : Set G) := by
    rintro _ ⟨h, hh, rfl⟩; exact ‹H.Normal›.conj_mem h hh g
  exact F.closure_mono hsub himg

attribute [instance] bishopClosure_normal

end Subgroup

namespace AddSubgroup
variable {X : Type u} [AddGroup X]

/-- The positive `F`-closure `F.closure H` of an additive subgroup `H : AddSubgroup X` in an
additive Bishop topological group `(X, F)` as an additive subgroup of `X`. -/
@[expose]
def bishopClosure (H : _root_.AddSubgroup X) (F : BishopTopology X) [IsAddBishopGroup F] :
    _root_.AddSubgroup X where
  carrier := F.closure (H : Set X)
  zero_mem' := F.subset_closure (H : Set X) H.zero_mem
  add_mem' {x y} hx hy := by
    have hpre : Multiplicative.ofAdd ⁻¹' (H.toSubgroup : Set (Multiplicative X)) = (H : Set X) :=
      rfl
    have hxm :
        Multiplicative.ofAdd x ∈ Subgroup.bishopClosure H.toSubgroup F.toMultiplicative := by
      simp only [Subgroup.mem_bishopClosure_iff, BishopTopology.toMultiplicative_closure, hpre,
        mem_preimage, toAdd_ofAdd]
      exact hx
    have hym :
        Multiplicative.ofAdd y ∈ Subgroup.bishopClosure H.toSubgroup F.toMultiplicative := by
      simp only [Subgroup.mem_bishopClosure_iff, BishopTopology.toMultiplicative_closure, hpre,
        mem_preimage, toAdd_ofAdd]
      exact hy
    have hmul := (Subgroup.bishopClosure H.toSubgroup F.toMultiplicative).mul_mem hxm hym
    simpa only [← ofAdd_add, Subgroup.mem_bishopClosure_iff,
      BishopTopology.toMultiplicative_closure, hpre, mem_preimage, toAdd_ofAdd] using hmul
  neg_mem' {x} hx := by
    have hneg : -(H : Set X) = (H : Set X) := by ext a; simp
    have hx' : -x ∈ -F.closure (H : Set X) := by simpa only [Set.mem_neg, neg_neg] using hx
    rwa [← F.closure_neg (H : Set X), hneg] at hx'

theorem bishopClosure_def (H : _root_.AddSubgroup X) (F : BishopTopology X) [IsAddBishopGroup F] :
    (bishopClosure H F : Set X) = F.closure (H : Set X) := rfl

@[simp] theorem coe_bishopClosure (H : _root_.AddSubgroup X) (F : BishopTopology X)
    [IsAddBishopGroup F] :
    ((bishopClosure H F : _root_.AddSubgroup X) : Set X) = F.closure (H : Set X) := rfl

@[simp, grind =] theorem mem_bishopClosure_iff {H : _root_.AddSubgroup X} {F : BishopTopology X}
    [IsAddBishopGroup F] {x : X} : x ∈ bishopClosure H F ↔ x ∈ F.closure (H : Set X) := Iff.rfl

/-- Every additive subgroup `H` is contained in its Bishop closure `bishopClosure H F`. -/
theorem le_bishopClosure (H : _root_.AddSubgroup X) (F : BishopTopology X) [IsAddBishopGroup F] :
    H ≤ bishopClosure H F := F.subset_closure (H : Set X)

/-- The Bishop closure `bishopClosure H F` of any additive subgroup `H` is `F`-closed in `X`. -/
theorem isClosed_bishopClosure (H : _root_.AddSubgroup X) (F : BishopTopology X)
    [IsAddBishopGroup F] : F.IsClosed (bishopClosure H F : Set X) :=
  F.isClosed_closure (H : Set X)

/-- In a separating additive Bishop topological group `(X, F)`, the Bishop closure
`bishopClosure H F` of a commutative additive subgroup `H` is commutative. -/
theorem bishopClosure_add_comm {H : _root_.AddSubgroup X} {F : BishopTopology X}
    [IsAddBishopGroup F] (hsep : F.IsSeparating) (hcomm : ∀ x ∈ H, ∀ y ∈ H, x + y = y + x) :
    ∀ x ∈ bishopClosure H F, ∀ y ∈ bishopClosure H F, x + y = y + x := by
  have hpre : Multiplicative.ofAdd ⁻¹' (H.toSubgroup : Set (Multiplicative X)) = (H : Set X) := rfl
  have hmcomm : ∀ x ∈ H.toSubgroup, ∀ y ∈ H.toSubgroup, x * y = y * x := fun x hx y hy ↦
    Multiplicative.ext (hcomm x.toAdd hx y.toAdd hy)
  intro x hx y hy
  have hxm : Multiplicative.ofAdd x ∈ Subgroup.bishopClosure H.toSubgroup F.toMultiplicative := by
    simpa only [Subgroup.mem_bishopClosure_iff, BishopTopology.toMultiplicative_closure, hpre,
      mem_preimage, toAdd_ofAdd] using mem_bishopClosure_iff.mp hx
  have hym : Multiplicative.ofAdd y ∈ Subgroup.bishopClosure H.toSubgroup F.toMultiplicative := by
    simpa only [Subgroup.mem_bishopClosure_iff, BishopTopology.toMultiplicative_closure, hpre,
      mem_preimage, toAdd_ofAdd] using mem_bishopClosure_iff.mp hy
  have heq := Subgroup.bishopClosure_mul_comm
    (F.toMultiplicative_isSeparating_iff.mpr hsep) hmcomm _ hxm _ hym
  simpa only [← ofAdd_add, EmbeddingLike.apply_eq_iff_eq] using heq

/-- If `H` is a normal additive subgroup of `X`, then `bishopClosure H F` is normal in `X`. -/
theorem bishopClosure_normal (H : _root_.AddSubgroup X) (F : BishopTopology X) [IsAddBishopGroup F]
    [H.Normal] : (bishopClosure H F).Normal := by
  have hpre : Multiplicative.ofAdd ⁻¹' (H.toSubgroup : Set (Multiplicative X)) = (H : Set X) := rfl
  let _ : H.toSubgroup.Normal :=
    ⟨fun n hn g ↦ by
      simpa only [Multiplicative.mem_toSubgroup, toAdd_mul, toAdd_inv, ← sub_eq_add_neg] using
        ‹H.Normal›.conj_mem n.toAdd hn g.toAdd⟩
  refine ⟨fun n hn g ↦ mem_bishopClosure_iff.mpr ?_⟩
  have hnm : Multiplicative.ofAdd n ∈ Subgroup.bishopClosure H.toSubgroup F.toMultiplicative := by
    simpa only [Subgroup.mem_bishopClosure_iff, BishopTopology.toMultiplicative_closure, hpre,
      mem_preimage, toAdd_ofAdd] using mem_bishopClosure_iff.mp hn
  have hconj := (Subgroup.bishopClosure_normal H.toSubgroup F.toMultiplicative).conj_mem _ hnm
    (Multiplicative.ofAdd g)
  simpa only [← ofAdd_add, ← ofAdd_neg, Subgroup.mem_bishopClosure_iff,
    BishopTopology.toMultiplicative_closure, hpre, mem_preimage, toAdd_ofAdd] using hconj

attribute [instance] bishopClosure_normal

end AddSubgroup

/-! ### Conjugation transporter, normalizer, centralizer, and homomorphism kernels -/

namespace BishopTopology

section TransporterNormalizerCentralizer
variable {G : Type u} [Group G]

/-- Conjugation transporter `{x : G | ∀ v ∈ H, v * x * v⁻¹ ∈ H}` of a subset `H ⊆ G`. -/
@[expose]
def conjTransporter (H : Set G) : Set G := {x : G | ∀ v ∈ H, v * x * v⁻¹ ∈ H}

theorem conjTransporter_def (H : Set G) :
    conjTransporter H = {x : G | ∀ v ∈ H, v * x * v⁻¹ ∈ H} := rfl

@[grind =] theorem mem_conjTransporter_iff {H : Set G} {x : G} :
    x ∈ conjTransporter H ↔ ∀ v ∈ H, v * x * v⁻¹ ∈ H := Iff.rfl

section ImplicitGroup
variable {F : BishopTopology G} [IsBishopGroup F]

/-- If `H ⊆ G` is `F`-closed, its conjugation transporter `conjTransporter H` is `F`-closed. -/
theorem IsClosed.conjTransporter {H : Set G} (hH : F.IsClosed H) :
    F.IsClosed (BishopTopology.conjTransporter H) := by
  have heq : BishopTopology.conjTransporter H = ⋂ v : H, conjBy v.1 ⁻¹' H := by
    ext x; simp only [mem_conjTransporter_iff, mem_iInter, mem_preimage, conjBy_apply,
      Subtype.forall]
  rw [heq]
  exact F.isClosed_iInter fun v ↦ (F.isMor_conjBy v.1).isClosed_preimage hH

/-- If `S ⊆ G` is `F`-closed, its set normalizer `Subgroup.normalizer S` is `F`-closed in `G`. -/
theorem IsClosed.setNormalizer {S : Set G} (hS : F.IsClosed S) :
    F.IsClosed (Subgroup.normalizer S : Set G) := by
  let T : Set G := ⋂ v : S, conjAt v.1 ⁻¹' S
  have hT : F.IsClosed T := F.isClosed_iInter fun v ↦ (F.isMor_conjAt v.1).isClosed_preimage hS
  have heq : (Subgroup.normalizer S : Set G) = T ∩ T⁻¹ := by
    ext x
    simp only [SetLike.mem_coe, Subgroup.mem_set_normalizer_iff, T, mem_inter_iff, mem_inv,
      mem_iInter, mem_preimage, conjAt_apply, Subtype.forall, inv_inv]
    refine ⟨fun hx ↦ ⟨fun v hv ↦ (hx v).mp hv, fun v hv ↦ ?_⟩, fun ⟨h1, h2⟩ n ↦ ⟨h1 n, fun hn ↦ ?_⟩⟩
    · have hconj : x * (x⁻¹ * v * x) * x⁻¹ = v := by simp [mul_assoc]
      exact (hx (x⁻¹ * v * x)).mpr (hconj.symm ▸ hv)
    · have hconj : x⁻¹ * (x * n * x⁻¹) * x = n := by simp [mul_assoc]
      exact hconj ▸ h2 (x * n * x⁻¹) hn
  rw [heq]
  exact hT.inter hT.inv

/-- If `H : Subgroup G` is `F`-closed in `G`, its normalizer `Subgroup.normalizer H` is `F`-closed
in `G`. -/
theorem isClosed_normalizer (H : Subgroup G) (hH : F.IsClosed (H : Set G)) :
    F.IsClosed (Subgroup.normalizer (H : Set G) : Set G) :=
  hH.setNormalizer

/-- In a separating Bishop topological group `(G, F)`, the centralizer `Set.centralizer H` of any
subset `H ⊆ G` is `F`-closed in `G`. -/
theorem isClosed_centralizer (hsep : F.IsSeparating) (H : Set G) :
    F.IsClosed (Set.centralizer H) := by
  have heq : Set.centralizer H = ⋂ v : H, commutatorLeft v.1 ⁻¹' ({1} : Set G) := by
    ext x
    simp only [Set.mem_centralizer_iff, mem_iInter, mem_preimage, mem_singleton_iff,
      commutatorLeft_eq_one_iff, Subtype.forall]
  rw [heq]
  exact F.isClosed_iInter fun v ↦
    (F.isMor_commutatorLeft v.1).isClosed_preimage (hsep.isClosed_singleton 1)

/-- In a separating Bishop topological group `(G, F)`, the subgroup centralizer
`Subgroup.centralizer H` of any subset `H ⊆ G` is `F`-closed in `G`. -/
theorem isClosed_subgroupCentralizer (hsep : F.IsSeparating) (H : Set G) :
    F.IsClosed (Subgroup.centralizer H : Set G) :=
  F.isClosed_centralizer hsep H

end ImplicitGroup
end TransporterNormalizerCentralizer

end BishopTopology

namespace BishopGroupHom

/-- If `M` is a separating Bishop topology on `K`, the kernel `φ.ker` of any
`φ : BishopGroupHom F M` is `F`-closed in `G`. -/
theorem isClosed_ker {G : Type u} {K : Type v} [Group G] [Group K]
    {F : BishopTopology G} {M : BishopTopology K} (φ : BishopGroupHom F M)
    (hsep : M.IsSeparating) : F.IsClosed (φ.ker : Set G) := by
  have heq : (φ.ker : Set G) = ⇑φ ⁻¹' ({1} : Set K) := by ext x; simp
  exact heq ▸ φ.isMor.isClosed_preimage (hsep.isClosed_singleton 1)

end BishopGroupHom

namespace BishopAddGroupHom

/-- If `M` is a separating Bishop topology on `Y`, the kernel `φ.ker` of any
`φ : BishopAddGroupHom F M` is `F`-closed in `X`. -/
theorem isClosed_ker {X : Type u} {Y : Type v} [AddGroup X] [AddGroup Y]
    {F : BishopTopology X} {M : BishopTopology Y} (φ : BishopAddGroupHom F M)
    (hsep : M.IsSeparating) : F.IsClosed (φ.ker : Set X) := by
  have heq : (φ.ker : Set X) = ⇑φ ⁻¹' ({0} : Set Y) := by ext x; simp
  exact heq ▸ φ.isMor.isClosed_preimage (hsep.isClosed_singleton 0)

end BishopAddGroupHom

/-! ### Characterizations of closed, open, and clopen subgroups -/

namespace BishopTopology

section MulSubgroupOpenClosed
variable {G : Type u} [Group G] {F : BishopTopology G} [IsBishopGroup F]

/-- Local-to-global characterization of `F`-closed subgroups: a subgroup `C : Subgroup G` is
`F`-closed if and only if there exists an `F`-open subset `O ⊆ G` such that `O ∩ C` is nonempty and
relatively closed in `O`. -/
theorem subgroup_isClosed_iff_exists_open_inter_closed (C : Subgroup G) :
    F.IsClosed (C : Set G) ↔
      ∃ O : Set G, F.IsOpen O ∧ (O ∩ C).Nonempty ∧
        ∀ z ∈ O, z ∈ F.closure (O ∩ C) → z ∈ O ∩ C := by
  refine ⟨fun hC ↦ ⟨Set.univ, F.isOpen_univ, ⟨1, mem_univ 1, C.one_mem⟩, fun z _ hz ↦ ?_⟩, ?_⟩
  · rw [univ_inter] at hz ⊢
    exact isClosed_iff.mp hC hz
  · rintro ⟨O, hO, ⟨c₀, hc₀O, hc₀C⟩, hrel⟩
    refine isClosed_iff.mpr fun x hx ↦ ?_
    obtain ⟨g, hgF, hgc₀, hgO⟩ := isOpen_iff.mp hO c₀ hc₀O
    have hg' : (fun u : G ↦ g (u * (x⁻¹ * c₀))) ∈ F := F.mulRight_comp_mem hgF (x⁻¹ * c₀)
    have hgx : 0 < (fun u : G ↦ g (u * (x⁻¹ * c₀))) x := by
      simpa only [mul_inv_cancel_left] using hgc₀
    obtain ⟨c, hcC, hgc⟩ := mem_closure_iff.mp hx _ hg' hgx
    set z₀ : G := c * (x⁻¹ * c₀)
    have hz₀O : z₀ ∈ O := hgO (mem_posSet_iff.mpr hgc)
    have hz₀Cl : z₀ ∈ Subgroup.bishopClosure C F :=
      (Subgroup.bishopClosure C F).mul_mem (Subgroup.le_bishopClosure C F hcC)
        ((Subgroup.bishopClosure C F).mul_mem ((Subgroup.bishopClosure C F).inv_mem
          (Subgroup.mem_bishopClosure_iff.mpr hx)) (Subgroup.le_bishopClosure C F hc₀C))
    have hz₀OC : z₀ ∈ F.closure (O ∩ C) := by
      refine mem_closure_iff.mpr fun f hfF hfz₀ ↦ ?_
      have hfg : f ⊓ g ∈ F := F.inf_mem hfF hgF
      have hfgz₀ : 0 < (f ⊓ g) z₀ := lt_inf_iff.mpr ⟨hfz₀, hgc⟩
      obtain ⟨w, hwC, hfgw⟩ :=
        mem_closure_iff.mp (Subgroup.mem_bishopClosure_iff.mp hz₀Cl) _ hfg hfgz₀
      obtain ⟨hfw, hgw⟩ := lt_inf_iff.mp hfgw
      exact ⟨w, ⟨hgO (mem_posSet_iff.mpr hgw), hwC⟩, hfw⟩
    have hz₀C : z₀ ∈ C := (hrel z₀ hz₀O hz₀OC).2
    have hx_eq : c₀ * z₀⁻¹ * c = x := by simp [z₀, mul_assoc]
    exact hx_eq ▸ C.mul_mem (C.mul_mem hc₀C (C.inv_mem hz₀C)) hcC

/-- A subgroup `C : Subgroup G` is `F`-open in `G` if and only if it contains a nonempty `F`-open
subset `O ⊆ G`. -/
theorem subgroup_isOpen_iff_exists_open_nonempty_subset (C : Subgroup G) :
    F.IsOpen (C : Set G) ↔ ∃ O : Set G, F.IsOpen O ∧ O.Nonempty ∧ O ⊆ C := by
  refine ⟨fun hC ↦ ⟨C, hC, ⟨1, C.one_mem⟩, Subset.rfl⟩, ?_⟩
  rintro ⟨O, hO, ⟨c₀, hc₀O⟩, hOC⟩
  obtain ⟨g, hgF, hgc₀, hgO⟩ := isOpen_iff.mp hO c₀ hc₀O
  refine isOpen_iff.mpr fun c hcC ↦ ?_
  refine ⟨fun u : G ↦ g (u * (c⁻¹ * c₀)), F.mulRight_comp_mem hgF (c⁻¹ * c₀),
    by simpa only [mul_inv_cancel_left] using hgc₀, fun u hu ↦ ?_⟩
  have huc : u * (c⁻¹ * c₀) ∈ C := hOC (hgO hu)
  have hu_eq : u * (c⁻¹ * c₀) * (c₀⁻¹ * c) = u := by simp [mul_assoc]
  exact hu_eq ▸ C.mul_mem huc (C.mul_mem (C.inv_mem (hOC hc₀O)) hcC)

/-- If `Cᶜ` is the carrier of a subgroup `H : Subgroup G` and `F.fCompl C` is nonempty, then
`Cᶜ = F.fCompl C` and `Cᶜ` is both `F`-open and `F`-closed in `G`. -/
theorem compl_eq_fCompl_and_clopen_of_compl_subgroup {C : Set G} (H : Subgroup G)
    (hHC : (H : Set G) = Cᶜ) (hne : (F.fCompl C).Nonempty) :
    Cᶜ = F.fCompl C ∧ F.IsOpen Cᶜ ∧ F.IsClosed Cᶜ := by
  have hsubH : F.fCompl C ⊆ (H : Set G) := hHC.symm ▸ F.fCompl_subset_compl C
  have hOpenH : F.IsOpen (H : Set G) :=
    (F.subgroup_isOpen_iff_exists_open_nonempty_subset H).mpr
      ⟨F.fCompl C, F.isOpen_fCompl C, hne, hsubH⟩
  have hClosedH : F.IsClosed (H : Set G) := F.isClosed_of_isOpen_subgroup H hOpenH
  have hOpenC : F.IsOpen Cᶜ := hHC ▸ hOpenH
  have hClosedC : F.IsClosed Cᶜ := hHC ▸ hClosedH
  exact ⟨Subset.antisymm (subset_fCompl_of_isOpen_subset_compl hOpenC Subset.rfl)
    (F.fCompl_subset_compl C), hOpenC, hClosedC⟩

/-- Any subgroup `C : Subgroup G` containing a nonempty `F`-open subset `O ⊆ G` is both `F`-open
and `F`-closed in `G`. -/
theorem subgroup_isClopen_of_open_nonempty_subset (C : Subgroup G) {O : Set G} (hO : F.IsOpen O)
    (hne : O.Nonempty) (hsub : O ⊆ C) : F.IsOpen (C : Set G) ∧ F.IsClosed (C : Set G) := by
  have hOpen : F.IsOpen (C : Set G) :=
    (F.subgroup_isOpen_iff_exists_open_nonempty_subset C).mpr ⟨O, hO, hne, hsub⟩
  exact ⟨hOpen, F.isClosed_of_isOpen_subgroup C hOpen⟩

end MulSubgroupOpenClosed

section AddSubgroupOpenClosed
variable {X : Type u} [AddGroup X] {F : BishopTopology X} [IsAddBishopGroup F]

/-- Local-to-global characterization of `F`-closed additive subgroups: `C : AddSubgroup X` is
`F`-closed if and only if there exists an `F`-open subset `O ⊆ X` such that `O ∩ C` is nonempty and
relatively closed in `O`. -/
theorem addSubgroup_isClosed_iff_exists_open_inter_closed (C : AddSubgroup X) :
    F.IsClosed (C : Set X) ↔
      ∃ O : Set X, F.IsOpen O ∧ (O ∩ C).Nonempty ∧
        ∀ z ∈ O, z ∈ F.closure (O ∩ C) → z ∈ O ∩ C := by
  have hpre : Multiplicative.ofAdd ⁻¹' (C.toSubgroup : Set (Multiplicative X)) = (C : Set X) := rfl
  rw [← hpre, ← toMultiplicative_isClosed_iff,
    F.toMultiplicative.subgroup_isClosed_iff_exists_open_inter_closed C.toSubgroup]
  refine ⟨?_, ?_⟩
  · rintro ⟨Om, hOm, ⟨x₀, hx₀O, hx₀C⟩, hrel⟩
    refine ⟨Multiplicative.ofAdd ⁻¹' Om, toMultiplicative_isOpen_iff.mp hOm,
      ⟨x₀.toAdd, hx₀O, hx₀C⟩, fun z hzO hzcl ↦ ?_⟩
    have hmcl : Multiplicative.ofAdd z ∈ F.toMultiplicative.closure (Om ∩ C.toSubgroup) := by
      simpa only [toMultiplicative_closure, preimage_inter, hpre, mem_preimage,
        toAdd_ofAdd] using hzcl
    exact hrel (Multiplicative.ofAdd z) hzO hmcl
  · rintro ⟨O, hO, ⟨x₀, hx₀O, hx₀C⟩, hrel⟩
    have hOpre : Multiplicative.ofAdd ⁻¹' (Multiplicative.toAdd ⁻¹' O) = O := rfl
    refine ⟨Multiplicative.toAdd ⁻¹' O, toMultiplicative_isOpen_iff.mpr hO,
      ⟨Multiplicative.ofAdd x₀, hx₀O, hx₀C⟩, fun z hzO hzcl ↦ ?_⟩
    have hacl : z.toAdd ∈ F.closure (O ∩ C) := by
      simpa only [toMultiplicative_closure, preimage_inter, hOpre, hpre, mem_preimage] using hzcl
    exact hrel z.toAdd hzO hacl

/-- An additive subgroup `C : AddSubgroup X` is `F`-open in `X` if and only if it contains a
nonempty `F`-open subset `O ⊆ X`. -/
theorem addSubgroup_isOpen_iff_exists_open_nonempty_subset (C : AddSubgroup X) :
    F.IsOpen (C : Set X) ↔ ∃ O : Set X, F.IsOpen O ∧ O.Nonempty ∧ O ⊆ C := by
  have hpre : Multiplicative.ofAdd ⁻¹' (C.toSubgroup : Set (Multiplicative X)) = (C : Set X) := rfl
  rw [← hpre, ← toMultiplicative_isOpen_iff,
    F.toMultiplicative.subgroup_isOpen_iff_exists_open_nonempty_subset C.toSubgroup]
  refine ⟨?_, ?_⟩
  · rintro ⟨Om, hOm, ⟨x₀, hx₀⟩, hsub⟩
    exact ⟨Multiplicative.ofAdd ⁻¹' Om, toMultiplicative_isOpen_iff.mp hOm, ⟨x₀.toAdd, hx₀⟩,
      fun x hx ↦ hsub hx⟩
  · rintro ⟨O, hO, ⟨x₀, hx₀⟩, hsub⟩
    exact ⟨Multiplicative.toAdd ⁻¹' O, toMultiplicative_isOpen_iff.mpr hO,
      ⟨Multiplicative.ofAdd x₀, hx₀⟩, fun x hx ↦ hsub hx⟩

/-- If `Cᶜ` is the carrier of an additive subgroup `H : AddSubgroup X` and `F.fCompl C` is
nonempty, then `Cᶜ = F.fCompl C` and `Cᶜ` is both `F`-open and `F`-closed in `X`. -/
theorem compl_eq_fCompl_and_clopen_of_compl_addSubgroup {C : Set X} (H : AddSubgroup X)
    (hHC : (H : Set X) = Cᶜ) (hne : (F.fCompl C).Nonempty) :
    Cᶜ = F.fCompl C ∧ F.IsOpen Cᶜ ∧ F.IsClosed Cᶜ := by
  obtain ⟨x₀, hx₀⟩ := hne
  have hCpre : Multiplicative.ofAdd ⁻¹' (Multiplicative.toAdd ⁻¹' C) = C := rfl
  have hHCm : (H.toSubgroup : Set (Multiplicative X)) = (Multiplicative.toAdd ⁻¹' C)ᶜ := by
    ext x
    simpa only [SetLike.mem_coe, Multiplicative.mem_toSubgroup, mem_compl_iff, mem_preimage] using
      Set.ext_iff.mp hHC x.toAdd
  have hnem : (F.toMultiplicative.fCompl (Multiplicative.toAdd ⁻¹' C)).Nonempty := by
    refine ⟨Multiplicative.ofAdd x₀, ?_⟩
    simpa only [toMultiplicative_fCompl, hCpre, mem_preimage, toAdd_ofAdd] using hx₀
  obtain ⟨heq, hOpen, hClosed⟩ :=
    F.toMultiplicative.compl_eq_fCompl_and_clopen_of_compl_subgroup H.toSubgroup hHCm hnem
  refine ⟨?_, ?_, ?_⟩
  · ext x
    have hx := Set.ext_iff.mp heq (Multiplicative.ofAdd x)
    simpa only [mem_compl_iff, toMultiplicative_fCompl, hCpre, mem_preimage, toAdd_ofAdd] using hx
  · exact toMultiplicative_isOpen_iff.mp hOpen
  · exact toMultiplicative_isClosed_iff.mp hClosed

/-- Any additive subgroup `C : AddSubgroup X` containing a nonempty `F`-open subset `O ⊆ X` is both
`F`-open and `F`-closed in `X`. -/
theorem addSubgroup_isClopen_of_open_nonempty_subset (C : AddSubgroup X) {O : Set X}
    (hO : F.IsOpen O) (hne : O.Nonempty) (hsub : O ⊆ C) :
    F.IsOpen (C : Set X) ∧ F.IsClosed (C : Set X) := by
  have hOpen : F.IsOpen (C : Set X) :=
    (F.addSubgroup_isOpen_iff_exists_open_nonempty_subset C).mpr ⟨O, hO, hne, hsub⟩
  exact ⟨hOpen, F.isClosed_of_isOpen_addSubgroup C hOpen⟩

end AddSubgroupOpenClosed

/-! ### Non-vacuity and sharpness witnesses -/

section NonVacuity

private theorem swap01_mul_swap12_ne :
    Equiv.swap (0 : Fin 3) 1 * Equiv.swap (1 : Fin 3) 2 ≠
      Equiv.swap (1 : Fin 3) 2 * Equiv.swap (0 : Fin 3) 1 := by
  intro heq
  have h0 := Equiv.Perm.ext_iff.mp heq 0
  have h10 : (1 : Fin 3) ≠ 0 := by decide
  have h20 : (2 : Fin 3) ≠ 0 := by decide
  have h21 : (2 : Fin 3) ≠ 1 := by decide
  simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne h10.symm h20.symm,
    Equiv.swap_apply_left] at h0
  exact h21.symm h0

/-- The non-abelian product group `S₃ × Multiplicative ℝ`, where `S₃ = Equiv.Perm (Fin 3)`. -/
abbrev Sym3RealGroup : Type := Equiv.Perm (Fin 3) × Multiplicative ℝ

/-- Product Bishop topology `(top (Equiv.Perm (Fin 3))).prod bicReal.toMultiplicative` on
`Sym3RealGroup`. -/
@[expose]
def sym3RealTopology : BishopTopology Sym3RealGroup :=
  (top (Equiv.Perm (Fin 3))).prod bicReal.toMultiplicative

theorem sym3RealTopology_def :
    sym3RealTopology = (top (Equiv.Perm (Fin 3))).prod bicReal.toMultiplicative := rfl

/-- `(Sym3RealGroup, sym3RealTopology)` is a Bishop topological group. -/
instance instIsBishopGroupSym3RealTopology : IsBishopGroup sym3RealTopology :=
  sym3RealTopology_def ▸ inferInstance

/-- `sym3RealTopology` is a separating Bishop topology on `Sym3RealGroup`. -/
theorem isSeparating_sym3RealTopology : sym3RealTopology.IsSeparating := by
  rw [sym3RealTopology_def]
  exact (isSeparating_top _).prod
    (bicReal.toMultiplicative_isSeparating_iff.mpr isSeparating_bicReal)

/-- `Sym3RealGroup` is non-abelian. -/
theorem exists_mul_ne_sym3RealGroup : ∃ x y : Sym3RealGroup, x * y ≠ y * x :=
  ⟨(Equiv.swap 0 1, 1), (Equiv.swap 1 2, 1), fun h ↦ swap01_mul_swap12_ne (congrArg Prod.fst h)⟩

/-- The rational-second-factor subgroup `{1} × ℚ` inside `Sym3RealGroup`. -/
@[expose]
def sym3RatSubgroup : _root_.Subgroup Sym3RealGroup where
  carrier := {p : Sym3RealGroup | p.1 = 1 ∧ ∃ q : ℚ, Multiplicative.toAdd p.2 = (q : ℝ)}
  one_mem' := ⟨rfl, 0, by simp⟩
  mul_mem' := by
    rintro p r ⟨hp1, q₁, hq₁⟩ ⟨hr1, q₂, hq₂⟩
    exact ⟨by simp [hp1, hr1], q₁ + q₂, by simp [hq₁, hq₂]⟩
  inv_mem' := by
    rintro p ⟨hp1, q, hq⟩
    exact ⟨by simp [hp1], -q, by simp [hq]⟩

theorem sym3RatSubgroup_def :
    (sym3RatSubgroup : Set Sym3RealGroup) =
      {p : Sym3RealGroup | p.1 = 1 ∧ ∃ q : ℚ, Multiplicative.toAdd p.2 = (q : ℝ)} := rfl

@[grind =] theorem mem_sym3RatSubgroup_iff {p : Sym3RealGroup} :
    p ∈ sym3RatSubgroup ↔ p.1 = 1 ∧ ∃ q : ℚ, Multiplicative.toAdd p.2 = (q : ℝ) := Iff.rfl

/-- `sym3RatSubgroup` (`{1} × ℚ`) is commutative inside the non-abelian group `Sym3RealGroup`. -/
theorem sym3RatSubgroup_mul_comm :
    ∀ x ∈ sym3RatSubgroup, ∀ y ∈ sym3RatSubgroup, x * y = y * x := by
  rintro ⟨x₁, x₂⟩ ⟨rfl, _⟩ ⟨y₁, y₂⟩ ⟨rfl, _⟩
  exact Prod.ext rfl (mul_comm x₂ y₂)

/-- `sym3RatSubgroup` (`{1} × ℚ`) is a normal subgroup of `Sym3RealGroup`. -/
instance instNormalSym3RatSubgroup : sym3RatSubgroup.Normal where
  conj_mem := by
    rintro ⟨n₁, n₂⟩ ⟨rfl, q, hq⟩ ⟨g₁, g₂⟩
    refine mem_sym3RatSubgroup_iff.mpr ⟨by simp, q, ?_⟩
    simp [mul_comm g₂ n₂, mul_assoc, hq]

/-- The Bishop closure of `sym3RatSubgroup` in `sym3RealTopology` has carrier `{1} × ℝ`. -/
theorem coe_bishopClosure_sym3RatSubgroup :
    ((Subgroup.bishopClosure sym3RatSubgroup sym3RealTopology : _root_.Subgroup Sym3RealGroup) :
      Set Sym3RealGroup) = {p : Sym3RealGroup | p.1 = 1} := by
  rw [Subgroup.coe_bishopClosure, sym3RealTopology_def]
  have hprod : (sym3RatSubgroup : Set Sym3RealGroup) =
      ({1} : Set (Equiv.Perm (Fin 3))) ×ˢ
        (Multiplicative.toAdd ⁻¹' Set.range ((↑) : ℚ → ℝ)) := by
    ext ⟨σ, r⟩
    simp only [SetLike.mem_coe, mem_sym3RatSubgroup_iff, mem_prod, mem_singleton_iff, mem_preimage,
      mem_range, eq_comm (a := Multiplicative.toAdd r)]
  rw [hprod, closure_prod_eq, top_closure_eq, toMultiplicative_closure]
  have hpre : Multiplicative.ofAdd ⁻¹' (Multiplicative.toAdd ⁻¹' Set.range ((↑) : ℚ → ℝ)) =
      Set.range ((↑) : ℚ → ℝ) := rfl
  rw [hpre, bicReal_closure_eq, (Rat.denseRange_cast (𝕜 := ℝ)).closure_eq, preimage_univ]
  ext ⟨σ, r⟩; simp

/-- `sym3RatSubgroup` is not `sym3RealTopology`-closed in `Sym3RealGroup`. -/
theorem not_isClosed_sym3RatSubgroup :
    ¬ sym3RealTopology.IsClosed (sym3RatSubgroup : Set Sym3RealGroup) := by
  intro hClosed
  have heq : sym3RealTopology.closure (sym3RatSubgroup : Set Sym3RealGroup) = sym3RatSubgroup :=
    isClosed_iff_closure_eq.mp hClosed
  have hmem : ((1 : Equiv.Perm (Fin 3)), Multiplicative.ofAdd (√2)) ∈
      (Subgroup.bishopClosure sym3RatSubgroup sym3RealTopology : Set Sym3RealGroup) := by
    rw [coe_bishopClosure_sym3RatSubgroup]; rfl
  rw [Subgroup.coe_bishopClosure, heq, SetLike.mem_coe, mem_sym3RatSubgroup_iff] at hmem
  obtain ⟨_, q, hq⟩ := hmem
  exact irrational_sqrt_two ⟨q, hq.symm⟩

/-- `sym3RatSubgroup` is not `sym3RealTopology`-open in `Sym3RealGroup`. -/
theorem not_isOpen_sym3RatSubgroup :
    ¬ sym3RealTopology.IsOpen (sym3RatSubgroup : Set Sym3RealGroup) :=
  fun hOpen ↦ not_isClosed_sym3RatSubgroup
    (sym3RealTopology.isClosed_of_isOpen_subgroup sym3RatSubgroup hOpen)

/-- The Bishop closure `Subgroup.bishopClosure sym3RatSubgroup sym3RealTopology` (`{1} × ℝ`) is a
proper subgroup of `Sym3RealGroup`. -/
theorem bishopClosure_sym3RatSubgroup_ne_top :
    Subgroup.bishopClosure sym3RatSubgroup sym3RealTopology ≠ ⊤ := by
  intro htop
  have hmem : (Equiv.swap (0 : Fin 3) 1, (1 : Multiplicative ℝ)) ∈
      (Subgroup.bishopClosure sym3RatSubgroup sym3RealTopology : Set Sym3RealGroup) := by
    rw [htop]; trivial
  rw [coe_bishopClosure_sym3RatSubgroup, mem_ofPred_eq] at hmem
  have h0 := Equiv.Perm.ext_iff.mp hmem 0
  rw [Equiv.swap_apply_left, Equiv.Perm.one_apply] at h0
  exact (by decide : (1 : Fin 3) ≠ 0) h0

/-- The Bishop closure `Subgroup.bishopClosure sym3RatSubgroup sym3RealTopology` is commutative. -/
theorem bishopClosure_sym3RatSubgroup_mul_comm :
    ∀ x ∈ Subgroup.bishopClosure sym3RatSubgroup sym3RealTopology,
      ∀ y ∈ Subgroup.bishopClosure sym3RatSubgroup sym3RealTopology, x * y = y * x :=
  Subgroup.bishopClosure_mul_comm isSeparating_sym3RealTopology sym3RatSubgroup_mul_comm

/-- The centralizer in `Sym3RealGroup` of `S₃ × {1}` equals `{1} × ℝ`. -/
theorem centralizer_sym3FirstFactor_eq :
    Set.centralizer {p : Sym3RealGroup | p.2 = 1} = {p : Sym3RealGroup | p.1 = 1} := by
  ext ⟨σ, r⟩
  simp only [Set.mem_centralizer_iff, mem_ofPred_eq, Prod.forall, Prod.mk_mul_mk, Prod.mk.injEq]
  refine ⟨fun h ↦ ?_, fun hσ τ t ht ↦ ?_⟩
  · have hcomm : ∀ τ : Equiv.Perm (Fin 3), τ * σ = σ * τ := fun τ ↦ (h τ 1 rfl).1
    have h01 := Equiv.Perm.ext_iff.mp (hcomm (Equiv.swap 0 1)) 0
    have h02 := Equiv.Perm.ext_iff.mp (hcomm (Equiv.swap 0 2)) 0
    simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_left] at h01 h02
    have hσ0 : σ 0 = 0 := by
      have h0v : σ 0 = 0 ∨ σ 0 = 1 ∨ σ 0 = 2 := by
        rcases σ 0 with ⟨val, hlt⟩
        interval_cases val
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
      rcases h0v with h0 | h1 | h2
      · exact h0
      · rw [h1, Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)] at h02
        exact absurd (σ.injective (h1.trans h02)) (by decide)
      · rw [h2, Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)] at h01
        exact absurd (σ.injective (h2.trans h01)) (by decide)
    rw [hσ0, Equiv.swap_apply_left] at h01 h02
    refine Equiv.Perm.ext fun ⟨i, hi⟩ ↦ ?_
    interval_cases i
    · exact hσ0
    · exact h01.symm
    · exact h02.symm
  · subst hσ; subst ht; simp

/-- The centralizer `Set.centralizer {p : Sym3RealGroup | p.2 = 1}` is `sym3RealTopology`-closed. -/
theorem isClosed_centralizer_sym3FirstFactor :
    sym3RealTopology.IsClosed (Set.centralizer {p : Sym3RealGroup | p.2 = 1}) :=
  sym3RealTopology.isClosed_centralizer isSeparating_sym3RealTopology _

/-- `(Equiv.Perm (Fin 3), const (Equiv.Perm (Fin 3)))` is a (non-separating) Bishop topological
group. -/
theorem isBishopGroup_const_perm_fin3 : IsBishopGroup (const (Equiv.Perm (Fin 3))) :=
  inferInstance

/-- The cyclic subgroup `Subgroup.zpowers (Equiv.swap (0 : Fin 3) 1)` in `S₃` is commutative. -/
theorem zpowers_swap_perm_fin3_mul_comm :
    ∀ x ∈ _root_.Subgroup.zpowers (Equiv.swap (0 : Fin 3) 1),
      ∀ y ∈ _root_.Subgroup.zpowers (Equiv.swap (0 : Fin 3) 1), x * y = y * x := by
  intro x hx y hy
  obtain ⟨m, rfl⟩ := _root_.Subgroup.mem_zpowers_iff.mp hx
  obtain ⟨n, rfl⟩ := _root_.Subgroup.mem_zpowers_iff.mp hy
  rw [← zpow_add, ← zpow_add, add_comm]

/-- In the non-separating trivial Bishop topology `const (Equiv.Perm (Fin 3))`, the closure of the
commutative subgroup `Subgroup.zpowers (Equiv.swap (0 : Fin 3) 1)` is `Set.univ`. -/
theorem const_closure_zpowers_swap_perm_fin3 :
    (const (Equiv.Perm (Fin 3))).closure
      (_root_.Subgroup.zpowers (Equiv.swap (0 : Fin 3) 1) : Set (Equiv.Perm (Fin 3))) = Set.univ :=
  const_closure_of_nonempty ⟨1, (_root_.Subgroup.zpowers _).one_mem⟩

/-- Equivalently, the Bishop closure of `Subgroup.zpowers (Equiv.swap (0 : Fin 3) 1)` in
`const (Equiv.Perm (Fin 3))` is `⊤`. -/
theorem bishopClosure_const_zpowers_swap_perm_fin3 :
    Subgroup.bishopClosure (_root_.Subgroup.zpowers (Equiv.swap (0 : Fin 3) 1))
      (const (Equiv.Perm (Fin 3))) = ⊤ :=
  SetLike.ext' const_closure_zpowers_swap_perm_fin3

/-- Sharpness of `F.IsSeparating` in `Subgroup.bishopClosure_mul_comm`: in `(S₃, const S₃)`, the
commutative subgroup `Subgroup.zpowers (Equiv.swap (0 : Fin 3) 1)` has non-abelian positive
closure. -/
theorem exists_mul_ne_in_const_closure_zpowers_swap_perm_fin3 :
    ∃ x ∈ (const (Equiv.Perm (Fin 3))).closure
        (_root_.Subgroup.zpowers (Equiv.swap (0 : Fin 3) 1) : Set (Equiv.Perm (Fin 3))),
      ∃ y ∈ (const (Equiv.Perm (Fin 3))).closure
          (_root_.Subgroup.zpowers (Equiv.swap (0 : Fin 3) 1) : Set (Equiv.Perm (Fin 3))),
        x * y ≠ y * x := by
  rw [const_closure_zpowers_swap_perm_fin3]
  exact ⟨Equiv.swap 0 1, mem_univ _, Equiv.swap 1 2, mem_univ _, swap01_mul_swap12_ne⟩

end NonVacuity

end BishopTopology

end PaperLib
