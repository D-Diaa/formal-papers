/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.Topology.LocallyConstant.Basic
public import Mathlib.Topology.Separation.Regular
public import PaperLib.RepresentationTheory.SmoothAdmissible.OrbitFiltration

import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Schwartz–Bruhat Spaces and Bernstein–Zelevinsky Distribution Localization on l-Spaces

This module develops the Schwartz–Bruhat space `SchwartzBruhat X k` of compactly supported
locally constant `k`-valued functions on a locally compact, Hausdorff, totally disconnected
topological space (`l`-space) `X`, together with its dual space of distributions
`Distribution X k`, the open–closed localization exact sequence, the module localization theorem
over `SchwartzBruhat B k`, and the abstract Bernstein–Zelevinsky criterion reducing
anti-involution invariance of equivariant distributions on stratified `l`-spaces to orbitwise
checks.

## Main definitions

* `SchwartzBruhat`: the `k`-module of compactly supported locally constant functions `X → k`.
* `Distribution`: the dual `k`-module of distributions on `SchwartzBruhat X k`.
* `SchwartzBruhat.compactOpenIndicator`: indicator function of a compact open subset of `X`.
* `SchwartzBruhat.extendByZero`, `SchwartzBruhat.restrictClosed`: extension by zero from an open
  subset and restriction to its closed complement.
* `Distribution.IsEquivariant`: `(H, χ)`-equivariance for a group action on `X`.

## Main results

* `SchwartzBruhat.eq_sum_compactOpenIndicator`: decomposition of Schwartz–Bruhat functions on
  `l`-spaces into compact open indicators.
* `SchwartzBruhat.restrictClosed_surjective`,
  `SchwartzBruhat.range_extendByZero_eq_ker_restrictClosed`: exact sequence
  `0 → S(U, k) → S(X, k) → S(Z, k) → 0`.
* `Distribution.existsUnique_of_vanish_open`: localization of distributions supported on `Z = Uᶜ`.
* `Distribution.pushforward_eq_self_of_fiber`: fiberwise localization criterion for anti-involution
  invariance of distributions along `p : X → B`.
* `Distribution.pushforward_eq_self_of_stratification`: Bernstein–Zelevinsky theorem on finite
  locally closed stratifications of `l`-spaces.

## References

* I. N. Bernstein and A. V. Zelevinsky, *Representations of the group $GL(n, F)$, where $F$ is a
  local non-Archimedean field*, Russian Math. Surveys **31** (1976), no. 3, 1–68, §§1, 6.
* I. M. Gelfand and D. A. Kazhdan, *Representations of the group $\mathrm{GL}(n, K)$ where $K$ is
  a local field*, in *Lie Groups and their Representations*, Halsted Press, New York, 1975,
  95–118.
-/

public section

open Function
open scoped Pointwise Topology

namespace PaperLib.RepresentationTheory.Padic.GelfandKazhdanWhittaker

universe u v w

/-! ### 1. Compact-Open Neighborhood Bases and Partitions on l-Spaces -/

section LSpaceTopology

variable {X : Type*} [TopologicalSpace X]

/-- In a locally compact, Hausdorff, zero-dimensional space, every point inside an open set has a
compact open neighborhood contained in that open set. -/
theorem exists_isCompact_isOpen_mem_subset [LocallyCompactSpace X]
    [ZeroDimensionalSpace X] {x : X} {U : Set X} (hU : IsOpen U) (hxU : x ∈ U) :
    ∃ V : Set X, IsCompact V ∧ IsOpen V ∧ x ∈ V ∧ V ⊆ U := by
  obtain ⟨K, hKc, hK_nhds⟩ := exists_compact_mem_nhds x
  obtain ⟨V, hV_clopen, hxV, hVK⟩ :=
    (isTopologicalBasis_isClopen (X := X)).mem_nhds_iff.mp
      (Filter.inter_mem hK_nhds (hU.mem_nhds hxU))
  exact ⟨V, hKc.of_isClosed_subset hV_clopen.isClosed (hVK.trans Set.inter_subset_left),
    hV_clopen.isOpen, hxV, hVK.trans Set.inter_subset_right⟩

/-- In a locally compact, Hausdorff, zero-dimensional space, every compact subset `K ⊆ U` of an
open set `U` is contained in a compact open set `V` with `K ⊆ V ⊆ U`. -/
theorem exists_isCompact_isOpen_superset_subset [LocallyCompactSpace X]
    [ZeroDimensionalSpace X] {K U : Set X} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ V : Set X, IsCompact V ∧ IsOpen V ∧ K ⊆ V ∧ V ⊆ U := by
  choose W hWc hWo hxW hWU using fun x : K ↦
    exists_isCompact_isOpen_mem_subset hU (hKU x.2)
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover (fun x : K ↦ W x) hWo fun x hx ↦
    Set.mem_iUnion.mpr ⟨⟨x, hx⟩, hxW ⟨x, hx⟩⟩
  refine ⟨⋃ x ∈ s, W x, s.isCompact_biUnion fun x _ ↦ hWc x,
    isOpen_biUnion fun x _ ↦ hWo x, hs, Set.iUnion₂_subset fun x _ ↦ hWU x⟩

/-- Given finitely many compact open subsets `W i` of a Hausdorff space, there exist finitely many
pairwise disjoint compact open subsets `P j` covering the same union, each contained in some `W i`.
-/
theorem exists_compactOpen_disjoint_refinement [T2Space X] {ι : Type*} [Finite ι] (W : ι → Set X)
    (hWc : ∀ i, IsCompact (W i)) (hWo : ∀ i, IsOpen (W i)) :
    ∃ (m : ℕ) (P : Fin m → Set X),
      (∀ j, IsCompact (P j) ∧ IsOpen (P j)) ∧
      Pairwise (Disjoint on P) ∧
      (⋃ j, P j) = (⋃ i, W i) ∧
      ∀ j, (P j).Nonempty → ∃ i, P j ⊆ W i := by
  classical
  have := Fintype.ofFinite ι
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  let P : Fin (Fintype.card ι) → Set X := fun j ↦ W (e j) \ ⋃ (k : Fin _) (_ : k < j), W (e k)
  have hPc : ∀ j, IsCompact (P j) := fun j ↦
    (hWc (e j)).diff (isOpen_iUnion fun k ↦ isOpen_iUnion fun _ ↦ hWo (e k))
  have hPo : ∀ j, IsOpen (P j) := fun j ↦
    (hWo (e j)).sdiff (isClosed_iUnion_of_finite fun k ↦ isClosed_iUnion_of_finite fun _ ↦
      (hWc (e k)).isClosed)
  have hPdisj : Pairwise (Disjoint on P) := fun j₁ j₂ hne ↦ by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact Set.disjoint_left.mpr fun _ hx₁ hx₂ ↦ hx₂.2 (Set.mem_iUnion₂.mpr ⟨j₁, hlt, hx₁.1⟩)
    · exact Set.disjoint_left.mpr fun _ hx₁ hx₂ ↦ hx₁.2 (Set.mem_iUnion₂.mpr ⟨j₂, hgt, hx₂.1⟩)
  have hPcov : (⋃ j, P j) = ⋃ i, W i := by
    ext x; simp only [Set.mem_iUnion, P]
    refine ⟨fun ⟨j, hj, _⟩ ↦ ⟨e j, hj⟩, fun ⟨i, hi⟩ ↦ ?_⟩
    have hex : ∃ m : ℕ, ∃ hm : m < Fintype.card ι, x ∈ W (e ⟨m, hm⟩) :=
      ⟨(e.symm i).1, (e.symm i).2, by simpa using hi⟩
    obtain ⟨hm₀, hx₀⟩ := Nat.find_spec hex
    refine ⟨⟨Nat.find hex, hm₀⟩, hx₀, fun hU ↦ ?_⟩
    obtain ⟨k, hk, hxk⟩ := Set.mem_iUnion₂.mp hU
    exact Nat.find_min hex hk ⟨k.2, hxk⟩
  exact ⟨Fintype.card ι, P, fun j ↦ ⟨hPc j, hPo j⟩, hPdisj, hPcov, fun j _ ↦ ⟨e j,
    Set.sdiff_subset⟩⟩

end LSpaceTopology

/-! ### 2. The Schwartz–Bruhat Space `SchwartzBruhat X k` -/

/-- The space `𝒮(X, k)` of compactly supported locally constant `k`-valued functions on a
topological space `X`. -/
@[ext]
structure SchwartzBruhat (X k : Type*) [TopologicalSpace X] [Zero k] where
  /-- Underlying function `X → k`. -/
  toFun : X → k
  /-- Proof that `toFun` is locally constant. -/
  isLocallyConstant' : IsLocallyConstant toFun
  /-- Proof that `toFun` has compact support. -/
  hasCompactSupport' : HasCompactSupport toFun

namespace SchwartzBruhat

section Basic

variable {X k : Type*} [TopologicalSpace X] [Zero k]

instance : DFunLike (SchwartzBruhat X k) X (fun _ ↦ k) where
  coe := SchwartzBruhat.toFun
  coe_injective f g h := by cases f; cases g; congr

@[simp]
theorem coe_mk (f : X → k) (hlc : IsLocallyConstant f) (hcs : HasCompactSupport f) :
    ((⟨f, hlc, hcs⟩ : SchwartzBruhat X k) : X → k) = f := rfl

theorem isLocallyConstant (f : SchwartzBruhat X k) : IsLocallyConstant (f : X → k) :=
  f.isLocallyConstant'

theorem hasCompactSupport (f : SchwartzBruhat X k) : HasCompactSupport (f : X → k) :=
  f.hasCompactSupport'

theorem continuous [TopologicalSpace k] (f : SchwartzBruhat X k) : Continuous (f : X → k) :=
  f.isLocallyConstant.continuous

theorem isCompact_tsupport (f : SchwartzBruhat X k) : IsCompact (tsupport (f : X → k)) :=
  f.hasCompactSupport.isCompact

/-- On any topological space, the support of a locally constant function is clopen, hence equals
its topological support `tsupport`. -/
theorem tsupport_eq_support (f : SchwartzBruhat X k) :
    tsupport (f : X → k) = Function.support (f : X → k) := by
  classical
  have hcl : IsClosed (Function.support (f : X → k)) := by
    rw [← isOpen_compl_iff, show (Function.support (f : X → k))ᶜ = (f : X → k) ⁻¹' {0} by ext; simp]
    exact f.isLocallyConstant {0}
  exact hcl.closure_eq

theorem isCompact_support (f : SchwartzBruhat X k) : IsCompact (Function.support (f : X → k)) := by
  rw [← tsupport_eq_support]; exact f.isCompact_tsupport

theorem isOpen_support (f : SchwartzBruhat X k) : IsOpen (Function.support (f : X → k)) := by
  rw [show Function.support (f : X → k) = (f : X → k) ⁻¹' {0}ᶜ from rfl]
  exact f.isLocallyConstant {0}ᶜ

theorem isClosed_support (f : SchwartzBruhat X k) : IsClosed (Function.support (f : X → k)) := by
  rw [← tsupport_eq_support]; exact isClosed_closure

end Basic

section AlgebraInstances

variable {X k : Type*} [TopologicalSpace X]

instance [Zero k] : Zero (SchwartzBruhat X k) where
  zero := ⟨0, IsLocallyConstant.const 0, HasCompactSupport.zero⟩

@[simp]
theorem coe_zero [Zero k] : ((0 : SchwartzBruhat X k) : X → k) = 0 := rfl

@[simp]
theorem zero_apply [Zero k] (x : X) : (0 : SchwartzBruhat X k) x = 0 := rfl

instance [AddZeroClass k] : Add (SchwartzBruhat X k) where
  add f g := ⟨f + g, f.isLocallyConstant.add g.isLocallyConstant,
    f.hasCompactSupport.add g.hasCompactSupport⟩

@[simp]
theorem coe_add [AddZeroClass k] (f g : SchwartzBruhat X k) :
    ((f + g : SchwartzBruhat X k) : X → k) = f + g := rfl

@[simp]
theorem add_apply [AddZeroClass k] (f g : SchwartzBruhat X k) (x : X) :
    (f + g) x = f x + g x := rfl

instance [AddMonoid k] : SMul ℕ (SchwartzBruhat X k) where
  smul n f := ⟨n • (f : X → k), f.isLocallyConstant.comp (n • ·),
    f.hasCompactSupport.comp_left (nsmul_zero n)⟩

@[simp]
theorem coe_nsmul [AddMonoid k] (n : ℕ) (f : SchwartzBruhat X k) :
    ((n • f : SchwartzBruhat X k) : X → k) = n • (f : X → k) := rfl

instance [AddCommMonoid k] : AddCommMonoid (SchwartzBruhat X k) :=
  DFunLike.coe_injective.addCommMonoid _ coe_zero coe_add fun _ _ ↦ rfl

instance [AddGroup k] : Neg (SchwartzBruhat X k) where
  neg f := ⟨-(f : X → k), f.isLocallyConstant.neg, f.hasCompactSupport.neg⟩

@[simp]
theorem coe_neg [AddGroup k] (f : SchwartzBruhat X k) :
    ((-f : SchwartzBruhat X k) : X → k) = -f := rfl

@[simp]
theorem neg_apply [AddGroup k] (f : SchwartzBruhat X k) (x : X) : (-f) x = -f x := rfl

instance [AddGroup k] : Sub (SchwartzBruhat X k) where
  sub f g := ⟨(f : X → k) - (g : X → k), f.isLocallyConstant.sub g.isLocallyConstant,
    f.hasCompactSupport.sub g.hasCompactSupport⟩

@[simp]
theorem coe_sub [AddGroup k] (f g : SchwartzBruhat X k) :
    ((f - g : SchwartzBruhat X k) : X → k) = f - g := rfl

@[simp]
theorem sub_apply [AddGroup k] (f g : SchwartzBruhat X k) (x : X) :
    (f - g) x = f x - g x := rfl

instance [AddGroup k] : SMul ℤ (SchwartzBruhat X k) where
  smul z f := ⟨z • (f : X → k), f.isLocallyConstant.comp (z • ·),
    f.hasCompactSupport.comp_left (zsmul_zero z)⟩

@[simp]
theorem coe_zsmul [AddGroup k] (z : ℤ) (f : SchwartzBruhat X k) :
    ((z • f : SchwartzBruhat X k) : X → k) = z • (f : X → k) := rfl

instance [AddCommGroup k] : AddCommGroup (SchwartzBruhat X k) :=
  DFunLike.coe_injective.addCommGroup _ coe_zero coe_add coe_neg coe_sub
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

instance [Semiring k] : SMul k (SchwartzBruhat X k) where
  smul c f := ⟨c • (f : X → k), f.isLocallyConstant.comp (c • ·),
    f.hasCompactSupport.comp_left (smul_zero c)⟩

@[simp]
theorem coe_smul [Semiring k] (c : k) (f : SchwartzBruhat X k) :
    ((c • f : SchwartzBruhat X k) : X → k) = c • (f : X → k) := rfl

@[simp]
theorem smul_apply [Semiring k] (c : k) (f : SchwartzBruhat X k) (x : X) :
    (c • f) x = c • f x := rfl

instance [Semiring k] : Module k (SchwartzBruhat X k) :=
  DFunLike.coe_injective.module k
    { toFun := fun f ↦ (f : X → k), map_zero' := coe_zero, map_add' := coe_add } coe_smul

instance [NonUnitalSemiring k] : Mul (SchwartzBruhat X k) where
  mul f g := ⟨(f : X → k) * (g : X → k), f.isLocallyConstant.mul g.isLocallyConstant,
    f.hasCompactSupport.mul_right⟩

@[simp]
theorem coe_mul [NonUnitalSemiring k] (f g : SchwartzBruhat X k) :
    ((f * g : SchwartzBruhat X k) : X → k) = f * g := rfl

@[simp]
theorem mul_apply [NonUnitalSemiring k] (f g : SchwartzBruhat X k) (x : X) :
    (f * g) x = f x * g x := rfl

instance [NonUnitalCommRing k] : NonUnitalCommRing (SchwartzBruhat X k) :=
  DFunLike.coe_injective.nonUnitalCommRing _ coe_zero coe_add coe_mul coe_neg coe_sub
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

instance [CommRing k] : IsScalarTower k (SchwartzBruhat X k) (SchwartzBruhat X k) where
  smul_assoc c f g := DFunLike.ext _ _ fun x ↦ smul_mul_assoc c (f x) (g x)

instance [CommRing k] : SMulCommClass k (SchwartzBruhat X k) (SchwartzBruhat X k) where
  smul_comm c f g := DFunLike.ext _ _ fun x ↦ (mul_smul_comm c (f x) (g x)).symm

private theorem coe_finset_sum_apply {ι : Type*} [AddCommMonoid k] (s : Finset ι)
    (g : ι → SchwartzBruhat X k) (x : X) : (∑ j ∈ s, g j) x = ∑ j ∈ s, g j x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, add_apply, ih]

end AlgebraInstances

section IndicatorsAndSpan

variable {X k : Type*} [TopologicalSpace X]

/-- Indicator Schwartz–Bruhat function `c • 1_U` of a compact open subset `U ⊆ X`. -/
@[expose] noncomputable def compactOpenIndicator [Zero k] [T2Space X] (U : Set X)
    (hUc : IsCompact U) (hUo : IsOpen U) (c : k) : SchwartzBruhat X k where
  toFun := by classical exact U.indicator fun _ ↦ c
  isLocallyConstant' := by
    classical
    rw [IsLocallyConstant.iff_eventually_eq]; intro x
    by_cases hx : x ∈ U
    · filter_upwards [hUo.mem_nhds hx] with y hy; simp [Set.indicator_of_mem, hx, hy]
    · filter_upwards [hUc.isClosed.isOpen_compl.mem_nhds hx] with y hy
      simp [Set.indicator_of_notMem (show y ∉ U from hy), Set.indicator_of_notMem hx]
  hasCompactSupport' := by
    classical
    exact HasCompactSupport.of_support_subset_isCompact hUc fun _ hx ↦
      Set.mem_of_indicator_ne_zero hx

@[simp]
theorem compactOpenIndicator_apply_of_mem [Zero k] [T2Space X] {U : Set X} (hUc : IsCompact U)
    (hUo : IsOpen U) (c : k) {x : X} (hx : x ∈ U) :
    compactOpenIndicator U hUc hUo c x = c := by
  classical exact Set.indicator_of_mem hx (fun _ : X ↦ c)

@[simp]
theorem compactOpenIndicator_apply_of_notMem [Zero k] [T2Space X] {U : Set X} (hUc : IsCompact U)
    (hUo : IsOpen U) (c : k) {x : X} (hx : x ∉ U) :
    compactOpenIndicator U hUc hUo c x = 0 := by
  classical exact Set.indicator_of_notMem hx (fun _ : X ↦ c)

@[simp]
theorem compactOpenIndicator_zero [Zero k] [T2Space X] {U : Set X} (hUc : IsCompact U)
    (hUo : IsOpen U) : compactOpenIndicator U hUc hUo (0 : k) = 0 := DFunLike.ext _ _ fun x ↦ by
  by_cases hx : x ∈ U <;> simp [hx]

theorem smul_compactOpenIndicator [Semiring k] [T2Space X] {U : Set X} (hUc : IsCompact U)
    (hUo : IsOpen U) (a c : k) :
    a • compactOpenIndicator U hUc hUo c = compactOpenIndicator U hUc hUo (a * c) :=
  DFunLike.ext _ _ fun x ↦ by by_cases hx : x ∈ U <;> simp [hx, smul_eq_mul]

theorem compactOpenIndicator_mul_eq_self [CommRing k] [T2Space X] {V : Set X} (hVc : IsCompact V)
    (hVo : IsOpen V) {f : SchwartzBruhat X k} (hf : Function.support (f : X → k) ⊆ V) :
    compactOpenIndicator V hVc hVo (1 : k) * f = f := DFunLike.ext _ _ fun x ↦ by
  rw [mul_apply]
  by_cases hx : x ∈ V
  · rw [compactOpenIndicator_apply_of_mem _ _ _ hx, one_mul]
  · rw [compactOpenIndicator_apply_of_notMem _ _ _ hx, zero_mul,
      Function.notMem_support.mp fun h ↦ hx (hf h)]

/-- Every Schwartz–Bruhat function on an `l`-space decomposes as a finite sum of compact open
indicators on pairwise disjoint compact open subsets. -/
theorem eq_sum_compactOpenIndicator [AddCommMonoid k] [T2Space X] [LocallyCompactSpace X]
    [ZeroDimensionalSpace X] (f : SchwartzBruhat X k) :
    ∃ (m : ℕ) (P : Fin m → Set X) (hPc : ∀ j, IsCompact (P j)) (hPo : ∀ j, IsOpen (P j))
      (c : Fin m → k),
      Pairwise (Disjoint on P) ∧ (⋃ j, P j) = Function.support (f : X → k) ∧
        f = ∑ j : Fin m, compactOpenIndicator (P j) (hPc j) (hPo j) (c j) := by
  classical
  let K : Set X := Function.support (f : X → k)
  choose W hWc hWo hxW hWK using fun x : K ↦
    exists_isCompact_isOpen_mem_subset
      (f.isOpen_support.inter (f.isLocallyConstant.isOpen_fiber (f x.1))) ⟨x.2, rfl⟩
  obtain ⟨s, hs⟩ := f.isCompact_support.elim_finite_subcover (fun x : K ↦ W x) hWo fun x hx ↦
    Set.mem_iUnion.mpr ⟨⟨x, hx⟩, hxW ⟨x, hx⟩⟩
  have hU_eq : (⋃ x ∈ s, W x) = K :=
    Set.Subset.antisymm (Set.iUnion₂_subset fun x _ ↦ (hWK x).trans Set.inter_subset_left) hs
  obtain ⟨m, P, hPco, hPdisj, hPcov, hPsub⟩ :=
    exists_compactOpen_disjoint_refinement (fun x : s ↦ W x.1) (fun x ↦ hWc x.1)
      (fun x ↦ hWo x.1)
  have hPcovK : (⋃ j, P j) = K := hPcov.trans <| by
    ext z; simp only [Set.mem_iUnion, Subtype.exists]
    exact ⟨fun ⟨x, hxK, hxs, hz⟩ ↦ hU_eq ▸ Set.mem_iUnion₂.mpr ⟨⟨x, hxK⟩, hxs, hz⟩, fun hz ↦
      let ⟨x, hxs, hzx⟩ := Set.mem_iUnion₂.mp (hU_eq.symm ▸ hz); ⟨x.1, x.2, hxs, hzx⟩⟩
  have hconst : ∀ j : Fin m, ∃ cj : k, ∀ x ∈ P j, f x = cj := fun j ↦ by
    by_cases hne : (P j).Nonempty
    · obtain ⟨⟨i, _⟩, hPi⟩ := hPsub j hne
      exact ⟨f i.1, fun x hx ↦ ((hWK i).trans Set.inter_subset_right) (hPi hx)⟩
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      exact ⟨0, fun x hx ↦ by rw [hne] at hx; exact False.elim hx⟩
  choose c hc using hconst
  refine ⟨m, P, fun j ↦ (hPco j).1, fun j ↦ (hPco j).2, c, hPdisj, hPcovK,
    DFunLike.ext _ _ fun x ↦ ?_⟩
  rw [coe_finset_sum_apply]
  by_cases hxK : x ∈ K
  · obtain ⟨j₀, hj₀⟩ := Set.mem_iUnion.mp (hPcovK.symm ▸ hxK)
    rw [Finset.sum_eq_single j₀ (fun j _ hne ↦ ?_) (fun h ↦ absurd (Finset.mem_univ j₀) h)]
    · rw [compactOpenIndicator_apply_of_mem _ _ _ hj₀, hc j₀ x hj₀]
    · exact compactOpenIndicator_apply_of_notMem _ _ _ fun hj ↦
        Set.disjoint_left.mp (hPdisj hne) hj hj₀
  · rw [Function.notMem_support.mp hxK]
    refine (Finset.sum_eq_zero fun j _ ↦ compactOpenIndicator_apply_of_notMem _ _ _ fun hj ↦
      hxK (hPcovK ▸ Set.mem_iUnion.mpr ⟨j, hj⟩)).symm

/-- Induction / spanning principle: two linear maps on `SchwartzBruhat X k` agree if and only if
they agree on every `compactOpenIndicator`. -/
theorem linearMap_ext_compactOpenIndicator [Semiring k] [T2Space X]
    [LocallyCompactSpace X] [ZeroDimensionalSpace X] {M : Type*} [AddCommMonoid M] [Module k M]
    {Φ Ψ : SchwartzBruhat X k →ₗ[k] M}
    (h : ∀ (U : Set X) (hUc : IsCompact U) (hUo : IsOpen U) (c : k),
      Φ (compactOpenIndicator U hUc hUo c) = Ψ (compactOpenIndicator U hUc hUo c)) :
    Φ = Ψ := by
  ext f
  obtain ⟨m, P, hPc, hPo, c, -, -, rfl⟩ := eq_sum_compactOpenIndicator f
  simp only [map_sum, h]

end IndicatorsAndSpan

/-! ### 3. Homeomorphism Pullback, Open Extension by Zero, and Closed Restriction -/

section PullbackAndLocalization

variable {X Y k : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- Pullback along a homeomorphism `e : X ≃ₜ Y` as a `k`-linear equivalence
`𝒮(Y, k) ≃ₗ[k] 𝒮(X, k)`. -/
@[expose] def compHomeomorph [Semiring k] (e : X ≃ₜ Y) :
    SchwartzBruhat Y k ≃ₗ[k] SchwartzBruhat X k where
  toFun f := ⟨f ∘ e, f.isLocallyConstant.comp_continuous e.continuous,
    f.hasCompactSupport.comp_homeomorph e⟩
  invFun g := ⟨g ∘ e.symm, g.isLocallyConstant.comp_continuous e.symm.continuous,
    g.hasCompactSupport.comp_homeomorph e.symm⟩
  map_add' _ _ := DFunLike.ext _ _ fun _ ↦ rfl
  map_smul' _ _ := DFunLike.ext _ _ fun _ ↦ rfl
  left_inv f := DFunLike.ext _ _ fun y ↦ by simp
  right_inv g := DFunLike.ext _ _ fun x ↦ by simp

@[simp]
theorem compHomeomorph_apply [Semiring k] (e : X ≃ₜ Y)
    (f : SchwartzBruhat Y k) (x : X) :
    compHomeomorph e f x = f (e x) := rfl

@[simp]
theorem compHomeomorph_symm [Semiring k] (e : X ≃ₜ Y) :
    (compHomeomorph (k := k) e).symm = compHomeomorph e.symm := rfl

/-- Extension by zero from an open subset `U ⊆ X`: `j_! : 𝒮(U, k) →ₗ[k] 𝒮(X, k)`. -/
noncomputable def extendByZero [Semiring k] [T2Space X] {U : Set X}
    (hU : IsOpen U) : SchwartzBruhat U k →ₗ[k] SchwartzBruhat X k where
  toFun f :=
    { toFun := by classical exact fun x ↦ if hx : x ∈ U then f ⟨x, hx⟩ else 0
      isLocallyConstant' := by
        classical
        let K : Set X := Subtype.val '' tsupport (f : U → k)
        have hKU : K ⊆ U := by rintro _ ⟨y, _, rfl⟩; exact y.2
        rw [IsLocallyConstant.iff_eventually_eq]; intro x
        by_cases hxU : x ∈ U
        · have himg : IsOpen (Subtype.val '' ((f : U → k) ⁻¹' {f ⟨x, hxU⟩})) :=
            hU.isOpenMap_subtype_val _ (f.isLocallyConstant {f ⟨x, hxU⟩})
          filter_upwards [himg.mem_nhds ⟨⟨x, hxU⟩, rfl, rfl⟩] with y hy
          rcases hy with ⟨⟨y', hy'U⟩, hy'fib, rfl⟩; simp only [hy'U, ↓reduceDIte, hxU]; exact hy'fib
        · have hKc := (f.isCompact_tsupport.image continuous_subtype_val).isClosed.isOpen_compl
          filter_upwards [hKc.mem_nhds fun hxK ↦ hxU (hKU hxK)] with y hy
          by_cases hyU : y ∈ U
          · simp [hxU, hyU, image_eq_zero_of_notMem_tsupport fun hmem ↦ hy ⟨⟨y, hyU⟩, hmem, rfl⟩]
          · simp [hxU, hyU]
      hasCompactSupport' := by
        classical
        refine HasCompactSupport.of_support_subset_isCompact
          (f.isCompact_tsupport.image continuous_subtype_val) fun x hx ↦ ?_
        by_cases hxU : x ∈ U
        · exact ⟨⟨x, hxU⟩, subset_tsupport _ (by simpa [hxU] using hx), rfl⟩
        · exact False.elim (hx (by simp [hxU])) }
  map_add' _ _ := by classical refine DFunLike.ext _ _ fun x ↦ by by_cases hx : x ∈ U <;> simp [hx]
  map_smul' _ _ := by classical refine DFunLike.ext _ _ fun x ↦ by by_cases hx : x ∈ U <;> simp [hx]

theorem extendByZero_apply_of_mem [Semiring k] [T2Space X] {U : Set X}
    (hU : IsOpen U) (f : SchwartzBruhat U k) {x : X} (hx : x ∈ U) :
    extendByZero hU f x = f ⟨x, hx⟩ := by
  classical change (if hx' : x ∈ U then f ⟨x, hx'⟩ else 0) = f ⟨x, hx⟩; simp [hx]

theorem extendByZero_apply_of_notMem [Semiring k] [T2Space X] {U : Set X}
    (hU : IsOpen U) (f : SchwartzBruhat U k) {x : X} (hx : x ∉ U) :
    extendByZero hU f x = 0 := by
  classical change (if hx' : x ∈ U then f ⟨x, hx'⟩ else 0) = 0; simp [hx]

theorem extendByZero_injective [Semiring k] [T2Space X] {U : Set X}
    (hU : IsOpen U) : Function.Injective (extendByZero (k := k) hU) := fun _ _ hEq ↦
  DFunLike.ext _ _ fun ⟨x, hx⟩ ↦ by
    simpa only [extendByZero_apply_of_mem hU _ hx] using
      congrArg (fun φ : SchwartzBruhat X k ↦ φ x) hEq

/-- Restriction to a closed subset `Z ⊆ X`: `i^* : 𝒮(X, k) →ₗ[k] 𝒮(Z, k)`. -/
@[expose] def restrictClosed [Semiring k] [T2Space X] {Z : Set X} (hZ : IsClosed Z) :
    SchwartzBruhat X k →ₗ[k] SchwartzBruhat Z k where
  toFun f :=
    { toFun := f ∘ Subtype.val
      isLocallyConstant' := f.isLocallyConstant.comp_continuous continuous_subtype_val
      hasCompactSupport' := HasCompactSupport.of_support_subset_isCompact
        (hZ.isClosedEmbedding_subtypeVal.isCompact_preimage f.isCompact_tsupport)
        fun _ hz ↦ subset_tsupport _ hz }
  map_add' _ _ := DFunLike.ext _ _ fun _ ↦ rfl
  map_smul' _ _ := DFunLike.ext _ _ fun _ ↦ rfl

@[simp]
theorem restrictClosed_apply [Semiring k] [T2Space X] {Z : Set X} (hZ : IsClosed Z)
    (f : SchwartzBruhat X k) (z : Z) : restrictClosed hZ f z = f z.1 := rfl

theorem restrictClosed_comp_extendByZero [Semiring k] [T2Space X] {U : Set X}
    (hU : IsOpen U) (f : SchwartzBruhat U k) :
    restrictClosed hU.isClosed_compl (extendByZero hU f) = 0 :=
  DFunLike.ext _ _ fun z ↦ by simp [restrictClosed_apply, extendByZero_apply_of_notMem hU f z.2]

/-- On an `l`-space, restriction to any closed subset `Z ⊆ X` is surjective on Schwartz–Bruhat
spaces. -/
theorem restrictClosed_surjective [Semiring k] [T2Space X]
    [LocallyCompactSpace X] [ZeroDimensionalSpace X] {Z : Set X} (hZ : IsClosed Z) :
    Function.Surjective (restrictClosed (k := k) hZ) := fun g ↦ by
  have := hZ.locallyCompactSpace
  obtain ⟨m, P, hPc, hPo, c, -, -, rfl⟩ := eq_sum_compactOpenIndicator g
  have hLift : ∀ j : Fin m, ∃ V : Set X, ∃ (_hVc : IsCompact V) (_hVo : IsOpen V),
      Subtype.val ⁻¹' V = P j := fun j ↦ by
    obtain ⟨W, hWo, hW_eq⟩ := isOpen_induced_iff.mp (hPo j)
    have hKW : Subtype.val '' P j ⊆ W := by
      rintro _ ⟨z, hz, rfl⟩; exact Set.mem_preimage.mp (hW_eq ▸ hz)
    obtain ⟨V, hVc, hVo, hKV, hVW⟩ :=
      exists_isCompact_isOpen_superset_subset ((hPc j).image continuous_subtype_val) hWo hKW
    exact ⟨V, hVc, hVo, Set.Subset.antisymm (fun z hz ↦ hW_eq ▸ hVW hz) fun z hz ↦ hKV ⟨z, hz, rfl⟩⟩
  choose V hVc hVo hVpre using hLift
  refine ⟨∑ j : Fin m, compactOpenIndicator (V j) (hVc j) (hVo j) (c j),
    DFunLike.ext _ _ fun z ↦ ?_⟩
  rw [restrictClosed_apply, coe_finset_sum_apply, coe_finset_sum_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  change compactOpenIndicator (V j) (hVc j) (hVo j) (c j) z.1 =
    compactOpenIndicator (P j) (hPc j) (hPo j) (c j) z
  by_cases hz : z ∈ P j
  · have hzV : z.1 ∈ V j := Set.mem_preimage.mp ((hVpre j).symm ▸ hz)
    rw [compactOpenIndicator_apply_of_mem _ _ _ hzV,
      compactOpenIndicator_apply_of_mem _ _ _ hz]
  · have hzV : z.1 ∉ V j := fun h ↦ hz (hVpre j ▸ Set.mem_preimage.mpr h)
    rw [compactOpenIndicator_apply_of_notMem _ _ _ hzV,
      compactOpenIndicator_apply_of_notMem _ _ _ hz]

/-- Exactness in the middle of `0 → 𝒮(U, k) → 𝒮(X, k) → 𝒮(Uᶜ, k) → 0`: the range of
`extendByZero hU` equals the kernel of `restrictClosed hU.isClosed_compl`. -/
theorem range_extendByZero_eq_ker_restrictClosed [Semiring k] [T2Space X]
    {U : Set X} (hU : IsOpen U) :
    LinearMap.range (extendByZero (k := k) hU) =
      LinearMap.ker (restrictClosed (k := k) hU.isClosed_compl) := by
  apply le_antisymm
  · rintro _ ⟨f, rfl⟩; exact LinearMap.mem_ker.mpr (restrictClosed_comp_extendByZero hU f)
  · intro f hf
    rw [LinearMap.mem_ker] at hf
    have hsuppU : Function.support (f : X → k) ⊆ U := fun x hx ↦ by_contra fun hxU ↦
      hx (congrArg (fun g : SchwartzBruhat (↥Uᶜ) k ↦ g ⟨x, hxU⟩) hf)
    have hKc : IsCompact (Subtype.val ⁻¹' Function.support (f : X → k) : Set U) := by
      rw [Topology.IsInducing.subtypeVal.isCompact_iff,
        Set.image_preimage_eq_iff.mpr (by simpa using hsuppU)]
      exact f.isCompact_support
    let fU : SchwartzBruhat U k :=
      { toFun := f ∘ Subtype.val
        isLocallyConstant' := f.isLocallyConstant.comp_continuous continuous_subtype_val
        hasCompactSupport' := HasCompactSupport.of_support_subset_isCompact hKc fun _ h ↦ h }
    refine ⟨fU, DFunLike.ext _ _ fun x ↦ ?_⟩
    by_cases hx : x ∈ U
    · exact extendByZero_apply_of_mem hU fU hx
    · rw [extendByZero_apply_of_notMem hU fU hx]
      exact (Function.notMem_support.mp fun h ↦ hx (hsuppU h)).symm

end PullbackAndLocalization

end SchwartzBruhat

/-! ### 4. Distributions, Localization, and Fiberwise Localization -/

/-- The `k`-module `𝒟(X, k) = 𝒮(X, k)*` of `k`-valued distributions on a topological space `X`.
-/
abbrev Distribution (X k : Type*) [TopologicalSpace X] [CommSemiring k] :=
  Module.Dual k (SchwartzBruhat X k)

namespace Distribution

section PushforwardAndLocalization

variable {X Y k : Type*} [TopologicalSpace X] [TopologicalSpace Y] [CommRing k]

/-- Pushforward of distributions along a homeomorphism `e : X ≃ₜ Y`. -/
@[expose] def pushforward (e : X ≃ₜ Y) : Distribution X k ≃ₗ[k] Distribution Y k where
  toFun T := T.comp (SchwartzBruhat.compHomeomorph e).toLinearMap
  invFun S := S.comp (SchwartzBruhat.compHomeomorph e.symm).toLinearMap
  map_add' _ _ := LinearMap.ext fun _ ↦ rfl
  map_smul' _ _ := LinearMap.ext fun _ ↦ rfl
  left_inv T := LinearMap.ext fun f ↦ congrArg T (DFunLike.ext _ _ fun x ↦ by simp)
  right_inv S := LinearMap.ext fun g ↦ congrArg S (DFunLike.ext _ _ fun x ↦ by simp)

@[simp]
theorem pushforward_apply (e : X ≃ₜ Y) (T : Distribution X k) (f : SchwartzBruhat Y k) :
    pushforward e T f = T (SchwartzBruhat.compHomeomorph e f) := rfl

@[simp]
theorem pushforward_refl : pushforward (Homeomorph.refl X) =
    LinearEquiv.refl k (Distribution X k) :=
  LinearEquiv.ext fun _ ↦ LinearMap.ext fun _ ↦ rfl

theorem pushforward_comp_apply {Z : Type*} [TopologicalSpace Z] (e₁ : X ≃ₜ Y) (e₂ : Y ≃ₜ Z)
    (T : Distribution X k) :
    pushforward (e₁.trans e₂) T = pushforward e₂ (pushforward e₁ T) :=
  LinearMap.ext fun _ ↦ rfl

theorem pushforward_involutive (ι : X ≃ₜ X) (hι : Function.Involutive ι) (T : Distribution X k) :
    pushforward ι (pushforward ι T) = T := by
  rw [← pushforward_comp_apply, show ι.trans ι = Homeomorph.refl X from Homeomorph.ext hι,
    pushforward_refl, LinearEquiv.refl_apply]

/-- Restriction of a distribution on `X` to an open subset `U ⊆ X`. -/
@[expose] noncomputable def restrictOpen [T2Space X] {U : Set X} (hU : IsOpen U)
    (T : Distribution X k) : Distribution U k :=
  T.comp (SchwartzBruhat.extendByZero hU)

@[simp]
theorem restrictOpen_apply [T2Space X] {U : Set X} (hU : IsOpen U) (T : Distribution X k)
    (f : SchwartzBruhat U k) :
    restrictOpen hU T f = T (SchwartzBruhat.extendByZero hU f) := rfl

/-- Extension of a distribution on a closed subset `Z ⊆ X` to `X` by restriction of test
functions. -/
@[expose] def extendClosed [T2Space X] {Z : Set X} (hZ : IsClosed Z) (S : Distribution Z k) :
    Distribution X k :=
  S.comp (SchwartzBruhat.restrictClosed hZ)

@[simp]
theorem extendClosed_apply [T2Space X] {Z : Set X} (hZ : IsClosed Z) (S : Distribution Z k)
    (f : SchwartzBruhat X k) :
    extendClosed hZ S f = S (SchwartzBruhat.restrictClosed hZ f) := rfl

/-- Open–closed localization for distributions on an `l`-space: a distribution `T` vanishing on
the open set `U` (`restrictOpen hU T = 0`) factors uniquely through a distribution on the closed
complement `Uᶜ`. -/
theorem existsUnique_of_vanish_open [T2Space X] [LocallyCompactSpace X] [ZeroDimensionalSpace X]
    {U : Set X} (hU : IsOpen U) (T : Distribution X k) (hT : restrictOpen hU T = 0) :
    ∃! S : Distribution (↥Uᶜ) k, extendClosed hU.isClosed_compl S = T := by
  have hker : LinearMap.ker (SchwartzBruhat.restrictClosed (k := k) hU.isClosed_compl) ≤
      LinearMap.ker T := by
    rw [← SchwartzBruhat.range_extendByZero_eq_ker_restrictClosed hU]
    rintro _ ⟨f, rfl⟩; exact LinearMap.congr_fun hT f
  let e := LinearMap.quotKerEquivOfSurjective _
    (SchwartzBruhat.restrictClosed_surjective (k := k) hU.isClosed_compl)
  let S : Distribution (↥Uᶜ) k := (Submodule.liftQ _ T hker).comp e.symm.toLinearMap
  have hS_apply : ∀ f, extendClosed hU.isClosed_compl S f = T f := fun f ↦ by
    have hq : e.symm (SchwartzBruhat.restrictClosed hU.isClosed_compl f) =
        Submodule.Quotient.mk f := e.injective (by simp only [LinearEquiv.apply_symm_apply]; rfl)
    change Submodule.liftQ _ T hker (e.symm (SchwartzBruhat.restrictClosed hU.isClosed_compl f)) =
      T f
    rw [hq]; rfl
  refine ⟨S, LinearMap.ext hS_apply, fun S' hS' ↦ LinearMap.ext fun g ↦ ?_⟩
  obtain ⟨f, rfl⟩ := SchwartzBruhat.restrictClosed_surjective (k := k) hU.isClosed_compl g
  exact (LinearMap.congr_fun hS' f).trans (hS_apply f).symm

end PushforwardAndLocalization

section Equivariance

variable {X k : Type*} [TopologicalSpace X] [CommRing k]

/-- Left action of `H` on `SchwartzBruhat X k` by `(h • f)(x) = f(h⁻¹ • x)`. -/
@[expose] def smulPullback {H : Type*} [Group H] [MulAction H X] [ContinuousConstSMul H X]
    (h : H) : SchwartzBruhat X k ≃ₗ[k] SchwartzBruhat X k :=
  SchwartzBruhat.compHomeomorph (Homeomorph.smul h⁻¹)

@[simp]
theorem smulPullback_apply {H : Type*} [Group H] [MulAction H X] [ContinuousConstSMul H X]
    (h : H) (f : SchwartzBruhat X k) (x : X) :
    smulPullback h f x = f (h⁻¹ • x) := rfl

/-- `(H, χ)`-equivariance of a distribution `T : Distribution X k`: `T(h • f) = χ(h) * T(f)`. -/
@[expose] def IsEquivariant (H : Type*) [Group H] [MulAction H X] [ContinuousConstSMul H X]
    (χ : H →* kˣ) (T : Distribution X k) : Prop :=
  ∀ (h : H) (f : SchwartzBruhat X k), T (smulPullback h f) = (χ h : k) * T f

variable {H : Type*} [Group H]

theorem isEquivariant_zero [MulAction H X] [ContinuousConstSMul H X] (χ : H →* kˣ) :
    IsEquivariant H χ (0 : Distribution X k) := fun _ _ ↦ by simp

theorem IsEquivariant.sub [MulAction H X] [ContinuousConstSMul H X] {χ : H →* kˣ}
    {T₁ T₂ : Distribution X k} (h₁ : IsEquivariant H χ T₁) (h₂ : IsEquivariant H χ T₂) :
    IsEquivariant H χ (T₁ - T₂) := fun h f ↦ by
  simp only [LinearMap.sub_apply, h₁ h f, h₂ h f, mul_sub]

theorem IsEquivariant.pushforward [MulAction H X] [ContinuousConstSMul H X] {χ : H →* kˣ}
    {T : Distribution X k} (hT : IsEquivariant H χ T) (ι : X ≃ₜ X) (α : H ≃* H)
    (hact : ∀ (h : H) (x : X), ι (h • x) = α h • ι x) (hχ : ∀ h : H, χ (α h) = χ h) :
    IsEquivariant H χ (pushforward ι T) := fun h f ↦ by
  have hcomp : SchwartzBruhat.compHomeomorph ι (smulPullback h f) =
      smulPullback (α.symm h) (SchwartzBruhat.compHomeomorph ι f) :=
    DFunLike.ext _ _ fun x ↦ by
      simp only [SchwartzBruhat.compHomeomorph_apply, smulPullback_apply]
      rw [← map_inv α.symm h, hact (α.symm h⁻¹) x, α.apply_symm_apply]
  have hχα : χ (α.symm h) = χ h := by rw [← hχ (α.symm h), α.apply_symm_apply]
  rw [pushforward_apply, hcomp, hT (α.symm h) (SchwartzBruhat.compHomeomorph ι f), hχα,
    pushforward_apply]

/-- Restriction of a continuous `H`-action to an `H`-invariant subset `S ⊆ X`. -/
@[instance_reducible, expose] def subtypeMulAction [MulAction H X] {S : Set X}
    (hSH : ∀ (h : H) {x : X}, x ∈ S → h • x ∈ S) : MulAction H S where
  smul h x := ⟨h • x.1, hSH h x.2⟩
  one_smul x := Subtype.ext (one_smul H x.1)
  mul_smul h₁ h₂ x := Subtype.ext (mul_smul h₁ h₂ x.1)

/-- Continuity of `subtypeMulAction`. -/
lemma subtypeContinuousConstSMul [MulAction H X] [ContinuousConstSMul H X] {S : Set X}
    (hSH : ∀ (h : H) {x : X}, x ∈ S → h • x ∈ S) :
    @ContinuousConstSMul H S _ (subtypeMulAction hSH).toSMul :=
  let _ := subtypeMulAction hSH
  ⟨fun h ↦ ((continuous_const_smul h).comp continuous_subtype_val).subtype_mk _⟩

/-- Restriction of an `(H, χ)`-equivariant distribution to an `H`-invariant open subset is
`(H, χ)`-equivariant. -/
theorem IsEquivariant.restrictOpen [T2Space X] [MulAction H X] [ContinuousConstSMul H X]
    {χ : H →* kˣ} {U : Set X} (hU : IsOpen U) (hUH : ∀ (h : H) {x : X}, x ∈ U → h • x ∈ U)
    {T : Distribution X k} (hT : IsEquivariant H χ T) :
    @IsEquivariant U k _ _ H _ (subtypeMulAction hUH) (subtypeContinuousConstSMul hUH)
      χ (restrictOpen hU T) := by
  let _ := subtypeMulAction hUH
  let _ := subtypeContinuousConstSMul hUH
  intro h f
  have hcomm : SchwartzBruhat.extendByZero hU (smulPullback h f) =
      smulPullback h (SchwartzBruhat.extendByZero hU f) := DFunLike.ext _ _ fun x ↦ by
    rw [smulPullback_apply]
    by_cases hx : x ∈ U
    · rw [SchwartzBruhat.extendByZero_apply_of_mem hU _ hx,
        SchwartzBruhat.extendByZero_apply_of_mem hU _ (hUH h⁻¹ hx), smulPullback_apply]; rfl
    · have hinv : h⁻¹ • x ∉ U := fun hmem ↦ hx (by simpa using hUH h hmem)
      rw [SchwartzBruhat.extendByZero_apply_of_notMem hU _ hx,
        SchwartzBruhat.extendByZero_apply_of_notMem hU _ hinv]
  rw [restrictOpen_apply, hcomm, hT h (SchwartzBruhat.extendByZero hU f), restrictOpen_apply]

/-- A distribution on a closed `H`-invariant subset `Z` whose extension to `X` is
`(H, χ)`-equivariant is itself `(H, χ)`-equivariant. -/
theorem isEquivariant_of_extendClosed [T2Space X] [LocallyCompactSpace X] [ZeroDimensionalSpace X]
    [MulAction H X] [ContinuousConstSMul H X] {χ : H →* kˣ} {Z : Set X} (hZ : IsClosed Z)
    (hZH : ∀ (h : H) {z : X}, z ∈ Z → h • z ∈ Z) {S : Distribution Z k}
    (hS : IsEquivariant H χ (extendClosed hZ S)) :
    @IsEquivariant Z k _ _ H _ (subtypeMulAction hZH) (subtypeContinuousConstSMul hZH) χ S := by
  let _ := subtypeMulAction hZH
  let _ := subtypeContinuousConstSMul hZH
  intro h g
  obtain ⟨f, rfl⟩ := SchwartzBruhat.restrictClosed_surjective (k := k) hZ g
  have hcomm : SchwartzBruhat.restrictClosed hZ (smulPullback h f) =
      smulPullback h (SchwartzBruhat.restrictClosed hZ f) := DFunLike.ext _ _ fun _ ↦ rfl
  rw [← hcomm]
  exact hS h f

end Equivariance

/-! ### 5. Fiberwise Module Localization over `SchwartzBruhat B k` -/

section FiberLocalization

variable {B X k : Type*} [TopologicalSpace B] [TopologicalSpace X] [CommRing k]

/-- Pointwise multiplication of `SchwartzBruhat B k` on `SchwartzBruhat X k` along a continuous
map `p : X → B`. -/
@[expose] def fiberSmul (p : X → B) (hp : Continuous p) (φ : SchwartzBruhat B k)
    (f : SchwartzBruhat X k) : SchwartzBruhat X k where
  toFun x := φ (p x) * f x
  isLocallyConstant' := (φ.isLocallyConstant.comp_continuous hp).mul f.isLocallyConstant
  hasCompactSupport' := f.isCompact_tsupport.of_isClosed_subset isClosed_closure
    (closure_mono fun x hx hfx ↦ hx (by simp [hfx]))

@[simp]
theorem fiberSmul_apply (p : X → B) (hp : Continuous p) (φ : SchwartzBruhat B k)
    (f : SchwartzBruhat X k) (x : X) :
    fiberSmul p hp φ f x = φ (p x) * f x := rfl

/-- **Bernstein–Zelevinsky Module Localization Lemma (1976, Prop. 1.14 / 2.36)**: if `R` is a
`k`-submodule of `𝒮(X, k)` invariant under `fiberSmul p hp`, and for every `b : B`, `f` lies in
`R + I_b • 𝒮(X, k)`, then `f ∈ R`. -/
theorem mem_submodule_of_forall_fiber [T2Space B] [LocallyCompactSpace B] [ZeroDimensionalSpace B]
    (p : X → B) (hp : Continuous p)
    (R : Submodule k (SchwartzBruhat X k))
    (hR : ∀ (φ : SchwartzBruhat B k) {g : SchwartzBruhat X k},
      g ∈ R → fiberSmul p hp φ g ∈ R)
    {f : SchwartzBruhat X k}
    (hf : ∀ b : B, ∃ (g : SchwartzBruhat X k) (m : ℕ) (φ : Fin m → SchwartzBruhat B k)
      (f' : Fin m → SchwartzBruhat X k),
      g ∈ R ∧ (∀ j, φ j b = 0) ∧ f = g + ∑ j : Fin m, fiberSmul p hp (φ j) (f' j)) :
    f ∈ R := by
  classical
  obtain ⟨V₀, hV₀c, hV₀o, hKB_sub, -⟩ :=
    exists_isCompact_isOpen_superset_subset (f.isCompact_tsupport.image hp) isOpen_univ
      (Set.subset_univ _)
  have hfix : fiberSmul p hp (SchwartzBruhat.compactOpenIndicator V₀ hV₀c hV₀o (1 : k)) f = f := by
    refine DFunLike.ext _ _ fun x ↦ ?_
    rw [fiberSmul_apply]
    by_cases hx : x ∈ tsupport (f : X → k)
    · rw [SchwartzBruhat.compactOpenIndicator_apply_of_mem _ _ _ (hKB_sub ⟨x, hx, rfl⟩), one_mul]
    · simp [image_eq_zero_of_notMem_tsupport hx]
  have hloc : ∀ b : B, ∃ (W : Set B) (hWc : IsCompact W) (hWo : IsOpen W), b ∈ W ∧
      fiberSmul p hp (SchwartzBruhat.compactOpenIndicator W hWc hWo (1 : k)) f ∈ R := fun b ↦ by
    obtain ⟨g, m, φ, f', hgR, hφb, hfeq⟩ := hf b
    have hopen : IsOpen (⋂ j : Fin m, (φ j : B → k) ⁻¹' {0}) :=
      isOpen_iInter_of_finite fun j ↦ (φ j).isLocallyConstant {0}
    obtain ⟨W, hWc, hWo, hbW, hWsub⟩ :=
      exists_isCompact_isOpen_mem_subset hopen (Set.mem_iInter.mpr fun j ↦ hφb j)
    refine ⟨W, hWc, hWo, hbW, ?_⟩
    have hmul_zero : ∀ j : Fin m,
        fiberSmul p hp (SchwartzBruhat.compactOpenIndicator W hWc hWo (1 : k))
          (fiberSmul p hp (φ j) (f' j)) = 0 := fun j ↦ DFunLike.ext _ _ fun x ↦ by
      simp only [fiberSmul_apply, SchwartzBruhat.zero_apply]
      by_cases hxW : p x ∈ W
      · have hφ0 : φ j (p x) = 0 := Set.mem_iInter.mp (hWsub hxW) j
        simp [hφ0]
      · rw [SchwartzBruhat.compactOpenIndicator_apply_of_notMem _ _ _ hxW, zero_mul]
    have hsum_add : fiberSmul p hp (SchwartzBruhat.compactOpenIndicator W hWc hWo (1 : k)) f =
        fiberSmul p hp (SchwartzBruhat.compactOpenIndicator W hWc hWo (1 : k)) g := by
      rw [hfeq]
      refine DFunLike.ext _ _ fun x ↦ ?_
      simp only [fiberSmul_apply, SchwartzBruhat.add_apply, mul_add]
      rw [SchwartzBruhat.coe_finset_sum_apply, Finset.mul_sum,
        Finset.sum_eq_zero fun j _ ↦ ?_, add_zero]
      have h0 := congrArg (fun ψ : SchwartzBruhat X k ↦ ψ x) (hmul_zero j)
      simpa only [fiberSmul_apply, SchwartzBruhat.zero_apply] using h0
    rw [hsum_add]; exact hR _ hgR
  choose W hWc hWo hbW hWR using hloc
  obtain ⟨s, hs⟩ := hV₀c.elim_finite_subcover (fun b : B ↦ W b) hWo fun b _ ↦
    Set.mem_iUnion.mpr ⟨b, hbW b⟩
  let ι := {b : B // b ∈ s}
  obtain ⟨n, P, hPco, hPdisj, hPcov, hPsub⟩ :=
    exists_compactOpen_disjoint_refinement (fun b : ι ↦ V₀ ∩ W b.1)
      (fun b ↦ hV₀c.inter_right (hWc b.1).isClosed) (fun b ↦ hV₀o.inter (hWo b.1))
  have hPcovV₀ : (⋃ j, P j) = V₀ := hPcov.trans <| by
    ext x; simp only [Set.mem_iUnion, Set.mem_inter_iff, Subtype.exists, ι]
    exact ⟨fun ⟨_, _, hxV, _⟩ ↦ hxV, fun hxV ↦
      let ⟨b, hbs, hxb⟩ := Set.mem_iUnion₂.mp (hs hxV); ⟨b, hbs, hxV, hxb⟩⟩
  have hPR : ∀ j : Fin n,
      fiberSmul p hp (SchwartzBruhat.compactOpenIndicator (P j) (hPco j).1 (hPco j).2 (1 : k)) f
        ∈ R := fun j ↦ by
    by_cases hne : (P j).Nonempty
    · obtain ⟨⟨b, _⟩, hPb⟩ := hPsub j hne
      have hPW : P j ⊆ W b := hPb.trans Set.inter_subset_right
      have hprod : fiberSmul p hp
          (SchwartzBruhat.compactOpenIndicator (P j) (hPco j).1 (hPco j).2 (1 : k)) f =
          fiberSmul p hp
            (SchwartzBruhat.compactOpenIndicator (P j) (hPco j).1 (hPco j).2 (1 : k))
            (fiberSmul p hp (SchwartzBruhat.compactOpenIndicator (W b) (hWc b) (hWo b) (1 : k))
              f) := DFunLike.ext _ _ fun x ↦ by
        simp only [fiberSmul_apply]
        by_cases hxP : p x ∈ P j
        · rw [SchwartzBruhat.compactOpenIndicator_apply_of_mem _ _ _ hxP,
            SchwartzBruhat.compactOpenIndicator_apply_of_mem _ _ _ (hPW hxP), one_mul, one_mul]
        · rw [SchwartzBruhat.compactOpenIndicator_apply_of_notMem _ _ _ hxP, zero_mul, zero_mul]
      rw [hprod]; exact hR _ (hWR b)
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      have h0 : fiberSmul p hp
          (SchwartzBruhat.compactOpenIndicator (P j) (hPco j).1 (hPco j).2 (1 : k)) f = 0 :=
        DFunLike.ext _ _ fun x ↦ by
          have hnot : p x ∉ P j := by rw [hne]; exact Set.notMem_empty _
          simp [fiberSmul_apply, SchwartzBruhat.compactOpenIndicator_apply_of_notMem _ _ _ hnot]
      rw [h0]; exact R.zero_mem
  have hsum : ∑ j : Fin n,
      fiberSmul p hp (SchwartzBruhat.compactOpenIndicator (P j) (hPco j).1 (hPco j).2 (1 : k)) f =
      f := by
    rw [← hfix]
    refine DFunLike.ext _ _ fun x ↦ ?_
    rw [SchwartzBruhat.coe_finset_sum_apply]
    simp only [fiberSmul_apply]
    by_cases hxV : p x ∈ V₀
    · obtain ⟨j₀, hj₀⟩ := Set.mem_iUnion.mp (hPcovV₀.symm ▸ hxV)
      rw [Finset.sum_eq_single j₀ (fun j _ hne' ↦ ?_) (fun h ↦ absurd (Finset.mem_univ j₀) h)]
      · rw [SchwartzBruhat.compactOpenIndicator_apply_of_mem _ _ _ hj₀,
          SchwartzBruhat.compactOpenIndicator_apply_of_mem _ _ _ hxV, one_mul]
      · have hnot : p x ∉ P j := fun hj ↦ Set.disjoint_left.mp (hPdisj hne') hj hj₀
        rw [SchwartzBruhat.compactOpenIndicator_apply_of_notMem _ _ _ hnot, zero_mul]
    · rw [SchwartzBruhat.compactOpenIndicator_apply_of_notMem _ _ _ hxV, zero_mul]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hnot : p x ∉ P j := fun hj ↦ hxV (hPcovV₀ ▸ Set.mem_iUnion.mpr ⟨j, hj⟩)
      rw [SchwartzBruhat.compactOpenIndicator_apply_of_notMem _ _ _ hnot, zero_mul]
  rw [← hsum]
  exact R.sum_mem fun j _ ↦ hPR j

private lemma exists_dual_apply_ne_zero {F M : Type*} [Field F] [AddCommGroup M] [Module F M]
    {x : M} (hx : x ≠ 0) : ∃ ℓ : Module.Dual F M, ℓ x ≠ 0 := by
  obtain ⟨q, hq⟩ := Submodule.exists_isCompl (F ∙ x)
  let e := (LinearEquiv.toSpanNonzeroSingleton F M x hx).symm
  let p := Submodule.projectionOnto (F ∙ x) q hq
  refine ⟨e.toLinearMap.comp p, ?_⟩
  have hp : p x = ⟨x, Submodule.mem_span_singleton_self x⟩ :=
    Submodule.projectionOnto_apply_left hq ⟨x, Submodule.mem_span_singleton_self x⟩
  have he : e ⟨x, Submodule.mem_span_singleton_self x⟩ = 1 := by
    apply (LinearEquiv.toSpanNonzeroSingleton F M x hx).injective
    simp [e]
  simp [hp, he]

/-- **Fiberwise Distribution Localization Theorem** along a continuous map `p : X → B` between
`l`-spaces (when `k` is a field with `2 ≠ 0`): if `H` preserves the fibers of `p`, `ι : X ≃ₜ X`
is an `H`-normalizing involution preserving `p`-fibers (`p (ι x) = p x`), and on every fiber
`p ⁻¹' {b}` every `(H, χ)`-equivariant, `ι`-anti-invariant distribution is zero, then every
`(H, χ)`-equivariant distribution on `X` is `ι`-invariant. -/
theorem pushforward_eq_self_of_fiber [T2Space B] [LocallyCompactSpace B] [ZeroDimensionalSpace B]
    {F : Type*} [Field F] [T2Space X] [LocallyCompactSpace X] [ZeroDimensionalSpace X]
    {H : Type*} [Group H] [MulAction H X] [ContinuousConstSMul H X]
    (χ : H →* Fˣ) (ι : X ≃ₜ X) (hι : Function.Involutive ι) (α : H ≃* H)
    (hact : ∀ (h : H) (x : X), ι (h • x) = α h • ι x) (hχ : ∀ h : H, χ (α h) = χ h)
    (p : X → B) (hp : Continuous p)
    (hpH : ∀ (h : H) (x : X), p (h • x) = p x) (hpι : ∀ x : X, p (ι x) = p x)
    (hfib : ∀ (b : B),
      let Z : Set X := p ⁻¹' {b}
      let hZH : ∀ (h : H) {z : X}, z ∈ Z → h • z ∈ Z := fun h _ hz ↦ by
        change p (h • _) = b; rw [hpH, hz]
      let ιZ : Z ≃ₜ Z :=
        { toFun := fun z ↦ ⟨ι z.1, by change p (ι z.1) = b; rw [hpι, z.2]⟩
          invFun := fun z ↦ ⟨ι z.1, by change p (ι z.1) = b; rw [hpι, z.2]⟩
          left_inv := fun z ↦ Subtype.ext (hι z.1)
          right_inv := fun z ↦ Subtype.ext (hι z.1)
          continuous_toFun := (ι.continuous.comp continuous_subtype_val).subtype_mk
            fun z ↦ by change p (ι z.1) = b; rw [hpι, z.2]
          continuous_invFun := (ι.continuous.comp continuous_subtype_val).subtype_mk
            fun z ↦ by change p (ι z.1) = b; rw [hpι, z.2] }
      ∀ D : Distribution Z F,
        @Distribution.IsEquivariant Z F _ _ H _ (subtypeMulAction hZH)
          (subtypeContinuousConstSMul hZH) χ D →
        Distribution.pushforward ιZ D = -D → D = 0)
    (T : Distribution X F) (hT : Distribution.IsEquivariant H χ T) :
    Distribution.pushforward ι T = T := by
  classical
  let R₀ : Submodule F (SchwartzBruhat X F) :=
    Submodule.span F
      ((Set.range fun q : H × SchwartzBruhat X F ↦
          Distribution.smulPullback q.1 q.2 - (χ q.1 : F) • q.2) ∪
        Set.range fun g : SchwartzBruhat X F ↦ g + SchwartzBruhat.compHomeomorph ι g)
  have hR₀_smul : ∀ (φ : SchwartzBruhat B F) {g : SchwartzBruhat X F},
      g ∈ R₀ → fiberSmul p hp φ g ∈ R₀ := fun φ g hg ↦ by
    induction hg using Submodule.span_induction with
    | mem x hx =>
      rcases hx with ⟨⟨h, g₀⟩, rfl⟩ | ⟨g₀, rfl⟩
      · have heq : fiberSmul p hp φ (Distribution.smulPullback h g₀ - (χ h : F) • g₀) =
            Distribution.smulPullback h (fiberSmul p hp φ g₀) -
              (χ h : F) • fiberSmul p hp φ g₀ := DFunLike.ext _ _ fun x ↦ by
          simp only [SchwartzBruhat.sub_apply, Distribution.smulPullback_apply,
            SchwartzBruhat.smul_apply, smul_eq_mul, fiberSmul_apply, hpH h⁻¹ x]
          ring
        rw [heq]; exact Submodule.subset_span (Or.inl ⟨⟨h, fiberSmul p hp φ g₀⟩, rfl⟩)
      · have heq : fiberSmul p hp φ (g₀ + SchwartzBruhat.compHomeomorph ι g₀) =
            fiberSmul p hp φ g₀ + SchwartzBruhat.compHomeomorph ι (fiberSmul p hp φ g₀) :=
          DFunLike.ext _ _ fun x ↦ by
            simp only [SchwartzBruhat.add_apply, fiberSmul_apply,
              SchwartzBruhat.compHomeomorph_apply, hpι x, mul_add]
        rw [heq]; exact Submodule.subset_span (Or.inr ⟨fiberSmul p hp φ g₀, rfl⟩)
    | zero =>
      have h0 : fiberSmul p hp φ (0 : SchwartzBruhat X F) = 0 :=
        DFunLike.ext _ _ fun x ↦ by rw [fiberSmul_apply, SchwartzBruhat.zero_apply, mul_zero]
      rw [h0]; exact R₀.zero_mem
    | add a b _ _ ih₁ ih₂ =>
      have hadd : fiberSmul p hp φ (a + b) = fiberSmul p hp φ a + fiberSmul p hp φ b :=
        DFunLike.ext _ _ fun x ↦ by
          rw [SchwartzBruhat.add_apply, fiberSmul_apply, SchwartzBruhat.add_apply,
            fiberSmul_apply, fiberSmul_apply, mul_add]
      rw [hadd]; exact R₀.add_mem ih₁ ih₂
    | smul c a _ ih =>
      have hsm : fiberSmul p hp φ (c • a) = c • fiberSmul p hp φ a := DFunLike.ext _ _ fun x ↦ by
        rw [SchwartzBruhat.smul_apply, fiberSmul_apply, SchwartzBruhat.smul_apply,
          fiberSmul_apply, smul_eq_mul, smul_eq_mul]; ring
      rw [hsm]; exact R₀.smul_mem c ih
  have hR₀_top : ∀ f : SchwartzBruhat X F, f ∈ R₀ := fun f ↦ by
    refine mem_submodule_of_forall_fiber p hp R₀ hR₀_smul fun b ↦ ?_
    let Z : Set X := p ⁻¹' {b}
    have hZ : IsClosed Z := (isClosed_singleton (x := b)).preimage hp
    have hZH : ∀ (h : H) {z : X}, z ∈ Z → h • z ∈ Z := fun h _ hz ↦ by
      change p (h • _) = b; rw [hpH, hz]
    let instM : MulAction H Z := subtypeMulAction hZH
    let instC : ContinuousConstSMul H Z := subtypeContinuousConstSMul hZH
    let ιZ : Z ≃ₜ Z :=
      { toFun := fun z ↦ ⟨ι z.1, by change p (ι z.1) = b; rw [hpι, z.2]⟩
        invFun := fun z ↦ ⟨ι z.1, by change p (ι z.1) = b; rw [hpι, z.2]⟩
        left_inv := fun z ↦ Subtype.ext (hι z.1)
        right_inv := fun z ↦ Subtype.ext (hι z.1)
        continuous_toFun := (ι.continuous.comp continuous_subtype_val).subtype_mk
          fun x ↦ by change p (ι x.1) = b; rw [hpι, x.2]
        continuous_invFun := (ι.continuous.comp continuous_subtype_val).subtype_mk
          fun x ↦ by change p (ι x.1) = b; rw [hpι, x.2] }
    let RZ : Submodule F (SchwartzBruhat Z F) :=
      Submodule.span F
        ((Set.range fun q : H × SchwartzBruhat Z F ↦
            Distribution.smulPullback q.1 q.2 - (χ q.1 : F) • q.2) ∪
          Set.range fun g : SchwartzBruhat Z F ↦ g + SchwartzBruhat.compHomeomorph ιZ g)
    have hRZ_top : SchwartzBruhat.restrictClosed hZ f ∈ RZ := by
      by_contra hnot
      have hq_ne : RZ.mkQ (SchwartzBruhat.restrictClosed hZ f) ≠ 0 := by
        rwa [ne_eq, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      obtain ⟨ℓ, hℓ⟩ := exists_dual_apply_ne_zero (F := F) hq_ne
      let D : Distribution Z F := ℓ.comp RZ.mkQ
      have hD_eq : Distribution.IsEquivariant H χ D := fun h g ↦ by
        have hmk : RZ.mkQ (Distribution.smulPullback h g) = (χ h : F) • RZ.mkQ g := by
          rw [← sub_eq_zero, ← map_smul, ← map_sub, ← LinearMap.mem_ker, Submodule.ker_mkQ]
          exact Submodule.subset_span (Or.inl ⟨⟨h, g⟩, rfl⟩)
        change ℓ (RZ.mkQ (Distribution.smulPullback h g)) = (χ h : F) * ℓ (RZ.mkQ g)
        rw [hmk, map_smul, smul_eq_mul]
      have hD_anti : Distribution.pushforward ιZ D = -D := LinearMap.ext fun g ↦ by
        have hmk : RZ.mkQ (SchwartzBruhat.compHomeomorph ιZ g) = -RZ.mkQ g := by
          rw [eq_neg_iff_add_eq_zero, add_comm, ← map_add, ← LinearMap.mem_ker, Submodule.ker_mkQ]
          exact Submodule.subset_span (Or.inr ⟨g, rfl⟩)
        change ℓ (RZ.mkQ (SchwartzBruhat.compHomeomorph ιZ g)) = -ℓ (RZ.mkQ g)
        rw [hmk, map_neg]
      exact hℓ (LinearMap.congr_fun (hfib b D hD_eq hD_anti) (SchwartzBruhat.restrictClosed hZ f))
    have hmap_sub : ∀ w ∈ RZ, ∃ g ∈ R₀, SchwartzBruhat.restrictClosed hZ g = w := fun w hw ↦ by
      induction hw using Submodule.span_induction with
      | mem x hx =>
        rcases hx with ⟨⟨h, w₀⟩, rfl⟩ | ⟨w₀, rfl⟩
        · obtain ⟨g₀, rfl⟩ := SchwartzBruhat.restrictClosed_surjective (k := F) hZ w₀
          refine ⟨Distribution.smulPullback h g₀ - (χ h : F) • g₀,
            Submodule.subset_span (Or.inl ⟨⟨h, g₀⟩, rfl⟩), DFunLike.ext _ _ fun _ ↦ ?_⟩
          simp [SchwartzBruhat.restrictClosed_apply, Distribution.smulPullback_apply]; rfl
        · obtain ⟨g₀, rfl⟩ := SchwartzBruhat.restrictClosed_surjective (k := F) hZ w₀
          refine ⟨g₀ + SchwartzBruhat.compHomeomorph ι g₀,
            Submodule.subset_span (Or.inr ⟨g₀, rfl⟩), DFunLike.ext _ _ fun _ ↦ ?_⟩
          simp [SchwartzBruhat.restrictClosed_apply, SchwartzBruhat.compHomeomorph_apply]; rfl
      | zero => exact ⟨0, R₀.zero_mem, map_zero _⟩
      | add _ _ _ _ ih₁ ih₂ =>
        obtain ⟨g₁, hg₁, rfl⟩ := ih₁; obtain ⟨g₂, hg₂, rfl⟩ := ih₂
        exact ⟨g₁ + g₂, R₀.add_mem hg₁ hg₂, map_add _ _ _⟩
      | smul c _ _ ih =>
        obtain ⟨g₁, hg₁, rfl⟩ := ih; exact ⟨c • g₁, R₀.smul_mem c hg₁, map_smul _ _ _⟩
    obtain ⟨g, hgR₀, hgZ⟩ := hmap_sub _ hRZ_top
    have hdiffZ : ∀ z : Z, (f - g) z.1 = 0 := fun z ↦ by
      simpa [SchwartzBruhat.restrictClosed_apply, sub_eq_zero] using
        (congrArg (fun u : SchwartzBruhat Z F ↦ u z) hgZ).symm
    have hsupp_disj : p '' Function.support ((f - g : SchwartzBruhat X F) : X → F) ⊆ {b}ᶜ := by
      rintro _ ⟨x, hx, rfl⟩ hxb; exact hx (hdiffZ ⟨x, Set.mem_singleton_iff.mp hxb⟩)
    obtain ⟨V, hVc, hVo, hKV, hVb⟩ := exists_isCompact_isOpen_superset_subset
      ((f - g).isCompact_support.image hp) isClosed_singleton.isOpen_compl hsupp_disj
    refine ⟨g, 1, fun _ ↦ SchwartzBruhat.compactOpenIndicator V hVc hVo (1 : F),
      fun _ ↦ f - g, hgR₀, fun _ ↦ SchwartzBruhat.compactOpenIndicator_apply_of_notMem _ _ _
        fun hb ↦ hVb hb rfl, ?_⟩
    rw [Finset.univ_unique, Finset.sum_singleton]
    have hmul : fiberSmul p hp (SchwartzBruhat.compactOpenIndicator V hVc hVo (1 : F)) (f - g) =
        f - g := DFunLike.ext _ _ fun x ↦ by
      rw [fiberSmul_apply]
      by_cases hx : x ∈ Function.support ((f - g : SchwartzBruhat X F) : X → F)
      · rw [SchwartzBruhat.compactOpenIndicator_apply_of_mem _ _ _ (hKV ⟨x, hx, rfl⟩), one_mul]
      · simp [Function.notMem_support.mp hx]
    rw [hmul, add_sub_cancel]
  let D : Distribution X F := Distribution.pushforward ι T - T
  have hD_eq : Distribution.IsEquivariant H χ D := (hT.pushforward ι α hact hχ).sub hT
  have hD_anti : Distribution.pushforward ι D = -D := by
    rw [map_sub, pushforward_involutive ι hι T, neg_sub]
  have hD0 : ∀ f : SchwartzBruhat X F, D f = 0 := fun f ↦ by
    induction hR₀_top f using Submodule.span_induction with
    | mem x hx =>
      rcases hx with ⟨⟨h, g⟩, rfl⟩ | ⟨g, rfl⟩
      · rw [map_sub, map_smul, hD_eq h g, smul_eq_mul, sub_self]
      · have h1 : D (SchwartzBruhat.compHomeomorph ι g) = -D g := by
          simpa only [pushforward_apply, LinearMap.neg_apply] using LinearMap.congr_fun hD_anti g
        rw [map_add, h1, add_neg_cancel]
    | zero => exact map_zero D
    | add _ _ _ _ ih₁ ih₂ => rw [map_add, ih₁, ih₂, add_zero]
    | smul c _ _ ih => rw [map_smul, ih, smul_zero]
  exact sub_eq_zero.mp (LinearMap.ext hD0)

end FiberLocalization

/-! ### 6. Abstract Bernstein–Zelevinsky Finite Stratification Theorem -/

section StratificationTheorem

/-- Restriction of a continuous involution `ι : X ≃ₜ X` to an `ι`-invariant subset `U ⊆ X`. -/
@[expose] def restrictSubtypeHomeo {X : Type*} [TopologicalSpace X] {U : Set X}
    (ι : X ≃ₜ X) (hι : Function.Involutive ι) (hU : ι '' U = U) : U ≃ₜ U where
  toFun x := ⟨ι x.1, by have h : ι x.1 ∈ ι '' U := ⟨x.1, x.2, rfl⟩; rwa [hU] at h⟩
  invFun x := ⟨ι x.1, by have h : ι x.1 ∈ ι '' U := ⟨x.1, x.2, rfl⟩; rwa [hU] at h⟩
  left_inv x := Subtype.ext (hι x.1)
  right_inv x := Subtype.ext (hι x.1)
  continuous_toFun := (ι.continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (ι.continuous.comp continuous_subtype_val).subtype_mk _

private lemma isOpen_biUnion_upper_of_stratification {X ι : Type*} [TopologicalSpace X] [Finite ι]
    (O : ι → Set X) (hdisj : Pairwise (Disjoint on O)) (hcover : ⋃ i, O i = Set.univ)
    (hfront : ∀ i j, (O i ∩ closure (O j)).Nonempty → O i ⊆ closure (O j))
    (S : Set ι) (hupper : ∀ i ∈ S, ∀ j, O i ⊆ closure (O j) → j ∈ S) :
    IsOpen (⋃ i ∈ S, O i) := by
  rw [← isClosed_compl_iff]
  have hcompl : (⋃ i ∈ S, O i)ᶜ = ⋃ i ∈ Sᶜ, O i := by
    ext x; simp only [Set.mem_compl_iff, Set.mem_iUnion, not_exists]
    refine ⟨fun hx ↦ let ⟨i, hi⟩ := Set.mem_iUnion.mp (hcover.symm ▸ Set.mem_univ x)
      ⟨i, fun hiS ↦ hx i hiS hi, hi⟩, fun ⟨i, hiSc, hi⟩ j hjS hj ↦
      hiSc ((by_contra fun hne ↦ Set.disjoint_left.mp (hdisj hne) hi hj : i = j) ▸ hjS)⟩
  rw [hcompl, ← closure_subset_iff_isClosed, (Set.toFinite Sᶜ).closure_biUnion]
  intro x hx; obtain ⟨j, hjSc, hxj⟩ := Set.mem_iUnion₂.mp hx
  obtain ⟨i, hxi⟩ := Set.mem_iUnion.mp (hcover.symm ▸ Set.mem_univ x)
  exact Set.mem_iUnion₂.mpr
    ⟨i, fun hiS ↦ hjSc (hupper i hiS j (hfront i j ⟨x, hxi, hxj⟩)), hxi⟩

/-- **Bernstein–Zelevinsky Distribution Localization Theorem (1976, Thm. 6.13)**:
Let `X` be an `l`-space stratified into finitely many nonempty locally closed `H`-invariant strata
`O i` (`i : ιIdx`) satisfying the frontier condition `(O i ∩ closure (O j)).Nonempty →`
`O i ⊆ closure (O j)`.
Let `ι : X ≃ₜ X` be a continuous involution normalizing `(H, χ)` via `α : H ≃* H` and permuting
the strata via `σ : Equiv.Perm ιIdx` (`ι '' O i = O (σ i)`). Suppose `2 ≠ 0` in the field `F`, and
for every stratum `i`:
* either every `(H, χ)`-equivariant distribution on `O i` vanishes,
* or `σ i = i` and every `(H, χ)`-equivariant distribution on `O i` is `ι`-invariant.
Then every `(H, χ)`-equivariant distribution on `X` is `ι`-invariant. -/
theorem pushforward_eq_self_of_stratification {F : Type*} [Field F] (h2 : (2 : F) ≠ 0)
    {X H ιIdx : Type*} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
    [ZeroDimensionalSpace X] [Group H] [MulAction H X] [ContinuousConstSMul H X]
    [Finite ιIdx] (χ : H →* Fˣ) (ι : X ≃ₜ X) (hι : Function.Involutive ι) (α : H ≃* H)
    (hact : ∀ (h : H) (x : X), ι (h • x) = α h • ι x) (hχ : ∀ h : H, χ (α h) = χ h)
    (O : ιIdx → Set X) (hdisj : Pairwise (Disjoint on O)) (hcover : ⋃ i, O i = Set.univ)
    (hne : ∀ i, (O i).Nonempty) (hloc : ∀ i, IsLocallyClosed (O i))
    (hfront : ∀ i j, (O i ∩ closure (O j)).Nonempty → O i ⊆ closure (O j))
    (hOH : ∀ i (h : H) {x : X}, x ∈ O i → h • x ∈ O i)
    (σ : Equiv.Perm ιIdx) (hOι : ∀ i, ι '' O i = O (σ i))
    (hstratum : ∀ i : ιIdx,
      (∀ D : Distribution (O i) F,
        @Distribution.IsEquivariant (O i) F _ _ H _ (subtypeMulAction (hOH i))
          (subtypeContinuousConstSMul (hOH i)) χ D → D = 0) ∨
      (∃ hσ : σ i = i, ∀ D : Distribution (O i) F,
        @Distribution.IsEquivariant (O i) F _ _ H _ (subtypeMulAction (hOH i))
          (subtypeContinuousConstSMul (hOH i)) χ D →
        let ιi : O i ≃ₜ O i := restrictSubtypeHomeo ι hι (by simpa [hσ] using hOι i)
        Distribution.pushforward ιi D = D))
    (T : Distribution X F) (hT : Distribution.IsEquivariant H χ T) :
    Distribution.pushforward ι T = T := by
  classical
  have := Fintype.ofFinite ιIdx
  let D : Distribution X F := Distribution.pushforward ι T - T
  have hD_eq : Distribution.IsEquivariant H χ D := (hT.pushforward ι α hact hχ).sub hT
  have hD_anti : Distribution.pushforward ι D = -D := by
    rw [map_sub, pushforward_involutive ι hι T, neg_sub]
  have hanti : ∀ i j, O i ⊆ closure (O j) → O j ⊆ closure (O i) → i = j := fun i j hij hji ↦ by
    by_contra hne_ij
    have hcl : closure (O i) = closure (O j) :=
      le_antisymm (closure_minimal hij isClosed_closure) (closure_minimal hji isClosed_closure)
    obtain ⟨x, hx⟩ := hne i
    obtain ⟨y, hy_cob, hy_j⟩ := mem_closure_iff.mp (hcl ▸ subset_closure hx)
      (coborder (O i)) (hloc i).isOpen_coborder (subset_coborder hx)
    exact Set.disjoint_left.mp (hdisj hne_ij)
      (coborder_inter_closure (s := O i) ▸ ⟨hy_cob, hcl.symm ▸ subset_closure hy_j⟩) hy_j
  let rk : ιIdx → ℕ := fun i ↦ (Finset.univ.filter fun j ↦ O i ⊆ closure (O j)).card
  have hrk_mono : ∀ i j, O i ⊆ closure (O j) → rk j ≤ rk i := fun i j hij ↦
    Finset.card_le_card fun k hk ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
      exact hij.trans (closure_minimal hk isClosed_closure)
  have hrk_eq : ∀ i j, O i ⊆ closure (O j) → rk i = rk j → i = j := fun i j hij heq ↦ by
    have hsub : Finset.univ.filter (fun k ↦ O j ⊆ closure (O k)) ⊆
        Finset.univ.filter (fun k ↦ O i ⊆ closure (O k)) := fun k hk ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
      exact hij.trans (closure_minimal hk isClosed_closure)
    have hfeq := Finset.eq_of_subset_of_card_le hsub (le_of_eq heq)
    have hi_mem : i ∈ Finset.univ.filter (fun k ↦ O i ⊆ closure (O k)) := by simp [subset_closure]
    rw [← hfeq] at hi_mem; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi_mem
    exact hanti i j hij hi_mem
  have hcl_ι : ∀ i j, O i ⊆ closure (O j) ↔ O (σ i) ⊆ closure (O (σ j)) := fun i j ↦ by
    have himg : ι '' closure (O j) = closure (O (σ j)) := by
      rw [← hOι j]; exact ι.image_closure (O j)
    refine ⟨fun h ↦ by rw [← hOι i, ← himg]; exact Set.image_mono h, fun h ↦ ?_⟩
    have h1 := Set.image_mono (f := ι) h
    have hinv : ∀ S : Set X, ι '' (ι '' S) = S := fun S ↦ by
      ext x; simp only [Set.mem_image]
      exact ⟨fun ⟨y, ⟨z, hz, hy⟩, hx⟩ ↦ by rwa [← hx, ← hy, hι z],
        fun hx ↦ ⟨ι x, ⟨x, hx, rfl⟩, hι x⟩⟩
    rwa [← hOι i, ← himg, hinv, hinv] at h1
  have hrk_σ : ∀ i, rk (σ i) = rk i := fun i ↦
    Finset.card_bij (fun j _ ↦ σ.symm j)
      (fun j hj ↦ by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
                     rwa [hcl_ι i (σ.symm j), σ.apply_symm_apply])
      (fun _ _ _ _ h ↦ σ.symm.injective h)
      (fun j hj ↦ ⟨σ j, by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
                           exact (hcl_ι i j).mp hj, σ.symm_apply_apply j⟩)
  let U : ℕ → Set X := fun m ↦ ⋃ (i : ιIdx) (_ : rk i < m), O i
  have hU_open : ∀ m : ℕ, IsOpen (U m) := fun m ↦
    isOpen_biUnion_upper_of_stratification O hdisj hcover hfront {i : ιIdx | rk i < m}
      fun i hi j hij ↦ lt_of_le_of_lt (hrk_mono i j hij) hi
  have hU_mono : ∀ m : ℕ, U m ⊆ U (m + 1) := fun m x hx ↦
    let ⟨i, hi, hxi⟩ := Set.mem_iUnion₂.mp hx; Set.mem_iUnion₂.mpr ⟨i, Nat.lt_succ_of_lt hi, hxi⟩
  have hU_H : ∀ m (h : H) {x : X}, x ∈ U m → h • x ∈ U m := fun m h x hx ↦
    let ⟨i, hi, hxi⟩ := Set.mem_iUnion₂.mp hx; Set.mem_iUnion₂.mpr ⟨i, hi, hOH i h hxi⟩
  have hU_ι : ∀ m : ℕ, ι '' U m = U m := fun m ↦ by
    ext x; simp only [Set.mem_image, U, Set.mem_iUnion, exists_prop]
    refine ⟨fun ⟨y, ⟨i, hi, hyi⟩, hy⟩ ↦ ?_, fun ⟨i, hi, hxi⟩ ↦ ?_⟩
    · subst hy; exact ⟨σ i, (hrk_σ i).symm ▸ hi, by rw [← hOι i]; exact ⟨y, hyi, rfl⟩⟩
    · have hx' : x ∈ ι '' O (σ.symm i) := by rw [hOι, σ.apply_symm_apply]; exact hxi
      obtain ⟨y, hy, rfl⟩ := hx'
      exact ⟨y, ⟨σ.symm i, (hrk_σ (σ.symm i)).symm ▸ (by simpa using hi), hy⟩, rfl⟩
  have hvan : ∀ m : ℕ, Distribution.restrictOpen (hU_open m) D = 0 := fun m ↦ by
    induction m with
    | zero =>
      refine LinearMap.ext fun f ↦ ?_
      have h0 : f = 0 := DFunLike.ext _ _ fun ⟨x, hx⟩ ↦
        let ⟨_, hi, _⟩ := Set.mem_iUnion₂.mp hx; False.elim (Nat.not_lt_zero _ hi)
      rw [h0, map_zero, LinearMap.zero_apply]
    | succ m ihm =>
      let V : Set X := U (m + 1)
      have hV : IsOpen V := hU_open (m + 1)
      have hV_lc : LocallyCompactSpace V := hV.locallyCompactSpace
      let U' : Set V := Subtype.val ⁻¹' U m
      have hU' : IsOpen U' := (hU_open m).preimage continuous_subtype_val
      let D_V : Distribution V F := Distribution.restrictOpen hV D
      let instMV : MulAction H V := subtypeMulAction (hU_H (m + 1))
      let instCV : ContinuousConstSMul H V := subtypeContinuousConstSMul (hU_H (m + 1))
      have hD_V_eq : Distribution.IsEquivariant H χ D_V := hD_eq.restrictOpen hV (hU_H (m + 1))
      let ιV : V ≃ₜ V := restrictSubtypeHomeo ι hι (hU_ι (m + 1))
      have hD_V_anti : Distribution.pushforward ιV D_V = -D_V := LinearMap.ext fun f ↦ by
        have hcomm : SchwartzBruhat.extendByZero hV (SchwartzBruhat.compHomeomorph ιV f) =
            SchwartzBruhat.compHomeomorph ι (SchwartzBruhat.extendByZero hV f) :=
          DFunLike.ext _ _ fun x ↦ by
            rw [SchwartzBruhat.compHomeomorph_apply]
            by_cases hxV : x ∈ V
            · have hιxV : ι x ∈ V := by
                change ι x ∈ U (m + 1); rw [← hU_ι (m + 1)]; exact ⟨x, hxV, rfl⟩
              rw [SchwartzBruhat.extendByZero_apply_of_mem hV _ hxV,
                SchwartzBruhat.extendByZero_apply_of_mem hV _ hιxV,
                SchwartzBruhat.compHomeomorph_apply]; rfl
            · have hιxV : ι x ∉ V := fun hmem ↦
                hxV (by change x ∈ U (m + 1); rw [← hU_ι (m + 1)]; exact ⟨ι x, hmem, hι x⟩)
              rw [SchwartzBruhat.extendByZero_apply_of_notMem hV _ hxV,
                SchwartzBruhat.extendByZero_apply_of_notMem hV _ hιxV]
        change D (SchwartzBruhat.extendByZero hV (SchwartzBruhat.compHomeomorph ιV f)) =
          -D (SchwartzBruhat.extendByZero hV f)
        rw [hcomm]; exact LinearMap.congr_fun hD_anti (SchwartzBruhat.extendByZero hV f)
      have hD_V_van : Distribution.restrictOpen hU' D_V = 0 := LinearMap.ext fun f ↦ by
        let eUV : U m ≃ₜ U' :=
          { toFun := fun x ↦ ⟨⟨x.1, hU_mono m x.2⟩, x.2⟩, invFun := fun x ↦ ⟨x.1.1, x.2⟩
            left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
            continuous_toFun := continuous_subtype_val.subtype_mk _ |>.subtype_mk _
            continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _ }
        have hcomp : SchwartzBruhat.extendByZero hV (SchwartzBruhat.extendByZero hU' f) =
            SchwartzBruhat.extendByZero (hU_open m) (SchwartzBruhat.compHomeomorph eUV f) :=
          DFunLike.ext _ _ fun x ↦ by
            by_cases hxV : x ∈ V
            · rw [SchwartzBruhat.extendByZero_apply_of_mem hV _ hxV]
              by_cases hxU : x ∈ U m
              · rw [SchwartzBruhat.extendByZero_apply_of_mem hU' _ hxU,
                  SchwartzBruhat.extendByZero_apply_of_mem (hU_open m) _ hxU,
                  SchwartzBruhat.compHomeomorph_apply]; rfl
              · rw [SchwartzBruhat.extendByZero_apply_of_notMem hU' _ hxU,
                  SchwartzBruhat.extendByZero_apply_of_notMem (hU_open m) _ hxU]
            · rw [SchwartzBruhat.extendByZero_apply_of_notMem hV _ hxV,
                SchwartzBruhat.extendByZero_apply_of_notMem (hU_open m) _
                  fun h ↦ hxV (hU_mono m h)]
        change D (SchwartzBruhat.extendByZero hV (SchwartzBruhat.extendByZero hU' f)) = 0
        rw [hcomp]; exact LinearMap.congr_fun ihm (SchwartzBruhat.compHomeomorph eUV f)
      obtain ⟨D_Z, hD_Z_eq, -⟩ := existsUnique_of_vanish_open hU' D_V hD_V_van
      let Z : Type _ := ↥U'ᶜ
      have hU'ι : ιV '' U' = U' := by
        ext ⟨x, hxV⟩; simp only [Set.mem_image, Subtype.exists, Set.mem_preimage, U']
        refine ⟨fun ⟨y, _, hyU, hEq⟩ ↦ ?_, fun hxU ↦ ?_⟩
        · have hyEq : ι y = x := congrArg Subtype.val hEq
          rw [← hyEq, ← hU_ι m]; exact ⟨y, hyU, rfl⟩
        · have hιx : ι x ∈ U m := by rw [← hU_ι m]; exact ⟨x, hxU, rfl⟩
          exact ⟨ι x, hU_mono m hιx, hιx, Subtype.ext (hι x)⟩
      have hZι : ιV '' U'ᶜ = U'ᶜ := by
        ext z; simp only [Set.mem_image, Set.mem_compl_iff]
        refine ⟨fun ⟨y, hy, hEq⟩ hy' ↦ hy ?_, fun hz ↦ ⟨ιV.symm z, fun hy ↦ ?_, by simp⟩⟩
        · rw [← hU'ι]; exact ⟨ιV y, hEq ▸ hy', ιV.symm_apply_apply y⟩
        · exact hz (by simpa using (hU'ι ▸ ⟨ιV.symm z, hy, rfl⟩ : ιV (ιV.symm z) ∈ U'))
      let ιZ : Z ≃ₜ Z := restrictSubtypeHomeo ιV (fun z ↦ Subtype.ext (hι z.1)) hZι
      have hD_Z_anti : Distribution.pushforward ιZ D_Z = -D_Z := by
        have hinj : Function.Injective (Distribution.extendClosed (k := F) hU'.isClosed_compl) :=
          fun S₁ S₂ hEq ↦ LinearMap.ext fun g ↦ by
            obtain ⟨f, rfl⟩ := SchwartzBruhat.restrictClosed_surjective hU'.isClosed_compl g
            exact LinearMap.congr_fun hEq f
        apply hinj
        have hpush : extendClosed hU'.isClosed_compl (Distribution.pushforward ιZ D_Z) =
            Distribution.pushforward ιV (extendClosed hU'.isClosed_compl D_Z) :=
          LinearMap.ext fun f ↦ by
            have hcomm : SchwartzBruhat.restrictClosed hU'.isClosed_compl
                (SchwartzBruhat.compHomeomorph ιV f) = SchwartzBruhat.compHomeomorph ιZ
                  (SchwartzBruhat.restrictClosed hU'.isClosed_compl f) :=
                    DFunLike.ext _ _ fun _ ↦ rfl
            simp only [extendClosed_apply, pushforward_apply, hcomm]
        have hneg : extendClosed hU'.isClosed_compl (-D_Z) =
            -extendClosed hU'.isClosed_compl D_Z := LinearMap.ext fun _ ↦ rfl
        rw [hpush, hD_Z_eq, hD_V_anti, ← hD_Z_eq, hneg]
      have hZ_H : ∀ (h : H) {z : V}, z ∈ U'ᶜ → (⟨h • z.1, hU_H (m + 1) h z.2⟩ : V) ∈ U'ᶜ :=
        fun h z hz hz' ↦ hz (show z.1 ∈ U m by simpa only [inv_smul_smul] using hU_H m h⁻¹ hz')
      have hD_Z_eq' :=
        isEquivariant_of_extendClosed hU'.isClosed_compl hZ_H (hD_Z_eq.symm ▸ hD_V_eq)
      let S : ιIdx → Set Z := fun i ↦ {z : Z | z.1.1 ∈ O i}
      have hS_closed : ∀ i : ιIdx, rk i = m → IsClosed (S i) := fun i hi ↦ by
        have heq : S i = {z : Z | z.1.1 ∈ closure (O i)} := by
          ext z; refine ⟨fun hz ↦ subset_closure hz, fun hz ↦ ?_⟩
          obtain ⟨j, hj, hzj⟩ := Set.mem_iUnion₂.mp z.1.2
          have hnot : ¬ rk j < m := fun hlt ↦ z.2 (Set.mem_iUnion₂.mpr ⟨j, hlt, hzj⟩)
          rwa [← hrk_eq j i (hfront j i ⟨z.1.1, hzj, hz⟩)
            ((by omega : rk j = m).trans hi.symm)]
        rw [heq]
        exact isClosed_closure.preimage (continuous_subtype_val.comp continuous_subtype_val)
      have hS_open : ∀ i : ιIdx, rk i = m → IsOpen (S i) := fun i _hi ↦ by
        let s := Finset.univ.filter fun j ↦ rk j = m ∧ j ≠ i
        have hcompl : (S i)ᶜ = ⋃ j ∈ s, S j := by
          ext z; simp only [Set.mem_compl_iff, Set.mem_iUnion, s, Finset.mem_filter,
            Finset.mem_univ, true_and, S, Set.mem_ofPred_eq]
          refine ⟨fun hni ↦ ?_, fun ⟨j, ⟨_, hne⟩, hzj⟩ hzi ↦
            Set.disjoint_left.mp (hdisj hne) hzj hzi⟩
          obtain ⟨j, hj, hzj⟩ := Set.mem_iUnion₂.mp z.1.2
          have hnot : ¬ rk j < m := fun hlt ↦ z.2 (Set.mem_iUnion₂.mpr ⟨j, hlt, hzj⟩)
          exact ⟨j, ⟨by omega, fun heq ↦ hni (heq ▸ hzj)⟩, hzj⟩
        rw [← isClosed_compl_iff, hcompl]
        exact isClosed_biUnion_finset fun j hj ↦ hS_closed j (Finset.mem_filter.mp hj).2.1
      have hS_zero : ∀ i, rk i = m → ∀ (g : SchwartzBruhat Z F),
          Function.support (g : Z → F) ⊆ S i → D_Z g = 0 := fun i hi g hsupp ↦ by
        let eSi : O i ≃ₜ S i :=
          { toFun := fun x ↦ ⟨⟨⟨x.1, Set.mem_iUnion₂.mpr ⟨i, by omega, x.2⟩⟩, fun hxUm ↦ by
              obtain ⟨j, hj, hxj⟩ := Set.mem_iUnion₂.mp hxUm
              exact Set.disjoint_left.mp (hdisj fun heq ↦ by rw [heq] at hi; omega) x.2 hxj⟩, x.2⟩
            invFun := fun z ↦ ⟨z.1.1.1, z.2⟩, left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
            continuous_toFun := ((continuous_subtype_val.subtype_mk _).subtype_mk _).subtype_mk _
            continuous_invFun := ((continuous_subtype_val.comp continuous_subtype_val).comp
              continuous_subtype_val).subtype_mk _ }
        let ext_i : SchwartzBruhat (O i) F →ₗ[F] SchwartzBruhat Z F :=
          (SchwartzBruhat.extendByZero (hS_open i hi)).comp
            (SchwartzBruhat.compHomeomorph eSi.symm).toLinearMap
        let D_i : Distribution (O i) F := D_Z.comp ext_i
        let instMi : MulAction H (O i) := subtypeMulAction (hOH i)
        let instCi : ContinuousConstSMul H (O i) := subtypeContinuousConstSMul (hOH i)
        have hD_i_eq : Distribution.IsEquivariant H χ D_i := fun h f₀ ↦ by
          let instMZ : MulAction H Z := subtypeMulAction hZ_H
          let instCZ : ContinuousConstSMul H Z := subtypeContinuousConstSMul hZ_H
          have hcomm : ext_i (smulPullback h f₀) = smulPullback h (ext_i f₀) :=
            DFunLike.ext _ _ fun z ↦ by
            rw [smulPullback_apply]
            by_cases hz : z ∈ S i
            · change SchwartzBruhat.extendByZero (hS_open i hi)
                  (SchwartzBruhat.compHomeomorph eSi.symm (smulPullback h f₀)) z =
                SchwartzBruhat.extendByZero (hS_open i hi)
                  (SchwartzBruhat.compHomeomorph eSi.symm f₀) (h⁻¹ • z)
              rw [SchwartzBruhat.extendByZero_apply_of_mem (hS_open i hi) _ hz,
                SchwartzBruhat.extendByZero_apply_of_mem (hS_open i hi) _ (hOH i h⁻¹ hz),
                SchwartzBruhat.compHomeomorph_apply, SchwartzBruhat.compHomeomorph_apply,
                smulPullback_apply]; rfl
            · have hinv : h⁻¹ • z ∉ S i := fun hmem ↦ by
                have hmem' : h⁻¹ • z.1.1 ∈ O i := hmem
                exact hz (show z.1.1 ∈ O i by simpa only [smul_inv_smul] using hOH i h hmem')
              change SchwartzBruhat.extendByZero (hS_open i hi) _ z =
                SchwartzBruhat.extendByZero (hS_open i hi) _ (h⁻¹ • z)
              rw [SchwartzBruhat.extendByZero_apply_of_notMem (hS_open i hi) _ hz,
                SchwartzBruhat.extendByZero_apply_of_notMem (hS_open i hi) _ hinv]
          change D_Z (ext_i (smulPullback h f₀)) = (χ h : F) * D_Z (ext_i f₀)
          rw [hcomm]; exact hD_Z_eq' h (ext_i f₀)
        have hD_i_zero : D_i = 0 := by
          rcases hstratum i with hvan_i | ⟨hσ, hinv_i⟩
          · exact hvan_i D_i hD_i_eq
          · let ιi : O i ≃ₜ O i := restrictSubtypeHomeo ι hι (by simpa [hσ] using hOι i)
            have hS_inv : ∀ z : Z, ιZ z ∈ S i ↔ z ∈ S i := fun z ↦
              ⟨(fun hz ↦ by have h1 : ι (ι z.1.1) ∈ ι '' O i := ⟨ι z.1.1, hz, rfl⟩
                            rwa [hι, hOι i, hσ] at h1),
               (fun hz ↦ by have h1 : ι z.1.1 ∈ ι '' O i := ⟨z.1.1, hz, rfl⟩
                            rwa [hOι i, hσ] at h1)⟩
            have hanti_i : Distribution.pushforward ιi D_i = -D_i := LinearMap.ext fun f₀ ↦ by
              have hcomm : ext_i (SchwartzBruhat.compHomeomorph ιi f₀) =
                  SchwartzBruhat.compHomeomorph ιZ (ext_i f₀) := DFunLike.ext _ _ fun z ↦ by
                rw [SchwartzBruhat.compHomeomorph_apply]
                by_cases hz : z ∈ S i
                · change SchwartzBruhat.extendByZero (hS_open i hi)
                      (SchwartzBruhat.compHomeomorph eSi.symm
                        (SchwartzBruhat.compHomeomorph ιi f₀)) z =
                    SchwartzBruhat.extendByZero (hS_open i hi)
                      (SchwartzBruhat.compHomeomorph eSi.symm f₀) (ιZ z)
                  rw [SchwartzBruhat.extendByZero_apply_of_mem (hS_open i hi) _ hz,
                    SchwartzBruhat.extendByZero_apply_of_mem (hS_open i hi) _ ((hS_inv z).mpr hz),
                    SchwartzBruhat.compHomeomorph_apply, SchwartzBruhat.compHomeomorph_apply,
                    SchwartzBruhat.compHomeomorph_apply]; rfl
                · have hιz : ιZ z ∉ S i := fun hmem ↦ hz ((hS_inv z).mp hmem)
                  change SchwartzBruhat.extendByZero (hS_open i hi) _ z =
                    SchwartzBruhat.extendByZero (hS_open i hi) _ (ιZ z)
                  rw [SchwartzBruhat.extendByZero_apply_of_notMem (hS_open i hi) _ hz,
                    SchwartzBruhat.extendByZero_apply_of_notMem (hS_open i hi) _ hιz]
              change D_Z (ext_i (SchwartzBruhat.compHomeomorph ιi f₀)) = -D_Z (ext_i f₀)
              rw [hcomm]; exact LinearMap.congr_fun hD_Z_anti (ext_i f₀)
            rw [hinv_i D_i hD_i_eq] at hanti_i
            exact smul_eq_zero.mp
              (by rw [two_smul]; exact add_eq_zero_iff_eq_neg.mpr hanti_i) |>.resolve_left h2
        let gSi : SchwartzBruhat (S i) F :=
          { toFun := fun s ↦ g s.1
            isLocallyConstant' := g.isLocallyConstant.comp_continuous continuous_subtype_val
            hasCompactSupport' := by
              have hKc : IsCompact (Subtype.val ⁻¹' Function.support (g : Z → F) : Set (S i)) := by
                rw [Topology.IsInducing.subtypeVal.isCompact_iff,
                  Set.image_preimage_eq_iff.mpr (by simpa using hsupp)]
                exact g.isCompact_support
              exact HasCompactSupport.of_support_subset_isCompact hKc fun _ h ↦ h }
        have hg_eq : ext_i (SchwartzBruhat.compHomeomorph eSi gSi) = g :=
          DFunLike.ext _ _ fun z ↦ by
          change SchwartzBruhat.extendByZero (hS_open i hi)
            (SchwartzBruhat.compHomeomorph eSi.symm (SchwartzBruhat.compHomeomorph eSi gSi)) z = g z
          by_cases hz : z ∈ S i
          · rw [SchwartzBruhat.extendByZero_apply_of_mem (hS_open i hi) _ hz,
              SchwartzBruhat.compHomeomorph_apply, SchwartzBruhat.compHomeomorph_apply]; rfl
          · rw [SchwartzBruhat.extendByZero_apply_of_notMem (hS_open i hi) _ hz]
            exact (Function.notMem_support.mp fun h ↦ hz (hsupp h)).symm
        rw [← hg_eq]; exact LinearMap.congr_fun hD_i_zero (SchwartzBruhat.compHomeomorph eSi gSi)
      have hD_Z_zero : D_Z = 0 := LinearMap.ext fun g ↦ by
        let g_piece : ιIdx → SchwartzBruhat Z F := fun i ↦
          if hi : rk i = m then
            { toFun := fun z ↦ if z ∈ S i then g z else 0
              isLocallyConstant' := by
                rw [IsLocallyConstant.iff_eventually_eq]; intro z
                by_cases hz : z ∈ S i
                · filter_upwards [(hS_open i hi).mem_nhds hz,
                    (g.isLocallyConstant {g z}).mem_nhds rfl] with y hyS hyG
                  simp only [hz, hyS, ↓reduceIte]; exact hyG
                · filter_upwards [(hS_closed i hi).isOpen_compl.mem_nhds hz] with y hyS
                  have hy' : y ∉ S i := hyS
                  simp only [hz, hy', ↓reduceIte]
              hasCompactSupport' := HasCompactSupport.of_support_subset_isCompact
                g.isCompact_support fun z hz ↦ by_contra fun hnot ↦
                  hz (by simp [Function.notMem_support.mp hnot]) }
          else 0
        have hg_sum : g = ∑ i : ιIdx, g_piece i := DFunLike.ext _ _ fun z ↦ by
          rw [SchwartzBruhat.coe_finset_sum_apply]
          obtain ⟨i₀, hi₀_lt, hzi₀⟩ := Set.mem_iUnion₂.mp z.1.2
          have hnot_m : ¬ rk i₀ < m := fun hlt ↦ z.2 (Set.mem_iUnion₂.mpr ⟨i₀, hlt, hzi₀⟩)
          have hi₀ : rk i₀ = m := by omega
          rw [Finset.sum_eq_single i₀ (fun j _ hne' ↦ ?_) (fun h ↦ absurd (Finset.mem_univ i₀) h)]
          · simp [g_piece, hi₀, S, hzi₀]
          · by_cases hj : rk j = m
            · have hnot : z ∉ S j := fun hzj ↦ Set.disjoint_left.mp (hdisj hne') hzj hzi₀
              simp [g_piece, hj, hnot]
            · simp [g_piece, hj]
        rw [hg_sum, map_sum]; refine Finset.sum_eq_zero fun i _ ↦ ?_
        by_cases hi : rk i = m
        · exact hS_zero i hi (g_piece i) fun z hz ↦
            by_contra fun hnot ↦ hz (by simp [g_piece, hi, hnot])
        · simp [g_piece, hi]
      have hext0 : extendClosed hU'.isClosed_compl (0 : Distribution Z F) = 0 :=
        LinearMap.ext fun _ ↦ rfl
      rw [hD_Z_zero, hext0] at hD_Z_eq; exact hD_Z_eq.symm
  have hUm_univ : U (Fintype.card ιIdx + 1) = Set.univ := by
    ext x; simp only [Set.mem_univ, iff_true, Set.mem_iUnion, exists_prop, U]
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hcover.symm ▸ Set.mem_univ x)
    have hle : rk i ≤ Fintype.card ιIdx := by
      simpa using (Finset.card_filter_le (Finset.univ : Finset ιIdx) fun j ↦ O i ⊆ closure (O j))
    exact ⟨i, by omega, hi⟩
  have hvan_all := hvan (Fintype.card ιIdx + 1)
  refine sub_eq_zero.mp (LinearMap.ext fun f ↦ ?_)
  let fU : SchwartzBruhat (U (Fintype.card ιIdx + 1)) F :=
    { toFun := f ∘ Subtype.val
      isLocallyConstant' := f.isLocallyConstant.comp_continuous continuous_subtype_val
      hasCompactSupport' := by
        have hKc : IsCompact (Subtype.val ⁻¹' Function.support (f : X → F) :
            Set (U (Fintype.card ιIdx + 1))) := by
          rw [Topology.IsInducing.subtypeVal.isCompact_iff,
            Set.image_preimage_eq_iff.mpr (by simp [hUm_univ])]
          exact f.isCompact_support
        exact HasCompactSupport.of_support_subset_isCompact hKc fun _ h ↦ h }
  have hf_ext : SchwartzBruhat.extendByZero (hU_open (Fintype.card ιIdx + 1)) fU = f :=
    DFunLike.ext _ _ fun x ↦ SchwartzBruhat.extendByZero_apply_of_mem
      (hU_open (Fintype.card ιIdx + 1)) fU (by rw [hUm_univ]; exact Set.mem_univ x)
  rw [← hf_ext]; exact LinearMap.congr_fun hvan_all fU

end StratificationTheorem

end Distribution

section SanityExamples

private example : ∃ f : SchwartzBruhat (Fin 2) ℚ, f 0 = 1 ∧ f 1 = 0 := by
  let _ : TopologicalSpace (Fin 2) := ⊥; let _ : DiscreteTopology (Fin 2) := ⟨rfl⟩
  exact ⟨⟨fun i ↦ if i = 0 then 1 else 0, IsLocallyConstant.of_discrete _,
    HasCompactSupport.of_support_subset_isCompact (Set.toFinite _).isCompact
      fun _ _ ↦ Set.mem_univ _⟩, rfl, rfl⟩

private example : let _ : TopologicalSpace (Fin 2) := ⊥
    let ι : Fin 2 ≃ₜ Fin 2 := (Equiv.swap (0 : Fin 2) 1).toHomeomorphOfDiscrete
    ∀ T : Distribution (Fin 2) ℚ,
      @Distribution.IsEquivariant (Fin 2) ℚ ⊥ _ (Equiv.Perm (Fin 2)) _ _
        (@ContinuousConstSMul.mk _ _ _ _ fun _ ↦ continuous_bot) 1 T →
      Distribution.pushforward ι T = T := by
  intro _ ι T hT
  let instD : DiscreteTopology (Fin 2) := ⟨rfl⟩
  let instC : ContinuousConstSMul (Equiv.Perm (Fin 2)) (Fin 2) := ⟨fun _ ↦ continuous_bot⟩
  refine Distribution.pushforward_eq_self_of_stratification (F := ℚ) (by norm_num)
    (1 : Equiv.Perm (Fin 2) →* ℚˣ) ι (fun x ↦ Equiv.swap_apply_self 0 1 x) (MulEquiv.refl _)
    (fun h x ↦ by fin_cases h <;> fin_cases x <;> rfl) (fun _ ↦ rfl) (fun (_ : Unit) ↦ Set.univ)
    (fun i j hij ↦ absurd (Subsingleton.elim i j) hij) (Set.iUnion_const Set.univ)
    (fun _ ↦ ⟨0, trivial⟩) (fun _ ↦ isClosed_univ.isLocallyClosed)
    (fun _ _ _ ↦ (Set.subset_univ _).trans subset_closure) (fun _ _ _ _ ↦ trivial)
    1 (fun _ ↦ by simp [ι]) (fun _ ↦ Or.inr ⟨rfl, fun D hD ↦ LinearMap.ext fun f ↦ by
      let instMU : MulAction (Equiv.Perm (Fin 2)) (↑(Set.univ : Set (Fin 2))) :=
        Distribution.subtypeMulAction (fun _ _ _ ↦ trivial)
      let instCU : ContinuousConstSMul (Equiv.Perm (Fin 2)) (↑(Set.univ : Set (Fin 2))) :=
        Distribution.subtypeContinuousConstSMul (fun _ _ _ ↦ trivial)
      have hswap : SchwartzBruhat.compHomeomorph (Distribution.restrictSubtypeHomeo ι
          (fun x ↦ Equiv.swap_apply_self 0 1 x) (by simp [ι])) f =
          Distribution.smulPullback (Equiv.swap (0 : Fin 2) 1) f := DFunLike.ext _ _ fun x ↦ by
        simp [SchwartzBruhat.compHomeomorph_apply, Distribution.restrictSubtypeHomeo, ι]; rfl
      rw [Distribution.pushforward_apply, hswap, hD (Equiv.swap 0 1) f, MonoidHom.one_apply,
        Units.val_one, one_mul]⟩) T hT

end SanityExamples

end PaperLib.RepresentationTheory.Padic.GelfandKazhdanWhittaker
