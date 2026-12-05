/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Mathlib.NumberTheory.NumberField.AdeleRing
public import Mathlib.Topology.Algebra.Module.LocallyConvex
public import Mathlib.Topology.LocallyConstant.Basic
public import TauCeti.Analysis.LocallyConvex.FinalTopology
public import TauCeti.NumberTheory.NumberField.Global.Adeles.Basic
public import TauCeti.NumberTheory.NumberField.Global.Ideles.Basic

import Mathlib.RingTheory.FractionalIdeal.Inverse
import Mathlib.Topology.Algebra.Group.Pointwise
import Mathlib.Topology.Compactness.Compact
import TauCeti.NumberTheory.NumberField.Global.Adeles.LocallyCompact
import TauCeti.RingTheory.DedekindDomain.AdicValuation.ValuativeRel
import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.Basic
import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.LocallyCompact

/-!
# Global Adelic Schwartz–Bruhat Space and Locally Convex Topology

This module constructs the canonical global Schwartz–Bruhat space $\mathcal{S}(\mathbb{A}_K)$ of a
number field $K$ together with its Hausdorff locally convex topology:

1. **Compact sets in $\mathbb{A}_K^f$ and congruence subgroups**: Every compact subset
   $M \subseteq \mathbb{A}_K^f$ has a uniform nonzero algebraic-integer denominator $b \in
   \mathcal{O}_K \setminus \{0\}$ such that $b \cdot M \subseteq \widehat{\mathcal{O}}_K$;
   consequently every global element $\xi \in K$ with $\xi_f \in M$ lies in the invertible
   fractional ideal $J = b^{-1} \mathcal{O}_K$, whose archimedean image is Mathlib's discrete
   Minkowski lattice `NumberField.mixedEmbedding.idealLattice K J`. We also define basic
   open-compact congruence subgroups `finiteCongruenceSubgroup K I n` forming a neighborhood basis
   of $0$ in $\mathbb{A}_K^f$.
2. **Finite Schwartz–Bruhat functions** (`FiniteSchwartzBruhat K`): Locally constant compactly
   supported functions $\phi : \mathbb{A}_K^f \to \mathbb{C}$, equipped with indicator functions
   of compact open sets, invariance under a congruence subgroup, finite decomposition into coset
   indicators, and right-multiplicative pullback by finite ideles.
3. **Global Schwartz–Bruhat space** (`SchwartzBruhat K`): The $\mathbb{C}$-subspace of functions
   $\mathbb{A}_K \to \mathbb{C}$ spanned by pure tensors $f_\infty \otimes \phi$ with
   $f_\infty \in \mathcal{S}(\mathbb{R}^{r_1} \times \mathbb{C}^{r_2}, \mathbb{C})$ and
   $\phi \in \mathcal{S}(\mathbb{A}_K^f)$. We establish the intrinsic Bruhat characterization
   (locally constant in the finite variable, compact finite support, archimedean Schwartz slices)
   and the canonical $\mathbb{C}$-linear isomorphism
   `SchwartzBruhat.tensorEquiv : 𝓢(mixedSpace K, ℂ) ⊗[ℂ] FiniteSchwartzBruhat K ≃ₗ[ℂ]
   SchwartzBruhat K`.
4. **Hausdorff locally convex topology**: Equipped via `TauCeti.finalLocallyConvexTopology` from
   the family $\{f_\infty \mapsto f_\infty \otimes \phi\}_{\phi \in \mathcal{S}(\mathbb{A}_K^f)}$,
   giving `IsTopologicalAddGroup`, `ContinuousSMul ℝ`, `LocallyConvexSpace ℝ`, `ContinuousSMul ℂ`,
   and `T2Space` (separated by continuous archimedean slices `archSliceCLM`), along with universal
   lifting `liftArchCLM` of continuous linear operators on archimedean Schwartz space and
   continuous idele pullback `idelePullbackCLM`.

## Main declarations

* `NumberField.AdelicTheta.finiteCongruenceSubgroup`,
  `NumberField.AdelicTheta.exists_nonZeroDivisor_mul_mem_integralAdeles_of_isCompact`,
  `NumberField.AdelicTheta.exists_fractionalIdeal_of_isCompact_finiteAdele`,
  `NumberField.AdelicTheta.exists_idealLattice_of_isCompact_finiteAdele`
* `NumberField.AdelicTheta.FiniteSchwartzBruhat`,
  `NumberField.AdelicTheta.FiniteSchwartzBruhat.indicatorOfIsCompactIsOpen`,
  `NumberField.AdelicTheta.FiniteSchwartzBruhat.integralAdelesIndicator`,
  `NumberField.AdelicTheta.FiniteSchwartzBruhat.exists_congruenceSubgroup_invariant`,
  `NumberField.AdelicTheta.FiniteSchwartzBruhat.exists_finset_sum_coset_indicator`,
  `NumberField.AdelicTheta.FiniteSchwartzBruhat.mulPullback`
* `NumberField.AdelicTheta.SchwartzBruhat`,
  `NumberField.AdelicTheta.SchwartzBruhat.pureTensor`,
  `NumberField.AdelicTheta.SchwartzBruhat.archSlice`,
  `NumberField.AdelicTheta.SchwartzBruhat.mem_schwartzBruhatSubmodule_iff`,
  `NumberField.AdelicTheta.SchwartzBruhat.tensorEquiv`,
  `NumberField.AdelicTheta.SchwartzBruhat.archSliceCLM`,
  `NumberField.AdelicTheta.SchwartzBruhat.liftArchCLM`,
  `NumberField.AdelicTheta.SchwartzBruhat.idelePullbackCLM`
-/

public section

noncomputable section

open Filter IsDedekindDomain NumberField NumberField.mixedEmbedding Set
  TauCeti.GlobalNumberFields Topology
open scoped nonZeroDivisors Pointwise SchwartzMap TensorProduct WithZero

namespace NumberField.AdelicTheta

attribute [local instance] Classical.propDecidable

variable {K : Type*} [Field K] [NumberField K]

/-! ### Basic congruence subgroups and compact-set denominators in `FiniteAdeleRing (𝓞 K) K` -/

section FiniteAdeleCompact

variable (K) in
/-- Basic open compact congruence additive subgroup of `FiniteAdeleRing (𝓞 K) K`: finite adeles
integral at every place and of `v`-adic valuation at most `exp (-n v)` for `v ∈ I`. -/
def finiteCongruenceSubgroup (I : Finset (HeightOneSpectrum (𝓞 K)))
    (n : HeightOneSpectrum (𝓞 K) → ℕ) : AddSubgroup (FiniteAdeleRing (𝓞 K) K) where
  carrier := {a | a ∈ FiniteAdeleRing.integralAdeles (𝓞 K) K ∧
    ∀ v ∈ I, Valued.v (a v) ≤ WithZero.exp (-(n v : ℤ))}
  zero_mem' := ⟨(FiniteAdeleRing.integralAdeles (𝓞 K) K).zero_mem, fun v _ ↦ by simp⟩
  add_mem' {a b} ha hb :=
    ⟨(FiniteAdeleRing.integralAdeles (𝓞 K) K).add_mem ha.1 hb.1, fun v hv ↦ by
      rw [FiniteAdeleRing.add_apply]
      exact (Valuation.map_add_le_max' _ _ _).trans (max_le (ha.2 v hv) (hb.2 v hv))⟩
  neg_mem' {a} ha :=
    ⟨(FiniteAdeleRing.integralAdeles (𝓞 K) K).neg_mem ha.1, fun v hv ↦ by
      have hneg : (-a) v = -(a v) := rfl
      rw [hneg, Valuation.map_neg]
      exact ha.2 v hv⟩

/-- Membership criterion for `finiteCongruenceSubgroup K I n`. -/
@[simp]
theorem mem_finiteCongruenceSubgroup_iff {I : Finset (HeightOneSpectrum (𝓞 K))}
    {n : HeightOneSpectrum (𝓞 K) → ℕ} {a : FiniteAdeleRing (𝓞 K) K} :
    a ∈ finiteCongruenceSubgroup K I n ↔
      a ∈ FiniteAdeleRing.integralAdeles (𝓞 K) K ∧
        ∀ v ∈ I, Valued.v (a v) ≤ WithZero.exp (-(n v : ℤ)) :=
  Iff.rfl

/-- Every `finiteCongruenceSubgroup K I n` is open in `FiniteAdeleRing (𝓞 K) K`. -/
theorem isOpen_finiteCongruenceSubgroup (I : Finset (HeightOneSpectrum (𝓞 K)))
    (n : HeightOneSpectrum (𝓞 K) → ℕ) :
    IsOpen (finiteCongruenceSubgroup K I n : Set (FiniteAdeleRing (𝓞 K) K)) := by
  have heq : (finiteCongruenceSubgroup K I n : Set (FiniteAdeleRing (𝓞 K) K)) =
      (FiniteAdeleRing.integralAdeles (𝓞 K) K : Set (FiniteAdeleRing (𝓞 K) K)) ∩
        ⋂ v ∈ I, {a : FiniteAdeleRing (𝓞 K) K |
          Valued.v (a v) ≤ WithZero.exp (-(n v : ℤ))} := by
    ext a
    simp
  rw [heq]
  refine (FiniteAdeleRing.isOpen_integralAdeles (𝓞 K) K).inter ?_
  refine isOpen_biInter_finset fun v _ ↦ ?_
  exact (v.isOpen_setOf_valued_le (K := K) WithZero.exp_ne_zero).preimage
    (RestrictedProduct.continuous_eval v)

/-- Every `finiteCongruenceSubgroup K I n` is closed in `FiniteAdeleRing (𝓞 K) K`. -/
theorem isClosed_finiteCongruenceSubgroup (I : Finset (HeightOneSpectrum (𝓞 K)))
    (n : HeightOneSpectrum (𝓞 K) → ℕ) :
    IsClosed (finiteCongruenceSubgroup K I n : Set (FiniteAdeleRing (𝓞 K) K)) :=
  AddSubgroup.isClosed_of_isOpen _ (isOpen_finiteCongruenceSubgroup I n)

/-- Every `finiteCongruenceSubgroup K I n` is compact in `FiniteAdeleRing (𝓞 K) K`. -/
theorem isCompact_finiteCongruenceSubgroup (I : Finset (HeightOneSpectrum (𝓞 K)))
    (n : HeightOneSpectrum (𝓞 K) → ℕ) :
    IsCompact (finiteCongruenceSubgroup K I n : Set (FiniteAdeleRing (𝓞 K) K)) := by
  have _ (v : HeightOneSpectrum (𝓞 K)) : IsNonarchimedeanLocalField (v.adicCompletion K) :=
    inferInstance
  exact (FiniteAdeleRing.isCompact_integralAdeles (R := 𝓞 K) (K := K)).of_isClosed_subset
    (isClosed_finiteCongruenceSubgroup I n) (fun _ ha ↦ ha.1)

/-- Neighborhood basis of `0` in `FiniteAdeleRing (𝓞 K) K` by congruence subgroups. -/
theorem exists_finiteCongruenceSubgroup_subset_of_mem_nhds_zero
    {U : Set (FiniteAdeleRing (𝓞 K) K)} (hU : U ∈ 𝓝 (0 : FiniteAdeleRing (𝓞 K) K)) :
    ∃ (I : Finset (HeightOneSpectrum (𝓞 K))) (n : HeightOneSpectrum (𝓞 K) → ℕ),
      (finiteCongruenceSubgroup K I n : Set (FiniteAdeleRing (𝓞 K) K)) ⊆ U := by
  obtain ⟨I, n, hIn⟩ := FiniteAdeleRing.exists_finset_forall_mem_of_mem_nhds_zero hU
  exact ⟨I, n, fun a ha ↦ hIn a ha.1 ha.2⟩

/-- Every compact subset `M ⊆ FiniteAdeleRing (𝓞 K) K` has a uniform nonzero denominator
`b ∈ (𝓞 K)⁰` such that `a * algebraMap (𝓞 K) _ b ∈ integralAdeles` for all `a ∈ M`. -/
theorem exists_nonZeroDivisor_mul_mem_integralAdeles_of_isCompact
    {M : Set (FiniteAdeleRing (𝓞 K) K)} (hM : IsCompact M) :
    ∃ b ∈ (𝓞 K)⁰, ∀ a ∈ M,
      a * algebraMap (𝓞 K) (FiniteAdeleRing (𝓞 K) K) b ∈
        FiniteAdeleRing.integralAdeles (𝓞 K) K := by
  classical
  let O : Set (FiniteAdeleRing (𝓞 K) K) := FiniteAdeleRing.integralAdeles (𝓞 K) K
  have hO_open : IsOpen O := FiniteAdeleRing.isOpen_integralAdeles (𝓞 K) K
  have hcover : M ⊆ ⋃ x ∈ M, (fun y ↦ y - x) ⁻¹' O := by
    intro x hx
    exact Set.mem_biUnion hx (by simp [O])
  obtain ⟨tSet, _, htFin, htsub⟩ := hM.elim_finite_subcover_image
    (fun x _ ↦ hO_open.preimage (continuous_id.sub continuous_const)) hcover
  let t : Finset (FiniteAdeleRing (𝓞 K) K) := htFin.toFinset
  choose d hd0 hd using fun x : FiniteAdeleRing (𝓞 K) K ↦
    FiniteAdeleRing.mul_nonZeroDivisor_mem_integralAdeles (R := 𝓞 K) (K := K) x
  refine ⟨∏ x ∈ t, d x, prod_mem fun x _ ↦ hd0 x, fun a ha ↦ ?_⟩
  obtain ⟨x, hx_set, hax⟩ := Set.mem_iUnion₂.mp (htsub ha)
  have hx_mem : x ∈ t := htFin.mem_toFinset.mpr hx_set
  have hax_mem : a - x ∈ FiniteAdeleRing.integralAdeles (𝓞 K) K := hax
  have hb_int : algebraMap (𝓞 K) (FiniteAdeleRing (𝓞 K) K) (∏ y ∈ t, d y) ∈
      FiniteAdeleRing.integralAdeles (𝓞 K) K :=
    (FiniteAdeleRing.integralAdeles (𝓞 K) K).algebraMap_mem _
  have hxd : x * algebraMap (𝓞 K) (FiniteAdeleRing (𝓞 K) K) (∏ y ∈ t, d y) ∈
      FiniteAdeleRing.integralAdeles (𝓞 K) K := by
    rw [← Finset.mul_prod_erase t d hx_mem, map_mul, ← mul_assoc]
    exact (FiniteAdeleRing.integralAdeles (𝓞 K) K).mul_mem (hd x)
      ((FiniteAdeleRing.integralAdeles (𝓞 K) K).algebraMap_mem _)
  have hdecomp : a * algebraMap (𝓞 K) (FiniteAdeleRing (𝓞 K) K) (∏ y ∈ t, d y) =
      (a - x) * algebraMap (𝓞 K) (FiniteAdeleRing (𝓞 K) K) (∏ y ∈ t, d y) +
        x * algebraMap (𝓞 K) (FiniteAdeleRing (𝓞 K) K) (∏ y ∈ t, d y) := by ring
  rw [hdecomp]
  exact (FiniteAdeleRing.integralAdeles (𝓞 K) K).add_mem
    ((FiniteAdeleRing.integralAdeles (𝓞 K) K).mul_mem hax_mem hb_int) hxd

/-- Every compact subset `M ⊆ FiniteAdeleRing (𝓞 K) K` yields an invertible fractional ideal `J`
containing every global element `ξ : K` whose finite adele image lies in `M`. -/
theorem exists_fractionalIdeal_of_isCompact_finiteAdele
    {M : Set (FiniteAdeleRing (𝓞 K) K)} (hM : IsCompact M) :
    ∃ J : (FractionalIdeal (𝓞 K)⁰ K)ˣ,
      ∀ ξ : K, algebraMap K (FiniteAdeleRing (𝓞 K) K) ξ ∈ M →
        ξ ∈ (J : FractionalIdeal (𝓞 K)⁰ K) := by
  obtain ⟨b, hb0, hb⟩ := exists_nonZeroDivisor_mul_mem_integralAdeles_of_isCompact hM
  have hbK : algebraMap (𝓞 K) K b ≠ 0 :=
    IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hb0
  let J : (FractionalIdeal (𝓞 K)⁰ K)ˣ :=
    { val := FractionalIdeal.spanSingleton (𝓞 K)⁰ (algebraMap (𝓞 K) K b)⁻¹
      inv := FractionalIdeal.spanSingleton (𝓞 K)⁰ (algebraMap (𝓞 K) K b)
      val_inv := by
        rw [← FractionalIdeal.spanSingleton_inv, FractionalIdeal.spanSingleton_inv_mul K hbK]
      inv_val := by
        rw [← FractionalIdeal.spanSingleton_inv, FractionalIdeal.spanSingleton_mul_inv K hbK] }
  refine ⟨J, fun ξ hξ ↦ ?_⟩
  have hmul : algebraMap K (FiniteAdeleRing (𝓞 K) K) (ξ * algebraMap (𝓞 K) K b) ∈
      FiniteAdeleRing.integralAdeles (𝓞 K) K := by
    rw [map_mul, ← IsScalarTower.algebraMap_apply (𝓞 K) K (FiniteAdeleRing (𝓞 K) K)]
    exact hb _ hξ
  obtain ⟨r, hr⟩ := (FiniteAdeleRing.algebraMap_mem_integralAdeles_iff (R := 𝓞 K) _).mp hmul
  rw [show (J : FractionalIdeal (𝓞 K)⁰ K) =
      FractionalIdeal.spanSingleton (𝓞 K)⁰ (algebraMap (𝓞 K) K b)⁻¹ from rfl,
    FractionalIdeal.mem_spanSingleton]
  refine ⟨r, ?_⟩
  rw [Algebra.smul_def, hr, mul_assoc, mul_inv_cancel₀ hbK, mul_one]

/-- Every compact subset `M ⊆ FiniteAdeleRing (𝓞 K) K` yields an invertible fractional ideal `J`
such that `mixedEmbedding K ξ ∈ mixedEmbedding.idealLattice K J` whenever the finite adele image
of `ξ : K` lies in `M`. -/
theorem exists_idealLattice_of_isCompact_finiteAdele
    {M : Set (FiniteAdeleRing (𝓞 K) K)} (hM : IsCompact M) :
    ∃ J : (FractionalIdeal (𝓞 K)⁰ K)ˣ,
      ∀ ξ : K, algebraMap K (FiniteAdeleRing (𝓞 K) K) ξ ∈ M →
        mixedEmbedding K ξ ∈ mixedEmbedding.idealLattice K J := by
  obtain ⟨J, hJ⟩ := exists_fractionalIdeal_of_isCompact_finiteAdele hM
  exact ⟨J, fun ξ hξ ↦ (mixedEmbedding.mem_idealLattice K J).mpr ⟨ξ, hJ ξ hξ, rfl⟩⟩

end FiniteAdeleCompact

/-! ### Finite Schwartz–Bruhat functions on `FiniteAdeleRing (𝓞 K) K` -/

section FiniteSchwartzBruhatSection

/-- Helper: given a finite cover by cosets of an additive subgroup `H`, extract a finite set of
representatives lying in pairwise distinct `H`-cosets whose cosets cover the same union. -/
private lemma exists_disjoint_coset_reps {G : Type*} [AddCommGroup G] (H : AddSubgroup G)
    (u : Finset G) :
    ∃ s : Finset G,
      (∀ a ∈ s, ∀ b ∈ s, a ≠ b → a - b ∉ H) ∧
      (⋃ a ∈ u, (fun y ↦ y - a) ⁻¹' (H : Set G)) ⊆
        ⋃ a ∈ s, (fun y ↦ y - a) ⁻¹' (H : Set G) := by
  classical
  induction u using Finset.induction_on with
  | empty =>
    exact ⟨∅, by simp, by simp⟩
  | insert a u' _ ih =>
    obtain ⟨s, hs_disj, hs_sub⟩ := ih
    by_cases hmem : ∃ b ∈ s, a - b ∈ H
    · refine ⟨s, hs_disj, ?_⟩
      intro y hy
      simp only [Finset.mem_insert, Set.mem_iUnion, exists_prop] at hy ⊢
      rcases hy with ⟨c, rfl | hc, hcy⟩
      · obtain ⟨b, hbs, hab⟩ := hmem
        refine ⟨b, hbs, ?_⟩
        have hadd : (y - c) + (c - b) ∈ H := H.add_mem hcy hab
        simpa [sub_add_sub_cancel] using hadd
      · obtain ⟨b, hbs, hby⟩ := Set.mem_iUnion₂.mp (hs_sub (Set.mem_biUnion hc hcy))
        exact ⟨b, hbs, hby⟩
    · push Not at hmem
      refine ⟨insert a s, ?_, ?_⟩
      · intro x hx y hy hxy
        rcases Finset.mem_insert.mp hx with rfl | hx' <;>
          rcases Finset.mem_insert.mp hy with rfl | hy'
        · exact (hxy rfl).elim
        · exact hmem y hy'
        · intro h
          exact hmem x hx' (by simpa [neg_sub] using H.neg_mem h)
        · exact hs_disj x hx' y hy' hxy
      · intro y hy
        simp only [Finset.mem_insert, Set.mem_iUnion, exists_prop] at hy ⊢
        rcases hy with ⟨c, rfl | hc, hcy⟩
        · exact ⟨c, Or.inl rfl, hcy⟩
        · obtain ⟨b, hbs, hby⟩ := Set.mem_iUnion₂.mp (hs_sub (Set.mem_biUnion hc hcy))
          exact ⟨b, Or.inr hbs, hby⟩

/-- Translating a congruence subgroup gives an open set. -/
theorem isOpen_coset_finiteCongruenceSubgroup (I : Finset (HeightOneSpectrum (𝓞 K)))
    (n : HeightOneSpectrum (𝓞 K) → ℕ) (a : FiniteAdeleRing (𝓞 K) K) :
    IsOpen ((a + ·) ''
      (finiteCongruenceSubgroup K I n : Set (FiniteAdeleRing (𝓞 K) K))) := by
  have heq : ((a + ·) ''
      (finiteCongruenceSubgroup K I n : Set (FiniteAdeleRing (𝓞 K) K))) =
      (fun y ↦ y - a) ⁻¹'
        (finiteCongruenceSubgroup K I n : Set (FiniteAdeleRing (𝓞 K) K)) := by
    ext y
    constructor
    · rintro ⟨h, hh, rfl⟩
      simpa using hh
    · intro hy
      exact ⟨y - a, hy, add_sub_cancel a y⟩
  rw [heq]
  exact (isOpen_finiteCongruenceSubgroup (K := K) I n).preimage
    (continuous_id.sub continuous_const)

variable (K) in
/-- A finite Schwartz–Bruhat function on `FiniteAdeleRing (𝓞 K) K`: a locally constant,
compactly supported complex-valued function on the finite adeles. -/
structure FiniteSchwartzBruhat where
  /-- Underlying function `FiniteAdeleRing (𝓞 K) K → ℂ`. -/
  toFun : FiniteAdeleRing (𝓞 K) K → ℂ
  /-- Local constancy on the finite adele ring. -/
  isLocallyConstant' : IsLocallyConstant toFun
  /-- Compactness of topological support. -/
  hasCompactSupport' : HasCompactSupport toFun

namespace FiniteSchwartzBruhat

instance : FunLike (FiniteSchwartzBruhat K) (FiniteAdeleRing (𝓞 K) K) ℂ where
  coe := FiniteSchwartzBruhat.toFun
  coe_injective f g h := by
    cases f
    cases g
    congr

/-- Extensionality for `FiniteSchwartzBruhat K`. -/
@[ext]
theorem ext {φ ψ : FiniteSchwartzBruhat K} (h : ∀ x, φ x = ψ x) : φ = ψ :=
  DFunLike.ext _ _ h

/-- Every finite Schwartz–Bruhat function is locally constant. -/
theorem isLocallyConstant (φ : FiniteSchwartzBruhat K) : IsLocallyConstant φ :=
  φ.isLocallyConstant'

/-- Every finite Schwartz–Bruhat function is continuous. -/
@[continuity, fun_prop]
theorem continuous (φ : FiniteSchwartzBruhat K) : Continuous φ :=
  φ.isLocallyConstant.continuous

/-- Every finite Schwartz–Bruhat function has compact support. -/
theorem hasCompactSupport (φ : FiniteSchwartzBruhat K) : HasCompactSupport φ :=
  φ.hasCompactSupport'

instance : Zero (FiniteSchwartzBruhat K) where
  zero := ⟨0, IsLocallyConstant.const 0, HasCompactSupport.zero⟩

instance : Add (FiniteSchwartzBruhat K) where
  add φ ψ := ⟨φ + ψ, φ.isLocallyConstant.add ψ.isLocallyConstant,
    φ.hasCompactSupport.add ψ.hasCompactSupport⟩

instance : Neg (FiniteSchwartzBruhat K) where
  neg φ := ⟨-φ, φ.isLocallyConstant.neg, φ.hasCompactSupport.neg⟩

instance : Sub (FiniteSchwartzBruhat K) where
  sub φ ψ := ⟨φ - ψ, φ.isLocallyConstant.sub ψ.isLocallyConstant,
    φ.hasCompactSupport.sub ψ.hasCompactSupport⟩

instance : SMul ℂ (FiniteSchwartzBruhat K) where
  smul c φ := ⟨c • ⇑φ, φ.isLocallyConstant.comp (c • ·),
    φ.hasCompactSupport.smul_left⟩

instance : SMul ℝ (FiniteSchwartzBruhat K) where
  smul c φ := ⟨c • ⇑φ, φ.isLocallyConstant.comp (c • ·),
    φ.hasCompactSupport.smul_left⟩

@[simp] theorem zero_apply (x : FiniteAdeleRing (𝓞 K) K) :
    (0 : FiniteSchwartzBruhat K) x = 0 := by rfl

@[simp] theorem add_apply (φ ψ : FiniteSchwartzBruhat K) (x : FiniteAdeleRing (𝓞 K) K) :
    (φ + ψ) x = φ x + ψ x := by rfl

@[simp] theorem neg_apply (φ : FiniteSchwartzBruhat K) (x : FiniteAdeleRing (𝓞 K) K) :
    (-φ) x = -φ x := by rfl

@[simp] theorem sub_apply (φ ψ : FiniteSchwartzBruhat K) (x : FiniteAdeleRing (𝓞 K) K) :
    (φ - ψ) x = φ x - ψ x := by rfl

@[simp] theorem smul_apply (c : ℂ) (φ : FiniteSchwartzBruhat K) (x : FiniteAdeleRing (𝓞 K) K) :
    (c • φ) x = c * φ x := by rfl

@[simp] theorem real_smul_apply (c : ℝ) (φ : FiniteSchwartzBruhat K)
    (x : FiniteAdeleRing (𝓞 K) K) :
    (c • φ) x = (c : ℂ) * φ x := by
  change c • φ x = (c : ℂ) * φ x
  exact Complex.real_smul

instance : AddCommGroup (FiniteSchwartzBruhat K) where
  add_assoc φ ψ χ := ext fun x ↦ add_assoc (φ x) (ψ x) (χ x)
  zero_add φ := ext fun x ↦ zero_add (φ x)
  add_zero φ := ext fun x ↦ add_zero (φ x)
  neg_add_cancel φ := ext fun x ↦ neg_add_cancel (φ x)
  add_comm φ ψ := ext fun x ↦ add_comm (φ x) (ψ x)
  sub_eq_add_neg φ ψ := ext fun x ↦ sub_eq_add_neg (φ x) (ψ x)
  nsmul := nsmulRec
  zsmul := zsmulRec

instance : Module ℂ (FiniteSchwartzBruhat K) where
  one_smul φ := ext fun x ↦ one_mul (φ x)
  mul_smul c d φ := ext fun x ↦ mul_assoc c d (φ x)
  smul_zero c := ext fun _ ↦ mul_zero c
  smul_add c φ ψ := ext fun x ↦ mul_add c (φ x) (ψ x)
  add_smul c d φ := ext fun x ↦ add_mul c d (φ x)
  zero_smul φ := ext fun x ↦ zero_mul (φ x)

instance : Module ℝ (FiniteSchwartzBruhat K) where
  one_smul φ := ext fun x ↦ by simp
  mul_smul c d φ := ext fun x ↦ by simp [mul_assoc]
  smul_zero c := ext fun x ↦ by simp
  smul_add c φ ψ := ext fun x ↦ by simp
  add_smul c d φ := ext fun x ↦ by simp [add_mul]
  zero_smul φ := ext fun x ↦ by simp

instance : IsScalarTower ℝ ℂ (FiniteSchwartzBruhat K) where
  smul_assoc r c φ := ext fun x ↦ by
    simp [Complex.real_smul, mul_assoc]

/-- The indicator function of a compact open subset of `FiniteAdeleRing (𝓞 K) K` as an element of
`FiniteSchwartzBruhat K`. -/
def indicatorOfIsCompactIsOpen {U : Set (FiniteAdeleRing (𝓞 K) K)}
    (hU_compact : IsCompact U) (hU_open : IsOpen U) : FiniteSchwartzBruhat K where
  toFun := Set.indicator U (fun _ ↦ (1 : ℂ))
  isLocallyConstant' := by
    refine IsLocallyConstant.iff_isOpen_fiber.mpr fun z ↦ ?_
    by_cases hz1 : z = 1
    · subst hz1
      convert hU_open using 1
      ext x
      by_cases hx : x ∈ U <;> simp [hx]
    · by_cases hz0 : z = 0
      · subst hz0
        convert hU_compact.isClosed.isOpen_compl using 1
        ext x
        by_cases hx : x ∈ U <;> simp [hx]
      · convert isOpen_empty using 1
        ext x
        by_cases hx : x ∈ U <;> simp [hx, Ne.symm hz1, Ne.symm hz0]
  hasCompactSupport' := by
    rw [HasCompactSupport, tsupport]
    refine hU_compact.of_isClosed_subset isClosed_closure ?_
    refine closure_minimal ?_ hU_compact.isClosed
    intro x hx
    by_contra hnot
    exact hx (Set.indicator_of_notMem hnot _)

/-- Evaluation formula for `indicatorOfIsCompactIsOpen`. -/
@[simp]
theorem indicatorOfIsCompactIsOpen_apply {U : Set (FiniteAdeleRing (𝓞 K) K)}
    (hU_compact : IsCompact U) (hU_open : IsOpen U) (x : FiniteAdeleRing (𝓞 K) K) :
    indicatorOfIsCompactIsOpen hU_compact hU_open x = U.indicator (fun _ ↦ (1 : ℂ)) x := by rfl

variable (K) in
/-- The indicator function `1_{𝒪̂_K}` of the integral finite adeles. -/
def integralAdelesIndicator : FiniteSchwartzBruhat K :=
  have _ (v : HeightOneSpectrum (𝓞 K)) : IsNonarchimedeanLocalField (v.adicCompletion K) :=
    inferInstance
  indicatorOfIsCompactIsOpen (FiniteAdeleRing.isCompact_integralAdeles (R := 𝓞 K) (K := K))
    (FiniteAdeleRing.isOpen_integralAdeles (𝓞 K) K)

/-- `integralAdelesIndicator K` evaluates to `1` on `integralAdeles` and `0` elsewhere. -/
@[simp]
theorem integralAdelesIndicator_apply (x : FiniteAdeleRing (𝓞 K) K) :
    integralAdelesIndicator K x =
      (FiniteAdeleRing.integralAdeles (𝓞 K) K : Set (FiniteAdeleRing (𝓞 K) K)).indicator
        (fun _ ↦ (1 : ℂ)) x := by rfl

/-- `integralAdelesIndicator K` evaluates to `1` at `0`. -/
theorem integralAdelesIndicator_zero : integralAdelesIndicator K 0 = 1 := by
  simp [integralAdelesIndicator_apply, (FiniteAdeleRing.integralAdeles (𝓞 K) K).zero_mem]

/-- `integralAdelesIndicator K` evaluates to `1` at `1`. -/
theorem integralAdelesIndicator_one : integralAdelesIndicator K 1 = 1 := by
  simp [integralAdelesIndicator_apply, (FiniteAdeleRing.integralAdeles (𝓞 K) K).one_mem]

/-- `integralAdelesIndicator K` is nonzero. -/
theorem integralAdelesIndicator_ne_zero : integralAdelesIndicator K ≠ 0 := by
  intro h
  have h0 := congrArg (fun φ : FiniteSchwartzBruhat K ↦ φ 0) h
  simp at h0

/-- Every finite Schwartz–Bruhat function is invariant under translation by a basic congruence
subgroup `finiteCongruenceSubgroup K I n`. -/
theorem exists_congruenceSubgroup_invariant (φ : FiniteSchwartzBruhat K) :
    ∃ (I : Finset (HeightOneSpectrum (𝓞 K))) (n : HeightOneSpectrum (𝓞 K) → ℕ),
      ∀ (x y : FiniteAdeleRing (𝓞 K) K),
        y ∈ finiteCongruenceSubgroup K I n → φ (x + y) = φ x := by
  classical
  have hloc (x : FiniteAdeleRing (𝓞 K) K) :
      ∃ (I : Finset (HeightOneSpectrum (𝓞 K))) (n : HeightOneSpectrum (𝓞 K) → ℕ),
        ∀ y ∈ finiteCongruenceSubgroup K I n, φ (x + y) = φ x := by
    have hopen : IsOpen (φ ⁻¹' {φ x}) := φ.isLocallyConstant.isOpen_fiber (φ x)
    have hnhds : (fun y ↦ x + y) ⁻¹' (φ ⁻¹' {φ x}) ∈ 𝓝 (0 : FiniteAdeleRing (𝓞 K) K) :=
      (continuous_const_add x).continuousAt.preimage_mem_nhds
        (hopen.mem_nhds (by simp))
    obtain ⟨I, n, hsub⟩ := exists_finiteCongruenceSubgroup_subset_of_mem_nhds_zero hnhds
    exact ⟨I, n, fun y hy ↦ by simpa using hsub hy⟩
  choose I_loc n_loc hloc_spec using hloc
  let H (x : FiniteAdeleRing (𝓞 K) K) : Set (FiniteAdeleRing (𝓞 K) K) :=
    finiteCongruenceSubgroup K (I_loc x) (n_loc x)
  have hcover : tsupport φ ⊆ ⋃ x ∈ tsupport φ, (fun y ↦ y - x) ⁻¹' H x := by
    intro x hx
    exact Set.mem_biUnion hx (by
      change x - x ∈ finiteCongruenceSubgroup K (I_loc x) (n_loc x)
      rw [sub_self]
      exact (finiteCongruenceSubgroup K (I_loc x) (n_loc x)).zero_mem)
  obtain ⟨tSet, _, htFin, htsub⟩ := φ.hasCompactSupport.elim_finite_subcover_image
    (fun x _ ↦ (isOpen_finiteCongruenceSubgroup (I_loc x) (n_loc x)).preimage
      (continuous_id.sub continuous_const))
    hcover
  let t : Finset (FiniteAdeleRing (𝓞 K) K) := htFin.toFinset
  refine ⟨t.biUnion I_loc, fun v ↦ t.sup (fun x ↦ n_loc x v), fun x y hy ↦ ?_⟩
  have hy_mem (z : FiniteAdeleRing (𝓞 K) K) (hz : z ∈ t) :
      y ∈ finiteCongruenceSubgroup K (I_loc z) (n_loc z) := by
    refine ⟨hy.1, fun v hv ↦ (hy.2 v (Finset.mem_biUnion.mpr ⟨z, hz, hv⟩)).trans ?_⟩
    exact WithZero.exp_le_exp.mpr
      (neg_le_neg (Nat.cast_le.mpr (Finset.le_sup (f := fun x ↦ n_loc x v) hz)))
  by_cases hx : x ∈ tsupport φ
  · obtain ⟨z, hz_set, hxz⟩ := Set.mem_iUnion₂.mp (htsub hx)
    have hzt : z ∈ t := htFin.mem_toFinset.mpr hz_set
    have hxz_mem : x - z ∈ finiteCongruenceSubgroup K (I_loc z) (n_loc z) := hxz
    have h1 : φ x = φ z := by
      simpa [add_sub_cancel] using hloc_spec z (x - z) hxz_mem
    have h2 : φ (x + y) = φ z := by
      have hsum : (x - z) + y ∈ finiteCongruenceSubgroup K (I_loc z) (n_loc z) :=
        (finiteCongruenceSubgroup K (I_loc z) (n_loc z)).add_mem hxz_mem (hy_mem z hzt)
      simpa [add_sub_cancel, sub_add_eq_add_sub, add_comm, add_left_comm, add_assoc] using
        hloc_spec z ((x - z) + y) hsum
    rw [h1, h2]
  · have hφx : φ x = 0 := image_eq_zero_of_notMem_tsupport hx
    by_cases hxy : x + y ∈ tsupport φ
    · obtain ⟨z, hz_set, hxyz⟩ := Set.mem_iUnion₂.mp (htsub hxy)
      have hzt : z ∈ t := htFin.mem_toFinset.mpr hz_set
      have hxyz_mem : x + y - z ∈ finiteCongruenceSubgroup K (I_loc z) (n_loc z) := hxyz
      have hxz_mem : x - z ∈ finiteCongruenceSubgroup K (I_loc z) (n_loc z) := by
        have hsub :=
          (finiteCongruenceSubgroup K (I_loc z) (n_loc z)).sub_mem hxyz_mem (hy_mem z hzt)
        have heq : (x + y - z) - y = x - z := by abel
        rwa [heq] at hsub
      have h1 : φ x = φ z := by
        simpa [add_sub_cancel] using hloc_spec z (x - z) hxz_mem
      have h2 : φ (x + y) = φ z := by
        simpa [add_sub_cancel] using hloc_spec z (x + y - z) hxyz_mem
      rw [h1, h2]
    · rw [hφx, image_eq_zero_of_notMem_tsupport hxy]

/-- Every finite Schwartz–Bruhat function is a finite linear combination of indicator functions of
cosets of a single basic congruence subgroup `H = finiteCongruenceSubgroup K I n`. -/
theorem exists_finset_sum_coset_indicator (φ : FiniteSchwartzBruhat K) :
    ∃ (I : Finset (HeightOneSpectrum (𝓞 K))) (n : HeightOneSpectrum (𝓞 K) → ℕ)
      (s : Finset (FiniteAdeleRing (𝓞 K) K)),
      φ = ∑ a ∈ s, φ a •
        indicatorOfIsCompactIsOpen
          ((isCompact_finiteCongruenceSubgroup (K := K) I n).image (continuous_const_add a))
          (isOpen_coset_finiteCongruenceSubgroup (K := K) I n a) := by
  classical
  obtain ⟨I, n, hinv⟩ := exists_congruenceSubgroup_invariant φ
  let H : AddSubgroup (FiniteAdeleRing (𝓞 K) K) := finiteCongruenceSubgroup K I n
  have hcoset_eq (a : FiniteAdeleRing (𝓞 K) K) :
      ((a + ·) '' (H : Set (FiniteAdeleRing (𝓞 K) K))) =
        (fun y ↦ y - a) ⁻¹' (H : Set (FiniteAdeleRing (𝓞 K) K)) := by
    ext y
    constructor
    · rintro ⟨h, hh, rfl⟩
      simpa using hh
    · intro hy
      exact ⟨y - a, hy, add_sub_cancel a y⟩
  have hcover : tsupport φ ⊆ ⋃ a ∈ tsupport φ,
      (fun y ↦ y - a) ⁻¹' (H : Set (FiniteAdeleRing (𝓞 K) K)) := by
    intro a ha
    exact Set.mem_biUnion ha (by simp)
  obtain ⟨tSet, _, htFin, htsub⟩ := φ.hasCompactSupport.elim_finite_subcover_image
    (fun a _ ↦ (isOpen_finiteCongruenceSubgroup (K := K) I n).preimage
      (continuous_id.sub continuous_const))
    hcover
  obtain ⟨s, hs_disj, hs_sub⟩ := exists_disjoint_coset_reps H htFin.toFinset
  refine ⟨I, n, s, ?_⟩
  ext x
  have hsum_apply (u : Finset (FiniteAdeleRing (𝓞 K) K))
      (g : FiniteAdeleRing (𝓞 K) K → FiniteSchwartzBruhat K) :
      (∑ a ∈ u, g a) x = ∑ a ∈ u, g a x := by
    induction u using Finset.induction_on with
    | empty => simp
    | insert a u' ha ih => simp [Finset.sum_insert ha, ih]
  rw [hsum_apply]
  simp only [smul_apply, indicatorOfIsCompactIsOpen_apply]
  by_cases hx : ∃ a ∈ s, x ∈ (a + ·) '' (H : Set (FiniteAdeleRing (𝓞 K) K))
  · obtain ⟨a, has, hxa⟩ := hx
    have huniq : ∀ b ∈ s, b ≠ a → x ∉ (b + ·) '' (H : Set (FiniteAdeleRing (𝓞 K) K)) := by
      intro b hbs hba hxb
      rw [hcoset_eq] at hxa hxb
      have hdiff : a - b ∈ H := by
        have hsub := H.sub_mem hxb hxa
        simpa [sub_sub_sub_cancel_left] using hsub
      exact hs_disj a has b hbs hba.symm hdiff
    rw [Finset.sum_eq_single a
      (fun b hbs hba ↦ by rw [Set.indicator_of_notMem (huniq b hbs hba), mul_zero])
      (fun h ↦ (h has).elim)]
    rw [Set.indicator_of_mem hxa, mul_one]
    obtain ⟨h, hh, rfl⟩ := hxa
    exact hinv a h hh
  · push Not at hx
    have hsum0 : ∑ a ∈ s, φ a * ((a + ·) '' (H : Set (FiniteAdeleRing (𝓞 K) K))).indicator
        (fun _ ↦ (1 : ℂ)) x = 0 :=
      Finset.sum_eq_zero fun a has ↦ by rw [Set.indicator_of_notMem (hx a has), mul_zero]
    rw [hsum0]
    refine image_eq_zero_of_notMem_tsupport fun hx_supp ↦ ?_
    obtain ⟨c, hc_set, hxc⟩ := Set.mem_iUnion₂.mp (htsub hx_supp)
    have hmem_u : x ∈ ⋃ a ∈ htFin.toFinset,
        (fun y ↦ y - a) ⁻¹' (H : Set (FiniteAdeleRing (𝓞 K) K)) :=
      Set.mem_biUnion (htFin.mem_toFinset.mpr hc_set) hxc
    obtain ⟨a, has, hxa⟩ := Set.mem_iUnion₂.mp (hs_sub hmem_u)
    rw [← hcoset_eq a] at hxa
    exact hx a has hxa

/-- Every finite Schwartz–Bruhat function is uniformly bounded. -/
theorem exists_norm_le (φ : FiniteSchwartzBruhat K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : FiniteAdeleRing (𝓞 K) K, ‖φ x‖ ≤ C := by
  by_cases hne : (tsupport φ).Nonempty
  · obtain ⟨x₀, _, hx₀⟩ :=
      φ.hasCompactSupport.exists_isMaxOn hne φ.continuous.norm.continuousOn
    refine ⟨‖φ x₀‖, norm_nonneg _, fun x ↦ ?_⟩
    by_cases hx : x ∈ tsupport φ
    · exact hx₀ hx
    · rw [image_eq_zero_of_notMem_tsupport hx, norm_zero]
      exact norm_nonneg _
  · refine ⟨0, le_rfl, fun x ↦ ?_⟩
    rw [Set.not_nonempty_iff_eq_empty] at hne
    have hx : x ∉ tsupport φ := by simp [hne]
    rw [image_eq_zero_of_notMem_tsupport hx, norm_zero]

/-- Pullback of a finite Schwartz–Bruhat function under multiplication by a finite idele `gFin`:
`(mulPullback gFin φ) x = φ (x * gFin)`. -/
def mulPullback (gFin : (FiniteAdeleRing (𝓞 K) K)ˣ) (φ : FiniteSchwartzBruhat K) :
    FiniteSchwartzBruhat K where
  toFun x := φ (x * (gFin : FiniteAdeleRing (𝓞 K) K))
  isLocallyConstant' :=
    φ.isLocallyConstant.comp_continuous (continuous_id.mul continuous_const)
  hasCompactSupport' := by
    let h : FiniteAdeleRing (𝓞 K) K ≃ₜ FiniteAdeleRing (𝓞 K) K :=
      { toFun x := x * (gFin : FiniteAdeleRing (𝓞 K) K)
        invFun x := x * ((gFin⁻¹ : (FiniteAdeleRing (𝓞 K) K)ˣ) : FiniteAdeleRing (𝓞 K) K)
        left_inv x := by simp [mul_assoc]
        right_inv x := by simp [mul_assoc]
        continuous_toFun := continuous_id.mul continuous_const
        continuous_invFun := continuous_id.mul continuous_const }
    exact φ.hasCompactSupport.comp_homeomorph h

@[simp]
theorem mulPullback_apply (gFin : (FiniteAdeleRing (𝓞 K) K)ˣ) (φ : FiniteSchwartzBruhat K)
    (x : FiniteAdeleRing (𝓞 K) K) :
    mulPullback gFin φ x = φ (x * (gFin : FiniteAdeleRing (𝓞 K) K)) := by rfl

@[simp]
theorem mulPullback_one (φ : FiniteSchwartzBruhat K) :
    mulPullback (1 : (FiniteAdeleRing (𝓞 K) K)ˣ) φ = φ := by
  ext x
  simp

theorem mulPullback_mul (g₁ g₂ : (FiniteAdeleRing (𝓞 K) K)ˣ) (φ : FiniteSchwartzBruhat K) :
    mulPullback (g₁ * g₂) φ = mulPullback g₁ (mulPullback g₂ φ) := by
  ext x
  simp [mul_assoc]

end FiniteSchwartzBruhat

end FiniteSchwartzBruhatSection

/-! ### Global Schwartz–Bruhat space `SchwartzBruhat K` and its locally convex topology -/

section GlobalSchwartzBruhat

/-- The raw function `𝔸_K → ℂ` attached to an archimedean Schwartz function `fInf` on
`mixedSpace K` and a finite Schwartz–Bruhat function `φ`. -/
def pureTensorFun (fInf : 𝓢(mixedSpace K, ℂ)) (φ : FiniteSchwartzBruhat K) :
    AdeleRing (𝓞 K) K → ℂ :=
  fun x ↦ fInf (InfiniteAdeleRing.ringEquiv_mixedSpace K x.1) * φ x.2

/-- Pure-tensor evaluation formula. -/
@[simp]
theorem pureTensorFun_apply (fInf : 𝓢(mixedSpace K, ℂ)) (φ : FiniteSchwartzBruhat K)
    (x : AdeleRing (𝓞 K) K) :
    pureTensorFun fInf φ x = fInf (InfiniteAdeleRing.ringEquiv_mixedSpace K x.1) * φ x.2 := by rfl

variable (K) in
/-- The `ℂ`-submodule of `AdeleRing (𝓞 K) K → ℂ` spanned by pure tensors
`pureTensorFun fInf φ`. -/
def schwartzBruhatSubmodule : Submodule ℂ (AdeleRing (𝓞 K) K → ℂ) :=
  Submodule.span ℂ {F | ∃ (fInf : 𝓢(mixedSpace K, ℂ)) (φ : FiniteSchwartzBruhat K),
    F = pureTensorFun fInf φ}

variable (K) in
/-- The global Schwartz–Bruhat space `𝓢(𝔸_K)` of a number field `K`, defined as the `ℂ`-vector
space of functions `AdeleRing (𝓞 K) K → ℂ` spanned by pure tensors `fInf ⊗ φ` with
`fInf ∈ 𝓢(mixedSpace K, ℂ)` and `φ ∈ FiniteSchwartzBruhat K`. -/
structure SchwartzBruhat where
  /-- Underlying function `AdeleRing (𝓞 K) K → ℂ`. -/
  toFun : AdeleRing (𝓞 K) K → ℂ
  /-- Membership in the span of pure tensors. -/
  mem_submodule' : toFun ∈ schwartzBruhatSubmodule K

namespace SchwartzBruhat

instance : FunLike (SchwartzBruhat K) (AdeleRing (𝓞 K) K) ℂ where
  coe := SchwartzBruhat.toFun
  coe_injective f g h := by
    cases f
    cases g
    congr

/-- Extensionality for `SchwartzBruhat K`. -/
@[ext]
theorem ext {f g : SchwartzBruhat K} (h : ∀ x, f x = g x) : f = g :=
  DFunLike.ext _ _ h

instance : Zero (SchwartzBruhat K) where
  zero := ⟨0, (schwartzBruhatSubmodule K).zero_mem⟩

instance : Add (SchwartzBruhat K) where
  add f g := ⟨f + g, (schwartzBruhatSubmodule K).add_mem f.mem_submodule' g.mem_submodule'⟩

instance : Neg (SchwartzBruhat K) where
  neg f := ⟨-f, (schwartzBruhatSubmodule K).neg_mem f.mem_submodule'⟩

instance : Sub (SchwartzBruhat K) where
  sub f g := ⟨f - g, (schwartzBruhatSubmodule K).sub_mem f.mem_submodule' g.mem_submodule'⟩

instance : SMul ℂ (SchwartzBruhat K) where
  smul c f := ⟨c • ⇑f, (schwartzBruhatSubmodule K).smul_mem c f.mem_submodule'⟩

instance : SMul ℝ (SchwartzBruhat K) where
  smul c f := ⟨c • ⇑f, by
    have heq : (c • (⇑f : AdeleRing (𝓞 K) K → ℂ)) = (c : ℂ) • (⇑f : AdeleRing (𝓞 K) K → ℂ) := by
      ext x
      exact Complex.real_smul
    rw [heq]
    exact (schwartzBruhatSubmodule K).smul_mem (c : ℂ) f.mem_submodule'⟩

@[simp] theorem zero_apply (x : AdeleRing (𝓞 K) K) : (0 : SchwartzBruhat K) x = 0 := by rfl

@[simp] theorem add_apply (f g : SchwartzBruhat K) (x : AdeleRing (𝓞 K) K) :
    (f + g) x = f x + g x := by rfl

@[simp] theorem neg_apply (f : SchwartzBruhat K) (x : AdeleRing (𝓞 K) K) :
    (-f) x = -f x := by rfl

@[simp] theorem sub_apply (f g : SchwartzBruhat K) (x : AdeleRing (𝓞 K) K) :
    (f - g) x = f x - g x := by rfl

@[simp] theorem smul_apply (c : ℂ) (f : SchwartzBruhat K) (x : AdeleRing (𝓞 K) K) :
    (c • f) x = c * f x := by rfl

@[simp] theorem real_smul_apply (c : ℝ) (f : SchwartzBruhat K) (x : AdeleRing (𝓞 K) K) :
    (c • f) x = (c : ℂ) * f x := by
  change c • f x = (c : ℂ) * f x
  exact Complex.real_smul

instance : AddCommGroup (SchwartzBruhat K) where
  add_assoc f g h := ext fun x ↦ add_assoc (f x) (g x) (h x)
  zero_add f := ext fun x ↦ zero_add (f x)
  add_zero f := ext fun x ↦ add_zero (f x)
  neg_add_cancel f := ext fun x ↦ neg_add_cancel (f x)
  add_comm f g := ext fun x ↦ add_comm (f x) (g x)
  sub_eq_add_neg f g := ext fun x ↦ sub_eq_add_neg (f x) (g x)
  nsmul := nsmulRec
  zsmul := zsmulRec

instance : Module ℂ (SchwartzBruhat K) where
  one_smul f := ext fun x ↦ one_mul (f x)
  mul_smul c d f := ext fun x ↦ mul_assoc c d (f x)
  smul_zero c := ext fun _ ↦ mul_zero c
  smul_add c f g := ext fun x ↦ mul_add c (f x) (g x)
  add_smul c d f := ext fun x ↦ add_mul c d (f x)
  zero_smul f := ext fun x ↦ zero_mul (f x)

instance : Module ℝ (SchwartzBruhat K) where
  one_smul f := ext fun x ↦ by simp
  mul_smul c d f := ext fun x ↦ by simp [mul_assoc]
  smul_zero c := ext fun x ↦ by simp
  smul_add c f g := ext fun x ↦ by simp
  add_smul c d f := ext fun x ↦ by simp [add_mul]
  zero_smul f := ext fun x ↦ by simp

instance : IsScalarTower ℝ ℂ (SchwartzBruhat K) where
  smul_assoc r c f := ext fun x ↦ by
    simp [Complex.real_smul, mul_assoc]

/-- Evaluation of a finite sum of global Schwartz–Bruhat functions. -/
theorem sum_apply {ι : Type*} (s : Finset ι) (f : ι → SchwartzBruhat K)
    (x : AdeleRing (𝓞 K) K) :
    (∑ i ∈ s, f i) x = ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s' ha ih => simp [Finset.sum_insert ha, ih]

/-- The pure tensor `fInf ⊗ φ ∈ SchwartzBruhat K`. -/
def pureTensor (fInf : 𝓢(mixedSpace K, ℂ)) (φ : FiniteSchwartzBruhat K) : SchwartzBruhat K where
  toFun := pureTensorFun fInf φ
  mem_submodule' := Submodule.subset_span ⟨fInf, φ, rfl⟩

@[simp]
theorem pureTensor_apply (fInf : 𝓢(mixedSpace K, ℂ)) (φ : FiniteSchwartzBruhat K)
    (x : AdeleRing (𝓞 K) K) :
    pureTensor fInf φ x = fInf (InfiniteAdeleRing.ringEquiv_mixedSpace K x.1) * φ x.2 := by rfl

@[simp]
theorem pureTensor_zero_left (φ : FiniteSchwartzBruhat K) :
    pureTensor (0 : 𝓢(mixedSpace K, ℂ)) φ = 0 := by
  ext x
  simp

@[simp]
theorem pureTensor_zero_right (fInf : 𝓢(mixedSpace K, ℂ)) :
    pureTensor fInf (0 : FiniteSchwartzBruhat K) = 0 := by
  ext x
  simp

theorem pureTensor_add_left (f₁ f₂ : 𝓢(mixedSpace K, ℂ)) (φ : FiniteSchwartzBruhat K) :
    pureTensor (f₁ + f₂) φ = pureTensor f₁ φ + pureTensor f₂ φ := by
  ext x
  simp [add_mul]

theorem pureTensor_add_right (fInf : 𝓢(mixedSpace K, ℂ)) (φ₁ φ₂ : FiniteSchwartzBruhat K) :
    pureTensor fInf (φ₁ + φ₂) = pureTensor fInf φ₁ + pureTensor fInf φ₂ := by
  ext x
  simp [mul_add]

theorem pureTensor_smul_left (c : ℂ) (fInf : 𝓢(mixedSpace K, ℂ)) (φ : FiniteSchwartzBruhat K) :
    pureTensor (c • fInf) φ = c • pureTensor fInf φ := by
  ext x
  simp [mul_assoc]

theorem pureTensor_smul_right (c : ℂ) (fInf : 𝓢(mixedSpace K, ℂ)) (φ : FiniteSchwartzBruhat K) :
    pureTensor fInf (c • φ) = c • pureTensor fInf φ := by
  ext x
  simp only [pureTensor_apply, FiniteSchwartzBruhat.smul_apply, smul_apply]
  ring

/-- Induction principle on `SchwartzBruhat K` from pure tensors, zero, addition, and `ℂ`-scaling. -/
@[elab_as_elim]
theorem induction_on {P : SchwartzBruhat K → Prop} (f : SchwartzBruhat K)
    (hpure : ∀ (fInf : 𝓢(mixedSpace K, ℂ)) (φ : FiniteSchwartzBruhat K), P (pureTensor fInf φ))
    (hzero : P 0)
    (hadd : ∀ f g, P f → P g → P (f + g))
    (hsmul : ∀ (c : ℂ) f, P f → P (c • f)) : P f := by
  rcases f with ⟨F, hF⟩
  induction hF using Submodule.span_induction with
  | mem G hG =>
    rcases hG with ⟨fInf, φ, rfl⟩
    exact hpure fInf φ
  | zero =>
    exact hzero
  | add x y hx hy ihx ihy =>
    exact hadd ⟨x, hx⟩ ⟨y, hy⟩ ihx ihy
  | smul c x hx ihx =>
    exact hsmul c ⟨x, hx⟩ ihx

/-- Every global Schwartz–Bruhat function is a finite sum of pure tensors. -/
theorem exists_finset_sum_pureTensor (f : SchwartzBruhat K) :
    ∃ (n : ℕ) (fInf : Fin n → 𝓢(mixedSpace K, ℂ)) (φ : Fin n → FiniteSchwartzBruhat K),
      f = ∑ i : Fin n, pureTensor (fInf i) (φ i) := by
  induction f using SchwartzBruhat.induction_on with
  | hpure fInf φ =>
    exact ⟨1, fun _ ↦ fInf, fun _ ↦ φ, by simp⟩
  | hzero =>
    exact ⟨0, Fin.elim0, Fin.elim0, by simp⟩
  | hadd f g ihf ihg =>
    rcases ihf with ⟨n, f₁, φ₁, rfl⟩
    rcases ihg with ⟨m, f₂, φ₂, rfl⟩
    refine ⟨n + m, Fin.append f₁ f₂, Fin.append φ₁ φ₂, ?_⟩
    rw [Fin.sum_univ_add]
    congr 1 <;> refine Finset.sum_congr rfl fun i _ ↦ ?_
    · simp [Fin.append_left]
    · simp [Fin.append_right]
  | hsmul c f ihf =>
    rcases ihf with ⟨n, f₁, φ₁, rfl⟩
    refine ⟨n, fun i ↦ c • f₁ i, φ₁, ?_⟩
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ (pureTensor_smul_left c (f₁ i) (φ₁ i)).symm

/-- Every global Schwartz–Bruhat function is a finite sum of pure tensors whose finite factors are
indicator functions of compact open sets. -/
theorem exists_finset_sum_pureTensor_indicator (f : SchwartzBruhat K) :
    ∃ (n : ℕ) (fInf : Fin n → 𝓢(mixedSpace K, ℂ)) (U : Fin n → Set (FiniteAdeleRing (𝓞 K) K))
      (hUc : ∀ i, IsCompact (U i)) (hUo : ∀ i, IsOpen (U i)),
      f = ∑ i : Fin n, pureTensor (fInf i)
        (FiniteSchwartzBruhat.indicatorOfIsCompactIsOpen (hUc i) (hUo i)) := by
  classical
  induction f using SchwartzBruhat.induction_on with
  | hpure fInf φ =>
    obtain ⟨I, n, s, hφ⟩ := φ.exists_finset_sum_coset_indicator
    let e : Fin s.card ≃ s := s.equivFin.symm
    let U : Fin s.card → Set (FiniteAdeleRing (𝓞 K) K) := fun i ↦
      ((e i : FiniteAdeleRing (𝓞 K) K) + ·) ''
        (finiteCongruenceSubgroup K I n : Set (FiniteAdeleRing (𝓞 K) K))
    have hUc (i : Fin s.card) : IsCompact (U i) :=
      (isCompact_finiteCongruenceSubgroup (K := K) I n).image (continuous_const_add _)
    have hUo (i : Fin s.card) : IsOpen (U i) :=
      isOpen_coset_finiteCongruenceSubgroup (K := K) I n (e i)
    refine ⟨s.card, fun i ↦ φ (e i) • fInf, U, hUc, hUo, ?_⟩
    ext x
    conv_lhs => rw [pureTensor_apply, hφ]
    rw [sum_apply]
    have hsum_fin (u : Finset (FiniteAdeleRing (𝓞 K) K))
        (g : FiniteAdeleRing (𝓞 K) K → FiniteSchwartzBruhat K) :
        (∑ a ∈ u, g a) x.2 = ∑ a ∈ u, g a x.2 := by
      induction u using Finset.induction_on with
      | empty => simp
      | insert a u' ha ih => simp [Finset.sum_insert ha, ih]
    rw [hsum_fin]
    simp only [FiniteSchwartzBruhat.smul_apply,
      FiniteSchwartzBruhat.indicatorOfIsCompactIsOpen_apply, pureTensor_apply,
      _root_.smul_apply, smul_eq_mul, Finset.mul_sum]
    rw [← Finset.sum_coe_sort s]
    refine (Equiv.sum_comp e fun a : s ↦
      fInf (InfiniteAdeleRing.ringEquiv_mixedSpace K x.1) *
        (φ a * (((a : FiniteAdeleRing (𝓞 K) K) + ·) ''
          (finiteCongruenceSubgroup K I n : Set (FiniteAdeleRing (𝓞 K) K))).indicator
          (fun _ ↦ (1 : ℂ)) x.2)).symm.trans ?_
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change fInf (InfiniteAdeleRing.ringEquiv_mixedSpace K x.1) *
        (φ (e i) * (U i).indicator (fun _ ↦ (1 : ℂ)) x.2) =
      φ (e i) * fInf (InfiniteAdeleRing.ringEquiv_mixedSpace K x.1) *
        (U i).indicator (fun _ ↦ (1 : ℂ)) x.2
    ring
  | hzero =>
    exact ⟨0, Fin.elim0, Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0, by simp⟩
  | hadd f g ihf ihg =>
    rcases ihf with ⟨n, f₁, U₁, hUc₁, hUo₁, rfl⟩
    rcases ihg with ⟨m, f₂, U₂, hUc₂, hUo₂, rfl⟩
    refine ⟨n + m, Fin.append f₁ f₂, Fin.append U₁ U₂,
      Fin.addCases (fun i ↦ by simpa [Fin.append_left] using hUc₁ i)
        (fun i ↦ by simpa [Fin.append_right] using hUc₂ i),
      Fin.addCases (fun i ↦ by simpa [Fin.append_left] using hUo₁ i)
        (fun i ↦ by simpa [Fin.append_right] using hUo₂ i), ?_⟩
    rw [Fin.sum_univ_add]
    congr 1 <;> refine Finset.sum_congr rfl fun i _ ↦ ?_
    · ext x
      simp [Fin.append_left]
    · ext x
      simp [Fin.append_right]
  | hsmul c f ihf =>
    rcases ihf with ⟨n, f₁, U₁, hUc₁, hUo₁, rfl⟩
    refine ⟨n, fun i ↦ c • f₁ i, U₁, hUc₁, hUo₁, ?_⟩
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ (pureTensor_smul_left c _ _).symm

/-- For each fixed finite adele `xFin`, taking the slice `xInf ↦ f (e⁻¹ xInf, xFin)` defines an
archimedean Schwartz function on `mixedSpace K`. -/
def archSlice (xFin : FiniteAdeleRing (𝓞 K) K) :
    SchwartzBruhat K →ₗ[ℂ] 𝓢(mixedSpace K, ℂ) where
  toFun f :=
    { toFun xInf := f ((InfiniteAdeleRing.ringEquiv_mixedSpace K).symm xInf, xFin)
      smooth' := by
        obtain ⟨n, fInf, φ, rfl⟩ := exists_finset_sum_pureTensor f
        have heq : (fun xInf ↦ (∑ i : Fin n, pureTensor (fInf i) (φ i))
            ((InfiniteAdeleRing.ringEquiv_mixedSpace K).symm xInf, xFin)) =
            fun xInf ↦ ∑ i : Fin n, φ i xFin • fInf i xInf := by
          ext xInf
          rw [sum_apply]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [pureTensor_apply, RingEquiv.apply_symm_apply, smul_eq_mul, mul_comm]
        rw [heq]
        exact ContDiff.sum fun i _ ↦ (fInf i).smooth'.const_smul (φ i xFin)
      decay' k m := by
        obtain ⟨n, fInf, φ, rfl⟩ := exists_finset_sum_pureTensor f
        let S : 𝓢(mixedSpace K, ℂ) := ∑ i : Fin n, φ i xFin • fInf i
        have heq : (fun xInf ↦ (∑ i : Fin n, pureTensor (fInf i) (φ i))
            ((InfiniteAdeleRing.ringEquiv_mixedSpace K).symm xInf, xFin)) = S := by
          ext xInf
          rw [sum_apply]
          change (∑ i : Fin n, pureTensor (fInf i) (φ i)
              ((InfiniteAdeleRing.ringEquiv_mixedSpace K).symm xInf, xFin)) =
            (∑ i : Fin n, φ i xFin • fInf i) xInf
          rw [_root_.sum_apply]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [pureTensor_apply, RingEquiv.apply_symm_apply, _root_.smul_apply, smul_eq_mul,
            mul_comm]
        rw [heq]
        exact S.decay' k m }
  map_add' f g := by
    ext xInf
    rfl
  map_smul' c f := by
    ext xInf
    rfl

@[simp]
theorem archSlice_apply (xFin : FiniteAdeleRing (𝓞 K) K) (f : SchwartzBruhat K)
    (xInf : mixedSpace K) :
    archSlice xFin f xInf =
      f ((InfiniteAdeleRing.ringEquiv_mixedSpace K).symm xInf, xFin) := by rfl

@[simp]
theorem archSlice_pureTensor (xFin : FiniteAdeleRing (𝓞 K) K)
    (fInf : 𝓢(mixedSpace K, ℂ)) (φ : FiniteSchwartzBruhat K) :
    archSlice xFin (pureTensor fInf φ) = φ xFin • fInf := by
  ext xInf
  rw [archSlice_apply, pureTensor_apply, RingEquiv.apply_symm_apply, _root_.smul_apply,
    smul_eq_mul, mul_comm]

/-- Intrinsic Bruhat characterization: a function `F : 𝔸_K → ℂ` belongs to
`schwartzBruhatSubmodule K` iff it is supported over a compact subset of `𝔸_K^f`, invariant under
a basic congruence subgroup in the finite variable, and each slice `xInf ↦ F (e⁻¹ xInf, xFin)` is
an archimedean Schwartz function. -/
theorem mem_schwartzBruhatSubmodule_iff (F : AdeleRing (𝓞 K) K → ℂ) :
    F ∈ schwartzBruhatSubmodule K ↔
      (∃ M : Set (FiniteAdeleRing (𝓞 K) K), IsCompact M ∧
        ∀ x : AdeleRing (𝓞 K) K, x.2 ∉ M → F x = 0) ∧
      (∃ (I : Finset (HeightOneSpectrum (𝓞 K))) (n : HeightOneSpectrum (𝓞 K) → ℕ),
        ∀ (x : AdeleRing (𝓞 K) K) (y : FiniteAdeleRing (𝓞 K) K),
          y ∈ finiteCongruenceSubgroup K I n → F (x.1, x.2 + y) = F x) ∧
      (∀ xFin : FiniteAdeleRing (𝓞 K) K,
        ∃ fInf : 𝓢(mixedSpace K, ℂ),
          ∀ xInf : mixedSpace K,
            F ((InfiniteAdeleRing.ringEquiv_mixedSpace K).symm xInf, xFin) = fInf xInf) := by
  classical
  constructor
  · intro hF
    let f : SchwartzBruhat K := ⟨F, hF⟩
    obtain ⟨m, fInf, φ, hf⟩ := exists_finset_sum_pureTensor f
    refine ⟨?_, ?_, ?_⟩
    · refine ⟨⋃ i : Fin m, tsupport (φ i), isCompact_iUnion fun i ↦ (φ i).hasCompactSupport,
        fun x hx ↦ ?_⟩
      change f x = 0
      rw [hf, sum_apply]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have hi : x.2 ∉ tsupport (φ i) := fun h ↦ hx (Set.mem_iUnion.mpr ⟨i, h⟩)
      rw [pureTensor_apply, image_eq_zero_of_notMem_tsupport hi, mul_zero]
    · choose I_i n_i hinv_i using fun i : Fin m ↦ (φ i).exists_congruenceSubgroup_invariant
      refine ⟨Finset.univ.biUnion I_i, fun v ↦ Finset.univ.sup (fun i ↦ n_i i v),
        fun x y hy ↦ ?_⟩
      change f (x.1, x.2 + y) = f x
      rw [hf, sum_apply, sum_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hy_i : y ∈ finiteCongruenceSubgroup K (I_i i) (n_i i) :=
        ⟨hy.1, fun v hv ↦ (hy.2 v (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hv⟩)).trans
          (WithZero.exp_le_exp.mpr (neg_le_neg (Nat.cast_le.mpr
            (Finset.le_sup (f := fun j ↦ n_i j v) (Finset.mem_univ i)))))⟩
      simp only [pureTensor_apply, hinv_i i x.2 y hy_i]
    · intro xFin
      exact ⟨archSlice xFin f, fun _ ↦ rfl⟩
  · rintro ⟨⟨M, hM, hM0⟩, ⟨I, n, hinv⟩, hslice⟩
    let H : AddSubgroup (FiniteAdeleRing (𝓞 K) K) := finiteCongruenceSubgroup K I n
    have hcoset_eq (a : FiniteAdeleRing (𝓞 K) K) :
        ((a + ·) '' (H : Set (FiniteAdeleRing (𝓞 K) K))) =
          (fun y ↦ y - a) ⁻¹' (H : Set (FiniteAdeleRing (𝓞 K) K)) := by
      ext y
      constructor
      · rintro ⟨h, hh, rfl⟩
        simpa using hh
      · intro hy
        exact ⟨y - a, hy, add_sub_cancel a y⟩
    have hcover : M ⊆ ⋃ a ∈ M, (fun y ↦ y - a) ⁻¹' (H : Set (FiniteAdeleRing (𝓞 K) K)) :=
      fun a ha ↦ Set.mem_biUnion ha (by simp)
    obtain ⟨tSet, _, htFin, htsub⟩ := hM.elim_finite_subcover_image
      (fun a _ ↦ (isOpen_finiteCongruenceSubgroup (K := K) I n).preimage
        (continuous_id.sub continuous_const))
      hcover
    obtain ⟨s, hs_disj, hs_sub⟩ := exists_disjoint_coset_reps H htFin.toFinset
    choose g hg using hslice
    have hF_eq : F = ∑ a ∈ s,
        pureTensorFun (g a) (FiniteSchwartzBruhat.indicatorOfIsCompactIsOpen
          ((isCompact_finiteCongruenceSubgroup (K := K) I n).image (continuous_const_add a))
          (isOpen_coset_finiteCongruenceSubgroup (K := K) I n a)) := by
      ext x
      simp only [Finset.sum_apply, pureTensorFun_apply,
        FiniteSchwartzBruhat.indicatorOfIsCompactIsOpen_apply]
      by_cases hx : ∃ a ∈ s, x.2 ∈ (a + ·) '' (H : Set (FiniteAdeleRing (𝓞 K) K))
      · obtain ⟨a, has, hxa⟩ := hx
        have huniq : ∀ b ∈ s, b ≠ a →
            x.2 ∉ (b + ·) '' (H : Set (FiniteAdeleRing (𝓞 K) K)) := by
          intro b hbs hba hxb
          rw [hcoset_eq] at hxa hxb
          exact hs_disj a has b hbs hba.symm
            (by simpa [sub_sub_sub_cancel_left] using H.sub_mem hxb hxa)
        rw [Finset.sum_eq_single a
          (fun b hbs hba ↦ by rw [Set.indicator_of_notMem (huniq b hbs hba), mul_zero])
          (fun h ↦ (h has).elim),
          Set.indicator_of_mem hxa, mul_one]
        obtain ⟨h, hh, hh_eq⟩ := hxa
        have h1 : F x = F (x.1, a) := by
          have := hinv (x.1, a) h hh
          simpa [hh_eq] using this
        have h2 : F (x.1, a) = g a (InfiniteAdeleRing.ringEquiv_mixedSpace K x.1) := by
          have := hg a (InfiniteAdeleRing.ringEquiv_mixedSpace K x.1)
          rwa [RingEquiv.symm_apply_apply] at this
        exact h1.trans h2
      · push Not at hx
        have hsum0 : ∑ a ∈ s, g a (InfiniteAdeleRing.ringEquiv_mixedSpace K x.1) *
            ((a + ·) '' (H : Set (FiniteAdeleRing (𝓞 K) K))).indicator
              (fun _ ↦ (1 : ℂ)) x.2 = 0 :=
          Finset.sum_eq_zero fun a has ↦ by rw [Set.indicator_of_notMem (hx a has), mul_zero]
        rw [hsum0]
        refine hM0 x fun hxM ↦ ?_
        obtain ⟨c, hc_set, hxc⟩ := Set.mem_iUnion₂.mp (htsub hxM)
        have hmem_u : x.2 ∈ ⋃ a ∈ htFin.toFinset,
            (fun y ↦ y - a) ⁻¹' (H : Set (FiniteAdeleRing (𝓞 K) K)) :=
          Set.mem_biUnion (htFin.mem_toFinset.mpr hc_set) hxc
        obtain ⟨a, has, hxa⟩ := Set.mem_iUnion₂.mp (hs_sub hmem_u)
        rw [← hcoset_eq a] at hxa
        exact hx a has hxa
    rw [hF_eq]
    exact sum_mem fun a _ ↦ Submodule.subset_span ⟨g a, _, rfl⟩

/-- Every global Schwartz–Bruhat function is continuous on `AdeleRing (𝓞 K) K`. -/
@[continuity, fun_prop]
theorem continuous (f : SchwartzBruhat K) : Continuous f := by
  induction f using SchwartzBruhat.induction_on with
  | hpure fInf φ =>
    exact (fInf.continuous.comp
      ((InfiniteAdeleRing.continuous_ringEquiv_mixedSpace K).comp continuous_fst)).mul
      (φ.continuous.comp continuous_snd)
  | hzero => exact continuous_const
  | hadd f g hf hg => exact hf.add hg
  | hsmul c f hf => exact continuous_const.mul hf

/-- Every global Schwartz–Bruhat function has compact finite support projection. -/
theorem exists_isCompact_finiteSupport (f : SchwartzBruhat K) :
    ∃ M : Set (FiniteAdeleRing (𝓞 K) K), IsCompact M ∧
      ∀ x : AdeleRing (𝓞 K) K, x.2 ∉ M → f x = 0 :=
  ((mem_schwartzBruhatSubmodule_iff (K := K) f).mp f.mem_submodule').1

/-- Every global Schwartz–Bruhat function is invariant in its finite variable under a basic
congruence subgroup. -/
theorem exists_congruenceSubgroup_invariant (f : SchwartzBruhat K) :
    ∃ (I : Finset (HeightOneSpectrum (𝓞 K))) (n : HeightOneSpectrum (𝓞 K) → ℕ),
      ∀ (x : AdeleRing (𝓞 K) K) (y : FiniteAdeleRing (𝓞 K) K),
        y ∈ finiteCongruenceSubgroup K I n → f (x.1, x.2 + y) = f x :=
  ((mem_schwartzBruhatSubmodule_iff (K := K) f).mp f.mem_submodule').2.1

/-- Bilinear pure-tensor map `𝓢(mixedSpace K, ℂ) →ₗ[ℂ] FiniteSchwartzBruhat K →ₗ[ℂ]
SchwartzBruhat K`. -/
def pureTensorBilin :
    𝓢(mixedSpace K, ℂ) →ₗ[ℂ] FiniteSchwartzBruhat K →ₗ[ℂ] SchwartzBruhat K where
  toFun fInf :=
    { toFun φ := pureTensor fInf φ
      map_add' := pureTensor_add_right fInf
      map_smul' := fun c φ ↦ pureTensor_smul_right c fInf φ }
  map_add' f₁ f₂ := LinearMap.ext fun φ ↦ pureTensor_add_left f₁ f₂ φ
  map_smul' c fInf := LinearMap.ext fun φ ↦ pureTensor_smul_left c fInf φ

@[simp]
theorem pureTensorBilin_apply (fInf : 𝓢(mixedSpace K, ℂ)) (φ : FiniteSchwartzBruhat K) :
    pureTensorBilin fInf φ = pureTensor fInf φ := by rfl

variable (K) in
/-- Canonical `ℂ`-linear isomorphism
`𝓢(mixedSpace K, ℂ) ⊗[ℂ] FiniteSchwartzBruhat K ≃ₗ[ℂ] SchwartzBruhat K`. -/
def tensorEquiv :
    𝓢(mixedSpace K, ℂ) ⊗[ℂ] FiniteSchwartzBruhat K ≃ₗ[ℂ] SchwartzBruhat K := by
  let toFun : 𝓢(mixedSpace K, ℂ) ⊗[ℂ] FiniteSchwartzBruhat K →ₗ[ℂ] SchwartzBruhat K :=
    TensorProduct.lift pureTensorBilin
  have hsurj : Function.Surjective toFun := by
    intro f
    induction f using SchwartzBruhat.induction_on with
    | hpure fInf φ => exact ⟨fInf ⊗ₜ[ℂ] φ, rfl⟩
    | hzero => exact ⟨0, map_zero toFun⟩
    | hadd f g ihf ihg =>
      rcases ihf with ⟨u, rfl⟩
      rcases ihg with ⟨v, rfl⟩
      exact ⟨u + v, map_add toFun u v⟩
    | hsmul c f ihf =>
      rcases ihf with ⟨u, rfl⟩
      exact ⟨c • u, map_smul toFun c u⟩
  have hinj : Function.Injective toFun := by
    rw [injective_iff_map_eq_zero]
    intro z hz
    let b := Module.Basis.ofVectorSpace ℂ (FiniteSchwartzBruhat K)
    have hcoeff : ∀ i : Module.Basis.ofVectorSpaceIndex ℂ (FiniteSchwartzBruhat K),
        (TensorProduct.rid ℂ 𝓢(mixedSpace K, ℂ))
          ((LinearMap.lTensor 𝓢(mixedSpace K, ℂ) (b.coord i)) z) = 0 := by
      intro i
      ext xInf
      let evalInf : 𝓢(mixedSpace K, ℂ) →ₗ[ℂ] ℂ :=
        { toFun fInf := fInf xInf
          map_add' _ _ := rfl
          map_smul' _ _ := rfl }
      let mapFin : 𝓢(mixedSpace K, ℂ) ⊗[ℂ] FiniteSchwartzBruhat K →ₗ[ℂ]
          FiniteSchwartzBruhat K :=
        (TensorProduct.lid ℂ (FiniteSchwartzBruhat K)).toLinearMap.comp
          (LinearMap.rTensor (FiniteSchwartzBruhat K) evalInf)
      have hmapFin_eval (u : 𝓢(mixedSpace K, ℂ) ⊗[ℂ] FiniteSchwartzBruhat K)
          (xFin : FiniteAdeleRing (𝓞 K) K) :
          mapFin u xFin = toFun u ((InfiniteAdeleRing.ringEquiv_mixedSpace K).symm xInf, xFin) := by
        induction u using TensorProduct.inductionOn with
        | tmul fInf φ =>
          change (fInf xInf • φ) xFin =
            pureTensor fInf φ ((InfiniteAdeleRing.ringEquiv_mixedSpace K).symm xInf, xFin)
          rw [pureTensor_apply, RingEquiv.apply_symm_apply, FiniteSchwartzBruhat.smul_apply]
        | add u v ihu ihv =>
          simp [map_add, ihu, ihv]
      have hmapFin_z : mapFin z = 0 := by
        ext xFin
        rw [hmapFin_eval, hz]
        rfl
      have hcomm (u : 𝓢(mixedSpace K, ℂ) ⊗[ℂ] FiniteSchwartzBruhat K) :
          evalInf ((TensorProduct.rid ℂ 𝓢(mixedSpace K, ℂ))
            ((LinearMap.lTensor 𝓢(mixedSpace K, ℂ) (b.coord i)) u)) =
            b.coord i (mapFin u) := by
        induction u using TensorProduct.inductionOn with
        | tmul fInf φ =>
          change (b.coord i φ • fInf) xInf = b.coord i (fInf xInf • φ)
          rw [_root_.smul_apply, smul_eq_mul, map_smul, smul_eq_mul, mul_comm]
        | add u v ihu ihv =>
          simp [map_add, ihu, ihv]
      change evalInf ((TensorProduct.rid ℂ 𝓢(mixedSpace K, ℂ))
        ((LinearMap.lTensor 𝓢(mixedSpace K, ℂ) (b.coord i)) z)) = 0
      rw [hcomm, hmapFin_z, map_zero]
    have hz_repr : (LinearEquiv.lTensor 𝓢(mixedSpace K, ℂ) b.repr) z = 0 := by
      have hcoord_eq : ∀ i,
          (TensorProduct.rid ℂ 𝓢(mixedSpace K, ℂ))
            ((LinearMap.lTensor 𝓢(mixedSpace K, ℂ) (Finsupp.lapply i))
              ((LinearEquiv.lTensor 𝓢(mixedSpace K, ℂ) b.repr) z)) = 0 := by
        intro i
        change (TensorProduct.rid ℂ 𝓢(mixedSpace K, ℂ))
          ((LinearMap.lTensor 𝓢(mixedSpace K, ℂ) (Finsupp.lapply i))
            ((LinearMap.lTensor 𝓢(mixedSpace K, ℂ) b.repr.toLinearMap) z)) = 0
        rw [← LinearMap.lTensor_comp_apply]
        exact hcoeff i
      let eF := TensorProduct.finsuppRight ℂ ℂ 𝓢(mixedSpace K, ℂ) ℂ
        (Module.Basis.ofVectorSpaceIndex ℂ (FiniteSchwartzBruhat K))
      apply eF.injective
      rw [map_zero]
      ext i
      have hcomp (u : 𝓢(mixedSpace K, ℂ) ⊗[ℂ]
          (Module.Basis.ofVectorSpaceIndex ℂ (FiniteSchwartzBruhat K) →₀ ℂ)) :
          (TensorProduct.rid ℂ 𝓢(mixedSpace K, ℂ)) (eF u i) =
            (TensorProduct.rid ℂ 𝓢(mixedSpace K, ℂ))
              ((LinearMap.lTensor 𝓢(mixedSpace K, ℂ) (Finsupp.lapply i)) u) := by
        induction u using TensorProduct.inductionOn with
        | tmul fInf g =>
          simp [eF, TensorProduct.finsuppRight_apply]
        | add u v ihu ihv =>
          simp [map_add, ihu, ihv]
      exact (TensorProduct.rid ℂ 𝓢(mixedSpace K, ℂ)).injective
        (by rw [hcomp, hcoord_eq i, Finsupp.coe_zero, Pi.zero_apply, map_zero])
    exact (LinearEquiv.lTensor 𝓢(mixedSpace K, ℂ) b.repr).injective (by simpa using hz_repr)
  exact LinearEquiv.ofBijective toFun ⟨hinj, hsurj⟩

@[simp]
theorem tensorEquiv_tmul (fInf : 𝓢(mixedSpace K, ℂ)) (φ : FiniteSchwartzBruhat K) :
    tensorEquiv K (fInf ⊗ₜ[ℂ] φ) = pureTensor fInf φ := by rfl

/-! ### Hausdorff locally convex topology on `SchwartzBruhat K` -/

/-- The `ℝ`-linear inclusion `fInf ↦ pureTensor fInf φ` for a fixed finite Schwartz–Bruhat function
`φ`. -/
def pureTensorRightLinearMap (φ : FiniteSchwartzBruhat K) :
    𝓢(mixedSpace K, ℂ) →ₗ[ℝ] SchwartzBruhat K where
  toFun fInf := pureTensor fInf φ
  map_add' f₁ f₂ := pureTensor_add_left f₁ f₂ φ
  map_smul' r fInf := by
    ext x
    simp [mul_assoc]

@[simp]
theorem pureTensorRightLinearMap_apply (φ : FiniteSchwartzBruhat K) (fInf : 𝓢(mixedSpace K, ℂ)) :
    pureTensorRightLinearMap φ fInf = pureTensor fInf φ := by rfl

/-- The canonical locally convex inductive-limit topology on `SchwartzBruhat K`: the finest
locally convex real vector topology making every inclusion `fInf ↦ pureTensor fInf φ` continuous. -/
@[instance_reducible]
def instTopologicalSpace : TopologicalSpace (SchwartzBruhat K) :=
  TauCeti.finalLocallyConvexTopology (pureTensorRightLinearMap (K := K))

attribute [instance] instTopologicalSpace

instance instIsTopologicalAddGroup : IsTopologicalAddGroup (SchwartzBruhat K) := by
  change @IsTopologicalAddGroup (SchwartzBruhat K)
    (TauCeti.finalLocallyConvexTopology (pureTensorRightLinearMap (K := K))) _
  infer_instance

instance instContinuousSMulReal : ContinuousSMul ℝ (SchwartzBruhat K) := by
  change @ContinuousSMul ℝ (SchwartzBruhat K) _ _
    (TauCeti.finalLocallyConvexTopology (pureTensorRightLinearMap (K := K)))
  infer_instance

instance instLocallyConvexSpaceReal : LocallyConvexSpace ℝ (SchwartzBruhat K) := by
  change @LocallyConvexSpace ℝ (SchwartzBruhat K) _ _ _ _
    (TauCeti.finalLocallyConvexTopology (pureTensorRightLinearMap (K := K)))
  infer_instance

/-- Every pure-tensor inclusion `fInf ↦ pureTensor fInf φ` is continuous. -/
@[continuity, fun_prop]
theorem continuous_pureTensor_left (φ : FiniteSchwartzBruhat K) :
    Continuous (fun fInf : 𝓢(mixedSpace K, ℂ) ↦ pureTensor fInf φ) :=
  TauCeti.FinalLocallyConvexTopology.continuous (pureTensorRightLinearMap (K := K)) φ

/-- Universal property of the locally convex topology on `SchwartzBruhat K`: a `ℂ`-linear map
into a locally convex real topological vector space is continuous iff its composition with every
pure-tensor inclusion `fInf ↦ pureTensor fInf φ` is continuous. -/
theorem continuous_iff_continuous_comp_pureTensor {G : Type*} [AddCommGroup G]
    [Module ℝ G] [Module ℂ G] [IsScalarTower ℝ ℂ G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] [ContinuousSMul ℝ G] [LocallyConvexSpace ℝ G]
    (g : SchwartzBruhat K →ₗ[ℂ] G) :
    Continuous g ↔ ∀ φ : FiniteSchwartzBruhat K,
      Continuous (fun fInf : 𝓢(mixedSpace K, ℂ) ↦ g (pureTensor fInf φ)) :=
  TauCeti.FinalLocallyConvexTopology.continuous_iff_continuous_comp
    (pureTensorRightLinearMap (K := K)) g

/-- Multiplication by `i` is continuous on `SchwartzBruhat K`, hence complex scalar multiplication
is continuous. -/
instance instContinuousSMulComplex : ContinuousSMul ℂ (SchwartzBruhat K) := by
  have hI : Continuous (fun f : SchwartzBruhat K ↦ Complex.I • f) := by
    let mI : SchwartzBruhat K →ₗ[ℂ] SchwartzBruhat K :=
      Complex.I • LinearMap.id
    have hmI : Continuous mI := (continuous_iff_continuous_comp_pureTensor mI).mpr fun φ ↦ by
      have h : (fun fInf : 𝓢(mixedSpace K, ℂ) ↦ mI (pureTensor fInf φ)) =
          (fun fInf ↦ pureTensor fInf φ) ∘ (fun fInf ↦ Complex.I • fInf) := by
        ext fInf x
        simp [mI, mul_assoc]
      rw [h]
      exact (continuous_pureTensor_left φ).comp (continuous_const_smul Complex.I)
    exact hmI
  refine ⟨?_⟩
  have hdecomp : (fun p : ℂ × SchwartzBruhat K ↦ p.1 • p.2) =
      fun p ↦ p.1.re • p.2 + p.1.im • (Complex.I • p.2) := by
    ext ⟨c, f⟩ x
    simp only [smul_apply, add_apply, real_smul_apply]
    have hc : c = (c.re : ℂ) + (c.im : ℂ) * Complex.I := (Complex.re_add_im c).symm
    conv_lhs => rw [hc]
    ring
  rw [hdecomp]
  exact ((Complex.continuous_re.comp continuous_fst).smul continuous_snd).add
    ((Complex.continuous_im.comp continuous_fst).smul (hI.comp continuous_snd))

/-- For each fixed finite adele `xFin`, the archimedean slice map `archSlice xFin` is continuous
as a `ℂ`-linear map `SchwartzBruhat K →L[ℂ] 𝓢(mixedSpace K, ℂ)`. -/
def archSliceCLM (xFin : FiniteAdeleRing (𝓞 K) K) :
    SchwartzBruhat K →L[ℂ] 𝓢(mixedSpace K, ℂ) :=
  { archSlice xFin with
    cont := (continuous_iff_continuous_comp_pureTensor (archSlice xFin)).mpr fun φ ↦ by
      have h : (fun fInf : 𝓢(mixedSpace K, ℂ) ↦ archSlice xFin (pureTensor fInf φ)) =
          fun fInf ↦ φ xFin • fInf := funext fun fInf ↦ archSlice_pureTensor xFin fInf φ
      rw [h]
      exact continuous_const_smul (φ xFin) }

@[simp]
theorem archSliceCLM_apply (xFin : FiniteAdeleRing (𝓞 K) K) (f : SchwartzBruhat K) :
    archSliceCLM xFin f = archSlice xFin f := by rfl

/-- The locally convex topology on `SchwartzBruhat K` is Hausdorff (`T2Space`): distinct
Schwartz–Bruhat functions are separated by their continuous archimedean slices `archSliceCLM`. -/
instance instT2Space : T2Space (SchwartzBruhat K) := by
  refine ⟨fun f g hne ↦ ?_⟩
  have hne_pt : ∃ x : AdeleRing (𝓞 K) K, f x ≠ g x := by
    by_contra h
    push Not at h
    exact hne (ext h)
  obtain ⟨x, hx⟩ := hne_pt
  have hslice_ne : archSliceCLM x.2 f ≠ archSliceCLM x.2 g := by
    intro heq
    have hval := congrArg (fun h : 𝓢(mixedSpace K, ℂ) ↦
      h (InfiniteAdeleRing.ringEquiv_mixedSpace K x.1)) heq
    simp only [archSliceCLM_apply, archSlice_apply, RingEquiv.symm_apply_apply] at hval
    exact hx hval
  obtain ⟨U, V, hUo, hVo, hfU, hgV, hdisj⟩ := t2_separation hslice_ne
  exact ⟨archSliceCLM x.2 ⁻¹' U, archSliceCLM x.2 ⁻¹' V,
    hUo.preimage (archSliceCLM x.2).continuous,
    hVo.preimage (archSliceCLM x.2).continuous,
    hfU, hgV, hdisj.preimage _⟩

/-- Lift any continuous `ℂ`-linear operator `T : 𝓢(mixedSpace K, ℂ) →L[ℂ] 𝓢(mixedSpace K, ℂ)` to
a continuous `ℂ`-linear operator on `SchwartzBruhat K` acting on the archimedean factor:
`liftArchCLM T (pureTensor fInf φ) = pureTensor (T fInf) φ`. -/
def liftArchCLM (T : 𝓢(mixedSpace K, ℂ) →L[ℂ] 𝓢(mixedSpace K, ℂ)) :
    SchwartzBruhat K →L[ℂ] SchwartzBruhat K :=
  let lin : SchwartzBruhat K →ₗ[ℂ] SchwartzBruhat K :=
    (tensorEquiv K).toLinearMap.comp
      ((LinearMap.rTensor (FiniteSchwartzBruhat K) T.toLinearMap).comp
        (tensorEquiv K).symm.toLinearMap)
  { lin with
    cont := (continuous_iff_continuous_comp_pureTensor lin).mpr fun φ ↦ by
      have h : (fun fInf : 𝓢(mixedSpace K, ℂ) ↦ lin (pureTensor fInf φ)) =
          (fun fInf ↦ pureTensor fInf φ) ∘ T := by
        ext fInf x
        have h1 : (tensorEquiv K).symm (pureTensor fInf φ) = fInf ⊗ₜ[ℂ] φ := by
          apply (tensorEquiv K).injective
          simp
        simp [lin, h1]
      rw [h]
      exact (continuous_pureTensor_left φ).comp T.continuous }

/-- Action of `liftArchCLM T` on pure tensors. -/
@[simp]
theorem liftArchCLM_pureTensor (T : 𝓢(mixedSpace K, ℂ) →L[ℂ] 𝓢(mixedSpace K, ℂ))
    (fInf : 𝓢(mixedSpace K, ℂ)) (φ : FiniteSchwartzBruhat K) :
    liftArchCLM T (pureTensor fInf φ) = pureTensor (T fInf) φ := by
  have h1 : (tensorEquiv K).symm (pureTensor fInf φ) = fInf ⊗ₜ[ℂ] φ := by
    apply (tensorEquiv K).injective
    simp
  simp [liftArchCLM, h1]

/-- Action of `liftArchCLM T` commutes with archimedean slices. -/
theorem archSlice_liftArchCLM (T : 𝓢(mixedSpace K, ℂ) →L[ℂ] 𝓢(mixedSpace K, ℂ))
    (xFin : FiniteAdeleRing (𝓞 K) K) (f : SchwartzBruhat K) :
    archSlice xFin (liftArchCLM T f) = T (archSlice xFin f) := by
  induction f using SchwartzBruhat.induction_on with
  | hpure fInf φ =>
    simp [map_smul]
  | hzero => simp
  | hadd f g ihf ihg => simp [map_add, ihf, ihg]
  | hsmul c f ihf => simp [map_smul, ihf]

/-- Right-multiplicative pullback by an idele `g : IdeleGroup (𝓞 K) K` as a continuous
`ℂ`-linear operator on `SchwartzBruhat K`: `(idelePullbackCLM g f) x = f (x * g)`. -/
def idelePullbackCLM (g : IdeleGroup (𝓞 K) K) :
    SchwartzBruhat K →L[ℂ] SchwartzBruhat K := by
  let a : mixedSpace K := InfiniteAdeleRing.ringEquiv_mixedSpace K (g : AdeleRing (𝓞 K) K).1
  let a_inv : mixedSpace K :=
    InfiniteAdeleRing.ringEquiv_mixedSpace K ((g⁻¹ : IdeleGroup (𝓞 K) K) : AdeleRing (𝓞 K) K).1
  have ha_mul : a * a_inv = 1 := by
    rw [← map_mul, ← AdeleRing.fst_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one,
      Prod.fst_one, map_one]
  have ha_mul' : a_inv * a = 1 := by
    rw [mul_comm, ha_mul]
  let mulA : mixedSpace K ≃L[ℝ] mixedSpace K :=
    { toFun x := x * a
      invFun x := x * a_inv
      map_add' x y := add_mul x y a
      map_smul' r x := by simp
      left_inv x := by dsimp; rw [mul_assoc, ha_mul, mul_one]
      right_inv x := by dsimp; rw [mul_assoc, ha_mul', mul_one]
      continuous_toFun := continuous_id.mul continuous_const
      continuous_invFun := continuous_id.mul continuous_const }
  let Tinf : 𝓢(mixedSpace K, ℂ) →L[ℂ] 𝓢(mixedSpace K, ℂ) :=
    SchwartzMap.compCLMOfContinuousLinearEquiv ℂ mulA
  let gFin : (FiniteAdeleRing (𝓞 K) K)ˣ := IdeleGroup.toFiniteIdele (𝓞 K) K g
  let Tfin : FiniteSchwartzBruhat K →ₗ[ℂ] FiniteSchwartzBruhat K :=
    { toFun := FiniteSchwartzBruhat.mulPullback gFin
      map_add' _ _ := by ext; rfl
      map_smul' _ _ := by ext; rfl }
  let lin : SchwartzBruhat K →ₗ[ℂ] SchwartzBruhat K :=
    (tensorEquiv K).toLinearMap.comp
      ((TensorProduct.map Tinf.toLinearMap Tfin).comp (tensorEquiv K).symm.toLinearMap)
  exact
    { lin with
      cont := (continuous_iff_continuous_comp_pureTensor lin).mpr fun φ ↦ by
        have h : (fun fInf : 𝓢(mixedSpace K, ℂ) ↦ lin (pureTensor fInf φ)) =
            (fun fInf ↦ pureTensor fInf (Tfin φ)) ∘ Tinf := by
          ext fInf x
          have h1 : (tensorEquiv K).symm (pureTensor fInf φ) = fInf ⊗ₜ[ℂ] φ := by
            apply (tensorEquiv K).injective
            simp
          simp [lin, h1]
        rw [h]
        exact (continuous_pureTensor_left (Tfin φ)).comp Tinf.continuous }

/-- Evaluation formula for `idelePullbackCLM g f`: `(idelePullbackCLM g f) x = f (x * g)`. -/
@[simp]
theorem idelePullbackCLM_apply (g : IdeleGroup (𝓞 K) K) (f : SchwartzBruhat K)
    (x : AdeleRing (𝓞 K) K) :
    idelePullbackCLM g f x = f (x * (g : AdeleRing (𝓞 K) K)) := by
  induction f using SchwartzBruhat.induction_on with
  | hpure fInf φ =>
    have h1 : (tensorEquiv K).symm (pureTensor fInf φ) = fInf ⊗ₜ[ℂ] φ := by
      apply (tensorEquiv K).injective
      simp
    simp only [idelePullbackCLM, ContinuousLinearMap.coe_mk', LinearMap.comp_apply,
      LinearEquiv.coe_coe, h1, TensorProduct.map_tmul, ContinuousLinearMap.coe_coe,
      tensorEquiv_tmul, pureTensor_apply, SchwartzMap.compCLMOfContinuousLinearEquiv_apply,
      Function.comp_apply, ContinuousLinearEquiv.coe_mk, LinearEquiv.coe_mk, LinearMap.coe_mk,
      AddHom.coe_mk, FiniteSchwartzBruhat.mulPullback_apply, IdeleGroup.coe_toFiniteIdele]
    rw [AdeleRing.fst_mul, (InfiniteAdeleRing.ringEquiv_mixedSpace K).map_mul]
    rfl
  | hzero => simp
  | hadd f₁ f₂ ih₁ ih₂ => simp [map_add, ih₁, ih₂]
  | hsmul c f₁ ih₁ => simp [map_smul, ih₁]

end SchwartzBruhat

end GlobalSchwartzBruhat

end NumberField.AdelicTheta
