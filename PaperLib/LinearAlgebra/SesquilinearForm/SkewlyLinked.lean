/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.LinearAlgebra.SesquilinearForm.IndefiniteHermitian
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Hermitian

import PaperLib.LinearAlgebra.SesquilinearForm.Adjoint

/-!
# Skewly-Linked Neutral Subspaces and the Four-Block Witt Splitting

Skewly-linked pairs of totally isotropic (neutral) subspaces for sesquilinear maps, biorthogonal
bases and dimension equality over $\mathbb{C}$, radical complement nondegeneracy, and the
Gohberg--Lancaster--Rodman four-block Witt splitting of a finite-dimensional nondegenerate complex
Hermitian space relative to an arbitrary subspace. All results are proved unconditionally under
standard Lean axioms.

## Main definitions

* `PaperLib.Submodule.IsSkewlyLinked`: predicate expressing that two submodules $U, W \le M_0$
  are totally isotropic for a $(\sigma, \sigma')$-sesquilinear map $B$ and that $B|_{U \times W}$
  is left- and right-separating.
* `PaperLib.Submodule.IsSkewlyLinked.biorthogonalBasis`: unique $\mathbb{C}$-basis of $W$
  biorthogonal to a given finite $\mathbb{C}$-basis of $U$ when $U, W$ are skewly linked.

## Main results

* `PaperLib.Submodule.isSkewlyLinked_iff`,
  `PaperLib.Submodule.isSkewlyLinked_iff_inf_orthogonalBilin_eq_bot`: characterizations of
  skewly-linked submodules, including via trivial intersections $U \sqcap W^\perp = \bot =
  W \sqcap U^\perp$ under reflexivity.
* `PaperLib.Submodule.IsSkewlyLinked.inf_eq_bot`, `PaperLib.Submodule.IsSkewlyLinked.disjoint`,
  `PaperLib.Submodule.IsSkewlyLinked.nondegenerate_domRestrict_sup`: disjointness and
  nondegeneracy on $U \sqcup W$ under reflexivity.
* `PaperLib.Submodule.IsSkewlyLinked.finrank_eq`,
  `PaperLib.Submodule.IsSkewlyLinked.existsUnique_biorthogonal_basis`: complex dimension equality
  $\mathrm{finrank}_{\mathbb{C}}\, U = \mathrm{finrank}_{\mathbb{C}}\, W$ and unique biorthogonal
  basis $B(b_{U, i}, b_{W, j}) = \delta_{i j}$.
* `PaperLib.Submodule.isSkewlyLinked_span_singleton_iff`: line criterion for complex lines
  `ℂ ∙ u` and `ℂ ∙ w`.
* `PaperLib.LinearMap.IsRefl.nondegenerate_domRestrict_of_inf_orthogonalBilin_compl`: radical
  complement $M_1$ of $M := N \sqcap N^\perp$ in $N$ satisfies $M_1 \le M^\perp$ and has
  nondegenerate restriction.
* `PaperLib.LinearMap.IsSymm.exists_isSkewlyLinked_le_orthogonalBilin`,
  `PaperLib.LinearMap.IsSymm.four_subspace_witt_splitting`,
  `PaperLib.LinearMap.IsSymm.exists_four_block_witt_basis`: Gram half-correction construction of
  a skewly-linked partner $M_2 \le M_1^\perp$ to $M$, four-summand Witt decomposition
  $V = M \oplus M_1 \oplus M_2 \oplus M_3$, and adapted four-block Gram matrix representation.
* `PaperLib.LinearMap.exists_disjoint_isTotallyIsotropic_not_isSkewlyLinked_fin_four`:
  orthogonal-isotropic sharpness counterexample on `Fin 4 → ℂ`.

## References

* J. Bognár, *Indefinite Inner Product Spaces*, Springer, 1974,
  doi:10.1007/978-3-642-65567-8.
* I. Gohberg, P. Lancaster, and L. Rodman, *Indefinite Linear Algebra and Applications*,
  Birkhäuser, 2005, doi:10.1007/b137517.
* W. Scharlau, *Quadratic and Hermitian Forms*, Grundlehren der mathematischen Wissenschaften
  270, Springer, 1985, doi:10.1007/978-3-642-69971-9.
* E. Artin, *Geometric Algebra*, Interscience, 1957.

## Tags

sesquilinear form, skewly linked, totally isotropic, biorthogonal basis, Witt splitting
-/

public section

private lemma coe_basis_sum_equivFun {ι V : Type*} [Fintype ι] [AddCommGroup V] [Module ℂ V]
    {U : Submodule ℂ V} (bU : Module.Basis ι ℂ U) {u : V} (hu : u ∈ U) :
    u = ∑ i : ι, bU.equivFun ⟨u, hu⟩ i • (bU i : V) := by
  simpa only [map_sum, map_smul, Submodule.coe_subtype] using
    congrArg U.subtype (bU.sum_equivFun ⟨u, hu⟩).symm

/-! ### Section 1: Skewly-Linked Subspaces at General Sesquilinear Generality -/

open Submodule

namespace PaperLib.Submodule

section SkewlyLinkedGeneral

variable {R S M₀ P : Type*} [CommSemiring R] [CommSemiring S]
  [AddCommMonoid M₀] [Module R M₀] [AddCommMonoid P] [Module S P] {σ σ' : R →+* S}

/-- Two $R$-submodules $U, W \le M_0$ are **skewly linked** with respect to a
$(\sigma, \sigma')$-sesquilinear map $B \colon M_0 \times M_0 \to P$ if both $U$ and $W$ are
totally isotropic for $B$ and the restricted pairing $B|_{U \times W}$ is left- and
right-separating. -/
@[expose]
def IsSkewlyLinked (B : M₀ →ₛₗ[σ] M₀ →ₛₗ[σ'] P) (U W : Submodule R M₀) : Prop :=
  U.IsTotallyIsotropic B ∧ W.IsTotallyIsotropic B ∧
    (∀ u ∈ U, (∀ w ∈ W, B u w = 0) → u = 0) ∧
    (∀ w ∈ W, (∀ u ∈ U, B u w = 0) → w = 0)

/-- Unfolding lemma for `PaperLib.Submodule.IsSkewlyLinked`. -/
theorem isSkewlyLinked_def (B : M₀ →ₛₗ[σ] M₀ →ₛₗ[σ'] P) (U W : Submodule R M₀) :
    IsSkewlyLinked B U W =
      (U.IsTotallyIsotropic B ∧ W.IsTotallyIsotropic B ∧
        (∀ u ∈ U, (∀ w ∈ W, B u w = 0) → u = 0) ∧
        (∀ w ∈ W, (∀ u ∈ U, B u w = 0) → w = 0)) := rfl

/-- Characterization of `PaperLib.Submodule.IsSkewlyLinked`. -/
theorem isSkewlyLinked_iff {B : M₀ →ₛₗ[σ] M₀ →ₛₗ[σ'] P} {U W : Submodule R M₀} :
    IsSkewlyLinked B U W ↔
      U.IsTotallyIsotropic B ∧ W.IsTotallyIsotropic B ∧
        (∀ u ∈ U, (∀ w ∈ W, B u w = 0) → u = 0) ∧
        (∀ w ∈ W, (∀ u ∈ U, B u w = 0) → w = 0) := Iff.rfl

/-- The left submodule $U$ of a skewly-linked pair is totally isotropic for $B$. -/
theorem IsSkewlyLinked.isTotallyIsotropic_left {B : M₀ →ₛₗ[σ] M₀ →ₛₗ[σ'] P}
    {U W : Submodule R M₀} (h : IsSkewlyLinked B U W) : U.IsTotallyIsotropic B := h.1

/-- The right submodule $W$ of a skewly-linked pair is totally isotropic for $B$. -/
theorem IsSkewlyLinked.isTotallyIsotropic_right {B : M₀ →ₛₗ[σ] M₀ →ₛₗ[σ'] P}
    {U W : Submodule R M₀} (h : IsSkewlyLinked B U W) : W.IsTotallyIsotropic B := h.2.1

/-- Left separation of $B$ on a skewly-linked pair $(U, W)$: if $u \in U$ pairs to zero against
every $w \in W$, then $u = 0$. -/
theorem IsSkewlyLinked.eq_zero_left {B : M₀ →ₛₗ[σ] M₀ →ₛₗ[σ'] P}
    {U W : Submodule R M₀} (h : IsSkewlyLinked B U W) {u : M₀} (hu : u ∈ U)
    (hw : ∀ w ∈ W, B u w = 0) : u = 0 :=
  h.2.2.1 u hu hw

/-- Right separation of $B$ on a skewly-linked pair $(U, W)$: if $w \in W$ pairs to zero against
every $u \in U$, then $w = 0$. -/
theorem IsSkewlyLinked.eq_zero_right {B : M₀ →ₛₗ[σ] M₀ →ₛₗ[σ'] P}
    {U W : Submodule R M₀} (h : IsSkewlyLinked B U W) {w : M₀} (hw : w ∈ W)
    (hu : ∀ u ∈ U, B u w = 0) : w = 0 :=
  h.2.2.2 w hw hu

/-- The zero submodule $\bot$ is skewly linked to $\bot$ with respect to every sesquilinear map. -/
@[simp]
theorem isSkewlyLinked_bot (B : M₀ →ₛₗ[σ] M₀ →ₛₗ[σ'] P) :
    IsSkewlyLinked B (⊥ : Submodule R M₀) ⊥ := by
  rw [isSkewlyLinked_iff]
  simp

/-- Symmetry of `PaperLib.Submodule.IsSkewlyLinked` when $B$ is reflexive (`B.IsRefl`). -/
theorem IsSkewlyLinked.symm {B : M₀ →ₛₗ[σ] M₀ →ₛₗ[σ'] P} (hB : B.IsRefl)
    {U W : Submodule R M₀} (h : IsSkewlyLinked B U W) : IsSkewlyLinked B W U :=
  ⟨h.isTotallyIsotropic_right, h.isTotallyIsotropic_left,
    fun _ hw hu ↦ h.eq_zero_right hw fun u huU ↦ hB.eq_zero (hu u huU),
    fun _ hu hw ↦ h.eq_zero_left hu fun w hwW ↦ hB.eq_zero (hw w hwW)⟩

/-- Commutativity of `PaperLib.Submodule.IsSkewlyLinked` when $B$ is reflexive (`B.IsRefl`). -/
theorem isSkewlyLinked_comm {B : M₀ →ₛₗ[σ] M₀ →ₛₗ[σ'] P} (hB : B.IsRefl)
    {U W : Submodule R M₀} : IsSkewlyLinked B U W ↔ IsSkewlyLinked B W U :=
  ⟨fun h ↦ h.symm hB, fun h ↦ h.symm hB⟩

/-- Under a reflexive sesquilinear map `B.IsRefl`, $U$ and $W$ are skewly linked if and only if
both are totally isotropic for $B$ and $U \sqcap W^\perp = \bot = W \sqcap U^\perp$. -/
theorem isSkewlyLinked_iff_inf_orthogonalBilin_eq_bot {B : M₀ →ₛₗ[σ] M₀ →ₛₗ[σ'] P}
    (hB : B.IsRefl) {U W : Submodule R M₀} :
    IsSkewlyLinked B U W ↔
      U.IsTotallyIsotropic B ∧ W.IsTotallyIsotropic B ∧
        U ⊓ W.orthogonalBilin B = ⊥ ∧ W ⊓ U.orthogonalBilin B = ⊥ := by
  rw [isSkewlyLinked_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr ?_ ?_
  · refine ⟨fun h ↦ eq_bot_iff.mpr fun u ⟨huU, huW⟩ ↦ ?_, fun h u huU huW ↦ ?_⟩
    · rw [mem_bot]
      exact h u huU fun w hwW ↦ hB.eq_zero (huW w hwW)
    · have hmem : u ∈ U ⊓ W.orthogonalBilin B :=
        ⟨huU, fun w hwW ↦ hB.eq_zero (huW w hwW)⟩
      rwa [h, mem_bot] at hmem
  · refine ⟨fun h ↦ eq_bot_iff.mpr fun w ⟨hwW, hwU⟩ ↦ ?_, fun h w hwW hwU ↦ ?_⟩
    · rw [mem_bot]
      exact h w hwW hwU
    · have hmem : w ∈ W ⊓ U.orthogonalBilin B := ⟨hwW, hwU⟩
      rwa [h, mem_bot] at hmem

/-- Skewly-linked submodules intersect trivially: $U \sqcap W = \bot$. -/
theorem IsSkewlyLinked.inf_eq_bot {B : M₀ →ₛₗ[σ] M₀ →ₛₗ[σ'] P}
    {U W : Submodule R M₀} (h : IsSkewlyLinked B U W) : U ⊓ W = ⊥ := by
  rw [eq_bot_iff]
  intro x ⟨hxU, hxW⟩
  rw [mem_bot]
  exact h.eq_zero_left hxU fun w hw ↦
    isTotallyIsotropic_iff.mp h.isTotallyIsotropic_right x hxW w hw

/-- Skewly-linked submodules are disjoint (`Disjoint U W`). -/
theorem IsSkewlyLinked.disjoint {B : M₀ →ₛₗ[σ] M₀ →ₛₗ[σ'] P}
    {U W : Submodule R M₀} (h : IsSkewlyLinked B U W) : Disjoint U W :=
  disjoint_iff.mpr h.inf_eq_bot

/-- Under a reflexive sesquilinear map `B.IsRefl`, the restriction of $B$ to the internal direct
sum $U \sqcup W$ of two skewly-linked submodules is nondegenerate. -/
theorem IsSkewlyLinked.nondegenerate_domRestrict_sup {B : M₀ →ₛₗ[σ] M₀ →ₛₗ[σ'] P}
    (hB : B.IsRefl) {U W : Submodule R M₀} (h : IsSkewlyLinked B U W) :
    (B.domRestrict₁₂ (U ⊔ W) (U ⊔ W)).Nondegenerate := by
  rw [(hB.domRestrict (U ⊔ W)).nondegenerate_iff_separatingLeft_sesq]
  rintro ⟨z, hz⟩ hzero
  apply Subtype.ext
  obtain ⟨u, hu, w, hw, hsum⟩ := mem_sup.mp hz
  have hu0 : u = 0 := h.eq_zero_left hu fun w' hw' ↦ by
    have hzw' : B z w' = 0 := hzero ⟨w', mem_sup_right hw'⟩
    have hww' : B w w' = 0 := isTotallyIsotropic_iff.mp h.isTotallyIsotropic_right w hw w' hw'
    rwa [← hsum, map_add, LinearMap.add_apply, hww', add_zero] at hzw'
  rw [hu0, zero_add] at hsum
  subst hsum
  exact h.eq_zero_right hw fun u' hu' ↦ hB.eq_zero (hzero ⟨u', mem_sup_left hu'⟩ : B w u' = 0)

end SkewlyLinkedGeneral

/-! ### Section 2: Dimension Equality and Biorthogonal Bases over `ℂ` -/

section SkewlyLinkedComplex

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- Finite-dimensional complex subspaces $U, W \le V$ skewly linked with respect to a complex
sesquilinear form $B$ have equal dimension: $\mathrm{finrank}_{\mathbb{C}}\, U =
\mathrm{finrank}_{\mathbb{C}}\, W$. -/
theorem IsSkewlyLinked.finrank_eq {B : V →ₛₗ[starRingEnd ℂ] V →ₗ[ℂ] ℂ}
    {U W : Submodule ℂ V} [Module.Finite ℂ U] [Module.Finite ℂ W]
    (h : IsSkewlyLinked B U W) : Module.finrank ℂ U = Module.finrank ℂ W := by
  let b : U →ₛₗ[starRingEnd ℂ] W →ₗ[ℂ] ℂ := B.domRestrict₁₂ U W
  have hL : TauCeti.leftRadical b = ⊥ := by
    rw [eq_bot_iff]
    intro u hu
    rw [mem_bot]
    exact Subtype.ext <| h.eq_zero_left u.2 fun w hw ↦
      (TauCeti.mem_leftRadical_iff b u).mp hu ⟨w, hw⟩
  have hR : TauCeti.rightRadical b = ⊥ := by
    rw [eq_bot_iff]
    intro w hw
    rw [mem_bot]
    exact Subtype.ext <| h.eq_zero_right w.2 fun u hu ↦
      (TauCeti.mem_rightRadical_iff b w).mp hw ⟨u, hu⟩
  have hdim := TauCeti.finrank_add_finrank_rightRadical_eq (σ' := starRingEnd ℂ) b
  rw [hL, hR, finrank_bot, finrank_bot, add_zero, add_zero] at hdim
  exact hdim

private lemma eq_zero_of_forall_apply_basis_eq_zero {ι : Type*} [Finite ι]
    {B : V →ₛₗ[starRingEnd ℂ] V →ₗ[ℂ] ℂ} {U W : Submodule ℂ V}
    (h : IsSkewlyLinked B U W) (bU : Module.Basis ι ℂ U) {w : V} (hw : w ∈ W)
    (hbw : ∀ i : ι, B (bU i) w = 0) : w = 0 := by
  cases nonempty_fintype ι
  refine h.eq_zero_right hw fun u hu ↦ ?_
  rw [coe_basis_sum_equivFun bU hu, LinearMap.map_sum₂]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [LinearMap.map_smulₛₗ₂, hbw i, smul_zero]

/-- For skewly-linked complex subspaces $U, W \le V$ and a finite $\mathbb{C}$-basis `bU` of $U$,
there exists a $\mathbb{C}$-basis `bW` of $W$ satisfying
`∀ i j, B (bU i) (bW j) = if i = j then 1 else 0`. -/
theorem IsSkewlyLinked.exists_biorthogonal_basis {ι : Type*} [Finite ι] [DecidableEq ι]
    {B : V →ₛₗ[starRingEnd ℂ] V →ₗ[ℂ] ℂ} {U W : Submodule ℂ V}
    (h : IsSkewlyLinked B U W) (bU : Module.Basis ι ℂ U) :
    ∃ bW : Module.Basis ι ℂ W, ∀ i j : ι, B (bU i) (bW j) = if i = j then 1 else 0 := by
  cases nonempty_fintype ι
  have : Module.Finite ℂ U := Module.Finite.of_basis bU
  let φ : W →ₗ[ℂ] (ι → ℂ) := LinearMap.pi fun i ↦ (B (bU i)).comp W.subtype
  have hinj : Function.Injective φ := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro w hw
    rw [mem_bot]
    exact Subtype.ext <| eq_zero_of_forall_apply_basis_eq_zero h bU w.2 fun i ↦
      congrFun (LinearMap.mem_ker.mp hw) i
  have : Module.Finite ℂ W := Module.Finite.of_injective φ hinj
  have hdim : Module.finrank ℂ W = Module.finrank ℂ (ι → ℂ) := by
    rw [← h.finrank_eq, Module.finrank_eq_card_basis bU, Module.finrank_fintype_fun_eq_card]
  let e : W ≃ₗ[ℂ] (ι → ℂ) := φ.linearEquivOfInjective hinj hdim
  refine ⟨(Pi.basisFun ℂ ι).map e.symm, fun i j ↦ ?_⟩
  have hev : φ (e.symm (Pi.basisFun ℂ ι j)) = Pi.single j 1 := by
    change e (e.symm (Pi.basisFun ℂ ι j)) = Pi.single j 1
    rw [LinearEquiv.apply_symm_apply, Pi.basisFun_apply]
  simpa only [φ, Module.Basis.map_apply, LinearMap.pi_apply, LinearMap.comp_apply, coe_subtype,
    Pi.single_apply] using congrFun hev i

/-- Given skewly-linked complex subspaces $U, W \le V$ and a finite $\mathbb{C}$-basis `bU` of $U$,
`h.biorthogonalBasis bU` is the dual $\mathbb{C}$-basis of $W$ characterized by
`B (bU i) (bW j) = if i = j then 1 else 0`. -/
@[expose]
noncomputable def IsSkewlyLinked.biorthogonalBasis {ι : Type*} [Finite ι] [DecidableEq ι]
    {B : V →ₛₗ[starRingEnd ℂ] V →ₗ[ℂ] ℂ} {U W : Submodule ℂ V}
    (h : IsSkewlyLinked B U W) (bU : Module.Basis ι ℂ U) : Module.Basis ι ℂ W :=
  Classical.choose (h.exists_biorthogonal_basis bU)

/-- Unfolding lemma for `PaperLib.Submodule.IsSkewlyLinked.biorthogonalBasis`. -/
theorem IsSkewlyLinked.biorthogonalBasis_def {ι : Type*} [Finite ι] [DecidableEq ι]
    {B : V →ₛₗ[starRingEnd ℂ] V →ₗ[ℂ] ℂ} {U W : Submodule ℂ V}
    (h : IsSkewlyLinked B U W) (bU : Module.Basis ι ℂ U) :
    h.biorthogonalBasis bU = Classical.choose (h.exists_biorthogonal_basis bU) := rfl

@[simp, grind =]
theorem IsSkewlyLinked.apply_biorthogonalBasis {ι : Type*} [Finite ι] [DecidableEq ι]
    {B : V →ₛₗ[starRingEnd ℂ] V →ₗ[ℂ] ℂ} {U W : Submodule ℂ V}
    (h : IsSkewlyLinked B U W) (bU : Module.Basis ι ℂ U) (i j : ι) :
    B (bU i) (h.biorthogonalBasis bU j) = if i = j then 1 else 0 :=
  Classical.choose_spec (h.exists_biorthogonal_basis bU) i j

/-- Under a Hermitian form `B.IsSymm`, `h.biorthogonalBasis bU` also satisfies the reversed
biorthogonality relation `B (bW j) (bU i) = if i = j then 1 else 0`. -/
theorem IsSkewlyLinked.biorthogonalBasis_apply_of_isSymm {ι : Type*} [Finite ι] [DecidableEq ι]
    {B : V →ₛₗ[starRingEnd ℂ] V →ₗ[ℂ] ℂ} {U W : Submodule ℂ V}
    (h : IsSkewlyLinked B U W) (hB : B.IsSymm) (bU : Module.Basis ι ℂ U) (i j : ι) :
    B (h.biorthogonalBasis bU j) (bU i) = if i = j then 1 else 0 := by
  rw [← hB.eq (bU i) (h.biorthogonalBasis bU j), h.apply_biorthogonalBasis]
  split_ifs <;> simp

/-- Characterization of `h.biorthogonalBasis bU` as the unique basis of $W$ biorthogonal to `bU`. -/
theorem IsSkewlyLinked.eq_biorthogonalBasis_iff {ι : Type*} [Finite ι] [DecidableEq ι]
    {B : V →ₛₗ[starRingEnd ℂ] V →ₗ[ℂ] ℂ} {U W : Submodule ℂ V}
    (h : IsSkewlyLinked B U W) (bU : Module.Basis ι ℂ U) (bW : Module.Basis ι ℂ W) :
    bW = h.biorthogonalBasis bU ↔ ∀ i j : ι, B (bU i) (bW j) = if i = j then 1 else 0 := by
  refine ⟨fun heq ↦ heq ▸ h.apply_biorthogonalBasis bU, fun hbW ↦ DFunLike.ext _ _ fun j ↦ ?_⟩
  apply Subtype.ext
  refine sub_eq_zero.mp (eq_zero_of_forall_apply_basis_eq_zero h bU
    (sub_mem (bW j).2 (h.biorthogonalBasis bU j).2) fun i ↦ ?_)
  rw [map_sub, hbW i j, h.apply_biorthogonalBasis bU i j, sub_self]

/-- **Existence and uniqueness of a biorthogonal basis**: for skewly-linked complex subspaces
$U, W \le V$ and any finite basis `bU` of $U$, there exists a unique basis `bW` of $W$ satisfying
`∀ i j, B (bU i) (bW j) = if i = j then 1 else 0`. -/
theorem IsSkewlyLinked.existsUnique_biorthogonal_basis {ι : Type*} [Finite ι] [DecidableEq ι]
    {B : V →ₛₗ[starRingEnd ℂ] V →ₗ[ℂ] ℂ} {U W : Submodule ℂ V}
    (h : IsSkewlyLinked B U W) (bU : Module.Basis ι ℂ U) :
    ∃! bW : Module.Basis ι ℂ W, ∀ i j : ι, B (bU i) (bW j) = if i = j then 1 else 0 :=
  ⟨h.biorthogonalBasis bU, h.apply_biorthogonalBasis bU,
    fun bW hbW ↦ (h.eq_biorthogonalBasis_iff bU bW).mpr hbW⟩

private lemma isTotallyIsotropic_span_singleton {B : V →ₛₗ[starRingEnd ℂ] V →ₗ[ℂ] ℂ} {x : V}
    (hxx : B x x = 0) : (ℂ ∙ x).IsTotallyIsotropic B := by
  rw [isTotallyIsotropic_iff_forall_apply_self_eq_zero]
  intro z hz
  obtain ⟨c, rfl⟩ := mem_span_singleton.mp hz
  rw [map_smul, LinearMap.map_smulₛₗ₂, hxx, smul_zero, smul_zero]

/-- **Line criterion for `PaperLib.Submodule.IsSkewlyLinked` over `ℂ`**: given $u \neq 0$, the
complex lines `ℂ ∙ u` and `ℂ ∙ w` are skewly linked for $B$ if and only if $B(u, u) = 0$,
$B(w, w) = 0$, and $B(u, w) \neq 0$. -/
theorem isSkewlyLinked_span_singleton_iff {B : V →ₛₗ[starRingEnd ℂ] V →ₗ[ℂ] ℂ}
    {u w : V} (hu : u ≠ 0) :
    IsSkewlyLinked B (ℂ ∙ u) (ℂ ∙ w) ↔ B u u = 0 ∧ B w w = 0 ∧ B u w ≠ 0 := by
  rw [isSkewlyLinked_iff]
  refine ⟨fun ⟨hU, hW, hL, _⟩ ↦ ⟨hU u (mem_span_singleton_self u) u (mem_span_singleton_self u),
    hW w (mem_span_singleton_self w) w (mem_span_singleton_self w),
    fun huw ↦ hu (hL u (mem_span_singleton_self u) fun y hy ↦ by
      obtain ⟨c, rfl⟩ := mem_span_singleton.mp hy
      rw [map_smul, huw, smul_zero])⟩, fun ⟨huu, hww, huw⟩ ↦
      ⟨isTotallyIsotropic_span_singleton huu, isTotallyIsotropic_span_singleton hww, ?_, ?_⟩⟩
  · intro x hx hzero
    obtain ⟨c, rfl⟩ := mem_span_singleton.mp hx
    have hcw : star c * B u w = 0 := by
      simpa [LinearMap.map_smulₛₗ₂] using hzero w (mem_span_singleton_self w)
    rw [star_eq_zero.mp ((mul_eq_zero.mp hcw).resolve_right huw), zero_smul]
  · intro y hy hzero
    obtain ⟨c, rfl⟩ := mem_span_singleton.mp hy
    have hcu : c * B u w = 0 := by
      simpa [map_smul] using hzero u (mem_span_singleton_self u)
    rw [(mul_eq_zero.mp hcu).resolve_right huw, zero_smul]

end SkewlyLinkedComplex

end PaperLib.Submodule

/-! ### Section 3: Radical Complement Nondegeneracy and Four-Block Witt Splitting -/

open LinearMap

namespace PaperLib.LinearMap

section RadicalComplement

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- **Radical complement nondegeneracy**: for a reflexive complex sesquilinear form `B.IsRefl` and
any subspace $N \le V$ with radical $M := N \sqcap N^\perp$, every complement $M_1 \le N$ of $M$ in
$N$ ($M \sqcap M_1 = \bot$ and $M \sqcup M_1 = N$) satisfies $M_1 \le M^\perp$ and has
nondegenerate restriction `B.domRestrict₁₂ M₁ M₁`. -/
theorem IsRefl.nondegenerate_domRestrict_of_inf_orthogonalBilin_compl
    {B : V →ₛₗ[starRingEnd ℂ] V →ₗ[ℂ] ℂ} (hB : B.IsRefl) {N M₁ : Submodule ℂ V}
    (hM₁_le : M₁ ≤ N) (hinf : (N ⊓ N.orthogonalBilin B) ⊓ M₁ = ⊥)
    (hsup : (N ⊓ N.orthogonalBilin B) ⊔ M₁ = N) :
    M₁ ≤ (N ⊓ N.orthogonalBilin B).orthogonalBilin B ∧
      (B.domRestrict₁₂ M₁ M₁).Nondegenerate := by
  refine ⟨fun x hx m hm ↦ hB.eq_zero (hm.2 x (hM₁_le hx)), ?_⟩
  rw [(hB.domRestrict M₁).nondegenerate_iff_separatingLeft_sesq]
  rintro ⟨x, hx⟩ hzero
  apply Subtype.ext
  have hx_mem : x ∈ (N ⊓ N.orthogonalBilin B) ⊓ M₁ := by
    refine ⟨⟨hM₁_le hx, fun n hn ↦ ?_⟩, hx⟩
    rw [← hsup] at hn
    obtain ⟨m, hm, y, hy, rfl⟩ := Submodule.mem_sup.mp hn
    have hyx : B y x = 0 := hB.eq_zero (hzero ⟨y, hy⟩ : B x y = 0)
    rw [map_add, LinearMap.add_apply, hB.eq_zero (hm.2 x (hM₁_le hx)), hyx, add_zero]
  rwa [hinf, Submodule.mem_bot] at hx_mem

end RadicalComplement

section FourBlockWitt

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

private lemma nondegenerate_domRestrict_orthogonalBilin [FiniteDimensional ℂ V]
    {B : V →ₛₗ[starRingEnd ℂ] V →ₗ[ℂ] ℂ} (hB_refl : B.IsRefl) (hB_nondeg : B.Nondegenerate)
    {W : Submodule ℂ V} (hW : (B.domRestrict₁₂ W W).Nondegenerate) :
    (B.domRestrict₁₂ (W.orthogonalBilin B) (W.orthogonalBilin B)).Nondegenerate := by
  have hcompl := isCompl_orthogonalBilin_of_nondegenerate_domRestrict₁₂ (σ' := starRingEnd ℂ) hW
  rw [(hB_refl.domRestrict (W.orthogonalBilin B)).nondegenerate_iff_separatingLeft_sesq]
  rintro ⟨u, hu⟩ hzero
  apply Subtype.ext
  refine hB_nondeg.1 u fun v ↦ ?_
  have hv : v ∈ W ⊔ W.orthogonalBilin B := by rw [hcompl.sup_eq_top]; trivial
  obtain ⟨w, hw, u', hu', rfl⟩ := Submodule.mem_sup.mp hv
  have huu' : B u u' = 0 := hzero ⟨u', hu'⟩
  rw [map_add, hB_refl.eq_zero (hu w hw), huu', add_zero]

private lemma nondegenerate_domRestrict_sup_of_orthogonal
    {B : V →ₛₗ[starRingEnd ℂ] V →ₗ[ℂ] ℂ} (hB_refl : B.IsRefl) {A C : Submodule ℂ V}
    (hA : (B.domRestrict₁₂ A A).Nondegenerate) (hC : (B.domRestrict₁₂ C C).Nondegenerate)
    (hortho : C ≤ A.orthogonalBilin B) :
    (B.domRestrict₁₂ (A ⊔ C) (A ⊔ C)).Nondegenerate := by
  rw [(hB_refl.domRestrict (A ⊔ C)).nondegenerate_iff_separatingLeft_sesq]
  rintro ⟨z, hz⟩ hzero
  apply Subtype.ext
  obtain ⟨a, ha, c, hc, hsum⟩ := Submodule.mem_sup.mp hz
  have ha0 : (⟨a, ha⟩ : A) = 0 := hA.1 ⟨a, ha⟩ fun ⟨a', ha'⟩ ↦ by
    have hza' : B z a' = 0 := hzero ⟨a', Submodule.mem_sup_left ha'⟩
    rwa [← hsum, map_add, LinearMap.add_apply, hB_refl.eq_zero (hortho hc a' ha'),
      add_zero] at hza'
  have ha_val : a = 0 := congrArg Subtype.val ha0
  rw [ha_val, zero_add] at hsum
  subst hsum
  have hc0 : (⟨c, hc⟩ : C) = 0 := hC.1 ⟨c, hc⟩ fun ⟨c', hc'⟩ ↦
    hzero ⟨c', Submodule.mem_sup_right hc'⟩
  exact (congrArg Subtype.val hc0 : c = 0)

private noncomputable def prodEquivSupOfInfEqBot {A C : Submodule ℂ V} (h : A ⊓ C = ⊥) :
    (A × C) ≃ₗ[ℂ] ↥(A ⊔ C) :=
  LinearEquiv.ofBijective
    (((Submodule.inclusion (le_sup_left : A ≤ A ⊔ C)).comp (LinearMap.fst ℂ A C)) +
      ((Submodule.inclusion (le_sup_right : C ≤ A ⊔ C)).comp (LinearMap.snd ℂ A C)))
    ⟨fun p q hpq ↦ by
      have hval : (p.1 : V) + (p.2 : V) = (q.1 : V) + (q.2 : V) := congrArg Subtype.val hpq
      have hsub : (p.1 : V) - (q.1 : V) = (q.2 : V) - (p.2 : V) := by
        calc (p.1 : V) - (q.1 : V) = ((p.1 : V) + (p.2 : V)) - (q.1 : V) - (p.2 : V) := by abel
          _ = ((q.1 : V) + (q.2 : V)) - (q.1 : V) - (p.2 : V) := by rw [hval]
          _ = (q.2 : V) - (p.2 : V) := by abel
      have hmem : (p.1 : V) - (q.1 : V) ∈ A ⊓ C :=
        ⟨sub_mem p.1.2 q.1.2, hsub ▸ sub_mem q.2.2 p.2.2⟩
      rw [h, Submodule.mem_bot, sub_eq_zero] at hmem
      have hpq1 : p.1 = q.1 := Subtype.ext hmem
      have hpq2 : p.2 = q.2 := Subtype.ext (add_left_cancel (hmem ▸ hval))
      exact Prod.ext hpq1 hpq2,
    fun ⟨z, hz⟩ ↦ by
      obtain ⟨a, ha, c, hc, rfl⟩ := Submodule.mem_sup.mp hz
      exact ⟨(⟨a, ha⟩, ⟨c, hc⟩), rfl⟩⟩

@[simp]
private lemma coe_prodEquivSupOfInfEqBot {A C : Submodule ℂ V} (h : A ⊓ C = ⊥) (p : A × C) :
    (prodEquivSupOfInfEqBot h p : V) = (p.1 : V) + (p.2 : V) := rfl

private lemma span_range_eq_of_comp_subtype {ι : Type*} {W : Submodule ℂ V}
    (bW : Module.Basis ι ℂ W) {f : ι → V} (hf : ∀ i, f i = (bW i : V)) :
    Submodule.span ℂ (Set.range f) = W := by
  have hfeq : f = W.subtype ∘ bW := funext hf
  rw [hfeq, Set.range_comp, ← Submodule.map_span, bW.span_eq, Submodule.map_top,
    Submodule.range_subtype]

/-- **Existence of a skewly-linked partner inside $M_1^\perp$**: in a finite-dimensional
nondegenerate complex Hermitian space $(V, B)$, for any subspace $N \le V$ with radical
$M := N \sqcap N^\perp$ and any complement $M_1 \le N$ of $M$ in $N$, there exists a subspace
$M_2 \le M_1^\perp$ skewly linked to $M$ with respect to $B$. -/
theorem IsSymm.exists_isSkewlyLinked_le_orthogonalBilin [FiniteDimensional ℂ V]
    {B : V →ₛₗ[starRingEnd ℂ] V →ₗ[ℂ] ℂ} (hB_symm : B.IsSymm) (hB_nondeg : B.Nondegenerate)
    {N M₁ : Submodule ℂ V} (hM₁_le : M₁ ≤ N)
    (hM_inf_M₁ : (N ⊓ N.orthogonalBilin B) ⊓ M₁ = ⊥)
    (hM_sup_M₁ : (N ⊓ N.orthogonalBilin B) ⊔ M₁ = N) :
    ∃ M₂ : Submodule ℂ V,
      M₂ ≤ M₁.orthogonalBilin B ∧
        PaperLib.Submodule.IsSkewlyLinked B (N ⊓ N.orthogonalBilin B) M₂ := by
  -- Step 1: Isolate `W := M₁⊥`, show `M ≤ W`, and prove `B|_{W × W}` is nondegenerate.
  let M : Submodule ℂ V := N ⊓ N.orthogonalBilin B
  have hM_iso : M.IsTotallyIsotropic B := fun u hu _ hv ↦ hv.2 u hu.1
  obtain ⟨hM₁_le_Mperp, hM₁_nondeg⟩ :=
    IsRefl.nondegenerate_domRestrict_of_inf_orthogonalBilin_compl
      hB_symm.isRefl hM₁_le hM_inf_M₁ hM_sup_M₁
  let W : Submodule ℂ V := M₁.orthogonalBilin B
  have hM_le_W : M ≤ W := fun m hm x hx ↦ hB_symm.isRefl.eq_zero (hM₁_le_Mperp hx m hm)
  have hW_nondeg : (B.domRestrict₁₂ W W).Nondegenerate :=
    nondegenerate_domRestrict_orthogonalBilin hB_symm.isRefl hB_nondeg hM₁_nondeg
  -- Step 2: Construct pre-dual vectors `wW j ∈ W` pairing to `δ_{i j}` with a basis `bM` of `M`.
  let d₁ := Module.finrank ℂ M
  let bM : Module.Basis (Fin d₁) ℂ M := Module.finBasis ℂ M
  let uW : Fin d₁ → W := fun i ↦ ⟨(bM i : V), hM_le_W (bM i).2⟩
  let MW : Submodule ℂ W := LinearMap.range (Submodule.inclusion hM_le_W)
  have hMW_dim : Module.finrank ℂ MW = d₁ :=
    LinearMap.finrank_range_of_inj (Submodule.inclusion_injective hM_le_W)
  let Ψ : W →ₗ[ℂ] (Fin d₁ → ℂ) := LinearMap.pi fun i ↦ B.domRestrict₁₂ W W (uW i)
  have hker : LinearMap.ker Ψ = MW.orthogonalBilin (B.domRestrict₁₂ W W) := by
    ext w
    rw [LinearMap.mem_ker, Submodule.mem_orthogonalBilin]
    constructor
    · intro hw u hu
      obtain ⟨m, rfl⟩ := LinearMap.mem_range.mp hu
      change B (m : V) (w : V) = 0
      rw [coe_basis_sum_equivFun bM m.2, LinearMap.map_sum₂]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have hi : B (bM i : V) (w : V) = 0 := congrFun hw i
      rw [LinearMap.map_smulₛₗ₂, hi, smul_zero]
    · intro hw
      ext i
      exact hw (uW i) ⟨bM i, rfl⟩
  have hΨ_surj : Function.Surjective Ψ := by
    rw [← LinearMap.range_eq_top]
    have hrn := LinearMap.finrank_range_add_finrank_ker Ψ
    have horth := Submodule.finrank_add_finrank_orthogonalBilin_sesq
      (σ' := starRingEnd ℂ) hW_nondeg MW
    rw [hker] at hrn
    rw [hMW_dim] at horth
    exact Submodule.eq_top_of_finrank_eq (by rw [Module.finrank_fin_fun]; omega)
  choose wW hwW using fun j : Fin d₁ ↦ hΨ_surj (Pi.single j 1)
  have hBuw : ∀ i j : Fin d₁, B (bM i : V) (wW j : V) = if i = j then 1 else 0 := fun i j ↦ by
    simpa only [Ψ, LinearMap.pi_apply, domRestrict₁₂_apply, Pi.single_apply, uW] using
      congrFun (hwW j) i
  -- Step 3: Apply the Gram half-correction to make the span `M₂ ≤ W` totally isotropic.
  let v : Fin d₁ → V := fun j ↦
    (wW j : V) - ((1 / 2 : ℂ) • ∑ ℓ : Fin d₁, B (wW ℓ : V) (wW j : V) • (bM ℓ : V))
  let M₂ : Submodule ℂ V := Submodule.span ℂ (Set.range v)
  have hv_mem_W : ∀ j, v j ∈ W := fun j ↦
    sub_mem (wW j).2 (Submodule.smul_mem W _ <|
      Submodule.sum_mem W fun ℓ _ ↦ Submodule.smul_mem W _ (hM_le_W (bM ℓ).2))
  have hM₂_le_W : M₂ ≤ W := Submodule.span_le.mpr <| by rintro _ ⟨j, rfl⟩; exact hv_mem_W j
  have hBuv : ∀ i j : Fin d₁, B (bM i : V) (v j) = if i = j then 1 else 0 := fun i j ↦ by
    simp only [v, map_sub, map_smul, map_sum, smul_eq_mul]
    have hsum0 : ∑ x : Fin d₁, B (wW x : V) (wW j : V) * B (bM i : V) (bM x : V) = 0 :=
      Finset.sum_eq_zero fun x _ ↦ by
        rw [Submodule.isTotallyIsotropic_iff.mp hM_iso _ (bM i).2 _ (bM x).2, mul_zero]
    rw [hsum0, mul_zero, sub_zero, hBuw i j]
  have hBvu : ∀ i ℓ : Fin d₁, B (v i) (bM ℓ : V) = if ℓ = i then 1 else 0 := fun i ℓ ↦ by
    rw [← hB_symm.eq (bM ℓ : V) (v i), hBuv ℓ i]
    split_ifs <;> simp
  have hBvw : ∀ i j : Fin d₁, B (v i) (wW j : V) = (1 / 2 : ℂ) * B (wW i : V) (wW j : V) :=
    fun i j ↦ by
      simp only [v, map_sub, LinearMap.sub_apply, LinearMap.map_smulₛₗ₂, map_sum,
        LinearMap.sum_apply, smul_eq_mul, starRingEnd_apply]
      have hstar_half : star (1 / 2 : ℂ) = 1 / 2 := by norm_num
      have hsum : ∑ x : Fin d₁, star (B (wW x : V) (wW i : V)) * B (bM x : V) (wW j : V) =
          B (wW i : V) (wW j : V) := by
        rw [Finset.sum_eq_single j]
        · rw [hBuw j j, ite_eq_left rfl, mul_one]; exact hB_symm.eq (wW j : V) (wW i : V)
        · intro k _ hkj; rw [hBuw k j, ite_eq_right hkj, mul_zero]
        · intro hj; exact (hj (Finset.mem_univ j)).elim
      rw [hstar_half, hsum]; ring
  have hBvv : ∀ i j : Fin d₁, B (v i) (v j) = 0 := fun i j ↦ by
    conv_lhs => rw [show v j = (wW j : V) -
      ((1 / 2 : ℂ) • ∑ ℓ : Fin d₁, B (wW ℓ : V) (wW j : V) • (bM ℓ : V)) from rfl]
    rw [map_sub, map_smul, map_sum, hBvw i j, smul_eq_mul]
    have hsum : ∑ ℓ : Fin d₁, B (v i) (B (wW ℓ : V) (wW j : V) • (bM ℓ : V)) =
        B (wW i : V) (wW j : V) := by
      rw [Finset.sum_eq_single i]
      · rw [map_smul, smul_eq_mul, hBvu i i, ite_eq_left rfl, mul_one]
      · intro ℓ _ hℓi; rw [map_smul, smul_eq_mul, hBvu i ℓ, ite_eq_right hℓi, mul_zero]
      · intro hi; exact (hi (Finset.mem_univ i)).elim
    rw [hsum, sub_self]
  have hM₂_iso : M₂.IsTotallyIsotropic B := by
    rw [Submodule.isTotallyIsotropic_iff]
    intro x hx y hy
    obtain ⟨cx, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hx
    obtain ⟨cy, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hy
    rw [LinearMap.map_sum₂]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [map_sum]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [map_smul, LinearMap.map_smulₛₗ₂, hBvv i j, smul_zero, smul_zero]
  -- Step 4: Verify left- and right-separation on `M × M₂`.
  refine ⟨M₂, hM₂_le_W, PaperLib.Submodule.isSkewlyLinked_iff.mpr ⟨hM_iso, hM₂_iso, ?_, ?_⟩⟩
  · intro m hm hzero
    rw [coe_basis_sum_equivFun bM hm]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hj : B m (v j) = 0 := hzero (v j) (Submodule.subset_span ⟨j, rfl⟩)
    rw [coe_basis_sum_equivFun bM hm, LinearMap.map_sum₂, Finset.sum_eq_single j] at hj
    · rw [LinearMap.map_smulₛₗ₂, hBuv j j, ite_eq_left rfl, smul_eq_mul, mul_one,
        starRingEnd_apply, star_eq_zero] at hj
      rw [hj, zero_smul]
    · intro i _ hij; rw [LinearMap.map_smulₛₗ₂, hBuv i j, ite_eq_right hij, smul_zero]
    · intro hj'; exact (hj' (Finset.mem_univ j)).elim
  · intro y hy hzero
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hy
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hi : B (bM i : V) (∑ j : Fin d₁, c j • v j) = 0 := hzero (bM i : V) (bM i).2
    rw [map_sum, Finset.sum_eq_single i] at hi
    · rw [map_smul, hBuv i i, ite_eq_left rfl, smul_eq_mul, mul_one] at hi
      rw [hi, zero_smul]
    · intro j _ hji; rw [map_smul, hBuv i j, ite_eq_right hji.symm, smul_zero]
    · intro hi'; exact (hi' (Finset.mem_univ i)).elim

/-- **Gohberg--Lancaster--Rodman four-subspace Witt splitting**: in a finite-dimensional
nondegenerate complex Hermitian space $(V, B)$, given $N \le V$ with radical $M := N \sqcap
N^\perp$, a complement $M_1$ of $M$ in $N$, and a subspace $M_2 \le M_1^\perp$ skewly linked to
$M$, setting $M_3 := (M \sqcup M_1 \sqcup M_2)^\perp$ yields nondegeneracy on $M \sqcup M_1 \sqcup
M_2$ and on $M_3$, together with the four-way internal direct-sum decomposition
$V = M \oplus M_1 \oplus M_2 \oplus M_3$. -/
theorem IsSymm.four_subspace_witt_splitting [FiniteDimensional ℂ V]
    {B : V →ₛₗ[starRingEnd ℂ] V →ₗ[ℂ] ℂ} (hB_symm : B.IsSymm) (hB_nondeg : B.Nondegenerate)
    {N M₁ M₂ : Submodule ℂ V} (hM₁_le : M₁ ≤ N)
    (hM_inf_M₁ : (N ⊓ N.orthogonalBilin B) ⊓ M₁ = ⊥)
    (hM_sup_M₁ : (N ⊓ N.orthogonalBilin B) ⊔ M₁ = N)
    (hM₂_le : M₂ ≤ M₁.orthogonalBilin B)
    (hskew : PaperLib.Submodule.IsSkewlyLinked B (N ⊓ N.orthogonalBilin B) M₂) :
    let M := N ⊓ N.orthogonalBilin B
    let M₃ := (M ⊔ M₁ ⊔ M₂).orthogonalBilin B
    (B.domRestrict₁₂ (M ⊔ M₁ ⊔ M₂) (M ⊔ M₁ ⊔ M₂)).Nondegenerate ∧
      (B.domRestrict₁₂ M₃ M₃).Nondegenerate ∧
      (M ⊔ M₁) ⊓ M₂ = ⊥ ∧
      (M ⊔ M₁ ⊔ M₂) ⊓ M₃ = ⊥ ∧
      M ⊔ M₁ ⊔ M₂ ⊔ M₃ = ⊤ := by
  intro M M₃
  obtain ⟨hM₁_le_Mperp, hM₁_nondeg⟩ :=
    IsRefl.nondegenerate_domRestrict_of_inf_orthogonalBilin_compl
      hB_symm.isRefl hM₁_le hM_inf_M₁ hM_sup_M₁
  have h12_inf_2 : (M ⊔ M₁) ⊓ M₂ = ⊥ := by
    rw [eq_bot_iff]
    intro z ⟨hz12, hz2⟩
    rw [Submodule.mem_bot]
    obtain ⟨m, hm, x₁, hx₁, hmx⟩ := Submodule.mem_sup.mp hz12
    have hx₁_zero : (⟨x₁, hx₁⟩ : M₁) = 0 := hM₁_nondeg.2 ⟨x₁, hx₁⟩ fun ⟨y₁, hy₁⟩ ↦ by
      have hsub : x₁ = z - m := eq_sub_of_add_eq' hmx
      change B y₁ x₁ = 0
      rw [hsub, map_sub, hM₂_le hz2 y₁ hy₁, hB_symm.isRefl.eq_zero (hM₁_le_Mperp hy₁ m hm),
        sub_zero]
    have hx₁_val : x₁ = 0 := congrArg Subtype.val hx₁_zero
    rw [hx₁_val, add_zero] at hmx
    have hz_mem : z ∈ M ⊓ M₂ := ⟨hmx ▸ hm, hz2⟩
    rwa [hskew.inf_eq_bot, Submodule.mem_bot] at hz_mem
  have hH_nondeg : (B.domRestrict₁₂ (M ⊔ M₂) (M ⊔ M₂)).Nondegenerate :=
    hskew.nondegenerate_domRestrict_sup hB_symm.isRefl
  have hM₁_ortho_H : M₁ ≤ (M ⊔ M₂).orthogonalBilin B := by
    rw [Submodule.orthogonalBilin_sup]
    exact fun x₁ hx₁ ↦ ⟨hM₁_le_Mperp hx₁, fun x₂ hx₂ ↦ hB_symm.isRefl.eq_zero (hM₂_le hx₂ x₁ hx₁)⟩
  have hsup_reassoc : M ⊔ M₁ ⊔ M₂ = (M ⊔ M₂) ⊔ M₁ := by ac_rfl
  have h123_nondeg : (B.domRestrict₁₂ (M ⊔ M₁ ⊔ M₂) (M ⊔ M₁ ⊔ M₂)).Nondegenerate := by
    rw [hsup_reassoc]
    exact nondegenerate_domRestrict_sup_of_orthogonal hB_symm.isRefl hH_nondeg hM₁_nondeg
      hM₁_ortho_H
  have hcompl :=
    isCompl_orthogonalBilin_of_nondegenerate_domRestrict₁₂ (σ' := starRingEnd ℂ) h123_nondeg
  have hM₃_nondeg : (B.domRestrict₁₂ M₃ M₃).Nondegenerate :=
    nondegenerate_domRestrict_orthogonalBilin hB_symm.isRefl hB_nondeg h123_nondeg
  exact ⟨h123_nondeg, hM₃_nondeg, h12_inf_2, hcompl.inf_eq_bot, hcompl.sup_eq_top⟩

/-- **Adapted four-block Witt basis and Gram matrix**: under the hypotheses of
`PaperLib.LinearMap.IsSymm.four_subspace_witt_splitting`, writing
$d_1 := \mathrm{finrank}_{\mathbb{C}}\, M$, $d_2 := \mathrm{finrank}_{\mathbb{C}}\, M_1$, and
$d_4 := \mathrm{finrank}_{\mathbb{C}}\, M_3$, there exist a basis $b$ of $V$ adapted to
$M \oplus M_1 \oplus M_2 \oplus M_3$ and invertible Hermitian matrices $H_{22}, H_{44}$ in which the
Gram matrix of $B$ has the $4 \times 4$ block form with $(1, 3)$ and $(3, 1)$ blocks $I_{d_1}$ and
diagonal $(2, 2), (4, 4)$ blocks $H_{22}, H_{44}$. -/
theorem IsSymm.exists_four_block_witt_basis [FiniteDimensional ℂ V]
    {B : V →ₛₗ[starRingEnd ℂ] V →ₗ[ℂ] ℂ} (hB_symm : B.IsSymm) (hB_nondeg : B.Nondegenerate)
    {N M₁ M₂ : Submodule ℂ V} (hM₁_le : M₁ ≤ N)
    (hM_inf_M₁ : (N ⊓ N.orthogonalBilin B) ⊓ M₁ = ⊥)
    (hM_sup_M₁ : (N ⊓ N.orthogonalBilin B) ⊔ M₁ = N)
    (hM₂_le : M₂ ≤ M₁.orthogonalBilin B)
    (hskew : PaperLib.Submodule.IsSkewlyLinked B (N ⊓ N.orthogonalBilin B) M₂) :
    let M := N ⊓ N.orthogonalBilin B
    let M₃ := (M ⊔ M₁ ⊔ M₂).orthogonalBilin B
    let d₁ := Module.finrank ℂ M
    let d₂ := Module.finrank ℂ M₁
    let d₄ := Module.finrank ℂ M₃
    ∃ (b : Module.Basis ((Fin d₁ ⊕ Fin d₂) ⊕ (Fin d₁ ⊕ Fin d₄)) ℂ V)
      (H₂₂ : Matrix (Fin d₂) (Fin d₂) ℂ) (H₄₄ : Matrix (Fin d₄) (Fin d₄) ℂ),
      Submodule.span ℂ (Set.range (b ∘ Sum.inl ∘ Sum.inl)) = M ∧
      Submodule.span ℂ (Set.range (b ∘ Sum.inl ∘ Sum.inr)) = M₁ ∧
      Submodule.span ℂ (Set.range (b ∘ Sum.inr ∘ Sum.inl)) = M₂ ∧
      Submodule.span ℂ (Set.range (b ∘ Sum.inr ∘ Sum.inr)) = M₃ ∧
      H₂₂.IsHermitian ∧ IsUnit H₂₂ ∧ H₄₄.IsHermitian ∧ IsUnit H₄₄ ∧
      Matrix.of (fun p q ↦ B (b p) (b q)) =
        Matrix.fromBlocks
          (Matrix.fromBlocks 0 0 0 H₂₂)
          (Matrix.fromBlocks 1 0 0 0)
          (Matrix.fromBlocks 1 0 0 0)
          (Matrix.fromBlocks 0 0 0 H₄₄) := by
  intro M M₃ d₁ d₂ d₄
  -- Step 1: Derive the four-subspace direct-sum splitting and pairwise complementarity.
  obtain ⟨hM₁_le_Mperp, hM₁_nondeg⟩ :=
    IsRefl.nondegenerate_domRestrict_of_inf_orthogonalBilin_compl
      hB_symm.isRefl hM₁_le hM_inf_M₁ hM_sup_M₁
  have hsplit := IsSymm.four_subspace_witt_splitting hB_symm hB_nondeg hM₁_le hM_inf_M₁ hM_sup_M₁
    hM₂_le hskew
  obtain ⟨_, hM₃_nondeg, h12_inf_2, h123_inf_3, h1234_top⟩ :
      (B.domRestrict₁₂ (M ⊔ M₁ ⊔ M₂) (M ⊔ M₁ ⊔ M₂)).Nondegenerate ∧
        (B.domRestrict₁₂ M₃ M₃).Nondegenerate ∧
        (M ⊔ M₁) ⊓ M₂ = ⊥ ∧ (M ⊔ M₁ ⊔ M₂) ⊓ M₃ = ⊥ ∧ M ⊔ M₁ ⊔ M₂ ⊔ M₃ = ⊤ := hsplit
  have h2_inf_3 : M₂ ⊓ M₃ = ⊥ :=
    eq_bot_iff.mpr ((inf_le_inf_right M₃ (le_sup_right : M₂ ≤ M ⊔ M₁ ⊔ M₂)).trans h123_inf_3.le)
  have hcompl_12_34 : IsCompl (M ⊔ M₁) (M₂ ⊔ M₃) := by
    refine IsCompl.of_eq ?_ (by rw [← sup_assoc]; exact h1234_top)
    rw [eq_bot_iff]
    intro v ⟨hv12, hv34⟩
    rw [Submodule.mem_bot]
    obtain ⟨x₂, hx₂, x₃, hx₃, rfl⟩ := Submodule.mem_sup.mp hv34
    have hx₃_mem : x₃ ∈ (M ⊔ M₁ ⊔ M₂) ⊓ M₃ := by
      refine ⟨?_, hx₃⟩
      have hsub : x₃ = (x₂ + x₃) - x₂ := by abel
      rw [hsub]
      exact sub_mem (Submodule.mem_sup_left hv12) (Submodule.mem_sup_right hx₂)
    rw [h123_inf_3, Submodule.mem_bot] at hx₃_mem
    subst hx₃_mem
    rw [add_zero] at hv12 ⊢
    have hx₂_mem : x₂ ∈ (M ⊔ M₁) ⊓ M₂ := ⟨hv12, hx₂⟩
    rwa [h12_inf_2, Submodule.mem_bot] at hx₂_mem
  -- Step 2: Assemble the adapted basis `b` from `b₁`, `b₂`, `b₃ := b₁*`, and `b₄`.
  let b₁ : Module.Basis (Fin d₁) ℂ M := Module.finBasis ℂ M
  let b₂ : Module.Basis (Fin d₂) ℂ M₁ := Module.finBasis ℂ M₁
  let b₃ : Module.Basis (Fin d₁) ℂ M₂ := hskew.biorthogonalBasis b₁
  let b₄ : Module.Basis (Fin d₄) ℂ M₃ := Module.finBasis ℂ M₃
  let b₁₂ : Module.Basis (Fin d₁ ⊕ Fin d₂) ℂ ↥(M ⊔ M₁) :=
    (b₁.prod b₂).map (prodEquivSupOfInfEqBot hM_inf_M₁)
  let b₃₄ : Module.Basis (Fin d₁ ⊕ Fin d₄) ℂ ↥(M₂ ⊔ M₃) :=
    (b₃.prod b₄).map (prodEquivSupOfInfEqBot h2_inf_3)
  let b : Module.Basis ((Fin d₁ ⊕ Fin d₂) ⊕ (Fin d₁ ⊕ Fin d₄)) ℂ V :=
    (b₁₂.prod b₃₄).map (Submodule.prodEquivOfIsCompl (M ⊔ M₁) (M₂ ⊔ M₃) hcompl_12_34)
  have hb₁ : ∀ i, b (Sum.inl (Sum.inl i)) = (b₁ i : V) := fun _ ↦ by simp [b, b₁₂]
  have hb₂ : ∀ i, b (Sum.inl (Sum.inr i)) = (b₂ i : V) := fun _ ↦ by simp [b, b₁₂]
  have hb₃ : ∀ i, b (Sum.inr (Sum.inl i)) = (b₃ i : V) := fun _ ↦ by simp [b, b₃₄]
  have hb₄ : ∀ i, b (Sum.inr (Sum.inr i)) = (b₄ i : V) := fun _ ↦ by simp [b, b₃₄]
  -- Step 3: Form the invertible Hermitian diagonal blocks `H₂₂` and `H₄₄` and check the 16 blocks.
  let H₂₂ : Matrix (Fin d₂) (Fin d₂) ℂ := LinearMap.toMatrix₂ b₂ b₂ (B.domRestrict₁₂ M₁ M₁)
  let H₄₄ : Matrix (Fin d₄) (Fin d₄) ℂ := LinearMap.toMatrix₂ b₄ b₄ (B.domRestrict₁₂ M₃ M₃)
  have hH₂₂_herm : H₂₂.IsHermitian := Matrix.IsHermitian.ext fun i j ↦ by
    simpa only [H₂₂, LinearMap.toMatrix₂_apply, domRestrict₁₂_apply, starRingEnd_apply] using
      hB_symm.eq (b₂ j) (b₂ i)
  have hH₄₄_herm : H₄₄.IsHermitian := Matrix.IsHermitian.ext fun i j ↦ by
    simpa only [H₄₄, LinearMap.toMatrix₂_apply, domRestrict₁₂_apply, starRingEnd_apply] using
      hB_symm.eq (b₄ j) (b₄ i)
  have hH₂₂_unit : IsUnit H₂₂ := hM₁_nondeg.2.isUnit_toMatrix₂ b₂
  have hH₄₄_unit : IsUnit H₄₄ := hM₃_nondeg.2.isUnit_toMatrix₂ b₄
  have hb₁_mem_123 : ∀ i, (b₁ i : V) ∈ M ⊔ M₁ ⊔ M₂ := fun i ↦
    Submodule.mem_sup_left (Submodule.mem_sup_left (b₁ i).2)
  have hb₂_mem_123 : ∀ i, (b₂ i : V) ∈ M ⊔ M₁ ⊔ M₂ := fun i ↦
    Submodule.mem_sup_left (Submodule.mem_sup_right (b₂ i).2)
  have hb₃_mem_123 : ∀ i, (b₃ i : V) ∈ M ⊔ M₁ ⊔ M₂ := fun i ↦ Submodule.mem_sup_right (b₃ i).2
  refine ⟨b, H₂₂, H₄₄,
    span_range_eq_of_comp_subtype b₁ hb₁,
    span_range_eq_of_comp_subtype b₂ hb₂,
    span_range_eq_of_comp_subtype b₃ hb₃,
    span_range_eq_of_comp_subtype b₄ hb₄,
    hH₂₂_herm, hH₂₂_unit, hH₄₄_herm, hH₄₄_unit, ?_⟩
  ext ((i | i) | (i | i)) ((j | j) | (j | j))
  all_goals simp only [Matrix.of_apply, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
    Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.one_apply,
    hb₁, hb₂, hb₃, hb₄]
  · exact Submodule.isTotallyIsotropic_iff.mp hskew.isTotallyIsotropic_left _ (b₁ i).2 _ (b₁ j).2
  · exact hM₁_le_Mperp (b₂ j).2 _ (b₁ i).2
  · exact hskew.apply_biorthogonalBasis b₁ i j
  · exact (b₄ j).2 _ (hb₁_mem_123 i)
  · exact hB_symm.isRefl.eq_zero (hM₁_le_Mperp (b₂ i).2 _ (b₁ j).2)
  · simp only [H₂₂, LinearMap.toMatrix₂_apply, domRestrict₁₂_apply]
  · exact hM₂_le (b₃ j).2 _ (b₂ i).2
  · exact (b₄ j).2 _ (hb₂_mem_123 i)
  · rw [hskew.biorthogonalBasis_apply_of_isSymm hB_symm b₁ j i]
    by_cases hji : j = i
    · subst hji; simp
    · simp [hji, Ne.symm hji]
  · exact hB_symm.isRefl.eq_zero (hM₂_le (b₃ i).2 _ (b₂ j).2)
  · exact Submodule.isTotallyIsotropic_iff.mp hskew.isTotallyIsotropic_right _ (b₃ i).2 _ (b₃ j).2
  · exact (b₄ j).2 _ (hb₃_mem_123 i)
  · exact hB_symm.isRefl.eq_zero ((b₄ i).2 _ (hb₁_mem_123 j))
  · exact hB_symm.isRefl.eq_zero ((b₄ i).2 _ (hb₂_mem_123 j))
  · exact hB_symm.isRefl.eq_zero ((b₄ i).2 _ (hb₃_mem_123 j))
  · simp only [H₄₄, LinearMap.toMatrix₂_apply, domRestrict₁₂_apply]

end FourBlockWitt

/-! ### Section 4: Positive and Negative Sharpness Witnesses on `Fin 2 → ℂ` and `Fin 4 → ℂ` -/

section Witnesses

private lemma indefiniteHermitianForm_two_two_zero_apply (z w : Fin 4 → ℂ) :
    indefiniteHermitianForm 2 2 0 z w =
      star (z 0) * w 0 + star (z 1) * w 1 - star (z 2) * w 2 - star (z 3) * w 3 := by
  rw [indefiniteHermitianForm_apply, Fin.sum_univ_four]
  simp only [Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two,
    show (3 : Fin 4).val = 3 from rfl]
  norm_num
  ring

private lemma isTotallyIsotropic_span_singleton_fin {n : ℕ}
    {B : (Fin n → ℂ) →ₛₗ[starRingEnd ℂ] (Fin n → ℂ) →ₗ[ℂ] ℂ} {x : Fin n → ℂ}
    (hxx : B x x = 0) : (ℂ ∙ x).IsTotallyIsotropic B := by
  rw [Submodule.isTotallyIsotropic_iff_forall_apply_self_eq_zero]
  intro z hz
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hz
  rw [map_smul, LinearMap.map_smulₛₗ₂, hxx, smul_zero, smul_zero]

private theorem exists_isSkewlyLinked_fin_two_witness :
    ∃ (B : (Fin 2 → ℂ) →ₛₗ[starRingEnd ℂ] (Fin 2 → ℂ) →ₗ[ℂ] ℂ)
      (u w : Fin 2 → ℂ) (U W : Submodule ℂ (Fin 2 → ℂ)),
      B.HasHermitianSignature 1 1 0 ∧ B.IsSymm ∧ B.Nondegenerate ∧
      U = ℂ ∙ u ∧ W = ℂ ∙ w ∧ U ≠ ⊥ ∧ W ≠ ⊥ ∧
      PaperLib.Submodule.IsSkewlyLinked B U W ∧ U ⊔ W = ⊤ ∧
      Matrix.of (fun i j : Fin 2 ↦ B (![u, w] i) (![u, w] j)) =
        Matrix.of ![![(0 : ℂ), 1], ![1, 0]] := by
  let B := indefiniteHermitianForm 1 1 0
  let u : Fin 2 → ℂ := ![1, 1]
  let w : Fin 2 → ℂ := ![(1 : ℂ) / 2, -(1 : ℂ) / 2]
  have hu : u ≠ 0 := fun h ↦ by simpa [u] using congrFun h 0
  have hw : w ≠ 0 := fun h ↦ by
    have h0 := congrFun h 0; norm_num [w] at h0
  have hBuu : B u u = 0 := by
    rw [indefiniteHermitianForm_apply, Fin.sum_univ_two]; norm_num [u]
  have hBww : B w w = 0 := by
    rw [indefiniteHermitianForm_apply, Fin.sum_univ_two]; norm_num [w]
  have hBuw : B u w = 1 := by
    rw [indefiniteHermitianForm_apply, Fin.sum_univ_two]; norm_num [u, w]
  have hBwu : B w u = 1 := by
    rw [indefiniteHermitianForm_apply, Fin.sum_univ_two]; norm_num [u, w]
  have hskew : PaperLib.Submodule.IsSkewlyLinked B (ℂ ∙ u) (ℂ ∙ w) :=
    (PaperLib.Submodule.isSkewlyLinked_span_singleton_iff hu).mpr
      ⟨hBuu, hBww, by rw [hBuw]; exact one_ne_zero⟩
  have htop : (ℂ ∙ u) ⊔ (ℂ ∙ w) = ⊤ := by
    have hgrass := Submodule.finrank_sup_add_finrank_inf_eq (ℂ ∙ u) (ℂ ∙ w)
    rw [hskew.inf_eq_bot, finrank_bot, add_zero, finrank_span_singleton hu,
      finrank_span_singleton hw] at hgrass
    exact Submodule.eq_top_of_finrank_eq (by rw [hgrass, Module.finrank_fin_fun])
  refine ⟨B, u, w, ℂ ∙ u, ℂ ∙ w, hasHermitianSignature_indefiniteHermitianForm 1 1 0,
    isSymm_indefiniteHermitianForm 1 1 0, (nondegenerate_indefiniteHermitianForm_iff 1 1 0).mpr rfl,
    rfl, rfl, Submodule.span_singleton_eq_bot.not.mpr hu,
    Submodule.span_singleton_eq_bot.not.mpr hw, hskew, htop, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp [hBuu, hBww, hBuw, hBwu]

private theorem exists_four_block_witt_fin_four_witness :
    ∃ (B : (Fin 4 → ℂ) →ₛₗ[starRingEnd ℂ] (Fin 4 → ℂ) →ₗ[ℂ] ℂ)
      (N M₁ M₂ : Submodule ℂ (Fin 4 → ℂ)),
      let M := N ⊓ N.orthogonalBilin B
      let M₃ := (M ⊔ M₁ ⊔ M₂).orthogonalBilin B
      B.IsSymm ∧ B.Nondegenerate ∧
      M₁ ≤ N ∧ M ⊓ M₁ = ⊥ ∧ M ⊔ M₁ = N ∧
      M₂ ≤ M₁.orthogonalBilin B ∧ PaperLib.Submodule.IsSkewlyLinked B M M₂ ∧
      Module.finrank ℂ M = 1 ∧ Module.finrank ℂ M₁ = 1 ∧
      Module.finrank ℂ M₂ = 1 ∧ Module.finrank ℂ M₃ = 1 := by
  let B : (Fin 4 → ℂ) →ₛₗ[starRingEnd ℂ] (Fin 4 → ℂ) →ₗ[ℂ] ℂ := indefiniteHermitianForm 2 2 0
  let m₀ : Fin 4 → ℂ := ![1, 0, 1, 0]
  let m₁₀ : Fin 4 → ℂ := ![0, 1, 0, 0]
  let m₂₀ : Fin 4 → ℂ := ![(1 : ℂ) / 2, 0, -(1 : ℂ) / 2, 0]
  have hm₀ : m₀ ≠ 0 := fun h ↦ by simpa [m₀] using congrFun h 0
  have hm₁₀ : m₁₀ ≠ 0 := fun h ↦ by simpa [m₁₀] using congrFun h 1
  have hm₂₀ : m₂₀ ≠ 0 := fun h ↦ by
    have h0 := congrFun h 0; norm_num [m₂₀] at h0
  let M₀ : Submodule ℂ (Fin 4 → ℂ) := ℂ ∙ m₀
  let M₁ : Submodule ℂ (Fin 4 → ℂ) := ℂ ∙ m₁₀
  let M₂ : Submodule ℂ (Fin 4 → ℂ) := ℂ ∙ m₂₀
  let N : Submodule ℂ (Fin 4 → ℂ) := M₀ ⊔ M₁
  have hM_eq : N ⊓ N.orthogonalBilin B = M₀ := by
    apply le_antisymm
    · intro z ⟨hzN, hzO⟩
      obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.mp hzN
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hu
      obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.mp hv
      have hb0 : B m₁₀ (a • m₀ + b • m₁₀) = 0 :=
        hzO m₁₀ (Submodule.mem_sup_right (Submodule.mem_span_singleton_self m₁₀))
      change indefiniteHermitianForm 2 2 0 m₁₀ (a • m₀ + b • m₁₀) = 0 at hb0
      rw [indefiniteHermitianForm_two_two_zero_apply] at hb0
      have hb_eq : b = 0 := by simpa [m₀, m₁₀] using hb0
      rw [hb_eq, zero_smul, add_zero]
      exact Submodule.smul_mem M₀ a (Submodule.mem_span_singleton_self m₀)
    · rw [Submodule.span_singleton_le_iff_mem]
      refine ⟨Submodule.mem_sup_left (Submodule.mem_span_singleton_self m₀), fun z hzN ↦ ?_⟩
      obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.mp hzN
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hu
      obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.mp hv
      change indefiniteHermitianForm 2 2 0 (a • m₀ + b • m₁₀) m₀ = 0
      rw [indefiniteHermitianForm_two_two_zero_apply]; simp [m₀, m₁₀]
  have hM₀_inf_M₁ : M₀ ⊓ M₁ = ⊥ := by
    rw [eq_bot_iff]
    intro z ⟨hz0, hz1⟩
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hz0
    obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.mp hz1
    have ha0 : a = 0 := by simpa [m₀, m₁₀] using (congrFun hb 0).symm
    rw [ha0, zero_smul, Submodule.mem_bot]
  have hM₂_le : M₂ ≤ M₁.orthogonalBilin B := by
    rw [Submodule.span_singleton_le_iff_mem, Submodule.mem_orthogonalBilin]
    intro x hx
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx
    change indefiniteHermitianForm 2 2 0 (c • m₁₀) m₂₀ = 0
    rw [indefiniteHermitianForm_two_two_zero_apply]; simp [m₁₀, m₂₀]
  have hskew₀ : PaperLib.Submodule.IsSkewlyLinked B M₀ M₂ := by
    refine (PaperLib.Submodule.isSkewlyLinked_span_singleton_iff hm₀).mpr ⟨?_, ?_, ?_⟩
    · change indefiniteHermitianForm 2 2 0 m₀ m₀ = 0
      rw [indefiniteHermitianForm_two_two_zero_apply]; norm_num [m₀]
    · change indefiniteHermitianForm 2 2 0 m₂₀ m₂₀ = 0
      rw [indefiniteHermitianForm_two_two_zero_apply]; norm_num [m₂₀]
    · change indefiniteHermitianForm 2 2 0 m₀ m₂₀ ≠ 0
      rw [indefiniteHermitianForm_two_two_zero_apply]; norm_num [m₀, m₂₀]
  have hsymm : B.IsSymm := isSymm_indefiniteHermitianForm 2 2 0
  have hnondeg : B.Nondegenerate := (nondegenerate_indefiniteHermitianForm_iff 2 2 0).mpr rfl
  have hM₁_le : M₁ ≤ N := le_sup_right
  have hM_inf : (N ⊓ N.orthogonalBilin B) ⊓ M₁ = ⊥ := hM_eq.symm ▸ hM₀_inf_M₁
  have hM_sup : (N ⊓ N.orthogonalBilin B) ⊔ M₁ = N := by rw [hM_eq]
  have hskew : PaperLib.Submodule.IsSkewlyLinked B (N ⊓ N.orthogonalBilin B) M₂ :=
    hM_eq.symm ▸ hskew₀
  obtain ⟨_, _, h12_inf_2, h123_inf_3, h1234_top⟩ :=
    IsSymm.four_subspace_witt_splitting hsymm hnondeg hM₁_le hM_inf hM_sup hM₂_le hskew
  have hdim_M : Module.finrank ℂ ↥(N ⊓ N.orthogonalBilin B) = 1 := by
    rw [hM_eq, finrank_span_singleton hm₀]
  have hdim_M₁ : Module.finrank ℂ M₁ = 1 := finrank_span_singleton hm₁₀
  have hdim_M₂ : Module.finrank ℂ M₂ = 1 := finrank_span_singleton hm₂₀
  let S₃ := ((N ⊓ N.orthogonalBilin B) ⊔ M₁ ⊔ M₂).orthogonalBilin B
  have hdim_M₃ : Module.finrank ℂ ↥S₃ = 1 := by
    have g1 := Submodule.finrank_sup_add_finrank_inf_eq (N ⊓ N.orthogonalBilin B) M₁
    rw [hM_inf, finrank_bot, add_zero, hdim_M, hdim_M₁] at g1
    have g2 := Submodule.finrank_sup_add_finrank_inf_eq ((N ⊓ N.orthogonalBilin B) ⊔ M₁) M₂
    rw [h12_inf_2, finrank_bot, add_zero, g1, hdim_M₂] at g2
    have g3 := Submodule.finrank_sup_add_finrank_inf_eq
      ((N ⊓ N.orthogonalBilin B) ⊔ M₁ ⊔ M₂) S₃
    rw [h123_inf_3, h1234_top, finrank_bot, add_zero, finrank_top, Module.finrank_fin_fun, g2] at g3
    omega
  exact ⟨B, N, M₁, M₂, hsymm, hnondeg, hM₁_le, hM_inf, hM_sup, hM₂_le, hskew,
    hdim_M, hdim_M₁, hdim_M₂, hdim_M₃⟩

/-- **Sharpness counterexample on `Fin 4 → ℂ`**: two nonzero, disjoint ($U \sqcap W = \bot$)
totally isotropic lines in a nondegenerate complex Hermitian space need *not* be skewly linked (and
their sum $U \sqcup W$ need not be nondegenerate) when $W \le U^\perp$. -/
theorem exists_disjoint_isTotallyIsotropic_not_isSkewlyLinked_fin_four :
    ∃ (B : (Fin 4 → ℂ) →ₛₗ[starRingEnd ℂ] (Fin 4 → ℂ) →ₗ[ℂ] ℂ)
      (U W : Submodule ℂ (Fin 4 → ℂ)),
      B.IsSymm ∧ B.Nondegenerate ∧
      U ≠ ⊥ ∧ W ≠ ⊥ ∧ U.IsTotallyIsotropic B ∧ W.IsTotallyIsotropic B ∧
      Disjoint U W ∧ W ≤ U.orthogonalBilin B ∧
      ¬ PaperLib.Submodule.IsSkewlyLinked B U W ∧
      ¬ (B.domRestrict₁₂ (U ⊔ W) (U ⊔ W)).Nondegenerate := by
  let B : (Fin 4 → ℂ) →ₛₗ[starRingEnd ℂ] (Fin 4 → ℂ) →ₗ[ℂ] ℂ := indefiniteHermitianForm 2 2 0
  let u : Fin 4 → ℂ := ![1, 0, 1, 0]
  let w : Fin 4 → ℂ := ![0, 1, 0, 1]
  have hu : u ≠ 0 := fun h ↦ by simpa [u] using congrFun h 0
  have hw : w ≠ 0 := fun h ↦ by simpa [w] using congrFun h 1
  have hBuu : B u u = 0 := by
    change indefiniteHermitianForm 2 2 0 u u = 0
    rw [indefiniteHermitianForm_two_two_zero_apply]; norm_num [u]
  have hBww : B w w = 0 := by
    change indefiniteHermitianForm 2 2 0 w w = 0
    rw [indefiniteHermitianForm_two_two_zero_apply]; norm_num [w]
  have hBuw : B u w = 0 := by
    change indefiniteHermitianForm 2 2 0 u w = 0
    rw [indefiniteHermitianForm_two_two_zero_apply]; norm_num [u, w]
  have hU_iso : (ℂ ∙ u).IsTotallyIsotropic B := isTotallyIsotropic_span_singleton_fin hBuu
  have hW_iso : (ℂ ∙ w).IsTotallyIsotropic B := isTotallyIsotropic_span_singleton_fin hBww
  have hdisj : Disjoint (ℂ ∙ u) (ℂ ∙ w) := by
    rw [disjoint_iff, eq_bot_iff]
    intro z ⟨hzu, hzw⟩
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hzu
    obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.mp hzw
    have ha0 : a = 0 := by simpa [u, w] using (congrFun hb 0).symm
    rw [ha0, zero_smul, Submodule.mem_bot]
  have hortho : (ℂ ∙ w) ≤ (ℂ ∙ u).orthogonalBilin B := by
    rw [Submodule.span_singleton_le_iff_mem, Submodule.mem_orthogonalBilin]
    intro x hx; obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx
    rw [LinearMap.map_smulₛₗ₂, hBuw, smul_zero]
  have hnot_skew : ¬ PaperLib.Submodule.IsSkewlyLinked B (ℂ ∙ u) (ℂ ∙ w) := by
    rw [PaperLib.Submodule.isSkewlyLinked_span_singleton_iff hu]
    rintro ⟨_, _, hne⟩; exact hne hBuw
  have hnot_nondeg : ¬ (B.domRestrict₁₂ ((ℂ ∙ u) ⊔ (ℂ ∙ w)) ((ℂ ∙ u) ⊔ (ℂ ∙ w))).Nondegenerate := by
    intro hnd
    have hu_mem : u ∈ ℂ ∙ u := Submodule.mem_span_singleton_self u
    have hu_sup : u ∈ (ℂ ∙ u) ⊔ (ℂ ∙ w) := Submodule.mem_sup_left hu_mem
    have hu0 : (⟨u, hu_sup⟩ : ↥((ℂ ∙ u) ⊔ (ℂ ∙ w))) = 0 := hnd.1 ⟨u, hu_sup⟩ fun ⟨z, hz⟩ ↦ by
      obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.mp hz
      change B u (x + y) = 0
      have hux : B u x = 0 := Submodule.isTotallyIsotropic_iff.mp hU_iso u hu_mem x hx
      rw [map_add, hux, hortho hy u hu_mem, add_zero]
    exact hu (congrArg Subtype.val hu0)
  exact ⟨B, ℂ ∙ u, ℂ ∙ w, isSymm_indefiniteHermitianForm 2 2 0,
    (nondegenerate_indefiniteHermitianForm_iff 2 2 0).mpr rfl,
    Submodule.span_singleton_eq_bot.not.mpr hu, Submodule.span_singleton_eq_bot.not.mpr hw,
    hU_iso, hW_iso, hdisj, hortho, hnot_skew, hnot_nondeg⟩

end Witnesses

end PaperLib.LinearMap
