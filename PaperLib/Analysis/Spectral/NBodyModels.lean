/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Spectral.NBodyCluster
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Order.Setoid.Basic
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Data.Fintype.Card
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.SetTheory.Cardinal.NatCard

/-!
# Mass-Weighted $N$-Body Configuration Spaces and Physical Cluster Models

This module constructs the two canonical physical realizations of
`PaperLib.NBodyCluster.GeneralizedNBodyStructure`:

* the center-of-mass-removed dynamical nuclei model
  (`PaperLib.NBodyCluster.dynamicalNucleiStructure`) on
  `PaperLib.NBodyCluster.centerOfMassSubspace m hm`, indexed by `Setoid (Fin N)`;
* the fixed (infinite-mass) nuclei model (`PaperLib.NBodyCluster.fixedNucleiStructure`) on
  `PaperLib.NBodyCluster.MassWeightedConfig N n m hm`, indexed by `Setoid (Fin (N + 1))`.

## Main Definitions

* `PaperLib.NBodyCluster.MassWeightedConfig`: the mass-weighted configuration space
  `Fin N → EuclideanSpace ℝ (Fin n)` equipped with the inner product
  `⟪x, y⟫_ℝ = ∑ j, (2 * m j) * ⟪x.coord j, y.coord j⟫_ℝ`.
* `PaperLib.NBodyCluster.centerOfMassSubspace`: the center-of-mass-removed subspace
  `{x | ∑ j, m j • x.coord j = 0}`.
* `PaperLib.NBodyCluster.dynamicalNucleiStructure`: the dynamical nuclei generalized $N$-body
  structure.
* `PaperLib.NBodyCluster.fixedNucleiStructure`: the fixed-nuclei generalized $N$-body structure.

## Main Results

* `PaperLib.NBodyCluster.dynamicalNucleiStructure_isNBodyType` and
  `PaperLib.NBodyCluster.fixedNucleiStructure_isNBodyType`: `N`-body type characterizations.
* `PaperLib.NBodyCluster.dynamicalNucleiStructure_internalProj_pairSetoid_coord`,
  `PaperLib.NBodyCluster.fixedNucleiStructure_internalProj_pairSetoid_zero_coord`, and
  `PaperLib.NBodyCluster.fixedNucleiStructure_internalProj_pairSetoid_succ_coord`: explicit
  coordinate formulas for pair internal projections.
* `PaperLib.NBodyCluster.dynamicalNucleiStructure_geom_props` and
  `PaperLib.NBodyCluster.fixedNucleiStructure_geom_props`: geometric range and bijectivity
  properties for both models.

All results are proved under standard Lean axioms.
-/

public section

open scoped InnerProductSpace

namespace PaperLib.NBodyCluster

private lemma orthogonal_inf_eq_sup_orthogonal {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (U V : Submodule ℝ E) :
    (U ⊓ V)ᗮ = Uᗮ ⊔ Vᗮ := by
  have h : (Uᗮ ⊔ Vᗮ)ᗮ = U ⊓ V := by
    ext x
    simp only [Submodule.mem_orthogonal, Submodule.mem_inf]
    constructor
    · intro hx
      refine ⟨?_, ?_⟩
      · rw [← Submodule.orthogonal_orthogonal U, Submodule.mem_orthogonal]
        exact fun y hy ↦ hx y (Submodule.mem_sup_left hy)
      · rw [← Submodule.orthogonal_orthogonal V, Submodule.mem_orthogonal]
        exact fun y hy ↦ hx y (Submodule.mem_sup_right hy)
    · rintro ⟨hu, hv⟩ y hy
      rcases Submodule.mem_sup.mp hy with ⟨u, hu', v, hv', rfl⟩
      rw [inner_add_left]
      have h1 : ⟪u, x⟫_ℝ = 0 := by
        rw [real_inner_comm]
        exact (Submodule.mem_orthogonal U _).mp hu' x hu
      have h2 : ⟪v, x⟫_ℝ = 0 := by
        rw [real_inner_comm]
        exact (Submodule.mem_orthogonal V _).mp hv' x hv
      rw [h1, h2, add_zero]
  rw [← h, Submodule.orthogonal_orthogonal]

private lemma internalProj_eq_of_mem_sub {X A : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
    [SemilatticeSup A] [BoundedOrder A]
    (S : GeneralizedNBodyStructure X A) (a : A) {x u : X}
    (hu_int : u ∈ S.internalSubspace a) (hu_ext : x - u ∈ S.externalSubspace a) :
    S.internalProj a x = u := by
  have hsplit : x = u + (x - u) := (add_sub_cancel u x).symm
  conv_lhs => rw [hsplit]
  rw [map_add, (S.internalProj_eq_self_iff a).mpr hu_int]
  have h0 : S.internalProj a (x - u) = 0 := by
    have hsum := S.internalProj_add_externalProj a (x - u)
    rw [(S.externalProj_eq_self_iff a).mpr hu_ext] at hsum
    exact add_right_cancel (hsum.trans (zero_add _).symm)
  rw [h0, add_zero]

/-! ### Section 1: Mass-Weighted Configuration Space -/

/-- The mass-weighted $N$-particle configuration space in `ℝⁿ` equipped with the inner product
`⟪x, y⟫_ℝ = ∑ j : Fin N, (2 * m j) * ⟪x.coord j, y.coord j⟫_ℝ`. -/
@[ext]
structure MassWeightedConfig (N n : ℕ) (m : Fin N → ℝ) (hm : ∀ j, 0 < m j) where
  /-- The particle coordinate tuple `(x₁, …, x_N) ∈ (ℝⁿ)^N`. -/
  coord : Fin N → EuclideanSpace ℝ (Fin n)

namespace MassWeightedConfig

variable {N n : ℕ} {m : Fin N → ℝ} {hm : ∀ j, 0 < m j}

instance instAddCommGroup : AddCommGroup (MassWeightedConfig N n m hm) where
  add x y := ⟨x.coord + y.coord⟩
  add_assoc x y z := MassWeightedConfig.ext (add_assoc x.coord y.coord z.coord)
  zero := ⟨0⟩
  zero_add x := MassWeightedConfig.ext (zero_add x.coord)
  add_zero x := MassWeightedConfig.ext (add_zero x.coord)
  nsmul k x := ⟨k • x.coord⟩
  nsmul_zero x := MassWeightedConfig.ext (zero_nsmul x.coord)
  nsmul_succ k x := MassWeightedConfig.ext (succ_nsmul x.coord k)
  neg x := ⟨-x.coord⟩
  sub x y := ⟨x.coord - y.coord⟩
  sub_eq_add_neg x y := MassWeightedConfig.ext (sub_eq_add_neg x.coord y.coord)
  zsmul k x := ⟨k • x.coord⟩
  zsmul_zero' x := MassWeightedConfig.ext (zero_zsmul x.coord)
  zsmul_succ' k x := MassWeightedConfig.ext (SubNegMonoid.zsmul_succ' k x.coord)
  zsmul_neg' k x := MassWeightedConfig.ext (SubNegMonoid.zsmul_neg' k x.coord)
  neg_add_cancel x := MassWeightedConfig.ext (neg_add_cancel x.coord)
  add_comm x y := MassWeightedConfig.ext (add_comm x.coord y.coord)

instance instModule : Module ℝ (MassWeightedConfig N n m hm) where
  smul c x := ⟨c • x.coord⟩
  one_smul x := MassWeightedConfig.ext (one_smul ℝ x.coord)
  mul_smul a b x := MassWeightedConfig.ext (mul_smul a b x.coord)
  smul_zero a := MassWeightedConfig.ext (smul_zero a)
  smul_add a x y := MassWeightedConfig.ext (smul_add a x.coord y.coord)
  add_smul a b x := MassWeightedConfig.ext (add_smul a b x.coord)
  zero_smul x := MassWeightedConfig.ext (zero_smul ℝ x.coord)

@[simp]
theorem zero_coord (j : Fin N) : (0 : MassWeightedConfig N n m hm).coord j = 0 := rfl

@[simp]
theorem add_coord (x y : MassWeightedConfig N n m hm) (j : Fin N) :
    (x + y).coord j = x.coord j + y.coord j := rfl

@[simp]
theorem neg_coord (x : MassWeightedConfig N n m hm) (j : Fin N) :
    (-x).coord j = -x.coord j := rfl

@[simp]
theorem sub_coord (x y : MassWeightedConfig N n m hm) (j : Fin N) :
    (x - y).coord j = x.coord j - y.coord j := rfl

@[simp]
theorem smul_coord (c : ℝ) (x : MassWeightedConfig N n m hm) (j : Fin N) :
    (c • x).coord j = c • x.coord j := rfl

/-- The mass-weighted inner product space core on `MassWeightedConfig N n m hm`. -/
@[expose, instance_reducible]
noncomputable def innerProductCore :
    InnerProductSpace.Core ℝ (MassWeightedConfig N n m hm) where
  inner x y := ∑ j : Fin N, (2 * m j) * ⟪x.coord j, y.coord j⟫_ℝ
  conj_inner_symm x y := by
    simp only [conj_trivial]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [real_inner_comm]
  re_inner_nonneg x := by
    change 0 ≤ ∑ j : Fin N, (2 * m j) * ⟪x.coord j, x.coord j⟫_ℝ
    apply Finset.sum_nonneg
    intro j _
    exact mul_nonneg (by linarith [hm j]) real_inner_self_nonneg
  add_left x y z := by
    simp only [add_coord, inner_add_left, mul_add, Finset.sum_add_distrib]
  smul_left x y r := by
    simp only [smul_coord, inner_smul_left, conj_trivial, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  definite x hx := by
    ext j
    have hterm : ∀ k ∈ (Finset.univ : Finset (Fin N)),
        0 ≤ (2 * m k) * ⟪x.coord k, x.coord k⟫_ℝ := fun k _ ↦
      mul_nonneg (by linarith [hm k]) real_inner_self_nonneg
    have hj0 := (Finset.sum_eq_zero_iff_of_nonneg hterm).mp hx j (Finset.mem_univ j)
    have hpos : (2 * m j) ≠ 0 := by linarith [hm j]
    have hinn : ⟪x.coord j, x.coord j⟫_ℝ = 0 := (mul_eq_zero.mp hj0).resolve_left hpos
    exact congr_fun (congr_arg WithLp.ofLp (inner_self_eq_zero.mp hinn)) _

/-- Definitional formula for the inner product of `MassWeightedConfig.innerProductCore`. -/
theorem innerProductCore_def (x y : MassWeightedConfig N n m hm) :
    (innerProductCore (N := N) (n := n) (m := m) (hm := hm)).inner x y =
      ∑ j : Fin N, (2 * m j) * ⟪x.coord j, y.coord j⟫_ℝ := rfl

noncomputable instance instNormedAddCommGroup :
    NormedAddCommGroup (MassWeightedConfig N n m hm) :=
  innerProductCore.toNormedAddCommGroup

noncomputable instance instInnerProductSpace :
    InnerProductSpace ℝ (MassWeightedConfig N n m hm) :=
  InnerProductSpace.ofCore innerProductCore.toCore

@[simp]
theorem inner_eq_sum (x y : MassWeightedConfig N n m hm) :
    ⟪x, y⟫_ℝ = ∑ j : Fin N, (2 * m j) * ⟪x.coord j, y.coord j⟫_ℝ := by
  change innerProductCore.inner x y = _
  rfl

theorem norm_sq_eq_sum (x : MassWeightedConfig N n m hm) :
    ‖x‖ ^ 2 = ∑ j : Fin N, (2 * m j) * ‖x.coord j‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_eq_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [real_inner_self_eq_norm_sq]

/-- Linear equivalence between `MassWeightedConfig N n m hm` and the underlying tuple space. -/
def coordEquiv :
    MassWeightedConfig N n m hm ≃ₗ[ℝ] (Fin N → EuclideanSpace ℝ (Fin n)) where
  toFun x := x.coord
  invFun f := ⟨f⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Forward evaluation of `MassWeightedConfig.coordEquiv`. -/
@[simp]
theorem coordEquiv_apply (x : MassWeightedConfig N n m hm) :
    coordEquiv x = x.coord := by
  rfl

/-- Inverse evaluation of `MassWeightedConfig.coordEquiv`. -/
@[simp]
theorem coordEquiv_symm_apply (f : Fin N → EuclideanSpace ℝ (Fin n)) :
    (coordEquiv (m := m) (hm := hm)).symm f = ⟨f⟩ := by
  rfl

instance instFiniteDimensional : FiniteDimensional ℝ (MassWeightedConfig N n m hm) :=
  LinearEquiv.finiteDimensional coordEquiv.symm

theorem finrank_eq : Module.finrank ℝ (MassWeightedConfig N n m hm) = n * N := by
  rw [coordEquiv.finrank_eq, Module.finrank_pi_fintype]
  simp [mul_comm]

end MassWeightedConfig

/-! ### Section 2: Dynamical Nuclei Model (Center-of-Mass-Removed Space) -/

section DynamicalNuclei

variable {N n : ℕ} (m : Fin N → ℝ) (hm : ∀ j, 0 < m j)

/-- The center-of-mass-removed subspace `{x | ∑ j, m j • x_j = 0}` of `MassWeightedConfig`. -/
def centerOfMassSubspace : Submodule ℝ (MassWeightedConfig N n m hm) where
  carrier := {x | ∑ j : Fin N, m j • x.coord j = 0}
  add_mem' {x y} hx hy := by
    simp only [Set.mem_ofPred_eq, MassWeightedConfig.add_coord, smul_add,
      Finset.sum_add_distrib] at hx hy ⊢
    rw [hx, hy, add_zero]
  zero_mem' := by
    simp
  smul_mem' c {x} hx := by
    simp only [Set.mem_ofPred_eq, MassWeightedConfig.smul_coord] at hx ⊢
    have h : ∑ j : Fin N, m j • (c • x.coord j) = c • ∑ j : Fin N, m j • x.coord j := by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [smul_comm]
    rw [h, hx, smul_zero]

@[simp]
theorem mem_centerOfMassSubspace_iff (x : MassWeightedConfig N n m hm) :
    x ∈ centerOfMassSubspace (n := n) m hm ↔ ∑ j : Fin N, m j • x.coord j = 0 := by
  unfold centerOfMassSubspace
  rfl

/-- The external subspace `X_a` for the dynamical nuclei model: configurations whose coordinates
are constant on each cluster of `a`. -/
def dynamicalExternalSubspace (a : Setoid (Fin N)) :
    Submodule ℝ (centerOfMassSubspace (n := n) m hm) where
  carrier := {x | ∀ i j : Fin N, a i j → x.1.coord i = x.1.coord j}
  add_mem' {x y} hx hy i j hij := by
    change (x.1 + y.1).coord i = (x.1 + y.1).coord j
    simp only [MassWeightedConfig.add_coord]
    rw [hx i j hij, hy i j hij]
  zero_mem' i j _ := rfl
  smul_mem' c {x} hx i j hij := by
    change (c • x.1).coord i = (c • x.1).coord j
    simp only [MassWeightedConfig.smul_coord]
    rw [hx i j hij]

theorem mem_dynamicalExternalSubspace_iff (a : Setoid (Fin N))
    (x : centerOfMassSubspace (n := n) m hm) :
    x ∈ dynamicalExternalSubspace m hm a ↔ ∀ i j : Fin N, a i j → x.1.coord i = x.1.coord j := by
  unfold dynamicalExternalSubspace
  rfl

/-- The internal subspace `X^a = (X_a)ᗮ` for the dynamical nuclei model. -/
noncomputable def dynamicalInternalSubspace (a : Setoid (Fin N)) :
    Submodule ℝ (centerOfMassSubspace (n := n) m hm) :=
  (dynamicalExternalSubspace m hm a)ᗮ

theorem dynamicalInternalSubspace_def (a : Setoid (Fin N)) :
    dynamicalInternalSubspace (n := n) m hm a = (dynamicalExternalSubspace m hm a)ᗮ := by
  unfold dynamicalInternalSubspace
  rfl

private lemma cluster_mass_pos (hm : ∀ j, 0 < m j) {a : Setoid (Fin N)} [DecidableEq (Quotient a)]
    (c : Quotient a) :
    0 < ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ Quotient.mk a j = c), m j := by
  obtain ⟨j₀, rfl⟩ := Quotient.exists_rep c
  exact Finset.sum_pos' (fun j _ ↦ (hm j).le) ⟨j₀, by simp, hm j₀⟩

private lemma total_mass_pos (hm : ∀ j, 0 < m j) (hN : Nonempty (Fin N)) :
    0 < ∑ j : Fin N, m j := by
  obtain ⟨j₀⟩ := hN
  exact Finset.sum_pos' (fun j _ ↦ (hm j).le) ⟨j₀, Finset.mem_univ j₀, hm j₀⟩

private noncomputable def clusterIndicatorCom {a : Setoid (Fin N)} [DecidableEq (Quotient a)]
    (c : Quotient a) (w : EuclideanSpace ℝ (Fin n)) : centerOfMassSubspace (n := n) m hm :=
  let Mc : ℝ := ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ Quotient.mk a j = c), m j
  let Mtot : ℝ := ∑ j : Fin N, m j
  ⟨⟨fun j ↦ (if Quotient.mk a j = c then (1 : ℝ) else 0) • w - (Mc / Mtot) • w⟩, by
    rw [mem_centerOfMassSubspace_iff]
    have hNonempty : Nonempty (Fin N) := by
      obtain ⟨j₀, _⟩ := Quotient.exists_rep c
      exact ⟨j₀⟩
    have hMtot : 0 < Mtot := total_mass_pos m hm hNonempty
    have h1 : ∑ j : Fin N, m j • ((if Quotient.mk a j = c then (1 : ℝ) else 0) • w -
          (Mc / Mtot) • w) =
        (∑ j : Fin N, (if Quotient.mk a j = c then m j else 0)) • w -
          (∑ j : Fin N, m j * (Mc / Mtot)) • w := by
      simp only [smul_sub, Finset.sum_sub_distrib]
      congr 1
      · rw [Finset.sum_smul]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        split_ifs <;> simp
      · rw [Finset.sum_smul]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [smul_smul]
    rw [h1, ← Finset.sum_filter, ← Finset.sum_mul]
    have hmul : Mtot * (Mc / Mtot) = Mc := mul_div_cancel₀ Mc (ne_of_gt hMtot)
    change Mc • w - (Mtot * (Mc / Mtot)) • w = 0
    rw [hmul, sub_self]⟩

private lemma clusterIndicatorCom_mem_external {a : Setoid (Fin N)} [DecidableEq (Quotient a)]
    (c : Quotient a) (w : EuclideanSpace ℝ (Fin n)) :
    clusterIndicatorCom m hm c w ∈ dynamicalExternalSubspace m hm a := by
  rw [mem_dynamicalExternalSubspace_iff]
  intro i j hij
  have hq : Quotient.mk a i = Quotient.mk a j := Quotient.sound hij
  dsimp only [clusterIndicatorCom]
  rw [hq]

/-- Explicit center-of-mass characterization of the dynamical internal subspace `X^a`. -/
theorem mem_dynamicalInternalSubspace_iff (a : Setoid (Fin N)) [DecidableEq (Quotient a)]
    (x : centerOfMassSubspace (n := n) m hm) :
    x ∈ dynamicalInternalSubspace m hm a ↔
      ∀ c : Quotient a,
        ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ Quotient.mk a j = c),
          m j • x.1.coord j = 0 := by
  rw [dynamicalInternalSubspace_def, Submodule.mem_orthogonal]
  constructor
  · intro hx c
    set w : EuclideanSpace ℝ (Fin n) :=
      ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ Quotient.mk a j = c), m j • x.1.coord j
    set Mc : ℝ := ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ Quotient.mk a j = c), m j
    set Mtot : ℝ := ∑ j : Fin N, m j
    let y : centerOfMassSubspace (n := n) m hm := clusterIndicatorCom m hm c w
    have hzero : ⟪y, x⟫_ℝ = 0 := hx y (clusterIndicatorCom_mem_external m hm c w)
    have hcalc : ⟪y, x⟫_ℝ = 2 * ⟪w, w⟫_ℝ := by
      change ⟪y.1, x.1⟫_ℝ = 2 * ⟪w, w⟫_ℝ
      rw [MassWeightedConfig.inner_eq_sum]
      have hx0 : ∑ j : Fin N, m j • x.1.coord j = 0 :=
        (mem_centerOfMassSubspace_iff m hm x.1).mp x.2
      have hterm : ∑ j : Fin N, (2 * m j) * ⟪y.1.coord j, x.1.coord j⟫_ℝ =
          2 * (∑ j : Fin N, (if Quotient.mk a j = c then ⟪w, m j • x.1.coord j⟫_ℝ else 0) -
            (Mc / Mtot) * ⟪w, ∑ j : Fin N, m j • x.1.coord j⟫_ℝ) := by
        rw [inner_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [y, clusterIndicatorCom, inner_sub_left, inner_smul_left, inner_smul_right,
          conj_trivial]
        split_ifs <;> ring
      rw [hterm, hx0, inner_zero_right, mul_zero, sub_zero, ← Finset.sum_filter, ← inner_sum]
    rw [hcalc] at hzero
    have hww : ⟪w, w⟫_ℝ = 0 := by linarith
    exact inner_self_eq_zero.mp hww
  · intro hx y hy
    change ⟪y.1, x.1⟫_ℝ = 0
    rw [MassWeightedConfig.inner_eq_sum]
    have hy' := (mem_dynamicalExternalSubspace_iff m hm a y).mp hy
    let f : Quotient a → EuclideanSpace ℝ (Fin n) :=
      Quotient.lift y.1.coord (fun i j hij ↦ hy' i j hij)
    have hrewrite : ∑ j : Fin N, (2 * m j) * ⟪y.1.coord j, x.1.coord j⟫_ℝ =
        2 * ∑ j : Fin N, ⟪f (Quotient.mk a j), m j • x.1.coord j⟫_ℝ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [inner_smul_right]
      have hfj : f (Quotient.mk a j) = y.1.coord j := rfl
      rw [hfj]
      ring
    rw [hrewrite]
    classical
    have : Fintype (Quotient a) := Quotient.fintype a
    have hfiber : ∑ j : Fin N, ⟪f (Quotient.mk a j), m j • x.1.coord j⟫_ℝ =
        ∑ c : Quotient a,
          ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ Quotient.mk a j = c),
            ⟪f c, m j • x.1.coord j⟫_ℝ := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := Quotient.mk a)
        (fun j _ ↦ Finset.mem_univ (Quotient.mk a j))]
      refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun j hj ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      rw [hj]
    rw [hfiber]
    have hsum0 : ∑ c : Quotient a,
        ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ Quotient.mk a j = c),
          ⟪f c, m j • x.1.coord j⟫_ℝ = 0 := by
      apply Finset.sum_eq_zero
      intro c _
      rw [← inner_sum, hx c, inner_zero_right]
    rw [hsum0, mul_zero]

private lemma dynamicalExternalSubspace_sup (a b : Setoid (Fin N)) :
    dynamicalExternalSubspace (n := n) m hm (a ⊔ b) =
      dynamicalExternalSubspace m hm a ⊓ dynamicalExternalSubspace m hm b := by
  ext x
  simp only [Submodule.mem_inf, mem_dynamicalExternalSubspace_iff]
  constructor
  · intro hx
    exact ⟨fun i j h ↦ hx i j ((Setoid.le_def.mp le_sup_left) h),
      fun i j h ↦ hx i j ((Setoid.le_def.mp le_sup_right) h)⟩
  · rintro ⟨ha, hb⟩ i j hij
    rw [Setoid.sup_eq_eqvGen] at hij
    induction hij with
    | rel u v huv =>
      rcases huv with huv | huv
      · exact ha u v huv
      · exact hb u v huv
    | refl u => rfl
    | symm u v _ ih => exact ih.symm
    | trans u v w _ _ ih1 ih2 => exact ih1.trans ih2

private lemma le_iff_dynamicalExternalSubspace_ge (hn : 1 ≤ n) (a b : Setoid (Fin N)) :
    a ≤ b ↔ dynamicalExternalSubspace (n := n) m hm b ≤ dynamicalExternalSubspace m hm a := by
  constructor
  · intro hab x hx
    rw [mem_dynamicalExternalSubspace_iff] at hx ⊢
    intro i j hij
    exact hx i j ((Setoid.le_def.mp hab) hij)
  · intro hle
    classical
    rw [Setoid.le_def]
    intro i j haij
    by_contra hnb
    let e0 : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, hn⟩ 1
    have he0 : e0 ≠ 0 := by
      intro h0
      have := congr_fun (congr_arg WithLp.ofLp h0) ⟨0, hn⟩
      simp [e0] at this
    let y : centerOfMassSubspace (n := n) m hm :=
      clusterIndicatorCom m hm (Quotient.mk b i) e0
    have hyb : y ∈ dynamicalExternalSubspace m hm b :=
      clusterIndicatorCom_mem_external m hm (Quotient.mk b i) e0
    have hya : y ∈ dynamicalExternalSubspace m hm a := hle hyb
    have heq : y.1.coord i = y.1.coord j :=
      (mem_dynamicalExternalSubspace_iff m hm a y).mp hya i j haij
    have hqj : Quotient.mk b j ≠ Quotient.mk b i := fun h ↦ hnb (Quotient.exact h.symm)
    simp only [y, clusterIndicatorCom, ↓reduceIte, hqj, one_smul, zero_smul, zero_sub] at heq
    have : e0 = 0 := by
      have := sub_eq_zero.mpr heq
      simpa using this
    exact he0 this

/-- The generalized $N$-body structure for the dynamical nuclei model on the
center-of-mass-removed configuration space, indexed by `Setoid (Fin N)`. -/
noncomputable def dynamicalNucleiStructure (N n : ℕ) (hn : 1 ≤ n)
    (m : Fin N → ℝ) (hm : ∀ j, 0 < m j) :
    GeneralizedNBodyStructure (centerOfMassSubspace (n := n) m hm) (Setoid (Fin N)) where
  finite_index := finite_setoid
  internalSubspace := dynamicalInternalSubspace m hm
  le_iff_internalSubspace_le a b := by
    rw [le_iff_dynamicalExternalSubspace_ge m hm hn a b,
      dynamicalInternalSubspace_def, dynamicalInternalSubspace_def]
    constructor
    · exact Submodule.orthogonal_le
    · intro h
      have h' := Submodule.orthogonal_le h
      simpa [Submodule.orthogonal_orthogonal] using h'
  internalSubspace_bot := by
    rw [dynamicalInternalSubspace_def]
    have htop : dynamicalExternalSubspace (n := n) m hm ⊥ = ⊤ := by
      ext x
      simp only [mem_dynamicalExternalSubspace_iff, Setoid.bot_def, Submodule.mem_top, iff_true]
      intro i j hij
      subst hij
      rfl
    rw [htop, Submodule.top_orthogonal_eq_bot]
  internalSubspace_top := by
    rw [dynamicalInternalSubspace_def]
    have hbot : dynamicalExternalSubspace (n := n) m hm ⊤ = ⊥ := by
      ext x
      simp only [mem_dynamicalExternalSubspace_iff, Setoid.top_def, Submodule.mem_bot]
      constructor
      · intro hx
        apply Subtype.ext
        apply MassWeightedConfig.ext
        funext j
        have hconst : ∀ k : Fin N, x.1.coord k = x.1.coord j := fun k ↦ hx k j trivial
        have hsum : (∑ k : Fin N, m k) • x.1.coord j = 0 := by
          rw [Finset.sum_smul]
          calc
            ∑ k : Fin N, m k • x.1.coord j = ∑ k : Fin N, m k • x.1.coord k := by
              refine Finset.sum_congr rfl fun k _ ↦ ?_
              rw [hconst k]
            _ = 0 := (mem_centerOfMassSubspace_iff m hm x.1).mp x.2
        have hpos : 0 < ∑ k : Fin N, m k := total_mass_pos m hm ⟨j⟩
        exact (smul_eq_zero.mp hsum).resolve_left (ne_of_gt hpos)
      · rintro rfl i j _
        rfl
    rw [hbot, Submodule.bot_orthogonal_eq_top]
  internalSubspace_sup a b := by
    rw [dynamicalInternalSubspace_def, dynamicalInternalSubspace_def,
      dynamicalInternalSubspace_def, dynamicalExternalSubspace_sup]
    exact orthogonal_inf_eq_sup_orthogonal _ _

@[simp]
theorem dynamicalNucleiStructure_internalSubspace (hn : 1 ≤ n) (a : Setoid (Fin N)) :
    (dynamicalNucleiStructure N n hn m hm).internalSubspace a =
      dynamicalInternalSubspace m hm a := by
  unfold dynamicalNucleiStructure
  rfl

@[simp]
theorem dynamicalNucleiStructure_externalSubspace (hn : 1 ≤ n) (a : Setoid (Fin N)) :
    (dynamicalNucleiStructure N n hn m hm).externalSubspace a =
      dynamicalExternalSubspace m hm a := by
  rw [GeneralizedNBodyStructure.externalSubspace_def, dynamicalNucleiStructure_internalSubspace,
    dynamicalInternalSubspace_def, Submodule.orthogonal_orthogonal]

theorem dynamicalNucleiStructure_clusterCount_eq_natCard (hn : 1 ≤ n) (hN : 1 ≤ N)
    (a : Setoid (Fin N)) :
    (dynamicalNucleiStructure N n hn m hm).clusterCount a = Nat.card (Quotient a) := by
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  exact (dynamicalNucleiStructure N n hn m hm).clusterCount_setoid_eq_natCard a

theorem dynamicalNucleiStructure_clusterCount_eq_card (hn : 1 ≤ n) (hN : 1 ≤ N)
    (a : Setoid (Fin N)) [DecidableRel a.r] :
    (dynamicalNucleiStructure N n hn m hm).clusterCount a = Fintype.card (Quotient a) := by
  rw [dynamicalNucleiStructure_clusterCount_eq_natCard m hm hn hN a, Nat.card_eq_fintype_card]

theorem dynamicalNucleiStructure_isNBodyType (hn : 1 ≤ n) (hN : 1 ≤ N) :
    (dynamicalNucleiStructure N n hn m hm).IsNBodyType N := by
  rw [GeneralizedNBodyStructure.isNBodyType_iff,
    dynamicalNucleiStructure_clusterCount_eq_natCard m hm hn hN,
    Nat.card_congr (Setoid.quotientBotEquiv (α := Fin N)), Nat.card_eq_fintype_card,
    Fintype.card_fin]

/-- Construct a center-of-mass vector supported on a pair `{i, j}` with relative displacement
`v`. -/
private noncomputable def dynamicalPairVec {i j : Fin N} (hij : i ≠ j)
    (v : EuclideanSpace ℝ (Fin n)) : centerOfMassSubspace (n := n) m hm :=
  ⟨⟨fun k ↦
    if k = i then (m j / (m i + m j)) • v
    else if k = j then -(m i / (m i + m j)) • v
    else 0⟩, by
    rw [mem_centerOfMassSubspace_iff]
    have hpos : m i + m j ≠ 0 := by linarith [hm i, hm j]
    rw [Finset.sum_eq_add i j hij]
    · simp only [↓reduceIte, hij.symm, neg_smul, smul_neg, smul_smul]
      have h1 : m i * (m j / (m i + m j)) = m j * (m i / (m i + m j)) := by field_simp
      rw [h1, add_neg_cancel]
    · intro k _ ⟨hki, hkj⟩
      simp [hki, hkj]
    · exact fun h ↦ absurd (Finset.mem_univ i) h
    · exact fun h ↦ absurd (Finset.mem_univ j) h⟩

private lemma dynamicalPairVec_mem_internal {i j : Fin N} (hij : i ≠ j)
    (v : EuclideanSpace ℝ (Fin n)) :
    dynamicalPairVec m hm hij v ∈ dynamicalInternalSubspace m hm (clusterPairSetoid i j) := by
  classical
  rw [mem_dynamicalInternalSubspace_iff]
  intro c
  have hpos : m i + m j ≠ 0 := by linarith [hm i, hm j]
  by_cases hci : c = Quotient.mk (clusterPairSetoid i j) i
  · subst hci
    have hfilt : Finset.univ.filter
        (fun k : Fin N ↦
          Quotient.mk (clusterPairSetoid i j) k = Quotient.mk (clusterPairSetoid i j) i) =
        {i, j} := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · intro h
        have hrel := (clusterPairSetoid_apply i j k i).mp (Quotient.exact h)
        rcases hrel with rfl | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> tauto
      · rintro (hk | hk)
        · rw [hk]
        · rw [hk]
          exact Quotient.sound ((clusterPairSetoid_apply i j j i).mpr (Or.inr (Or.inr ⟨rfl, rfl⟩)))
    rw [hfilt, Finset.sum_pair hij]
    simp only [dynamicalPairVec, ↓reduceIte, hij.symm, neg_smul, smul_neg, smul_smul]
    have h1 : m i * (m j / (m i + m j)) = m j * (m i / (m i + m j)) := by field_simp
    rw [h1, add_neg_cancel]
  · apply Finset.sum_eq_zero
    intro k hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
    have hki : k ≠ i := fun h ↦ hci (h ▸ hk.symm)
    have hkj : k ≠ j := by
      intro h
      rw [h] at hk
      have hji : Quotient.mk (clusterPairSetoid i j) j = Quotient.mk (clusterPairSetoid i j) i :=
        Quotient.sound ((clusterPairSetoid_apply i j j i).mpr (Or.inr (Or.inr ⟨rfl, rfl⟩)))
      exact hci (hk.symm.trans hji)
    simp [dynamicalPairVec, hki, hkj]

/-- Explicit coordinate formula for the pair internal projection `π^{(ij)}` in the dynamical
nuclei model. -/
theorem dynamicalNucleiStructure_internalProj_pairSetoid_coord (hn : 1 ≤ n)
    {i j : Fin N} (hij : i ≠ j) (x : centerOfMassSubspace (n := n) m hm) (k : Fin N) :
    (((dynamicalNucleiStructure N n hn m hm).internalProj (clusterPairSetoid i j) x).1).coord k =
      if k = i then (m j / (m i + m j)) • (x.1.coord i - x.1.coord j)
      else if k = j then -(m i / (m i + m j)) • (x.1.coord i - x.1.coord j)
      else 0 := by
  let S := dynamicalNucleiStructure N n hn m hm
  let u := dynamicalPairVec m hm hij (x.1.coord i - x.1.coord j)
  have hu_int : u ∈ S.internalSubspace (clusterPairSetoid i j) := by
    rw [dynamicalNucleiStructure_internalSubspace]
    exact dynamicalPairVec_mem_internal m hm hij _
  have hu_ext : x - u ∈ S.externalSubspace (clusterPairSetoid i j) := by
    rw [dynamicalNucleiStructure_externalSubspace, mem_dynamicalExternalSubspace_iff]
    intro p q hpq
    have hpos : m i + m j ≠ 0 := by linarith [hm i, hm j]
    have hdiff : (x - u).1.coord i = (x - u).1.coord j := by
      change x.1.coord i - u.1.coord i = x.1.coord j - u.1.coord j
      simp only [u, dynamicalPairVec, ↓reduceIte, hij.symm]
      have hsum : m j / (m i + m j) + m i / (m i + m j) = 1 := by field_simp; ring
      apply sub_eq_zero.mp
      calc
        (x.1.coord i - (m j / (m i + m j)) • (x.1.coord i - x.1.coord j)) -
            (x.1.coord j - (-(m i / (m i + m j))) • (x.1.coord i - x.1.coord j))
          = (1 - (m j / (m i + m j) + m i / (m i + m j))) • (x.1.coord i - x.1.coord j) := by
            module
        _ = 0 := by rw [hsum, sub_self, zero_smul]
    rcases (clusterPairSetoid_apply i j p q).mp hpq with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact hdiff
    · exact hdiff.symm
  rw [internalProj_eq_of_mem_sub S (clusterPairSetoid i j) hu_int hu_ext]
  rfl

private noncomputable def dynamicalClusterPairVec {a : Setoid (Fin N)}
    {p k : Fin N} (hpk : p ≠ k) (_hqk : Quotient.mk a k = Quotient.mk a p)
    (v : EuclideanSpace ℝ (Fin n)) : centerOfMassSubspace (n := n) m hm :=
  ⟨⟨fun l ↦ if l = p then v else if l = k then -(m p / m k) • v else 0⟩, by
    rw [mem_centerOfMassSubspace_iff, Finset.sum_eq_add p k hpk]
    · simp only [↓reduceIte, hpk.symm, neg_smul, smul_neg, smul_smul]
      rw [mul_div_cancel₀ _ (ne_of_gt (hm k)), add_neg_cancel]
    · intro l _ ⟨hlp, hlk⟩; simp [hlp, hlk]
    · exact fun h ↦ absurd (Finset.mem_univ p) h
    · exact fun h ↦ absurd (Finset.mem_univ k) h⟩

private lemma dynamicalClusterPairVec_mem_internal {a : Setoid (Fin N)}
    {p k : Fin N} (hpk : p ≠ k) (hqk : Quotient.mk a k = Quotient.mk a p)
    (v : EuclideanSpace ℝ (Fin n)) :
    dynamicalClusterPairVec m hm hpk hqk v ∈ dynamicalInternalSubspace m hm a := by
  classical
  rw [mem_dynamicalInternalSubspace_iff]
  intro c
  by_cases hcp : c = Quotient.mk a p
  · subst hcp
    have hp_mem : p ∈ Finset.univ.filter
        (fun l : Fin N ↦ Quotient.mk a l = Quotient.mk a p) := by simp
    have hk_mem : k ∈ Finset.univ.filter
        (fun l : Fin N ↦ Quotient.mk a l = Quotient.mk a p) := by simp [hqk]
    rw [Finset.sum_eq_add p k hpk]
    · simp only [dynamicalClusterPairVec, ↓reduceIte, hpk.symm, neg_smul, smul_neg, smul_smul]
      rw [mul_div_cancel₀ _ (ne_of_gt (hm k)), add_neg_cancel]
    · intro l _ ⟨hlp, hlk⟩; simp [dynamicalClusterPairVec, hlp, hlk]
    · exact fun h ↦ absurd hp_mem h
    · exact fun h ↦ absurd hk_mem h
  · apply Finset.sum_eq_zero
    intro l hl
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl
    have hlp : l ≠ p := fun h ↦ hcp (h ▸ hl.symm)
    have hlk : l ≠ k := fun h ↦ hcp (hqk ▸ h ▸ hl.symm)
    simp [dynamicalClusterPairVec, hlp, hlk]

/-- Geometric properties for the dynamical nuclei model when `N ≥ 3`: for any 2-cluster
decomposition `a` and pair decomposition `b` not refining `a`, `range (π^b ∘ π^a) = range (π^b)`
and `π^b` restricts to a bijection from `X_a` onto `X^b`. -/
theorem dynamicalNucleiStructure_geom_props (hn : 1 ≤ n) (hN : 3 ≤ N)
    {a b : Setoid (Fin N)}
    (ha : (dynamicalNucleiStructure N n hn m hm).clusterCount a = 2)
    (hb : (dynamicalNucleiStructure N n hn m hm).clusterCount b = N - 1)
    (hba : ¬ b ≤ a) :
    let S := dynamicalNucleiStructure N n hn m hm
    LinearMap.range ((S.internalProj b).comp (S.internalProj a)).toLinearMap =
        LinearMap.range (S.internalProj b).toLinearMap ∧
      Set.BijOn (S.internalProj b) (S.externalSubspace a : Set _)
        (S.internalSubspace b : Set _) := by
  classical
  let S := dynamicalNucleiStructure N n hn m hm
  have hN1 : 1 ≤ N := by omega
  have hbcard : Nat.card (Quotient b) + 1 = Fintype.card (Fin N) := by
    rw [← dynamicalNucleiStructure_clusterCount_eq_natCard m hm hn hN1 b, hb, Fintype.card_fin]
    omega
  obtain ⟨i, j, hij, rfl⟩ := exists_pairSetoid_of_natCard_quotient_eq_sub_one hbcard
  have hnaij : ¬ a i j := fun h ↦ hba (clusterPairSetoid_le_iff.mpr h)
  have hqi_ne_qj : Quotient.mk a i ≠ Quotient.mk a j := fun h ↦ hnaij (Quotient.exact h)
  have ha_card : Fintype.card (Quotient a) = 2 := by
    have := dynamicalNucleiStructure_clusterCount_eq_natCard m hm hn hN1 a
    rw [Nat.card_eq_fintype_card] at this
    omega
  have ha_cases : ∀ k : Fin N, Quotient.mk a k = Quotient.mk a i ∨
      Quotient.mk a k = Quotient.mk a j := by
    intro k
    have hmem : ({Quotient.mk a i, Quotient.mk a j} : Finset (Quotient a)) = Finset.univ := by
      apply Finset.eq_univ_of_card
      rw [Finset.card_pair hqi_ne_qj, ha_card]
    have hk : Quotient.mk a k ∈ ({Quotient.mk a i, Quotient.mk a j} : Finset (Quotient a)) := by
      rw [hmem]; exact Finset.mem_univ _
    simpa using hk
  have hmem_pair : ∀ u ∈ S.internalSubspace (clusterPairSetoid i j),
      u = dynamicalPairVec m hm hij (u.1.coord i - u.1.coord j) := by
    intro u hu
    have hpu : S.internalProj (clusterPairSetoid i j) u = u :=
      (S.internalProj_eq_self_iff _).mpr hu
    apply Subtype.ext
    apply MassWeightedConfig.ext
    funext k
    conv_lhs => rw [← hpu]
    rw [dynamicalNucleiStructure_internalProj_pairSetoid_coord m hm hn hij u k]
    rfl
  constructor
  · apply le_antisymm
    · rintro y ⟨x, rfl⟩
      exact ⟨S.internalProj a x, rfl⟩
    · rintro y ⟨x, rfl⟩
      have hy_mem :
          S.internalProj (clusterPairSetoid i j) x ∈ S.internalSubspace (clusterPairSetoid i j) :=
        S.internalProj_mem _ x
      set v : EuclideanSpace ℝ (Fin n) :=
        (S.internalProj (clusterPairSetoid i j) x).1.coord i -
          (S.internalProj (clusterPairSetoid i j) x).1.coord j
      have hthird : ∃ k : Fin N, k ≠ i ∧ k ≠ j := by
        have hlt : ({i, j} : Finset (Fin N)).card < (Finset.univ : Finset (Fin N)).card := by
          rw [Finset.card_pair hij, Finset.card_fin]
          omega
        obtain ⟨k, _, hk⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
        exact ⟨k, hk.1, hk.2⟩
      obtain ⟨k, hki, hkj⟩ := hthird
      have hproj_eq : ∀ z : centerOfMassSubspace (n := n) m hm,
          z.1.coord i - z.1.coord j = v →
            S.internalProj (clusterPairSetoid i j) z =
              S.internalProj (clusterPairSetoid i j) x := by
        intro z hz
        rw [hmem_pair _ hy_mem]
        apply Subtype.ext
        apply MassWeightedConfig.ext
        funext l
        rw [dynamicalNucleiStructure_internalProj_pairSetoid_coord m hm hn hij z l, hz]
        rfl
      rcases ha_cases k with hqk | hqk
      · let z := dynamicalClusterPairVec m hm hki.symm hqk v
        have hz_int : z ∈ S.internalSubspace a :=
          dynamicalClusterPairVec_mem_internal m hm hki.symm hqk v
        refine ⟨z, ?_⟩
        change S.internalProj (clusterPairSetoid i j) (S.internalProj a z) =
          S.internalProj (clusterPairSetoid i j) x
        rw [(S.internalProj_eq_self_iff a).mpr hz_int]
        apply hproj_eq z
        simp [z, dynamicalClusterPairVec, hij.symm, hkj.symm]
      · let z := dynamicalClusterPairVec m hm hkj.symm hqk (-v)
        have hz_int : z ∈ S.internalSubspace a :=
          dynamicalClusterPairVec_mem_internal m hm hkj.symm hqk (-v)
        refine ⟨z, ?_⟩
        change S.internalProj (clusterPairSetoid i j) (S.internalProj a z) =
          S.internalProj (clusterPairSetoid i j) x
        rw [(S.internalProj_eq_self_iff a).mpr hz_int]
        apply hproj_eq z
        simp [z, dynamicalClusterPairVec, hij, hki.symm]
  · refine ⟨fun x _ ↦ S.internalProj_mem _ x, ?_, ?_⟩
    · have hinj := (S.injective_internalProj_on_externalSubspace ha hba).2
      intro x hx y hy hxy
      exact congr_arg Subtype.val (hinj (a₁ := ⟨x, hx⟩) (a₂ := ⟨y, hy⟩) hxy)
    · intro u hu
      set v : EuclideanSpace ℝ (Fin n) := u.1.coord i - u.1.coord j
      set M1 : ℝ := ∑ k ∈ Finset.univ.filter
        (fun k : Fin N ↦ Quotient.mk a k = Quotient.mk a i), m k
      set M2 : ℝ := ∑ k ∈ Finset.univ.filter
        (fun k : Fin N ↦ Quotient.mk a k = Quotient.mk a j), m k
      have hM1 : 0 < M1 := cluster_mass_pos m hm (Quotient.mk a i)
      have hM2 : 0 < M2 := cluster_mass_pos m hm (Quotient.mk a j)
      have hM12 : M1 + M2 ≠ 0 := by linarith
      let yRaw : MassWeightedConfig N n m hm :=
        ⟨fun k ↦ if Quotient.mk a k = Quotient.mk a i then (M2 / (M1 + M2)) • v
          else -(M1 / (M1 + M2)) • v⟩
      have hyCom : yRaw ∈ centerOfMassSubspace (n := n) m hm := by
        rw [mem_centerOfMassSubspace_iff]
        have hdisj : Disjoint
            (Finset.univ.filter (fun k : Fin N ↦ Quotient.mk a k = Quotient.mk a i))
            (Finset.univ.filter (fun k : Fin N ↦ Quotient.mk a k = Quotient.mk a j)) := by
          rw [Finset.disjoint_filter]
          intro k _ h1 h2
          exact hqi_ne_qj (h1.symm.trans h2)
        have hunion :
            Finset.univ.filter (fun k : Fin N ↦ Quotient.mk a k = Quotient.mk a i) ∪
              Finset.univ.filter (fun k : Fin N ↦ Quotient.mk a k = Quotient.mk a j) =
              Finset.univ := by
          ext k
          simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
          exact ha_cases k
        rw [← hunion, Finset.sum_union hdisj]
        have hsum1 : ∑ k ∈ Finset.univ.filter (fun k : Fin N ↦ Quotient.mk a k = Quotient.mk a i),
            m k • yRaw.coord k = (M1 * (M2 / (M1 + M2))) • v := by
          calc
            _ = ∑ k ∈ Finset.univ.filter (fun k : Fin N ↦ Quotient.mk a k = Quotient.mk a i),
                (m k * (M2 / (M1 + M2))) • v := by
              refine Finset.sum_congr rfl fun k hk ↦ ?_
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
              simp [yRaw, hk, smul_smul]
            _ = (∑ k ∈ Finset.univ.filter (fun k : Fin N ↦ Quotient.mk a k = Quotient.mk a i),
                m k * (M2 / (M1 + M2))) • v := by rw [Finset.sum_smul]
            _ = (M1 * (M2 / (M1 + M2))) • v := by rw [← Finset.sum_mul]
        have hsum2 : ∑ k ∈ Finset.univ.filter (fun k : Fin N ↦ Quotient.mk a k = Quotient.mk a j),
            m k • yRaw.coord k = -(M2 * (M1 / (M1 + M2))) • v := by
          calc
            _ = ∑ k ∈ Finset.univ.filter (fun k : Fin N ↦ Quotient.mk a k = Quotient.mk a j),
                -(m k * (M1 / (M1 + M2))) • v := by
              refine Finset.sum_congr rfl fun k hk ↦ ?_
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
              have hne : Quotient.mk a k ≠ Quotient.mk a i := fun h ↦ hqi_ne_qj (h.symm.trans hk)
              simp [yRaw, hne, smul_smul, neg_smul]
            _ = -(∑ k ∈ Finset.univ.filter (fun k : Fin N ↦ Quotient.mk a k = Quotient.mk a j),
                (m k * (M1 / (M1 + M2))) • v) := by
              simp [Finset.sum_neg_distrib]
            _ = -(M2 * (M1 / (M1 + M2))) • v := by
              rw [← Finset.sum_smul, ← Finset.sum_mul, neg_smul]
        rw [hsum1, hsum2]
        have heq : M1 * (M2 / (M1 + M2)) = M2 * (M1 / (M1 + M2)) := by field_simp
        rw [heq, neg_smul, add_neg_cancel]
      let y : centerOfMassSubspace (n := n) m hm := ⟨yRaw, hyCom⟩
      have hyExt : y ∈ S.externalSubspace a := by
        rw [dynamicalNucleiStructure_externalSubspace, mem_dynamicalExternalSubspace_iff]
        intro p q hpq
        have hq : Quotient.mk a p = Quotient.mk a q := Quotient.sound hpq
        simp [y, yRaw, hq]
      refine ⟨y, hyExt, ?_⟩
      rw [hmem_pair u hu]
      apply Subtype.ext
      apply MassWeightedConfig.ext
      funext k
      rw [dynamicalNucleiStructure_internalProj_pairSetoid_coord m hm hn hij y k]
      have hydiff : y.1.coord i - y.1.coord j = v := by
        simp only [y, yRaw, ↓reduceIte, hqi_ne_qj.symm]
        rw [neg_smul, sub_neg_eq_add, ← add_smul]
        have h1 : M2 / (M1 + M2) + M1 / (M1 + M2) = 1 := by field_simp; ring
        rw [h1, one_smul]
      rw [hydiff]
      rfl

end DynamicalNuclei

/-! ### Section 3: Fixed (Infinite-Mass) Nuclei Model -/

section FixedNuclei

variable {N n : ℕ} (m : Fin N → ℝ) (hm : ∀ j, 0 < m j)

/-- Extend a configuration `x : MassWeightedConfig N n m hm` by placing the fixed nucleus at `0`
in slot `0 : Fin (N + 1)`. -/
private def extCoord (x : MassWeightedConfig N n m hm) :
    Fin (N + 1) → EuclideanSpace ℝ (Fin n) :=
  Fin.cases 0 x.coord

/-- The external subspace `X_a` for the fixed-nuclei model indexed by `Setoid (Fin (N + 1))`. -/
def fixedExternalSubspace (a : Setoid (Fin (N + 1))) :
    Submodule ℝ (MassWeightedConfig N n m hm) where
  carrier := {x | (∀ j : Fin N, a 0 j.succ → x.coord j = 0) ∧
    (∀ i j : Fin N, a i.succ j.succ → x.coord i = x.coord j)}
  add_mem' {x y} hx hy := by
    refine ⟨fun j hj ↦ ?_, fun i j hij ↦ ?_⟩
    · simp [hx.1 j hj, hy.1 j hj]
    · simp [hx.2 i j hij, hy.2 i j hij]
  zero_mem' := ⟨fun _ _ ↦ rfl, fun _ _ _ ↦ rfl⟩
  smul_mem' c {x} hx := by
    refine ⟨fun j hj ↦ ?_, fun i j hij ↦ ?_⟩
    · simp [hx.1 j hj]
    · simp [hx.2 i j hij]

theorem mem_fixedExternalSubspace_iff (a : Setoid (Fin (N + 1)))
    (x : MassWeightedConfig N n m hm) :
    x ∈ fixedExternalSubspace m hm a ↔
      (∀ j : Fin N, a 0 j.succ → x.coord j = 0) ∧
        (∀ i j : Fin N, a i.succ j.succ → x.coord i = x.coord j) := by
  unfold fixedExternalSubspace
  rfl

private lemma mem_fixedExternalSubspace_iff_extCoord (a : Setoid (Fin (N + 1)))
    (x : MassWeightedConfig N n m hm) :
    x ∈ fixedExternalSubspace m hm a ↔
      ∀ p q : Fin (N + 1), a p q → extCoord m hm x p = extCoord m hm x q := by
  rw [mem_fixedExternalSubspace_iff]
  constructor
  · rintro ⟨h0, h1⟩ p q
    refine Fin.cases ?_ (fun i ↦ ?_) p
    · refine Fin.cases (fun _ ↦ rfl) (fun j hpq ↦ ?_) q
      simp [extCoord, (h0 j hpq).symm]
    · refine Fin.cases (fun hpq ↦ ?_) (fun j hpq ↦ ?_) q
      · simp [extCoord, h0 i (a.symm' hpq)]
      · simp [extCoord, h1 i j hpq]
  · intro h
    refine ⟨fun j hj ↦ ?_, fun i j hij ↦ ?_⟩
    · simpa [extCoord] using (h 0 j.succ hj).symm
    · simpa [extCoord] using h i.succ j.succ hij

/-- The internal subspace `X^a = (X_a)ᗮ` for the fixed-nuclei model. -/
noncomputable def fixedInternalSubspace (a : Setoid (Fin (N + 1))) :
    Submodule ℝ (MassWeightedConfig N n m hm) :=
  (fixedExternalSubspace m hm a)ᗮ

theorem fixedInternalSubspace_def (a : Setoid (Fin (N + 1))) :
    fixedInternalSubspace (n := n) m hm a = (fixedExternalSubspace m hm a)ᗮ := by
  unfold fixedInternalSubspace
  rfl

/-- Explicit cluster-momentum characterization of the fixed-nuclei internal subspace `X^a`:
the mass-weighted sum vanishes on every cluster not containing the fixed nucleus `0`. -/
theorem mem_fixedInternalSubspace_iff (a : Setoid (Fin (N + 1))) [DecidableEq (Quotient a)]
    (x : MassWeightedConfig N n m hm) :
    x ∈ fixedInternalSubspace m hm a ↔
      ∀ c : Quotient a, c ≠ Quotient.mk a 0 →
        ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ Quotient.mk a j.succ = c),
          m j • x.coord j = 0 := by
  rw [fixedInternalSubspace_def, Submodule.mem_orthogonal]
  constructor
  · intro hx c hc
    set w : EuclideanSpace ℝ (Fin n) :=
      ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ Quotient.mk a j.succ = c), m j • x.coord j
    let y : MassWeightedConfig N n m hm :=
      ⟨fun j ↦ if Quotient.mk a j.succ = c then w else 0⟩
    have hy : y ∈ fixedExternalSubspace m hm a := by
      rw [mem_fixedExternalSubspace_iff]
      refine ⟨fun j hj ↦ ?_, fun i j hij ↦ ?_⟩
      · have hne : Quotient.mk a j.succ ≠ c := fun h ↦
          hc (h.symm.trans (Quotient.sound (a.symm' hj)))
        simp [y, hne]
      · have hq : Quotient.mk a i.succ = Quotient.mk a j.succ := Quotient.sound hij
        simp [y, hq]
    have hzero : ⟪y, x⟫_ℝ = 0 := hx y hy
    have hcalc : ⟪y, x⟫_ℝ = 2 * ⟪w, w⟫_ℝ := by
      rw [MassWeightedConfig.inner_eq_sum]
      have hterm : ∑ j : Fin N, (2 * m j) * ⟪y.coord j, x.coord j⟫_ℝ =
          2 * ∑ j : Fin N,
            if Quotient.mk a j.succ = c then ⟪w, m j • x.coord j⟫_ℝ else 0 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [y, inner_smul_right]
        split_ifs <;> simp [mul_assoc]
      rw [hterm, ← Finset.sum_filter, ← inner_sum]
    rw [hcalc] at hzero
    have hww : ⟪w, w⟫_ℝ = 0 := by linarith
    exact inner_self_eq_zero.mp hww
  · intro hx y hy
    rw [MassWeightedConfig.inner_eq_sum]
    have hyext := (mem_fixedExternalSubspace_iff_extCoord m hm a y).mp hy
    let f : Quotient a → EuclideanSpace ℝ (Fin n) :=
      Quotient.lift (extCoord m hm y) (fun p q hpq ↦ hyext p q hpq)
    have hf0 : f (Quotient.mk a 0) = 0 := rfl
    have hrewrite : ∑ j : Fin N, (2 * m j) * ⟪y.coord j, x.coord j⟫_ℝ =
        2 * ∑ j : Fin N, ⟪f (Quotient.mk a j.succ), m j • x.coord j⟫_ℝ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [inner_smul_right]
      have hfj : f (Quotient.mk a j.succ) = y.coord j := rfl
      rw [hfj]
      ring
    rw [hrewrite]
    classical
    have : Fintype (Quotient a) := Quotient.fintype a
    have hfiber : ∑ j : Fin N, ⟪f (Quotient.mk a j.succ), m j • x.coord j⟫_ℝ =
        ∑ c : Quotient a,
          ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ Quotient.mk a j.succ = c),
            ⟪f c, m j • x.coord j⟫_ℝ := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun j : Fin N ↦ Quotient.mk a j.succ)
        (fun j _ ↦ Finset.mem_univ _)]
      refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun j hj ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      rw [hj]
    rw [hfiber]
    have hsum0 : ∑ c : Quotient a,
        ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ Quotient.mk a j.succ = c),
          ⟪f c, m j • x.coord j⟫_ℝ = 0 := by
      apply Finset.sum_eq_zero
      intro c _
      by_cases hc : c = Quotient.mk a 0
      · subst hc
        simp [hf0]
      · rw [← inner_sum, hx c hc, inner_zero_right]
    rw [hsum0, mul_zero]

private lemma fixedExternalSubspace_sup (a b : Setoid (Fin (N + 1))) :
    fixedExternalSubspace (n := n) m hm (a ⊔ b) =
      fixedExternalSubspace m hm a ⊓ fixedExternalSubspace m hm b := by
  ext x
  simp only [Submodule.mem_inf, mem_fixedExternalSubspace_iff_extCoord]
  constructor
  · intro hx
    exact ⟨fun p q h ↦ hx p q ((Setoid.le_def.mp le_sup_left) h),
      fun p q h ↦ hx p q ((Setoid.le_def.mp le_sup_right) h)⟩
  · rintro ⟨ha, hb⟩ p q hpq
    rw [Setoid.sup_eq_eqvGen] at hpq
    induction hpq with
    | rel u v huv =>
      rcases huv with huv | huv
      · exact ha u v huv
      · exact hb u v huv
    | refl u => rfl
    | symm u v _ ih => exact ih.symm
    | trans u v w _ _ ih1 ih2 => exact ih1.trans ih2

private lemma le_iff_fixedExternalSubspace_ge (hn : 1 ≤ n) (a b : Setoid (Fin (N + 1))) :
    a ≤ b ↔ fixedExternalSubspace (n := n) m hm b ≤ fixedExternalSubspace m hm a := by
  constructor
  · intro hab x hx
    rw [mem_fixedExternalSubspace_iff_extCoord] at hx ⊢
    intro p q hpq
    exact hx p q ((Setoid.le_def.mp hab) hpq)
  · intro hle
    classical
    rw [Setoid.le_def]
    intro p q hapq
    by_contra hnb
    let e0 : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, hn⟩ 1
    have he0 : e0 ≠ 0 := by
      intro h0
      have := congr_fun (congr_arg WithLp.ofLp h0) ⟨0, hn⟩
      simp [e0] at this
    have hqne : Quotient.mk b p ≠ Quotient.mk b q := fun h ↦ hnb (Quotient.exact h)
    have hex : ∃ c : Quotient b, c ≠ Quotient.mk b 0 ∧
        (Quotient.mk b p = c ∧ Quotient.mk b q ≠ c ∨
          Quotient.mk b q = c ∧ Quotient.mk b p ≠ c) := by
      by_cases hp0 : Quotient.mk b p = Quotient.mk b 0
      · exact ⟨Quotient.mk b q, fun h ↦ hqne (hp0.trans h.symm), Or.inr ⟨rfl, hqne⟩⟩
      · exact ⟨Quotient.mk b p, hp0, Or.inl ⟨rfl, hqne.symm⟩⟩
    obtain ⟨c, hc0, hcases⟩ := hex
    let y : MassWeightedConfig N n m hm :=
      ⟨fun j ↦ if Quotient.mk b j.succ = c then e0 else 0⟩
    have hyext : ∀ r : Fin (N + 1),
        extCoord m hm y r = if Quotient.mk b r = c then e0 else 0 := by
      intro r
      refine Fin.cases ?_ (fun j ↦ rfl) r
      simp [extCoord, hc0.symm]
    have hyb : y ∈ fixedExternalSubspace m hm b := by
      rw [mem_fixedExternalSubspace_iff_extCoord]
      intro u v huv
      rw [hyext u, hyext v, Quotient.sound huv]
    have hya : y ∈ fixedExternalSubspace m hm a := hle hyb
    have heq := (mem_fixedExternalSubspace_iff_extCoord m hm a y).mp hya p q hapq
    rw [hyext p, hyext q] at heq
    rcases hcases with ⟨hp, hq⟩ | ⟨hq, hp⟩
    · simp only [hp, hq, ↓reduceIte] at heq
      exact he0 heq
    · simp only [hp, hq, ↓reduceIte] at heq
      exact he0 heq.symm

/-- The generalized $N$-body structure for the fixed-nuclei model on `MassWeightedConfig N n m hm`,
indexed by `Setoid (Fin (N + 1))` with `0` representing the fixed nuclei at the origin. -/
noncomputable def fixedNucleiStructure (N n : ℕ) (hn : 1 ≤ n)
    (m : Fin N → ℝ) (hm : ∀ j, 0 < m j) :
    GeneralizedNBodyStructure (MassWeightedConfig N n m hm) (Setoid (Fin (N + 1))) where
  finite_index := finite_setoid
  internalSubspace := fixedInternalSubspace m hm
  le_iff_internalSubspace_le a b := by
    rw [le_iff_fixedExternalSubspace_ge m hm hn a b,
      fixedInternalSubspace_def, fixedInternalSubspace_def]
    constructor
    · exact Submodule.orthogonal_le
    · intro h
      have h' := Submodule.orthogonal_le h
      simpa [Submodule.orthogonal_orthogonal] using h'
  internalSubspace_bot := by
    rw [fixedInternalSubspace_def]
    have htop : fixedExternalSubspace (n := n) m hm ⊥ = ⊤ := by
      ext x
      simp only [mem_fixedExternalSubspace_iff, Setoid.bot_def, Submodule.mem_top, iff_true]
      exact ⟨fun j h ↦ absurd h (Fin.succ_ne_zero j).symm,
        fun i j h ↦ by rw [Fin.succ_injective _ h]⟩
    rw [htop, Submodule.top_orthogonal_eq_bot]
  internalSubspace_top := by
    rw [fixedInternalSubspace_def]
    have hbot : fixedExternalSubspace (n := n) m hm ⊤ = ⊥ := by
      ext x
      simp only [mem_fixedExternalSubspace_iff, Setoid.top_def, Submodule.mem_bot]
      constructor
      · rintro ⟨h0, _⟩
        apply MassWeightedConfig.ext
        funext j
        exact h0 j trivial
      · rintro rfl
        exact ⟨fun _ _ ↦ rfl, fun _ _ _ ↦ rfl⟩
    rw [hbot, Submodule.bot_orthogonal_eq_top]
  internalSubspace_sup a b := by
    rw [fixedInternalSubspace_def, fixedInternalSubspace_def, fixedInternalSubspace_def,
      fixedExternalSubspace_sup]
    exact orthogonal_inf_eq_sup_orthogonal _ _

@[simp]
theorem fixedNucleiStructure_internalSubspace (hn : 1 ≤ n) (a : Setoid (Fin (N + 1))) :
    (fixedNucleiStructure N n hn m hm).internalSubspace a = fixedInternalSubspace m hm a := by
  unfold fixedNucleiStructure
  rfl

@[simp]
theorem fixedNucleiStructure_externalSubspace (hn : 1 ≤ n) (a : Setoid (Fin (N + 1))) :
    (fixedNucleiStructure N n hn m hm).externalSubspace a = fixedExternalSubspace m hm a := by
  rw [GeneralizedNBodyStructure.externalSubspace_def, fixedNucleiStructure_internalSubspace,
    fixedInternalSubspace_def, Submodule.orthogonal_orthogonal]

theorem fixedNucleiStructure_clusterCount_eq_natCard (hn : 1 ≤ n) (a : Setoid (Fin (N + 1))) :
    (fixedNucleiStructure N n hn m hm).clusterCount a = Nat.card (Quotient a) :=
  (fixedNucleiStructure N n hn m hm).clusterCount_setoid_eq_natCard a

theorem fixedNucleiStructure_clusterCount_eq_card (hn : 1 ≤ n) (a : Setoid (Fin (N + 1)))
    [DecidableRel a.r] :
    (fixedNucleiStructure N n hn m hm).clusterCount a = Fintype.card (Quotient a) := by
  rw [fixedNucleiStructure_clusterCount_eq_natCard m hm hn a, Nat.card_eq_fintype_card]

theorem fixedNucleiStructure_isNBodyType (hn : 1 ≤ n) :
    (fixedNucleiStructure N n hn m hm).IsNBodyType (N + 1) := by
  rw [GeneralizedNBodyStructure.isNBodyType_iff,
    fixedNucleiStructure_clusterCount_eq_natCard m hm hn,
    Nat.card_congr (Setoid.quotientBotEquiv (α := Fin (N + 1))), Nat.card_eq_fintype_card,
    Fintype.card_fin]

/-- Explicit coordinate formula for a nucleus–electron pair projection `π^{(0, j+1)}` in the
fixed-nuclei model. -/
theorem fixedNucleiStructure_internalProj_pairSetoid_zero_coord (hn : 1 ≤ n)
    (j : Fin N) (x : MassWeightedConfig N n m hm) (k : Fin N) :
    ((fixedNucleiStructure N n hn m hm).internalProj (clusterPairSetoid 0 j.succ) x).coord k =
      if k = j then x.coord j else 0 := by
  let S := fixedNucleiStructure N n hn m hm
  let u : MassWeightedConfig N n m hm := ⟨fun l ↦ if l = j then x.coord j else 0⟩
  have hu_int : u ∈ S.internalSubspace (clusterPairSetoid 0 j.succ) := by
    classical
    rw [fixedNucleiStructure_internalSubspace, mem_fixedInternalSubspace_iff]
    intro c hc
    apply Finset.sum_eq_zero
    intro l hl
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl
    have hlj : l ≠ j := by
      intro h
      rw [h] at hl
      have hj0 :
          Quotient.mk (clusterPairSetoid 0 j.succ) j.succ =
            Quotient.mk (clusterPairSetoid 0 j.succ) 0 :=
        Quotient.sound
          ((clusterPairSetoid_apply 0 j.succ j.succ 0).mpr (Or.inr (Or.inr ⟨rfl, rfl⟩)))
      exact hc (hl.symm.trans hj0)
    simp [u, hlj]
  have hu_ext : x - u ∈ S.externalSubspace (clusterPairSetoid 0 j.succ) := by
    rw [fixedNucleiStructure_externalSubspace, mem_fixedExternalSubspace_iff]
    refine ⟨fun l hl ↦ ?_, fun p q hpq ↦ ?_⟩
    · rcases (clusterPairSetoid_apply 0 j.succ 0 l.succ).mp hl with h | ⟨_, h⟩ | ⟨h, _⟩
      · exact absurd h (Fin.succ_ne_zero l).symm
      · have hlj : l = j := Fin.succ_injective _ h
        subst hlj
        simp [u]
      · exact absurd h (Fin.succ_ne_zero j).symm
    · rcases (clusterPairSetoid_apply 0 j.succ p.succ q.succ).mp hpq with h | ⟨h, _⟩ | ⟨_, h⟩
      · rw [Fin.succ_injective _ h]
      · exact absurd h (Fin.succ_ne_zero p)
      · exact absurd h (Fin.succ_ne_zero q)
  rw [internalProj_eq_of_mem_sub S (clusterPairSetoid 0 j.succ) hu_int hu_ext]

/-- Explicit coordinate formula for an electron–electron pair projection `π^{(i+1, j+1)}` in the
fixed-nuclei model. -/
theorem fixedNucleiStructure_internalProj_pairSetoid_succ_coord (hn : 1 ≤ n)
    {i j : Fin N} (hij : i ≠ j) (x : MassWeightedConfig N n m hm) (k : Fin N) :
    ((fixedNucleiStructure N n hn m hm).internalProj (clusterPairSetoid i.succ j.succ) x).coord k =
      if k = i then (m j / (m i + m j)) • (x.coord i - x.coord j)
      else if k = j then -(m i / (m i + m j)) • (x.coord i - x.coord j)
      else 0 := by
  let S := fixedNucleiStructure N n hn m hm
  let u : MassWeightedConfig N n m hm :=
    ⟨fun l ↦
      if l = i then (m j / (m i + m j)) • (x.coord i - x.coord j)
      else if l = j then -(m i / (m i + m j)) • (x.coord i - x.coord j)
      else 0⟩
  have hpos : m i + m j ≠ 0 := by linarith [hm i, hm j]
  have hu_int : u ∈ S.internalSubspace (clusterPairSetoid i.succ j.succ) := by
    classical
    rw [fixedNucleiStructure_internalSubspace, mem_fixedInternalSubspace_iff]
    intro c _
    by_cases hci : c = Quotient.mk (clusterPairSetoid i.succ j.succ) i.succ
    · subst hci
      have hfilt : Finset.univ.filter
          (fun l : Fin N ↦ Quotient.mk (clusterPairSetoid i.succ j.succ) l.succ =
            Quotient.mk (clusterPairSetoid i.succ j.succ) i.succ) = {i, j} := by
        ext l
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton]
        constructor
        · intro h
          have hrel := (clusterPairSetoid_apply i.succ j.succ l.succ i.succ).mp (Quotient.exact h)
          rcases hrel with h1 | ⟨h1, _⟩ | ⟨h1, _⟩
          · exact Or.inl (Fin.succ_injective _ h1)
          · exact Or.inl (Fin.succ_injective _ h1)
          · exact Or.inr (Fin.succ_injective _ h1)
        · rintro (hl | hl)
          · rw [hl]
          · rw [hl]
            exact Quotient.sound ((clusterPairSetoid_apply i.succ j.succ j.succ i.succ).mpr
              (Or.inr (Or.inr ⟨rfl, rfl⟩)))
      rw [hfilt, Finset.sum_pair hij]
      simp only [u, ↓reduceIte, hij.symm, neg_smul, smul_neg, smul_smul]
      have h1 : m i * (m j / (m i + m j)) = m j * (m i / (m i + m j)) := by field_simp
      rw [h1, add_neg_cancel]
    · apply Finset.sum_eq_zero
      intro l hl
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl
      have hli : l ≠ i := fun h ↦ hci (h ▸ hl.symm)
      have hlj : l ≠ j := by
        intro h
        rw [h] at hl
        have hji : Quotient.mk (clusterPairSetoid i.succ j.succ) j.succ =
            Quotient.mk (clusterPairSetoid i.succ j.succ) i.succ :=
          Quotient.sound ((clusterPairSetoid_apply i.succ j.succ j.succ i.succ).mpr
            (Or.inr (Or.inr ⟨rfl, rfl⟩)))
        exact hci (hl.symm.trans hji)
      simp [u, hli, hlj]
  have hu_ext : x - u ∈ S.externalSubspace (clusterPairSetoid i.succ j.succ) := by
    rw [fixedNucleiStructure_externalSubspace, mem_fixedExternalSubspace_iff]
    refine ⟨fun l hl ↦ ?_, fun p q hpq ↦ ?_⟩
    · rcases (clusterPairSetoid_apply i.succ j.succ 0 l.succ).mp hl with h | ⟨h, _⟩ | ⟨h, _⟩
      · exact absurd h (Fin.succ_ne_zero l).symm
      · exact absurd h (Fin.succ_ne_zero i).symm
      · exact absurd h (Fin.succ_ne_zero j).symm
    · have hdiff : (x - u).coord i = (x - u).coord j := by
        simp only [MassWeightedConfig.sub_coord, u, ↓reduceIte, hij.symm]
        have hsum : m j / (m i + m j) + m i / (m i + m j) = 1 := by field_simp; ring
        apply sub_eq_zero.mp
        calc
          (x.coord i - (m j / (m i + m j)) • (x.coord i - x.coord j)) -
              (x.coord j - (-(m i / (m i + m j))) • (x.coord i - x.coord j))
            = (1 - (m j / (m i + m j) + m i / (m i + m j))) • (x.coord i - x.coord j) := by
              module
          _ = 0 := by rw [hsum, sub_self, zero_smul]
      rcases (clusterPairSetoid_apply i.succ j.succ p.succ q.succ).mp hpq with
        h | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [Fin.succ_injective _ h]
      · rw [Fin.succ_injective _ h1, Fin.succ_injective _ h2]; exact hdiff
      · rw [Fin.succ_injective _ h1, Fin.succ_injective _ h2]; exact hdiff.symm
  rw [internalProj_eq_of_mem_sub S (clusterPairSetoid i.succ j.succ) hu_int hu_ext]

/-- Geometric properties for the fixed-nuclei model: for any 2-cluster decomposition `a` and
pair decomposition `b` not refining `a`, `range (π^b ∘ π^a)` is either `⊥` or `range (π^b)`,
and `π^b` restricts to a bijection from `X_a` onto `X^b`. -/
theorem fixedNucleiStructure_geom_props (hn : 1 ≤ n)
    {a b : Setoid (Fin (N + 1))}
    (ha : (fixedNucleiStructure N n hn m hm).clusterCount a = 2)
    (hb : (fixedNucleiStructure N n hn m hm).clusterCount b = N)
    (hba : ¬ b ≤ a) :
    let S := fixedNucleiStructure N n hn m hm
    (LinearMap.range ((S.internalProj b).comp (S.internalProj a)).toLinearMap = ⊥ ∨
        LinearMap.range ((S.internalProj b).comp (S.internalProj a)).toLinearMap =
          LinearMap.range (S.internalProj b).toLinearMap) ∧
      Set.BijOn (S.internalProj b) (S.externalSubspace a : Set _)
        (S.internalSubspace b : Set _) := by
  classical
  let S := fixedNucleiStructure N n hn m hm
  have hbcard : Nat.card (Quotient b) + 1 = Fintype.card (Fin (N + 1)) := by
    rw [← fixedNucleiStructure_clusterCount_eq_natCard m hm hn b, hb, Fintype.card_fin]
  obtain ⟨p, q, hpq, rfl⟩ := exists_pairSetoid_of_natCard_quotient_eq_sub_one hbcard
  have hnapq : ¬ a p q := fun h ↦ hba (clusterPairSetoid_le_iff.mpr h)
  have hqp_ne_qq : Quotient.mk a p ≠ Quotient.mk a q := fun h ↦ hnapq (Quotient.exact h)
  have ha_card : Fintype.card (Quotient a) = 2 := by
    have := fixedNucleiStructure_clusterCount_eq_natCard m hm hn a
    rw [Nat.card_eq_fintype_card] at this
    omega
  have ha_two : ∀ r : Fin (N + 1), Quotient.mk a r = Quotient.mk a p ∨
      Quotient.mk a r = Quotient.mk a q := by
    intro r
    have hmem : ({Quotient.mk a p, Quotient.mk a q} : Finset (Quotient a)) = Finset.univ := by
      apply Finset.eq_univ_of_card
      rw [Finset.card_pair hqp_ne_qq, ha_card]
    have hr : Quotient.mk a r ∈ ({Quotient.mk a p, Quotient.mk a q} : Finset (Quotient a)) := by
      rw [hmem]; exact Finset.mem_univ _
    simpa using hr
  suffices hmain : ∀ p' q' : Fin (N + 1), p' ≠ q' →
      Quotient.mk a p' = Quotient.mk a 0 → Quotient.mk a q' ≠ Quotient.mk a 0 →
      (LinearMap.range
          ((S.internalProj (clusterPairSetoid p' q')).comp (S.internalProj a)).toLinearMap = ⊥ ∨
        LinearMap.range
          ((S.internalProj (clusterPairSetoid p' q')).comp (S.internalProj a)).toLinearMap =
          LinearMap.range (S.internalProj (clusterPairSetoid p' q')).toLinearMap) ∧
      Set.BijOn (S.internalProj (clusterPairSetoid p' q'))
        (S.externalSubspace a : Set _) (S.internalSubspace (clusterPairSetoid p' q') : Set _) by
    rcases ha_two 0 with h0p | h0q
    · exact hmain p q hpq h0p.symm (fun h ↦ hqp_ne_qq (h0p.symm.trans h.symm))
    · rw [clusterPairSetoid_comm p q]
      exact hmain q p hpq.symm h0q.symm (fun h ↦ hqp_ne_qq (h.trans h0q))
  intro p' q' hpq' hp0 hq0
  have ha_cases : ∀ r : Fin (N + 1), Quotient.mk a r = Quotient.mk a 0 ∨
      Quotient.mk a r = Quotient.mk a q' := by
    intro r
    have hmem : ({Quotient.mk a 0, Quotient.mk a q'} : Finset (Quotient a)) = Finset.univ := by
      apply Finset.eq_univ_of_card
      rw [Finset.card_pair hq0.symm, ha_card]
    have hr : Quotient.mk a r ∈ ({Quotient.mk a 0, Quotient.mk a q'} : Finset (Quotient a)) := by
      rw [hmem]; exact Finset.mem_univ _
    simpa using hr
  have hq'_ne0 : q' ≠ 0 := fun h ↦ hq0 (h ▸ rfl)
  obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.mpr hq'_ne0
  have hba' : ¬ clusterPairSetoid p' j.succ ≤ a := by
    rw [clusterPairSetoid_le_iff]
    intro h
    exact hq0 ((Quotient.sound h).symm.trans hp0)
  have hinj :
      Set.InjOn (S.internalProj (clusterPairSetoid p' j.succ))
        (S.externalSubspace a : Set _) := by
    have h := (S.injective_internalProj_on_externalSubspace ha hba').2
    intro x hx y hy hxy
    exact congr_arg Subtype.val (h (a₁ := ⟨x, hx⟩) (a₂ := ⟨y, hy⟩) hxy)
  cases p' using Fin.cases with
  | zero =>
    -- Subcase A: `p' = 0` (nucleus-electron pair `(0, j.succ)`)
    constructor
    · by_cases hex : ∃ l : Fin N, l ≠ j ∧ Quotient.mk a l.succ = Quotient.mk a j.succ
      · right
        obtain ⟨l, hlj, hql⟩ := hex
        apply le_antisymm
        · rintro y ⟨x, rfl⟩
          exact ⟨S.internalProj a x, rfl⟩
        · rintro y ⟨x, rfl⟩
          set v := x.coord j
          let z : MassWeightedConfig N n m hm :=
            ⟨fun k ↦ if k = j then v else if k = l then -(m j / m l) • v else 0⟩
          have hz_int : z ∈ S.internalSubspace a := by
            rw [fixedNucleiStructure_internalSubspace, mem_fixedInternalSubspace_iff]
            intro c hc
            have hcj : c = Quotient.mk a j.succ := by
              induction c using Quotient.inductionOn with
              | h r =>
                rcases ha_cases r with hr0 | hrj
                · exact (hc hr0).elim
                · exact hrj
            subst hcj
            have hj_mem : j ∈ Finset.univ.filter
                (fun k : Fin N ↦ Quotient.mk a k.succ = Quotient.mk a j.succ) := by simp
            have hl_mem : l ∈ Finset.univ.filter
                (fun k : Fin N ↦ Quotient.mk a k.succ = Quotient.mk a j.succ) := by simp [hql]
            rw [Finset.sum_eq_add j l hlj.symm]
            · simp only [z, ↓reduceIte, hlj, neg_smul, smul_neg, smul_smul]
              rw [mul_div_cancel₀ _ (ne_of_gt (hm l)), add_neg_cancel]
            · intro k _ ⟨hkj, hkl⟩; simp [z, hkj, hkl]
            · exact fun h ↦ absurd hj_mem h
            · exact fun h ↦ absurd hl_mem h
          refine ⟨z, ?_⟩
          change S.internalProj (clusterPairSetoid 0 j.succ) (S.internalProj a z) =
            S.internalProj (clusterPairSetoid 0 j.succ) x
          rw [(S.internalProj_eq_self_iff a).mpr hz_int]
          apply MassWeightedConfig.ext
          funext k
          rw [fixedNucleiStructure_internalProj_pairSetoid_zero_coord m hm hn j z k,
            fixedNucleiStructure_internalProj_pairSetoid_zero_coord m hm hn j x k]
          simp [z, v]
      · left
        push Not at hex
        rw [Submodule.eq_bot_iff]
        rintro y ⟨x, rfl⟩
        change S.internalProj (clusterPairSetoid 0 j.succ) (S.internalProj a x) = 0
        set z := S.internalProj a x
        have hz_int : z ∈ S.internalSubspace a := S.internalProj_mem a x
        rw [fixedNucleiStructure_internalSubspace, mem_fixedInternalSubspace_iff] at hz_int
        have hsum := hz_int (Quotient.mk a j.succ) hq0
        have hfilt : Finset.univ.filter
            (fun k : Fin N ↦ Quotient.mk a k.succ = Quotient.mk a j.succ) = {j} := by
          ext k
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          exact ⟨fun hk ↦ by_contra fun hkj ↦ hex k hkj hk, fun h ↦ h ▸ rfl⟩
        rw [hfilt, Finset.sum_singleton] at hsum
        have hzj : z.coord j = 0 := (smul_eq_zero.mp hsum).resolve_left (ne_of_gt (hm j))
        apply MassWeightedConfig.ext
        funext k
        rw [fixedNucleiStructure_internalProj_pairSetoid_zero_coord m hm hn j z k, hzj]
        simp
    · refine ⟨fun x _ ↦ S.internalProj_mem _ x, hinj, ?_⟩
      intro u hu
      let y : MassWeightedConfig N n m hm :=
        ⟨fun k ↦ if Quotient.mk a k.succ = Quotient.mk a j.succ then u.coord j else 0⟩
      have hyExt : y ∈ S.externalSubspace a := by
        rw [fixedNucleiStructure_externalSubspace, mem_fixedExternalSubspace_iff]
        refine ⟨fun k hk ↦ ?_, fun r s hrs ↦ ?_⟩
        · have hne : Quotient.mk a k.succ ≠ Quotient.mk a j.succ := fun h ↦
            hq0 (h.symm.trans (Quotient.sound (a.symm' hk)))
          simp [y, hne]
        · simp [y, Quotient.sound hrs]
      refine ⟨y, hyExt, ?_⟩
      have hpu : S.internalProj (clusterPairSetoid 0 j.succ) u = u :=
        (S.internalProj_eq_self_iff _).mpr hu
      apply MassWeightedConfig.ext
      funext k
      rw [← hpu, fixedNucleiStructure_internalProj_pairSetoid_zero_coord m hm hn j y k,
        fixedNucleiStructure_internalProj_pairSetoid_zero_coord m hm hn j u k]
      simp [y]
  | succ i =>
    -- Subcase B: `p' = i.succ` (electron-electron pair `(i.succ, j.succ)`)
    have hij : i ≠ j := fun h ↦ hpq' (congr_arg Fin.succ h)
    constructor
    · right
      apply le_antisymm
      · rintro y ⟨x, rfl⟩
        exact ⟨S.internalProj a x, rfl⟩
      · rintro y ⟨x, rfl⟩
        set v := x.coord i - x.coord j
        let z : MassWeightedConfig N n m hm := ⟨fun k ↦ if k = i then v else 0⟩
        have hz_int : z ∈ S.internalSubspace a := by
          rw [fixedNucleiStructure_internalSubspace, mem_fixedInternalSubspace_iff]
          intro c hc
          apply Finset.sum_eq_zero
          intro k hk
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
          have hki : k ≠ i := fun h ↦ hc (hk.symm.trans (h ▸ hp0))
          simp [z, hki]
        refine ⟨z, ?_⟩
        change S.internalProj (clusterPairSetoid i.succ j.succ) (S.internalProj a z) =
          S.internalProj (clusterPairSetoid i.succ j.succ) x
        rw [(S.internalProj_eq_self_iff a).mpr hz_int]
        apply MassWeightedConfig.ext
        funext k
        rw [fixedNucleiStructure_internalProj_pairSetoid_succ_coord m hm hn hij z k,
          fixedNucleiStructure_internalProj_pairSetoid_succ_coord m hm hn hij x k]
        simp [z, hij.symm, v]
    · refine ⟨fun x _ ↦ S.internalProj_mem _ x, hinj, ?_⟩
      intro u hu
      set v := u.coord i - u.coord j
      let y : MassWeightedConfig N n m hm :=
        ⟨fun k ↦ if Quotient.mk a k.succ = Quotient.mk a j.succ then -v else 0⟩
      have hyExt : y ∈ S.externalSubspace a := by
        rw [fixedNucleiStructure_externalSubspace, mem_fixedExternalSubspace_iff]
        refine ⟨fun k hk ↦ ?_, fun r s hrs ↦ ?_⟩
        · have hne : Quotient.mk a k.succ ≠ Quotient.mk a j.succ := fun h ↦
            hq0 (h.symm.trans (Quotient.sound (a.symm' hk)))
          simp [y, hne]
        · simp [y, Quotient.sound hrs]
      refine ⟨y, hyExt, ?_⟩
      have hpu : S.internalProj (clusterPairSetoid i.succ j.succ) u = u :=
        (S.internalProj_eq_self_iff _).mpr hu
      apply MassWeightedConfig.ext
      funext k
      rw [← hpu, fixedNucleiStructure_internalProj_pairSetoid_succ_coord m hm hn hij y k,
        fixedNucleiStructure_internalProj_pairSetoid_succ_coord m hm hn hij u k]
      have hne_ij : Quotient.mk a i.succ ≠ Quotient.mk a j.succ := fun h ↦
        hq0 (h.symm.trans hp0)
      have hydiff : y.coord i - y.coord j = v := by
        simp [y, hne_ij]
      rw [hydiff]

end FixedNuclei

end PaperLib.NBodyCluster
