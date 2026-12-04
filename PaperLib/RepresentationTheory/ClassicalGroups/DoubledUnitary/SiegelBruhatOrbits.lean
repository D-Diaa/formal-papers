/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.LinearAlgebra.FiniteDimensional.SubspaceCount
public import PaperLib.RepresentationTheory.ClassicalGroups.DoubledUnitary.DiagonalLagrangian
public import Mathlib.GroupTheory.DoubleCoset
public import Mathlib.LinearAlgebra.Determinant

import PaperLib.RepresentationTheory.ClassicalGroups.DoubledUnitary.EpsilonWitt
import Mathlib.Tactic.FinCases

/-!
# Siegel Parabolic Bruhat Cells, Product Double Cosets, and Boundary Stabilizers

This module classifies both double-coset decompositions of the unitary group of the doubled
$\varepsilon$-Hermitian space $W_{\mathrm{doubled}} = W \oplus (-W)$ over an arbitrary field $E$
with involutive non-identity star automorphism `starRingEnd E ≠ RingHom.id E` (with
$\mathrm{char}(E) \neq 2$ for the anti-diagonal polarization).

## Main definitions

* `PaperLib.DoubledUnitary.bruhatIntersectionDim`,
  `PaperLib.DoubledUnitary.hypLagrOfSubmodule`, `PaperLib.DoubledUnitary.lagrOfSubspace`,
  `PaperLib.DoubledUnitary.siegelBruhatDoubleCosetEquiv`: intersection dimension, Bruhat
  representatives, and bijection $P_S \backslash U(W_{\mathrm{doubled}}) / P_S \simeq
  \mathrm{Fin}(\dim_E W + 1)$.
* `PaperLib.DoubledUnitary.leftFactorProjLagr`, `PaperLib.DoubledUnitary.rightFactorProjLagr`,
  `PaperLib.DoubledUnitary.wittIndex`, `PaperLib.DoubledUnitary.lagrOfIsotropicSubmodule`,
  `PaperLib.DoubledUnitary.siegelDoubledDoubleCosetEquiv`: factor intersections $K_1(L), K_2(L)$,
  Witt index $w(B)$, symmetric representatives, and bijection
  $P_S \backslash U(W_{\mathrm{doubled}}) / (U(W) \times U(W)) \simeq \mathrm{Fin}(w(B) + 1)$.
* `PaperLib.DoubledUnitary.specialUnitarySubgroup`,
  `PaperLib.DoubledUnitary.unipotentTransvectionHom`,
  `PaperLib.DoubledUnitary.unipotentTransvectionSubgroup`: special unitary subgroup and
  transvection root subgroup.

## Main results

* `PaperLib.DoubledUnitary.exists_lagrStabilizer_smul_eq_iff`: $\mathrm{Stab}(L_0)$-orbit
  classification on `LagrSubmodule B` in all characteristics.
* `PaperLib.DoubledUnitary.finrank_leftFactorProjLagr_eq_finrank_rightFactorProjLagr`,
  `PaperLib.DoubledUnitary.exists_doubledIsometryEmbed_smul_eq_iff`: $(U(W) \times U(W))$-orbit
  classification by $\dim_E K_1(L) = \dim_E K_2(L)$.
* `PaperLib.DoubledUnitary.exists_nontrivial_unipotent_stabilizer_of_boundary_lagr`,
  `PaperLib.DoubledUnitary.cuspidal_finset_sum_zero_on_boundary`: nontrivial unipotent root
  stabilizers and algebraic cuspidal vanishing on all boundary orbits ($1 \le \dim_E K_1(L)$).

## References

* S. Gelbart, I. Piatetski-Shapiro, S. Rallis, *Explicit Constructions of Automorphic
  $L$-Functions*, Lecture Notes in Math. 1254, Springer, 1987.
* S. S. Kudla, S. Rallis, *A regularized Siegel–Weil formula: the first term identity*,
  Ann. of Math. (2) 140 (1994), 1–80.
* W. T. Gan, Y. Qiu, S. Takeda, *The regularized Siegel–Weil formula (the second term identity)
  and the Rallis inner product formula*, Invent. Math. 198 (2014), 739–831.
* S. Yamana, *L-functions and theta correspondence for classical groups*, Invent. Math. 196
  (2014), 651–732.
-/

public section

namespace PaperLib

open PaperLib

namespace DoubledUnitary

section SubmoduleDimensionUtilities

private lemma exists_compl_within {E V : Type*} [Field E] [AddCommGroup V] [Module E V]
    (A B : Submodule E V) (hAB : A ≤ B) :
    ∃ C : Submodule E V, C ≤ B ∧ A ⊓ C = ⊥ ∧ A ⊔ C = B := by
  obtain ⟨C', hC'⟩ := Submodule.exists_isCompl (A.comap B.subtype)
  let C : Submodule E V := C'.map B.subtype
  refine ⟨C, Submodule.map_subtype_le B C', ?_, ?_⟩
  · rw [eq_bot_iff]; rintro v ⟨hvA, ⟨c, hcC', rfl⟩⟩
    have hbot : c ∈ (A.comap B.subtype) ⊓ C' := ⟨hvA, hcC'⟩
    rw [hC'.inf_eq_bot, Submodule.mem_bot] at hbot; simp [hbot]
  · refine le_antisymm (sup_le hAB (Submodule.map_subtype_le B C')) fun v hv ↦ ?_
    have htop : (⟨v, hv⟩ : B) ∈ (A.comap B.subtype) ⊔ C' := by rw [hC'.sup_eq_top]; trivial
    rcases Submodule.mem_sup.mp htop with ⟨a, ha, c, hc, hac⟩
    have hsum : (a : V) + c = v := congrArg Subtype.val hac
    rw [← hsum]; exact Submodule.add_mem_sup ha (Submodule.mem_map_of_mem hc)

private lemma isCompl_comap_of_compl_within {E V : Type*} [Field E] [AddCommGroup V] [Module E V]
    {A B C : Submodule E V} (hAB : A ≤ B) (hCB : C ≤ B) (hdisj : A ⊓ C = ⊥)
    (hsup : A ⊔ C = B) :
    IsCompl (A.comap B.subtype) (C.comap B.subtype) := by
  refine ⟨disjoint_iff.mpr ?_, codisjoint_iff.mpr ?_⟩
  · rw [eq_bot_iff]; rintro x ⟨hxA, hxC⟩
    have hmem : (x : V) ∈ A ⊓ C := ⟨hxA, hxC⟩
    rw [hdisj, Submodule.mem_bot] at hmem; exact Subtype.ext hmem
  · rw [eq_top_iff]; rintro x _
    have hx2 : (x : V) ∈ A ⊔ C := hsup.symm ▸ x.2
    rcases Submodule.mem_sup.mp hx2 with ⟨a, ha, c, hc, hac⟩
    rw [show x = ⟨a, hAB ha⟩ + ⟨c, hCB hc⟩ from Subtype.ext hac.symm]
    exact Submodule.add_mem_sup ha hc

private noncomputable def complWithinEquiv {E V : Type*} [Field E] [AddCommGroup V] [Module E V]
    {A B C : Submodule E V} (hAB : A ≤ B) (hCB : C ≤ B) (hdisj : A ⊓ C = ⊥)
    (hsup : A ⊔ C = B) : (A × C) ≃ₗ[E] B :=
  let e1 := Submodule.prodEquivOfIsCompl _ _ (isCompl_comap_of_compl_within hAB hCB hdisj hsup)
  let eA : A ≃ₗ[E] A.comap B.subtype :=
    { toFun := fun a ↦ ⟨⟨a.1, hAB a.2⟩, a.2⟩, invFun := fun a ↦ ⟨a.1.1, a.2⟩
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  let eC : C ≃ₗ[E] C.comap B.subtype :=
    { toFun := fun c ↦ ⟨⟨c.1, hCB c.2⟩, c.2⟩, invFun := fun c ↦ ⟨c.1.1, c.2⟩
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  (eA.prodCongr eC).trans e1

private lemma complWithinEquiv_apply {E V : Type*} [Field E] [AddCommGroup V] [Module E V]
    {A B C : Submodule E V} (hAB : A ≤ B) (hCB : C ≤ B) (hdisj : A ⊓ C = ⊥)
    (hsup : A ⊔ C = B) (p : A × C) :
    (complWithinEquiv hAB hCB hdisj hsup p : V) = (p.1 : V) + (p.2 : V) := rfl

private lemma finrank_add_eq_of_compl_within {E V : Type*} [Field E] [AddCommGroup V]
    [Module E V] [FiniteDimensional E V] {A B C : Submodule E V}
    (hdisj : A ⊓ C = ⊥) (hsup : A ⊔ C = B) :
    Module.finrank E A + Module.finrank E C = Module.finrank E B := by
  have h := Submodule.finrank_sup_add_finrank_inf_eq A C
  rw [hsup, hdisj, finrank_bot, add_zero] at h; exact h.symm

private lemma linearEquiv_det_eq_one_of_sub_id_sq_zero {E W : Type*} [Field E] [AddCommGroup W]
    [Module E W] [FiniteDimensional E W] (m : W ≃ₗ[E] W)
    (hsq : (m.toLinearMap - (1 : Module.End E W)) ^ 2 = 0) :
    (LinearEquiv.det m : E) = 1 := by
  let N : Module.End E W := m.toLinearMap - 1; let K : Submodule E W := LinearMap.ker N
  obtain ⟨C, hKC⟩ := Submodule.exists_isCompl K
  let bK := Module.finBasis E K; let bC := Module.finBasis E C
  let b := (bK.prod bC).map (Submodule.prodEquivOfIsCompl K C hKC)
  have hbK (i : Fin (Module.finrank E K)) : b (Sum.inl i) = (bK i : W) := by simp [b]
  have hmK (i : Fin (Module.finrank E K)) : m (b (Sum.inl i)) = b (Sum.inl i) := by
    rw [hbK]; change m.toLinearMap ↑(bK i) = ↑(bK i)
    exact sub_eq_zero.mp (LinearMap.mem_ker.mp (bK i).2)
  have hmC (j : Fin (Module.finrank E C)) : N (b (Sum.inr j)) ∈ K := by
    rw [LinearMap.mem_ker]; change (N ^ 2) (b (Sum.inr j)) = 0; rw [hsq]; rfl
  let M := LinearMap.toMatrix b b m.toLinearMap
  have hM_inl (x : Fin (Module.finrank E K) ⊕ Fin (Module.finrank E C))
      (i : Fin (Module.finrank E K)) : M x (Sum.inl i) = if x = Sum.inl i then 1 else 0 := by
    have hm1 : m.toLinearMap (b (Sum.inl i)) = (1 : E) • b (Sum.inl i) := by
      rw [one_smul]; exact hmK i
    dsimp only [M]
    rw [LinearMap.toMatrix_apply, hm1, map_smul, b.repr_self, Finsupp.smul_single, smul_eq_mul,
      mul_one, Finsupp.single_apply]
    by_cases hxi : x = Sum.inl i <;> simp [hxi, eq_comm]
  have hM_inr (j' j : Fin (Module.finrank E C)) :
      M (Sum.inr j') (Sum.inr j) = if j' = j then 1 else 0 := by
    have hsplit : m.toLinearMap (b (Sum.inr j)) = N (b (Sum.inr j)) + b (Sum.inr j) := by simp [N]
    dsimp only [M]
    rw [LinearMap.toMatrix_apply, hsplit, map_add, Finsupp.coe_add, Pi.add_apply]
    have hNK : (b.repr (N (b (Sum.inr j)))) (Sum.inr j') = 0 := by
      let y : K := ⟨N (b (Sum.inr j)), hmC j⟩
      have hy : N (b (Sum.inr j)) = ∑ k, bK.repr y k • b (Sum.inl k) :=
        (congrArg Subtype.val (bK.sum_repr y).symm).trans (by
          rw [Submodule.coe_sum]; exact Finset.sum_congr rfl fun k _ ↦ by rw [hbK]; rfl)
      rw [hy]; simp [b.repr_self]
    rw [hNK, zero_add, b.repr_self, Finsupp.single_apply]
    by_cases hj : j' = j <;> simp [hj, eq_comm]
  have hblocks : M = Matrix.fromBlocks (1 : Matrix (Fin (Module.finrank E K)) _ E)
      (Matrix.of fun k j ↦ M (Sum.inl k) (Sum.inr j)) 0 1 := by
    ext x y; rcases x with k | j' <;> rcases y with i | j
    · rw [hM_inl, Matrix.fromBlocks_apply₁₁, Matrix.one_apply]; simp
    · simp
    · rw [hM_inl, Matrix.fromBlocks_apply₂₁]; simp
    · rw [hM_inr, Matrix.fromBlocks_apply₂₂, Matrix.one_apply]
  rw [LinearEquiv.coe_det, ← LinearMap.det_toMatrix b m.toLinearMap]
  change M.det = 1
  rw [hblocks, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, Matrix.det_one, mul_one]

end SubmoduleDimensionUtilities

/-! ### 1. Siegel Bruhat Cells (`P_S \ U(W_doubled) / P_S`) -/

section SiegelBruhatCells

variable {E V : Type*}

/-- The Bruhat intersection dimension `dim_E(L ∩ L₀)` between two Lagrangians `L₀, L`. -/
@[expose]
noncomputable def bruhatIntersectionDim [Field E] [AddCommGroup V] [Module E V]
    {σ : E →+* E} {B : V →ₛₗ[σ] V →ₗ[E] E} (L₀ L : LagrSubmodule B) : ℕ :=
  Module.finrank E ↥(L.toSubmodule ⊓ L₀.toSubmodule)

theorem bruhatIntersectionDim_def [Field E] [AddCommGroup V] [Module E V]
    {σ : E →+* E} {B : V →ₛₗ[σ] V →ₗ[E] E} (L₀ L : LagrSubmodule B) :
    bruhatIntersectionDim L₀ L = Module.finrank E ↥(L.toSubmodule ⊓ L₀.toSubmodule) := rfl

theorem bruhatIntersectionDim_le [Field E] [AddCommGroup V] [Module E V]
    [FiniteDimensional E V] {σ : E →+* E} {B : V →ₛₗ[σ] V →ₗ[E] E}
    (L₀ L : LagrSubmodule B) :
    bruhatIntersectionDim L₀ L ≤ Module.finrank E L₀.toSubmodule :=
  Submodule.finrank_mono inf_le_right

@[simp]
theorem bruhatIntersectionDim_self [Field E] [AddCommGroup V] [Module E V]
    {σ : E →+* E} {B : V →ₛₗ[σ] V →ₗ[E] E} (L₀ : LagrSubmodule B) :
    bruhatIntersectionDim L₀ L₀ = Module.finrank E L₀.toSubmodule := by
  rw [bruhatIntersectionDim_def, inf_idem]

/-- `bruhatIntersectionDim L₀` is invariant under `lagrStabilizer L₀`. -/
theorem bruhatIntersectionDim_smul_left [Field E] [StarRing E] [AddCommGroup V] [Module E V]
    {B : V →ₗ⋆[E] V →ₗ[E] E} {L₀ : LagrSubmodule B}
    {p : B.unitaryIsometrySubgroup} (hp : p ∈ lagrStabilizer L₀) (L : LagrSubmodule B) :
    bruhatIntersectionDim L₀ (p • L) = bruhatIntersectionDim L₀ L := by
  have hpL : (p • L₀).toSubmodule = L₀.toSubmodule := congrArg LagrSubmodule.toSubmodule hp
  have hinf : (p • L).toSubmodule ⊓ L₀.toSubmodule =
      (L.toSubmodule ⊓ L₀.toSubmodule).map (p : V ≃ₗ[E] V).toLinearMap := by
    conv_lhs => rhs; rw [← hpL]
    simp only [LagrSubmodule.toSubmodule_smul]
    exact (Submodule.map_inf (p : V ≃ₗ[E] V).toLinearMap (p : V ≃ₗ[E] V).injective).symm
  rw [bruhatIntersectionDim_def, bruhatIntersectionDim_def, hinf]
  exact ((L.toSubmodule ⊓ L₀.toSubmodule).equivMapOfInjective
    (p : V ≃ₗ[E] V).toLinearMap (p : V ≃ₗ[E] V).injective).symm.finrank_eq

/-- **Bruhat cell orbit equivalence**: in any finite-dimensional nondegenerate `ε`-Hermitian
space `(V, B)` over `(E, starRingEnd E)` (`starRingEnd E ≠ id`, `star ε * ε = 1`), two
Lagrangians `L₁, L₂` lie in the same `lagrStabilizer L₀`-orbit iff
`bruhatIntersectionDim L₀ L₁ = bruhatIntersectionDim L₀ L₂`. -/
theorem exists_lagrStabilizer_smul_eq_iff [Field E] [StarRing E] [AddCommGroup V] [Module E V]
    [FiniteDimensional E V] (hσne : starRingEnd E ≠ RingHom.id E)
    {B : V →ₗ⋆[E] V →ₗ[E] E} {ε : E} (hB : ∀ x y : V, star (B x y) = ε * B y x)
    (hε : star ε * ε = 1) (hnd : B.Nondegenerate) (L₀ L₁ L₂ : LagrSubmodule B) :
    (∃ p ∈ lagrStabilizer L₀, p • L₁ = L₂) ↔
      bruhatIntersectionDim L₀ L₁ = bruhatIntersectionDim L₀ L₂ := by
  constructor
  · rintro ⟨p, hp, rfl⟩; exact (bruhatIntersectionDim_smul_left hp L₁).symm
  · intro hdim
    let I₁ : Submodule E V := L₁.toSubmodule ⊓ L₀.toSubmodule
    let I₂ : Submodule E V := L₂.toSubmodule ⊓ L₀.toSubmodule
    have hdimL₀ : Module.finrank E L₀.toSubmodule = Module.finrank E L₁.toSubmodule := by
      have h0 := L₀.two_mul_finrank_eq hnd; have h1 := L₁.two_mul_finrank_eq hnd; omega
    have hdimL : Module.finrank E L₁.toSubmodule = Module.finrank E L₂.toSubmodule := by
      have h1 := L₁.two_mul_finrank_eq hnd; have h2 := L₂.two_mul_finrank_eq hnd; omega
    obtain ⟨C₁, hC₁L, hC₁disj, hC₁sup⟩ := exists_compl_within I₁ L₁.toSubmodule inf_le_left
    obtain ⟨C₂, hC₂L, hC₂disj, hC₂sup⟩ := exists_compl_within I₂ L₂.toSubmodule inf_le_left
    obtain ⟨C₀₁, hC₀₁L, hC₀₁disj, hC₀₁sup⟩ := exists_compl_within I₁ L₀.toSubmodule inf_le_right
    obtain ⟨C₀₂, hC₀₂L, hC₀₂disj, hC₀₂sup⟩ := exists_compl_within I₂ L₀.toSubmodule inf_le_right
    have hdimC₁ : Module.finrank E C₁ = Module.finrank E C₀₁ := by
      have s1 := finrank_add_eq_of_compl_within hC₁disj hC₁sup
      have s2 := finrank_add_eq_of_compl_within hC₀₁disj hC₀₁sup; omega
    have hdimC₂ : Module.finrank E C₂ = Module.finrank E C₀₂ := by
      have s1 := finrank_add_eq_of_compl_within hC₂disj hC₂sup
      have s2 := finrank_add_eq_of_compl_within hC₀₂disj hC₀₂sup; omega
    have hdimC₀ : Module.finrank E C₀₁ = Module.finrank E C₀₂ := by
      have s1 := finrank_add_eq_of_compl_within hC₀₁disj hC₀₁sup
      have s2 := finrank_add_eq_of_compl_within hC₀₂disj hC₀₂sup
      have hI : Module.finrank E I₁ = Module.finrank E I₂ := hdim; omega
    let fI : I₁ ≃ₗ[E] I₂ := LinearEquiv.ofFinrankEq _ _ hdim
    let fC₀ : C₀₁ ≃ₗ[E] C₀₂ := LinearEquiv.ofFinrankEq _ _ hdimC₀
    let k : ℕ := Module.finrank E C₀₁
    let b₁ : Module.Basis (Fin k) E C₀₁ := Module.finBasis E C₀₁
    let b₂ : Module.Basis (Fin k) E C₀₂ := b₁.map fC₀
    let ev (C₀ C : Submodule E V) (b : Module.Basis (Fin k) E C₀) : C →ₗ[E] (Fin k → E) :=
      { toFun := fun c j ↦ B (b j : V) (c : V)
        map_add' := fun x y ↦ by funext j; exact map_add (B (b j : V)) (x : V) (y : V)
        map_smul' := fun r x ↦ by funext j; exact map_smul (B (b j : V)) r (x : V) }
    have hev_inj (L : LagrSubmodule B) (I C₀ C : Submodule E V)
        (hIL : I = L.toSubmodule ⊓ L₀.toSubmodule) (hCL : C ≤ L.toSubmodule)
        (hIC : I ⊓ C = ⊥) (hI₀ : I ⊔ C₀ = L₀.toSubmodule) (b : Module.Basis (Fin k) E C₀) :
        Function.Injective (ev C₀ C b) := by
      rw [injective_iff_map_eq_zero]; intro c hc
      have horth : (c : V) ∈ L₀.toSubmodule.orthogonalBilin B := by
        rw [Submodule.mem_orthogonalBilin]; intro l hl
        rcases Submodule.mem_sup.mp (hI₀.symm ▸ hl) with ⟨x, hxI, y, hyC₀, rfl⟩
        have hBx : B x (c : V) = 0 :=
          Submodule.mem_orthogonalBilin.mp (L.isIsotropic (hCL c.2)) x (hIL ▸ hxI).1
        have hy' : (y : V) = ∑ j : Fin k, b.repr ⟨y, hyC₀⟩ j • (b j : V) :=
          (congrArg Subtype.val (b.sum_repr ⟨y, hyC₀⟩).symm).trans (by rw [Submodule.coe_sum]; rfl)
        have hBy : B y (c : V) = 0 := by
          rw [hy', map_sum, LinearMap.sum_apply]
          refine Finset.sum_eq_zero fun j _ ↦ ?_
          have hj : B (b j : V) (c : V) = 0 := congrFun hc j
          rw [LinearMap.map_smulₛₗ, LinearMap.smul_apply, smul_eq_mul, hj, mul_zero]
        rw [map_add, LinearMap.add_apply, hBx, hBy, add_zero]
      rw [L₀.orthogonalBilin_eq] at horth
      have hbot : (c : V) ∈ I ⊓ C := ⟨hIL.symm ▸ ⟨hCL c.2, horth⟩, c.2⟩
      rw [hIC, Submodule.mem_bot] at hbot; exact Subtype.ext hbot
    let ev₁ : C₁ ≃ₗ[E] (Fin k → E) := (ev C₀₁ C₁ b₁).linearEquivOfInjective
      (hev_inj L₁ I₁ C₀₁ C₁ rfl hC₁L hC₁disj hC₀₁sup b₁) (by rw [hdimC₁, Module.finrank_fin_fun])
    let ev₂ : C₂ ≃ₗ[E] (Fin k → E) := (ev C₀₂ C₂ b₂).linearEquivOfInjective
      (hev_inj L₂ I₂ C₀₂ C₂ rfl hC₂L hC₂disj hC₀₂sup b₂)
      (by rw [hdimC₂, ← hdimC₀, Module.finrank_fin_fun])
    let fC : C₁ ≃ₗ[E] C₂ := ev₁.trans ev₂.symm
    have hpair_C (x₀ : C₀₁) (c₁ : C₁) : B (fC₀ x₀ : V) (fC c₁ : V) = B (x₀ : V) (c₁ : V) := by
      have hbasis (j : Fin k) : B (fC₀ (b₁ j) : V) (fC c₁ : V) = B (b₁ j : V) (c₁ : V) :=
        congrFun (ev₂.apply_symm_apply (ev₁ c₁)) j
      have hx₀ : (x₀ : V) = ∑ j : Fin k, b₁.repr x₀ j • (b₁ j : V) :=
        (congrArg Subtype.val (b₁.sum_repr x₀).symm).trans (by rw [Submodule.coe_sum]; rfl)
      have hfx₀ : (fC₀ x₀ : V) = ∑ j : Fin k, b₁.repr x₀ j • (fC₀ (b₁ j) : V) := by
        have hsum : fC₀ x₀ = ∑ j : Fin k, b₁.repr x₀ j • fC₀ (b₁ j) :=
          (congrArg fC₀ (b₁.sum_repr x₀).symm).trans (by rw [map_sum]; simp)
        exact (congrArg Subtype.val hsum).trans (by rw [Submodule.coe_sum]; rfl)
      rw [hfx₀, hx₀, map_sum, LinearMap.sum_apply, map_sum, LinearMap.sum_apply]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [LinearMap.map_smulₛₗ, LinearMap.smul_apply, smul_eq_mul, hbasis j]
    let eL₀₁ := complWithinEquiv (inf_le_right : I₁ ≤ L₀.toSubmodule) hC₀₁L hC₀₁disj hC₀₁sup
    let eL₀₂ := complWithinEquiv (inf_le_right : I₂ ≤ L₀.toSubmodule) hC₀₂L hC₀₂disj hC₀₂sup
    let fL₀ : L₀.toSubmodule ≃ₗ[E] L₀.toSubmodule := eL₀₁.symm.trans ((fI.prodCongr fC₀).trans eL₀₂)
    have hdisj₁ : L₀.toSubmodule ⊓ C₁ = ⊥ := by
      rw [eq_bot_iff]; rintro x ⟨hx₀, hx₁⟩
      have hmem : x ∈ I₁ ⊓ C₁ := ⟨⟨hC₁L hx₁, hx₀⟩, hx₁⟩; rwa [hC₁disj, Submodule.mem_bot] at hmem
    have hdisj₂ : L₀.toSubmodule ⊓ C₂ = ⊥ := by
      rw [eq_bot_iff]; rintro x ⟨hx₀, hx₂⟩
      have hmem : x ∈ I₂ ⊓ C₂ := ⟨⟨hC₂L hx₂, hx₀⟩, hx₂⟩; rwa [hC₂disj, Submodule.mem_bot] at hmem
    let eLC₁ := complWithinEquiv (le_sup_left : L₀.toSubmodule ≤ L₀.toSubmodule ⊔ C₁)
      (le_sup_right : C₁ ≤ L₀.toSubmodule ⊔ C₁) hdisj₁ rfl
    let eLC₂ := complWithinEquiv (le_sup_left : L₀.toSubmodule ≤ L₀.toSubmodule ⊔ C₂)
      (le_sup_right : C₂ ≤ L₀.toSubmodule ⊔ C₂) hdisj₂ rfl
    let Φ₀ : ↥(L₀.toSubmodule ⊔ C₁) ≃ₗ[E] ↥(L₀.toSubmodule ⊔ C₂) :=
      eLC₁.symm.trans ((fL₀.prodCongr fC).trans eLC₂)
    let f : ↥(L₀.toSubmodule ⊔ C₁) →ₗ[E] V := (L₀.toSubmodule ⊔ C₂).subtype.comp Φ₀.toLinearMap
    have hf_inj : Function.Injective f := (L₀.toSubmodule ⊔ C₂).injective_subtype.comp Φ₀.injective
    have hfL₀ (l₀ : L₀.toSubmodule) :
        f ⟨l₀.1, Submodule.mem_sup_left l₀.2⟩ = (fL₀ l₀ : V) := by
      have h1 : eLC₁.symm ⟨l₀.1, Submodule.mem_sup_left l₀.2⟩ = (l₀, 0) :=
        eLC₁.symm_apply_eq.mpr (Subtype.ext (by rw [complWithinEquiv_apply]; simp))
      change (eLC₂ (fL₀ (eLC₁.symm ⟨l₀.1, Submodule.mem_sup_left l₀.2⟩).1,
        fC (eLC₁.symm ⟨l₀.1, Submodule.mem_sup_left l₀.2⟩).2) : V) = (fL₀ l₀ : V)
      rw [h1, complWithinEquiv_apply, map_zero, Submodule.coe_zero, add_zero]
    have hfC₁ (c₁ : C₁) : f ⟨c₁.1, Submodule.mem_sup_right c₁.2⟩ = (fC c₁ : V) := by
      have h1 : eLC₁.symm ⟨c₁.1, Submodule.mem_sup_right c₁.2⟩ = (0, c₁) :=
        eLC₁.symm_apply_eq.mpr (Subtype.ext (by rw [complWithinEquiv_apply]; simp))
      change (eLC₂ (fL₀ (eLC₁.symm ⟨c₁.1, Submodule.mem_sup_right c₁.2⟩).1,
        fC (eLC₁.symm ⟨c₁.1, Submodule.mem_sup_right c₁.2⟩).2) : V) = (fC c₁ : V)
      rw [h1, complWithinEquiv_apply, map_zero, Submodule.coe_zero, zero_add]
    have hf_cross (l₀ : L₀.toSubmodule) (c₁ : C₁) : B (fL₀ l₀ : V) (fC c₁ : V) = B l₀ c₁ := by
      rcases Submodule.mem_sup.mp (show (l₀ : V) ∈ I₁ ⊔ C₀₁ from hC₀₁sup.symm ▸ l₀.2) with
        ⟨i₁, hi₁, x₀, hx₀, hx_eq⟩
      have hl₀_eq : l₀ = eL₀₁ (⟨i₁, hi₁⟩, ⟨x₀, hx₀⟩) := Subtype.ext hx_eq.symm
      have hfL₀_eq : (fL₀ l₀ : V) = (fI ⟨i₁, hi₁⟩ : V) + (fC₀ ⟨x₀, hx₀⟩ : V) := by
        have h : fL₀ (eL₀₁ (⟨i₁, hi₁⟩, ⟨x₀, hx₀⟩)) = eL₀₂ (fI ⟨i₁, hi₁⟩, fC₀ ⟨x₀, hx₀⟩) := by
          simp [fL₀]
        rw [hl₀_eq, h, complWithinEquiv_apply]
      rw [hfL₀_eq, ← hx_eq, map_add, LinearMap.add_apply, map_add, LinearMap.add_apply]
      have hI₁C : B i₁ c₁ = 0 := Submodule.mem_orthogonalBilin.mp (L₁.isIsotropic (hC₁L c₁.2)) i₁
        ((inf_le_left : I₁ ≤ L₁.toSubmodule) hi₁)
      have hI₂C : B (fI ⟨i₁, hi₁⟩ : V) (fC c₁ : V) = 0 :=
        Submodule.mem_orthogonalBilin.mp (L₂.isIsotropic (hC₂L (fC c₁).2)) _
          ((inf_le_left : I₂ ≤ L₂.toSubmodule) (fI ⟨i₁, hi₁⟩).2)
      rw [hI₁C, hI₂C, zero_add, zero_add, hpair_C ⟨x₀, hx₀⟩ c₁]
    have hfB : ∀ x y : ↥(L₀.toSubmodule ⊔ C₁), B (f x) (f y) = B x y := fun x y ↦ by
      rcases Submodule.mem_sup.mp x.2 with ⟨lx, hlx, cx, hcx, hxeq⟩
      rcases Submodule.mem_sup.mp y.2 with ⟨ly, hly, cy, hcy, hyeq⟩
      have hx_sub : x = ⟨lx, Submodule.mem_sup_left hlx⟩ + ⟨cx, Submodule.mem_sup_right hcx⟩ :=
        Subtype.ext hxeq.symm
      have hy_sub : y = ⟨ly, Submodule.mem_sup_left hly⟩ + ⟨cy, Submodule.mem_sup_right hcy⟩ :=
        Subtype.ext hyeq.symm
      rw [hx_sub, hy_sub, f.map_add, f.map_add, hfL₀ ⟨lx, hlx⟩, hfC₁ ⟨cx, hcx⟩, hfL₀ ⟨ly, hly⟩,
        hfC₁ ⟨cy, hcy⟩]
      change B ((fL₀ ⟨lx, hlx⟩ : V) + (fC ⟨cx, hcx⟩ : V))
          ((fL₀ ⟨ly, hly⟩ : V) + (fC ⟨cy, hcy⟩ : V)) =
        B ((lx : V) + cx) ((ly : V) + cy)
      simp only [map_add, LinearMap.add_apply]
      have hll : B (fL₀ ⟨lx, hlx⟩ : V) (fL₀ ⟨ly, hly⟩ : V) = B lx ly :=
        (Submodule.mem_orthogonalBilin.mp (L₀.isIsotropic (fL₀ ⟨ly, hly⟩).2) _
          (fL₀ ⟨lx, hlx⟩).2).trans
          (Submodule.mem_orthogonalBilin.mp (L₀.isIsotropic hly) lx hlx).symm
      have hcc : B (fC ⟨cx, hcx⟩ : V) (fC ⟨cy, hcy⟩ : V) = B cx cy :=
        (Submodule.mem_orthogonalBilin.mp (L₂.isIsotropic (hC₂L (fC ⟨cy, hcy⟩).2)) _
          (hC₂L (fC ⟨cx, hcx⟩).2)).trans
          (Submodule.mem_orthogonalBilin.mp (L₁.isIsotropic (hC₁L hcy)) cx (hC₁L hcx)).symm
      have hcl : B (fC ⟨cx, hcx⟩ : V) (fL₀ ⟨ly, hly⟩ : V) = B cx ly := by
        rw [apply_eq_star_mul_of_epsilonHermitian hB hε (fC ⟨cx, hcx⟩ : V) (fL₀ ⟨ly, hly⟩ : V),
          apply_eq_star_mul_of_epsilonHermitian hB hε cx ly, hf_cross ⟨ly, hly⟩ ⟨cx, hcx⟩]
      rw [hll, hcc, hf_cross ⟨lx, hlx⟩ ⟨cy, hcy⟩, hcl]
    obtain ⟨p, hp_mem, hp⟩ := exists_unitaryIsometrySubgroup_extend_of_epsilonHermitian
      hσne hB hε hnd f hf_inj hfB
    refine ⟨⟨p, hp_mem⟩, ?_, ?_⟩
    · rw [mem_lagrStabilizer_iff]; apply LagrSubmodule.ext
      refine Submodule.eq_of_le_of_finrank_eq ?_ (by
        simp [LagrSubmodule.toSubmodule_smul, LinearEquiv.finrank_map_eq])
      rintro w ⟨x, hx, rfl⟩
      have hx' : p x = f ⟨x, Submodule.mem_sup_left hx⟩ := hp ⟨x, Submodule.mem_sup_left hx⟩
      change p x ∈ L₀.toSubmodule; rw [hx', hfL₀ ⟨x, hx⟩]; exact (fL₀ ⟨x, hx⟩).2
    · apply LagrSubmodule.ext
      refine Submodule.eq_of_le_of_finrank_eq ?_ (by
        simpa [LagrSubmodule.toSubmodule_smul, LinearEquiv.finrank_map_eq] using hdimL)
      rintro w ⟨x, hx, rfl⟩
      rcases Submodule.mem_sup.mp (show x ∈ I₁ ⊔ C₁ from hC₁sup.symm ▸ hx) with
        ⟨i₁, hi₁, c₁, hc₁, rfl⟩
      have hi1_mem : i₁ ∈ L₀.toSubmodule := (inf_le_right : I₁ ≤ L₀.toSubmodule) hi₁
      have hpi : p i₁ = (fL₀ ⟨i₁, hi1_mem⟩ : V) :=
        (hp ⟨i₁, Submodule.mem_sup_left hi1_mem⟩).trans (hfL₀ ⟨i₁, hi1_mem⟩)
      have hfi : (fL₀ ⟨i₁, hi1_mem⟩ : V) = (fI ⟨i₁, hi₁⟩ : V) := by
        have heq : (⟨i₁, hi1_mem⟩ : L₀.toSubmodule) = eL₀₁ (⟨i₁, hi₁⟩, 0) := by
          apply Subtype.ext; rw [complWithinEquiv_apply]; simp
        have h : fL₀ (eL₀₁ (⟨i₁, hi₁⟩, 0)) = eL₀₂ (fI ⟨i₁, hi₁⟩, fC₀ 0) := by simp [fL₀]
        rw [heq, h, complWithinEquiv_apply, map_zero, Submodule.coe_zero, add_zero]
      have hpc : p c₁ = (fC ⟨c₁, hc₁⟩ : V) :=
        (hp ⟨c₁, Submodule.mem_sup_right hc₁⟩).trans (hfC₁ ⟨c₁, hc₁⟩)
      change p (i₁ + c₁) ∈ L₂.toSubmodule; rw [map_add, hpi, hfi, hpc]
      exact L₂.toSubmodule.add_mem ((inf_le_left : I₂ ≤ L₂.toSubmodule) (fI ⟨i₁, hi₁⟩).2)
        (hC₂L (fC ⟨c₁, hc₁⟩).2)

section BruhatDoubleCoset

variable {W : Type*} [Field E] [StarRing E] [AddCommGroup W] [Module E W]
  [FiniteDimensional E W] (B : W →ₗ⋆[E] W →ₗ[E] E)

/-- Hyperbolic-model Lagrangian `U^\perp × U` inside `(W × W, doubledHyperbolicForm B)` attached
to a submodule `U ≤ W`. -/
@[expose]
def hypLagrOfSubmodule {ε : E} (hB : ∀ x y : W, star (B x y) = ε * B y x)
    (hε : star ε * ε = 1) (hnd : B.Nondegenerate) (U : Submodule E W) :
    LagrSubmodule (doubledHyperbolicForm B) where
  toSubmodule := (U.orthogonalBilin B).prod U
  isLagrangian' := by
    rw [isSesqLagrangian_iff_isotropic_and_two_mul_finrank
      (nondegenerate_doubledHyperbolicForm hnd)]
    refine ⟨?_, ?_⟩
    · rw [Submodule.isIsotropic_iff]; rintro ⟨x₁, u₁⟩ ⟨hx₁, hu₁⟩ ⟨x₂, u₂⟩ ⟨hx₂, hu₂⟩
      change doubledHyperbolicForm B (x₂, u₂) (x₁, u₁) = 0
      rw [doubledHyperbolicForm_apply]
      have h1 : B x₂ u₁ = 0 :=
        isRefl_of_epsilonHermitian hB hε u₁ x₂ (Submodule.mem_orthogonalBilin.mp hx₂ u₁ hu₁)
      have h2 : B u₂ x₁ = 0 := Submodule.mem_orthogonalBilin.mp hx₁ u₂ hu₂
      rw [h1, h2, add_zero]
    · let eProd : ↥((U.orthogonalBilin B).prod U) ≃ₗ[E] (↥(U.orthogonalBilin B) × ↥U) :=
        { toFun := fun p ↦ (⟨p.1.1, p.2.1⟩, ⟨p.1.2, p.2.2⟩)
          invFun := fun p ↦ ⟨(p.1.1, p.2.1), ⟨p.1.2, p.2.2⟩⟩
          map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl
          left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
      rw [eProd.finrank_eq, Module.finrank_prod, Module.finrank_prod]
      have hdim := Submodule.finrank_add_finrank_orthogonalBilin_star hnd U; omega

@[simp, grind =]
theorem toSubmodule_hypLagrOfSubmodule {ε : E}
    (hB : ∀ x y : W, star (B x y) = ε * B y x) (hε : star ε * ε = 1) (hnd : B.Nondegenerate)
    (U : Submodule E W) :
    (hypLagrOfSubmodule B hB hε hnd U).toSubmodule = (U.orthogonalBilin B).prod U := rfl

/-- Standard doubled-space Lagrangian attached to a subspace `U ≤ W`, obtained by transporting
`hypLagrOfSubmodule` across `doubledPolarizationEquiv E W`. -/
@[expose]
def lagrOfSubspace [Invertible (2 : E)] {ε : E}
    (hB : ∀ x y : W, star (B x y) = ε * B y x) (hε : star ε * ε = 1) (hnd : B.Nondegenerate)
    (U : Submodule E W) : LagrSubmodule (doubledForm B) :=
  (hypLagrOfSubmodule B hB hε hnd U).map (doubledPolarizationEquiv E W)
    (doubledForm_doubledPolarizationEquiv B)

@[simp, grind =]
theorem toSubmodule_lagrOfSubspace [Invertible (2 : E)] {ε : E}
    (hB : ∀ x y : W, star (B x y) = ε * B y x) (hε : star ε * ε = 1) (hnd : B.Nondegenerate)
    (U : Submodule E W) :
    (lagrOfSubspace B hB hε hnd U).toSubmodule =
      ((U.orthogonalBilin B).prod U).map
        (doubledPolarizationEquiv E W).toLinearMap := rfl

@[simp]
theorem bruhatIntersectionDim_lagrOfSubspace [Invertible (2 : E)]
    {ε : E} (hB : ∀ x y : W, star (B x y) = ε * B y x) (hε : star ε * ε = 1)
    (hnd : B.Nondegenerate) (U : Submodule E W) :
    bruhatIntersectionDim (antiDiagLagr B hnd.2) (lagrOfSubspace B hB hε hnd U) =
      Module.finrank E U := by
  let φ := doubledPolarizationEquiv E W
  let L₁ : Submodule E (W × W) := (U.orthogonalBilin B).prod U
  let L₀ : Submodule E (W × W) := rightFactorSubmodule E W
  have hmap : L₁.map φ.toLinearMap ⊓ (antiDiagLagr B hnd.2).toSubmodule =
      (L₁ ⊓ L₀).map φ.toLinearMap := by
    rw [toSubmodule_antiDiagLagr, ← map_rightFactor_doubledPolarizationEquiv E W]
    exact (Submodule.map_inf φ.toLinearMap φ.injective).symm
  have hinf : L₁ ⊓ L₀ = LinearMap.range ((LinearMap.inr E W W).comp U.subtype) := by
    ext ⟨x, y⟩
    simp only [L₁, L₀, Submodule.mem_inf, Submodule.mem_prod, mem_rightFactorSubmodule_iff,
      LinearMap.mem_range, LinearMap.coe_comp, Function.comp_apply, LinearMap.coe_inr,
      Submodule.coe_subtype]
    constructor
    · rintro ⟨⟨_, hyU⟩, rfl⟩; exact ⟨⟨y, hyU⟩, rfl⟩
    · rintro ⟨⟨u, hu⟩, huEq⟩
      have hx : x = 0 := (congrArg Prod.fst huEq).symm
      have hy : y = u := (congrArg Prod.snd huEq).symm
      exact ⟨⟨hx ▸ Submodule.zero_mem _, hy ▸ hu⟩, hx⟩
  have hfin_inf : Module.finrank E ↥(L₁ ⊓ L₀) = Module.finrank E U := by
    rw [hinf]
    let ι : U →ₗ[E] W × W := (LinearMap.inr E W W).comp U.subtype
    have hinj : Function.Injective ι := LinearMap.inr_injective.comp U.injective_subtype
    rw [LinearMap.range_eq_map ι]
    exact ((⊤ : Submodule E U).equivMapOfInjective ι hinj).symm.finrank_eq.trans (finrank_top E U)
  rw [bruhatIntersectionDim_def, toSubmodule_lagrOfSubspace]
  change Module.finrank E ↥(L₁.map φ.toLinearMap ⊓ (antiDiagLagr B hnd.2).toSubmodule) =
    Module.finrank E U
  rw [hmap]
  exact ((L₁ ⊓ L₀).equivMapOfInjective φ.toLinearMap φ.injective).symm.finrank_eq.trans hfin_inf

/-- **Siegel Bruhat double-coset classification**: under `[Invertible (2 : E)]`, the map
`[g] ↦ dim_E((g • W^∇) ∩ W^∇)` induces a canonical bijection
`P_S \ U(W_doubled) / P_S ≃ Fin (Module.finrank E W + 1)`. -/
@[expose]
noncomputable def siegelBruhatDoubleCosetEquiv [Invertible (2 : E)]
    (hσne : starRingEnd E ≠ RingHom.id E) {ε : E}
    (hB : ∀ x y : W, star (B x y) = ε * B y x) (hε : star ε * ε = 1) (hnd : B.Nondegenerate) :
    DoubleCoset.Quotient
      (siegelParabolic B hnd.2 : Set (doubledForm B).unitaryIsometrySubgroup)
      (siegelParabolic B hnd.2 : Set (doubledForm B).unitaryIsometrySubgroup) ≃
      Fin (Module.finrank E W + 1) :=
  let P := siegelParabolic B hnd.2
  let L₀ := antiDiagLagr B hnd.2
  have hfinL₀ : Module.finrank E L₀.toSubmodule = Module.finrank E W := by
    have heq : (W ≃ₗ[E] L₀.toSubmodule) :=
      { toFun := fun w ↦ ⟨(w, -w), mem_antiDiagSubmodule_iff.mpr (neg_neg w).symm⟩
        invFun := fun p ↦ p.1.1
        map_add' := fun _ _ ↦ Subtype.ext (Prod.ext rfl (neg_add _ _))
        map_smul' := fun c w ↦ Subtype.ext (Prod.ext rfl (smul_neg c w).symm)
        left_inv := fun _ ↦ rfl
        right_inv := fun p ↦ Subtype.ext (Prod.ext rfl (by
          change -(p.1.1) = p.1.2; rw [mem_antiDiagSubmodule_iff.mp p.2, neg_neg])) }
    exact heq.finrank_eq.symm
  let f : (doubledForm B).unitaryIsometrySubgroup → Fin (Module.finrank E W + 1) := fun g ↦
    ⟨bruhatIntersectionDim L₀ (g • L₀), Nat.lt_succ_of_le (by
      rw [← hfinL₀]; exact bruhatIntersectionDim_le L₀ (g • L₀))⟩
  have hwelldef : ∀ a b : (doubledForm B).unitaryIsometrySubgroup,
      DoubleCoset.setoid (P : Set _) P a b → f a = f b := by
    rintro a b hrel; rw [DoubleCoset.rel_iff] at hrel
    rcases hrel with ⟨p₁, hp₁, p₂, hp₂, rfl⟩
    apply Fin.ext; dsimp only [f]
    have hp₂' : p₂ • L₀ = L₀ := (mem_siegelParabolic_iff B hnd.2).mp hp₂
    rw [mul_smul, mul_smul, hp₂', ← bruhatIntersectionDim_smul_left hp₁ (a • L₀)]
  let qf : DoubleCoset.Quotient (P : Set _) P → Fin (Module.finrank E W + 1) :=
    Quotient.lift f hwelldef
  have hbij : Function.Bijective qf := by
    refine ⟨?_, ?_⟩
    · intro a b hab
      obtain ⟨a, rfl⟩ := Quotient.exists_rep a; obtain ⟨b, rfl⟩ := Quotient.exists_rep b
      have hdim : bruhatIntersectionDim L₀ (a • L₀) = bruhatIntersectionDim L₀ (b • L₀) :=
        congrArg Fin.val hab
      obtain ⟨p₁, hp₁, hp₁_eq⟩ := (exists_lagrStabilizer_smul_eq_iff hσne
        (epsilonHermitian_doubledForm hB) hε (nondegenerate_doubledForm hnd)
        L₀ (a • L₀) (b • L₀)).mpr hdim
      have hp₂ : b⁻¹ * p₁ * a ∈ P := by
        rw [mem_siegelParabolic_iff, mul_assoc, mul_smul, mul_smul, hp₁_eq, inv_smul_smul]
      change DoubleCoset.mk P P a = DoubleCoset.mk P P b
      rw [DoubleCoset.eq]; exact ⟨p₁, hp₁, (b⁻¹ * p₁ * a)⁻¹, P.inv_mem hp₂, by group⟩
    · rintro ⟨d, hd⟩
      obtain ⟨U, _, hUdim⟩ := Submodule.exists_le_and_finrank_eq (⊤ : Submodule E W)
        (by simpa using Nat.lt_succ_iff.mp hd)
      obtain ⟨g, hg⟩ := exists_unitaryIsometrySubgroup_smul_eq_of_lagr hσne
        (epsilonHermitian_doubledForm hB) hε (nondegenerate_doubledForm hnd)
        L₀ (lagrOfSubspace B hB hε hnd U)
      refine ⟨DoubleCoset.mk P P g, Fin.ext ?_⟩
      change bruhatIntersectionDim L₀ (g • L₀) = d; rw [hg]
      exact (bruhatIntersectionDim_lagrOfSubspace B hB hε hnd U).trans hUdim
  Equiv.ofBijective qf hbij

@[simp]
theorem siegelBruhatDoubleCosetEquiv_mk [Invertible (2 : E)]
    (hσne : starRingEnd E ≠ RingHom.id E) {ε : E}
    (hB : ∀ x y : W, star (B x y) = ε * B y x) (hε : star ε * ε = 1) (hnd : B.Nondegenerate)
    (g : (doubledForm B).unitaryIsometrySubgroup) :
    (siegelBruhatDoubleCosetEquiv B hσne hB hε hnd
      (DoubleCoset.mk (siegelParabolic B hnd.2) (siegelParabolic B hnd.2) g) : ℕ) =
      bruhatIntersectionDim (antiDiagLagr B hnd.2) (g • antiDiagLagr B hnd.2) :=
  rfl

end BruhatDoubleCoset

end SiegelBruhatCells

/-! ### 2. Product Unitary Double Cosets (`P_S \ U(W_doubled) / (U(W) × U(W))`) -/

section ProductOrbits

variable {E W : Type*}

/-- Left factor intersection `K₁(L) := {u ∈ W | (u, 0) ∈ L}` of a doubled-space Lagrangian
`L`. -/
@[expose]
def leftFactorProjLagr [CommRing E] [StarRing E] [AddCommGroup W] [Module E W]
    {B : W →ₗ⋆[E] W →ₗ[E] E} (L : LagrSubmodule (doubledForm B)) : Submodule E W :=
  L.toSubmodule.comap (LinearMap.inl E W W)

/-- Right factor intersection `K₂(L) := {v ∈ W | (0, v) ∈ L}` of a doubled-space Lagrangian
`L`. -/
@[expose]
def rightFactorProjLagr [CommRing E] [StarRing E] [AddCommGroup W] [Module E W]
    {B : W →ₗ⋆[E] W →ₗ[E] E} (L : LagrSubmodule (doubledForm B)) : Submodule E W :=
  L.toSubmodule.comap (LinearMap.inr E W W)

@[simp, grind =]
theorem mem_leftFactorProjLagr_iff [CommRing E] [StarRing E] [AddCommGroup W] [Module E W]
    {B : W →ₗ⋆[E] W →ₗ[E] E} {L : LagrSubmodule (doubledForm B)} {u : W} :
    u ∈ leftFactorProjLagr L ↔ (u, (0 : W)) ∈ L.toSubmodule := Iff.rfl

@[simp, grind =]
theorem mem_rightFactorProjLagr_iff [CommRing E] [StarRing E] [AddCommGroup W] [Module E W]
    {B : W →ₗ⋆[E] W →ₗ[E] E} {L : LagrSubmodule (doubledForm B)} {v : W} :
    v ∈ rightFactorProjLagr L ↔ ((0 : W), v) ∈ L.toSubmodule := Iff.rfl

theorem isIsotropic_leftFactorProjLagr [CommRing E] [StarRing E] [AddCommGroup W] [Module E W]
    {B : W →ₗ⋆[E] W →ₗ[E] E} (L : LagrSubmodule (doubledForm B)) :
    (leftFactorProjLagr L).IsIsotropic B := by
  rw [Submodule.isIsotropic_iff]; intro u₁ hu₁ u₂ hu₂
  rw [mem_leftFactorProjLagr_iff] at hu₁ hu₂
  simpa [doubledForm_apply] using Submodule.mem_orthogonalBilin.mp (L.isIsotropic hu₁) (u₂, 0) hu₂

theorem isIsotropic_rightFactorProjLagr [CommRing E] [StarRing E] [AddCommGroup W] [Module E W]
    {B : W →ₗ⋆[E] W →ₗ[E] E} (L : LagrSubmodule (doubledForm B)) :
    (rightFactorProjLagr L).IsIsotropic B := by
  rw [Submodule.isIsotropic_iff]; intro v₁ hv₁ v₂ hv₂
  rw [mem_rightFactorProjLagr_iff] at hv₁ hv₂
  simpa [doubledForm_apply] using Submodule.mem_orthogonalBilin.mp (L.isIsotropic hv₁) (0, v₂) hv₂

@[simp]
theorem leftFactorProjLagr_doubledIsometryEmbed_smul [CommRing E] [StarRing E] [AddCommGroup W]
    [Module E W] {B : W →ₗ⋆[E] W →ₗ[E] E} (g₁ g₂ : B.unitaryIsometrySubgroup)
    (L : LagrSubmodule (doubledForm B)) :
    leftFactorProjLagr (doubledIsometryEmbed B (g₁, g₂) • L) =
      (leftFactorProjLagr L).map g₁.1.toLinearMap := by
  ext u
  simp only [mem_leftFactorProjLagr_iff, LagrSubmodule.toSubmodule_smul, Submodule.mem_map,
    LinearEquiv.coe_coe, doubledIsometryEmbed_apply]
  constructor
  · rintro ⟨⟨a, b⟩, hab, hEq⟩
    have hb0 : b = 0 := g₂.1.injective ((map_zero g₂.1).symm ▸ (congrArg Prod.snd hEq))
    subst hb0; exact ⟨a, hab, congrArg Prod.fst hEq⟩
  · rintro ⟨a, ha, rfl⟩; exact ⟨(a, 0), ha, by simp⟩

@[simp]
theorem rightFactorProjLagr_doubledIsometryEmbed_smul [CommRing E] [StarRing E] [AddCommGroup W]
    [Module E W] {B : W →ₗ⋆[E] W →ₗ[E] E} (g₁ g₂ : B.unitaryIsometrySubgroup)
    (L : LagrSubmodule (doubledForm B)) :
    rightFactorProjLagr (doubledIsometryEmbed B (g₁, g₂) • L) =
      (rightFactorProjLagr L).map g₂.1.toLinearMap := by
  ext v
  simp only [mem_rightFactorProjLagr_iff, LagrSubmodule.toSubmodule_smul, Submodule.mem_map,
    LinearEquiv.coe_coe, doubledIsometryEmbed_apply]
  constructor
  · rintro ⟨⟨a, b⟩, hab, hEq⟩
    have ha0 : a = 0 := g₁.1.injective ((map_zero g₁.1).symm ▸ (congrArg Prod.fst hEq))
    subst ha0; exact ⟨b, hab, congrArg Prod.snd hEq⟩
  · rintro ⟨b, hb, rfl⟩; exact ⟨(0, b), hb, by simp⟩

section WittIndex

variable [Field E] [AddCommGroup W] [Module E W] [FiniteDimensional E W]
  {σ : E →+* E} (B : W →ₛₗ[σ] W →ₗ[E] E)

/-- The **Witt index** of `(W, B)`: the maximum dimension of an isotropic subspace `S ≤ W`. -/
noncomputable def wittIndex : ℕ :=
  sSup {r : ℕ | ∃ S : Submodule E W, S.IsIsotropic B ∧ Module.finrank E S = r}

omit [FiniteDimensional E W] in
theorem wittIndex_def :
    wittIndex B =
      sSup {r : ℕ | ∃ S : Submodule E W, S.IsIsotropic B ∧ Module.finrank E S = r} := by
  unfold wittIndex; rfl

theorem wittIndex_le_finrank : wittIndex B ≤ Module.finrank E W :=
  csSup_le (s := {r : ℕ | ∃ S : Submodule E W, S.IsIsotropic B ∧ Module.finrank E S = r})
    ⟨0, ⊥, Submodule.isIsotropic_bot B, finrank_bot E W⟩
    fun _ ⟨S, _, hS⟩ ↦ hS ▸ Submodule.finrank_le S

theorem exists_isIsotropic_finrank_eq_iff {r : ℕ} :
    (∃ S : Submodule E W, S.IsIsotropic B ∧ Module.finrank E S = r) ↔ r ≤ wittIndex B := by
  let A : Set ℕ := {k : ℕ | ∃ S : Submodule E W, S.IsIsotropic B ∧ Module.finrank E S = k}
  have hne : A.Nonempty := ⟨0, ⊥, Submodule.isIsotropic_bot B, finrank_bot E W⟩
  have hbdd : BddAbove A := ⟨Module.finrank E W, fun k ⟨S, _, hk⟩ ↦ hk ▸ Submodule.finrank_le S⟩
  constructor
  · intro hr; exact le_csSup hbdd hr
  · intro hr
    obtain ⟨Smax, hSmax_iso, hSmax_dim⟩ := Nat.sSup_mem hne hbdd
    obtain ⟨S, hSS, hSdim⟩ := Submodule.exists_le_and_finrank_eq Smax (hr.trans_eq hSmax_dim.symm)
    refine ⟨S, ?_, hSdim⟩; rw [Submodule.isIsotropic_iff]
    exact hSS.trans ((Submodule.isIsotropic_iff.mp hSmax_iso).trans
      (Submodule.orthogonalBilin_le hSS))

end WittIndex

section RankClassification

variable [Field E] [StarRing E] [AddCommGroup W] [Module E W] [FiniteDimensional E W]
  (B : W →ₗ⋆[E] W →ₗ[E] E)

/-- For any doubled-space Lagrangian `L`, the first-coordinate projection `D₁(L)` equals
`(leftFactorProjLagr L)^\perp`, and `dim_E(leftFactorProjLagr L) = dim_E(rightFactorProjLagr L)`.
-/
theorem map_fst_lagr_eq_orthogonalBilin (hnd : B.Nondegenerate)
    (L : LagrSubmodule (doubledForm B)) :
    L.toSubmodule.map (LinearMap.fst E W W) = (leftFactorProjLagr L).orthogonalBilin B ∧
      Module.finrank E (leftFactorProjLagr L) = Module.finrank E (rightFactorProjLagr L) := by
  have hdimL : Module.finrank E L.toSubmodule = Module.finrank E W := by
    have h2 := L.two_mul_finrank_eq (nondegenerate_doubledForm hnd)
    rw [Module.finrank_prod] at h2; omega
  let p₁ : L.toSubmodule →ₗ[E] W := (LinearMap.fst E W W).comp L.toSubmodule.subtype
  let p₂ : L.toSubmodule →ₗ[E] W := (LinearMap.snd E W W).comp L.toSubmodule.subtype
  let D₁ : Submodule E W := LinearMap.range p₁
  let D₂ : Submodule E W := LinearMap.range p₂
  have hD₁_eq : D₁ = L.toSubmodule.map (LinearMap.fst E W W) := by
    dsimp only [D₁, p₁]; rw [LinearMap.range_comp, Submodule.range_subtype]
  have hker₁ : (LinearMap.ker p₁) ≃ₗ[E] (rightFactorProjLagr L) :=
    { toFun := fun x ↦ ⟨x.1.1.2, by
        have h0 : x.1.1.1 = 0 := LinearMap.mem_ker.mp x.2
        rw [mem_rightFactorProjLagr_iff, ← h0]; exact x.1.2⟩
      invFun := fun v ↦ ⟨⟨(0, v.1), v.2⟩, rfl⟩
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl
      left_inv := fun x ↦
        Subtype.ext (Subtype.ext (Prod.ext (LinearMap.mem_ker.mp x.2).symm rfl))
      right_inv := fun _ ↦ rfl }
  have hker₂ : (LinearMap.ker p₂) ≃ₗ[E] (leftFactorProjLagr L) :=
    { toFun := fun x ↦ ⟨x.1.1.1, by
        have h0 : x.1.1.2 = 0 := LinearMap.mem_ker.mp x.2
        rw [mem_leftFactorProjLagr_iff, ← h0]; exact x.1.2⟩
      invFun := fun u ↦ ⟨⟨(u.1, 0), u.2⟩, rfl⟩
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl
      left_inv := fun x ↦
        Subtype.ext (Subtype.ext (Prod.ext rfl (LinearMap.mem_ker.mp x.2).symm))
      right_inv := fun _ ↦ rfl }
  have hdimD₁ : Module.finrank E D₁ + Module.finrank E (rightFactorProjLagr L) =
      Module.finrank E W := by
    simpa [hker₁.finrank_eq, hdimL] using LinearMap.finrank_range_add_finrank_ker p₁
  have hdimD₂ : Module.finrank E D₂ + Module.finrank E (leftFactorProjLagr L) =
      Module.finrank E W := by
    simpa [hker₂.finrank_eq, hdimL] using LinearMap.finrank_range_add_finrank_ker p₂
  have hD₁_le : D₁ ≤ (leftFactorProjLagr L).orthogonalBilin B := by
    rintro u ⟨⟨⟨u', v'⟩, huv⟩, rfl⟩; rw [Submodule.mem_orthogonalBilin]; intro x hx
    simpa [doubledForm_apply, p₁] using
      Submodule.mem_orthogonalBilin.mp (L.isIsotropic huv) (x, 0) hx
  have hD₂_le : D₂ ≤ (rightFactorProjLagr L).orthogonalBilin B := by
    rintro v ⟨⟨⟨u', v'⟩, huv⟩, rfl⟩; rw [Submodule.mem_orthogonalBilin]; intro y hy
    have h0 := Submodule.mem_orthogonalBilin.mp (L.isIsotropic huv) (0, y) hy
    simpa [doubledForm_apply, p₂] using neg_eq_zero.mp (by simpa [doubledForm_apply] using h0)
  have ho₁ := Submodule.finrank_add_finrank_orthogonalBilin_star hnd (leftFactorProjLagr L)
  have ho₂ := Submodule.finrank_add_finrank_orthogonalBilin_star hnd (rightFactorProjLagr L)
  have hle₁ := Submodule.finrank_mono hD₁_le; have hle₂ := Submodule.finrank_mono hD₂_le
  exact ⟨hD₁_eq ▸ Submodule.eq_of_le_of_finrank_eq hD₁_le (by omega), by omega⟩

/-- Equality of left and right factor intersection dimensions for any doubled-space Lagrangian `L`.
-/
theorem finrank_leftFactorProjLagr_eq_finrank_rightFactorProjLagr
    (hnd : B.Nondegenerate) (L : LagrSubmodule (doubledForm B)) :
    Module.finrank E (leftFactorProjLagr L) = Module.finrank E (rightFactorProjLagr L) :=
  (map_fst_lagr_eq_orthogonalBilin B hnd L).2

/-- Canonical symmetric representative Lagrangian `L_sym(S) := {(u, v) | v ∈ S^\perp ∧ u - v ∈ S}`
attached to an isotropic submodule `S ≤ W`, characteristic-free in all characteristics. -/
@[expose]
def lagrOfIsotropicSubmodule {ε : E}
    (hB : ∀ x y : W, star (B x y) = ε * B y x) (hε : star ε * ε = 1) (hnd : B.Nondegenerate)
    (S : Submodule E W) (hS : S.IsIsotropic B) : LagrSubmodule (doubledForm B) where
  toSubmodule := (S.orthogonalBilin B).comap (LinearMap.snd E W W) ⊓
    S.comap (LinearMap.fst E W W - LinearMap.snd E W W)
  isLagrangian' := by
    rw [isSesqLagrangian_iff_isotropic_and_two_mul_finrank (nondegenerate_doubledForm hnd)]
    let Lsub : Submodule E (W × W) := (S.orthogonalBilin B).comap (LinearMap.snd E W W) ⊓
      S.comap (LinearMap.fst E W W - LinearMap.snd E W W)
    refine ⟨?_, ?_⟩
    · rw [Submodule.isIsotropic_iff]
      rintro ⟨u₁, v₁⟩ ⟨hv₁, hs₁⟩ ⟨u₂, v₂⟩ ⟨hv₂, hs₂⟩
      change doubledForm B (u₂, v₂) (u₁, v₁) = 0; rw [doubledForm_apply]
      let s₁ := u₁ - v₁; let s₂ := u₂ - v₂
      have hu₁ : u₁ = v₁ + s₁ := (add_sub_cancel v₁ u₁).symm
      have hu₂ : u₂ = v₂ + s₂ := (add_sub_cancel v₂ u₂).symm
      have hvs₂ : B v₂ s₁ = 0 :=
        isRefl_of_epsilonHermitian hB hε s₁ v₂ (Submodule.mem_orthogonalBilin.mp hv₂ s₁ hs₁)
      have hsv₁ : B s₂ v₁ = 0 := Submodule.mem_orthogonalBilin.mp hv₁ s₂ hs₂
      have hss : B s₂ s₁ = 0 := Submodule.mem_orthogonalBilin.mp (hS hs₁) s₂ hs₂
      rw [hu₁, hu₂, map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, hvs₂, hsv₁, hss]
      ring
    · let q : Lsub →ₗ[E] S.orthogonalBilin B :=
        { toFun := fun p ↦ ⟨p.1.2, p.2.1⟩, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
      have hq_surj : Function.Surjective q := fun v ↦
        ⟨⟨(v.1, v.1), ⟨v.2, by simp⟩⟩, Subtype.ext rfl⟩
      have hker : (LinearMap.ker q) ≃ₗ[E] S :=
        { toFun := fun p ↦ ⟨p.1.1.1, by
            have h0 : p.1.1.2 = 0 := congrArg Subtype.val (LinearMap.mem_ker.mp p.2)
            simpa [h0] using p.1.2.2⟩
          invFun := fun s ↦ ⟨⟨(s.1, 0),
            ⟨(Submodule.mem_comap (f := LinearMap.snd E W W)).mpr (Submodule.zero_mem _),
              by change s.1 - (0 : W) ∈ S; rw [sub_zero]; exact s.2⟩⟩, rfl⟩
          map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl
          left_inv := fun p ↦ Subtype.ext (Subtype.ext (Prod.ext rfl
            (congrArg Subtype.val (LinearMap.mem_ker.mp p.2)).symm))
          right_inv := fun _ ↦ rfl }
      have hr := LinearMap.finrank_range_add_finrank_ker q
      rw [LinearMap.range_eq_top.mpr hq_surj, finrank_top, hker.finrank_eq] at hr
      dsimp only [Lsub] at hr
      have ho := Submodule.finrank_add_finrank_orthogonalBilin_star hnd S
      rw [Module.finrank_prod]; omega

theorem mem_lagrOfIsotropicSubmodule_iff {ε : E}
    (hB : ∀ x y : W, star (B x y) = ε * B y x) (hε : star ε * ε = 1) (hnd : B.Nondegenerate)
    {S : Submodule E W} (hS : S.IsIsotropic B) {p : W × W} :
    p ∈ lagrOfIsotropicSubmodule B hB hε hnd S hS ↔
      p.2 ∈ S.orthogonalBilin B ∧ p.1 - p.2 ∈ S := Iff.rfl

@[simp]
theorem leftFactorProjLagr_lagrOfIsotropicSubmodule {ε : E}
    (hB : ∀ x y : W, star (B x y) = ε * B y x) (hε : star ε * ε = 1) (hnd : B.Nondegenerate)
    (S : Submodule E W) (hS : S.IsIsotropic B) :
    leftFactorProjLagr (lagrOfIsotropicSubmodule B hB hε hnd S hS) = S := by
  ext u
  change ((0 : W) ∈ S.orthogonalBilin B ∧ u - 0 ∈ S) ↔ u ∈ S
  rw [sub_zero]; exact ⟨fun ⟨_, hu⟩ ↦ hu, fun hu ↦ ⟨Submodule.zero_mem _, hu⟩⟩

@[simp]
theorem rightFactorProjLagr_lagrOfIsotropicSubmodule {ε : E}
    (hB : ∀ x y : W, star (B x y) = ε * B y x) (hε : star ε * ε = 1) (hnd : B.Nondegenerate)
    (S : Submodule E W) (hS : S.IsIsotropic B) :
    rightFactorProjLagr (lagrOfIsotropicSubmodule B hB hε hnd S hS) = S := by
  ext v
  change v ∈ S.orthogonalBilin B ∧ (0 : W) - v ∈ S ↔ v ∈ S
  rw [zero_sub, Submodule.neg_mem_iff]
  exact ⟨fun ⟨_, hv⟩ ↦ hv, fun hv ↦ ⟨(Submodule.isIsotropic_iff.mp hS) hv, hv⟩⟩

@[simp]
theorem lagrOfIsotropicSubmodule_bot {ε : E}
    (hB : ∀ x y : W, star (B x y) = ε * B y x) (hε : star ε * ε = 1) (hnd : B.Nondegenerate) :
    lagrOfIsotropicSubmodule B hB hε hnd ⊥ (Submodule.isIsotropic_bot B) =
      diagLagr B hnd.2 := by
  apply LagrSubmodule.ext; ext ⟨u, v⟩
  change (v ∈ (⊥ : Submodule E W).orthogonalBilin B ∧ u - v ∈ (⊥ : Submodule E W)) ↔
    (u, v) ∈ diagSubmodule E W
  rw [Submodule.mem_bot, sub_eq_zero, mem_diagSubmodule_iff]
  exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦
    ⟨(Submodule.mem_orthogonalBilin (B := B) (S := ⊥)).mpr fun x hx ↦ by
      rw [(Submodule.mem_bot E).mp hx, map_zero]; rfl, h⟩⟩

theorem diagUnitaryEmbed_smul_lagrOfIsotropicSubmodule {ε : E}
    (hB : ∀ x y : W, star (B x y) = ε * B y x) (hε : star ε * ε = 1) (hnd : B.Nondegenerate)
    (g : B.unitaryIsometrySubgroup) (S : Submodule E W) (hS : S.IsIsotropic B)
    (hgS : (S.map g.1.toLinearMap).IsIsotropic B := by
      rw [Submodule.isIsotropic_iff]; rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
      change B (g.1 y) (g.1 x) = 0
      rw [(LinearMap.mem_unitaryIsometrySubgroup_iff.mp g.2) y x]
      exact Submodule.mem_orthogonalBilin.mp (hS hx) y hy) :
    diagUnitaryEmbed B g • lagrOfIsotropicSubmodule B hB hε hnd S hS =
      lagrOfIsotropicSubmodule B hB hε hnd (S.map g.1.toLinearMap) hgS := by
  apply LagrSubmodule.ext; ext ⟨u, v⟩
  simp only [LagrSubmodule.toSubmodule_smul, diagUnitaryEmbed_def, Submodule.mem_map,
    LinearEquiv.coe_coe, doubledIsometryEmbed_apply]
  change (∃ x ∈ (lagrOfIsotropicSubmodule B hB hε hnd S hS).toSubmodule,
      (g.1 x.1, g.1 x.2) = (u, v)) ↔
    v ∈ (S.map g.1.toLinearMap).orthogonalBilin B ∧ u - v ∈ S.map g.1.toLinearMap
  rw [← Submodule.map_orthogonalBilin_eq g.2 S]
  constructor
  · rintro ⟨⟨a, b⟩, ⟨hb, hab⟩, hEq⟩
    have h1 : g.1 a = u := congrArg Prod.fst hEq
    have h2 : g.1 b = v := congrArg Prod.snd hEq
    refine ⟨⟨b, hb, h2⟩, ⟨a - b, hab, ?_⟩⟩
    rw [LinearMap.map_sub, ← h1, ← h2]; rfl
  · rintro ⟨⟨b, hb, hbv⟩, ⟨s, hs, hsub⟩⟩
    refine ⟨(b + s, b), ⟨hb, by simpa using hs⟩, Prod.ext ?_ hbv⟩
    calc g.1.toLinearMap (b + s) = g.1.toLinearMap b + g.1.toLinearMap s := map_add _ b s
      _ = u := by rw [hbv, hsub]; abel

private lemma exists_unitary_smul_lagrOfIsotropic_eq (hσne : starRingEnd E ≠ RingHom.id E) {ε : E}
    (hB : ∀ x y : W, star (B x y) = ε * B y x) (hε : star ε * ε = 1) (hnd : B.Nondegenerate)
    (L : LagrSubmodule (doubledForm B)) :
    ∃ g₂ : B.unitaryIsometrySubgroup,
      doubledIsometryEmbed B (1, g₂) •
          lagrOfIsotropicSubmodule B hB hε hnd (leftFactorProjLagr L)
            (isIsotropic_leftFactorProjLagr L) = L := by
  let S : Submodule E W := leftFactorProjLagr L
  let K₂ : Submodule E W := rightFactorProjLagr L
  have hS_iso := isIsotropic_leftFactorProjLagr L
  have hK₂_iso := isIsotropic_rightFactorProjLagr L
  obtain ⟨hD₁, hdimK⟩ := map_fst_lagr_eq_orthogonalBilin B hnd L
  obtain ⟨M, hMS, hdisjM, hsupM⟩ := exists_compl_within S (S.orthogonalBilin B)
    (Submodule.isIsotropic_iff.mp hS_iso)
  let eS : S ≃ₗ[E] K₂ := LinearEquiv.ofFinrankEq _ _ hdimK
  let t : ℕ := Module.finrank E M
  let bM : Module.Basis (Fin t) E M := Module.finBasis E M
  have hM_pick : ∀ i : Fin t, ∃ w : W, ((bM i : W), w) ∈ L.toSubmodule := fun i ↦ by
    have hmem : (bM i : W) ∈ S.orthogonalBilin B := hMS (bM i).2
    rw [← hD₁, Submodule.mem_map] at hmem
    rcases hmem with ⟨⟨u, w⟩, huw, hfst⟩
    exact ⟨w, (show u = (bM i : W) from hfst) ▸ huw⟩
  let wM : Fin t → W := fun i ↦ (hM_pick i).choose
  have hwM (i : Fin t) : ((bM i : W), wM i) ∈ L.toSubmodule := (hM_pick i).choose_spec
  let hM : M →ₗ[E] W := bM.constr E wM
  have hhM (m : M) : ((m : W), hM m) ∈ L.toSubmodule := by
    have hm : m = ∑ i : Fin t, bM.repr m i • bM i := (bM.sum_repr m).symm
    have hval : (m : W) = ∑ i : Fin t, bM.repr m i • (bM i : W) :=
      (congrArg Subtype.val hm).trans (by rw [Submodule.coe_sum]; rfl)
    have hhm : hM m = ∑ i : Fin t, bM.repr m i • wM i := by
      conv_lhs => rw [hm]
      simp [hM]
    have hpair : ((m : W), hM m) = ∑ i : Fin t, bM.repr m i • ((bM i : W), wM i) :=
      Prod.ext (by rw [Prod.fst_sum, hval]; rfl) (by rw [Prod.snd_sum, hhm]; rfl)
    rw [hpair]; exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (hwM i)
  let eSM := complWithinEquiv (Submodule.isIsotropic_iff.mp hS_iso) hMS hdisjM hsupM
  let ψ : ↥(S.orthogonalBilin B) →ₗ[E] W :=
    { toFun := fun x ↦ let p := eSM.symm x; (eS p.1 : W) + hM p.2
      map_add' := fun x y ↦ by
        simp only [map_add, Prod.fst_add, Prod.snd_add, Submodule.coe_add]
        abel
      map_smul' := fun c x ↦ by
        simp only [map_smul, Prod.smul_fst, Prod.smul_snd, Submodule.coe_smul, RingHom.id_apply,
          smul_add] }
  have hψ_inj : Function.Injective ψ := by
    rw [injective_iff_map_eq_zero]; intro x hx
    obtain ⟨⟨s, m⟩, rfl⟩ := eSM.surjective x
    have hx' : (eS s : W) + hM m = 0 := by
      dsimp only [ψ, LinearMap.coe_mk, AddHom.coe_mk] at hx; rwa [eSM.symm_apply_apply] at hx
    have hmK : hM m = -(eS s : W) := eq_neg_of_add_eq_zero_right hx'
    have hmem_m0 : ((m : W), (0 : W)) ∈ L.toSubmodule := by
      have h0 : ((0 : W), (eS s : W)) ∈ L.toSubmodule := (eS s).2
      simpa [hmK] using L.toSubmodule.add_mem (hhM m) h0
    have hmbot : (m : W) ∈ S ⊓ M := ⟨hmem_m0, m.2⟩
    rw [hdisjM, Submodule.mem_bot] at hmbot
    have hm0 : m = 0 := Subtype.ext hmbot; subst hm0
    have hs0 : s = 0 := eS.injective (Subtype.ext (by simpa using hx'))
    subst hs0; simp
  have hψB : ∀ x y : ↥(S.orthogonalBilin B), B (ψ x) (ψ y) = B x y := fun x y ↦ by
    obtain ⟨⟨sx, mx⟩, rfl⟩ := eSM.surjective x; obtain ⟨⟨sy, my⟩, rfl⟩ := eSM.surjective y
    have hx_eq : (eSM (sx, mx) : W) = (sx : W) + (mx : W) := complWithinEquiv_apply ..
    have hy_eq : (eSM (sy, my) : W) = (sy : W) + (my : W) := complWithinEquiv_apply ..
    change B (ψ (eSM (sx, mx))) (ψ (eSM (sy, my))) = B (eSM (sx, mx) : W) (eSM (sy, my) : W)
    have hψx : ψ (eSM (sx, mx)) = (eS sx : W) + hM mx := by
      simp only [ψ, LinearMap.coe_mk, AddHom.coe_mk, eSM.symm_apply_apply]
    have hψy : ψ (eSM (sy, my)) = (eS sy : W) + hM my := by
      simp only [ψ, LinearMap.coe_mk, AddHom.coe_mk, eSM.symm_apply_apply]
    rw [hψx, hψy, hx_eq, hy_eq]; simp only [map_add, LinearMap.add_apply]
    have h1 : B (eS sx : W) (eS sy : W) = B (sx : W) (sy : W) :=
      (Submodule.mem_orthogonalBilin.mp (hK₂_iso (eS sy).2) _ (eS sx).2).trans
        (Submodule.mem_orthogonalBilin.mp (hS_iso sy.2) _ sx.2).symm
    have h2 : B (eS sx : W) (hM my) = B (sx : W) (my : W) := by
      have h0 := Submodule.mem_orthogonalBilin.mp (L.isIsotropic (hhM my)) (0, (eS sx : W))
        (eS sx).2
      have ha : B (eS sx : W) (hM my) = 0 := by
        simpa [doubledForm_apply] using neg_eq_zero.mp (by simpa [doubledForm_apply] using h0)
      exact ha.trans (Submodule.mem_orthogonalBilin.mp (hMS my.2) _ sx.2).symm
    have h3 : B (hM mx) (eS sy : W) = B (mx : W) (sy : W) := by
      have h0 := Submodule.mem_orthogonalBilin.mp (L.isIsotropic (eS sy).2) ((mx : W), hM mx)
        (hhM mx)
      have ha : B (hM mx) (eS sy : W) = 0 := by
        simpa [doubledForm_apply] using neg_eq_zero.mp (by simpa [doubledForm_apply] using h0)
      exact ha.trans (isRefl_of_epsilonHermitian hB hε _ _
        (Submodule.mem_orthogonalBilin.mp (hMS mx.2) _ sy.2)).symm
    have h4 : B (hM mx) (hM my) = B (mx : W) (my : W) := by
      have h0 := Submodule.mem_orthogonalBilin.mp (L.isIsotropic (hhM my)) ((mx : W), hM mx)
        (hhM mx)
      have hsub : B (mx : W) (my : W) - B (hM mx) (hM my) = 0 := by
        simpa [doubledForm_apply] using h0
      exact (sub_eq_zero.mp hsub).symm
    rw [h1, h2, h3, h4]
  obtain ⟨g₂, hg₂_mem, hg₂⟩ := exists_unitaryIsometrySubgroup_extend_of_epsilonHermitian
    hσne hB hε hnd ψ hψ_inj hψB
  refine ⟨⟨g₂, hg₂_mem⟩, ?_⟩
  apply LagrSubmodule.ext
  have hnd_dbl := nondegenerate_doubledForm hnd
  have hdimL : Module.finrank E L.toSubmodule = Module.finrank E W := by
    have h2 := L.two_mul_finrank_eq hnd_dbl; rw [Module.finrank_prod] at h2; omega
  have hdim_lhs : Module.finrank E
      ((doubledIsometryEmbed B (1, ⟨g₂, hg₂_mem⟩) •
        lagrOfIsotropicSubmodule B hB hε hnd S hS_iso).toSubmodule) = Module.finrank E W := by
    have h2 := (doubledIsometryEmbed B (1, ⟨g₂, hg₂_mem⟩) •
      lagrOfIsotropicSubmodule B hB hε hnd S hS_iso).two_mul_finrank_eq hnd_dbl
    rw [Module.finrank_prod] at h2; omega
  refine Submodule.eq_of_le_of_finrank_eq ?_ (hdim_lhs.trans hdimL.symm)
  rintro ⟨u, v⟩ huv
  simp only [LagrSubmodule.toSubmodule_smul, Submodule.mem_map, LinearEquiv.coe_coe,
    doubledIsometryEmbed_apply] at huv
  rcases huv with ⟨⟨a, b⟩, ⟨hb, hab⟩, hEq⟩
  have hau : a = u := congrArg Prod.fst hEq; have hbv : g₂ b = v := congrArg Prod.snd hEq
  subst hau hbv
  obtain ⟨⟨s, m⟩, hsm⟩ := eSM.surjective ⟨b, hb⟩
  have hbm : b = (s : W) + (m : W) :=
    (congrArg Subtype.val hsm).symm.trans (complWithinEquiv_apply ..)
  have hg₂b : g₂ b = (eS s : W) + hM m := by
    refine (hg₂ ⟨b, hb⟩).trans ?_
    rw [← hsm]; simp only [ψ, LinearMap.coe_mk, AddHom.coe_mk, eSM.symm_apply_apply]
  have had : a = (m : W) + ((s : W) + (a - b)) := by rw [hbm]; abel
  have hpair : (a, g₂ b) = ((m : W), hM m) + (((s : W), (0 : W)) + (a - b, (0 : W))) +
      ((0 : W), (eS s : W)) :=
    Prod.ext
      (by rw [Prod.fst_add, Prod.fst_add, Prod.fst_add]; exact had.trans (add_zero _).symm)
      (by rw [Prod.snd_add, Prod.snd_add, Prod.snd_add, add_zero, add_zero, hg₂b, add_comm])
  have hs0 : ((s : W), (0 : W)) ∈ L.toSubmodule := s.2
  have hab0 : (a - b, (0 : W)) ∈ L.toSubmodule := hab
  rw [hpair]
  exact L.toSubmodule.add_mem (L.toSubmodule.add_mem (hhM m)
    (L.toSubmodule.add_mem hs0 hab0)) (eS s).2

/-- **Product unitary orbit classification**: two Lagrangians `L₁, L₂` of `(W × W, doubledForm B)`
lie in the same `(U(W) × U(W))`-orbit iff `dim_E(K₁(L₁)) = dim_E(K₁(L₂))`. -/
theorem exists_doubledIsometryEmbed_smul_eq_iff (hσne : starRingEnd E ≠ RingHom.id E) {ε : E}
    (hB : ∀ x y : W, star (B x y) = ε * B y x) (hε : star ε * ε = 1) (hnd : B.Nondegenerate)
    (L₁ L₂ : LagrSubmodule (doubledForm B)) :
    (∃ g : B.unitaryIsometrySubgroup × B.unitaryIsometrySubgroup,
        doubledIsometryEmbed B g • L₁ = L₂) ↔
      Module.finrank E (leftFactorProjLagr L₁) = Module.finrank E (leftFactorProjLagr L₂) := by
  constructor
  · rintro ⟨⟨g₁, g₂⟩, rfl⟩
    rw [leftFactorProjLagr_doubledIsometryEmbed_smul]
    exact ((leftFactorProjLagr L₁).equivMapOfInjective g₁.1.toLinearMap
      g₁.1.injective).finrank_eq
  · intro hdim
    let S₁ := leftFactorProjLagr L₁; let S₂ := leftFactorProjLagr L₂
    have hS₁ := isIsotropic_leftFactorProjLagr L₁; have hS₂ := isIsotropic_leftFactorProjLagr L₂
    obtain ⟨g₂₁, hg₂₁⟩ := exists_unitary_smul_lagrOfIsotropic_eq B hσne hB hε hnd L₁
    obtain ⟨g₂₂, hg₂₂⟩ := exists_unitary_smul_lagrOfIsotropic_eq B hσne hB hε hnd L₂
    let fS : S₁ ≃ₗ[E] S₂ := LinearEquiv.ofFinrankEq _ _ hdim
    let f : S₁ →ₗ[E] W := S₂.subtype.comp fS.toLinearMap
    have hfB : ∀ x y : S₁, B (f x) (f y) = B x y := fun x y ↦
      (Submodule.mem_orthogonalBilin.mp (hS₂ (fS y).2) _ (fS x).2).trans
        (Submodule.mem_orthogonalBilin.mp (hS₁ y.2) _ x.2).symm
    obtain ⟨g₁, hg₁_mem, hg₁⟩ := exists_unitaryIsometrySubgroup_extend_of_epsilonHermitian
      hσne hB hε hnd f (S₂.injective_subtype.comp fS.injective) hfB
    let g₁' : B.unitaryIsometrySubgroup := ⟨g₁, hg₁_mem⟩
    have hmapS : S₁.map g₁'.1.toLinearMap = S₂ := by
      refine Submodule.eq_of_le_of_finrank_eq ?_ (by simpa [LinearEquiv.finrank_map_eq] using hdim)
      rintro w ⟨x, hx, rfl⟩
      have hx' : g₁ x = fS ⟨x, hx⟩ := hg₁ ⟨x, hx⟩
      change g₁ x ∈ S₂; rw [hx']; exact (fS ⟨x, hx⟩).2
    refine ⟨(g₁', g₂₂ * g₁' * g₂₁⁻¹), ?_⟩
    have hg_split : doubledIsometryEmbed B (g₁', g₂₂ * g₁' * g₂₁⁻¹) =
        doubledIsometryEmbed B (1, g₂₂) * doubledIsometryEmbed B (g₁', g₁') *
          (doubledIsometryEmbed B (1, g₂₁))⁻¹ := by
      rw [← map_inv, ← map_mul, ← map_mul]; rfl
    rw [hg_split, mul_smul, mul_smul, ← hg₂₁, inv_smul_smul, ← diagUnitaryEmbed_def,
      diagUnitaryEmbed_smul_lagrOfIsotropicSubmodule B hB hε hnd g₁' S₁ hS₁ (hmapS ▸ hS₂)]
    have hsub_eq : lagrOfIsotropicSubmodule B hB hε hnd (S₁.map g₁'.1.toLinearMap)
          (hmapS ▸ hS₂) = lagrOfIsotropicSubmodule B hB hε hnd S₂ hS₂ := by
      apply LagrSubmodule.ext; ext ⟨u, v⟩
      change (v ∈ (S₁.map g₁'.1.toLinearMap).orthogonalBilin B ∧
          u - v ∈ S₁.map g₁'.1.toLinearMap) ↔ v ∈ S₂.orthogonalBilin B ∧ u - v ∈ S₂
      rw [hmapS]
    rw [hsub_eq, hg₂₂]

/-- **Product double-coset classification**: `[g] ↦ dim_E(K₁(g⁻¹ • W^∇))` induces a canonical
bijection `P_S \ U(W_doubled) / (U(W) × U(W)) ≃ Fin (wittIndex B + 1)`. -/
@[expose]
noncomputable def siegelDoubledDoubleCosetEquiv (hσne : starRingEnd E ≠ RingHom.id E) {ε : E}
    (hB : ∀ x y : W, star (B x y) = ε * B y x) (hε : star ε * ε = 1) (hnd : B.Nondegenerate) :
    DoubleCoset.Quotient
      (siegelParabolic B hnd.2 : Set (doubledForm B).unitaryIsometrySubgroup)
      (doubledGroupSubgroup B : Set (doubledForm B).unitaryIsometrySubgroup) ≃
      Fin (wittIndex B + 1) :=
  let P := siegelParabolic B hnd.2; let H := doubledGroupSubgroup B; let L₀ := antiDiagLagr B hnd.2
  let invDim (g : (doubledForm B).unitaryIsometrySubgroup) : ℕ :=
    Module.finrank E (leftFactorProjLagr (g⁻¹ • L₀))
  have hinv_le (g : (doubledForm B).unitaryIsometrySubgroup) : invDim g ≤ wittIndex B :=
    (exists_isIsotropic_finrank_eq_iff B).mp
      ⟨leftFactorProjLagr (g⁻¹ • L₀), isIsotropic_leftFactorProjLagr _, rfl⟩
  let f : (doubledForm B).unitaryIsometrySubgroup → Fin (wittIndex B + 1) := fun g ↦
    ⟨invDim g, Nat.lt_succ_of_le (hinv_le g)⟩
  have hwelldef : ∀ a b : (doubledForm B).unitaryIsometrySubgroup,
      DoubleCoset.setoid (P : Set _) H a b → f a = f b := by
    rintro a b hrel; rw [DoubleCoset.rel_iff] at hrel
    rcases hrel with ⟨p, hp, h, ⟨⟨h₁, h₂⟩, rfl⟩, rfl⟩
    apply Fin.ext; dsimp only [f, invDim]
    have hp' : p⁻¹ • L₀ = L₀ := inv_smul_eq_iff.mpr ((mem_siegelParabolic_iff B hnd.2).mp hp).symm
    rw [mul_inv_rev, mul_inv_rev, mul_smul, mul_smul, hp', ← map_inv, Prod.inv_mk,
      leftFactorProjLagr_doubledIsometryEmbed_smul]
    exact ((leftFactorProjLagr (a⁻¹ • L₀)).equivMapOfInjective h₁⁻¹.1.toLinearMap
      h₁⁻¹.1.injective).finrank_eq
  let qf : DoubleCoset.Quotient (P : Set _) H → Fin (wittIndex B + 1) :=
    Quotient.lift f hwelldef
  have hbij : Function.Bijective qf := by
    refine ⟨?_, ?_⟩
    · intro a b hab
      obtain ⟨a, rfl⟩ := Quotient.exists_rep a; obtain ⟨b, rfl⟩ := Quotient.exists_rep b
      have hdim : Module.finrank E (leftFactorProjLagr (a⁻¹ • L₀)) =
          Module.finrank E (leftFactorProjLagr (b⁻¹ • L₀)) := congrArg Fin.val hab
      obtain ⟨hpair, hh⟩ := (exists_doubledIsometryEmbed_smul_eq_iff B hσne hB hε hnd
        (a⁻¹ • L₀) (b⁻¹ • L₀)).mpr hdim
      have hp : b * doubledIsometryEmbed B hpair * a⁻¹ ∈ P := by
        rw [mem_siegelParabolic_iff, mul_assoc, mul_smul, mul_smul, hh, smul_inv_smul]
      change DoubleCoset.mk P H a = DoubleCoset.mk P H b
      rw [DoubleCoset.eq]
      exact ⟨b * doubledIsometryEmbed B hpair * a⁻¹, hp, (doubledIsometryEmbed B hpair)⁻¹,
        H.inv_mem ⟨hpair, rfl⟩, by group⟩
    · rintro ⟨r, hr⟩
      obtain ⟨S, hS_iso, hS_dim⟩ :=
        (exists_isIsotropic_finrank_eq_iff B).mpr (Nat.lt_succ_iff.mp hr)
      obtain ⟨u, hu⟩ := exists_unitaryIsometrySubgroup_smul_eq_of_lagr hσne
        (epsilonHermitian_doubledForm hB) hε (nondegenerate_doubledForm hnd)
        L₀ (lagrOfIsotropicSubmodule B hB hε hnd S hS_iso)
      refine ⟨DoubleCoset.mk P H u⁻¹, Fin.ext ?_⟩
      change Module.finrank E (leftFactorProjLagr ((u⁻¹)⁻¹ • L₀)) = r
      rw [inv_inv, hu, leftFactorProjLagr_lagrOfIsotropicSubmodule]; exact hS_dim
  Equiv.ofBijective qf hbij

@[simp]
theorem siegelDoubledDoubleCosetEquiv_mk (hσne : starRingEnd E ≠ RingHom.id E) {ε : E}
    (hB : ∀ x y : W, star (B x y) = ε * B y x) (hε : star ε * ε = 1) (hnd : B.Nondegenerate)
    (g : (doubledForm B).unitaryIsometrySubgroup) :
    (siegelDoubledDoubleCosetEquiv B hσne hB hε hnd
      (DoubleCoset.mk (siegelParabolic B hnd.2) (doubledGroupSubgroup B) g) : ℕ) =
      Module.finrank E (leftFactorProjLagr (g⁻¹ • antiDiagLagr B hnd.2)) :=
  rfl

end RankClassification

end ProductOrbits

/-! ### 3. Boundary Unipotent Root Stabilizers and Cuspidal Vanishing -/

section SpecialUnitary

variable {E W : Type*} [CommRing E] [StarRing E] [AddCommGroup W] [Module E W]

/-- The special unitary subgroup `SU(W, B) := U(W, B) ∩ ker(det)` in `W ≃ₗ[E] W`. -/
@[expose]
noncomputable def specialUnitarySubgroup (B : W →ₗ⋆[E] W →ₗ[E] E) : Subgroup (W ≃ₗ[E] W) :=
  B.unitaryIsometrySubgroup ⊓ (LinearEquiv.det (R := E) (M := W)).ker

theorem mem_specialUnitarySubgroup_iff {B : W →ₗ⋆[E] W →ₗ[E] E} {g : W ≃ₗ[E] W} :
    g ∈ specialUnitarySubgroup B ↔
      g ∈ B.unitaryIsometrySubgroup ∧ LinearEquiv.det g = 1 :=
  Iff.rfl

theorem det_eq_one_of_mem_specialUnitarySubgroup {B : W →ₗ⋆[E] W →ₗ[E] E} {g : W ≃ₗ[E] W}
    (hg : g ∈ specialUnitarySubgroup B) : LinearEquiv.det g = 1 :=
  hg.2

theorem specialUnitarySubgroup_le_unitaryIsometrySubgroup (B : W →ₗ⋆[E] W →ₗ[E] E) :
    specialUnitarySubgroup B ≤ B.unitaryIsometrySubgroup :=
  inf_le_left

end SpecialUnitary

section BoundaryUnipotentStabilizers

variable {E W : Type*} [Field E] [StarRing E] [AddCommGroup W] [Module E W]
  (B : W →ₗ⋆[E] W →ₗ[E] E)

/-- The additive-to-multiplicative unipotent root subgroup homomorphism from the fixed field
`F := (starRingEnd E).eqLocusField (RingHom.id E)` into `specialUnitarySubgroup B`, built from
unitary transvections `τ_{v, c * a}` along an isotropic vector `v : W` with `a + star a = 0`. -/
noncomputable def unipotentTransvectionHom (hσne : starRingEnd E ≠ RingHom.id E) {ε : E}
    (hB : ∀ x y : W, star (B x y) = ε * B y x) (hε : star ε * ε = 1)
    {v : W} (hv : B v v = 0) {a : E} (ha : a + star a = 0) :
    Multiplicative ((starRingEnd E).eqLocusField (RingHom.id E)) →*
      specialUnitarySubgroup B :=
  let F := (starRingEnd E).eqLocusField (RingHom.id E)
  let s : Eˣ := (exists_unit_isSymm_smul (star_involutive (R := E)) hσne hB hε).choose
  let hs : ((s : E) • B).IsSymm :=
    (exists_unit_isSymm_smul (star_involutive (R := E)) hσne hB hε).choose_spec
  let hv' : ((s : E) • B) v v = 0 := by simp [hv]
  { toFun := fun c ↦
      ⟨unitaryTransvection ((s : E) • B) v ((Multiplicative.toAdd c : F) * a) hv', by
        have hcσ : starRingEnd E (Multiplicative.toAdd c : F) = (Multiplicative.toAdd c : F) :=
          (Multiplicative.toAdd c).2
        have hca : ((Multiplicative.toAdd c : F) : E) * a +
            starRingEnd E (((Multiplicative.toAdd c : F) : E) * a) = 0 := by
          rw [map_mul, hcσ, ← mul_add]; change _ * (a + star a) = 0; rw [ha, mul_zero]
        rw [mem_specialUnitarySubgroup_iff]
        refine ⟨?_, det_unitaryTransvection _ _ _ _⟩
        rw [← LinearMap.unitaryIsometrySubgroup_smul_unit B s,
          LinearMap.mem_unitaryIsometrySubgroup_iff]
        exact unitaryTransvection_isometry hs hv' hca⟩
    map_one' := by apply Subtype.ext; ext x; simp [unitaryTransvection_zero_right]
    map_mul' := fun c₁ c₂ ↦ by
      apply Subtype.ext; ext x
      change unitaryTransvection ((s : E) • B) v ((Multiplicative.toAdd (c₁ * c₂) : F) * a) hv' x =
        (unitaryTransvection ((s : E) • B) v ((Multiplicative.toAdd c₁ : F) * a) hv' *
          unitaryTransvection ((s : E) • B) v ((Multiplicative.toAdd c₂ : F) * a) hv') x
      rw [unitaryTransvection_mul, toAdd_mul, Subfield.coe_add, add_mul] }

/-- The unipotent root subgroup image of `unipotentTransvectionHom` in
`B.unitaryIsometrySubgroup`. -/
noncomputable def unipotentTransvectionSubgroup (hσne : starRingEnd E ≠ RingHom.id E) {ε : E}
    (hB : ∀ x y : W, star (B x y) = ε * B y x) (hε : star ε * ε = 1)
    {v : W} (hv : B v v = 0) {a : E} (ha : a + star a = 0) :
    Subgroup B.unitaryIsometrySubgroup :=
  ((Subgroup.inclusion (specialUnitarySubgroup_le_unitaryIsometrySubgroup B)).comp
    (unipotentTransvectionHom B hσne hB hε hv ha)).range

theorem unipotentTransvectionSubgroup_def (hσne : starRingEnd E ≠ RingHom.id E) {ε : E}
    (hB : ∀ x y : W, star (B x y) = ε * B y x) (hε : star ε * ε = 1)
    {v : W} (hv : B v v = 0) {a : E} (ha : a + star a = 0) :
    unipotentTransvectionSubgroup B hσne hB hε hv ha =
      ((Subgroup.inclusion (specialUnitarySubgroup_le_unitaryIsometrySubgroup B)).comp
        (unipotentTransvectionHom B hσne hB hε hv ha)).range := by
  unfold unipotentTransvectionSubgroup; rfl

theorem unipotentTransvectionHom_injective (hσne : starRingEnd E ≠ RingHom.id E) {ε : E}
    (hB : ∀ x y : W, star (B x y) = ε * B y x) (hε : star ε * ε = 1)
    (hnd : B.Nondegenerate) {v : W} (hv0 : v ≠ 0) (hv : B v v = 0) {a : E} (ha0 : a ≠ 0)
    (ha : a + star a = 0) :
    Function.Injective (unipotentTransvectionHom B hσne hB hε hv ha) := by
  rw [injective_iff_map_eq_one]; intro c hc
  apply Multiplicative.toAdd.injective; apply Subtype.ext
  let s : Eˣ := (exists_unit_isSymm_smul (star_involutive (R := E)) hσne hB hε).choose
  obtain ⟨w, hw⟩ : ∃ w : W, ((s : E) • B) v w ≠ 0 := by
    by_contra! h; exact hv0 (hnd.1 v fun w ↦ by simpa [s] using h w)
  have hvw := congrArg (fun g : specialUnitarySubgroup B ↦ (g : W ≃ₗ[E] W) w) hc
  dsimp only [unipotentTransvectionHom, MonoidHom.coe_mk, OneHom.coe_mk] at hvw
  change unitaryTransvection ((s : E) • B) v _ _ w = w at hvw
  rw [unitaryTransvection_apply, add_eq_left, smul_eq_zero] at hvw
  rcases hvw with hca0 | hv_eq
  · let c₀ : (starRingEnd E).eqLocusField (RingHom.id E) := Multiplicative.toAdd c
    have hzero : (c₀ : E) * (a * ((s : E) • B) v w) = 0 := by simpa [mul_assoc, c₀] using hca0
    exact (mul_eq_zero.mp hzero).resolve_right (mul_ne_zero ha0 hw)
  · exact absurd hv_eq hv0

theorem unipotentTransvectionHom_sub_id_sq_zero (hσne : starRingEnd E ≠ RingHom.id E) {ε : E}
    (hB : ∀ x y : W, star (B x y) = ε * B y x) (hε : star ε * ε = 1)
    {v : W} (hv : B v v = 0) {a : E} (ha : a + star a = 0)
    (c : Multiplicative ((starRingEnd E).eqLocusField (RingHom.id E))) :
    ((unipotentTransvectionHom B hσne hB hε hv ha c : W ≃ₗ[E] W).toLinearMap -
      (1 : Module.End E W)) ^ 2 = 0 := by
  let s : Eˣ := (exists_unit_isSymm_smul (star_involutive (R := E)) hσne hB hε).choose
  let hv' : ((s : E) • B) v v = 0 := by simp [hv]
  let c₀ : (starRingEnd E).eqLocusField (RingHom.id E) := Multiplicative.toAdd c
  have happly (x : W) :
      ((unipotentTransvectionHom B hσne hB hε hv ha c : W ≃ₗ[E] W).toLinearMap -
        (1 : Module.End E W)) x = ((c₀ : E) * a * ((s : E) • B) v x) • v := by
    change unitaryTransvection ((s : E) • B) v _ hv' x - x = _
    simp [unitaryTransvection_apply, c₀]
  apply LinearMap.ext; intro w
  change (((unipotentTransvectionHom B hσne hB hε hv ha c : W ≃ₗ[E] W).toLinearMap - 1)
    (((unipotentTransvectionHom B hσne hB hε hv ha c : W ≃ₗ[E] W).toLinearMap - 1) w)) = 0
  rw [happly w, happly, LinearMap.map_smul, smul_eq_mul, hv', mul_zero, mul_zero, zero_smul]

theorem unipotentTransvectionHom_apply_of_orthogonal (hσne : starRingEnd E ≠ RingHom.id E)
    {ε : E} (hB : ∀ x y : W, star (B x y) = ε * B y x) (hε : star ε * ε = 1)
    {v : W} (hv : B v v = 0) {a : E} (ha : a + star a = 0)
    (c : Multiplicative ((starRingEnd E).eqLocusField (RingHom.id E)))
    {x : W} (hx : B v x = 0) :
    (unipotentTransvectionHom B hσne hB hε hv ha c : W ≃ₗ[E] W) x = x := by
  dsimp only [unipotentTransvectionHom, MonoidHom.coe_mk, OneHom.coe_mk]
  rw [unitaryTransvection_apply]; simp [hx]

/-- **Boundary unipotent root stabilizer**: for every boundary Lagrangian `L` (`1 ≤ dim K₁(L)`) in
finite-dimensional `(W × W, doubledForm B)`, there exists an injective nontrivial homomorphism
`N : Multiplicative F →* specialUnitarySubgroup B` whose embedded image `(N c, 1)` fixes `L`
pointwise, satisfies `(g - 1)^2 = 0`, and whenever `L = x₀⁻¹ • W^∇` conjugates via
`x₀ * ι(N c, 1) * x₀⁻¹` into `siegelParabolic B hnd.2` with `det (siegelLeviProj _) = 1`. -/
theorem exists_nontrivial_unipotent_stabilizer_of_boundary_lagr [FiniteDimensional E W]
    (hσne : starRingEnd E ≠ RingHom.id E) {ε : E}
    (hB : ∀ x y : W, star (B x y) = ε * B y x) (hε : star ε * ε = 1) (hnd : B.Nondegenerate)
    {L : LagrSubmodule (doubledForm B)} (hbdy : 1 ≤ Module.finrank E (leftFactorProjLagr L)) :
    ∃ N : Multiplicative ((starRingEnd E).eqLocusField (RingHom.id E)) →*
        specialUnitarySubgroup B,
      Function.Injective N ∧
      N (Multiplicative.ofAdd 1) ≠ 1 ∧
      (∀ c, ((N c : W ≃ₗ[E] W).toLinearMap - (1 : Module.End E W)) ^ 2 = 0) ∧
      (∀ c (p : W × W), p ∈ L →
        (doubledIsometryEmbed B
          (Subgroup.inclusion (specialUnitarySubgroup_le_unitaryIsometrySubgroup B) (N c),
            1) : (W × W) ≃ₗ[E] (W × W)) p = p) ∧
      (∀ (x₀ : (doubledForm B).unitaryIsometrySubgroup),
        x₀⁻¹ • antiDiagLagr B hnd.2 = L → ∀ c,
          x₀ * doubledIsometryEmbed B
            (Subgroup.inclusion (specialUnitarySubgroup_le_unitaryIsometrySubgroup B)
              (N c), 1) * x₀⁻¹ ∈ siegelParabolic B hnd.2 ∧
          ∀ hmem : x₀ * doubledIsometryEmbed B
              (Subgroup.inclusion (specialUnitarySubgroup_le_unitaryIsometrySubgroup B)
                (N c), 1) * x₀⁻¹ ∈ siegelParabolic B hnd.2,
            (LinearEquiv.det (siegelLeviProj B hnd.2 ⟨_, hmem⟩) : E) = 1) := by
  have hne_bot : leftFactorProjLagr L ≠ ⊥ := fun h0 ↦ by rw [h0, finrank_bot] at hbdy; omega
  obtain ⟨v, hv_mem, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_bot
  have hvv : B v v = 0 :=
    Submodule.mem_orthogonalBilin.mp (isIsotropic_leftFactorProjLagr L hv_mem) v hv_mem
  obtain ⟨a, ha0, ha⟩ := exists_ne_zero_add_map_eq_zero (star_involutive (R := E)) hσne
  let N := unipotentTransvectionHom B hσne hB hε hvv ha
  have hN_inj := unipotentTransvectionHom_injective B hσne hB hε hnd hv0 hvv ha0 ha
  have h1_ne : (Multiplicative.ofAdd (1 : (starRingEnd E).eqLocusField (RingHom.id E))) ≠ 1 :=
    fun h ↦ one_ne_zero (congrArg Multiplicative.toAdd h)
  let ι := Subgroup.inclusion (specialUnitarySubgroup_le_unitaryIsometrySubgroup B)
  have hfix : ∀ c (p : W × W), p ∈ L →
      (doubledIsometryEmbed B (ι (N c), 1) : (W × W) ≃ₗ[E] (W × W)) p = p := by
    intro c ⟨x, y⟩ hp
    have hBx : B v x = 0 := by
      simpa [doubledForm_apply] using Submodule.mem_orthogonalBilin.mp (L.isIsotropic hp) (v, 0)
        hv_mem
    rw [doubledIsometryEmbed_apply]
    refine Prod.ext (unipotentTransvectionHom_apply_of_orthogonal B hσne hB hε hvv ha c hBx) rfl
  refine ⟨N, hN_inj, fun h ↦ h1_ne (hN_inj (h.trans (map_one N).symm)),
    unipotentTransvectionHom_sub_id_sq_zero B hσne hB hε hvv ha, hfix, ?_⟩
  intro x₀ hx₀ c
  have hstab : doubledIsometryEmbed B (ι (N c), 1) • L = L := by
    apply LagrSubmodule.ext; refine Submodule.eq_of_le_of_finrank_eq ?_ (by
      simp [LagrSubmodule.toSubmodule_smul, LinearEquiv.finrank_map_eq])
    rintro _ ⟨q, hq, rfl⟩
    change (doubledIsometryEmbed B (ι (N c), 1) : (W × W) ≃ₗ[E] (W × W)) q ∈ L.toSubmodule
    rw [hfix c q hq]; exact hq
  have hp_mem : x₀ * doubledIsometryEmbed B (ι (N c), 1) * x₀⁻¹ ∈ siegelParabolic B hnd.2 := by
    rw [mem_siegelParabolic_iff, mul_assoc, mul_smul, mul_smul, hx₀, hstab, ← hx₀, smul_inv_smul]
  refine ⟨hp_mem, fun hmem ↦ ?_⟩
  let g_emb := doubledIsometryEmbed B (ι (N c), 1)
  let P_conj := x₀ * g_emb * x₀⁻¹; let m := siegelLeviProj B hnd.2 ⟨P_conj, hmem⟩
  refine linearEquiv_det_eq_one_of_sub_id_sq_zero m ?_
  let G1 : Module.End E (W × W) := (g_emb : (W × W) ≃ₗ[E] (W × W)).toLinearMap - 1
  let Q1 : Module.End E (W × W) := (P_conj : (W × W) ≃ₗ[E] (W × W)).toLinearMap - 1
  let M1 : Module.End E W := m.toLinearMap - 1
  let Nc1 : Module.End E W := (N c : W ≃ₗ[E] W).toLinearMap - 1
  have hsq_emb : G1 ^ 2 = 0 := by
    apply LinearMap.ext; rintro ⟨x, y⟩
    have hsq1 : Nc1 ^ 2 = 0 := unipotentTransvectionHom_sub_id_sq_zero B hσne hB hε hvv ha c
    change G1 (G1 (x, y)) = 0
    have hfst : G1 (x, y) = (Nc1 x, 0) := by
      ext <;> simp [G1, Nc1, g_emb, doubledIsometryEmbed_apply, ι]
    have hfst2 : G1 (Nc1 x, 0) = ((Nc1 ^ 2 : Module.End E W) x, 0) := by
      rw [pow_two]; ext <;> simp [G1, Nc1, g_emb, doubledIsometryEmbed_apply, ι]
    rw [hfst, hfst2]; change ((Nc1 ^ 2 : Module.End E W) x, (0 : W)) = 0; rw [hsq1]; simp
  have hsq_P : Q1 ^ 2 = 0 := by
    have hconj : Q1 = (x₀ : (W × W) ≃ₗ[E] (W × W)).toLinearMap * G1 *
        (x₀⁻¹ : (W × W) ≃ₗ[E] (W × W)).toLinearMap := LinearMap.ext fun p ↦ by
      have hmul : (x₀ : (W × W) ≃ₗ[E] (W × W)) ((x₀⁻¹ : (W × W) ≃ₗ[E] (W × W)) p) = p :=
        (x₀ : (W × W) ≃ₗ[E] (W × W)).apply_symm_apply p
      change (P_conj : (W × W) ≃ₗ[E] (W × W)) p - p = (x₀ : (W × W) ≃ₗ[E] (W × W))
        ((g_emb : (W × W) ≃ₗ[E] (W × W)) ((x₀⁻¹ : (W × W) ≃ₗ[E] (W × W)) p) -
          (x₀⁻¹ : (W × W) ≃ₗ[E] (W × W)) p)
      rw [map_sub, hmul]; rfl
    have hid : (x₀⁻¹ : (W × W) ≃ₗ[E] (W × W)).toLinearMap *
        (x₀ : (W × W) ≃ₗ[E] (W × W)).toLinearMap = 1 := LinearMap.ext fun p ↦ by simp
    rw [hconj, pow_two]; simp only [mul_assoc]
    rw [← mul_assoc _ _ (G1 * _), hid, one_mul, ← mul_assoc G1, ← pow_two, hsq_emb, zero_mul,
      mul_zero]
  apply LinearMap.ext; intro w
  have hm_pair (y : W) : (P_conj : (W × W) ≃ₗ[E] (W × W)) (y, -y) = (m y, -m y) := by
    have hmem_anti : (P_conj : (W × W) ≃ₗ[E] (W × W)) (y, -y) ∈ antiDiagLagr B hnd.2 := by
      rw [← (mem_siegelParabolic_iff B hnd.2).mp hmem, LagrSubmodule.mem_smul_iff,
        LinearEquiv.symm_apply_apply]
      exact mem_antiDiagSubmodule_iff.mpr (neg_neg y).symm
    have hfst : ((P_conj : (W × W) ≃ₗ[E] (W × W)) (y, -y)).1 = m y := rfl
    exact Prod.ext hfst (by rw [← hfst, mem_antiDiagSubmodule_iff.mp hmem_anti, neg_neg])
  have hsq_apply : (Q1 ^ 2 : Module.End E (W × W)) (w, -w) = 0 := by rw [hsq_P]; rfl
  have hlhs : (Q1 ^ 2 : Module.End E (W × W)) (w, -w) =
      ((M1 ^ 2 : Module.End E W) w, -((M1 ^ 2 : Module.End E W) w)) := by
    rw [pow_two, mul_apply_eq_comp, pow_two, mul_apply_eq_comp]
    have hstep (y : W) : Q1 (y, -y) = (M1 y, -(M1 y)) := by
      change (P_conj : (W × W) ≃ₗ[E] (W × W)) (y, -y) - (y, -y) = (m y - y, -(m y - y))
      rw [hm_pair y]; ext <;> simp [sub_eq_add_neg, add_comm]
    rw [hstep w, hstep (M1 w)]
  rw [hlhs] at hsq_apply; exact congrArg Prod.fst hsq_apply

/-- **Algebraic cuspidal vanishing on boundary orbits**: if `x₀` represents a boundary
`(P_S, U(W) × U(W))`-orbit (`1 ≤ dim K₁(x₀⁻¹ • W^∇)`), `S` is a finite set of elements of the
fixed-field unipotent root subgroup `N` on which `φ : U(W) → R` has zero average
`∑ c ∈ S, φ (N c * g₁) = 0`, and `F : U(W_doubled) → M` is `P_S`-determinant-equivariant, then
the `N`-sum of the doubling pairing vanishes identically. -/
theorem cuspidal_finset_sum_zero_on_boundary [FiniteDimensional E W]
    {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (hσne : starRingEnd E ≠ RingHom.id E) {ε : E}
    (hB : ∀ x y : W, star (B x y) = ε * B y x) (hε : star ε * ε = 1) (hnd : B.Nondegenerate)
    (x₀ : (doubledForm B).unitaryIsometrySubgroup)
    (hbdy : 1 ≤ Module.finrank E (leftFactorProjLagr (x₀⁻¹ • antiDiagLagr B hnd.2))) :
    ∃ N : Multiplicative ((starRingEnd E).eqLocusField (RingHom.id E)) →*
        specialUnitarySubgroup B,
      Function.Injective N ∧
      ∀ (S : Finset (Multiplicative ((starRingEnd E).eqLocusField (RingHom.id E))))
        (χ : Eˣ →* R) (φ : B.unitaryIsometrySubgroup → R)
        (F : (doubledForm B).unitaryIsometrySubgroup → M),
        (∀ (p : siegelParabolic B hnd.2) (u : (doubledForm B).unitaryIsometrySubgroup),
          F (p.1 * u) = χ (LinearEquiv.det (siegelLeviProj B hnd.2 p)) • F u) →
        ∀ (g₁ g₂ : B.unitaryIsometrySubgroup),
        (∑ c ∈ S,
          φ (Subgroup.inclusion (specialUnitarySubgroup_le_unitaryIsometrySubgroup B) (N c) *
            g₁) = 0) →
        ∑ c ∈ S, φ (Subgroup.inclusion
            (specialUnitarySubgroup_le_unitaryIsometrySubgroup B) (N c) * g₁) •
          F (x₀ * doubledIsometryEmbed B
            (Subgroup.inclusion (specialUnitarySubgroup_le_unitaryIsometrySubgroup B)
              (N c) * g₁, g₂)) = 0 := by
  obtain ⟨N, hNinj, _, _, _, hconj⟩ :=
    exists_nontrivial_unipotent_stabilizer_of_boundary_lagr B hσne hB hε hnd hbdy
  let ι := Subgroup.inclusion (specialUnitarySubgroup_le_unitaryIsometrySubgroup B)
  refine ⟨N, hNinj, fun S χ φ F hF g₁ g₂ hcusp ↦ ?_⟩
  have hterm : ∀ c ∈ S,
      F (x₀ * doubledIsometryEmbed B (ι (N c) * g₁, g₂)) =
        F (x₀ * doubledIsometryEmbed B (g₁, g₂)) := fun c _ ↦ by
    let n_emb := doubledIsometryEmbed B (ι (N c), 1)
    have hsplit : doubledIsometryEmbed B (ι (N c) * g₁, g₂) =
        n_emb * doubledIsometryEmbed B (g₁, g₂) := by dsimp [n_emb]; rw [← map_mul]; simp
    have hassoc : x₀ * (n_emb * doubledIsometryEmbed B (g₁, g₂)) =
        (x₀ * n_emb * x₀⁻¹) * (x₀ * doubledIsometryEmbed B (g₁, g₂)) := by group
    obtain ⟨hp_mem, hdet⟩ := hconj x₀ rfl c
    have hdet_unit : LinearEquiv.det (siegelLeviProj B hnd.2 ⟨x₀ * n_emb * x₀⁻¹, hp_mem⟩) = 1 :=
      Units.ext (hdet hp_mem)
    rw [hsplit, hassoc]
    change F ((⟨x₀ * n_emb * x₀⁻¹, hp_mem⟩ : siegelParabolic B hnd.2).1 *
      (x₀ * doubledIsometryEmbed B (g₁, g₂))) = _
    rw [hF ⟨x₀ * n_emb * x₀⁻¹, hp_mem⟩, hdet_unit, map_one, one_smul]
  calc ∑ c ∈ S, φ (ι (N c) * g₁) • F (x₀ * doubledIsometryEmbed B (ι (N c) * g₁, g₂))
      = ∑ c ∈ S, φ (ι (N c) * g₁) • F (x₀ * doubledIsometryEmbed B (g₁, g₂)) :=
        Finset.sum_congr rfl fun c hc ↦ by rw [hterm c hc]
    _ = (∑ c ∈ S, φ (ι (N c) * g₁)) • F (x₀ * doubledIsometryEmbed B (g₁, g₂)) :=
        (Finset.sum_smul).symm
    _ = 0 := by rw [hcusp, zero_smul]

end BoundaryUnipotentStabilizers

/-! ### 4. Concrete Bruhat and Product-Orbit Witnesses (`n = 1, 2` over `ℚ(i)/ℚ`) -/

section ConcreteWitnesses

/-- Concrete Bruhat and product-orbit witnesses over `ℚ(i)/ℚ`:
1. Definite `n = 1` space has `wittIndex = 0` (`1` product orbit and `2` Siegel Bruhat cells).
2. Indefinite `n = 2` space `diag(1, -1)` has nonzero isotropic vector `![1, 1]`, a boundary
   Lagrangian with `1 ≤ finrank (leftFactorProjLagr L)`, a nontrivial unipotent root stabilizer
   fixing `L` pointwise, and `3` Siegel Bruhat cells. -/
private theorem exists_bruhat_orbit_witnesses :
    (∃ (_inst : Fact (¬ IsSquare (-1 : ℚ))),
      let E := QuadraticAlgebra ℚ (-1) 0
      let B₁ := matrixSesqForm (starRingEnd E) (1 : Matrix (Fin 1) (Fin 1) E)
      wittIndex B₁ = 0 ∧
      (∃ (hnd₁ : B₁.Nondegenerate),
        ∃ _e : DoubleCoset.Quotient
          (siegelParabolic B₁ hnd₁.2 : Set (doubledForm B₁).unitaryIsometrySubgroup)
          (siegelParabolic B₁ hnd₁.2 : Set (doubledForm B₁).unitaryIsometrySubgroup) ≃
            Fin 2, True)) ∧
    (∃ (_inst : Fact (¬ IsSquare (-1 : ℚ))),
      let E := QuadraticAlgebra ℚ (-1) 0
      let B₂ := matrixSesqForm (starRingEnd E)
        (Matrix.diagonal ![1, -1] : Matrix (Fin 2) (Fin 2) E)
      1 ≤ wittIndex B₂ ∧
      (∃ (hnd₂ : B₂.Nondegenerate),
        ∃ (L : LagrSubmodule (doubledForm B₂))
          (N : Multiplicative ((starRingEnd E).eqLocusField (RingHom.id E)) →*
            specialUnitarySubgroup B₂),
          1 ≤ Module.finrank E (leftFactorProjLagr L) ∧
          N (Multiplicative.ofAdd 1) ≠ 1 ∧
          (∀ c (p : (Fin 2 → E) × (Fin 2 → E)), p ∈ L →
            (doubledIsometryEmbed B₂ (Subgroup.inclusion
              (specialUnitarySubgroup_le_unitaryIsometrySubgroup B₂) (N c), 1) :
                _ ≃ₗ[E] _) p = p) ∧
          ∃ _e : DoubleCoset.Quotient
            (siegelParabolic B₂ hnd₂.2 : Set (doubledForm B₂).unitaryIsometrySubgroup)
            (siegelParabolic B₂ hnd₂.2 : Set (doubledForm B₂).unitaryIsometrySubgroup) ≃ Fin 3,
              True)) := by
  have instFact : Fact (¬ IsSquare (-1 : ℚ)) := ⟨fun ⟨r, hr⟩ ↦ by nlinarith [sq_nonneg r]⟩
  let _ : Fact (¬ IsSquare (-1 : ℚ)) := instFact
  let E := QuadraticAlgebra ℚ (-1) 0
  let inst2_qi : Invertible (2 : E) := invertibleOfNonzero two_ne_zero
  have hσne : starRingEnd E ≠ RingHom.id E :=
    starRingEnd_quadraticAlgebra_ne_id (Or.inl two_ne_zero)
  let B₁ := matrixSesqForm (starRingEnd E) (1 : Matrix (Fin 1) (Fin 1) E)
  have hB₁_herm : ∀ x y, star (B₁ x y) = (1 : E) * B₁ y x :=
    (epsilonHermitian_matrixSesqForm_iff (σ := starRingEnd E) (star_involutive (R := E))
      (1 : Matrix (Fin 1) (Fin 1) E) (1 : E)).mpr (by simp)
  have hw₁ : wittIndex B₁ = 0 := by
    refine Nat.le_zero.mp (csSup_le ⟨0, ⊥, Submodule.isIsotropic_bot B₁, finrank_bot _ _⟩ ?_)
    rintro r ⟨S, hS_iso, rfl⟩
    have hbot : S = ⊥ := by
      rw [eq_bot_iff]; intro v hv
      have hv0 : B₁ v v = 0 := Submodule.mem_orthogonalBilin.mp (hS_iso hv) v hv
      rw [matrixSesqForm_apply] at hv0
      simp only [Matrix.one_mulVec, dotProduct, Finset.univ_unique, Fin.default_eq_zero,
        Fin.isValue, Finset.sum_singleton, Function.comp_apply, starRingEnd_apply] at hv0
      have hre : (v 0).re * (v 0).re + (v 0).im * (v 0).im = 0 := by
        have h1 : (star (v 0) * v 0).re = 0 := by rw [hv0, QuadraticAlgebra.re_zero]
        rw [QuadraticAlgebra.re_mul, QuadraticAlgebra.re_star, QuadraticAlgebra.im_star] at h1
        linear_combination h1
      funext i; rw [Fin.eq_zero i, Pi.zero_apply]
      exact QuadraticAlgebra.ext
        (by rw [QuadraticAlgebra.re_zero]; nlinarith [hre, sq_nonneg (v 0).re, sq_nonneg (v 0).im])
        (by rw [QuadraticAlgebra.im_zero]; nlinarith [hre, sq_nonneg (v 0).re, sq_nonneg (v 0).im])
    rw [hbot, finrank_bot]
  let H₂ : Matrix (Fin 2) (Fin 2) E := Matrix.diagonal ![1, -1]
  let B₂ := matrixSesqForm (starRingEnd E) H₂
  have hB₂_herm : ∀ x y, star (B₂ x y) = (1 : E) * B₂ y x :=
    (epsilonHermitian_matrixSesqForm_iff (σ := starRingEnd E) (star_involutive (R := E))
      H₂ (1 : E)).mpr (by ext i j <;> fin_cases i <;> fin_cases j <;> simp [H₂])
  let v₀ : Fin 2 → E := ![1, 1]
  have hv₀_ne : v₀ ≠ 0 := fun h ↦ one_ne_zero (congrFun h 0)
  have hv₀_iso : B₂ v₀ v₀ = 0 := by
    simp [B₂, H₂, v₀, matrixSesqForm_apply, dotProduct, Matrix.mulVec_diagonal, Fin.sum_univ_two]
  let S₂ := E ∙ v₀
  have hS₂_iso : S₂.IsIsotropic B₂ := by
    rw [Submodule.isIsotropic_iff]; intro x hx y hy
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hx
    obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.mp hy
    change B₂ (b • v₀) (a • v₀) = 0
    rw [map_smul, map_smulₛₗ, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul, hv₀_iso, mul_zero,
      mul_zero]
  have hw₂ : 1 ≤ wittIndex B₂ :=
    (exists_isIsotropic_finrank_eq_iff B₂).mp ⟨S₂, hS₂_iso, finrank_span_singleton hv₀_ne⟩
  have hnd₁ : B₁.Nondegenerate :=
    (nondegenerate_matrixSesqForm_iff (σ := starRingEnd E) (1 : Matrix (Fin 1) (Fin 1) E)).mpr
      isUnit_one
  have hnd₂ : B₂.Nondegenerate :=
    (nondegenerate_matrixSesqForm_iff (σ := starRingEnd E) H₂).mpr
      (Matrix.isUnit_diagonal.mpr (Pi.isUnit_iff.mpr fun i ↦ by fin_cases i <;> simp))
  refine ⟨⟨instFact, hw₁, hnd₁, ?_⟩, ⟨instFact, hw₂, hnd₂, ?_⟩⟩
  · let e₁ := siegelBruhatDoubleCosetEquiv B₁ hσne hB₁_herm (by simp) hnd₁
    exact ⟨e₁.trans (finCongr (by rw [Module.finrank_fin_fun])), trivial⟩
  · let L₂ := lagrOfIsotropicSubmodule B₂ hB₂_herm (by simp) hnd₂ S₂ hS₂_iso
    have hbdy₂ : 1 ≤ Module.finrank E (leftFactorProjLagr L₂) := by
      rw [leftFactorProjLagr_lagrOfIsotropicSubmodule]; exact (finrank_span_singleton hv₀_ne).ge
    obtain ⟨N, _, hN1, _, hfix, _⟩ := exists_nontrivial_unipotent_stabilizer_of_boundary_lagr
      B₂ hσne hB₂_herm (by simp) hnd₂ hbdy₂
    let e₂ := siegelBruhatDoubleCosetEquiv B₂ hσne hB₂_herm (by simp) hnd₂
    exact ⟨L₂, N, hbdy₂, hN1, hfix, e₂.trans (finCongr (by rw [Module.finrank_fin_fun])), trivial⟩

end ConcreteWitnesses

end DoubledUnitary

end PaperLib
