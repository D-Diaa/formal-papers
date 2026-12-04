/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.LinearAlgebra.FiniteDimensional.SubspaceCount
public import PaperLib.RepresentationTheory.ClassicalGroups.DoubledUnitary.EpsilonWitt
public import PaperLib.RepresentationTheory.ClassicalGroups.DoubledUnitary.SiegelBruhatOrbits
public import Mathlib.Combinatorics.SimpleGraph.Metric

import Mathlib.Tactic.LinearCombination

/-!
# Doubled Unitary Bruhat Geometry and Self-Contained Dual Polar Cell Counts

This module develops characteristic-free complementary Lagrangians, the intrinsic Lagrangian dual
polar graph and its graph distance formula, exact Bruhat cell cardinalities over finite fields,
and Cauchy's $q$-binomial partition identity across all characteristics including $2$.

## Main definitions

* `PaperLib.DoubledUnitary.lagrDualPolarGraph`: intrinsic dual polar `SimpleGraph` on
  `LagrSubmodule B` joining distinct Lagrangians with codimension-`1` intersection.

## Main results

* `PaperLib.DoubledUnitary.exists_compl_lagr_of_lagr`: every Lagrangian submodule of a
  finite-dimensional nondegenerate $\varepsilon$-Hermitian space admits a complementary Lagrangian
  in all characteristics including `2`.
* `PaperLib.DoubledUnitary.lagrDualPolarGraph_def`,
  `PaperLib.DoubledUnitary.lagrDualPolarGraph_adj`,
  `PaperLib.DoubledUnitary.connected_lagrDualPolarGraph`,
  `PaperLib.DoubledUnitary.dist_lagrDualPolarGraph`,
  `PaperLib.DoubledUnitary.bruhatIntersectionDim_eq_finrank_sub_dist`: connectivity and exact
  graph distance $\mathrm{dist}(L_1, L_2) = d - \dim_E(L_1 \cap L_2)$.
* `PaperLib.DoubledUnitary.natCard_bruhatCell_eq`,
  `PaperLib.DoubledUnitary.natCard_lagrSubmodule_eq_sum_bruhatCells`,
  `PaperLib.DoubledUnitary.natCard_lagrSubmodule_eq_prod`: Bruhat cell counts
  $q_0^{(d-k)^2} \binom{d}{k}_{q_0^2}$ and total Lagrangian cardinality
  $\prod_{i=0}^{d-1} (q_0^{2i+1} + 1)$.

## References

* S. Gelbart, I. Piatetski-Shapiro, S. Rallis, *Explicit Constructions of Automorphic
  $L$-Functions*, Lecture Notes in Math. 1254, Springer, 1987.
* S. S. Kudla, S. Rallis, *A regularized Siegel–Weil formula: the first term identity*,
  Ann. of Math. (2) 140 (1994), 1–80.
* W. T. Gan, Y. Qiu, S. Takeda, *The regularized Siegel–Weil formula (the second term identity)
  and the Rallis inner product formula*, Invent. Math. 198 (2014), 739–831.
-/

public section

namespace PaperLib

open PaperLib

namespace DoubledUnitary

/-! ### 1. Characteristic-Free Complementary Lagrangian Existence -/

section ComplementaryLagrangian

/-- Every Lagrangian submodule `M` of a finite-dimensional nondegenerate `ε`-Hermitian space
`(V, B)` over `(E, starRingEnd E)` (`starRingEnd E ≠ id_E`, `star ε * ε = 1`) admits a
complementary Lagrangian submodule `N`, in all characteristics including `2`. -/
theorem exists_compl_lagr_of_lagr {E V : Type*} [Field E] [StarRing E] [AddCommGroup V]
    [Module E V] [FiniteDimensional E V] (hσne : starRingEnd E ≠ RingHom.id E)
    {B : V →ₗ⋆[E] V →ₗ[E] E} {ε : E} (hB : ∀ x y : V, star (B x y) = ε * B y x)
    (hε : star ε * ε = 1) (hnd : B.Nondegenerate) (M : LagrSubmodule B) :
    ∃ N : LagrSubmodule B, IsCompl M.toSubmodule N.toSubmodule := by
  obtain ⟨s, hs⟩ := exists_unit_isSymm_smul (star_involutive (R := E)) hσne hB hε
  let B' : V →ₗ⋆[E] V →ₗ[E] E := (s : E) • B
  have hB' : B'.IsSymm := hs
  have h2n : 2 * Module.finrank E M.toSubmodule = Module.finrank E V :=
    M.two_mul_finrank_eq hnd
  obtain ⟨P, hMP⟩ := Submodule.exists_isCompl M.toSubmodule
  have hdimP : Module.finrank E P = Module.finrank E M.toSubmodule := by
    have hsum := Submodule.finrank_sup_add_finrank_inf_eq M.toSubmodule P
    rw [hMP.sup_eq_top, hMP.inf_eq_bot, finrank_top, finrank_bot, add_zero] at hsum
    omega
  let bM : Module.Basis (Fin (Module.finrank E M.toSubmodule)) E M.toSubmodule :=
    Module.finBasis E M.toSubmodule
  let m : Fin (Module.finrank E M.toSubmodule) → V := fun i ↦ (bM i : V)
  let ψ : P →ₗ[E] (Fin (Module.finrank E M.toSubmodule) → E) :=
    { toFun := fun p i ↦ B' (m i) (p : V)
      map_add' := fun p q ↦ funext fun i ↦ map_add (B' (m i)) (p : V) (q : V)
      map_smul' := fun c p ↦ funext fun i ↦ by
        simp only [SetLike.val_smul, map_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply] }
  have hψ_inj : Function.Injective ψ := by
    rw [injective_iff_map_eq_zero]
    intro p hp
    have horth : (p : V) ∈ M.toSubmodule.orthogonalBilin B' := by
      rw [Submodule.mem_orthogonalBilin]
      intro x hx
      let x' : M.toSubmodule := ⟨x, hx⟩
      have hx' : x = ∑ i, bM.repr x' i • m i :=
        (congrArg Subtype.val (bM.sum_repr x').symm).trans (by rw [Submodule.coe_sum]; rfl)
      rw [hx', map_sum, LinearMap.sum_apply]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [map_smulₛₗ, LinearMap.smul_apply, smul_eq_mul, show B' (m i) (p : V) =
        0 from congrFun hp i,
        mul_zero]
    rw [Submodule.orthogonalBilin_smul_unit B s M.toSubmodule, M.orthogonalBilin_eq] at horth
    have hbot : (p : V) ∈ M.toSubmodule ⊓ P := ⟨horth, p.2⟩
    rw [hMP.inf_eq_bot, Submodule.mem_bot] at hbot
    exact Subtype.ext hbot
  have hψ_surj : Function.Surjective ψ :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (hdimP.trans (Module.finrank_fin_fun E).symm)).mp hψ_inj
  let eP : P ≃ₗ[E] (Fin (Module.finrank E M.toSubmodule) → E) :=
    LinearEquiv.ofBijective ψ ⟨hψ_inj, hψ_surj⟩
  let w : Fin (Module.finrank E M.toSubmodule) → V := fun j ↦ (eP.symm (Pi.single j 1) : V)
  have hmw : ∀ i j, B' (m i) (w j) = if i = j then 1 else 0 := fun i j ↦ by
    have hev : ψ (eP.symm (Pi.single j 1)) = Pi.single j 1 := eP.apply_symm_apply (Pi.single j 1)
    simpa [ψ, w, Pi.single_apply, eq_comm] using congrFun hev i
  have hwm : ∀ i j, B' (w i) (m j) = if j = i then 1 else 0 := fun i j ↦ by
    rw [← star_star (B' (w i) (m j)), ← starRingEnd_apply (B' (w i) (m j)), hB'.eq, hmw j i]
    split_ifs <;> simp
  let A : Fin (Module.finrank E M.toSubmodule) → Fin (Module.finrank E M.toSubmodule) → E :=
    fun i j ↦ B' (w i) (w j)
  have hA_symm : ∀ i j, starRingEnd E (A i j) = A j i := fun i j ↦ hB'.eq (w i) (w j)
  obtain ⟨t, ht⟩ := exists_add_map_eq_one_of_involutive (star_involutive (R := E)) hσne
  let C : Fin (Module.finrank E M.toSubmodule) → Fin (Module.finrank E M.toSubmodule) → E :=
    fun i j ↦ if i < j then -A i j else if i = j then -t * A i i else 0
  let w' : Fin (Module.finrank E M.toSubmodule) → V := fun j ↦ w j + ∑ k, C k j • m k
  have hmm : ∀ i j, B' (m i) (m j) = 0 := fun i j ↦
    (Submodule.isIsotropic_smul_unit_iff B s M.toSubmodule).mpr M.isIsotropic (bM j).2 (m i)
      (bM i).2
  have hw'w' : ∀ i j, B' (w' i) (w' j) = 0 := fun i j ↦ by
    have hw_sum : ∀ (u : V) (j : Fin (Module.finrank E M.toSubmodule)),
        B' u (w' j) = B' u (w j) + ∑ k, C k j * B' u (m k) := fun u j ↦ by
      simp only [w', map_add, map_sum, map_smul, smul_eq_mul]
    rw [hw_sum (w' i) j]
    have h1 : B' (w' i) (w j) = B' (w i) (w j) + ∑ k, starRingEnd E (C k i) * B' (m k) (w j) := by
      simp only [w', map_add, map_sum, LinearMap.sum_apply, LinearMap.add_apply,
        map_smulₛₗ, LinearMap.smul_apply, smul_eq_mul]
    have h2 : ∀ k, B' (w' i) (m k) = B' (w i) (m k) := fun k ↦ by
      simp only [w', map_add, map_sum, LinearMap.sum_apply, LinearMap.add_apply,
        map_smulₛₗ, LinearMap.smul_apply, smul_eq_mul]
      rw [Finset.sum_eq_zero (fun l _ ↦ by rw [hmm l k, mul_zero]), add_zero]
    rw [h1]
    simp_rw [h2, hwm, hmw, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true]
    have hadd : A i j + C i j + starRingEnd E (C j i) = 0 := by
      rcases lt_trichotomy i j with hij | rfl | hji
      · have hnot1 : ¬ j < i := not_lt.mpr hij.le
        have hnot2 : j ≠ i := hij.ne'
        simp only [C, hij, ite_true, hnot1, ite_false, hnot2, map_zero]; ring
      · have hnot : ¬ i < i := lt_irrefl i
        simp only [C, hnot, ite_false, ite_true, map_mul, map_neg, hA_symm i i]
        linear_combination -(A i i) * ht
      · have hnot1 : ¬ i < j := not_lt.mpr hji.le
        have hnot2 : i ≠ j := hji.ne'
        simp only [C, hnot1, ite_false, hnot2, hji, ite_true, map_neg, hA_symm j i]; ring
    simpa [A, add_assoc, add_comm (C i j)] using hadd
  let N : Submodule E V := Submodule.span E (Set.range w')
  have hN_iso : N.IsIsotropic B' := by
    intro u hu v hv
    rw [Submodule.mem_span_range_iff_exists_fun] at hu hv
    obtain ⟨cu, rfl⟩ := hu
    obtain ⟨cv, rfl⟩ := hv
    simp only [map_sum, LinearMap.sum_apply, map_smulₛₗ, LinearMap.smul_apply,
      RingHom.id_apply, smul_eq_mul]
    exact Finset.sum_eq_zero fun i _ ↦ mul_eq_zero_of_right _ <|
      Finset.sum_eq_zero fun j _ ↦ by rw [hw'w', mul_zero]
  have hsup : M.toSubmodule ⊔ N = ⊤ := by
    rw [eq_top_iff, ← hMP.sup_eq_top]
    refine sup_le le_sup_left ?_
    intro p hp
    let c := eP ⟨p, hp⟩
    have hp_eq : p = ∑ j, c j • w j := by
      have hpc : (⟨p, hp⟩ : P) = ∑ j, c j • eP.symm (Pi.single j 1) := by
        apply eP.injective
        rw [map_sum]
        simp_rw [map_smul, eP.apply_symm_apply]
        ext i
        simp [c, Finset.sum_apply, Pi.single_apply]
      exact (congrArg Subtype.val hpc).trans (by rw [Submodule.coe_sum]; rfl)
    rw [hp_eq]
    refine Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ ?_
    have hw_eq : w j = (-∑ k, C k j • m k) + w' j := by simp [w']
    rw [hw_eq]
    refine Submodule.add_mem_sup (Submodule.neg_mem _ (Submodule.sum_mem _ fun k _ ↦ ?_))
      (Submodule.subset_span ⟨j, rfl⟩)
    exact Submodule.smul_mem _ _ (bM k).2
  have hdimN_le : Module.finrank E N ≤ Module.finrank E M.toSubmodule := by
    classical
    calc Module.finrank E N ≤ (Set.range w').toFinset.card := finrank_span_le_card (Set.range w')
      _ = (Finset.univ.image w').card := by rw [Set.toFinset_range]
      _ ≤ (Finset.univ : Finset (Fin (Module.finrank E M.toSubmodule))).card :=
        Finset.card_image_le
      _ = Module.finrank E M.toSubmodule := Finset.card_fin _
  have hdimN_ge : Module.finrank E M.toSubmodule ≤ Module.finrank E N := by
    have hmod := Submodule.finrank_sup_add_finrank_inf_eq M.toSubmodule N
    rw [hsup, finrank_top] at hmod
    omega
  have hdimN : Module.finrank E N = Module.finrank E M.toSubmodule := le_antisymm hdimN_le hdimN_ge
  have hinf : M.toSubmodule ⊓ N = ⊥ := by
    have hmod := Submodule.finrank_sup_add_finrank_inf_eq M.toSubmodule N
    rw [hsup, finrank_top, hdimN] at hmod
    exact Submodule.finrank_eq_zero.mp (by omega)
  have hN_lagr : IsSesqLagrangian B N := by
    have hN_isoB : N.IsIsotropic B := (Submodule.isIsotropic_smul_unit_iff B s N).mp hN_iso
    exact (isSesqLagrangian_iff_isotropic_and_two_mul_finrank hnd N).mpr ⟨hN_isoB, by omega⟩
  exact ⟨⟨N, hN_lagr⟩, ⟨disjoint_iff.mpr hinf, codisjoint_iff.mpr hsup⟩⟩

end ComplementaryLagrangian

/-! ### 2. Intrinsic Lagrangian Dual Polar Graph and Graph Distance -/

section LagrDualPolarGraph

/-- The dual polar graph on `LagrSubmodule B`, joining distinct Lagrangians `L₁ ≠ L₂` whose
intersection has codimension `1` (`bruhatIntersectionDim L₁ L₂ + 1 = finrank E V / 2`). -/
@[expose]
def lagrDualPolarGraph {E V : Type*} [Field E] [AddCommGroup V] [Module E V]
    {σ : E →+* E} (B : V →ₛₗ[σ] V →ₗ[E] E) : SimpleGraph (LagrSubmodule B) where
  Adj L₁ L₂ := L₁ ≠ L₂ ∧ bruhatIntersectionDim L₁ L₂ + 1 = Module.finrank E V / 2
  symm := ⟨fun {_ _} h ↦ ⟨h.1.symm, by
    rw [bruhatIntersectionDim_def, inf_comm, ← bruhatIntersectionDim_def]
    exact h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Definitional expansion of `DoubledUnitary.lagrDualPolarGraph`. -/
theorem lagrDualPolarGraph_def {E V : Type*} [Field E] [AddCommGroup V] [Module E V]
    {σ : E →+* E} (B : V →ₛₗ[σ] V →ₗ[E] E) :
    lagrDualPolarGraph B =
      { Adj := fun L₁ L₂ ↦
          L₁ ≠ L₂ ∧ bruhatIntersectionDim L₁ L₂ + 1 = Module.finrank E V / 2
        symm := ⟨fun {_ _} h ↦ ⟨h.1.symm, by
          rw [bruhatIntersectionDim_def, inf_comm, ← bruhatIntersectionDim_def]
          exact h.2⟩⟩
        loopless := ⟨fun _ h ↦ h.1 rfl⟩ } := rfl

/-- Adjacency in `DoubledUnitary.lagrDualPolarGraph B`. -/
@[simp, grind =]
theorem lagrDualPolarGraph_adj {E V : Type*} [Field E] [AddCommGroup V] [Module E V]
    {σ : E →+* E} (B : V →ₛₗ[σ] V →ₗ[E] E) (L₁ L₂ : LagrSubmodule B) :
    (lagrDualPolarGraph B).Adj L₁ L₂ ↔
      L₁ ≠ L₂ ∧ bruhatIntersectionDim L₁ L₂ + 1 = Module.finrank E V / 2 := Iff.rfl

private lemma finrank_lagr_eq_half {E V : Type*} [Field E] [StarRing E] [AddCommGroup V]
    [Module E V] [FiniteDimensional E V] {B : V →ₗ⋆[E] V →ₗ[E] E} (hnd : B.Nondegenerate)
    (L : LagrSubmodule B) :
    Module.finrank E L.toSubmodule = Module.finrank E V / 2 := by
  have h2 := L.two_mul_finrank_eq hnd
  omega

private lemma exists_adj_lagr_step {E V : Type*} [Field E] [StarRing E] [AddCommGroup V]
    [Module E V] [FiniteDimensional E V] {B : V →ₗ⋆[E] V →ₗ[E] E} {ε : E}
    (hB : ∀ x y : V, star (B x y) = ε * B y x) (hε : star ε * ε = 1) (hnd : B.Nondegenerate)
    {L₁ L₂ : LagrSubmodule B} (hne : L₁ ≠ L₂) :
    ∃ L' : LagrSubmodule B,
      (lagrDualPolarGraph B).Adj L₁ L' ∧
        bruhatIntersectionDim L' L₂ = bruhatIntersectionDim L₁ L₂ + 1 := by
  have hdim12 : Module.finrank E L₂.toSubmodule = Module.finrank E L₁.toSubmodule := by
    rw [finrank_lagr_eq_half hnd L₂, finrank_lagr_eq_half hnd L₁]
  have hv_ex : ∃ v : V, v ∈ L₂.toSubmodule ∧ v ∉ L₁.toSubmodule := by
    by_contra hno
    push Not at hno
    exact hne (LagrSubmodule.ext
      (Submodule.eq_of_le_of_finrank_eq (show L₂.toSubmodule ≤
        L₁.toSubmodule from fun _ h ↦ hno _ h)
        hdim12).symm)
  obtain ⟨v, hv2, hv1⟩ := hv_ex
  have hv0 : v ≠ 0 := fun h0 ↦ hv1 (h0 ▸ L₁.toSubmodule.zero_mem)
  let φ : L₁.toSubmodule →ₗ[E] E := (B v).comp L₁.toSubmodule.subtype
  have hrefl : ∀ x y : V, B x y = 0 ↔ B y x = 0 := fun x y ↦
    ⟨(isRefl_of_epsilonHermitian hB hε).eq_zero, (isRefl_of_epsilonHermitian hB hε).eq_zero⟩
  have hφ_ne : φ ≠ 0 := by
    intro h0
    have horth : v ∈ L₁.toSubmodule.orthogonalBilin B := by
      rw [Submodule.mem_orthogonalBilin]
      intro x hx
      exact (hrefl v x).mp (congrArg (fun f : L₁.toSubmodule →ₗ[E] E ↦ f ⟨x, hx⟩) h0)
    rw [L₁.orthogonalBilin_eq] at horth
    exact hv1 horth
  have hrange_dim : Module.finrank E (LinearMap.range φ) = 1 := by
    obtain ⟨x, hx⟩ := DFunLike.ne_iff.mp hφ_ne
    have : Nontrivial (LinearMap.range φ) :=
      ⟨⟨⟨φ x, LinearMap.mem_range_self φ x⟩, 0, fun h ↦ hx (congrArg Subtype.val h)⟩⟩
    have hpos : 0 < Module.finrank E (LinearMap.range φ) := Module.finrank_pos
    have hle : Module.finrank E (LinearMap.range φ) ≤ 1 := by
      calc Module.finrank E (LinearMap.range φ) ≤ Module.finrank E E :=
          Submodule.finrank_le _
        _ = 1 := Module.finrank_self E
    omega
  let H : Submodule E V := (LinearMap.ker φ).map L₁.toSubmodule.subtype
  have hHL₁ : H ≤ L₁.toSubmodule := Submodule.map_subtype_le L₁.toSubmodule (LinearMap.ker φ)
  have hH_dim : Module.finrank E H + 1 = Module.finrank E L₁.toSubmodule := by
    have hker : Module.finrank E H = Module.finrank E (LinearMap.ker φ) :=
      ((LinearMap.ker φ).equivMapOfInjective L₁.toSubmodule.subtype
        Subtype.coe_injective).symm.finrank_eq
    have hrn := LinearMap.finrank_range_add_finrank_ker φ
    omega
  have hHv : ∀ h ∈ H, B v h = 0 ∧ B h v = 0 := by
    rintro h ⟨x, hx, rfl⟩
    have h0 : B v (x : V) = 0 := hx
    exact ⟨h0, (hrefl v x).mp h0⟩
  have hinf_le_H : L₁.toSubmodule ⊓ L₂.toSubmodule ≤ H := by
    rintro x ⟨hx1, hx2⟩
    refine ⟨⟨x, hx1⟩, ?_, rfl⟩
    change B v x = 0
    exact L₂.isIsotropic hx2 v hv2
  have hHL₂ : H ⊓ L₂.toSubmodule = L₁.toSubmodule ⊓ L₂.toSubmodule :=
    le_antisymm (inf_le_inf_right L₂.toSubmodule hHL₁) (le_inf hinf_le_H inf_le_right)
  let L'sub : Submodule E V := H ⊔ (E ∙ v)
  have hL'_iso : L'sub.IsIsotropic B := by
    intro a ha b hb
    rcases Submodule.mem_sup.mp ha with ⟨h₁, hh₁, c₁, hc₁, rfl⟩
    rcases Submodule.mem_sup.mp hb with ⟨h₂, hh₂, c₂, hc₂, rfl⟩
    rw [Submodule.mem_span_singleton] at hc₁ hc₂
    rcases hc₁ with ⟨r₁, rfl⟩
    rcases hc₂ with ⟨r₂, rfl⟩
    have h12 : B h₂ h₁ = 0 := L₁.isIsotropic (hHL₁ hh₁) h₂ (hHL₁ hh₂)
    have hvv : B v v = 0 := L₂.isIsotropic hv2 v hv2
    simp only [map_add, LinearMap.add_apply, map_smulₛₗ, LinearMap.smul_apply, smul_eq_mul,
      RingHom.id_apply, h12, (hHv h₁ hh₁).1, (hHv h₂ hh₂).2, hvv, mul_zero, add_zero]
  have hH_disj : H ⊓ (E ∙ v) = ⊥ := by
    rw [eq_bot_iff]
    rintro x ⟨hxH, hxv⟩
    change x ∈ E ∙ v at hxv
    rw [Submodule.mem_span_singleton] at hxv
    rcases hxv with ⟨c, rfl⟩
    by_cases hc : c = 0
    · simp [hc]
    · exfalso
      apply hv1
      have hcv : c⁻¹ • (c • v) ∈ L₁.toSubmodule := L₁.toSubmodule.smul_mem c⁻¹ (hHL₁ hxH)
      simpa [inv_smul_smul₀ hc] using hcv
  have hL'_dim : Module.finrank E L'sub = Module.finrank E L₁.toSubmodule := by
    have hmod := Submodule.finrank_sup_add_finrank_inf_eq H (E ∙ v)
    rw [hH_disj, finrank_bot, add_zero, finrank_span_singleton hv0] at hmod
    dsimp only [L'sub]
    omega
  have hL'_lagr : IsSesqLagrangian B L'sub :=
    (isSesqLagrangian_iff_isotropic_and_two_mul_finrank hnd L'sub).mpr
      ⟨hL'_iso, by rw [hL'_dim]; exact L₁.two_mul_finrank_eq hnd⟩
  let L' : LagrSubmodule B := ⟨L'sub, hL'_lagr⟩
  have hne' : L₁ ≠ L' := by
    intro heq
    apply hv1
    rw [heq]
    exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self v)
  have hL'L₁ : L'sub ⊓ L₁.toSubmodule = H := by
    have hnot : v ∉ H ⊔ L₁.toSubmodule := by
      rwa [sup_eq_right.mpr hHL₁]
    simpa [L'sub, inf_eq_left.mpr hHL₁] using
      Submodule.sup_span_singleton_inf_eq_of_notMem_sup hnot
  have hadj : (lagrDualPolarGraph B).Adj L₁ L' := by
    refine ⟨hne', ?_⟩
    rw [bruhatIntersectionDim_def, show L'.toSubmodule = L'sub from rfl, hL'L₁,
      ← finrank_lagr_eq_half hnd L₁]
    exact hH_dim
  have hL'L₂ : L'sub ⊓ L₂.toSubmodule = (L₁.toSubmodule ⊓ L₂.toSubmodule) ⊔ (E ∙ v) := by
    have hvle : E ∙ v ≤ L₂.toSubmodule := Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hv2)
    refine le_antisymm ?_ (sup_le (le_inf (le_sup_left.trans' (hinf_le_H.trans le_rfl))
      inf_le_right) (le_inf le_sup_right hvle))
    rintro x ⟨hx, hx2⟩
    rcases Submodule.mem_sup.mp hx with ⟨h, hh, y, hy, rfl⟩
    refine Submodule.add_mem_sup ⟨hHL₁ hh, ?_⟩ hy
    have hsub : (h + y) - y ∈ L₂.toSubmodule := L₂.toSubmodule.sub_mem hx2 (hvle hy)
    simpa using hsub
  have hdisj12 : (L₁.toSubmodule ⊓ L₂.toSubmodule) ⊓ (E ∙ v) = ⊥ := by
    rw [eq_bot_iff]
    rintro x ⟨⟨hx1, _⟩, hxv⟩
    change x ∈ E ∙ v at hxv
    rw [Submodule.mem_span_singleton] at hxv
    rcases hxv with ⟨c, rfl⟩
    by_cases hc : c = 0
    · simp [hc]
    · exfalso
      apply hv1
      simpa [inv_smul_smul₀ hc] using L₁.toSubmodule.smul_mem c⁻¹ hx1
  refine ⟨L', hadj, ?_⟩
  rw [bruhatIntersectionDim_def, bruhatIntersectionDim_def, inf_comm L₂.toSubmodule L'.toSubmodule,
    show L'.toSubmodule = L'sub from rfl, hL'L₂, inf_comm L₂.toSubmodule L₁.toSubmodule]
  have hmod := Submodule.finrank_sup_add_finrank_inf_eq (L₁.toSubmodule ⊓ L₂.toSubmodule) (E ∙ v)
  rw [hdisj12, finrank_bot, add_zero, finrank_span_singleton hv0] at hmod
  exact hmod

private lemma exists_walk_le_of_sub {E V : Type*} [Field E] [StarRing E] [AddCommGroup V]
    [Module E V] [FiniteDimensional E V] {B : V →ₗ⋆[E] V →ₗ[E] E} {ε : E}
    (hB : ∀ x y : V, star (B x y) = ε * B y x) (hε : star ε * ε = 1) (hnd : B.Nondegenerate) :
    ∀ (k : ℕ) (L₁ L₂ : LagrSubmodule B),
      Module.finrank E L₁.toSubmodule - bruhatIntersectionDim L₁ L₂ = k →
        ∃ w : (lagrDualPolarGraph B).Walk L₁ L₂, w.length ≤ k := by
  intro k
  induction k with
  | zero =>
    intro L₁ L₂ hk
    have hle : Module.finrank E L₁.toSubmodule ≤ bruhatIntersectionDim L₁ L₂ := by omega
    rw [bruhatIntersectionDim_def] at hle
    have hle_sub : Module.finrank E ↥(L₂.toSubmodule ⊓ L₁.toSubmodule) ≤
        Module.finrank E L₁.toSubmodule := Submodule.finrank_mono inf_le_right
    have heq1 : L₂.toSubmodule ⊓ L₁.toSubmodule = L₁.toSubmodule :=
      Submodule.eq_of_le_of_finrank_eq inf_le_right (le_antisymm hle_sub hle)
    have heq2 : L₂.toSubmodule ⊓ L₁.toSubmodule = L₂.toSubmodule := by
      apply Submodule.eq_of_le_of_finrank_eq inf_le_left
      rw [finrank_lagr_eq_half hnd L₂]
      have hdim1 := finrank_lagr_eq_half hnd L₁
      omega
    have hL : L₁ = L₂ := LagrSubmodule.ext (heq1.symm.trans heq2)
    subst hL
    exact ⟨.nil, by simp⟩
  | succ k ih =>
    intro L₁ L₂ hk
    have hne : L₁ ≠ L₂ := by
      intro hL
      subst hL
      rw [bruhatIntersectionDim_self] at hk
      omega
    obtain ⟨L', hadj, hstep⟩ := exists_adj_lagr_step hB hε hnd hne
    have hdimL' : Module.finrank E L'.toSubmodule = Module.finrank E L₁.toSubmodule := by
      rw [finrank_lagr_eq_half hnd L', finrank_lagr_eq_half hnd L₁]
    have hk' : Module.finrank E L'.toSubmodule - bruhatIntersectionDim L' L₂ = k := by omega
    obtain ⟨w', hw'⟩ := ih L' L₂ hk'
    exact ⟨.cons hadj w', by rw [SimpleGraph.Walk.length_cons]; omega⟩

private lemma finrank_sub_bruhat_le_walk_length {E V : Type*} [Field E] [StarRing E]
    [AddCommGroup V] [Module E V] [FiniteDimensional E V] {B : V →ₗ⋆[E] V →ₗ[E] E}
    (hnd : B.Nondegenerate) :
    ∀ {L₁ L₂ : LagrSubmodule B} (w : (lagrDualPolarGraph B).Walk L₁ L₂),
      Module.finrank E L₁.toSubmodule - bruhatIntersectionDim L₁ L₂ ≤ w.length
  | L₁, _, .nil => by simp [bruhatIntersectionDim_self]
  | L₁, L₂, .cons (v := M) hadj w => by
    have ih := finrank_sub_bruhat_le_walk_length hnd w
    have hdimL₁ : Module.finrank E L₁.toSubmodule = Module.finrank E V / 2 :=
      finrank_lagr_eq_half hnd L₁
    have hdimM : Module.finrank E M.toSubmodule = Module.finrank E V / 2 :=
      finrank_lagr_eq_half hnd M
    have hstep : bruhatIntersectionDim L₁ M + 1 = Module.finrank E V / 2 := hadj.2
    have hmod := Submodule.finrank_sup_add_finrank_inf_eq
      (L₂.toSubmodule ⊓ M.toSubmodule) (M.toSubmodule ⊓ L₁.toSubmodule)
    have hsup_le : Module.finrank E ↥((L₂.toSubmodule ⊓ M.toSubmodule) ⊔
        (M.toSubmodule ⊓ L₁.toSubmodule)) ≤ Module.finrank E M.toSubmodule :=
      Submodule.finrank_mono (sup_le inf_le_right inf_le_left)
    have hinf_le : Module.finrank E ↥((L₂.toSubmodule ⊓ M.toSubmodule) ⊓
        (M.toSubmodule ⊓ L₁.toSubmodule)) ≤ Module.finrank E ↥(L₂.toSubmodule ⊓ L₁.toSubmodule) :=
      Submodule.finrank_mono fun x hx ↦ ⟨hx.1.1, hx.2.2⟩
    have hML₁ : Module.finrank E ↥(M.toSubmodule ⊓ L₁.toSubmodule) =
        bruhatIntersectionDim L₁ M := by rw [bruhatIntersectionDim_def]
    have hL₁L₂ : Module.finrank E ↥(L₂.toSubmodule ⊓ L₁.toSubmodule) =
        bruhatIntersectionDim L₁ L₂ := by rw [bruhatIntersectionDim_def]
    have hML₂ : Module.finrank E ↥(L₂.toSubmodule ⊓ M.toSubmodule) =
        bruhatIntersectionDim M L₂ := by rw [bruhatIntersectionDim_def]
    rw [SimpleGraph.Walk.length_cons]
    omega

/-- In any finite-dimensional nondegenerate `ε`-Hermitian space with `star ε * ε = 1` and at least
one Lagrangian, the intrinsic Lagrangian dual polar graph `DoubledUnitary.lagrDualPolarGraph B`
is connected. -/
theorem connected_lagrDualPolarGraph {E V : Type*} [Field E] [StarRing E] [AddCommGroup V]
    [Module E V] [FiniteDimensional E V] {B : V →ₗ⋆[E] V →ₗ[E] E} {ε : E}
    (hB : ∀ x y : V, star (B x y) = ε * B y x) (hε : star ε * ε = 1) (hnd : B.Nondegenerate)
    [Nonempty (LagrSubmodule B)] :
    (lagrDualPolarGraph B).Connected := by
  refine ⟨fun L₁ L₂ ↦ ?_⟩
  obtain ⟨w, _⟩ := exists_walk_le_of_sub hB hε hnd
    (Module.finrank E L₁.toSubmodule - bruhatIntersectionDim L₁ L₂) L₁ L₂ rfl
  exact ⟨w⟩

/-- Graph distance in `DoubledUnitary.lagrDualPolarGraph B` equals the codimension of the
intersection: `dist L₁ L₂ = finrank E L₁ - bruhatIntersectionDim L₁ L₂`. -/
theorem dist_lagrDualPolarGraph {E V : Type*} [Field E] [StarRing E] [AddCommGroup V]
    [Module E V] [FiniteDimensional E V] {B : V →ₗ⋆[E] V →ₗ[E] E} {ε : E}
    (hB : ∀ x y : V, star (B x y) = ε * B y x) (hε : star ε * ε = 1) (hnd : B.Nondegenerate)
    (L₁ L₂ : LagrSubmodule B) :
    (lagrDualPolarGraph B).dist L₁ L₂ =
      Module.finrank E L₁.toSubmodule - bruhatIntersectionDim L₁ L₂ := by
  obtain ⟨w, hw⟩ := exists_walk_le_of_sub hB hε hnd
    (Module.finrank E L₁.toSubmodule - bruhatIntersectionDim L₁ L₂) L₁ L₂ rfl
  have hle : (lagrDualPolarGraph B).dist L₁ L₂ ≤ w.length := SimpleGraph.dist_le w
  have hreach : (lagrDualPolarGraph B).Reachable L₁ L₂ := ⟨w⟩
  obtain ⟨w₀, hw₀⟩ := hreach.exists_walk_length_eq_dist
  have hge := finrank_sub_bruhat_le_walk_length hnd w₀
  omega

/-- Dual form of the graph distance identity: `bruhatIntersectionDim L₁ L₂ = finrank E L₁ - dist
L₁ L₂`. -/
theorem bruhatIntersectionDim_eq_finrank_sub_dist {E V : Type*} [Field E] [StarRing E]
    [AddCommGroup V] [Module E V] [FiniteDimensional E V] {B : V →ₗ⋆[E] V →ₗ[E] E} {ε : E}
    (hB : ∀ x y : V, star (B x y) = ε * B y x) (hε : star ε * ε = 1) (hnd : B.Nondegenerate)
    (L₁ L₂ : LagrSubmodule B) :
    bruhatIntersectionDim L₁ L₂ =
      Module.finrank E L₁.toSubmodule - (lagrDualPolarGraph B).dist L₁ L₂ := by
  rw [dist_lagrDualPolarGraph hB hε hnd L₁ L₂]
  have hle := bruhatIntersectionDim_le L₁ L₂
  omega

end LagrDualPolarGraph

/-! ### 3. Bruhat Cell Counts and Cauchy $q$-Binomial Partition Identity -/

section BruhatCellCounts

open scoped Matrix

private lemma add_two_mul_choose_two (m : ℕ) : m + 2 * m.choose 2 = m ^ 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.choose_succ_succ, Nat.choose_one_right]
    linarith [show (m + 1) ^ 2 = m ^ 2 + 2 * m + 1 by ring]

private lemma sum_range_id_eq_choose_two (m : ℕ) :
    ∑ j ∈ Finset.range m, j = m.choose 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, Nat.choose_succ_succ, Nat.choose_one_right, add_comm]

private lemma natCard_strictUpperPairs (m : ℕ) :
    Nat.card {p : Fin m × Fin m // p.1 < p.2} = m.choose 2 := by
  let e : {p : Fin m × Fin m // p.1 < p.2} ≃ Σ j : Fin m, Fin j.1 :=
    { toFun := fun ⟨⟨i, j⟩, hij⟩ ↦ ⟨j, ⟨i.1, hij⟩⟩
      invFun := fun ⟨j, i⟩ ↦ ⟨(⟨i.1, i.2.trans j.2⟩, j), i.2⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  rw [Nat.card_congr e, Nat.card_sigma]
  simp only [Nat.card_eq_fintype_card, Fintype.card_fin]
  rw [Fin.sum_univ_eq_sum_range (fun j : ℕ ↦ j) m, sum_range_id_eq_choose_two]

private lemma natCard_skewHermitianMatrix_eq {E : Type*} [Field E] [StarRing E] [Finite E]
    [hσ : FiniteField.IsQuadraticInvolution (starRingEnd E)] (m : ℕ) :
    Nat.card {A : Matrix (Fin m) (Fin m) E // A + Aᴴ = 0} =
      Nat.card ((starRingEnd E).eqLocusField (RingHom.id E)) ^ (m ^ 2) := by
  classical
  let e : {A : Matrix (Fin m) (Fin m) E // A + Aᴴ = 0} ≃
      ({p : Fin m × Fin m // p.1 < p.2} → E) ×
        (Fin m → {x : E // (starRingEnd E).relTrace hσ.involutive x = 0}) :=
    { toFun := fun ⟨A, hA⟩ ↦
        (fun p ↦ A p.1.1 p.1.2, fun i ↦ ⟨A i i, Subtype.ext <| by
          have hii := congrFun (congrFun hA i) i
          simpa [Matrix.add_apply, Matrix.conjTranspose_apply, RingHom.coe_relTrace_apply,
            starRingEnd_apply] using hii⟩)
      invFun := fun ⟨U, D⟩ ↦
        ⟨Matrix.of fun i j ↦
          if hij : i < j then U ⟨(i, j), hij⟩
          else if heq : i = j then (D i : E)
          else -star (U ⟨(j, i), lt_of_le_of_ne (not_lt.mp hij) (Ne.symm heq)⟩), by
          ext i j
          simp only [Matrix.add_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
            Matrix.zero_apply]
          rcases lt_trichotomy i j with hij | rfl | hji
          · have hnot1 : ¬ j < i := not_lt.mpr hij.le
            have hnot2 : j ≠ i := hij.ne'
            simp [hij, hnot1, hnot2]
          · have hnot : ¬ i < i := lt_irrefl i
            have hd := congrArg Subtype.val (D i).2
            rw [RingHom.coe_relTrace_apply, ZeroMemClass.coe_zero, starRingEnd_apply] at hd
            simpa [hnot] using hd
          · have hnot1 : ¬ i < j := not_lt.mpr hji.le
            have hnot2 : i ≠ j := hji.ne'
            simp [hnot1, hnot2, hji]⟩
      left_inv := fun ⟨A, hA⟩ ↦ Subtype.ext <| by
        ext i j
        simp only [Matrix.of_apply]
        rcases lt_trichotomy i j with hij | rfl | hji
        · simp [hij]
        · simp
        · have hnot1 : ¬ i < j := not_lt.mpr hji.le
          have hnot2 : i ≠ j := hji.ne'
          simp only [hnot1, hnot2]
          have hji_eq := congrFun (congrFun hA j) i
          simp only [Matrix.add_apply, Matrix.conjTranspose_apply, Matrix.zero_apply] at hji_eq
          have hsig : star (A i j) = -A j i := eq_neg_of_add_eq_zero_right hji_eq
          calc -star (A j i) = star (-A j i) := (star_neg _).symm
            _ = star (star (A i j)) := by rw [hsig]
            _ = A i j := star_star _
      right_inv := fun ⟨U, D⟩ ↦ Prod.ext
        (funext fun ⟨⟨i, j⟩, hij⟩ ↦ by simp [Matrix.of_apply, hij])
        (funext fun i ↦ Subtype.ext <| by simp [Matrix.of_apply]) }
  have hm : Nat.card (Fin m) = m := by rw [Nat.card_eq_fintype_card, Fintype.card_fin]
  rw [Nat.card_congr e, Nat.card_prod, Nat.card_fun, Nat.card_fun,
    natCard_strictUpperPairs m, hσ.natCard_eq_natCard_eqLocusField_sq,
    hσ.natCard_relTrace_fiber 0, hm,
    ← pow_mul, ← pow_add, add_comm (2 * m.choose 2) m, add_two_mul_choose_two m]

private lemma exists_compl_within {E V : Type*} [Field E] [AddCommGroup V] [Module E V]
    (A B : Submodule E V) (hAB : A ≤ B) :
    ∃ C : Submodule E V, C ≤ B ∧ A ⊓ C = ⊥ ∧ A ⊔ C = B := by
  obtain ⟨C', hC'⟩ := Submodule.exists_isCompl (A.comap B.subtype)
  let C : Submodule E V := C'.map B.subtype
  refine ⟨C, Submodule.map_subtype_le B C', ?_, ?_⟩
  · rw [eq_bot_iff]
    rintro v ⟨hvA, ⟨c, hcC', rfl⟩⟩
    have hbot : c ∈ (A.comap B.subtype) ⊓ C' := ⟨hvA, hcC'⟩
    rw [hC'.inf_eq_bot, Submodule.mem_bot] at hbot
    simp [hbot]
  · refine le_antisymm (sup_le hAB (Submodule.map_subtype_le B C')) fun v hv ↦ ?_
    have htop : (⟨v, hv⟩ : B) ∈ (A.comap B.subtype) ⊔ C' := by rw [hC'.sup_eq_top]; trivial
    rcases Submodule.mem_sup.mp htop with ⟨a, ha, c, hc, hac⟩
    have hsum : (a : V) + c = v := congrArg Subtype.val hac
    rw [← hsum]
    exact Submodule.add_mem_sup ha (Submodule.mem_map_of_mem hc)

private lemma natCard_lagr_inter_eq {E V : Type*} [Field E] [StarRing E] [Finite E]
    [hσ : FiniteField.IsQuadraticInvolution (starRingEnd E)] [AddCommGroup V] [Module E V]
    [FiniteDimensional E V] {B' : V →ₗ⋆[E] V →ₗ[E] E} (hB' : B'.IsSymm)
    (hnd' : B'.Nondegenerate) (L₀ L₁ : LagrSubmodule B')
    (hcompl : IsCompl L₀.toSubmodule L₁.toSubmodule)
    {U' : Submodule E V} (hU' : U' ≤ L₀.toSubmodule) :
    Nat.card {L : LagrSubmodule B' // L.toSubmodule ⊓ L₀.toSubmodule = U'} =
      Nat.card ((starRingEnd E).eqLocusField (RingHom.id E)) ^
        ((Module.finrank E L₀.toSubmodule - Module.finrank E U') ^ 2) := by
  let d := Module.finrank E L₀.toSubmodule
  let k := Module.finrank E U'
  let m := d - k
  have hk : k ≤ d := Submodule.finrank_mono hU'
  have h2d : 2 * d = Module.finrank E V := L₀.two_mul_finrank_eq hnd'
  have hdim1 : Module.finrank E L₁.toSubmodule = d := by
    have h := L₁.two_mul_finrank_eq hnd'
    omega
  let W₁ : Submodule E V := L₁.toSubmodule ⊓ U'.orthogonalBilin B'
  have hL₀_orth : L₀.toSubmodule ≤ U'.orthogonalBilin B' := by
    intro x hx
    rw [Submodule.mem_orthogonalBilin]
    intro u hu
    exact L₀.isIsotropic hx u (hU' hu)
  have hsup_W₁ : L₀.toSubmodule ⊔ W₁ = U'.orthogonalBilin B' := by
    refine le_antisymm (sup_le hL₀_orth inf_le_right) fun x hx ↦ ?_
    have htop : x ∈ L₀.toSubmodule ⊔ L₁.toSubmodule := by rw [hcompl.sup_eq_top]; trivial
    rcases Submodule.mem_sup.mp htop with ⟨x₀, hx₀, x₁, hx₁, rfl⟩
    refine Submodule.mem_sup.mpr ⟨x₀, hx₀, x₁, ⟨hx₁, ?_⟩, rfl⟩
    have hsub : (x₀ + x₁) - x₀ ∈ U'.orthogonalBilin B' :=
      (U'.orthogonalBilin B').sub_mem hx (hL₀_orth hx₀)
    simpa using hsub
  have hinf_W₁ : L₀.toSubmodule ⊓ W₁ = ⊥ := by
    rw [eq_bot_iff]
    rintro x ⟨hx0, hx1, _⟩
    have hbot : x ∈ L₀.toSubmodule ⊓ L₁.toSubmodule := ⟨hx0, hx1⟩
    rwa [hcompl.inf_eq_bot] at hbot
  have hdim_orth : Module.finrank E (U'.orthogonalBilin B') = 2 * d - k := by
    have hsum := Submodule.finrank_add_finrank_orthogonalBilin_star hnd' U'
    omega
  have hdim_W₁ : Module.finrank E W₁ = m := by
    have hmod := Submodule.finrank_sup_add_finrank_inf_eq L₀.toSubmodule W₁
    rw [hsup_W₁, hinf_W₁, finrank_bot, add_zero, hdim_orth] at hmod
    omega
  obtain ⟨W₀, hW₀_le, hUW₀_inf, hUW₀_sup⟩ := exists_compl_within U' L₀.toSubmodule hU'
  have hdim_W₀ : Module.finrank E W₀ = m := by
    have hmod := Submodule.finrank_sup_add_finrank_inf_eq U' W₀
    rw [hUW₀_sup, hUW₀_inf, finrank_bot, add_zero] at hmod
    omega
  have horth_orth : (U'.orthogonalBilin B').orthogonalBilin B' = U' := by
    have hle : U' ≤ (U'.orthogonalBilin B').orthogonalBilin B' := by
      intro u hu
      rw [Submodule.mem_orthogonalBilin]
      intro x hx
      rw [Submodule.mem_orthogonalBilin] at hx
      rw [← hσ.involutive (B' x u), hB'.eq, hx u hu, map_zero]
    have hsum1 := Submodule.finrank_add_finrank_orthogonalBilin_star hnd' U'
    have hsum2 := Submodule.finrank_add_finrank_orthogonalBilin_star hnd' (U'.orthogonalBilin B')
    exact (Submodule.eq_of_le_of_finrank_eq hle (by omega)).symm
  let b₁ : Module.Basis (Fin m) E W₁ := (Module.finBasis E W₁).reindex (finCongr hdim_W₁)
  let ψ : W₀ →ₗ[E] (Fin m → E) :=
    { toFun := fun w₀ i ↦ B' (b₁ i : V) (w₀ : V)
      map_add' := fun p q ↦ funext fun i ↦ map_add (B' (b₁ i : V)) (p : V) (q : V)
      map_smul' := fun c p ↦ funext fun i ↦ by
        simp only [SetLike.val_smul, map_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply] }
  have hψ_inj : Function.Injective ψ := by
    rw [injective_iff_map_eq_zero]
    intro w₀ hw₀
    have horth1 : ∀ w₁ ∈ W₁, B' w₁ (w₀ : V) = 0 := by
      intro w₁ hw₁
      let w₁' : W₁ := ⟨w₁, hw₁⟩
      have hw₁' : w₁ = ∑ i, b₁.repr w₁' i • (b₁ i : V) :=
        (congrArg Subtype.val (b₁.sum_repr w₁').symm).trans (by rw [Submodule.coe_sum]; rfl)
      rw [hw₁', map_sum, LinearMap.sum_apply]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [map_smulₛₗ, LinearMap.smul_apply, smul_eq_mul,
        show B' (b₁ i : V) (w₀ : V) = 0 from congrFun hw₀ i, mul_zero]
    have horth : (w₀ : V) ∈ (U'.orthogonalBilin B').orthogonalBilin B' := by
      rw [Submodule.mem_orthogonalBilin]
      intro z hz
      rw [← hsup_W₁] at hz
      rcases Submodule.mem_sup.mp hz with ⟨x₀, hx₀, w₁, hw₁, rfl⟩
      rw [map_add, LinearMap.add_apply, L₀.isIsotropic (hW₀_le w₀.2) x₀ hx₀, horth1 w₁ hw₁,
        add_zero]
    rw [horth_orth] at horth
    have hbot : (w₀ : V) ∈ U' ⊓ W₀ := ⟨horth, w₀.2⟩
    rw [hUW₀_inf, Submodule.mem_bot] at hbot
    exact Subtype.ext hbot
  have hψ_surj : Function.Surjective ψ :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (hdim_W₀.trans (Module.finrank_fin_fun E).symm)).mp hψ_inj
  let e₀ : W₀ ≃ₗ[E] (Fin m → E) := LinearEquiv.ofBijective ψ ⟨hψ_inj, hψ_surj⟩
  let b₀ : Module.Basis (Fin m) E W₀ := Module.Basis.ofEquivFun e₀
  have hb₀₁ : ∀ i j : Fin m, B' (b₁ i : V) (b₀ j : V) = if i = j then 1 else 0 := fun i j ↦ by
    have hev : ψ (b₀ j) = Pi.single j 1 := by
      simp only [b₀, Module.Basis.coe_ofEquivFun]
      exact e₀.apply_symm_apply _
    simpa [ψ, Pi.single_apply, eq_comm] using congrFun hev i
  have hb₁₀ : ∀ i j : Fin m, B' (b₀ j : V) (b₁ i : V) = if i = j then 1 else 0 := fun i j ↦ by
    rw [← hσ.involutive (B' (b₀ j : V) (b₁ i : V)), hB'.eq, hb₀₁ i j]
    split_ifs <;> simp
  let pProd := Submodule.prodEquivOfIsCompl L₀.toSubmodule L₁.toSubmodule hcompl
  let p₁ : V →ₗ[E] L₁.toSubmodule :=
    (LinearMap.snd E L₀.toSubmodule L₁.toSubmodule).comp pProd.symm.toLinearMap
  have hp₁_add : ∀ (x₀ : L₀.toSubmodule) (x₁ : L₁.toSubmodule),
      p₁ ((x₀ : V) + (x₁ : V)) = x₁ := fun x₀ x₁ ↦ by
    change (pProd.symm (pProd (x₀, x₁))).2 = x₁
    simp
  let graphMap : (W₁ →ₗ[E] W₀) → (W₁ →ₗ[E] V) := fun T ↦
    W₀.subtype.comp T + W₁.subtype
  have hgraphMap_apply : ∀ (T : W₁ →ₗ[E] W₀) (w₁ : W₁),
      graphMap T w₁ = (T w₁ : V) + (w₁ : V) := fun _ _ ↦ rfl
  have hgraph_inj : ∀ T : W₁ →ₗ[E] W₀, Function.Injective (graphMap T) := by
    intro T w₁ w₂ h
    have hdiff : ((T (w₁ - w₂) : W₀) : V) = -((w₁ - w₂ : W₁) : V) := by
      have hsub := sub_eq_zero.mpr h
      rw [← map_sub, hgraphMap_apply] at hsub
      exact eq_neg_of_add_eq_zero_left hsub
    have hbot : ((w₁ - w₂ : W₁) : V) ∈ L₀.toSubmodule ⊓ L₁.toSubmodule :=
      ⟨by rw [← neg_neg ((w₁ - w₂ : W₁) : V), ← hdiff]
          exact L₀.toSubmodule.neg_mem (hW₀_le (T (w₁ - w₂)).2), (w₁ - w₂).2.1⟩
    rw [hcompl.inf_eq_bot, Submodule.mem_bot] at hbot
    exact sub_eq_zero.mp (Subtype.ext hbot)
  have hU'_disj_graph : ∀ T : W₁ →ₗ[E] W₀, U' ⊓ LinearMap.range (graphMap T) = ⊥ := by
    intro T
    rw [eq_bot_iff]
    rintro x ⟨hxU', w₁, rfl⟩
    have hw₁ : (w₁ : V) ∈ L₀.toSubmodule ⊓ L₁.toSubmodule :=
      ⟨by have h1 : ((T w₁ : V) + (w₁ : V)) - (T w₁ : V) ∈ L₀.toSubmodule :=
            L₀.toSubmodule.sub_mem (hU' hxU') (hW₀_le (T w₁).2)
          simpa using h1, w₁.2.1⟩
    rw [hcompl.inf_eq_bot, Submodule.mem_bot] at hw₁
    have hw₁0 : w₁ = 0 := Subtype.ext hw₁
    simp [hw₁0]
  have hL_from_T : ∀ T : W₁ →ₗ[E] W₀,
      (∀ x y : W₁, B' (T x : V) (y : V) + B' (x : V) (T y : V) = 0) →
        ∃ L : LagrSubmodule B', L.toSubmodule = U' ⊔ LinearMap.range (graphMap T) ∧
          L.toSubmodule ⊓ L₀.toSubmodule = U' := by
    intro T hT
    let Lsub := U' ⊔ LinearMap.range (graphMap T)
    have hLiso : Lsub.IsIsotropic B' := by
      intro b hb a ha
      rcases Submodule.mem_sup.mp ha with ⟨u₁, hu₁, _, ⟨x, rfl⟩, rfl⟩
      rcases Submodule.mem_sup.mp hb with ⟨u₂, hu₂, _, ⟨y, rfl⟩, rfl⟩
      have huu : B' u₁ u₂ = 0 := L₀.isIsotropic (hU' hu₂) u₁ (hU' hu₁)
      have huTy : B' u₁ (T y : V) = 0 := L₀.isIsotropic (hW₀_le (T y).2) u₁ (hU' hu₁)
      have hTxu : B' (T x : V) u₂ = 0 := L₀.isIsotropic (hU' hu₂) (T x : V) (hW₀_le (T x).2)
      have huy : B' u₁ (y : V) = 0 := by
        have hy : (y : V) ∈ U'.orthogonalBilin B' := y.2.2
        rw [Submodule.mem_orthogonalBilin] at hy
        exact hy u₁ hu₁
      have hxu : B' (x : V) u₂ = 0 := by
        have hx : (x : V) ∈ U'.orthogonalBilin B' := x.2.2
        rw [Submodule.mem_orthogonalBilin] at hx
        rw [← hσ.involutive (B' (x : V) u₂), hB'.eq, hx u₂ hu₂, map_zero]
      have hTT : B' (T x : V) (T y : V) = 0 :=
        L₀.isIsotropic (hW₀_le (T y).2) (T x : V) (hW₀_le (T x).2)
      have hxy : B' (x : V) (y : V) = 0 := L₁.isIsotropic y.2.1 (x : V) x.2.1
      have hcross := hT x y
      simp only [hgraphMap_apply, map_add, LinearMap.add_apply]
      rw [huu, huTy, huy, hTxu, hTT, hxu, hxy]
      simpa [zero_add, add_zero, add_comm] using hcross
    have hdimL : Module.finrank E Lsub = d := by
      have hmod := Submodule.finrank_sup_add_finrank_inf_eq U' (LinearMap.range (graphMap T))
      have hrg : Module.finrank E (LinearMap.range (graphMap T)) = m := by
        rw [← hdim_W₁]
        exact (LinearEquiv.ofInjective (graphMap T) (hgraph_inj T)).symm.finrank_eq
      rw [hU'_disj_graph T, finrank_bot, add_zero, hrg] at hmod
      dsimp only [Lsub]
      omega
    have hLlagr : IsSesqLagrangian B' Lsub :=
      (isSesqLagrangian_iff_isotropic_and_two_mul_finrank hnd' Lsub).mpr
        ⟨hLiso, by rw [hdimL, h2d]⟩
    have hLinter : Lsub ⊓ L₀.toSubmodule = U' := by
      refine le_antisymm ?_ (le_inf le_sup_left hU')
      rintro z ⟨hz, hz0⟩
      rcases Submodule.mem_sup.mp hz with ⟨u, hu, _, ⟨w₁, rfl⟩, rfl⟩
      have hw₁0 : (w₁ : V) ∈ L₀.toSubmodule ⊓ L₁.toSubmodule :=
        ⟨by have hmem : (u + ((T w₁ : V) + (w₁ : V))) - u - (T w₁ : V) ∈ L₀.toSubmodule :=
              L₀.toSubmodule.sub_mem (L₀.toSubmodule.sub_mem hz0 (hU' hu)) (hW₀_le (T w₁).2)
            simpa using hmem, w₁.2.1⟩
      rw [hcompl.inf_eq_bot, Submodule.mem_bot] at hw₁0
      have hw₁' : w₁ = 0 := Subtype.ext hw₁0
      simpa [hw₁'] using hu
    exact ⟨⟨Lsub, hLlagr⟩, rfl, hLinter⟩
  have hT_from_L : ∀ (L : LagrSubmodule B'), L.toSubmodule ⊓ L₀.toSubmodule = U' →
      ∃ T : W₁ →ₗ[E] W₀, (∀ x y : W₁, B' (T x : V) (y : V) + B' (x : V) (T y : V) = 0) ∧
        L.toSubmodule = U' ⊔ LinearMap.range (graphMap T) := by
    intro L hL
    have hU'L : U' ≤ L.toSubmodule := hL ▸ inf_le_left
    have hLorth : L.toSubmodule ≤ U'.orthogonalBilin B' := by
      intro x hx
      rw [Submodule.mem_orthogonalBilin]
      intro u hu
      exact L.isIsotropic hx u (hU'L hu)
    have hLsup_sub : U'.orthogonalBilin B' = U' ⊔ (W₀ ⊔ W₁) := by
      rw [← hsup_W₁, ← hUW₀_sup, sup_assoc]
    let SL : Submodule E V := L.toSubmodule ⊓ (W₀ ⊔ W₁)
    have hL_decomp : L.toSubmodule = U' ⊔ SL := by
      refine le_antisymm ?_ (sup_le hU'L inf_le_left)
      intro x hx
      have hx' : x ∈ U' ⊔ (W₀ ⊔ W₁) := hLsup_sub ▸ hLorth hx
      rcases Submodule.mem_sup.mp hx' with ⟨u, hu, w, hw, rfl⟩
      refine Submodule.add_mem_sup hu ⟨?_, hw⟩
      have hsub : (u + w) - u ∈ L.toSubmodule := L.toSubmodule.sub_mem hx (hU'L hu)
      simpa using hsub
    have hU'_SL : U' ⊓ SL = ⊥ := by
      rw [eq_bot_iff]
      rintro x ⟨hxU', _, hxW⟩
      rcases Submodule.mem_sup.mp hxW with ⟨w₀, hw₀, w₁, hw₁, rfl⟩
      have hw₁0 : w₁ ∈ L₀.toSubmodule ⊓ L₁.toSubmodule :=
        ⟨by have hsub := L₀.toSubmodule.sub_mem (hU' hxU') (hW₀_le hw₀)
            simpa using hsub, hw₁.1⟩
      rw [hcompl.inf_eq_bot, Submodule.mem_bot] at hw₁0
      subst hw₁0
      rw [add_zero] at hxU' ⊢
      have hbot : w₀ ∈ U' ⊓ W₀ := ⟨hxU', hw₀⟩
      rwa [hUW₀_inf] at hbot
    have hdimSL : Module.finrank E SL = m := by
      have h2L := L.two_mul_finrank_eq hnd'
      have hdimL : Module.finrank E L.toSubmodule = d := by omega
      have hmod := Submodule.finrank_sup_add_finrank_inf_eq U' SL
      rw [← hL_decomp, hdimL, hU'_SL, finrank_bot, add_zero] at hmod
      omega
    have hp₁_W₁ : ∀ x ∈ SL, (p₁ x : V) ∈ W₁ ∧ x - (p₁ x : V) ∈ W₀ := by
      intro x hx
      rcases Submodule.mem_sup.mp hx.2 with ⟨w₀, hw₀, w₁, hw₁, rfl⟩
      have hp : p₁ (w₀ + w₁) = ⟨w₁, hw₁.1⟩ :=
        hp₁_add ⟨w₀, hW₀_le hw₀⟩ ⟨w₁, hw₁.1⟩
      rw [hp]
      refine ⟨hw₁, ?_⟩
      simpa using hw₀
    let r₁ : SL →ₗ[E] W₁ :=
      { toFun := fun x ↦ ⟨(p₁ x.1 : V), (hp₁_W₁ x.1 x.2).1⟩
        map_add' := fun x y ↦ Subtype.ext <| by simp [map_add]
        map_smul' := fun c x ↦ Subtype.ext <| by simp [map_smul] }
    have hr₁_inj : Function.Injective r₁ := by
      rw [injective_iff_map_eq_zero]
      intro x hx
      have hp0 : (p₁ x.1 : V) = 0 := congrArg Subtype.val hx
      have hx0 : x.1 ∈ W₀ := by simpa [hp0] using (hp₁_W₁ x.1 x.2).2
      have hxU' : x.1 ∈ U' := by
        rw [← hL]
        exact ⟨x.2.1, hW₀_le hx0⟩
      have hbot : x.1 ∈ U' ⊓ SL := ⟨hxU', x.2⟩
      rw [hU'_SL, Submodule.mem_bot] at hbot
      exact Subtype.ext hbot
    have hr₁_surj : Function.Surjective r₁ :=
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
        (hdimSL.trans hdim_W₁.symm)).mp hr₁_inj
    let eL : W₁ ≃ₗ[E] SL := (LinearEquiv.ofBijective r₁ ⟨hr₁_inj, hr₁_surj⟩).symm
    let T : W₁ →ₗ[E] W₀ :=
      { toFun := fun w₁ ↦ ⟨(eL w₁ : V) - (w₁ : V), by
          have hr : (p₁ (eL w₁ : V) : V) = (w₁ : V) :=
            congrArg Subtype.val
              ((LinearEquiv.ofBijective r₁ ⟨hr₁_inj, hr₁_surj⟩).apply_symm_apply w₁)
          simpa [hr] using (hp₁_W₁ (eL w₁ : V) (eL w₁).2).2⟩
        map_add' := fun x y ↦ Subtype.ext <| by simp [map_add]; abel
        map_smul' := fun c x ↦ Subtype.ext <| by simp [map_smul, smul_sub] }
    have hTeL : ∀ w₁ : W₁, graphMap T w₁ = (eL w₁ : V) := fun w₁ ↦ by
      simp [hgraphMap_apply, T]
    have hT_skew : ∀ x y : W₁, B' (T x : V) (y : V) + B' (x : V) (T y : V) = 0 := by
      intro x y
      have h0 : B' (eL x : V) (eL y : V) = 0 := L.isIsotropic (eL y).2.1 (eL x : V) (eL x).2.1
      rw [← hTeL x, ← hTeL y, hgraphMap_apply, hgraphMap_apply] at h0
      simp only [map_add, LinearMap.add_apply] at h0
      rw [L₀.isIsotropic (hW₀_le (T y).2) (T x : V) (hW₀_le (T x).2),
        L₁.isIsotropic y.2.1 (x : V) x.2.1, zero_add, add_zero] at h0
      rwa [add_comm] at h0
    have hrange_SL : LinearMap.range (graphMap T) = SL := by
      ext z
      refine ⟨?_, fun hz ↦
        ⟨r₁ ⟨z, hz⟩, by rw [hTeL]; exact congrArg Subtype.val (eL.apply_symm_apply _)⟩⟩
      rintro ⟨w₁, rfl⟩
      rw [hTeL]
      exact (eL w₁).2
    exact ⟨T, hT_skew, by rw [hrange_SL, ← hL_decomp]⟩
  let e₁ : {L : LagrSubmodule B' // L.toSubmodule ⊓ L₀.toSubmodule = U'} ≃
      {T : W₁ →ₗ[E] W₀ // ∀ x y : W₁, B' (T x : V) (y : V) + B' (x : V) (T y : V) = 0} :=
    { toFun := fun ⟨L, hL⟩ ↦ ⟨(hT_from_L L hL).choose, (hT_from_L L hL).choose_spec.1⟩
      invFun := fun ⟨T, hT⟩ ↦ ⟨(hL_from_T T hT).choose, (hL_from_T T hT).choose_spec.2⟩
      left_inv := fun ⟨L, hL⟩ ↦ Subtype.ext <| LagrSubmodule.ext <| by
        have h1 := (hL_from_T (hT_from_L L hL).choose (hT_from_L L hL).choose_spec.1).choose_spec.1
        have h2 := (hT_from_L L hL).choose_spec.2
        exact h1.trans h2.symm
      right_inv := fun ⟨T, hT⟩ ↦ Subtype.ext <| by
        let L := (hL_from_T T hT).choose
        have hL_eq : L.toSubmodule = U' ⊔ LinearMap.range (graphMap T) :=
          (hL_from_T T hT).choose_spec.1
        have hL_inter : L.toSubmodule ⊓ L₀.toSubmodule = U' := (hL_from_T T hT).choose_spec.2
        let T' := (hT_from_L L hL_inter).choose
        have hL'_eq : L.toSubmodule = U' ⊔ LinearMap.range (graphMap T') :=
          (hT_from_L L hL_inter).choose_spec.2
        ext w₁
        have hmem : graphMap T w₁ ∈ U' ⊔ LinearMap.range (graphMap T') := by
          rw [← hL'_eq, hL_eq]
          exact Submodule.mem_sup_right ⟨w₁, rfl⟩
        rcases Submodule.mem_sup.mp hmem with ⟨u, hu, _, ⟨w₂, rfl⟩, heq⟩
        have hw_diff : (w₂ : V) - (w₁ : V) ∈ L₀.toSubmodule ⊓ L₁.toSubmodule :=
          ⟨by have h1 : u + ((T' w₂ : V) + (w₂ : V)) = (T w₁ : V) + (w₁ : V) := heq
              have h2 : (w₂ : V) - (w₁ : V) = (T w₁ : V) - u - (T' w₂ : V) := by
                apply eq_sub_of_add_eq
                apply eq_sub_of_add_eq
                calc ((w₂ : V) - (w₁ : V)) + (T' w₂ : V) + u
                    = (u + ((T' w₂ : V) + (w₂ : V))) - (w₁ : V) := by abel
                  _ = ((T w₁ : V) + (w₁ : V)) - (w₁ : V) := by rw [h1]
                  _ = (T w₁ : V) := by abel
              rw [h2]
              exact L₀.toSubmodule.sub_mem (L₀.toSubmodule.sub_mem (hW₀_le (T w₁).2) (hU' hu))
                (hW₀_le (T' w₂).2),
            L₁.toSubmodule.sub_mem w₂.2.1 w₁.2.1⟩
        rw [hcompl.inf_eq_bot, Submodule.mem_bot] at hw_diff
        have hw12 : w₂ = w₁ := Subtype.ext (sub_eq_zero.mp hw_diff)
        have heq' : u + ((T' w₁ : V) + (w₁ : V)) = (T w₁ : V) + (w₁ : V) := by
          simpa [hw12, hgraphMap_apply] using heq
        have hu_W₀ : u = (T w₁ : V) - (T' w₁ : V) :=
          eq_sub_of_add_eq (add_right_cancel (by simpa [add_assoc] using heq'))
        have hu0 : u = 0 := by
          have hbot : u ∈ U' ⊓ W₀ := ⟨hu, hu_W₀ ▸ W₀.sub_mem (T w₁).2 (T' w₁).2⟩
          rwa [hUW₀_inf, Submodule.mem_bot] at hbot
        subst hu0
        have hTT : (T' w₁ : V) = (T w₁ : V) := (sub_eq_zero.mp hu_W₀.symm).symm
        exact hTT }
  let matEquiv := LinearMap.toMatrix b₁ b₀
  have hmat_entry : ∀ (T : W₁ →ₗ[E] W₀) (i j : Fin m),
      matEquiv T i j = B' (b₁ i : V) (T (b₁ j) : V) := fun T i j ↦ by
    change LinearMap.toMatrix b₁ b₀ T i j = B' (b₁ i : V) (T (b₁ j) : V)
    rw [LinearMap.toMatrix_apply, Module.Basis.ofEquivFun_repr_apply]
    rfl
  have hskew_iff : ∀ T : W₁ →ₗ[E] W₀,
      (∀ x y : W₁, B' (T x : V) (y : V) + B' (x : V) (T y : V) = 0) ↔
        matEquiv T + (matEquiv T)ᴴ = 0 := by
    intro T
    have hbasis_pair : ∀ i j : Fin m,
        B' (T (b₁ i) : V) (b₁ j : V) + B' (b₁ i : V) (T (b₁ j) : V) =
          matEquiv T i j + (matEquiv T)ᴴ i j := fun i j ↦ by
      have hTi : (T (b₁ i) : V) = ∑ l, matEquiv T l i • (b₀ l : V) := by
        have hsum : ∑ l, b₀.repr (T (b₁ i)) l • b₀ l = T (b₁ i) := b₀.sum_repr (T (b₁ i))
        have hval := congrArg Subtype.val hsum.symm
        rw [Submodule.coe_sum] at hval
        exact hval.trans (Finset.sum_congr rfl fun l _ ↦ by
          change ((b₀.repr (T (b₁ i)) l • b₀ l : W₀) : V) =
            LinearMap.toMatrix b₁ b₀ T l i • (b₀ l : V)
          rw [SetLike.val_smul, LinearMap.toMatrix_apply])
      have h1 : B' (T (b₁ i) : V) (b₁ j : V) = (matEquiv T)ᴴ i j := by
        rw [hTi, map_sum, LinearMap.sum_apply]
        simp_rw [map_smulₛₗ, LinearMap.smul_apply, smul_eq_mul]
        have hb : ∀ l : Fin m, B' (b₀ l : V) (b₁ j : V) = if j = l then 1 else 0 :=
          fun l ↦ hb₁₀ j l
        simp_rw [hb, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
        rw [Matrix.conjTranspose_apply, ← starRingEnd_apply]
      rw [h1, hmat_entry T i j, add_comm]
    constructor
    · intro h
      ext i j
      rw [Matrix.add_apply, Matrix.zero_apply, ← hbasis_pair i j]
      exact h (b₁ i) (b₁ j)
    · intro h x y
      have hx : (x : V) = ∑ i, b₁.repr x i • (b₁ i : V) :=
        (congrArg Subtype.val (b₁.sum_repr x).symm).trans (by rw [Submodule.coe_sum]; rfl)
      have hy : (y : V) = ∑ j, b₁.repr y j • (b₁ j : V) :=
        (congrArg Subtype.val (b₁.sum_repr y).symm).trans (by rw [Submodule.coe_sum]; rfl)
      have hTx : (T x : V) = ∑ i, b₁.repr x i • (T (b₁ i) : V) := by
        have h1 : T x = ∑ i, b₁.repr x i • T (b₁ i) := by
          conv_lhs => rw [← b₁.sum_repr x, map_sum]
          simp_rw [map_smul]
        exact (congrArg Subtype.val h1).trans (by rw [Submodule.coe_sum]; rfl)
      have hTy : (T y : V) = ∑ j, b₁.repr y j • (T (b₁ j) : V) := by
        have h1 : T y = ∑ j, b₁.repr y j • T (b₁ j) := by
          conv_lhs => rw [← b₁.sum_repr y, map_sum]
          simp_rw [map_smul]
        exact (congrArg Subtype.val h1).trans (by rw [Submodule.coe_sum]; rfl)
      rw [hTx, map_sum, LinearMap.sum_apply]
      simp_rw [map_smulₛₗ, LinearMap.smul_apply, hy, map_sum, map_smul, smul_eq_mul]
      rw [hx, map_sum, LinearMap.sum_apply]
      simp_rw [map_smulₛₗ, LinearMap.smul_apply, hTy, map_sum, map_smul, smul_eq_mul]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [← mul_add, ← Finset.sum_add_distrib]
      refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun j _ ↦ ?_)
      have hij := congrFun (congrFun h i) j
      rw [Matrix.add_apply, Matrix.zero_apply, ← hbasis_pair i j] at hij
      rw [← mul_add, hij, mul_zero]
  let e₂ : {T : W₁ →ₗ[E] W₀ // ∀ x y : W₁, B' (T x : V) (y : V) + B' (x : V) (T y : V) = 0} ≃
      {A : Matrix (Fin m) (Fin m) E // A + Aᴴ = 0} :=
    { toFun := fun ⟨T, hT⟩ ↦ ⟨matEquiv T, (hskew_iff T).mp hT⟩
      invFun := fun ⟨A, hA⟩ ↦ ⟨matEquiv.symm A,
        (hskew_iff (matEquiv.symm A)).mpr (by simpa using hA)⟩
      left_inv := fun ⟨T, _⟩ ↦ Subtype.ext (matEquiv.symm_apply_apply T)
      right_inv := fun ⟨A, _⟩ ↦ Subtype.ext (matEquiv.apply_symm_apply A) }
  rw [Nat.card_congr (e₁.trans e₂), natCard_skewHermitianMatrix_eq m]

/-- Exact cardinality of every Bruhat cell `{L : LagrSubmodule B // dim(L ∩ L₀) = k}`:
`q₀ ^ ((d - k)^2) * qBinom |E| d k` (both sides vanish when `k > d`). -/
theorem natCard_bruhatCell_eq {E V : Type*} [Field E] [StarRing E] [Finite E]
    (hσ : FiniteField.IsQuadraticInvolution (starRingEnd E)) [AddCommGroup V] [Module E V]
    [FiniteDimensional E V] {B : V →ₗ⋆[E] V →ₗ[E] E} {ε : E}
    (hB : ∀ x y : V, star (B x y) = ε * B y x) (hε : star ε * ε = 1) (hnd : B.Nondegenerate)
    (L₀ : LagrSubmodule B) {k : ℕ} :
    Nat.card {L : LagrSubmodule B // bruhatIntersectionDim L₀ L = k} =
      Nat.card ((starRingEnd E).eqLocusField (RingHom.id E)) ^
          ((Module.finrank E L₀.toSubmodule - k) ^ 2) *
        qBinom (Nat.card E) (Module.finrank E L₀.toSubmodule) k := by
  classical
  obtain ⟨s, hs⟩ := exists_unit_isSymm_smul (star_involutive (R := E)) hσ.ne_id hB hε
  obtain ⟨L₁, hcompl⟩ := exists_compl_lagr_of_lagr hσ.ne_id hB hε hnd L₀
  let B' : V →ₗ⋆[E] V →ₗ[E] E := (s : E) • B
  have hnd' : B'.Nondegenerate := (LinearMap.nondegenerate_smul_unit_iff B s).mpr hnd
  have hlagr_smul : ∀ X : Submodule E V,
      IsSesqLagrangian B' X ↔ IsSesqLagrangian B X := fun X ↦ by
    dsimp only [B']
    simp only [isSesqLagrangian_iff, Submodule.isIsotropic_smul_unit_iff,
      Submodule.orthogonalBilin_smul_unit]
  let L₀' : LagrSubmodule B' := ⟨L₀.toSubmodule, (hlagr_smul _).mpr L₀.isSesqLagrangian⟩
  let L₁' : LagrSubmodule B' := ⟨L₁.toSubmodule, (hlagr_smul _).mpr L₁.isSesqLagrangian⟩
  let eB : LagrSubmodule B ≃ LagrSubmodule B' :=
    { toFun := fun L ↦ ⟨L.toSubmodule, (hlagr_smul _).mpr L.isSesqLagrangian⟩
      invFun := fun L ↦ ⟨L.toSubmodule, (hlagr_smul _).mp L.isSesqLagrangian⟩
      left_inv := fun _ ↦ LagrSubmodule.ext rfl
      right_inv := fun _ ↦ LagrSubmodule.ext rfl }
  have hpart : {L : LagrSubmodule B // bruhatIntersectionDim L₀ L = k} ≃
      Σ U : {U : Submodule E V // U ≤ L₀.toSubmodule ∧ Module.finrank E U = k},
        {L : LagrSubmodule B' // L.toSubmodule ⊓ L₀'.toSubmodule = U.1} :=
    { toFun := fun ⟨L, hL⟩ ↦
        ⟨⟨L.toSubmodule ⊓ L₀.toSubmodule, inf_le_right, by
            simpa [bruhatIntersectionDim_def] using hL⟩,
          ⟨eB L, rfl⟩⟩
      invFun := fun ⟨⟨U, hUL₀, hUdim⟩, ⟨L, hL⟩⟩ ↦
        ⟨eB.symm L, by
          rw [bruhatIntersectionDim_def]
          change Module.finrank E ↥(L.toSubmodule ⊓ L₀'.toSubmodule) = k
          rw [hL, hUdim]⟩
      left_inv := fun ⟨L, _⟩ ↦ Subtype.ext (eB.symm_apply_apply L)
      right_inv := by
        rintro ⟨⟨U, hUL₀, hUdim⟩, ⟨L, hL⟩⟩
        dsimp only at hL
        subst hL
        rfl }
  have : Finite V := Module.finite_of_finite E
  have : Finite (Submodule E V) := Finite.of_injective (fun S : Submodule E V ↦ (S : Set V))
    SetLike.coe_injective
  have : Finite (LagrSubmodule B') := Finite.of_injective LagrSubmodule.toSubmodule
    fun _ _ h ↦ LagrSubmodule.ext h
  let : Fintype {U : Submodule E V // U ≤ L₀.toSubmodule ∧ Module.finrank E U = k} :=
    Fintype.ofFinite _
  rw [Nat.card_congr hpart, Nat.card_sigma]
  have hconst : ∀ U : {U : Submodule E V // U ≤ L₀.toSubmodule ∧ Module.finrank E U = k},
      Nat.card {L : LagrSubmodule B' // L.toSubmodule ⊓ L₀'.toSubmodule = U.1} =
        Nat.card ((starRingEnd E).eqLocusField (RingHom.id E)) ^
          ((Module.finrank E L₀.toSubmodule - k) ^ 2) := fun U ↦ by
    rw [natCard_lagr_inter_eq (hσ := hσ) hs hnd' L₀' L₁' hcompl U.2.1, U.2.2]
  simp_rw [hconst, Finset.sum_const, smul_eq_mul, Finset.card_univ,
    ← Nat.card_eq_fintype_card, Submodule.natCard_le_and_finrank_eq, mul_comm]

private lemma prod_add_one_eq_sum_qBinom (q₀ d : ℕ) :
    ∏ i ∈ Finset.range d, (q₀ ^ (2 * i + 1) + 1) =
      ∑ k ∈ Finset.range (d + 1), q₀ ^ ((d - k) ^ 2) * qBinom (q₀ ^ 2) d k := by
  have hreflect : ∀ d : ℕ,
      ∑ k ∈ Finset.range (d + 1), q₀ ^ ((d - k) ^ 2) * qBinom (q₀ ^ 2) d k =
        ∑ j ∈ Finset.range (d + 1), q₀ ^ (j ^ 2) * qBinom (q₀ ^ 2) d j := fun d ↦ by
    rw [← Finset.sum_range_reflect (fun k ↦ q₀ ^ ((d - k) ^ 2) * qBinom (q₀ ^ 2) d k) (d + 1)]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjle : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hidx : d + 1 - 1 - j = d - j := by omega
    have hidx2 : d - (d - j) = j := by omega
    rw [hidx, hidx2, qBinom_symm (q₀ ^ 2) hjle]
  rw [hreflect d]
  induction d with
  | zero => simp [Finset.range_one]
  | succ d ih =>
    have h0 : q₀ ^ (0 ^ 2) * qBinom (q₀ ^ 2) (d + 1) 0 = 1 := by simp
    have h0' : q₀ ^ (0 ^ 2) * qBinom (q₀ ^ 2) d 0 = 1 := by simp
    rw [Finset.prod_range_succ, mul_comm (∏ i ∈ Finset.range d, _), ih,
      Finset.sum_range_succ' _ (d + 1), h0]
    have hsplit : ∑ j ∈ Finset.range (d + 1),
        q₀ ^ ((j + 1) ^ 2) * qBinom (q₀ ^ 2) (d + 1) (j + 1) =
        q₀ ^ (2 * d + 1) * ∑ j ∈ Finset.range (d + 1), q₀ ^ (j ^ 2) * qBinom (q₀ ^ 2) d j +
          ∑ j ∈ Finset.range (d + 1), q₀ ^ ((j + 1) ^ 2) * qBinom (q₀ ^ 2) d (j + 1) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjle : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [qBinom_succ_succ_dual (q₀ ^ 2) d j, mul_add]
      congr 1
      rw [← mul_assoc, ← mul_assoc, ← pow_mul, ← pow_add, ← pow_add]
      congr 2
      have : (j + 1) ^ 2 + 2 * (d - j) = 2 * d + 1 + j ^ 2 := by
        zify [hjle]
        ring
      exact this
    have hsum_drop : ∑ j ∈ Finset.range (d + 1), q₀ ^ ((j + 1) ^ 2) * qBinom (q₀ ^ 2) d (j + 1) =
        ∑ j ∈ Finset.range d, q₀ ^ ((j + 1) ^ 2) * qBinom (q₀ ^ 2) d (j + 1) := by
      rw [Finset.sum_range_succ _ d, qBinom_eq_zero_of_lt (q₀ ^ 2) (Nat.lt_succ_self d),
        mul_zero, add_zero]
    rw [hsplit, hsum_drop]
    have hshift : ∑ j ∈ Finset.range d, q₀ ^ ((j + 1) ^ 2) * qBinom (q₀ ^ 2) d (j + 1) + 1 =
        ∑ j ∈ Finset.range (d + 1), q₀ ^ (j ^ 2) * qBinom (q₀ ^ 2) d j := by
      rw [Finset.sum_range_succ' _ d, h0']
    rw [← hshift]
    ring

/-- **Bruhat cell cardinality sum identity**:
`∏_{i=0}^{d-1} (q₀^(2i+1) + 1) = ∑_{k=0}^d q₀^((d-k)^2) * qBinom (q₀^2) d k`. -/
theorem natCard_lagrSubmodule_eq_sum_bruhatCells {E V : Type*} [Field E] [StarRing E] [Finite E]
    (hσ : FiniteField.IsQuadraticInvolution (starRingEnd E)) [AddCommGroup V] [Module E V]
    {B : V →ₗ⋆[E] V →ₗ[E] E} (L₀ : LagrSubmodule B) :
    ∏ i ∈ Finset.range (Module.finrank E L₀.toSubmodule),
        (Nat.card ((starRingEnd E).eqLocusField (RingHom.id E)) ^ (2 * i + 1) + 1) =
      ∑ k ∈ Finset.range (Module.finrank E L₀.toSubmodule + 1),
        Nat.card ((starRingEnd E).eqLocusField (RingHom.id E)) ^
            ((Module.finrank E L₀.toSubmodule - k) ^ 2) *
          qBinom (Nat.card E) (Module.finrank E L₀.toSubmodule) k := by
  rw [hσ.natCard_eq_natCard_eqLocusField_sq]
  exact prod_add_one_eq_sum_qBinom (Nat.card ((starRingEnd E).eqLocusField (RingHom.id E)))
    (Module.finrank E L₀.toSubmodule)

/-- Exact cardinality of the Lagrangian Grassmannian of a finite-dimensional nondegenerate
`ε`-Hermitian space `(V, B)` admitting a Lagrangian `L₀`:
`|Lagr(V, B)| = ∏_{i = 0}^{d - 1} (q₀^(2i + 1) + 1)`, where `d = dim_E L₀` and `q₀ = |E^σ|`. -/
theorem natCard_lagrSubmodule_eq_prod {E V : Type*} [Field E] [StarRing E] [Finite E]
    (hσ : FiniteField.IsQuadraticInvolution (starRingEnd E)) [AddCommGroup V] [Module E V]
    [FiniteDimensional E V] {B : V →ₗ⋆[E] V →ₗ[E] E} {ε : E}
    (hB : ∀ x y : V, star (B x y) = ε * B y x) (hε : star ε * ε = 1) (hnd : B.Nondegenerate)
    (L₀ : LagrSubmodule B) :
    Nat.card (LagrSubmodule B) =
      ∏ i ∈ Finset.range (Module.finrank E L₀.toSubmodule),
        (Nat.card ((starRingEnd E).eqLocusField (RingHom.id E)) ^ (2 * i + 1) + 1) := by
  classical
  let d := Module.finrank E L₀.toSubmodule
  have : Finite V := Module.finite_of_finite E
  have : Finite (Submodule E V) := Finite.of_injective (fun S : Submodule E V ↦ (S : Set V))
    SetLike.coe_injective
  have : Finite (LagrSubmodule B) := Finite.of_injective LagrSubmodule.toSubmodule
    fun _ _ h ↦ LagrSubmodule.ext h
  have hpart : LagrSubmodule B ≃
      Σ k : Finset.range (d + 1), {L : LagrSubmodule B // bruhatIntersectionDim L₀ L = k.1} :=
    { toFun := fun L ↦ ⟨⟨bruhatIntersectionDim L₀ L,
        Finset.mem_range.mpr (Nat.lt_succ_of_le (bruhatIntersectionDim_le L₀ L))⟩, ⟨L, rfl⟩⟩
      invFun := fun p ↦ p.2.1
      left_inv := fun _ ↦ rfl
      right_inv := by
        rintro ⟨⟨k, hk⟩, ⟨L, hL⟩⟩
        dsimp only at hL
        subst hL
        rfl }
  have hsum : Nat.card (LagrSubmodule B) =
      ∑ k ∈ Finset.range (d + 1),
        Nat.card {L : LagrSubmodule B // bruhatIntersectionDim L₀ L = k} := by
    rw [Nat.card_congr hpart, Nat.card_sigma, ← Finset.sum_coe_sort (Finset.range (d + 1))]
  rw [hsum, natCard_lagrSubmodule_eq_sum_bruhatCells hσ L₀]
  refine Finset.sum_congr rfl fun k _hk ↦ ?_
  exact natCard_bruhatCell_eq hσ hB hε hnd L₀

end BruhatCellCounts

/-! ### 4. Finite-Field Complementary Lagrangian and Bruhat Count Witnesses -/

/-- **Concrete Bruhat geometry and dual polar count witnesses** across characteristic `2`
(`𝔽₄/𝔽₂`, `n = 2`: `|Lagr| = 27 = 16 + 10 + 1`) and characteristic `3` (`𝔽₉/𝔽₃`, `n = 1`:
`|Lagr| = 4 = 3 + 1`), including characteristic-`2` complementary Lagrangian existence. -/
private theorem exists_bruhat_geometry_witnesses :
    (let E₂ := GaloisField 2 2
     let σ₂ := iterateFrobenius E₂ 2 1
     ∃ (hσ₂ : Function.Involutive σ₂),
       let _ : StarRing E₂ := starRingOfInvolutive σ₂ hσ₂
       let B₂ := matrixSesqForm (starRingEnd E₂) (1 : Matrix (Fin 2) (Fin 2) E₂)
       ∃ (hnd₂ : B₂.Nondegenerate),
         (∃ N : LagrSubmodule (doubledForm B₂),
           IsCompl (antiDiagLagr B₂ hnd₂.2).toSubmodule N.toSubmodule) ∧
         Nat.card (LagrSubmodule (doubledForm B₂)) = 27 ∧
         Nat.card {L : LagrSubmodule (doubledForm B₂) //
           bruhatIntersectionDim (antiDiagLagr B₂ hnd₂.2) L = 0} = 16 ∧
         Nat.card {L : LagrSubmodule (doubledForm B₂) //
           bruhatIntersectionDim (antiDiagLagr B₂ hnd₂.2) L = 1} = 10) ∧
    (let E₃ := GaloisField 3 2
     let σ₃ := iterateFrobenius E₃ 3 1
     ∃ (hσ₃ : Function.Involutive σ₃),
       let _ : StarRing E₃ := starRingOfInvolutive σ₃ hσ₃
       let B₃ := matrixSesqForm (starRingEnd E₃) (1 : Matrix (Fin 1) (Fin 1) E₃)
       ∃ (hnd₃ : B₃.Nondegenerate),
         Nat.card (LagrSubmodule (doubledForm B₃)) = 4 ∧
         Nat.card {L : LagrSubmodule (doubledForm B₃) //
           bruhatIntersectionDim (antiDiagLagr B₃ hnd₃.2) L = 0} = 3) := by
  refine ⟨?_, ?_⟩
  · let E₂ := GaloisField 2 2
    let σ₂ := iterateFrobenius E₂ 2 1
    have : Fact (Nat.Prime 2) := ⟨by decide⟩
    have hσ₂ : FiniteField.IsQuadraticInvolution σ₂ :=
      FiniteField.isQuadraticInvolution_iterateFrobenius (by rw [GaloisField.card 2 2 two_ne_zero])
    let _ : StarRing E₂ := starRingOfInvolutive σ₂ hσ₂.involutive
    have hstar₂ : starRingEnd E₂ = σ₂ := starRingEnd_starRingOfInvolutive σ₂ hσ₂.involutive
    have instQ₂ : FiniteField.IsQuadraticInvolution (starRingEnd E₂) := hstar₂ ▸ hσ₂
    let B₂ := matrixSesqForm (starRingEnd E₂) (1 : Matrix (Fin 2) (Fin 2) E₂)
    have hnd₂ : B₂.Nondegenerate :=
      (nondegenerate_matrixSesqForm_iff (1 : Matrix (Fin 2) (Fin 2) E₂)).mpr isUnit_one
    have hB₂ : ∀ x y, star (B₂ x y) = (1 : E₂) * B₂ y x :=
      (epsilonHermitian_matrixSesqForm_iff (σ := starRingEnd E₂) (star_involutive (R := E₂))
        1 (1 : E₂)).mpr (by ext i j; by_cases hij : i = j <;> simp [hij])
    have hdb : Module.finrank E₂ (antiDiagLagr B₂ hnd₂.2).toSubmodule = 2 := by
      have h2 := (antiDiagLagr B₂ hnd₂.2).two_mul_finrank_eq (nondegenerate_doubledForm hnd₂)
      rw [Module.finrank_prod, Module.finrank_fin_fun] at h2
      omega
    have hcardE₂ : Nat.card E₂ = 4 := by
      dsimp only [E₂]
      rw [GaloisField.card 2 2 two_ne_zero]
      norm_num
    have hcardF₂ : Nat.card ((starRingEnd E₂).eqLocusField (RingHom.id E₂)) = 2 := by
      have hsq := instQ₂.natCard_eq_natCard_eqLocusField_sq
      rw [hcardE₂] at hsq
      nlinarith
    refine ⟨hσ₂.involutive, hnd₂, exists_compl_lagr_of_lagr instQ₂.ne_id
        (epsilonHermitian_doubledForm hB₂) (by simp) (nondegenerate_doubledForm hnd₂)
        (antiDiagLagr B₂ hnd₂.2), ?_, ?_, ?_⟩
    · rw [natCard_lagrSubmodule_eq_prod instQ₂ (epsilonHermitian_doubledForm hB₂) (by simp)
        (nondegenerate_doubledForm hnd₂) (antiDiagLagr B₂ hnd₂.2), hdb, hcardF₂]
      decide
    · rw [natCard_bruhatCell_eq instQ₂ (epsilonHermitian_doubledForm hB₂) (by simp)
        (nondegenerate_doubledForm hnd₂) (antiDiagLagr B₂ hnd₂.2), hdb,
        hcardF₂, hcardE₂]
      simp [qBinom_zero_right]
    · rw [natCard_bruhatCell_eq instQ₂ (epsilonHermitian_doubledForm hB₂) (by simp)
        (nondegenerate_doubledForm hnd₂) (antiDiagLagr B₂ hnd₂.2), hdb,
        hcardF₂, hcardE₂]
      simp [qBinom_one_right]
  · let E₃ := GaloisField 3 2
    let σ₃ := iterateFrobenius E₃ 3 1
    have : Fact (Nat.Prime 3) := ⟨by decide⟩
    have hσ₃ : FiniteField.IsQuadraticInvolution σ₃ :=
      FiniteField.isQuadraticInvolution_iterateFrobenius (by rw [GaloisField.card 3 2 two_ne_zero])
    let _ : StarRing E₃ := starRingOfInvolutive σ₃ hσ₃.involutive
    have hstar₃ : starRingEnd E₃ = σ₃ := starRingEnd_starRingOfInvolutive σ₃ hσ₃.involutive
    have instQ₃ : FiniteField.IsQuadraticInvolution (starRingEnd E₃) := hstar₃ ▸ hσ₃
    let B₃ := matrixSesqForm (starRingEnd E₃) (1 : Matrix (Fin 1) (Fin 1) E₃)
    have hnd₃ : B₃.Nondegenerate :=
      (nondegenerate_matrixSesqForm_iff (1 : Matrix (Fin 1) (Fin 1) E₃)).mpr isUnit_one
    have hB₃ : ∀ x y, star (B₃ x y) = (1 : E₃) * B₃ y x :=
      (epsilonHermitian_matrixSesqForm_iff (σ := starRingEnd E₃) (star_involutive (R := E₃))
        1 (1 : E₃)).mpr (by ext i j; by_cases hij : i = j <;> simp [hij])
    have hdb : Module.finrank E₃ (antiDiagLagr B₃ hnd₃.2).toSubmodule = 1 := by
      have h2 := (antiDiagLagr B₃ hnd₃.2).two_mul_finrank_eq (nondegenerate_doubledForm hnd₃)
      rw [Module.finrank_prod, Module.finrank_fin_fun] at h2
      omega
    have hcardE₃ : Nat.card E₃ = 9 := by
      dsimp only [E₃]
      rw [GaloisField.card 3 2 two_ne_zero]
      norm_num
    have hcardF₃ : Nat.card ((starRingEnd E₃).eqLocusField (RingHom.id E₃)) = 3 := by
      have hsq := instQ₃.natCard_eq_natCard_eqLocusField_sq
      rw [hcardE₃] at hsq
      nlinarith
    refine ⟨hσ₃.involutive, hnd₃, ?_, ?_⟩
    · rw [natCard_lagrSubmodule_eq_prod instQ₃ (epsilonHermitian_doubledForm hB₃) (by simp)
        (nondegenerate_doubledForm hnd₃) (antiDiagLagr B₃ hnd₃.2), hdb, hcardF₃]
      decide
    · rw [natCard_bruhatCell_eq instQ₃ (epsilonHermitian_doubledForm hB₃) (by simp)
        (nondegenerate_doubledForm hnd₃) (antiDiagLagr B₃ hnd₃.2), hdb,
        hcardF₃, hcardE₃]
      simp [qBinom_zero_right]

end DoubledUnitary

end PaperLib
