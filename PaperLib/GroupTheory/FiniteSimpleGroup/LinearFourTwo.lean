module

public import Mathlib.GroupTheory.Solvable
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.PGroup
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.GeneralLinearGroup.Basic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card

/-!
# Solvable Subgroups of `GL (Fin 4) (ZMod 2)`

This module gives a proof under standard Lean axioms that no solvable subgroup of `GL (Fin 4)
(ZMod 2)` has order
divisible by `35`, eliminating `3`-homogeneous solvable subgroups of degree `16` in the
Liebeck–Praeger–Saxl alternating factorization theorem.

## Main declarations

- `Equiv.Perm.not_dvd_35_of_isSolvable_subgroup_gl_four_two`: for any solvable subgroup
  `R ≤ GL (Fin 4) (ZMod 2)`, `¬ (35 ∣ Nat.card R)`.
-/

@[expose] public section

open Subgroup

namespace Equiv.Perm

/-- Cardinality of `U ≃ₗ[ZMod 2] U` for a finite `ZMod 2`-space `U`. -/
private lemma card_linearEquiv_zmod_two
    {U : Type*} [AddCommGroup U] [Module (ZMod 2) U] [Finite U] :
    Nat.card (U ≃ₗ[ZMod 2] U) =
      ∏ i : Fin (Module.finrank (ZMod 2) U),
        (2 ^ Module.finrank (ZMod 2) U - 2 ^ i.val) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let b := Module.finBasis (ZMod 2) U
  let eU : U ≃ₗ[ZMod 2] (Fin (Module.finrank (ZMod 2) U) → ZMod 2) := b.equivFun
  let eAut : (U ≃ₗ[ZMod 2] U) ≃*
      ((Fin (Module.finrank (ZMod 2) U) → ZMod 2) ≃ₗ[ZMod 2]
        (Fin (Module.finrank (ZMod 2) U) → ZMod 2)) :=
    { toFun := fun f ↦ eU.symm.trans (f.trans eU)
      invFun := fun f ↦ eU.trans (f.trans eU.symm)
      left_inv := fun f ↦ by ext x; simp
      right_inv := fun f ↦ by ext x; simp
      map_mul' := fun f g ↦ by ext x; simp }
  let eGL : (U ≃ₗ[ZMod 2] U) ≃* GL (Fin (Module.finrank (ZMod 2) U)) (ZMod 2) :=
    eAut.trans ((LinearMap.GeneralLinearGroup.generalLinearEquiv
      (R := ZMod 2) (M := Fin (Module.finrank (ZMod 2) U) → ZMod 2)).symm.trans
        Matrix.GeneralLinearGroup.toLin.symm)
  rw [Nat.card_congr eGL.toEquiv]
  have h := Matrix.card_GL_field (n := Module.finrank (ZMod 2) U) (𝔽 := ZMod 2)
  simpa [Nat.card_zmod] using h

/-- For a vector space `U` over `ZMod 2` of `finrank ≤ 3`, `5 ∤ Nat.card (U ≃ₗ[ZMod 2] U)`. -/
private lemma not_five_dvd_card_linearEquiv_of_finrank_le_three
    {U : Type*} [AddCommGroup U] [Module (ZMod 2) U] [Finite U]
    (hdim : Module.finrank (ZMod 2) U ≤ 3) :
    ¬ (5 ∣ Nat.card (U ≃ₗ[ZMod 2] U)) := by
  rw [card_linearEquiv_zmod_two]
  interval_cases (Module.finrank (ZMod 2) U) <;> decide

/-- For a vector space `U` over `ZMod 2` of `finrank ≤ 2`, `7 ∤ Nat.card (U ≃ₗ[ZMod 2] U)`. -/
private lemma not_seven_dvd_card_linearEquiv_of_finrank_le_two
    {U : Type*} [AddCommGroup U] [Module (ZMod 2) U] [Finite U]
    (hdim : Module.finrank (ZMod 2) U ≤ 2) :
    ¬ (7 ∣ Nat.card (U ≃ₗ[ZMod 2] U)) := by
  rw [card_linearEquiv_zmod_two]
  interval_cases (Module.finrank (ZMod 2) U) <;> decide

/-- A linear automorphism `g` of a `ZMod 2`-space that stabilizes a subspace `W` and acts
trivially on both `W` and `V ⧸ W` satisfies `g * g = 1`. -/
private lemma sq_eq_one_of_trivial_on_sub_and_quot
    {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    {W : Submodule (ZMod 2) V} (g : V ≃ₗ[ZMod 2] V)
    (hW : ∀ w ∈ W, g w = w) (hQ : ∀ v : V, g v - v ∈ W) :
    g * g = 1 := by
  ext v
  have h1 : g (g v - v) = g v - v := hW _ (hQ v)
  rw [map_sub] at h1
  have h2 : g (g v) = g v + g v - v := by
    calc g (g v) = (g (g v) - g v) + g v := by abel
      _ = (g v - v) + g v := by rw [h1]
      _ = g v + g v - v := by abel
  have hdouble : g v + g v = 0 := by
    have : (2 : ℕ) • g v = 0 := by
      rw [← Nat.cast_smul_eq_nsmul (ZMod 2) 2 (g v)]
      have h20 : ((2 : ℕ) : ZMod 2) = 0 := rfl
      rw [h20, zero_smul]
    simpa [two_nsmul] using this
  have hneg : -v = v := by
    have : v + v = 0 := by
      have h2 : (2 : ℕ) • v = 0 := by
        rw [← Nat.cast_smul_eq_nsmul (ZMod 2) 2 v]
        have h20 : ((2 : ℕ) : ZMod 2) = 0 := rfl
        rw [h20, zero_smul]
      simpa [two_nsmul] using h2
    exact neg_eq_of_add_eq_zero_left this
  change g (g v) = v
  rw [h2, hdouble, zero_sub, hneg]

/-- Every nontrivial finite solvable group has a nontrivial normal abelian subgroup. -/
private lemma exists_normal_abelian_ne_bot_of_isSolvable {G : Type*} [Group G]
    [Group.IsSolvable G] (hne : Nontrivial G) :
    ∃ A : Subgroup G, A.Normal ∧ A ≠ ⊥ ∧ ∀ a ∈ A, ∀ b ∈ A, a * b = b * a := by
  classical
  have htop_ne : (⊤ : Subgroup G) ≠ ⊥ := by
    obtain ⟨x, y, hxy⟩ := hne
    intro h
    have hx : x = 1 := Subgroup.mem_bot.mp (h ▸ Subgroup.mem_top x)
    have hy : y = 1 := Subgroup.mem_bot.mp (h ▸ Subgroup.mem_top y)
    exact hxy (hx.trans hy.symm)
  obtain ⟨n, hn⟩ := (inferInstance : Group.IsSolvable G).solvable
  have hex : ∃ k : ℕ, Subgroup.derivedSeries G k = ⊥ := ⟨n, hn⟩
  let m := Nat.find hex
  have hm0 : Subgroup.derivedSeries G m = ⊥ := Nat.find_spec hex
  have hm_pos : 0 < m := by
    by_contra h0
    have : m = 0 := by omega
    rw [this, Subgroup.derivedSeries_zero] at hm0
    exact htop_ne hm0
  let k := m - 1
  have hk_ne : Subgroup.derivedSeries G k ≠ ⊥ := Nat.find_min hex (by omega)
  have hk_succ : Subgroup.derivedSeries G (k + 1) = ⊥ := by rwa [Nat.sub_add_cancel hm_pos]
  refine ⟨Subgroup.derivedSeries G k, Subgroup.derivedSeries_normal G k, hk_ne, fun a ha b hb ↦ ?_⟩
  have hcomm : a * b * a⁻¹ * b⁻¹ ∈ Subgroup.derivedSeries G (k + 1) := by
    rw [Subgroup.derivedSeries_succ]
    exact Subgroup.commutator_mem_commutator ha hb
  rw [hk_succ, Subgroup.mem_bot] at hcomm
  have h1 : a * b * a⁻¹ = b := mul_inv_eq_one.mp hcomm
  exact mul_inv_eq_iff_eq_mul.mp h1

/-- No solvable subgroup of `GL (Fin 4) (ZMod 2)` has order divisible by `35`. -/
theorem not_dvd_35_of_isSolvable_subgroup_gl_four_two
    {R : Subgroup (GL (Fin 4) (ZMod 2))} (hSolv : Group.IsSolvable R) :
    ¬ (35 ∣ Nat.card R) := by
  classical
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  intro h35
  let V := Fin 4 → ZMod 2
  let toLinEq : GL (Fin 4) (ZMod 2) ≃* (V ≃ₗ[ZMod 2] V) :=
    Matrix.GeneralLinearGroup.toLin.trans
      (LinearMap.GeneralLinearGroup.generalLinearEquiv (R := ZMod 2) (M := V))
  have hGL_card : Nat.card (GL (Fin 4) (ZMod 2)) = 20160 := by
    rw [Matrix.card_GL_field, ZMod.card]
    decide
  have hR_dvd : Nat.card R ∣ 20160 := hGL_card ▸ Subgroup.card_subgroup_dvd_card R
  have h5R : 5 ∣ Nat.card R := dvd_trans (by decide : 5 ∣ 35) h35
  have h7R : 7 ∣ Nat.card R := dvd_trans (by decide : 7 ∣ 35) h35
  have hR_nt : Nontrivial R :=
    Finite.one_lt_card_iff_nontrivial.mp (by
      have := Nat.le_of_dvd Nat.card_pos h35; omega)
  obtain ⟨A, hAnorm, hAne, hAcomm⟩ := exists_normal_abelian_ne_bot_of_isSolvable (G := R) hR_nt
  have hA_gt1 : 1 < Nat.card A := by
    by_contra hle
    have h1 : Nat.card A = 1 := by have := Nat.card_pos (α := A); omega
    apply hAne
    rw [eq_bot_iff]
    intro x hx
    have hsub := Finite.card_le_one_iff_subsingleton.mp (by omega : Nat.card A ≤ 1)
    exact congrArg Subtype.val (Subsingleton.elim (⟨x, hx⟩ : A) 1)
  obtain ⟨r, hr, hrA⟩ := Nat.exists_prime_and_dvd (by omega : Nat.card A ≠ 1)
  let N : Subgroup R :=
    { carrier := {a | a ∈ A ∧ a ^ r = 1}
      one_mem' := ⟨A.one_mem, one_pow r⟩
      mul_mem' := fun {a b} ha hb ↦ ⟨A.mul_mem ha.1 hb.1, by
        rw [(Commute.mul_pow (hAcomm a ha.1 b hb.1) r), ha.2, hb.2, one_mul]⟩
      inv_mem' := fun {a} ha ↦ ⟨A.inv_mem ha.1, by rw [inv_pow, ha.2, inv_one]⟩ }
  have hN_norm : N.Normal := by
    constructor
    intro a ha g
    refine ⟨hAnorm.conj_mem a ha.1 g, ?_⟩
    rw [conj_pow, ha.2, mul_one, mul_inv_cancel]
  have hN_ne : N ≠ ⊥ := by
    have : Fact r.Prime := ⟨hr⟩
    obtain ⟨⟨a, haA⟩, ha_ord⟩ := exists_prime_orderOf_dvd_card' r hrA
    intro hbot
    have haN : a ∈ N := ⟨haA, by
      have : orderOf a = r := by simpa [Subgroup.orderOf_coe] using ha_ord
      rw [← this, pow_orderOf_eq_one]⟩
    rw [hbot, Subgroup.mem_bot] at haN
    have : orderOf (⟨a, haA⟩ : A) = 1 := by
      rw [show (⟨a, haA⟩ : A) = 1 from Subtype.ext haN, orderOf_one]
    have := hr.two_le
    omega
  have hN_pgrp : IsPGroup r N := by
    intro ⟨a, haN⟩
    refine ⟨1, Subtype.ext ?_⟩
    simpa using haN.2
  have hN_dvd : Nat.card N ∣ 20160 := (Subgroup.card_subgroup_dvd_card N).trans hR_dvd
  let W : Submodule (ZMod 2) V :=
    { carrier := {v : V | ∀ g ∈ N, toLinEq g.1 v = v}
      add_mem' := fun {u v} hu hv g hg ↦ by rw [map_add, hu g hg, hv g hg]
      zero_mem' := fun g _ ↦ map_zero _
      smul_mem' := fun c {v} hv g hg ↦ by rw [map_smul, hv g hg] }
  have hW_stab : ∀ (g : R) (w : V), w ∈ W → toLinEq g.1 w ∈ W := by
    intro g w hw a ha
    have hconj : g⁻¹ * a * g ∈ N := by
      simpa using hN_norm.conj_mem a ha g⁻¹
    have h1 := hw _ hconj
    have h2 : toLinEq (g.1 * (g⁻¹ * a * g).1) w = toLinEq g.1 w := by
      rw [map_mul, mul_apply_eq_comp, h1]
    have h3 : g.1 * (g⁻¹ * a * g).1 = a.1 * g.1 := by
      change g.1 * (g.1⁻¹ * a.1 * g.1) = a.1 * g.1; group
    rwa [h3, map_mul, mul_apply_eq_comp] at h2
  have hW_ne_top : W ≠ ⊤ := by
    intro htop
    apply hN_ne
    rw [eq_bot_iff]
    intro a ha
    rw [Subgroup.mem_bot]
    apply Subtype.ext
    apply toLinEq.injective
    apply LinearEquiv.ext
    intro v
    have hv : v ∈ W := htop ▸ Submodule.mem_top
    simpa using hv a ha
  -- Claim 1: `W = ⊥` (otherwise an element of order 5 in `R` squares to 1).
  have hW_bot : W = ⊥ := by
    by_contra hW_ne_bot
    have hdimV : Module.finrank (ZMod 2) V = 4 := by simp [V]
    have hdimW_pos : 1 ≤ Module.finrank (ZMod 2) W := by
      by_contra h0
      exact hW_ne_bot (Submodule.finrank_eq_zero.mp (by omega))
    have hdimW_lt : Module.finrank (ZMod 2) W < 4 := by
      by_contra hge
      have hle := Submodule.finrank_le W
      exact hW_ne_top (Submodule.eq_top_of_finrank_eq (by omega))
    have hdimQ : Module.finrank (ZMod 2) (V ⧸ W) ≤ 3 := by
      have hadd := Submodule.finrank_quotient_add_finrank W
      omega
    have : Fact (Nat.Prime 5) := ⟨by decide⟩
    obtain ⟨x, hx_ord⟩ := exists_prime_orderOf_dvd_card' (G := R) 5 h5R
    let gx : V ≃ₗ[ZMod 2] V := toLinEq x.1
    have hgxW : ∀ w ∈ W, gx w ∈ W := fun w hw ↦ hW_stab x w hw
    have hgxInvW : ∀ w ∈ W, gx.symm w ∈ W := fun w hw ↦ by
      have := hW_stab x⁻¹ w hw
      rwa [Subgroup.coe_inv, map_inv] at this
    let gxSub : W ≃ₗ[ZMod 2] W :=
      { toFun := fun w ↦ ⟨gx w.1, hgxW w.1 w.2⟩
        invFun := fun w ↦ ⟨gx.symm w.1, hgxInvW w.1 w.2⟩
        left_inv := fun w ↦ Subtype.ext (gx.symm_apply_apply w.1)
        right_inv := fun w ↦ Subtype.ext (gx.apply_symm_apply w.1)
        map_add' := fun u v ↦ Subtype.ext (map_add gx u.1 v.1)
        map_smul' := fun c u ↦ Subtype.ext (map_smul gx c u.1) }
    let gxQuot : (V ⧸ W) ≃ₗ[ZMod 2] (V ⧸ W) :=
      LinearEquiv.ofLinearMap
        (Submodule.mapQ W W gx.toLinearMap fun w hw ↦ hgxW w hw)
        (Submodule.mapQ W W gx.symm.toLinearMap fun w hw ↦ hgxInvW w hw)
        (by ext v; simp [Submodule.mapQ_apply])
        (by ext v; simp [Submodule.mapQ_apply])
    have hgx_pow5 : gx ^ 5 = 1 := by
      rw [← map_pow, show x.1 ^ 5 = (x ^ 5 : R).1 from rfl, ← hx_ord, pow_orderOf_eq_one]
      exact map_one _
    have hgxSub_pow5 : gxSub ^ 5 = 1 := by
      have hpow : ∀ k : ℕ, ∀ w : W, ((gxSub ^ k) w).1 = (gx ^ k) w.1 := by
        intro k
        induction k with
        | zero => intro w; rfl
        | succ k ih =>
          intro w
          rw [pow_succ, pow_succ, mul_apply_eq_comp, mul_apply_eq_comp]
          exact ih ⟨gx w.1, hgxW w.1 w.2⟩
      apply LinearEquiv.ext
      intro w
      apply Subtype.ext
      rw [hpow 5 w, hgx_pow5]; rfl
    have hgxQuot_pow5 : gxQuot ^ 5 = 1 := by
      have hpow : ∀ k : ℕ, ∀ v : V,
          (gxQuot ^ k) (Submodule.Quotient.mk v) = Submodule.Quotient.mk ((gx ^ k) v) := by
        intro k
        induction k with
        | zero => intro v; rfl
        | succ k ih =>
          intro v
          rw [pow_succ, pow_succ, mul_apply_eq_comp, mul_apply_eq_comp]
          have h1 : gxQuot (Submodule.Quotient.mk v) = Submodule.Quotient.mk (gx v) := rfl
          rw [h1, ih (gx v)]
      apply LinearEquiv.ext
      intro q
      induction q using Submodule.Quotient.induction_on with
      | _ v =>
        change (gxQuot ^ 5) (Submodule.Quotient.mk v) = Submodule.Quotient.mk v
        rw [hpow 5 v, hgx_pow5]; rfl
    have hgxSub_one : gxSub = 1 := by
      have hdvd : orderOf gxSub ∣ 5 := orderOf_dvd_iff_pow_eq_one.mpr hgxSub_pow5
      rcases (by decide : Nat.Prime 5).eq_one_or_self_of_dvd _ hdvd with h1 | h5
      · exact orderOf_eq_one_iff.mp h1
      · exfalso
        exact not_five_dvd_card_linearEquiv_of_finrank_le_three (by omega)
          (h5 ▸ orderOf_dvd_natCard gxSub)
    have hgxQuot_one : gxQuot = 1 := by
      have hdvd : orderOf gxQuot ∣ 5 := orderOf_dvd_iff_pow_eq_one.mpr hgxQuot_pow5
      rcases (by decide : Nat.Prime 5).eq_one_or_self_of_dvd _ hdvd with h1 | h5
      · exact orderOf_eq_one_iff.mp h1
      · exfalso
        exact not_five_dvd_card_linearEquiv_of_finrank_le_three hdimQ
          (h5 ▸ orderOf_dvd_natCard gxQuot)
    have hgx_sq : gx * gx = 1 := sq_eq_one_of_trivial_on_sub_and_quot gx
      (fun w hw ↦ congrArg Subtype.val (LinearEquiv.congr_fun hgxSub_one ⟨w, hw⟩))
      (fun v ↦ (Submodule.Quotient.eq W).mp
        (LinearEquiv.congr_fun hgxQuot_one (Submodule.Quotient.mk v)))
    have hx_sq : x ^ 2 = 1 := by
      apply Subtype.ext; apply toLinEq.injective
      rw [show (x ^ 2 : R).1 = x.1 * x.1 from by rw [sq]; rfl, map_mul, hgx_sq, Subgroup.coe_one,
        map_one]
    have h25 : orderOf x ∣ 2 := orderOf_dvd_iff_pow_eq_one.mpr hx_sq
    rw [hx_ord] at h25; omega
  -- Claim 2: An element `y ∈ R` of order 7 has a unique nonzero fixed vector `v₀ ∈ V`.
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  obtain ⟨y, hy_ord⟩ := exists_prime_orderOf_dvd_card' (G := R) 7 h7R
  let gy : V ≃ₗ[ZMod 2] V := toLinEq y.1
  let Uy : Submodule (ZMod 2) V :=
    { carrier := {v : V | gy v = v}
      add_mem' := fun {u v} hu hv ↦ by
        change gy (u + v) = u + v; rw [map_add, show gy u = u from hu, show gy v = v from hv]
      zero_mem' := map_zero _
      smul_mem' := fun c {v} hv ↦ by
        change gy (c • v) = c • v; rw [map_smul, show gy v = v from hv] }
  have hgy_pow7 : gy ^ 7 = 1 := by
    rw [← map_pow, show y.1 ^ 7 = (y ^ 7 : R).1 from rfl, ← hy_ord, pow_orderOf_eq_one]
    exact map_one _
  have hcard_nz : Nat.card {v : V // v ≠ 0} = 15 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype_compl, Fintype.card_subtype_eq]
    have hV : Fintype.card V = 16 := by simp [V]
    omega
  have hpgY : IsPGroup 7 (Subgroup.zpowers y) := by
    rw [IsPGroup.iff_card]
    exact ⟨1, by rw [Nat.card_zpowers, hy_ord, pow_one]⟩
  have hUy_ne_bot : Uy ≠ ⊥ := by
    intro hbot
    let act : Subgroup.zpowers y →* Perm {v : V // v ≠ 0} :=
      { toFun := fun g ↦
          { toFun := fun v ↦ ⟨toLinEq g.1.1 v.1, fun h0 ↦ v.2 ((toLinEq g.1.1).injective
              (h0.trans (map_zero _).symm))⟩
            invFun := fun v ↦ ⟨(toLinEq g.1.1).symm v.1, fun h0 ↦
              v.2 ((toLinEq g.1.1).symm.injective (h0.trans (map_zero _).symm))⟩
            left_inv := fun v ↦ Subtype.ext ((toLinEq g.1.1).symm_apply_apply v.1)
            right_inv := fun v ↦ Subtype.ext ((toLinEq g.1.1).apply_symm_apply v.1) }
        map_one' := Equiv.ext fun v ↦ Subtype.ext (by simp)
        map_mul' := fun g₁ g₂ ↦ Equiv.ext fun v ↦ Subtype.ext (by simp) }
    let _ : MulAction (Subgroup.zpowers y) {v : V // v ≠ 0} := MulAction.compHom _ act
    have hfix_mod := hpgY.card_modEq_card_fixedPoints {v : V // v ≠ 0}
    have hfix_empty : IsEmpty (MulAction.fixedPoints (Subgroup.zpowers y) {v : V // v ≠ 0}) := by
      refine ⟨fun ⟨v, hv⟩ ↦ ?_⟩
      have hgyv : gy v.1 = v.1 := congrArg Subtype.val (hv ⟨y, Subgroup.mem_zpowers y⟩)
      have hv0 : v.1 = 0 := by
        have : v.1 ∈ Uy := hgyv
        rwa [hbot, Submodule.mem_bot] at this
      exact v.2 hv0
    have hcard_fix :
        Nat.card (MulAction.fixedPoints (Subgroup.zpowers y) {v : V // v ≠ 0}) = 0 := by
      rw [Nat.card_eq_fintype_card]; exact Fintype.card_eq_zero
    rw [hcard_nz, hcard_fix] at hfix_mod
    have : 7 ∣ 15 := Nat.dvd_of_mod_eq_zero hfix_mod
    omega
  have hdimUy : Module.finrank (ZMod 2) Uy = 1 := by
    have hdimV : Module.finrank (ZMod 2) V = 4 := by simp [V]
    have hpos : 1 ≤ Module.finrank (ZMod 2) Uy := by
      by_contra h0; exact hUy_ne_bot (Submodule.finrank_eq_zero.mp (by omega))
    by_contra hne1
    have hge2 : 2 ≤ Module.finrank (ZMod 2) Uy := by omega
    have hdimQ : Module.finrank (ZMod 2) (V ⧸ Uy) ≤ 2 := by
      have := Submodule.finrank_quotient_add_finrank Uy; omega
    have hgyUy : ∀ w ∈ Uy, gy w ∈ Uy := fun w hw ↦ by
      change gy (gy w) = gy w; rw [show gy w = w from hw]; exact hw
    have hgyInvUy : ∀ w ∈ Uy, gy.symm w ∈ Uy := fun w hw ↦ by
      change gy (gy.symm w) = gy.symm w
      rw [gy.apply_symm_apply]
      exact gy.injective (by rw [gy.apply_symm_apply, show gy w = w from hw])
    let gyQuot : (V ⧸ Uy) ≃ₗ[ZMod 2] (V ⧸ Uy) :=
      LinearEquiv.ofLinearMap
        (Submodule.mapQ Uy Uy gy.toLinearMap fun w hw ↦ hgyUy w hw)
        (Submodule.mapQ Uy Uy gy.symm.toLinearMap fun w hw ↦ hgyInvUy w hw)
        (by ext v; simp [Submodule.mapQ_apply])
        (by ext v; simp [Submodule.mapQ_apply])
    have hgyQuot_pow7 : gyQuot ^ 7 = 1 := by
      have hpow : ∀ k : ℕ, ∀ v : V,
          (gyQuot ^ k) (Submodule.Quotient.mk v) = Submodule.Quotient.mk ((gy ^ k) v) := by
        intro k
        induction k with
        | zero => intro v; rfl
        | succ k ih =>
          intro v
          rw [pow_succ, pow_succ, mul_apply_eq_comp, mul_apply_eq_comp]
          have h1 : gyQuot (Submodule.Quotient.mk v) = Submodule.Quotient.mk (gy v) := rfl
          rw [h1, ih (gy v)]
      apply LinearEquiv.ext
      intro q
      induction q using Submodule.Quotient.induction_on with
      | _ v =>
        change (gyQuot ^ 7) (Submodule.Quotient.mk v) = Submodule.Quotient.mk v
        rw [hpow 7 v, hgy_pow7]; rfl
    have hgyQuot_one : gyQuot = 1 := by
      have hdvd : orderOf gyQuot ∣ 7 := orderOf_dvd_iff_pow_eq_one.mpr hgyQuot_pow7
      rcases (by decide : Nat.Prime 7).eq_one_or_self_of_dvd _ hdvd with h1 | h7
      · exact orderOf_eq_one_iff.mp h1
      · exfalso
        exact not_seven_dvd_card_linearEquiv_of_finrank_le_two hdimQ
          (h7 ▸ orderOf_dvd_natCard gyQuot)
    have hgy_sq : gy * gy = 1 := sq_eq_one_of_trivial_on_sub_and_quot gy
      (fun w hw ↦ hw)
      (fun v ↦ (Submodule.Quotient.eq Uy).mp
        (LinearEquiv.congr_fun hgyQuot_one (Submodule.Quotient.mk v)))
    have hy_sq : y ^ 2 = 1 := by
      apply Subtype.ext; apply toLinEq.injective
      rw [show (y ^ 2 : R).1 = y.1 * y.1 from by rw [sq]; rfl, map_mul, hgy_sq, Subgroup.coe_one,
        map_one]
    have h27 : orderOf y ∣ 2 := orderOf_dvd_iff_pow_eq_one.mpr hy_sq
    rw [hy_ord] at h27; omega
  have hUy_card : Nat.card Uy = 2 := by
    have h := Module.natCard_eq_pow_finrank (K := ZMod 2) (V := Uy)
    rw [hdimUy, Nat.card_zmod, pow_one] at h; exact h
  obtain ⟨v₀, hv₀Uy, hv₀_ne⟩ : ∃ v₀ : V, v₀ ∈ Uy ∧ v₀ ≠ 0 := by
    by_contra h; push Not at h
    apply hUy_ne_bot; rw [eq_bot_iff]
    intro v hv; rw [Submodule.mem_bot]; exact h v hv
  have hUy_uniq : ∀ v : V, v ∈ Uy → v ≠ 0 → v = v₀ := by
    intro v hv hvne
    by_contra hne
    have hne' : v₀ ≠ v := fun h ↦ hne h.symm
    have h3 : 3 ≤ ({⟨0, Uy.zero_mem⟩, ⟨v₀, hv₀Uy⟩, ⟨v, hv⟩} : Finset Uy).card := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [hne']
      · simp [hv₀_ne.symm, hvne.symm]
    have hle : ({⟨0, Uy.zero_mem⟩, ⟨v₀, hv₀Uy⟩, ⟨v, hv⟩} : Finset Uy).card ≤ Nat.card Uy := by
      rw [Nat.card_eq_fintype_card]; exact Finset.card_le_univ _
    omega
  -- Eliminate all primes `r ∣ 20160`: `r ∈ {2, 3, 5, 7}`.
  have hr_dvd_20160 : r ∣ 20160 := hrA.trans ((Subgroup.card_subgroup_dvd_card A).trans hR_dvd)
  have hr_cases : r = 2 ∨ r = 3 ∨ r = 5 ∨ r = 7 := by
    rw [show (20160 : ℕ) = 2 ^ 6 * 3 ^ 2 * 5 * 7 by decide] at hr_dvd_20160
    rcases hr.dvd_mul.mp hr_dvd_20160 with h1 | h7
    · rcases hr.dvd_mul.mp h1 with h2 | h5
      · rcases hr.dvd_mul.mp h2 with h2' | h3'
        · left; exact (Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp (hr.dvd_of_dvd_pow h2')
        · right; left
          exact (Nat.prime_dvd_prime_iff_eq hr (by decide)).mp (hr.dvd_of_dvd_pow h3')
      · right; right; left; exact (Nat.prime_dvd_prime_iff_eq hr (by decide)).mp h5
    · right; right; right; exact (Nat.prime_dvd_prime_iff_eq hr (by decide)).mp h7
  have hfixed_of_not_dvd_15 : ¬ (r ∣ 15) → False := by
    intro hr15
    let actN : N →* Perm {v : V // v ≠ 0} :=
      { toFun := fun g ↦
          { toFun := fun v ↦ ⟨toLinEq g.1.1 v.1, fun h0 ↦ v.2 ((toLinEq g.1.1).injective
              (h0.trans (map_zero _).symm))⟩
            invFun := fun v ↦ ⟨(toLinEq g.1.1).symm v.1, fun h0 ↦
              v.2 ((toLinEq g.1.1).symm.injective (h0.trans (map_zero _).symm))⟩
            left_inv := fun v ↦ Subtype.ext ((toLinEq g.1.1).symm_apply_apply v.1)
            right_inv := fun v ↦ Subtype.ext ((toLinEq g.1.1).apply_symm_apply v.1) }
        map_one' := Equiv.ext fun v ↦ Subtype.ext (by simp)
        map_mul' := fun g₁ g₂ ↦ Equiv.ext fun v ↦ Subtype.ext (by simp) }
    let _ : MulAction N {v : V // v ≠ 0} := MulAction.compHom _ actN
    have : Fact (Nat.Prime r) := ⟨hr⟩
    have hfix_mod := hN_pgrp.card_modEq_card_fixedPoints {v : V // v ≠ 0}
    have hfix_empty : IsEmpty (MulAction.fixedPoints N {v : V // v ≠ 0}) := by
      refine ⟨fun ⟨v, hv⟩ ↦ ?_⟩
      have hvW : v.1 ∈ W := fun g hg ↦ congrArg Subtype.val (hv ⟨g, hg⟩)
      rw [hW_bot, Submodule.mem_bot] at hvW
      exact v.2 hvW
    have hcard_fix : Nat.card (MulAction.fixedPoints N {v : V // v ≠ 0}) = 0 := by
      rw [Nat.card_eq_fintype_card]; exact Fintype.card_eq_zero
    rw [hcard_nz, hcard_fix] at hfix_mod
    exact hr15 (Nat.dvd_of_mod_eq_zero hfix_mod)
  have hcontra_of_cent : (∀ g ∈ N, y * g = g * y) → False := by
    intro hcent
    have hv₀W : v₀ ∈ W := by
      intro g hg
      have hgv_Uy : toLinEq g.1 v₀ ∈ Uy := by
        change toLinEq y.1 (toLinEq g.1 v₀) = toLinEq g.1 v₀
        rw [← mul_apply_eq_comp, ← map_mul,
          show y.1 * g.1 = (y * g).1 from rfl, hcent g hg,
          show (g * y).1 = g.1 * y.1 from rfl, map_mul, mul_apply_eq_comp,
          show gy v₀ = v₀ from hv₀Uy]
      have hgv_ne : toLinEq g.1 v₀ ≠ 0 := fun h0 ↦
        hv₀_ne ((toLinEq g.1).injective (h0.trans (map_zero _).symm))
      exact hUy_uniq _ hgv_Uy hgv_ne
    rw [hW_bot, Submodule.mem_bot] at hv₀W
    exact hv₀_ne hv₀W
  let conjY : Subgroup.zpowers y →* Perm N :=
    { toFun := fun g ↦
        { toFun := fun a ↦ ⟨g.1 * a.1 * g.1⁻¹, hN_norm.conj_mem a.1 a.2 g.1⟩
          invFun := fun a ↦ ⟨g.1⁻¹ * a.1 * g.1, by
            simpa using hN_norm.conj_mem a.1 a.2 g.1⁻¹⟩
          left_inv := fun a ↦ Subtype.ext (by group)
          right_inv := fun a ↦ Subtype.ext (by group) }
      map_one' := Equiv.ext fun a ↦ Subtype.ext (by simp)
      map_mul' := fun g₁ g₂ ↦ Equiv.ext fun a ↦ Subtype.ext (by simp; group) }
  let _ : MulAction (Subgroup.zpowers y) N := MulAction.compHom _ conjY
  let C : Subgroup N :=
    { carrier := {a : N | y * a.1 = a.1 * y}
      one_mem' := by simp
      mul_mem' := fun {a b} ha hb ↦ by
        change y * (a.1 * b.1) = (a.1 * b.1) * y
        rw [← mul_assoc, show y * a.1 = a.1 * y from ha, mul_assoc,
          show y * b.1 = b.1 * y from hb, ← mul_assoc]
      inv_mem' := fun {a} ha ↦ (Commute.inv_right (show Commute y a.1 from ha)).eq }
  have hC_dvd : Nat.card C ∣ Nat.card N := Subgroup.card_subgroup_dvd_card C
  have hC_eq_fix : Nat.card C = Nat.card (MulAction.fixedPoints (Subgroup.zpowers y) N) := by
    refine Nat.card_congr
      { toFun := fun a ↦ ⟨a.1, fun g ↦ Subtype.ext ?_⟩
        invFun := fun a ↦ ⟨a.1, by
          have h : y * a.1.1 * y⁻¹ = a.1.1 :=
            congrArg Subtype.val (a.2 ⟨y, Subgroup.mem_zpowers y⟩)
          exact mul_inv_eq_iff_eq_mul.mp h⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    obtain ⟨k, hk⟩ := g.2
    change g.1 * a.1.1 * g.1⁻¹ = a.1.1
    rw [← hk]
    have hcomm : Commute y a.1.1 := a.2
    rw [(hcomm.zpow_left k).eq]; group
  have hmod : Nat.card N ≡ Nat.card C [MOD 7] := by
    rw [hC_eq_fix]
    exact hpgY.card_modEq_card_fixedPoints N
  rcases hr_cases with rfl | rfl | rfl | rfl
  · exact hfixed_of_not_dvd_15 (by decide)
  · have hN_card_cases : Nat.card N = 3 ∨ Nat.card N = 9 := by
      have : Fact (Nat.Prime 3) := ⟨by decide⟩
      obtain ⟨k, hk⟩ := IsPGroup.iff_card.mp hN_pgrp
      have hk_pos : 1 ≤ k := by
        by_contra h0; rw [show k = 0 by omega, pow_zero] at hk
        apply hN_ne; rw [eq_bot_iff]; intro a ha
        have hsub := Finite.card_le_one_iff_subsingleton.mp (by omega : Nat.card N ≤ 1)
        exact congrArg Subtype.val (Subsingleton.elim (⟨a, ha⟩ : N) 1)
      have hk_le : k ≤ 2 := by
        by_contra hge
        have h27 : 27 ∣ 20160 :=
          (hk ▸ Nat.pow_dvd_pow 3 (by omega : 3 ≤ k)).trans hN_dvd
        omega
      interval_cases k
      · left; simpa using hk
      · right; simpa using hk
    have hC_eq_N : Nat.card C = Nat.card N := by
      rcases hN_card_cases with h3 | h9
      · rw [h3] at hC_dvd hmod
        rcases (Nat.dvd_prime (by decide : Nat.Prime 3)).mp hC_dvd with h1 | h3'
        · rw [h1] at hmod; change 3 % 7 = 1 % 7 at hmod; omega
        · exact h3'.trans h3.symm
      · rw [h9] at hC_dvd hmod
        have hC_cases : Nat.card C = 1 ∨ Nat.card C = 3 ∨ Nat.card C = 9 := by
          obtain ⟨j, hj, hcj⟩ := (Nat.dvd_prime_pow (by decide : Nat.Prime 3)).mp
            (show Nat.card C ∣ 3 ^ 2 from hC_dvd)
          interval_cases j
          · left; exact hcj
          · right; left; exact hcj
          · right; right; exact hcj
        rcases hC_cases with h1 | h3 | h9'
        · rw [h1] at hmod; change 9 % 7 = 1 % 7 at hmod; omega
        · rw [h3] at hmod; change 9 % 7 = 3 % 7 at hmod; omega
        · exact h9'.trans h9.symm
    apply hcontra_of_cent
    intro g hg
    have htop : C = ⊤ := Subgroup.eq_top_of_card_eq C hC_eq_N
    have hmem : (⟨g, hg⟩ : N) ∈ C := htop ▸ Subgroup.mem_top _
    exact hmem
  · have hN_card : Nat.card N = 5 := by
      have : Fact (Nat.Prime 5) := ⟨by decide⟩
      obtain ⟨k, hk⟩ := IsPGroup.iff_card.mp hN_pgrp
      have hk_pos : 1 ≤ k := by
        by_contra h0; rw [show k = 0 by omega, pow_zero] at hk
        apply hN_ne; rw [eq_bot_iff]; intro a ha
        have hsub := Finite.card_le_one_iff_subsingleton.mp (by omega : Nat.card N ≤ 1)
        exact congrArg Subtype.val (Subsingleton.elim (⟨a, ha⟩ : N) 1)
      have hk_le : k ≤ 1 := by
        by_contra hge
        have h25 : 25 ∣ 20160 :=
          (hk ▸ Nat.pow_dvd_pow 5 (by omega : 2 ≤ k)).trans hN_dvd
        omega
      have : k = 1 := by omega
      simpa [this] using hk
    rw [hN_card] at hC_dvd hmod
    have hC_eq_N : Nat.card C = Nat.card N := by
      rcases (Nat.dvd_prime (by decide : Nat.Prime 5)).mp hC_dvd with h1 | h5
      · rw [h1] at hmod; change 5 % 7 = 1 % 7 at hmod; omega
      · omega
    apply hcontra_of_cent
    intro g hg
    have htop : C = ⊤ := Subgroup.eq_top_of_card_eq C hC_eq_N
    have hmem : (⟨g, hg⟩ : N) ∈ C := htop ▸ Subgroup.mem_top _
    exact hmem
  · exact hfixed_of_not_dvd_15 (by decide)

end Equiv.Perm
