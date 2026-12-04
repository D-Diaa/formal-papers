/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.NumberTheory.ArithmeticInterpretability.GroupInterp
public import Mathlib.GroupTheory.Transfer

import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# Definable Nilpotent Torsion-Free 2-Step Quotients

This module implements Steps 2 and 3 of the reduction under standard Lean axioms for finitely
generated virtually
nilpotent non-virtually-abelian groups:

1. Finiteness and `∅`-definability of the torsion subgroup `τ(N)` of any finitely generated
   nilpotent group via `MonoidHom.transferCenterPow`
   (`exists_finite_torsionSubgroup_of_fg_nilpotent`).
2. Unique roots in torsion-free nilpotent groups (`eq_of_pow_eq_of_torsionFree_nilpotent`),
   yielding a `0`-interpretable finitely generated torsion-free 2-step nilpotent non-abelian
   quotient `Q` (`exists_interpretable_twoStep_torsionFree_nonAbelian`).
-/

@[expose] public section

open FirstOrder FirstOrder.Language
open scoped commutatorElement

namespace Group

universe u

attribute [local instance] TauCeti.Group.structureOfGroup

/-! ### Section 1: Finite `∅`-Definable Torsion Subgroup of a F.G. Nilpotent Group -/

/-- In a finitely generated commutative group, the torsion elements form a finite subgroup. -/
lemma exists_finite_torsion_of_fg_comm {A : Type*} [Group A] [Group.FG A]
    (hcomm : ∀ x y : A, x * y = y * x) :
    ∃ T : Subgroup A, Finite T ∧ ∀ x : A, x ∈ T ↔ IsOfFinOrder x := by
  classical
  let T : Subgroup A :=
    { carrier := {x : A | IsOfFinOrder x}
      mul_mem' := fun {x y} hx hy ↦ by
        obtain ⟨nx, hnx, hx1⟩ := isOfFinOrder_iff_pow_eq_one.mp hx
        obtain ⟨ny, hny, hy1⟩ := isOfFinOrder_iff_pow_eq_one.mp hy
        refine isOfFinOrder_iff_pow_eq_one.mpr ⟨nx * ny, Nat.mul_pos hnx hny, ?_⟩
        have hxy : (x * y) ^ (nx * ny) = x ^ (nx * ny) * y ^ (nx * ny) :=
          (show Commute x y from hcomm x y).mul_pow (nx * ny)
        rw [hxy, pow_mul, hx1, one_pow, one_mul, Nat.mul_comm, pow_mul, hy1, one_pow]
      one_mem' := isOfFinOrder_iff_pow_eq_one.mpr ⟨1, Nat.one_pos, one_pow 1⟩
      inv_mem' := fun {x} hx ↦ by
        obtain ⟨nx, hnx, hx1⟩ := isOfFinOrder_iff_pow_eq_one.mp hx
        exact isOfFinOrder_iff_pow_eq_one.mpr ⟨nx, hnx, by rw [inv_pow, hx1, inv_one]⟩ }
  have hA_nilp : Group.IsNilpotent A := by
    refine ⟨1, ?_⟩
    rw [Subgroup.upperCentralSeries_one, eq_top_iff]
    intro x _
    exact Subgroup.mem_center_iff.mpr fun y ↦ hcomm y x
  have hT_fg : Group.FG T := @subgroup_fg_of_fg_nilpotent A _ _ hA_nilp T
  obtain ⟨Fset, hF_cl, hF_fin⟩ := Group.fg_iff.mp hT_fg
  let F : Finset T := hF_fin.toFinset
  have hF : Subgroup.closure (F : Set T) = ⊤ := by
    simpa only [F, Set.Finite.coe_toFinset] using hF_cl
  have hord (g : F) : ∃ n : ℕ, 0 < n ∧ (g.1 : T) ^ n = 1 := by
    obtain ⟨n, hn, h1⟩ := isOfFinOrder_iff_pow_eq_one.mp g.1.2
    exact ⟨n, hn, Subtype.ext h1⟩
  let ordOf : F → ℕ := fun g ↦ Classical.choose (hord g)
  have hord_pos (g : F) : 0 < ordOf g := (Classical.choose_spec (hord g)).1
  have hord_pow (g : F) : (g.1 : T) ^ ordOf g = 1 := (Classical.choose_spec (hord g)).2
  let prodMap : (∀ g : F, Fin (ordOf g)) → T := fun e ↦
    (F.attach.toList.map fun g ↦ (g.1 : T) ^ (e g : ℕ)).prod
  have hT_comm : ∀ x y : T, x * y = y * x := fun x y ↦ Subtype.ext (hcomm x.1 y.1)
  have hsurj : Function.Surjective prodMap := by
    let R_sub : Subgroup T :=
      { carrier := {x : T |
          ∃ e : F → ℕ, x = (F.attach.toList.map fun g ↦ (g.1 : T) ^ e g).prod}
        one_mem' := ⟨fun _ ↦ 0, by
          have h1 : ∀ l : List F, (l.map fun g ↦ (g.1 : T) ^ (0 : ℕ)).prod = 1 := by
            intro l; induction l with | nil => rfl | cons a as _ => simp
          exact (h1 _).symm⟩
        mul_mem' := by
          rintro _ _ ⟨e₁, rfl⟩ ⟨e₂, rfl⟩
          refine ⟨fun g ↦ e₁ g + e₂ g, ?_⟩
          have hmul : ∀ l : List F,
              (l.map fun g ↦ (g.1 : T) ^ e₁ g).prod * (l.map fun g ↦ (g.1 : T) ^ e₂ g).prod =
                (l.map fun g ↦ (g.1 : T) ^ (e₁ g + e₂ g)).prod := by
            intro l
            induction l with
            | nil => simp
            | cons a as ih =>
              simp only [List.map_cons, List.prod_cons]
              rw [← ih, pow_add]
              calc
                (a.1 : T) ^ e₁ a * (as.map fun g ↦ (g.1 : T) ^ e₁ g).prod *
                    ((a.1 : T) ^ e₂ a * (as.map fun g ↦ (g.1 : T) ^ e₂ g).prod)
                    = (a.1 : T) ^ e₁ a * ((as.map fun g ↦ (g.1 : T) ^ e₁ g).prod *
                        (a.1 : T) ^ e₂ a) * (as.map fun g ↦ (g.1 : T) ^ e₂ g).prod := by group
                _ = (a.1 : T) ^ e₁ a * ((a.1 : T) ^ e₂ a *
                        (as.map fun g ↦ (g.1 : T) ^ e₁ g).prod) *
                        (as.map fun g ↦ (g.1 : T) ^ e₂ g).prod := by
                      rw [hT_comm (as.map fun g ↦ (g.1 : T) ^ e₁ g).prod ((a.1 : T) ^ e₂ a)]
                _ = (a.1 : T) ^ e₁ a * (a.1 : T) ^ e₂ a *
                    ((as.map fun g ↦ (g.1 : T) ^ e₁ g).prod *
                      (as.map fun g ↦ (g.1 : T) ^ e₂ g).prod) := by group
          exact hmul _
        inv_mem' := by
          rintro _ ⟨e, rfl⟩
          refine ⟨fun g ↦ (ordOf g - e g % ordOf g) % ordOf g, ?_⟩
          have hinv : ∀ l : List F,
              (l.map fun g ↦ (g.1 : T) ^ e g).prod *
                (l.map fun g ↦ (g.1 : T) ^ ((ordOf g - e g % ordOf g) % ordOf g)).prod = 1 := by
            intro l
            induction l with
            | nil => simp
            | cons a as ih =>
              simp only [List.map_cons, List.prod_cons]
              have ha1 : (a.1 : T) ^ e a *
                  (a.1 : T) ^ ((ordOf a - e a % ordOf a) % ordOf a) = 1 := by
                have hdiv : ordOf a ∣ (e a + (ordOf a - e a % ordOf a) % ordOf a) := by
                  have hlt : e a % ordOf a < ordOf a := Nat.mod_lt _ (hord_pos a)
                  by_cases h0 : e a % ordOf a = 0
                  · rw [h0, Nat.sub_zero, Nat.mod_self, add_zero]
                    exact Nat.dvd_of_mod_eq_zero h0
                  · have hsub :
                        (ordOf a - e a % ordOf a) % ordOf a = ordOf a - e a % ordOf a :=
                      Nat.mod_eq_of_lt (by omega)
                    rw [hsub]
                    have hmod := Nat.div_add_mod (e a) (ordOf a)
                    exact ⟨e a / ordOf a + 1, by rw [Nat.mul_succ]; omega⟩
                obtain ⟨q, hq⟩ := hdiv
                rw [← pow_add, hq, pow_mul, hord_pow a, one_pow]
              calc
                (a.1 : T) ^ e a * (as.map fun g ↦ (g.1 : T) ^ e g).prod *
                    ((a.1 : T) ^ ((ordOf a - e a % ordOf a) % ordOf a) *
                      (as.map fun g ↦
                        (g.1 : T) ^ ((ordOf g - e g % ordOf g) % ordOf g)).prod)
                    = ((a.1 : T) ^ e a * (a.1 : T) ^ ((ordOf a - e a % ordOf a) % ordOf a)) *
                        ((as.map fun g ↦ (g.1 : T) ^ e g).prod *
                          (as.map fun g ↦
                            (g.1 : T) ^ ((ordOf g - e g % ordOf g) % ordOf g)).prod) := by
                      rw [mul_assoc, ← mul_assoc (as.map _).prod, hT_comm (as.map _).prod,
                        mul_assoc, ← mul_assoc]
                _ = 1 * 1 := by rw [ha1, ih]
                _ = 1 := one_mul 1
          exact (eq_inv_of_mul_eq_one_right (hinv _)).symm }
    have hF_le : Subgroup.closure (F : Set T) ≤ R_sub := by
      rw [Subgroup.closure_le]
      intro g hg
      let g0 : F := ⟨g, hg⟩
      refine ⟨fun x ↦ if x = g0 then 1 else 0, ?_⟩
      have hnodup : F.attach.toList.Nodup := Finset.nodup_toList _
      have hmem : g0 ∈ F.attach.toList := Finset.mem_toList.mpr (Finset.mem_attach F g0)
      have hlist : ∀ l : List F, l.Nodup →
          (l.map fun x ↦ (x.1 : T) ^ (if x = g0 then 1 else 0)).prod =
            if g0 ∈ l then (g0.1 : T) else 1 := by
        intro l
        induction l with
        | nil => intro _; simp
        | cons a as ih =>
          intro hnd
          rw [List.nodup_cons] at hnd
          simp only [List.map_cons, List.prod_cons, ih hnd.2, List.mem_cons]
          by_cases hag : a = g0
          · subst hag
            have hnot : g0 ∉ as := hnd.1
            simp [hnot]
          · have hne : g0 ≠ a := Ne.symm hag
            simp [hag, hne]
      rw [hlist _ hnodup]
      simp [hmem, g0]
    intro x
    have hxR : x ∈ R_sub := by
      apply hF_le; rw [hF]; trivial
    obtain ⟨e, rfl⟩ := hxR
    refine ⟨fun g ↦ ⟨e g % ordOf g, Nat.mod_lt _ (hord_pos g)⟩, ?_⟩
    dsimp only [prodMap]
    congr 1
    apply List.map_congr_left
    intro g _
    have hmod := Nat.div_add_mod (e g) (ordOf g)
    conv_rhs => rw [← hmod, pow_add, pow_mul, hord_pow g, one_pow, one_mul]
  exact ⟨T, Finite.of_surjective prodMap hsurj, fun _ ↦ Iff.rfl⟩

/-- **Step 2**: In any finitely generated nilpotent group `N`, the set of elements of finite order
is a finite normal subgroup of `N`. -/
theorem exists_finite_torsionSubgroup_of_fg_nilpotent {N : Type*} [Group N] [Group.FG N]
    [Group.IsNilpotent N] :
    ∃ T : Subgroup N, T.Normal ∧ Finite T ∧ ∀ x : N, x ∈ T ↔ IsOfFinOrder x := by
  classical
  suffices h : ∀ c : ℕ, ∀ (H : Type _) [Group H] [Group.FG H] [Group.IsNilpotent H],
      Group.nilpotencyClass H ≤ c →
      ∃ T : Subgroup H, T.Normal ∧ Finite T ∧ ∀ x : H, x ∈ T ↔ IsOfFinOrder x from
    h (Group.nilpotencyClass N) N le_rfl
  intro c
  induction c with
  | zero =>
    intro H _ _ _ hc
    have htop : Subgroup.upperCentralSeries H 0 = ⊤ :=
      Subgroup.upperCentralSeries_eq_top_iff_nilpotencyClass_le.mpr hc
    rw [Subgroup.upperCentralSeries_zero] at htop
    refine ⟨⊥, inferInstance, inferInstance, fun x ↦ ?_⟩
    have hx1 : x = 1 := by
      have : x ∈ (⊥ : Subgroup H) := htop.symm ▸ trivial
      exact Subgroup.mem_bot.mp this
    subst hx1
    have h1 : IsOfFinOrder (1 : H) :=
      isOfFinOrder_iff_pow_eq_one.mpr ⟨1, Nat.one_pos, one_pow 1⟩
    simp [h1]
  | succ c ih =>
    intro H _ _ _ hc
    let Z : Subgroup H := Subgroup.center H
    let Q := H ⧸ Z
    have hQ_fg : Group.FG Q := Group.fg_of_surjective (QuotientGroup.mk'_surjective Z)
    have hQ_uc : Subgroup.upperCentralSeries Q c = ⊤ := by
      have hcomap := Subgroup.comap_upperCentralSeries_quotient_center (G := H) c
      have htop : Subgroup.upperCentralSeries H (c + 1) = ⊤ :=
        Subgroup.upperCentralSeries_eq_top_iff_nilpotencyClass_le.mpr hc
      rw [htop] at hcomap
      exact eq_top_iff.mpr fun q _ ↦ by
        obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective Z q
        have hx : x ∈ (Subgroup.upperCentralSeries Q c).comap (QuotientGroup.mk' Z) := by
          rw [hcomap]; trivial
        exact hx
    have hQ_nilp : Group.IsNilpotent Q := ⟨c, hQ_uc⟩
    have hQ_cl : Group.nilpotencyClass Q ≤ c :=
      (@Subgroup.upperCentralSeries_eq_top_iff_nilpotencyClass_le Q _ hQ_nilp c).mp hQ_uc
    obtain ⟨T_Q, _, hTQ_fin, hTQ_iff⟩ := @ih Q _ hQ_fg hQ_nilp hQ_cl
    let K : Subgroup H := T_Q.comap (QuotientGroup.mk' Z)
    have hZ_fi : (Z.subgroupOf K).FiniteIndex := by
      let f : K ⧸ Z.subgroupOf K → T_Q :=
        QuotientGroup.lift (Z.subgroupOf K)
          ((QuotientGroup.mk' Z).comp K.subtype |>.codRestrict T_Q fun k ↦ k.2)
          (fun k hk ↦ Subtype.ext ((QuotientGroup.eq_one_iff k.1).mpr hk))
      have hf_inj : Function.Injective f := by
        intro q₁ q₂ hEq
        obtain ⟨k₁, rfl⟩ := QuotientGroup.mk_surjective q₁
        obtain ⟨k₂, rfl⟩ := QuotientGroup.mk_surjective q₂
        have h1 : QuotientGroup.mk' Z k₁.1 = QuotientGroup.mk' Z k₂.1 :=
          congrArg Subtype.val hEq
        rw [QuotientGroup.eq]
        change k₁.1⁻¹ * k₂.1 ∈ Z
        rw [← QuotientGroup.eq]
        exact h1
      have hfin : Finite (K ⧸ Z.subgroupOf K) := Finite.of_injective f hf_inj
      exact Subgroup.finiteIndex_of_finite_quotient
    have hZ_le_cK : Z.subgroupOf K ≤ Subgroup.center K := fun k hk ↦
      Subgroup.mem_center_iff.mpr fun y ↦ Subtype.ext (Subgroup.mem_center_iff.mp hk y.1)
    have hcK_fi : (Subgroup.center K).FiniteIndex :=
      @Subgroup.finiteIndex_of_le K _ _ _ hZ_fi hZ_le_cK
    have hcK_fg : Group.FG (Subgroup.center K) := by
      have hfg_emb : Group.FG ((Subgroup.center K).map K.subtype) :=
        subgroup_fg_of_fg_nilpotent _
      have heq : (Subgroup.center K) ≃* ((Subgroup.center K).map K.subtype) :=
        Subgroup.equivMapOfInjective _ K.subtype Subtype.val_injective
      exact @Group.fg_of_surjective _ _ _ _ hfg_emb heq.symm.toMonoidHom heq.symm.surjective
    have hcK_comm : ∀ x y : Subgroup.center K, x * y = y * x := fun x y ↦
      Subtype.ext (Subgroup.mem_center_iff.mp y.2 x.1)
    obtain ⟨T_c, hTc_fin, hTc_iff⟩ :=
      @exists_finite_torsion_of_fg_comm (Subgroup.center K) _ hcK_fg hcK_comm
    let φ : K →* Subgroup.center K := @MonoidHom.transferCenterPow K _ hcK_fi
    let m : ℕ := (Subgroup.center K).index
    have hm_pos : 0 < m :=
      Nat.pos_of_ne_zero (@Subgroup.index_ne_zero K _ (Subgroup.center K) hcK_fi)
    let T_K : Subgroup K := T_c.comap φ
    have hTK_iff (k : K) : k ∈ T_K ↔ IsOfFinOrder (k : H) := by
      change φ k ∈ T_c ↔ IsOfFinOrder (k : H)
      rw [hTc_iff]
      constructor
      · intro hfin
        obtain ⟨n, hn, hpow⟩ := isOfFinOrder_iff_pow_eq_one.mp hfin
        refine isOfFinOrder_iff_pow_eq_one.mpr ⟨m * n, Nat.mul_pos hm_pos hn, ?_⟩
        have hval := congrArg (fun z : Subgroup.center K ↦ (z.1 : H)) hpow
        have hφk : ((φ k).1 : H) = (k : H) ^ m := by
          have := @MonoidHom.transferCenterPow_apply K _ hcK_fi k
          exact congrArg Subtype.val this
        rw [Subgroup.coe_pow, Subgroup.coe_pow, hφk, ← pow_mul] at hval
        exact hval
      · intro hfin
        obtain ⟨n, hn, hpow⟩ := isOfFinOrder_iff_pow_eq_one.mp hfin
        refine isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn, ?_⟩
        apply Subtype.ext; apply Subtype.ext
        have hφk : ((φ k).1 : H) = (k : H) ^ m :=
          congrArg Subtype.val (@MonoidHom.transferCenterPow_apply K _ hcK_fi k)
        rw [Subgroup.coe_pow, Subgroup.coe_pow, hφk, ← pow_mul, Nat.mul_comm, pow_mul, hpow,
          one_pow]
        rfl
    have hTK_fin : Finite T_K := by
      let qMap : T_K → K ⧸ Subgroup.center K := fun x ↦ QuotientGroup.mk x.1
      have hfin_cod : Finite (K ⧸ Subgroup.center K) :=
        @Subgroup.finite_quotient_of_finiteIndex K _ (Subgroup.center K) hcK_fi
      have hfib (q : K ⧸ Subgroup.center K) : Finite {x : T_K // qMap x = q} := by
        by_cases hne : Nonempty {x : T_K // qMap x = q}
        · obtain ⟨x₀⟩ := hne
          let toTc : {x : T_K // qMap x = q} → T_c := fun y ↦
            have hmem_c : x₀.1.1⁻¹ * y.1.1 ∈ Subgroup.center K := by
              rw [← QuotientGroup.eq]
              exact x₀.2.trans y.2.symm
            have hfin_prod :
                IsOfFinOrder (⟨x₀.1.1⁻¹ * y.1.1, hmem_c⟩ : Subgroup.center K) := by
              have hmem_TK : x₀.1.1⁻¹ * y.1.1 ∈ T_K :=
                T_K.mul_mem (T_K.inv_mem x₀.1.2) y.1.2
              obtain ⟨n, hn, h1⟩ := isOfFinOrder_iff_pow_eq_one.mp ((hTK_iff _).mp hmem_TK)
              exact isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn, Subtype.ext (Subtype.ext h1)⟩
            ⟨⟨x₀.1.1⁻¹ * y.1.1, hmem_c⟩, (hTc_iff _).mpr hfin_prod⟩
          have hinj : Function.Injective toTc := fun y₁ y₂ hEq ↦ by
            have h1 : x₀.1.1⁻¹ * y₁.1.1 = x₀.1.1⁻¹ * y₂.1.1 :=
              congrArg (fun z : T_c ↦ z.1.1) hEq
            exact Subtype.ext (Subtype.ext (mul_left_cancel h1))
          exact Finite.of_injective toTc hinj
        · rw [not_nonempty_iff] at hne
          exact inferInstance
      let toSigma : T_K → Σ q : K ⧸ Subgroup.center K, {x : T_K // qMap x = q} :=
        fun x ↦ ⟨qMap x, x, rfl⟩
      have hinj : Function.Injective toSigma := fun x y h ↦
        congrArg (fun p : Σ q, {z : T_K // qMap z = q} ↦ p.2.1) h
      exact Finite.of_injective toSigma hinj
    let T_H : Subgroup H := T_K.map K.subtype
    have hTH_iff (x : H) : x ∈ T_H ↔ IsOfFinOrder x := by
      constructor
      · rintro ⟨k, hk, rfl⟩
        exact (hTK_iff k).mp hk
      · intro hfin
        have hq_fin : IsOfFinOrder (QuotientGroup.mk' Z x) := by
          obtain ⟨n, hn, h1⟩ := isOfFinOrder_iff_pow_eq_one.mp hfin
          exact isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn, by rw [← map_pow, h1, map_one]⟩
        have hxK : x ∈ K := (hTQ_iff _).mpr hq_fin
        exact ⟨⟨x, hxK⟩, (hTK_iff ⟨x, hxK⟩).mpr hfin, rfl⟩
    have hTH_norm : T_H.Normal := by
      constructor
      intro x hx g
      rw [hTH_iff] at hx ⊢
      obtain ⟨n, hn, h1⟩ := isOfFinOrder_iff_pow_eq_one.mp hx
      refine isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn, ?_⟩
      rw [conj_pow, h1, mul_one, mul_inv_cancel]
    have hTH_fin : Finite T_H :=
      Finite.of_surjective (fun k : T_K ↦ (⟨k.1.1, ⟨k.1, k.2, rfl⟩⟩ : T_H))
        (fun ⟨_, k, hk, rfl⟩ ↦ ⟨⟨k, hk⟩, rfl⟩)
    exact ⟨T_H, hTH_norm, hTH_fin, hTH_iff⟩

/-- **Step 2 corollary**: From a finitely generated virtually nilpotent non-virtually-abelian
group `G`, we interpret a finitely generated torsion-free non-abelian nilpotent group `N'`. -/
theorem exists_interpretable_torsionFree_nonAbelian_nilpotent {G : Type u} [Group G] [Group.FG G]
    (hvn : Group.IsVirtuallyNilpotent G) (hva : ¬ Group.IsVirtuallyAbelian G) :
    ∃ (N' : Type u) (_ : Group N'),
      Group.FG N' ∧ Group.IsNilpotent N' ∧
      (∀ x : N', ∀ n : ℕ, 0 < n → x ^ n = 1 → x = 1) ∧
      (∃ x y : N', ⁅x, y⁆ ≠ 1) ∧
      Interpretable Language.group N' Language.group G := by
  classical
  obtain ⟨N₀, _, hN₀_nilp, hN₀_fi, hN₀_fg, hN₀_interp⟩ :=
    exists_definable_normal_nilpotent_finiteIndex hvn
  obtain ⟨T, hT_norm, hT_fin, hT_iff⟩ :=
    @exists_finite_torsionSubgroup_of_fg_nilpotent N₀ _ hN₀_fg hN₀_nilp
  let k : ℕ := Nat.card T
  have hk_pos : 0 < k := Nat.card_pos
  have hT_pow (x : N₀) : x ∈ T ↔ x ^ k = 1 := by
    constructor
    · intro hx
      have h1 : (⟨x, hx⟩ : T) ^ k = 1 := pow_card_eq_one'
      exact congrArg Subtype.val h1
    · intro h1
      exact (hT_iff x).mpr (isOfFinOrder_iff_pow_eq_one.mpr ⟨k, hk_pos, h1⟩)
  let φ_T : Language.group[[(∅ : Set N₀)]].Formula (Fin 1) :=
    Term.equal (BaumslagSolitarOne.powGroupTerm (Term.var 0) k) 1
  have hφ_T : ∀ v : Fin 1 → N₀, φ_T.Realize v ↔ v 0 ∈ T := fun v ↦ by
    simp only [φ_T, Formula.realize_equal, BaumslagSolitarOne.realize_powGroupTerm,
      Term.realize_var, TauCeti.Group.realize_coeff_one, hT_pow]
  let N' := N₀ ⧸ T
  have hN'_interp : Interpretable Language.group N' Language.group N₀ :=
    interpretable_quotient_of_definable T ∅ φ_T hφ_T
  have hN'_fg : Group.FG N' :=
    @Group.fg_of_surjective N₀ _ N' _ hN₀_fg (QuotientGroup.mk' T)
      (QuotientGroup.mk'_surjective T)
  have hN'_nilp : Group.IsNilpotent N' := by
    obtain ⟨c, hc⟩ := @Group.IsNilpotent.nilpotent N₀ _ hN₀_nilp
    refine ⟨c, eq_top_iff.mpr fun q _ ↦ ?_⟩
    obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective T q
    have hmap := Subgroup.upperCentralSeries.map (QuotientGroup.mk'_surjective T) c
    exact hmap ⟨x, by rw [hc]; trivial, rfl⟩
  have hN'_tf : ∀ q : N', ∀ n : ℕ, 0 < n → q ^ n = 1 → q = 1 := by
    intro q n hn hqn
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
    rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff] at hqn
    rw [QuotientGroup.eq_one_iff, hT_iff]
    obtain ⟨m, hm, h1⟩ := isOfFinOrder_iff_pow_eq_one.mp ((hT_iff _).mp hqn)
    exact isOfFinOrder_iff_pow_eq_one.mpr ⟨n * m, Nat.mul_pos hn hm, by rwa [pow_mul]⟩
  have hN'_nonab : ∃ x y : N', ⁅x, y⁆ ≠ 1 := by
    by_contra hab
    push Not at hab
    obtain ⟨Sset, hS_cl, hS_fin⟩ := Group.fg_iff.mp hN₀_fg
    let S : Finset N₀ := hS_fin.toFinset
    have hS : Subgroup.closure (S : Set N₀) = ⊤ := by
      simpa only [S, Set.Finite.coe_toFinset] using hS_cl
    have hcent_fi (s : N₀) : (Subgroup.centralizer ({s} : Set N₀)).FiniteIndex := by
      let f : N₀ ⧸ Subgroup.centralizer ({s} : Set N₀) → T :=
        Quotient.lift (fun y : N₀ ↦
          ⟨⁅y, s⁆, by
            rw [← QuotientGroup.eq_one_iff (N := T)]
            change QuotientGroup.mk' T ⁅y, s⁆ = 1
            rw [map_commutatorElement]
            exact hab _ _⟩)
          (fun y₁ y₂ hrel ↦ by
            have hmem : y₁⁻¹ * y₂ ∈ Subgroup.centralizer ({s} : Set N₀) :=
              QuotientGroup.leftRel_apply.mp hrel
            have hcomm : s * (y₁⁻¹ * y₂) = (y₁⁻¹ * y₂) * s := hmem s (Set.mem_singleton s)
            apply Subtype.ext
            dsimp only [commutatorElement_def]
            have hconj : y₂ * s * y₂⁻¹ = y₁ * s * y₁⁻¹ := by
              calc
                y₂ * s * y₂⁻¹ = y₁ * ((y₁⁻¹ * y₂) * s) * y₂⁻¹ := by group
                _ = y₁ * (s * (y₁⁻¹ * y₂)) * y₂⁻¹ := by rw [← hcomm]
                _ = y₁ * s * y₁⁻¹ := by group
            rw [hconj])
      have hf_inj : Function.Injective f := by
        intro q₁ q₂ hEq
        obtain ⟨y₁, rfl⟩ := QuotientGroup.mk_surjective q₁
        obtain ⟨y₂, rfl⟩ := QuotientGroup.mk_surjective q₂
        have h1 : ⁅y₁, s⁆ = ⁅y₂, s⁆ := congrArg Subtype.val hEq
        rw [commutatorElement_def, commutatorElement_def] at h1
        have hconj : y₁ * s * y₁⁻¹ = y₂ * s * y₂⁻¹ := by
          calc
            y₁ * s * y₁⁻¹ = (y₁ * s * y₁⁻¹ * s⁻¹) * s := by group
            _ = (y₂ * s * y₂⁻¹ * s⁻¹) * s := by rw [h1]
            _ = y₂ * s * y₂⁻¹ := by group
        rw [QuotientGroup.eq, Subgroup.mem_centralizer_iff]
        intro z hz
        rw [Set.mem_singleton_iff] at hz
        subst hz
        calc
          z * (y₁⁻¹ * y₂) = y₁⁻¹ * (y₁ * z * y₁⁻¹) * y₂ := by group
          _ = y₁⁻¹ * (y₂ * z * y₂⁻¹) * y₂ := by rw [hconj]
          _ = y₁⁻¹ * y₂ * z := by group
      have hfin : Finite (N₀ ⧸ Subgroup.centralizer ({s} : Set N₀)) :=
        Finite.of_injective f hf_inj
      exact Subgroup.finiteIndex_of_finite_quotient
    let Z_sub : Subgroup N₀ := ⨅ s ∈ S, Subgroup.centralizer ({s} : Set N₀)
    have hZ_fi : Z_sub.FiniteIndex :=
      Subgroup.finiteIndex_iInf' (s := S)
        (fun s ↦ Subgroup.centralizer ({s} : Set N₀)) (fun s _ ↦ hcent_fi s)
    have hZ_le_center : Z_sub ≤ Subgroup.center N₀ := by
      intro z hz
      rw [Subgroup.mem_center_iff]
      intro y
      have hy : y ∈ Subgroup.closure (S : Set N₀) := by rw [hS]; trivial
      refine Subgroup.closure_induction (p := fun w _ ↦ w * z = z * w) ?_ ?_ ?_ ?_ hy
      · intro s hs
        have hzs : z ∈ Subgroup.centralizer ({s} : Set N₀) :=
          (Subgroup.mem_iInf.mp ((Subgroup.mem_iInf.mp hz) s)) (Finset.mem_coe.mp hs)
        exact hzs s (Set.mem_singleton s)
      · simp
      · intro a b _ _ ha hb; rw [mul_assoc, hb, ← mul_assoc, ha, mul_assoc]
      · intro a _ ha
        calc
          a⁻¹ * z = a⁻¹ * (z * a) * a⁻¹ := by group
          _ = a⁻¹ * (a * z) * a⁻¹ := by rw [← ha]
          _ = z * a⁻¹ := by group
    have hcenter_fi : (Subgroup.center N₀).FiniteIndex :=
      @Subgroup.finiteIndex_of_le N₀ _ _ _ hZ_fi hZ_le_center
    let A_G : Subgroup G := (Subgroup.center N₀).map N₀.subtype
    have hAG_comm : IsMulCommutative A_G :=
      ⟨⟨fun x y ↦ by
        obtain ⟨x', hx', hx_eq⟩ := x.2
        obtain ⟨y', hy', hy_eq⟩ := y.2
        apply Subtype.ext
        change x.1 * y.1 = y.1 * x.1
        rw [← hx_eq, ← hy_eq]
        exact congrArg Subtype.val (Subgroup.mem_center_iff.mp hy' x')⟩⟩
    have hAG_fi : A_G.FiniteIndex := by
      have hle : A_G ≤ N₀ := by
        rintro _ ⟨x, _, rfl⟩; exact x.2
      have hrel : (A_G.subgroupOf N₀).FiniteIndex := by
        have heq : A_G.subgroupOf N₀ = Subgroup.center N₀ := by
          ext x
          simp only [Subgroup.mem_subgroupOf, A_G, Subgroup.mem_map, Subgroup.coe_subtype,
            Subtype.val_inj, exists_eq_right]
        rw [heq]; exact hcenter_fi
      have hrel_ne : A_G.relIndex N₀ ≠ 0 := by
        rw [Subgroup.relIndex]
        exact @Subgroup.index_ne_zero N₀ _ (A_G.subgroupOf N₀) hrel
      have hind_ne : A_G.index ≠ 0 := by
        rw [← Subgroup.relIndex_mul_index hle]
        exact mul_ne_zero hrel_ne (@Subgroup.index_ne_zero G _ N₀ hN₀_fi)
      exact ⟨hind_ne⟩
    exact hva ⟨A_G, hAG_comm, hAG_fi⟩
  exact ⟨N', inferInstance, hN'_fg, hN'_nilp, hN'_tf, hN'_nonab,
    Interpretable.trans hN'_interp hN₀_interp⟩

/-! ### Section 2: Unique Roots and 2-Step Nilpotent Torsion-Free Quotient -/

/-- **Unique roots in torsion-free nilpotent groups**: if `H` is torsion-free and nilpotent, then
`a ^ n = b ^ n` with `0 < n` implies `a = b`. -/
theorem eq_of_pow_eq_of_torsionFree_nilpotent {H : Type*} [Group H] [Group.IsNilpotent H]
    (htf : ∀ x : H, ∀ n : ℕ, 0 < n → x ^ n = 1 → x = 1)
    {a b : H} {n : ℕ} (hn : 0 < n) (hpow : a ^ n = b ^ n) : a = b := by
  suffices h : ∀ c : ℕ, ∀ (G : Type _) [Group G] [Group.IsNilpotent G],
      Group.nilpotencyClass G ≤ c →
      (∀ x : G, ∀ m : ℕ, 0 < m → x ^ m = 1 → x = 1) →
      ∀ (x y : G) (m : ℕ), 0 < m → x ^ m = y ^ m → x = y from
    h (Group.nilpotencyClass H) H le_rfl htf a b n hn hpow
  intro c
  induction c with
  | zero =>
    intro G _ _ hc _ x y _ _ _
    have htop : Subgroup.upperCentralSeries G 0 = ⊤ :=
      Subgroup.upperCentralSeries_eq_top_iff_nilpotencyClass_le.mpr hc
    rw [Subgroup.upperCentralSeries_zero] at htop
    have hx : x = 1 := Subgroup.mem_bot.mp (htop.symm ▸ trivial)
    have hy : y = 1 := Subgroup.mem_bot.mp (htop.symm ▸ trivial)
    rw [hx, hy]
  | succ c ih =>
    intro G _ _ hc htfG x y m hm hxy
    by_cases hc0 : c = 0
    · subst hc0
      have htop : Subgroup.upperCentralSeries G 1 = ⊤ :=
        Subgroup.upperCentralSeries_eq_top_iff_nilpotencyClass_le.mpr hc
      rw [Subgroup.upperCentralSeries_one] at htop
      have hcomm : Commute x y⁻¹ := by
        have hxZ : x ∈ Subgroup.center G := htop.symm ▸ trivial
        exact (Subgroup.mem_center_iff.mp hxZ y⁻¹).symm
      have h1 : (x * y⁻¹) ^ m = 1 := by
        rw [hcomm.mul_pow, inv_pow, hxy, mul_inv_cancel]
      exact mul_inv_eq_one.mp (htfG (x * y⁻¹) m hm h1)
    · let K : Subgroup G := Subgroup.closure ({x, y * x * y⁻¹} : Set G)
      let L2 : Subgroup G := (⊤ : Subgroup G).lowerCentralSeries 2
      have hK_comm_le : ⁅K, K⁆ ≤ L2 := by
        let π : G →* G ⧸ L2 := QuotientGroup.mk' L2
        have hcomm_gens : π x * π (y * x * y⁻¹) = π (y * x * y⁻¹) * π x := by
          have hu_eq : y * x * y⁻¹ = ⁅y, x⁆ * x := by rw [commutatorElement_def]; group
          rw [hu_eq, map_mul]
          have hcomm_u : ⁅⁅y, x⁆, x⁆ ∈ L2 := by
            rw [show L2 = ⁅(⊤ : Subgroup G).lowerCentralSeries 1, ⊤⁆ from rfl]
            refine Subgroup.commutator_mem_commutator ?_ trivial
            rw [Subgroup.lowerCentralSeries_succ]
            exact Subgroup.commutator_mem_commutator trivial trivial
          have h1 : π ⁅⁅y, x⁆, x⁆ = 1 := (QuotientGroup.eq_one_iff _).mpr hcomm_u
          rw [map_commutatorElement, commutatorElement_def] at h1
          have hux : π ⁅y, x⁆ * π x = π x * π ⁅y, x⁆ := by
            calc
              π ⁅y, x⁆ * π x =
                  (π ⁅y, x⁆ * π x * (π ⁅y, x⁆)⁻¹ * (π x)⁻¹) * (π x * π ⁅y, x⁆) := by group
              _ = 1 * (π x * π ⁅y, x⁆) := by rw [h1]
              _ = π x * π ⁅y, x⁆ := one_mul _
          rw [← mul_assoc, hux, mul_assoc]
        have hK_ab : ∀ u ∈ K, ∀ v ∈ K, π u * π v = π v * π u := by
          intro u hu
          refine Subgroup.closure_induction
            (p := fun a _ ↦ ∀ v ∈ K, π a * π v = π v * π a) ?_ ?_ ?_ ?_ hu
          · intro a ha v hv
            refine Subgroup.closure_induction
              (p := fun b _ ↦ π a * π b = π b * π a) ?_ ?_ ?_ ?_ hv
            · intro b hb
              rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
              · rfl
              · exact hcomm_gens
              · exact hcomm_gens.symm
              · rfl
            · simp
            · intro b₁ b₂ _ _ h1 h2
              rw [map_mul, ← mul_assoc, h1, mul_assoc, h2, ← mul_assoc]
            · intro b _ hb
              rw [map_inv]
              calc
                π a * (π b)⁻¹ = (π b)⁻¹ * (π b * π a) * (π b)⁻¹ := by group
                _ = (π b)⁻¹ * (π a * π b) * (π b)⁻¹ := by rw [← hb]
                _ = (π b)⁻¹ * π a := by group
          · intro v _; simp
          · intro a₁ a₂ _ _ h1 h2 v hv
            rw [map_mul, mul_assoc, h2 v hv, ← mul_assoc, h1 v hv, mul_assoc]
          · intro a _ ha v hv
            rw [map_inv]
            calc
              (π a)⁻¹ * π v = (π a)⁻¹ * (π v * π a) * (π a)⁻¹ := by group
              _ = (π a)⁻¹ * (π a * π v) * (π a)⁻¹ := by rw [← ha v hv]
              _ = π v * (π a)⁻¹ := by group
        refine Subgroup.commutator_le.mpr fun u hu v hv ↦ ?_
        rw [← QuotientGroup.eq_one_iff (N := L2)]
        change π ⁅u, v⁆ = 1
        rw [map_commutatorElement, commutatorElement_def, hK_ab u hu v hv]
        group
      have hK_lcs : ∀ k : ℕ, 1 ≤ k →
          K.lowerCentralSeries k ≤ (⊤ : Subgroup G).lowerCentralSeries (k + 1) := by
        intro k hk
        induction k with
        | zero => omega
        | succ k ihk =>
          cases k with
          | zero => exact hK_comm_le
          | succ k =>
            rw [Subgroup.lowerCentralSeries_succ, Subgroup.lowerCentralSeries_succ]
            exact Subgroup.commutator_mono (ihk (Nat.succ_le_succ (Nat.zero_le k))) le_top
      have hLc1 : (⊤ : Subgroup G).lowerCentralSeries (c + 1) = ⊥ :=
        Subgroup.lowerCentralSeries_eq_bot_iff_nilpotencyClass_le.mpr hc
      have hK_bot : K.lowerCentralSeries c = ⊥ :=
        le_bot_iff.mp ((hK_lcs c (Nat.pos_of_ne_zero hc0)).trans (le_of_eq hLc1))
      have hK_nilp : Group.IsNilpotent K := Subgroup.isNilpotent_of_lowerCentralSeries_eq_bot hK_bot
      have hK_cl : Group.nilpotencyClass K ≤ c := by
        rw [← @Subgroup.lowerCentralSeries_eq_bot_iff_nilpotencyClass_le K _ hK_nilp c]
        apply Subgroup.map_injective (f := K.subtype) Subtype.val_injective
        rw [Subgroup.map_bot, Subgroup.top_subtype_lowerCentralSeries]
        exact hK_bot
      have hK_tf : ∀ z : K, ∀ k : ℕ, 0 < k → z ^ k = 1 → z = 1 := fun z k hk h1 ↦
        Subtype.ext (htfG z.1 k hk (congrArg Subtype.val h1))
      let xK : K := ⟨x, Subgroup.subset_closure (Set.mem_insert x _)⟩
      let x'K : K :=
        ⟨y * x * y⁻¹, Subgroup.subset_closure (Set.mem_insert_of_mem x (Set.mem_singleton _))⟩
      have hpowK : x'K ^ m = xK ^ m := by
        apply Subtype.ext
        change (y * x * y⁻¹) ^ m = x ^ m
        rw [conj_pow, hxy, ← pow_succ', pow_succ, mul_inv_cancel_right]
      have hx_eq : x'K = xK := @ih K _ hK_nilp hK_cl hK_tf x'K xK m hm hpowK
      have hcomm : Commute x y⁻¹ := by
        have h1 : y * x * y⁻¹ = x := congrArg Subtype.val hx_eq
        change x * y⁻¹ = y⁻¹ * x
        calc
          x * y⁻¹ = y⁻¹ * (y * x * y⁻¹) := by group
          _ = y⁻¹ * x := by rw [h1]
      have h1 : (x * y⁻¹) ^ m = 1 := by
        rw [hcomm.mul_pow, inv_pow, hxy, mul_inv_cancel]
      exact mul_inv_eq_one.mp (htfG (x * y⁻¹) m hm h1)

/-- If `H` is torsion-free and nilpotent, then `H ⧸ Subgroup.center H` is torsion-free. -/
lemma torsionFree_quotient_center {H : Type*} [Group H] [Group.IsNilpotent H]
    (htf : ∀ x : H, ∀ n : ℕ, 0 < n → x ^ n = 1 → x = 1) :
    ∀ q : H ⧸ Subgroup.center H, ∀ n : ℕ, 0 < n → q ^ n = 1 → q = 1 := by
  intro q n hn hqn
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
  rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff] at hqn
  rw [QuotientGroup.eq_one_iff, Subgroup.mem_center_iff]
  intro y
  have hpow : (y * x * y⁻¹) ^ n = x ^ n := by
    rw [conj_pow, Subgroup.mem_center_iff.mp hqn y, mul_inv_cancel_right]
  have hconj : y * x * y⁻¹ = x := eq_of_pow_eq_of_torsionFree_nilpotent htf hn hpow
  calc
    y * x = (y * x * y⁻¹) * y := by group
    _ = x * y := by rw [hconj]

/-- Every quotient `H ⧸ upperCentralSeries H k` of a torsion-free nilpotent group is
torsion-free. -/
theorem torsionFree_quotient_upperCentralSeries {H : Type*} [Group H] [Group.IsNilpotent H]
    (htf : ∀ x : H, ∀ n : ℕ, 0 < n → x ^ n = 1 → x = 1) :
    ∀ k : ℕ, ∀ q : H ⧸ Subgroup.upperCentralSeries H k, ∀ n : ℕ, 0 < n → q ^ n = 1 → q = 1 := by
  intro k
  induction k with
  | zero =>
    intro q n hn hqn
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
    rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff, Subgroup.upperCentralSeries_zero,
      Subgroup.mem_bot] at hqn
    rw [htf x n hn hqn]
    rfl
  | succ k ih =>
    intro q n hn hqn
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
    rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff] at hqn
    rw [QuotientGroup.eq_one_iff]
    let Zk := Subgroup.upperCentralSeries H k
    have hQ_nilp : Group.IsNilpotent (H ⧸ Zk) := by
      obtain ⟨c, hc⟩ := Group.IsNilpotent.nilpotent H
      refine ⟨c, eq_top_iff.mpr fun w _ ↦ ?_⟩
      obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective Zk w
      exact Subgroup.upperCentralSeries.map (QuotientGroup.mk'_surjective Zk) c
        ⟨y, by rw [hc]; trivial, rfl⟩
    have hpow_c : (QuotientGroup.mk x : H ⧸ Zk) ^ n ∈ Subgroup.center (H ⧸ Zk) := by
      rw [← QuotientGroup.mk_pow, Subgroup.mem_center_iff]
      intro w
      obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective w
      have hcomm : ⁅x ^ n, y⁆ ∈ Zk := Subgroup.mem_upperCentralSeries_succ_iff.mp hqn y
      change QuotientGroup.mk y * QuotientGroup.mk (x ^ n) =
        QuotientGroup.mk (x ^ n) * QuotientGroup.mk y
      rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul]
      have h2 : (QuotientGroup.mk (x ^ n * y) : H ⧸ Zk) = QuotientGroup.mk (y * x ^ n) := by
        rw [QuotientGroup.eq]
        have hmem : (y * x ^ n)⁻¹ * (x ^ n * y) ∈ Zk := by
          have h1 : ⁅x ^ n, y⁆ = (x ^ n * y) * (y * x ^ n)⁻¹ := by
            rw [commutatorElement_def]; group
          have hnorm : Zk.Normal := inferInstance
          have hconj := hnorm.conj_mem _ hcomm (y * x ^ n)⁻¹
          have h3 : (y * x ^ n)⁻¹ * (x ^ n * y * (y * x ^ n)⁻¹) * (y * x ^ n) =
              (y * x ^ n)⁻¹ * (x ^ n * y) := by group
          rw [h1, inv_inv, h3] at hconj
          exact hconj
        exact (Zk.inv_mem_iff).mp (by
          have h4 : ((x ^ n * y)⁻¹ * (y * x ^ n))⁻¹ = (y * x ^ n)⁻¹ * (x ^ n * y) := by group
          rwa [h4])
      exact h2.symm
    have hq_c : (QuotientGroup.mk x : H ⧸ Zk) ∈ Subgroup.center (H ⧸ Zk) := by
      have h1 : (QuotientGroup.mk (QuotientGroup.mk x : H ⧸ Zk) :
          (H ⧸ Zk) ⧸ Subgroup.center (H ⧸ Zk)) ^ n = 1 := by
        rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]
        exact hpow_c
      exact (QuotientGroup.eq_one_iff _).mp
        (@torsionFree_quotient_center (H ⧸ Zk) _ hQ_nilp ih _ n hn h1)
    rw [Subgroup.mem_upperCentralSeries_succ_iff]
    intro y
    have hcomm : QuotientGroup.mk y * QuotientGroup.mk x =
        QuotientGroup.mk x * QuotientGroup.mk y :=
      Subgroup.mem_center_iff.mp hq_c (QuotientGroup.mk y)
    rw [← QuotientGroup.eq_one_iff (N := Zk), commutatorElement_def, QuotientGroup.mk_mul,
      QuotientGroup.mk_mul, QuotientGroup.mk_mul, QuotientGroup.mk_inv, QuotientGroup.mk_inv,
      ← hcomm]
    group

/-- `0`-definable first-order formula for the `k`-th term of the upper central series. -/
noncomputable def upperCentralFormula {G : Type*} :
    ℕ → Language.group[[(∅ : Set G)]].Formula (Fin 1)
  | 0 => Term.equal (Term.var 0) 1
  | k + 1 =>
    (substGroupFormula1 (upperCentralFormula k)
      (BaumslagSolitarOne.bs1CommTerm
        (Term.var (Sum.inl 0)) (Term.var (Sum.inr ())))).iAlls Unit

theorem realize_upperCentralFormula_iff {G : Type*} [Group G] (k : ℕ) (v : Fin 1 → G) :
    (upperCentralFormula (G := G) k).Realize v ↔ v 0 ∈ Subgroup.upperCentralSeries G k := by
  induction k generalizing v with
  | zero =>
    simp [upperCentralFormula]
  | succ k ih =>
    simp only [upperCentralFormula, Formula.realize_iAlls, realize_substGroupFormula1_iff, ih,
      BaumslagSolitarOne.bs1CommTerm_def, TauCeti.Group.realize_coeff_mul,
      TauCeti.Group.realize_coeff_inv, Term.realize_var, Sum.elim_inl, Sum.elim_inr,
      Subgroup.mem_upperCentralSeries_succ_iff, commutatorElement_def]
    exact ⟨fun h y ↦ h (fun _ ↦ y), fun h y ↦ h (y ())⟩

/-- **Step 3**: Any finitely generated virtually nilpotent non-virtually-abelian group `G`
interprets a finitely generated torsion-free 2-step nilpotent non-abelian group `Q`. -/
theorem exists_interpretable_twoStep_torsionFree_nonAbelian {G : Type u} [Group G] [Group.FG G]
    (hvn : Group.IsVirtuallyNilpotent G) (hva : ¬ Group.IsVirtuallyAbelian G) :
    ∃ (Q : Type u) (_ : Group Q),
      Group.FG Q ∧
      (∀ x : Q, ∀ n : ℕ, 0 < n → x ^ n = 1 → x = 1) ∧
      (∀ x y : Q, ⁅x, y⁆ ∈ Subgroup.center Q) ∧
      (∃ x y : Q, ⁅x, y⁆ ≠ 1) ∧
      Interpretable Language.group Q Language.group G := by
  obtain ⟨N', _, hN'_fg, hN'_nilp, hN'_tf, ⟨a, b, hab⟩, hN'_interp⟩ :=
    exists_interpretable_torsionFree_nonAbelian_nilpotent hvn hva
  let c : ℕ := Group.nilpotencyClass N'
  have hc_ge2 : 2 ≤ c := by
    by_contra hlt
    have hc1 : c ≤ 1 := by omega
    have htop : Subgroup.upperCentralSeries N' 1 = ⊤ :=
      (@Subgroup.upperCentralSeries_eq_top_iff_nilpotencyClass_le N' _ hN'_nilp 1).mpr hc1
    rw [Subgroup.upperCentralSeries_one] at htop
    have haZ : a ∈ Subgroup.center N' := htop.symm ▸ trivial
    have hcomm : b * a = a * b := Subgroup.mem_center_iff.mp haZ b
    apply hab
    rw [commutatorElement_def, ← hcomm]
    group
  let Zk : Subgroup N' := Subgroup.upperCentralSeries N' (c - 2)
  let Q := N' ⧸ Zk
  have hQ_interp : Interpretable Language.group Q Language.group N' :=
    interpretable_quotient_of_definable Zk ∅ (upperCentralFormula (c - 2))
      (realize_upperCentralFormula_iff (c - 2))
  have hQ_fg : Group.FG Q :=
    @Group.fg_of_surjective N' _ Q _ hN'_fg (QuotientGroup.mk' Zk)
      (QuotientGroup.mk'_surjective Zk)
  have hQ_tf : ∀ q : Q, ∀ n : ℕ, 0 < n → q ^ n = 1 → q = 1 :=
    @torsionFree_quotient_upperCentralSeries N' _ hN'_nilp hN'_tf (c - 2)
  have hcomap_uc : ∀ m : ℕ,
      (Subgroup.upperCentralSeries Q m).comap (QuotientGroup.mk' Zk) =
        Subgroup.upperCentralSeries N' (c - 2 + m) := by
    intro m
    induction m with
    | zero =>
      ext x
      simp only [Subgroup.mem_comap, Subgroup.upperCentralSeries_zero, Subgroup.mem_bot,
        Nat.add_zero]
      exact QuotientGroup.eq_one_iff x
    | succ m ihm =>
      ext x
      simp only [Subgroup.mem_comap, Subgroup.mem_upperCentralSeries_succ_iff, ← Nat.add_assoc]
      constructor
      · intro h y
        have hy := h (QuotientGroup.mk' Zk y)
        rw [← map_commutatorElement] at hy
        exact (SetLike.ext_iff.mp ihm ⁅x, y⁆).mp hy
      · intro h q
        obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective Zk q
        rw [← map_commutatorElement]
        exact (SetLike.ext_iff.mp ihm ⁅x, y⁆).mpr (h y)
  have hQ_twoStep : ∀ x y : Q, ⁅x, y⁆ ∈ Subgroup.center Q := by
    intro x y
    obtain ⟨u, rfl⟩ := QuotientGroup.mk'_surjective Zk x
    obtain ⟨v, rfl⟩ := QuotientGroup.mk'_surjective Zk y
    have htop : Subgroup.upperCentralSeries N' c = ⊤ :=
      @Subgroup.upperCentralSeries_nilpotencyClass N' _ hN'_nilp
    have hu : u ∈ Subgroup.upperCentralSeries N' (c - 2 + 2) := by
      rw [Nat.sub_add_cancel hc_ge2, htop]; trivial
    have huQ : QuotientGroup.mk' Zk u ∈ Subgroup.upperCentralSeries Q 2 :=
      (SetLike.ext_iff.mp (hcomap_uc 2) u).mpr hu
    have hcomm := Subgroup.mem_upperCentralSeries_succ_iff.mp huQ (QuotientGroup.mk' Zk v)
    rwa [Subgroup.upperCentralSeries_one] at hcomm
  have hQ_nonab : ∃ x y : Q, ⁅x, y⁆ ≠ 1 := by
    by_contra hall
    push Not at hall
    have huc1 : Subgroup.upperCentralSeries Q 1 = ⊤ := by
      rw [Subgroup.upperCentralSeries_one, eq_top_iff]
      intro x _
      rw [Subgroup.mem_center_iff]
      intro y
      have h1 := hall x y
      rw [commutatorElement_def] at h1
      calc
        y * x = (x * y * x⁻¹ * y⁻¹)⁻¹ * (x * y) := by group
        _ = 1⁻¹ * (x * y) := by rw [h1]
        _ = x * y := by simp
    have hN'_top : Subgroup.upperCentralSeries N' (c - 1) = ⊤ := by
      have h1 := hcomap_uc 1
      rw [huc1, Subgroup.comap_top, show c - 2 + 1 = c - 1 by omega] at h1
      exact h1.symm
    have hle : c ≤ c - 1 :=
      (@Subgroup.upperCentralSeries_eq_top_iff_nilpotencyClass_le N' _ hN'_nilp (c - 1)).mp
        hN'_top
    omega
  exact ⟨Q, inferInstance, hQ_fg, hQ_tf, hQ_twoStep, hQ_nonab,
    Interpretable.trans hQ_interp hN'_interp⟩

end Group
