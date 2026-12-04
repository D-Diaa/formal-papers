module

public import PaperLib.Geometry.Hyperbolic.WeilPetersson.Defs

import Mathlib.GroupTheory.FreeGroup.CyclicallyReduced
import TauCeti.GroupTheory.FreeGroup.Reduce

/-!
# Primitive Dehn Twists, Non-Primitive Square Rejection, and Separating Pushouts

Establishes non-vacuity and twist-doubling rejection for the primitive Dehn-twist predicates
`WeilPetersson.IsNonseparatingDehnTwistAut`, `WeilPetersson.IsSeparatingDehnTwistAut`, and
`WeilPetersson.IsPrimitiveDehnTwistAut` under standard Lean axioms.

## Main definitions

None (operates on `WeilPetersson.IsNonseparatingDehnTwistAut`,
`WeilPetersson.IsSeparatingDehnTwistAut`, and `WeilPetersson.IsPrimitiveDehnTwistAut`).

## Main results

* `PaperLib.WeilPetersson.exists_nonseparatingDehnTwistAut_one_one`: existence of a nontrivial
  non-separating HNN Dehn twist on `Orientable 1 1`.
* `PaperLib.WeilPetersson.not_isPrimitiveDehnTwistAut_sq_one_one`: the square `ψ ^ 2` of the
  standard non-separating Dehn twist on `Orientable 1 1` is not a primitive Dehn twist.
* `PaperLib.WeilPetersson.exists_separatingDehnTwistAut_two_zero`: existence of a nontrivial
  separating pushout Dehn twist on `Orientable 2 0`.

## References

* B. Farb and D. Margalit, *A Primer on Mapping Class Groups*, Princeton Mathematical Series 49,
  Princeton University Press, 2012, Chapter 3, ISBN 978-0-691-14794-9.
* S. A. Wolpert, *The Fenchel–Nielsen deformation*, Ann. of Math. (2) 115 (1982), 501–528.
-/

public section

noncomputable section

open Function MulAction Set WeilPetersson
open TauCeti.SurfaceGroup

namespace PaperLib.WeilPetersson

private lemma norm_pow_eq_reduceCyclically {α : Type*} [DecidableEq α]
    (x : FreeGroup α) (n : ℕ) :
    FreeGroup.norm (x ^ (n + 1)) =
      2 * (FreeGroup.reduceCyclically.conjugator x.toWord).length +
        (n + 1) * (FreeGroup.reduceCyclically x.toWord).length := by
  rw [FreeGroup.norm, FreeGroup.toWord_pow,
    FreeGroup.reduceCyclically.reduce_flatten_replicate_succ FreeGroup.isReduced_toWord n]
  simp only [List.length_append, List.length_flatten, List.map_replicate, List.sum_replicate,
    smul_eq_mul, FreeGroup.invRev_length]
  ring

private lemma reduceCyclically_eq_self {α : Type*} [DecidableEq α] :
    ∀ {L : List (α × Bool)}, FreeGroup.IsCyclicallyReduced L →
      FreeGroup.reduceCyclically L = L
  | L, hL => by
    induction L using List.bidirectionalRec with
    | nil => simp
    | singleton _ => simp
    | cons_append a l b _ =>
      rw [FreeGroup.reduceCyclically.cons_append]
      have hneq : ¬ (b.1 = a.1 ∧ b.2 = !a.2) := by
        rintro ⟨h1, h2⟩
        have h3 := (FreeGroup.isCyclicallyReduced_cons_append_iff.mp hL).2 h1
        rw [h3] at h2
        cases a.2 <;> simp at h2
      simp [hneq]

/-! ### 1. Concrete Non-Vacuity, Rejection, and Separating Pushout Witnesses -/

private def orientableOneOneEquivFreeGroupTwo : Orientable 1 1 ≃* FreeGroup (Fin 2) where
  toFun := Orientable.lift ![FreeGroup.of 0] ![FreeGroup.of 1]
    ![((FreeGroup.of 0)⁻¹ * (FreeGroup.of 1)⁻¹ * FreeGroup.of 0 * FreeGroup.of 1)⁻¹] (by
      rw [orientableWord_def, List.ofFn_succ, List.ofFn_zero, List.ofFn_succ, List.ofFn_zero]
      simp)
  invFun := FreeGroup.lift ![Orientable.a 1 1 0, Orientable.b 1 1 0]
  left_inv x := by
    refine DFunLike.congr_fun (Orientable.hom_ext
      (f := (FreeGroup.lift ![Orientable.a 1 1 0, Orientable.b 1 1 0]).comp
        (Orientable.lift ![FreeGroup.of 0] ![FreeGroup.of 1]
          ![((FreeGroup.of 0)⁻¹ * (FreeGroup.of 1)⁻¹ * FreeGroup.of 0 * FreeGroup.of 1)⁻¹] _))
      (f' := MonoidHom.id (Orientable 1 1))
      (Fin.forall_fin_one.mpr (by simp))
      (Fin.forall_fin_one.mpr (by simp))
      (Fin.forall_fin_one.mpr ?_)) x
    have hrel := Orientable.orientableWord_a_b_peripheral 1 1
    rw [orientableWord_def, List.ofFn_succ, List.ofFn_zero, List.ofFn_succ, List.ofFn_zero,
      List.prod_cons, List.prod_nil, mul_one, List.prod_cons, List.prod_nil, mul_one] at hrel
    rw [MonoidHom.comp_apply, MonoidHom.id_apply, Orientable.lift_peripheral]
    change FreeGroup.lift ![Orientable.a 1 1 0, Orientable.b 1 1 0]
      ((FreeGroup.of 0)⁻¹ * (FreeGroup.of 1)⁻¹ * FreeGroup.of 0 * FreeGroup.of 1)⁻¹ =
      Orientable.peripheral 1 1 0
    simp only [map_inv, map_mul, FreeGroup.lift_apply_of]
    change ((Orientable.a 1 1 0)⁻¹ * (Orientable.b 1 1 0)⁻¹ *
      Orientable.a 1 1 0 * Orientable.b 1 1 0)⁻¹ = Orientable.peripheral 1 1 0
    exact (eq_inv_of_mul_eq_one_right (by simpa [mul_assoc] using hrel)).symm
  right_inv x := by
    refine DFunLike.congr_fun (FreeGroup.ext_hom
      ((Orientable.lift ![FreeGroup.of 0] ![FreeGroup.of 1]
        ![((FreeGroup.of 0)⁻¹ * (FreeGroup.of 1)⁻¹ * FreeGroup.of 0 * FreeGroup.of 1)⁻¹] _).comp
        (FreeGroup.lift ![Orientable.a 1 1 0, Orientable.b 1 1 0]))
      (MonoidHom.id _) fun i ↦ ?_) x
    fin_cases i <;> simp
  map_mul' := map_mul _

@[simp]
private lemma orientableOneOneEquivFreeGroupTwo_a :
    orientableOneOneEquivFreeGroupTwo (Orientable.a 1 1 0) = FreeGroup.of 0 := by
  change Orientable.lift _ _ _ _ (Orientable.a 1 1 0) = _
  simp

private def abelianizeOneOne : Orientable 1 1 →* Multiplicative (ℤ × ℤ) :=
  Orientable.lift ![Multiplicative.ofAdd (1, 0)] ![Multiplicative.ofAdd (0, 1)]
    ![1] (by
      rw [orientableWord_def, List.ofFn_succ, List.ofFn_zero, List.ofFn_succ, List.ofFn_zero]
      simp)

private def dehnTwistOneOneMulAut : MulAut (Orientable 1 1) :=
  let a0 := Orientable.a 1 1 0
  let b0 := Orientable.b 1 1 0
  let p0 := Orientable.peripheral 1 1 0
  have hrel : a0⁻¹ * b0⁻¹ * a0 * b0 * p0 = 1 := by
    have h := Orientable.orientableWord_a_b_peripheral 1 1
    rw [orientableWord_def, List.ofFn_succ, List.ofFn_zero, List.ofFn_succ, List.ofFn_zero,
      List.prod_cons, List.prod_nil, mul_one, List.prod_cons, List.prod_nil, mul_one] at h
    exact h
  have hf : orientableWord ![a0] ![b0 * a0] ![a0⁻¹ * p0 * a0] = 1 := by
    rw [orientableWord_def, List.ofFn_succ, List.ofFn_zero, List.ofFn_succ, List.ofFn_zero,
      List.prod_cons, List.prod_nil, mul_one, List.prod_cons, List.prod_nil, mul_one]
    simp only [Matrix.cons_val_fin_one]
    have h1 : a0⁻¹ * (b0 * a0)⁻¹ * a0 * (b0 * a0) * (a0⁻¹ * p0 * a0) =
        a0⁻¹ * (a0⁻¹ * b0⁻¹ * a0 * b0 * p0) * a0 := by group
    rw [h1, hrel, mul_one, inv_mul_cancel]
  have hg : orientableWord ![a0] ![b0 * a0⁻¹] ![a0 * p0 * a0⁻¹] = 1 := by
    rw [orientableWord_def, List.ofFn_succ, List.ofFn_zero, List.ofFn_succ, List.ofFn_zero,
      List.prod_cons, List.prod_nil, mul_one, List.prod_cons, List.prod_nil, mul_one]
    simp only [Matrix.cons_val_fin_one]
    have h1 : a0⁻¹ * (b0 * a0⁻¹)⁻¹ * a0 * (b0 * a0⁻¹) * (a0 * p0 * a0⁻¹) =
        a0 * (a0⁻¹ * b0⁻¹ * a0 * b0 * p0) * a0⁻¹ := by group
    rw [h1, hrel, mul_one, mul_inv_cancel]
  let f := Orientable.lift ![a0] ![b0 * a0] ![a0⁻¹ * p0 * a0] hf
  let g := Orientable.lift ![a0] ![b0 * a0⁻¹] ![a0 * p0 * a0⁻¹] hg
  { toFun := f
    invFun := g
    left_inv := fun x ↦ DFunLike.congr_fun (Orientable.hom_ext
      (f := g.comp f) (f' := MonoidHom.id _)
      (Fin.forall_fin_one.mpr (by
        dsimp only [f, g, a0]
        simp))
      (Fin.forall_fin_one.mpr (by
        dsimp only [MonoidHom.comp_apply, MonoidHom.id_apply, f, g, a0, b0]
        simp only [Orientable.lift_b, Orientable.lift_a, Matrix.cons_val_fin_one, map_mul]
        group))
      (Fin.forall_fin_one.mpr (by
        dsimp only [MonoidHom.comp_apply, MonoidHom.id_apply, f, g, a0, p0]
        simp only [Orientable.lift_peripheral, Orientable.lift_a, Matrix.cons_val_fin_one,
          map_mul, map_inv]
        group))) x
    right_inv := fun x ↦ DFunLike.congr_fun (Orientable.hom_ext
      (f := f.comp g) (f' := MonoidHom.id _)
      (Fin.forall_fin_one.mpr (by
        dsimp only [f, g, a0]
        simp))
      (Fin.forall_fin_one.mpr (by
        dsimp only [MonoidHom.comp_apply, MonoidHom.id_apply, f, g, a0, b0]
        simp only [Orientable.lift_b, Orientable.lift_a, Matrix.cons_val_fin_one, map_mul, map_inv]
        group))
      (Fin.forall_fin_one.mpr (by
        dsimp only [MonoidHom.comp_apply, MonoidHom.id_apply, f, g, a0, p0]
        simp only [Orientable.lift_peripheral, Orientable.lift_a, Matrix.cons_val_fin_one,
          map_mul, map_inv]
        group))) x
    map_mul' := f.map_mul }

private lemma dehnTwistOneOneMulAut_a :
    dehnTwistOneOneMulAut (Orientable.a 1 1 0) = Orientable.a 1 1 0 := by
  change Orientable.lift _ _ _ _ (Orientable.a 1 1 0) = _
  simp

private lemma dehnTwistOneOneMulAut_b :
    dehnTwistOneOneMulAut (Orientable.b 1 1 0) = Orientable.b 1 1 0 * Orientable.a 1 1 0 := by
  change Orientable.lift _ _ _ _ (Orientable.b 1 1 0) = _
  simp

private lemma dehnTwistOneOneMulAut_peripheral :
    dehnTwistOneOneMulAut (Orientable.peripheral 1 1 0) =
      (Orientable.a 1 1 0)⁻¹ * Orientable.peripheral 1 1 0 * Orientable.a 1 1 0 := by
  change Orientable.lift _ _ _ _ (Orientable.peripheral 1 1 0) = _
  simp

private def dehnTwistOneOneAut : pureBorderedAutSubgroup 1 1 :=
  ⟨dehnTwistOneOneMulAut, mem_pureBorderedAutSubgroup_iff.mpr ⟨true, fun i ↦ by
    have hi : i = 0 := Fin.eq_zero i
    subst hi
    exact ⟨(Orientable.a 1 1 0)⁻¹, by simpa [mul_assoc] using dehnTwistOneOneMulAut_peripheral⟩⟩⟩

private lemma isEssential_a_oneOne : IsEssentialElement (Orientable.a 1 1 0) := by
  let e := orientableOneOneEquivFreeGroupTwo
  refine ⟨fun h1 ↦ ?_, ?_⟩
  · have h2 := congrArg e h1
    simp [e, orientableOneOneEquivFreeGroupTwo] at h2
  · rintro ⟨i, k, h, hh⟩
    have hi : i = 0 := Fin.eq_zero i
    subst hi
    have h_ab := congrArg abelianizeOneOne hh
    have hp : abelianizeOneOne (Orientable.peripheral 1 1 0) = 1 := by simp [abelianizeOneOne]
    have ha : abelianizeOneOne (Orientable.a 1 1 0) = Multiplicative.ofAdd (1, 0) := by
      simp [abelianizeOneOne]
    rw [map_mul, map_mul, map_zpow, map_inv, hp, one_zpow, mul_one, mul_inv_cancel, ha] at h_ab
    have hfst : (1 : ℤ) = 0 := congrArg (fun u : Multiplicative (ℤ × ℤ) ↦ u.toAdd.1) h_ab
    omega

private lemma isPrimitiveIn_a_oneOne : IsPrimitiveIn (Orientable.a 1 1 0) := by
  let e := orientableOneOneEquivFreeGroupTwo
  refine ⟨isEssential_a_oneOne.1, fun δ k hk hpow ↦ ?_⟩
  have h1 := congrArg (fun x ↦ (e x).toWord.length) hpow
  have hea : e (Orientable.a 1 1 0) = FreeGroup.of 0 := by
    simp [e, orientableOneOneEquivFreeGroupTwo]
  rw [hea, map_pow] at h1
  rcases Nat.eq_zero_or_pos k with rfl | hkpos
  · omega
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hkpos.ne'
  change (FreeGroup.of (0 : Fin 2)).toWord.length = FreeGroup.norm (e δ ^ (m + 1)) at h1
  rw [FreeGroup.toWord_of, List.length_singleton, norm_pow_eq_reduceCyclically] at h1
  have hrc : (FreeGroup.reduceCyclically (e δ).toWord).length = 0 := by nlinarith
  have hlen0 : FreeGroup.reduceCyclically (e δ).toWord = [] :=
    List.length_eq_zero_iff.mp hrc
  have hc := FreeGroup.reduceCyclically.conj_conjugator_reduceCyclically (e δ).toWord
  rw [hlen0, List.append_nil] at hc
  have hed1 : e δ = 1 := by
    rw [← FreeGroup.mk_toWord (x := e δ), ← hc, ← FreeGroup.mul_mk, ← FreeGroup.inv_mk,
      mul_inv_cancel]
  have heq : (FreeGroup.of (0 : Fin 2)) = 1 := by
    have h2 := congrArg e hpow
    rwa [hea, map_pow, hed1, one_pow] at h2
  exact FreeGroup.of_ne_one 0 heq

private def freeGroupSwapEquiv :
    Subgroup.zpowers (FreeGroup.of (0 : Fin 2)) ≃*
      Subgroup.zpowers (FreeGroup.of (1 : Fin 2)) :=
  let sw : FreeGroup (Fin 2) →* FreeGroup (Fin 2) :=
    FreeGroup.lift ![FreeGroup.of 1, FreeGroup.of 0]
  have hsw_sq : ∀ z : FreeGroup (Fin 2), sw (sw z) = z := fun z ↦
    DFunLike.congr_fun (FreeGroup.ext_hom (sw.comp sw) (MonoidHom.id _) fun i ↦ by
      fin_cases i <;> simp [sw]) z
  have hsw12 : sw (FreeGroup.of 0) = FreeGroup.of 1 := by simp [sw]
  have hsw21 : sw (FreeGroup.of 1) = FreeGroup.of 0 := by simp [sw]
  { toFun := fun ⟨y, hy⟩ ↦ ⟨sw y, by
      obtain ⟨k, hk⟩ := hy
      exact ⟨k, by rw [← hk, map_zpow, hsw12]⟩⟩
    invFun := fun ⟨z, hz⟩ ↦ ⟨sw z, by
      obtain ⟨k, hk⟩ := hz
      exact ⟨k, by rw [← hk, map_zpow, hsw21]⟩⟩
    left_inv := fun ⟨y, _⟩ ↦ Subtype.ext (hsw_sq y)
    right_inv := fun ⟨z, _⟩ ↦ Subtype.ext (hsw_sq z)
    map_mul' := fun ⟨a, _⟩ ⟨b, _⟩ ↦ Subtype.ext (sw.map_mul a b) }

private lemma coe_freeGroupSwapEquiv (a : Subgroup.zpowers (FreeGroup.of (0 : Fin 2))) :
    (freeGroupSwapEquiv a : FreeGroup (Fin 2)) =
      FreeGroup.lift ![FreeGroup.of 1, FreeGroup.of 0] (a : FreeGroup (Fin 2)) :=
  rfl

private lemma isNonseparating_dehnTwistOneOneAut :
    IsNonseparatingDehnTwistAut
      (Quotient.mk (unorientedConjSetoid 1 1) ⟨Orientable.a 1 1 0, isEssential_a_oneOne⟩)
      dehnTwistOneOneAut.1 := by
  let x : {z : Orientable 1 1 // IsEssentialElement z} :=
    ⟨Orientable.a 1 1 0, isEssential_a_oneOne⟩
  let G := FreeGroup (Fin 2)
  let x₁ : G := FreeGroup.of 0
  let x₂ : G := FreeGroup.of 1
  let φ := freeGroupSwapEquiv
  let a0 := Orientable.a 1 1 0
  let b0 := Orientable.b 1 1 0
  let toO : G →* Orientable 1 1 := FreeGroup.lift ![a0, b0 * a0 * b0⁻¹]
  let fw : HNNExtension G (Subgroup.zpowers x₁) (Subgroup.zpowers x₂) φ →* Orientable 1 1 :=
    HNNExtension.lift toO b0 fun a ↦ by
      obtain ⟨k, hk⟩ := a.2
      have ha_eq : (a : G) = x₁ ^ k := hk.symm
      have hsw : FreeGroup.lift ![FreeGroup.of (1 : Fin 2), FreeGroup.of 0] x₁ =
          FreeGroup.of 1 := by dsimp only [x₁]; simp
      have hfk : FreeGroup.lift ![FreeGroup.of (1 : Fin 2), FreeGroup.of 0] (x₁ ^ k) =
          FreeGroup.of 1 ^ k := by
        rw [map_zpow, hsw]
      rw [coe_freeGroupSwapEquiv, ha_eq, hfk, map_zpow, map_zpow]
      have h0 : toO x₁ = a0 := by dsimp only [toO, x₁]; rw [FreeGroup.lift_apply_of]; rfl
      have h1 : toO (FreeGroup.of 1) = b0 * a0 * b0⁻¹ := by
        dsimp only [toO]; rw [FreeGroup.lift_apply_of]; rfl
      rw [h0, h1]
      simp
  let bk : Orientable 1 1 →* HNNExtension G (Subgroup.zpowers x₁) (Subgroup.zpowers x₂) φ :=
    Orientable.lift ![HNNExtension.of x₁] ![HNNExtension.t]
      ![((HNNExtension.of x₁)⁻¹ * HNNExtension.t⁻¹ * HNNExtension.of x₁ * HNNExtension.t)⁻¹] (by
      rw [orientableWord_def, List.ofFn_succ, List.ofFn_zero, List.ofFn_succ, List.ofFn_zero]
      simp [mul_assoc])
  have hfw_x1 : fw (HNNExtension.of x₁) = a0 := by
    dsimp only [fw]; rw [HNNExtension.lift_of]; dsimp only [toO, x₁]
    rw [FreeGroup.lift_apply_of]; rfl
  have hfw_x2 : fw (HNNExtension.of x₂) = b0 * a0 * b0⁻¹ := by
    dsimp only [fw]; rw [HNNExtension.lift_of]; dsimp only [toO, x₂]
    rw [FreeGroup.lift_apply_of]; rfl
  have hfw_t : fw HNNExtension.t = b0 := by
    dsimp only [fw]; rw [HNNExtension.lift_t]
  have hbk_a : bk a0 = HNNExtension.of x₁ := by
    dsimp only [bk, a0]; rw [Orientable.lift_a]; rfl
  have hbk_b : bk b0 = HNNExtension.t := by
    dsimp only [bk, b0]; rw [Orientable.lift_b]; rfl
  have hp : Orientable.peripheral 1 1 0 = (a0⁻¹ * b0⁻¹ * a0 * b0)⁻¹ := by
    have hrel := Orientable.orientableWord_a_b_peripheral 1 1
    rw [orientableWord_def, List.ofFn_succ, List.ofFn_zero, List.ofFn_succ, List.ofFn_zero,
      List.prod_cons, List.prod_nil, mul_one, List.prod_cons, List.prod_nil, mul_one] at hrel
    exact eq_inv_of_mul_eq_one_right (by simpa [a0, b0, mul_assoc] using hrel)
  have hbk_p : bk (Orientable.peripheral 1 1 0) =
      ((HNNExtension.of x₁)⁻¹ * HNNExtension.t⁻¹ * HNNExtension.of x₁ * HNNExtension.t)⁻¹ := by
    dsimp only [bk]; rw [Orientable.lift_peripheral]; rfl
  let e : HNNExtension G (Subgroup.zpowers x₁) (Subgroup.zpowers x₂) φ ≃* Orientable 1 1 :=
    { toFun := fw
      invFun := bk
      left_inv := fun z ↦ DFunLike.congr_fun (HNNExtension.hom_ext
        (f := bk.comp fw) (g := MonoidHom.id _)
        (FreeGroup.ext_hom ((bk.comp fw).comp HNNExtension.of)
          ((MonoidHom.id _).comp HNNExtension.of) fun i ↦ by
          fin_cases i
          · change bk (fw (HNNExtension.of x₁)) = HNNExtension.of x₁
            rw [hfw_x1, hbk_a]
          · change bk (fw (HNNExtension.of x₂)) = HNNExtension.of x₂
            rw [hfw_x2, map_mul, map_mul, map_inv, hbk_b, hbk_a]
            have heq := HNNExtension.equiv_eq_conj (φ := φ) ⟨x₁, Subgroup.mem_zpowers x₁⟩
            have hφ1 : (φ ⟨x₁, Subgroup.mem_zpowers x₁⟩ : G) = x₂ := by
              rw [coe_freeGroupSwapEquiv]; simp [x₁, x₂]
            rw [hφ1] at heq
            exact heq.symm)
        (by
          change bk (fw HNNExtension.t) = HNNExtension.t
          rw [hfw_t, hbk_b])) z
      right_inv := fun z ↦ DFunLike.congr_fun (Orientable.hom_ext
        (f := fw.comp bk) (f' := MonoidHom.id _)
        (Fin.forall_fin_one.mpr (by
          rw [MonoidHom.comp_apply, MonoidHom.id_apply]
          change fw (bk a0) = a0
          rw [hbk_a, hfw_x1]))
        (Fin.forall_fin_one.mpr (by
          rw [MonoidHom.comp_apply, MonoidHom.id_apply]
          change fw (bk b0) = b0
          rw [hbk_b, hfw_t]))
        (Fin.forall_fin_one.mpr (by
          rw [MonoidHom.comp_apply, MonoidHom.id_apply, hbk_p, map_inv, map_mul, map_mul,
            map_mul, map_inv, map_inv, hfw_x1, hfw_t, hp]))) z
      map_mul' := fw.map_mul }
  refine ⟨isPrimitiveIn_a_oneOne.2, x, G, inferInstance, x₁, x₂, φ, e, 1,
    rfl, Or.inl rfl, ?_, ?_⟩
  · exact hfw_x1
  · ext z
    have hcomp : ((e.symm.trans (HNNExtension.dehnTwist φ ⟨x₁ ^ (1 : ℤ),
        Subgroup.mem_centralizer_iff.mpr fun _ ⟨k, hk⟩ ↦ by
          rw [← hk, ← zpow_add, ← zpow_add, add_comm]⟩)).trans e :
          MulAut (Orientable 1 1)).toMonoidHom =
        dehnTwistOneOneAut.1.toMonoidHom := by
      refine Orientable.hom_ext
        (Fin.forall_fin_one.mpr (by
          change fw (HNNExtension.dehnTwist φ _ (bk a0)) = dehnTwistOneOneMulAut a0
          rw [hbk_a, HNNExtension.dehnTwist_of, hfw_x1, dehnTwistOneOneMulAut_a]))
        (Fin.forall_fin_one.mpr (by
          change fw (HNNExtension.dehnTwist φ _ (bk b0)) = dehnTwistOneOneMulAut b0
          rw [hbk_b, HNNExtension.dehnTwist_t, map_mul, hfw_t]
          change b0 * fw (HNNExtension.of (x₁ ^ (1 : ℤ))) = dehnTwistOneOneMulAut b0
          rw [zpow_one, hfw_x1, dehnTwistOneOneMulAut_b]))
        (Fin.forall_fin_one.mpr (by
          change fw (HNNExtension.dehnTwist φ _ (bk (Orientable.peripheral 1 1 0))) =
            dehnTwistOneOneMulAut (Orientable.peripheral 1 1 0)
          rw [hbk_p, dehnTwistOneOneMulAut_peripheral, hp]
          simp only [map_inv, map_mul, HNNExtension.dehnTwist_of, HNNExtension.dehnTwist_t,
            zpow_one, hfw_t, hfw_x1]
          dsimp only [a0, b0]
          group
          simp only [zpow_two, mul_assoc]))
    exact DFunLike.congr_fun hcomp.symm z

/-- Existence of a nontrivial non-separating HNN Dehn twist on `Orientable 1 1`. -/
theorem exists_nonseparatingDehnTwistAut_one_one :
    ∃ (η : EssentialCurve 1 1) (ψ : pureBorderedAutSubgroup 1 1),
      IsNonseparatingDehnTwistAut η ψ.1 ∧
      (QuotientGroup.mk ψ : BorderedMappingClassGroup 1 1) ≠ 1 := by
  refine ⟨_, dehnTwistOneOneAut, isNonseparating_dehnTwistOneOneAut, fun h1 ↦ ?_⟩
  obtain ⟨w, hw⟩ := (QuotientGroup.eq_one_iff dehnTwistOneOneAut).mp h1
  have hw' := congrArg (fun f : MulAut (Orientable 1 1) ↦
    abelianizeOneOne (f (Orientable.b 1 1 0))) hw
  have hb_eq : dehnTwistOneOneAut.1 (Orientable.b 1 1 0) =
      Orientable.b 1 1 0 * Orientable.a 1 1 0 := dehnTwistOneOneMulAut_b
  change abelianizeOneOne ((MulAut.conj w) (Orientable.b 1 1 0)) =
    abelianizeOneOne (dehnTwistOneOneAut.1 (Orientable.b 1 1 0)) at hw'
  rw [hb_eq] at hw'
  simp only [MulAut.conj_apply, map_mul, map_inv] at hw'
  rw [mul_comm (abelianizeOneOne w), mul_assoc, mul_inv_cancel, mul_one] at hw'
  have hfst : (0 : ℤ) = 1 := by
    simpa [abelianizeOneOne] using congrArg (fun u : Multiplicative (ℤ × ℤ) ↦ u.toAdd.1) hw'
  omega

/-- The twist-doubled square `ψ ^ 2` of the standard non-separating Dehn twist on
`Orientable 1 1` is NOT a primitive Dehn twist (`IsPrimitiveDehnTwistAut`). -/
theorem not_isPrimitiveDehnTwistAut_sq_one_one :
    ∃ (η : EssentialCurve 1 1) (ψ : pureBorderedAutSubgroup 1 1),
      IsNonseparatingDehnTwistAut η ψ.1 ∧ ¬ IsPrimitiveDehnTwistAut η (ψ.1 ^ 2) := by
  let η₀ : EssentialCurve 1 1 :=
    Quotient.mk (unorientedConjSetoid 1 1) ⟨Orientable.a 1 1 0, isEssential_a_oneOne⟩
  refine ⟨η₀, dehnTwistOneOneAut, isNonseparating_dehnTwistOneOneAut, ?_⟩
  have hsq_b : abelianizeOneOne ((dehnTwistOneOneAut.1 ^ 2) (Orientable.b 1 1 0)) =
      Multiplicative.ofAdd (2, 1) := by
    change abelianizeOneOne (dehnTwistOneOneMulAut (dehnTwistOneOneMulAut (Orientable.b 1 1 0))) = _
    rw [dehnTwistOneOneMulAut_b, map_mul, dehnTwistOneOneMulAut_b, dehnTwistOneOneMulAut_a,
      map_mul, map_mul]
    simp only [abelianizeOneOne, Orientable.lift_b, Orientable.lift_a, Matrix.cons_val_fin_one,
      ← ofAdd_add]
    rfl
  have hsq_even : ∀ z : Orientable 1 1,
      (abelianizeOneOne ((dehnTwistOneOneAut.1 ^ 2) z) * (abelianizeOneOne z)⁻¹).toAdd.1 =
        2 * (abelianizeOneOne z).toAdd.2 := by
    let φ : Orientable 1 1 →* Multiplicative (ℤ × ℤ) :=
      { toFun := fun z ↦
          abelianizeOneOne ((dehnTwistOneOneAut.1 ^ 2) z) * (abelianizeOneOne z)⁻¹
        map_one' := by simp
        map_mul' := fun x y ↦ by simp only [map_mul, mul_inv_rev]; ac_rfl }
    let χ : Orientable 1 1 →* Multiplicative (ℤ × ℤ) :=
      { toFun := fun z ↦ Multiplicative.ofAdd (2 * (abelianizeOneOne z).toAdd.2, 0)
        map_one' := by simp
        map_mul' := fun x y ↦ by
          simp only [map_mul, toAdd_mul, Prod.snd_add, mul_add, ← ofAdd_add, Prod.mk_add_mk,
            add_zero] }
    have heq : φ = χ := Orientable.hom_ext
      (Fin.forall_fin_one.mpr (by
        change abelianizeOneOne
            (dehnTwistOneOneMulAut (dehnTwistOneOneMulAut (Orientable.a 1 1 0))) *
          (abelianizeOneOne (Orientable.a 1 1 0))⁻¹ = χ (Orientable.a 1 1 0)
        rw [dehnTwistOneOneMulAut_a, dehnTwistOneOneMulAut_a, mul_inv_cancel]
        simp [χ, abelianizeOneOne]; rfl))
      (Fin.forall_fin_one.mpr (by
        change abelianizeOneOne ((dehnTwistOneOneAut.1 ^ 2) (Orientable.b 1 1 0)) *
          (abelianizeOneOne (Orientable.b 1 1 0))⁻¹ = χ (Orientable.b 1 1 0)
        have hb0 : abelianizeOneOne (Orientable.b 1 1 0) = Multiplicative.ofAdd (0, 1) := by
          simp [abelianizeOneOne]
        rw [hsq_b, hb0, ← ofAdd_neg, ← ofAdd_add]
        simp [χ, hb0]))
      (Fin.forall_fin_one.mpr (by
        change abelianizeOneOne (dehnTwistOneOneMulAut (dehnTwistOneOneMulAut
          (Orientable.peripheral 1 1 0))) * (abelianizeOneOne (Orientable.peripheral 1 1 0))⁻¹ =
          χ (Orientable.peripheral 1 1 0)
        have hp2 : dehnTwistOneOneMulAut (dehnTwistOneOneMulAut (Orientable.peripheral 1 1 0)) =
            (Orientable.a 1 1 0)⁻¹ * ((Orientable.a 1 1 0)⁻¹ * Orientable.peripheral 1 1 0 *
              Orientable.a 1 1 0) * Orientable.a 1 1 0 := by
          rw [dehnTwistOneOneMulAut_peripheral, map_mul, map_mul, map_inv,
            dehnTwistOneOneMulAut_a, dehnTwistOneOneMulAut_peripheral]
        rw [hp2]
        simp [χ, abelianizeOneOne]; rfl))
    intro z
    exact congrArg (fun u : Multiplicative (ℤ × ℤ) ↦ u.toAdd.1) (DFunLike.congr_fun heq z)
  rintro (hsep | hns)
  · rcases hsep with ⟨_, x, G₁, G₂, _, _, i₁, i₂, j₁, j₂, hsq, ε, _, _, _, _, _, _, _, hψ⟩
    let z : Subgroup.centralizer (Set.range i₂) :=
      ⟨i₂ (Multiplicative.ofAdd ε),
        Subgroup.mem_centralizer_iff.mpr fun _ ⟨u, hu⟩ ↦
          hu ▸ (by rw [← map_mul, ← map_mul, mul_comm])⟩
    have htriv : abelianizeOneOne.comp (hsq.dehnTwist z).toMonoidHom = abelianizeOneOne := by
      refine hsq.hom_ext (MonoidHom.ext fun g₁ ↦ ?_) (MonoidHom.ext fun g₂ ↦ ?_)
      · simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, hsq.dehnTwist_apply_left]
      · simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, hsq.dehnTwist_apply_right,
          map_mul, map_inv]
        rw [mul_comm (abelianizeOneOne (j₂ ↑z)), mul_assoc, mul_inv_cancel, mul_one]
    have hcontra := DFunLike.congr_fun htriv (Orientable.b 1 1 0)
    change abelianizeOneOne (hsq.dehnTwist z (Orientable.b 1 1 0)) =
      abelianizeOneOne (Orientable.b 1 1 0) at hcontra
    rw [← hψ, hsq_b] at hcontra
    have h12 : (2 : ℤ) = 0 := by
      simpa [abelianizeOneOne] using
        congrArg (fun u : Multiplicative (ℤ × ℤ) ↦ u.toAdd.1) hcontra
    omega
  · rcases hns with ⟨_, x, G, _, x₁, x₂, φ, e, ε, hx_eq, hε, hex₁, hψ⟩
    let z : Subgroup.centralizer (Subgroup.zpowers x₁ : Set G) :=
      ⟨x₁ ^ ε, Subgroup.mem_centralizer_iff.mpr fun _ ⟨k, hk⟩ ↦ by
        rw [← hk, ← zpow_add, ← zpow_add, add_comm]⟩
    have hx_conj : ∃ h : Orientable 1 1,
        x.1 = h * Orientable.a 1 1 0 * h⁻¹ ∨ x.1 = h * (Orientable.a 1 1 0)⁻¹ * h⁻¹ :=
      Quotient.exact hx_eq.symm
    have hmod_x : ((abelianizeOneOne x.1).toAdd.1 : ZMod 2) = 1 := by
      obtain ⟨h, hh | hh⟩ := hx_conj
      · have hab : abelianizeOneOne x.1 = Multiplicative.ofAdd (1, 0) := by
          rw [hh, map_mul, map_mul, map_inv, mul_comm (abelianizeOneOne h), mul_assoc,
            mul_inv_cancel, mul_one]
          simp [abelianizeOneOne]
        simp [hab]
      · have hab : abelianizeOneOne x.1 = Multiplicative.ofAdd (-1, 0) := by
          simp only [hh, map_mul, map_inv]
          rw [mul_assoc, mul_comm _ (abelianizeOneOne h)⁻¹, ← mul_assoc, mul_inv_cancel, one_mul]
          simp [abelianizeOneOne]
          rfl
        rw [hab]; decide
    have ht_eq := DFunLike.congr_fun (congrArg MulEquiv.toMonoidHom hψ) (e HNNExtension.t)
    change (dehnTwistOneOneAut.1 ^ 2) (e HNNExtension.t) =
      e (HNNExtension.dehnTwist φ z (e.symm (e HNNExtension.t))) at ht_eq
    rw [e.symm_apply_apply, HNNExtension.dehnTwist_t, map_mul] at ht_eq
    have h_lhs := hsq_even (e HNNExtension.t)
    have hez : e (HNNExtension.of (z : G)) = x.1 ^ ε := by
      change e (HNNExtension.of (x₁ ^ ε)) = x.1 ^ ε
      rw [HNNExtension.of.map_zpow, map_zpow, hex₁]
    have h_step : abelianizeOneOne ((dehnTwistOneOneAut.1 ^ 2) (e HNNExtension.t)) *
        (abelianizeOneOne (e HNNExtension.t))⁻¹ = abelianizeOneOne x.1 ^ ε := by
      rw [ht_eq, hez, map_mul, mul_comm (abelianizeOneOne (e HNNExtension.t)), mul_assoc,
        mul_inv_cancel, mul_one, map_zpow]
    rw [h_step, toAdd_zpow] at h_lhs
    have hmod_lhs :
        (((ε • (abelianizeOneOne x.1).toAdd).1 : ℤ) : ZMod 2) =
          (((2 * (abelianizeOneOne (e HNNExtension.t)).toAdd.2 : ℤ)) : ZMod 2) :=
      congrArg (Int.cast : ℤ → ZMod 2) h_lhs
    simp only [smul_eq_mul, Prod.smul_fst, Int.cast_mul, Int.cast_ofNat,
      hmod_x, mul_one] at hmod_lhs
    have hmod_lhs' : (ε : ZMod 2) = 0 := by
      have h0 : ((2 : ZMod 2) * ↑(abelianizeOneOne (e HNNExtension.t)).toAdd.2) = 0 := by
        rw [show (2 : ZMod 2) = 0 by decide, zero_mul]
      simpa [h0] using hmod_lhs
    rcases hε with rfl | rfl <;> revert hmod_lhs' <;> decide

private def abelianizeFreeGroupTwo : FreeGroup (Fin 2) →* Multiplicative (ℤ × ℤ) :=
  FreeGroup.lift ![Multiplicative.ofAdd (1, 0), Multiplicative.ofAdd (0, 1)]

private lemma zpow_eq_one_of_reduceCyclically_ne_zero {α : Type*} [DecidableEq α]
    {w : FreeGroup α} (hw : (FreeGroup.reduceCyclically w.toWord).length ≠ 0)
    {k : ℤ} (hk : w ^ k = 1) : k = 0 := by
  by_contra hne
  rcases Int.lt_trichotomy k 0 with hneg | rfl | hpos
  · obtain ⟨n, hn⟩ := Int.eq_negSucc_of_lt_zero hneg
    have hnorm : FreeGroup.norm (w ^ (n + 1)) = 0 := by
      have hk' : w ^ (n + 1) = 1 := by
        have h1 : (w ^ (-(n + 1 : ℤ)))⁻¹ = 1 := by rw [← Int.negSucc_eq, ← hn, hk, inv_one]
        rw [zpow_neg, inv_inv] at h1
        exact_mod_cast h1
      simp [FreeGroup.norm, hk']
    rw [norm_pow_eq_reduceCyclically] at hnorm
    have : 0 < (n + 1) * (FreeGroup.reduceCyclically w.toWord).length :=
      Nat.mul_pos (Nat.succ_pos n) (Nat.pos_of_ne_zero hw)
    omega
  · exact absurd rfl hne
  · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le hpos.le
    rcases n with _ | n
    · rw [Int.ofNat_zero] at hn; exact absurd hn hne
    · have hnorm : FreeGroup.norm (w ^ (n + 1)) = 0 := by
        have hk' : w ^ (n + 1) = 1 := by
          have h1 : w ^ ((n + 1 : ℕ) : ℤ) = 1 := by rw [← hn]; exact hk
          exact_mod_cast h1
        simp [FreeGroup.norm, hk']
      rw [norm_pow_eq_reduceCyclically] at hnorm
      have : 0 < (n + 1) * (FreeGroup.reduceCyclically w.toWord).length :=
        Nat.mul_pos (Nat.succ_pos n) (Nat.pos_of_ne_zero hw)
      omega

private def orientableTwoZeroToPermThree : Orientable 2 0 →* Equiv.Perm (Fin 3) :=
  Orientable.lift ![Equiv.swap 0 1, Equiv.swap 1 2] ![Equiv.swap 1 2, Equiv.swap 0 1]
    Fin.elim0 (by
      rw [orientableWord_def, List.ofFn_zero, List.prod_nil, mul_one,
        List.ofFn_succ, List.ofFn_succ, List.ofFn_zero]
      simp only [List.prod_cons, List.prod_nil, mul_one, Fin.succ_zero_eq_one,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      decide)

private def twoZeroToFreeGroupTwo : Orientable 2 0 →* FreeGroup (Fin 2) :=
  Orientable.lift ![FreeGroup.of 0, FreeGroup.of 1] ![FreeGroup.of 1, FreeGroup.of 0]
    Fin.elim0 (by
      rw [orientableWord_def, List.ofFn_zero, List.prod_nil, mul_one,
        List.ofFn_succ, List.ofFn_succ, List.ofFn_zero]
      simp only [List.prod_cons, List.prod_nil, mul_one, Fin.succ_zero_eq_one,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      group)

private lemma toWord_freeGroupTwo_comm01 :
    ((FreeGroup.of (0 : Fin 2))⁻¹ * (FreeGroup.of 1)⁻¹ *
      FreeGroup.of 0 * FreeGroup.of 1).toWord =
      [(0, false), (1, false), (0, true), (1, true)] := by
  simp only [FreeGroup.toWord_mul, FreeGroup.toWord_inv, FreeGroup.toWord_of]
  decide

private lemma toWord_freeGroupTwo_comm01_alt :
    (FreeGroup.of (0 : Fin 2) * FreeGroup.of 1 *
      (FreeGroup.of 0)⁻¹ * (FreeGroup.of 1)⁻¹).toWord =
      [(0, true), (1, true), (0, false), (1, false)] := by
  simp only [FreeGroup.toWord_mul, FreeGroup.toWord_inv, FreeGroup.toWord_of]
  decide

private lemma isPrimitiveIn_sep_twoZero :
    IsPrimitiveIn ((Orientable.a 2 0 0)⁻¹ * (Orientable.b 2 0 0)⁻¹ *
      Orientable.a 2 0 0 * Orientable.b 2 0 0) := by
  let x₀ : Orientable 2 0 := (Orientable.a 2 0 0)⁻¹ * (Orientable.b 2 0 0)⁻¹ *
    Orientable.a 2 0 0 * Orientable.b 2 0 0
  let w₀ : FreeGroup (Fin 2) := (FreeGroup.of 0)⁻¹ * (FreeGroup.of 1)⁻¹ *
    FreeGroup.of 0 * FreeGroup.of 1
  have hqx₀ : twoZeroToFreeGroupTwo x₀ = w₀ := by
    simp [x₀, w₀, twoZeroToFreeGroupTwo]
  have hw0_word : w₀.toWord = [(0, false), (1, false), (0, true), (1, true)] :=
    toWord_freeGroupTwo_comm01
  have hw0_ne : w₀ ≠ 1 := by
    intro h1
    have hlen : w₀.toWord.length = 0 := by simp [h1]
    rw [hw0_word] at hlen
    simp at hlen
  refine ⟨fun hx1 ↦ hw0_ne (hqx₀ ▸ (by simpa [x₀] using congrArg twoZeroToFreeGroupTwo hx1)),
    fun δ k hk hpow ↦ ?_⟩
  rcases k with _ | _ | m
  · omega
  · omega
  · let u := twoZeroToFreeGroupTwo δ
    have hpow' : x₀ = δ ^ (m + 2) := hpow
    have hu_pow : w₀ = u ^ (m + 2) := by
      simpa [hqx₀, u] using congrArg twoZeroToFreeGroupTwo hpow'
    have hlen := congrArg (fun z : FreeGroup (Fin 2) ↦ FreeGroup.norm z) hu_pow
    change FreeGroup.norm w₀ = FreeGroup.norm (u ^ ((m + 1) + 1)) at hlen
    rw [FreeGroup.norm, hw0_word, norm_pow_eq_reduceCyclically] at hlen
    simp only [List.length_cons, List.length_nil] at hlen
    set c := (FreeGroup.reduceCyclically.conjugator u.toWord).length
    set L := (FreeGroup.reduceCyclically u.toWord).length
    have hL_lt : L ≤ 2 := by nlinarith
    rcases (show L = 0 ∨ L = 1 ∨ L = 2 by omega) with hL0 | hL1 | hL2
    · have hrc : FreeGroup.reduceCyclically u.toWord = [] := List.length_eq_zero_iff.mp hL0
      have hc := FreeGroup.reduceCyclically.conj_conjugator_reduceCyclically u.toWord
      rw [hrc, List.append_nil] at hc
      have hu1 : u = 1 := by
        rw [← FreeGroup.mk_toWord (x := u), ← hc, ← FreeGroup.mul_mk, ← FreeGroup.inv_mk,
          mul_inv_cancel]
      rw [hu1, one_pow] at hu_pow
      exact hw0_ne hu_pow
    · obtain ⟨p, hp⟩ := List.length_eq_one_iff.mp hL1
      have hc := FreeGroup.reduceCyclically.conj_conjugator_reduceCyclically u.toWord
      rw [hp] at hc
      let conj := FreeGroup.reduceCyclically.conjugator u.toWord
      have hu_conj : u = FreeGroup.mk conj * FreeGroup.mk [p] * (FreeGroup.mk conj)⁻¹ := by
        rw [← FreeGroup.mk_toWord (x := u), ← hc, ← FreeGroup.mul_mk, ← FreeGroup.mul_mk,
          ← FreeGroup.inv_mk]
      have hab_w0 : abelianizeFreeGroupTwo w₀ = 1 := by simp [w₀, abelianizeFreeGroupTwo]
      have hab_upow : abelianizeFreeGroupTwo u ^ (m + 2) = 1 := by
        simpa [hab_w0] using (congrArg abelianizeFreeGroupTwo hu_pow).symm
      have hab_u : abelianizeFreeGroupTwo u = 1 := by
        have hadd : (m + 2 : ℤ) • (abelianizeFreeGroupTwo u).toAdd = 0 := by
          have := congrArg Multiplicative.toAdd hab_upow
          simpa [toAdd_pow] using this
        have hpos2 : (m : ℤ) + 2 ≠ 0 := by positivity
        have hzero : (abelianizeFreeGroupTwo u).toAdd = 0 := by
          ext <;> [have := congrArg Prod.fst hadd; have := congrArg Prod.snd hadd] <;>
            simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Prod.fst_zero,
              Prod.snd_zero] at this <;>
            exact (mul_eq_zero.mp this).resolve_left hpos2
        exact Multiplicative.toAdd.injective (by simpa using hzero)
      have hab_p : abelianizeFreeGroupTwo (FreeGroup.mk [p]) = 1 := by
        have hconj_ab := congrArg abelianizeFreeGroupTwo hu_conj
        rw [hab_u, map_mul, map_mul, map_inv, mul_comm (abelianizeFreeGroupTwo (FreeGroup.mk conj)),
          mul_assoc, mul_inv_cancel, mul_one] at hconj_ab
        exact hconj_ab.symm
      rcases p with ⟨i, b⟩
      fin_cases i <;> cases b
      · change abelianizeFreeGroupTwo (FreeGroup.mk [((0 : Fin 2), false)]) = 1 at hab_p
        have hval : abelianizeFreeGroupTwo (FreeGroup.mk [((0 : Fin 2), false)]) =
            Multiplicative.ofAdd (-1, 0) := by
          change abelianizeFreeGroupTwo (FreeGroup.of 0)⁻¹ = _
          simp [abelianizeFreeGroupTwo]; rfl
        rw [hval] at hab_p; revert hab_p; decide
      · change abelianizeFreeGroupTwo (FreeGroup.mk [((0 : Fin 2), true)]) = 1 at hab_p
        have hval : abelianizeFreeGroupTwo (FreeGroup.mk [((0 : Fin 2), true)]) =
            Multiplicative.ofAdd (1, 0) := by
          change abelianizeFreeGroupTwo (FreeGroup.of 0) = _
          simp [abelianizeFreeGroupTwo]
        rw [hval] at hab_p; revert hab_p; decide
      · change abelianizeFreeGroupTwo (FreeGroup.mk [((1 : Fin 2), false)]) = 1 at hab_p
        have hval : abelianizeFreeGroupTwo (FreeGroup.mk [((1 : Fin 2), false)]) =
            Multiplicative.ofAdd (0, -1) := by
          change abelianizeFreeGroupTwo (FreeGroup.of 1)⁻¹ = _
          simp [abelianizeFreeGroupTwo]; rfl
        rw [hval] at hab_p; revert hab_p; decide
      · change abelianizeFreeGroupTwo (FreeGroup.mk [((1 : Fin 2), true)]) = 1 at hab_p
        have hval : abelianizeFreeGroupTwo (FreeGroup.mk [((1 : Fin 2), true)]) =
            Multiplicative.ofAdd (0, 1) := by
          change abelianizeFreeGroupTwo (FreeGroup.of 1) = _
          simp [abelianizeFreeGroupTwo]
        rw [hval] at hab_p; revert hab_p; decide
    · have hc0 : c = 0 := by nlinarith
      have hm0 : m = 0 := by nlinarith
      subst hm0
      have hc := FreeGroup.reduceCyclically.conj_conjugator_reduceCyclically u.toWord
      have hulen : u.toWord.length = 2 := by
        have hlen' := congrArg List.length hc
        simp only [List.length_append, FreeGroup.invRev_length] at hlen'
        change c + L + c = u.toWord.length at hlen'
        omega
      obtain ⟨p₁, p₂, hp12⟩ := List.length_eq_two.mp hulen
      have hu_mk : u = FreeGroup.mk [p₁, p₂] := by rw [← FreeGroup.mk_toWord (x := u), hp12]
      have hw0_eq : FreeGroup.mk [(0, false), (1, false), (0, true), (1, true)] =
          FreeGroup.mk ([p₁, p₂] ++ [p₁, p₂]) := by
        calc
          FreeGroup.mk [(0, false), (1, false), (0, true), (1, true)] =
              FreeGroup.mk w₀.toWord := by rw [hw0_word]
          _ = w₀ := FreeGroup.mk_toWord
          _ = u * u := by simpa [sq] using hu_pow
          _ = FreeGroup.mk [p₁, p₂] * FreeGroup.mk [p₁, p₂] := by rw [hu_mk]
          _ = FreeGroup.mk ([p₁, p₂] ++ [p₁, p₂]) := FreeGroup.mul_mk
      have hword := congrArg FreeGroup.toWord hw0_eq
      rw [FreeGroup.toWord_mk, FreeGroup.toWord_mk] at hword
      rcases p₁ with ⟨i₁, b₁⟩
      rcases p₂ with ⟨i₂, b₂⟩
      fin_cases i₁ <;> fin_cases i₂ <;> cases b₁ <;> cases b₂ <;> revert hword <;> decide

/-- Existence of a nontrivial separating pushout Dehn twist on `Orientable 2 0`. -/
theorem exists_separatingDehnTwistAut_two_zero :
    ∃ (η : EssentialCurve 2 0) (ψ : pureBorderedAutSubgroup 2 0),
      IsSeparatingDehnTwistAut η ψ.1 ∧
      (QuotientGroup.mk ψ : BorderedMappingClassGroup 2 0) ≠ 1 := by
  let a₀ := Orientable.a 2 0 0
  let b₀ := Orientable.b 2 0 0
  let a₁ := Orientable.a 2 0 1
  let b₁ := Orientable.b 2 0 1
  let x₀ : Orientable 2 0 := a₀⁻¹ * b₀⁻¹ * a₀ * b₀
  have hx₀_ess : IsEssentialElement x₀ :=
    ⟨isPrimitiveIn_sep_twoZero.1, fun ⟨i, _⟩ ↦ i.elim0⟩
  let x : {z : Orientable 2 0 // IsEssentialElement z} := ⟨x₀, hx₀_ess⟩
  have hrel20 : x₀ * (a₁⁻¹ * b₁⁻¹ * a₁ * b₁) = 1 := by
    have hrel := Orientable.orientableWord_a_b_peripheral 2 0
    rw [orientableWord_def, List.ofFn_zero, List.prod_nil, mul_one,
      List.ofFn_succ, List.ofFn_succ, List.ofFn_zero] at hrel
    simpa [x₀, a₀, b₀, a₁, b₁, mul_assoc] using hrel
  have hx₀_alt : b₁⁻¹ * a₁⁻¹ * b₁ * a₁ = x₀ := by
    have hinv := congrArg Inv.inv (eq_inv_of_mul_eq_one_right hrel20)
    simpa [mul_inv_rev, mul_assoc] using hinv
  let w₀ : FreeGroup (Fin 2) :=
    (FreeGroup.of 0)⁻¹ * (FreeGroup.of 1)⁻¹ * FreeGroup.of 0 * FreeGroup.of 1
  let w₁ : FreeGroup (Fin 2) :=
    FreeGroup.of 0 * FreeGroup.of 1 * (FreeGroup.of 0)⁻¹ * (FreeGroup.of 1)⁻¹
  let i₁ : Multiplicative ℤ →* FreeGroup (Fin 2) :=
    { toFun := fun k ↦ w₀ ^ k.toAdd
      map_one' := by simp
      map_mul' := fun k₁ k₂ ↦ by simp [zpow_add] }
  let i₂ : Multiplicative ℤ →* FreeGroup (Fin 2) :=
    { toFun := fun k ↦ w₁ ^ k.toAdd
      map_one' := by simp
      map_mul' := fun k₁ k₂ ↦ by simp [zpow_add] }
  let j₁ : FreeGroup (Fin 2) →* Orientable 2 0 := FreeGroup.lift ![a₀, b₀]
  let j₂ : FreeGroup (Fin 2) →* Orientable 2 0 := FreeGroup.lift ![b₁⁻¹, a₁⁻¹]
  have hj1_w0 : j₁ w₀ = x₀ := by
    simp [j₁, w₀, x₀]
  have hj2_w1 : j₂ w₁ = x₀ := by
    simp [j₂, w₁, ← hx₀_alt, mul_assoc]
  have hcomm : i₁.IsCommutingSquare i₂ j₁ j₂ := by
    refine MonoidHom.ext fun k ↦ ?_
    change j₁ (w₀ ^ k.toAdd) = j₂ (w₁ ^ k.toAdd)
    rw [map_zpow, map_zpow, hj1_w0, hj2_w1]
  have hsq : Group.IsPushoutSquare.{0} i₁ i₂ j₁ j₂ := by
    rw [Group.isPushoutSquare_iff]
    refine ⟨hcomm, fun {K} _ f₁ f₂ hf ↦ ?_⟩
    have hf_w : f₁ w₀ = f₂ w₁ := by
      simpa [i₁, i₂] using DFunLike.congr_fun hf (Multiplicative.ofAdd 1)
    have hrel_K : orientableWord ![f₁ (FreeGroup.of 0), (f₂ (FreeGroup.of 1))⁻¹]
        ![f₁ (FreeGroup.of 1), (f₂ (FreeGroup.of 0))⁻¹] Fin.elim0 = 1 := by
      rw [orientableWord_def, List.ofFn_zero, List.prod_nil, mul_one,
        List.ofFn_succ, List.ofFn_succ, List.ofFn_zero]
      simp only [List.prod_cons, List.prod_nil, mul_one, Fin.succ_zero_eq_one,
        Matrix.cons_val_zero, Matrix.cons_val_one, inv_inv]
      calc
        ((f₁ (FreeGroup.of 0))⁻¹ * (f₁ (FreeGroup.of 1))⁻¹ *
            f₁ (FreeGroup.of 0) * f₁ (FreeGroup.of 1)) *
            (f₂ (FreeGroup.of 1) * f₂ (FreeGroup.of 0) *
              (f₂ (FreeGroup.of 1))⁻¹ * (f₂ (FreeGroup.of 0))⁻¹) =
            f₁ w₀ * (f₂ w₁)⁻¹ := by
          simp only [w₀, w₁, map_mul, map_inv, mul_inv_rev, inv_inv, mul_assoc]
        _ = 1 := by rw [hf_w, mul_inv_cancel]
    let Φ : Orientable 2 0 →* K :=
      Orientable.lift ![f₁ (FreeGroup.of 0), (f₂ (FreeGroup.of 1))⁻¹]
        ![f₁ (FreeGroup.of 1), (f₂ (FreeGroup.of 0))⁻¹] Fin.elim0 hrel_K
    refine ⟨Φ, ⟨FreeGroup.ext_hom (Φ.comp j₁) f₁ fun r ↦ ?_,
        FreeGroup.ext_hom (Φ.comp j₂) f₂ fun r ↦ ?_⟩, fun Φ' ⟨hΦ₁, hΦ₂⟩ ↦ ?_⟩
    · fin_cases r <;> simp [Φ, j₁, a₀, b₀]
    · fin_cases r <;> simp [Φ, j₂, a₁, b₁]
    · refine Orientable.hom_ext (fun r ↦ ?_) (fun r ↦ ?_) (fun r ↦ r.elim0)
      · fin_cases r
        · have h := DFunLike.congr_fun hΦ₁ (FreeGroup.of 0)
          simpa [Φ, j₁, a₀] using h
        · have h := congrArg Inv.inv (DFunLike.congr_fun hΦ₂ (FreeGroup.of 1))
          simpa [Φ, j₂, a₁] using h
      · fin_cases r
        · have h := DFunLike.congr_fun hΦ₁ (FreeGroup.of 1)
          simpa [Φ, j₁, b₀] using h
        · have h := congrArg Inv.inv (DFunLike.congr_fun hΦ₂ (FreeGroup.of 0))
          simpa [Φ, j₂, b₁] using h
  have hi₁ : Function.Injective i₁ := by
    intro k₁ k₂ h
    change w₀ ^ k₁.toAdd = w₀ ^ k₂.toAdd at h
    have hw0_cyc : (FreeGroup.reduceCyclically w₀.toWord).length ≠ 0 := by
      have hcyc : FreeGroup.IsCyclicallyReduced
          ([(0, false), (1, false), (0, true), (1, true)] : List (Fin 2 × Bool)) :=
        ⟨List.IsChain.cons_cons (by decide) (List.IsChain.cons_cons (by decide)
          (List.IsChain.cons_cons (by decide) (List.IsChain.singleton _))), by simp⟩
      rw [toWord_freeGroupTwo_comm01, reduceCyclically_eq_self hcyc]
      simp
    have hk : k₁.toAdd - k₂.toAdd = 0 := zpow_eq_one_of_reduceCyclically_ne_zero hw0_cyc (by
      rw [zpow_sub, h, mul_inv_cancel])
    exact Multiplicative.toAdd.injective (sub_eq_zero.mp hk)
  have hi₂ : Function.Injective i₂ := by
    intro k₁ k₂ h
    change w₁ ^ k₁.toAdd = w₁ ^ k₂.toAdd at h
    have hw1_cyc : (FreeGroup.reduceCyclically w₁.toWord).length ≠ 0 := by
      have hcyc : FreeGroup.IsCyclicallyReduced
          ([(0, true), (1, true), (0, false), (1, false)] : List (Fin 2 × Bool)) :=
        ⟨List.IsChain.cons_cons (by decide) (List.IsChain.cons_cons (by decide)
          (List.IsChain.cons_cons (by decide) (List.IsChain.singleton _))), by simp⟩
      rw [toWord_freeGroupTwo_comm01_alt, reduceCyclically_eq_self hcyc]
      simp
    have hk : k₁.toAdd - k₂.toAdd = 0 := zpow_eq_one_of_reduceCyclically_ne_zero hw1_cyc (by
      rw [zpow_sub, h, mul_inv_cancel])
    exact Multiplicative.toAdd.injective (sub_eq_zero.mp hk)
  have hrange₁ : Set.range i₁ ≠ Set.univ := by
    intro huniv
    have hmem : FreeGroup.of (0 : Fin 2) ∈ Set.range i₁ := huniv.symm ▸ Set.mem_univ _
    obtain ⟨k, hk⟩ := hmem
    have hab := congrArg abelianizeFreeGroupTwo hk
    have hab_w0 : abelianizeFreeGroupTwo w₀ = 1 := by simp [w₀, abelianizeFreeGroupTwo]
    have hab_i : abelianizeFreeGroupTwo (i₁ k) = 1 := by
      change abelianizeFreeGroupTwo (w₀ ^ k.toAdd) = 1
      rw [map_zpow, hab_w0, one_zpow]
    rw [hab_i] at hab
    have hab0 : abelianizeFreeGroupTwo (FreeGroup.of 0) = Multiplicative.ofAdd (1, 0) := by
      simp [abelianizeFreeGroupTwo]
    rw [hab0] at hab
    revert hab; decide
  have hrange₂ : Set.range i₂ ≠ Set.univ := by
    intro huniv
    have hmem : FreeGroup.of (0 : Fin 2) ∈ Set.range i₂ := huniv.symm ▸ Set.mem_univ _
    obtain ⟨k, hk⟩ := hmem
    have hab := congrArg abelianizeFreeGroupTwo hk
    have hab_w1 : abelianizeFreeGroupTwo w₁ = 1 := by simp [w₁, abelianizeFreeGroupTwo]
    have hab_i : abelianizeFreeGroupTwo (i₂ k) = 1 := by
      change abelianizeFreeGroupTwo (w₁ ^ k.toAdd) = 1
      rw [map_zpow, hab_w1, one_zpow]
    rw [hab_i] at hab
    have hab0 : abelianizeFreeGroupTwo (FreeGroup.of 0) = Multiplicative.ofAdd (1, 0) := by
      simp [abelianizeFreeGroupTwo]
    rw [hab0] at hab
    revert hab; decide
  let z : Subgroup.centralizer (Set.range i₂) :=
    ⟨i₂ (Multiplicative.ofAdd 1),
      Subgroup.mem_centralizer_iff.mpr fun _ ⟨u, hu⟩ ↦
        hu ▸ (by rw [← map_mul, ← map_mul, mul_comm])⟩
  let ψ : pureBorderedAutSubgroup 2 0 :=
    ⟨hsq.dehnTwist z, mem_pureBorderedAutSubgroup_iff.mpr ⟨true, fun i ↦ i.elim0⟩⟩
  refine ⟨Quotient.mk (unorientedConjSetoid 2 0) x, ψ,
    ⟨isPrimitiveIn_sep_twoZero.2, x, FreeGroup (Fin 2), FreeGroup (Fin 2), inferInstance,
      inferInstance, i₁, i₂, j₁, j₂, hsq, 1, rfl, Or.inl rfl, hi₁, hi₂, hrange₁, hrange₂,
      by simp [i₂, hj2_w1, x], rfl⟩, fun h1 ↦ ?_⟩
  obtain ⟨w, hw⟩ := (QuotientGroup.eq_one_iff ψ).mp h1
  have hja0 : j₁ (FreeGroup.of 0) = a₀ := by simp [j₁]
  have hjb0 : j₁ (FreeGroup.of 1) = b₀ := by simp [j₁]
  have hja1 : j₂ (FreeGroup.of 1) = a₁⁻¹ := by simp [j₂]
  have hρw0 : orientableTwoZeroToPermThree (w * a₀ * w⁻¹) =
      orientableTwoZeroToPermThree a₀ := by
    have h := congrArg (fun f : MulAut (Orientable 2 0) ↦
      orientableTwoZeroToPermThree (f a₀)) hw
    have hleft : ψ.1 a₀ = a₀ := by
      change hsq.dehnTwist z a₀ = a₀
      rw [← hja0, hsq.dehnTwist_apply_left]
    simpa [MulAut.conj_apply, hleft] using h
  have hρw1 : orientableTwoZeroToPermThree (w * b₀ * w⁻¹) =
      orientableTwoZeroToPermThree b₀ := by
    have h := congrArg (fun f : MulAut (Orientable 2 0) ↦
      orientableTwoZeroToPermThree (f b₀)) hw
    have hleft : ψ.1 b₀ = b₀ := by
      change hsq.dehnTwist z b₀ = b₀
      rw [← hjb0, hsq.dehnTwist_apply_left]
    simpa [MulAut.conj_apply, hleft] using h
  have hρw_id : orientableTwoZeroToPermThree w = 1 := by
    have ha' : orientableTwoZeroToPermThree w * Equiv.swap 0 1 *
        (orientableTwoZeroToPermThree w)⁻¹ = Equiv.swap 0 1 := by
      simpa [a₀, orientableTwoZeroToPermThree] using hρw0
    have hb' : orientableTwoZeroToPermThree w * Equiv.swap 1 2 *
        (orientableTwoZeroToPermThree w)⁻¹ = Equiv.swap 1 2 := by
      simpa [b₀, orientableTwoZeroToPermThree] using hρw1
    generalize orientableTwoZeroToPermThree w = p at ha' hb'
    revert p ha' hb'; decide
  have hρa1 : orientableTwoZeroToPermThree (w * a₁⁻¹ * w⁻¹) =
      orientableTwoZeroToPermThree (x₀ * a₁⁻¹ * x₀⁻¹) := by
    have h := congrArg (fun f : MulAut (Orientable 2 0) ↦
      orientableTwoZeroToPermThree (f a₁⁻¹)) hw
    have hright : ψ.1 a₁⁻¹ = x₀ * a₁⁻¹ * x₀⁻¹ := by
      change hsq.dehnTwist z a₁⁻¹ = x₀ * a₁⁻¹ * x₀⁻¹
      rw [← hja1, hsq.dehnTwist_apply_right]
      have hjz : j₂ (z : FreeGroup (Fin 2)) = x₀ := by
        change j₂ (i₂ (Multiplicative.ofAdd 1)) = x₀
        simp [i₂, hj2_w1]
      rw [hjz, hja1]
    simpa [MulAut.conj_apply, hright] using h
  simp only [map_mul, map_inv, hρw_id, one_mul, inv_one, mul_one] at hρa1
  simp only [x₀, a₀, b₀, a₁, map_inv, map_mul, orientableTwoZeroToPermThree,
    Orientable.lift_a, Orientable.lift_b, Matrix.cons_val_zero,
    Matrix.cons_val_one] at hρa1
  revert hρa1; decide

end PaperLib.WeilPetersson
