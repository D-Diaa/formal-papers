module

public import PaperLib.Geometry.Hyperbolic.WeilPetersson.Defs

import PaperLib.Geometry.Hyperbolic.WeilPetersson.BorderedRigidity
import Mathlib.Analysis.Complex.UpperHalfPlane.Metric
import Mathlib.GroupTheory.FreeGroup.CyclicallyReduced
import Mathlib.NumberTheory.Modular
import Mathlib.Topology.Algebra.ConstMulAction
import TauCeti.Analysis.Complex.Fuchsian.LevelOne.Basic
import TauCeti.Analysis.Complex.Fuchsian.LevelOne.TriangleGroup
import TauCeti.Analysis.Complex.Fuchsian.ProperAction
import TauCeti.Analysis.Complex.UpperHalfPlane.Displacement
import TauCeti.Analysis.Complex.UpperHalfPlane.PSL.Translation
import TauCeti.GroupTheory.FreeGroup.Reduce
import TauCeti.GroupTheory.TriangleGroup.Basic
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.ModularGroup
import TauCeti.LinearAlgebra.Matrix.Trace.FinTwo
import TauCeti.MeasureTheory.Group.FundamentalDomain
import TauCeti.NumberTheory.Modular.Relations
import TauCeti.Topology.Algebra.Matrix.ProjectiveSpecialLinearGroup

/-!
# The Punctured Modular Torus in `MarkedBorderedSurface 1 1 ![0]`

Constructs `PaperLib.WeilPetersson.puncturedModularTorus : MarkedBorderedSurface 1 1 ![0]` under
standard Lean axioms as `ℍ / Γ'`, where `Γ' ≤ PSL(2, ℝ)` is the image of `±[SL(2, ℤ), SL(2, ℤ)]`
cut out by `PSL(2, ℤ) →* ZMod 6` (`S ↦ 3`, `T ↦ 5`).

## Main definitions

* `PaperLib.WeilPetersson.puncturedModularTorus`: marked cusped `(1, 1)` modular torus.

## Main results

* `PaperLib.WeilPetersson.puncturedModularTorus_a`,
  `PaperLib.WeilPetersson.puncturedModularTorus_b`: explicit handle markings `M₀`, `N₀`.

## References

* H. Farkas and I. Kra, *Theta Constants, Riemann Surfaces and the Modular Group*, AMS GSM 37,
  2001, Ch. III, ISBN 0-8218-1392-7.
-/
public section
noncomputable section
open Filter Function MeasureTheory Metric MulAction Set TopologicalSpace Topology
  UpperHalfPlane Matrix.ProjectiveSpecialLinearGroup Matrix.SpecialLinearGroup
  TauCeti.SurfaceGroup TauCeti.UpperHalfPlane WeilPetersson
open TauCeti (dirichletDomain)
open scoped ENNReal MatrixGroups Modular Pointwise
namespace PaperLib.WeilPetersson

private def orientableOneOneEquivFreeGroup : Orientable 1 1 ≃* FreeGroup (Fin 2) where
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

private def abelianizeOneOnePMT : Orientable 1 1 →* Multiplicative (ℤ × ℤ) :=
  Orientable.lift ![Multiplicative.ofAdd (1, 0)] ![Multiplicative.ofAdd (0, 1)]
    ![1] (by
      rw [orientableWord_def, List.ofFn_succ, List.ofFn_zero, List.ofFn_succ, List.ofFn_zero]
      simp)

private lemma isEssentialElement_a0_pmt : IsEssentialElement (Orientable.a 1 1 0) := by
  refine ⟨fun h1 ↦ ?_, fun ⟨i, k, h, hh⟩ ↦ ?_⟩
  · have h2 := congrArg abelianizeOneOnePMT h1
    simp [abelianizeOneOnePMT] at h2
  · have h2 := congrArg abelianizeOneOnePMT hh
    simp only [abelianizeOneOnePMT, Orientable.lift_a, Matrix.cons_val_fin_one, map_mul,
      map_zpow, map_inv, Orientable.lift_peripheral, Fin.isValue, one_zpow, mul_one,
      mul_inv_cancel] at h2
    exact absurd h2 (by decide)

private lemma norm_pow_eq_reduceCyclically_pmt {α : Type*} [DecidableEq α]
    (x : FreeGroup α) (n : ℕ) :
    FreeGroup.norm (x ^ (n + 1)) =
      2 * (FreeGroup.reduceCyclically.conjugator x.toWord).length +
        (n + 1) * (FreeGroup.reduceCyclically x.toWord).length := by
  rw [FreeGroup.norm, FreeGroup.toWord_pow,
    FreeGroup.reduceCyclically.reduce_flatten_replicate_succ FreeGroup.isReduced_toWord n]
  simp only [List.length_append, List.length_flatten, List.map_replicate, List.sum_replicate,
    smul_eq_mul, FreeGroup.invRev_length]
  ring

private def mod6Character : PSL(2, ℤ) →* Multiplicative (ZMod 6) :=
  (TauCeti.TriangleGroup.lift
    (Multiplicative.ofAdd (4 : ZMod 6))
    (Multiplicative.ofAdd (3 : ZMod 6))
    (Multiplicative.ofAdd (5 : ZMod 6))
    (by change Multiplicative.ofAdd (3 • (4 : ZMod 6)) = 1; decide)
    (by change Multiplicative.ofAdd (2 • (3 : ZMod 6)) = 1; decide)
    (by simp)
    (by change Multiplicative.ofAdd ((5 + 3 + 4 : ZMod 6)) = 1; decide)).comp
    TauCeti.ModularGroup.modularEquiv.symm.toMonoidHom

private lemma mod6Character_S :
    mod6Character (_root_.ModularGroup.S : PSL(2, ℤ)) = Multiplicative.ofAdd (3 : ZMod 6) := by
  rw [← TauCeti.ModularGroup.modularEquiv_y]
  change TauCeti.TriangleGroup.lift _ _ _ _ _ _ _
    (TauCeti.ModularGroup.modularEquiv.symm
      (TauCeti.ModularGroup.modularEquiv (TauCeti.TriangleGroup.y 3 2 0))) = _
  rw [MulEquiv.symm_apply_apply, TauCeti.TriangleGroup.lift_y]

private lemma mod6Character_T :
    mod6Character (_root_.ModularGroup.T : PSL(2, ℤ)) = Multiplicative.ofAdd (5 : ZMod 6) := by
  rw [← TauCeti.ModularGroup.modularEquiv_z]
  change TauCeti.TriangleGroup.lift _ _ _ _ _ _ _
    (TauCeti.ModularGroup.modularEquiv.symm
      (TauCeti.ModularGroup.modularEquiv (TauCeti.TriangleGroup.z 3 2 0))) = _
  rw [MulEquiv.symm_apply_apply, TauCeti.TriangleGroup.lift_z]

private def modularCommSubgroupSL : Subgroup SL(2, ℤ) :=
  (mod6Character.comp (QuotientGroup.mk' (Subgroup.center SL(2, ℤ)))).ker

private lemma mem_modularCommSubgroupSL_iff {g : SL(2, ℤ)} :
    g ∈ modularCommSubgroupSL ↔ mod6Character (g : PSL(2, ℤ)) = 1 :=
  Iff.rfl

private lemma modularCommSubgroupSL_normal : modularCommSubgroupSL.Normal :=
  MonoidHom.normal_ker _

private lemma modularCommSubgroupSL_index : modularCommSubgroupSL.index = 6 := by
  let f := mod6Character.comp (QuotientGroup.mk' (Subgroup.center SL(2, ℤ)))
  have hsurj : Function.Surjective f := fun y ↦ by
    let k : ℕ := (Multiplicative.toAdd y).val
    refine ⟨(_root_.ModularGroup.T : SL(2, ℤ))⁻¹ ^ k, ?_⟩
    simp only [f, MonoidHom.comp_apply, QuotientGroup.mk'_apply, map_pow, map_inv,
      mod6Character_T]
    have hk : (Multiplicative.ofAdd (5 : ZMod 6))⁻¹ ^ k =
        Multiplicative.ofAdd ((k : ZMod 6) * (-(5 : ZMod 6))) := by
      change (Multiplicative.ofAdd (-(5 : ZMod 6))) ^ k = _
      rw [← ofAdd_nsmul, nsmul_eq_mul]
    rw [hk, show -(5 : ZMod 6) = (1 : ZMod 6) by decide, mul_one,
      ZMod.natCast_zmod_val (Multiplicative.toAdd y)]
    rfl
  have e := QuotientGroup.quotientKerEquivOfSurjective f hsurj
  change Nat.card (SL(2, ℤ) ⧸ f.ker) = 6
  rw [Nat.card_congr e.toEquiv,
    Nat.card_congr (Multiplicative.toAdd : Multiplicative (ZMod 6) ≃ ZMod 6), Nat.card_zmod]

private def modularCommSubgroupPSL : Subgroup PSL(2, ℝ) :=
  modularCommSubgroupSL.map sl2zToPSL2R

private lemma exists_left_shift_mem_modularCommSubgroupSL (U : SL(2, ℤ)) :
    ∃ r : ℕ, r < 6 ∧ _root_.ModularGroup.T ^ r * U ∈ modularCommSubgroupSL := by
  let a : ZMod 6 := Multiplicative.toAdd (mod6Character (U : PSL(2, ℤ)))
  refine ⟨a.val, ZMod.val_lt a, ?_⟩
  rw [mem_modularCommSubgroupSL_iff, QuotientGroup.mk_mul, map_mul, QuotientGroup.mk_pow,
    map_pow, mod6Character_T]
  change (Multiplicative.ofAdd (5 : ZMod 6)) ^ a.val * Multiplicative.ofAdd a = 1
  rw [← ofAdd_nsmul, nsmul_eq_mul, ZMod.natCast_zmod_val, ← ofAdd_add]
  have h6 : (5 : ZMod 6) + 1 = 0 := by decide
  have h0 : a * 5 + a = 0 := by
    calc
      a * 5 + a = a * (5 + 1) := by ring
      _ = a * 0 := by rw [h6]
      _ = 0 := mul_zero a
  rw [h0]; rfl

private lemma exists_right_shift_mem_modularCommSubgroupSL (U : SL(2, ℤ)) :
    ∃ r : ℕ, r < 6 ∧ U * _root_.ModularGroup.T ^ r ∈ modularCommSubgroupSL := by
  obtain ⟨r, hr, hmem⟩ := exists_left_shift_mem_modularCommSubgroupSL U
  refine ⟨r, hr, ?_⟩
  have hconj := modularCommSubgroupSL_normal.conj_mem _ hmem U
  simpa [mul_assoc] using hconj

private lemma isCancelSMul_modularCommSubgroupPSL : IsCancelSMul modularCommSubgroupPSL ℍ := by
  have : DiscreteTopology modularCommSubgroupPSL :=
    Subgroup.discreteTopology_map_sl2zToPSL2R modularCommSubgroupSL
  have : ProperlyDiscontinuousSMul modularCommSubgroupPSL ℍ := inferInstance
  refine ⟨fun {g₁ g₂} {z} hgz ↦ ?_⟩
  have hstab : (g₁⁻¹ * g₂) • z = z := by
    rw [mul_smul]
    exact inv_smul_eq_iff.mpr hgz.symm
  suffices hcard : Nat.card (MulAction.stabilizer modularCommSubgroupPSL z) = 1 by
    have : Finite (MulAction.stabilizer modularCommSubgroupPSL z) := by
      have hset : {g : modularCommSubgroupPSL |
          (g • ({z} : Set ℍ) ∩ ({z} : Set ℍ)).Nonempty}.Finite :=
        properlyDiscontinuousSMul_iff.mp inferInstance isCompact_singleton isCompact_singleton
      refine Set.Finite.to_subtype (hset.subset fun g hg ↦ ?_)
      exact ⟨z, ⟨z, rfl, hg⟩, rfl⟩
    have : Subsingleton (MulAction.stabilizer modularCommSubgroupPSL z) :=
      (Nat.card_eq_one_iff_unique.mp hcard).1
    have hg1 : (⟨g₁⁻¹ * g₂, hstab⟩ : MulAction.stabilizer modularCommSubgroupPSL z) = 1 :=
      Subsingleton.elim _ _
    have hg2 : g₁⁻¹ * g₂ = 1 := congrArg Subtype.val hg1
    exact inv_mul_eq_one.mp hg2
  by_contra hne
  rcases Subgroup.exists_smul_eq_of_card_stabilizer_ne_one modularCommSubgroupSL hne with
      ⟨γ, hγz, h2⟩ | ⟨γ, hγz, h3⟩
  · have hmem : γ * _root_.ModularGroup.S * γ⁻¹ ∈ modularCommSubgroupSL := by
      have hc := Subgroup.card_stabilizer_map_smul_I (Γ := modularCommSubgroupSL) γ
      rw [hγz, h2] at hc
      by_contra hnot
      simp [hnot] at hc
    rw [mem_modularCommSubgroupSL_iff, QuotientGroup.mk_mul, QuotientGroup.mk_mul,
      QuotientGroup.mk_inv, map_mul, map_mul, map_inv, mod6Character_S] at hmem
    rw [mul_comm (mod6Character _), mul_inv_cancel_right] at hmem
    exact absurd hmem (by decide)
  · have hmem : γ * (_root_.ModularGroup.T⁻¹ * _root_.ModularGroup.S) * γ⁻¹ ∈
        modularCommSubgroupSL := by
      have hc := Subgroup.card_stabilizer_map_smul_ρ (Γ := modularCommSubgroupSL) γ
      rw [hγz, h3] at hc
      by_contra hnot
      simp [hnot] at hc
    rw [mem_modularCommSubgroupSL_iff, QuotientGroup.mk_mul, QuotientGroup.mk_mul,
      QuotientGroup.mk_mul, QuotientGroup.mk_inv, QuotientGroup.mk_inv, map_mul, map_mul,
      map_mul, map_inv, map_inv, mod6Character_S, mod6Character_T] at hmem
    rw [mul_comm (mod6Character _), mul_inv_cancel_right] at hmem
    exact absurd hmem (by decide)

private def modTorusGenA : SL(2, ℤ) := ⟨!![1, 1; 1, 2], by decide⟩

private def modTorusGenB : SL(2, ℤ) := ⟨!![1, -1; -1, 2], by decide⟩

private lemma modTorusGenA_mem : modTorusGenA ∈ modularCommSubgroupSL := by
  rw [mem_modularCommSubgroupSL_iff]
  have hmat : _root_.ModularGroup.S * _root_.ModularGroup.T⁻¹ * _root_.ModularGroup.S *
      _root_.ModularGroup.T = -modTorusGenA := Subtype.ext (by decide)
  have hpsl : (modTorusGenA : PSL(2, ℤ)) =
      (_root_.ModularGroup.S : PSL(2, ℤ)) * (_root_.ModularGroup.T : PSL(2, ℤ))⁻¹ *
        (_root_.ModularGroup.S : PSL(2, ℤ)) * (_root_.ModularGroup.T : PSL(2, ℤ)) := by
    rw [← Matrix.ProjectiveSpecialLinearGroup.mk_neg modTorusGenA, ← hmat]
    simp [QuotientGroup.mk_mul, QuotientGroup.mk_inv]
  rw [hpsl, map_mul, map_mul, map_mul, map_inv, mod6Character_S, mod6Character_T]
  decide

private lemma modTorusGenB_mem : modTorusGenB ∈ modularCommSubgroupSL := by
  rw [mem_modularCommSubgroupSL_iff]
  have hmat : _root_.ModularGroup.T * modTorusGenA * _root_.ModularGroup.T⁻¹ =
      modTorusGenB⁻¹ := Subtype.ext (by decide)
  have hpsl : (modTorusGenB : PSL(2, ℤ)) =
      (_root_.ModularGroup.T : PSL(2, ℤ)) * (modTorusGenA : PSL(2, ℤ))⁻¹ *
        (_root_.ModularGroup.T : PSL(2, ℤ))⁻¹ := by
    have := congrArg (fun g : SL(2, ℤ) ↦ (g⁻¹ : PSL(2, ℤ))) hmat
    simpa [QuotientGroup.mk_mul, QuotientGroup.mk_inv, mul_assoc] using this.symm
  have hA := mem_modularCommSubgroupSL_iff.mp modTorusGenA_mem
  rw [hpsl, map_mul, map_mul, map_inv, map_inv, hA]
  simp

private def cMPlus (v : ℤ × ℤ) : Prop := (0 < v.1 ∧ v.1 < v.2) ∨ (v.2 < v.1 ∧ v.1 < 0)

private def cMMinus (v : ℤ × ℤ) : Prop :=
  (0 < v.1 ∧ v.2 < 0 ∧ -v.2 < v.1) ∨ (v.1 < 0 ∧ 0 < v.2 ∧ v.2 < -v.1)

private def cNPlus (v : ℤ × ℤ) : Prop :=
  (v.1 < 0 ∧ 0 < v.2 ∧ -v.1 < v.2) ∨ (0 < v.1 ∧ v.2 < 0 ∧ v.1 < -v.2)

private def cNMinus (v : ℤ × ℤ) : Prop := (0 < v.2 ∧ v.2 < v.1) ∨ (v.1 < v.2 ∧ v.2 < 0)

private def coneOf : Fin 2 × Bool → ℤ × ℤ → Prop
  | (0, true) => cMPlus
  | (0, false) => cMMinus
  | (1, true) => cNPlus
  | (1, false) => cNMinus

private def evalPair (M : SL(2, ℤ)) (v : ℤ × ℤ) : ℤ × ℤ :=
  (M 0 0 * v.1 + M 0 1 * v.2, M 1 0 * v.1 + M 1 1 * v.2)

private lemma evalPair_mul (A B : SL(2, ℤ)) (v : ℤ × ℤ) :
    evalPair (A * B) v = evalPair A (evalPair B v) := by
  simp only [evalPair, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
  ext <;> ring

private def ppLetter (e : Fin 2 × Bool) : SL(2, ℤ) :=
  match e with
  | (0, true) => modTorusGenA
  | (0, false) => modTorusGenA⁻¹
  | (1, true) => modTorusGenB
  | (1, false) => modTorusGenB⁻¹

private lemma ppLetter_step {a b : Fin 2 × Bool} (hne : a ≠ (b.1, !b.2)) {v : ℤ × ℤ}
    (hv : coneOf b v) : coneOf a (evalPair (ppLetter a) v) := by
  have ha0t : evalPair modTorusGenA v = (v.1 + v.2, v.1 + 2 * v.2) := by
    simp [evalPair, modTorusGenA]
  have ha0f : evalPair modTorusGenA⁻¹ v = (2 * v.1 - v.2, -v.1 + v.2) := by
    have hinv : modTorusGenA⁻¹ = ⟨!![2, -1; -1, 1], by decide⟩ := inv_eq_of_mul_eq_one_right
      (Subtype.ext (by decide))
    simp [evalPair, hinv]; ring
  have ha1t : evalPair modTorusGenB v = (v.1 - v.2, -v.1 + 2 * v.2) := by
    simp [evalPair, modTorusGenB]; ring
  have ha1f : evalPair modTorusGenB⁻¹ v = (2 * v.1 + v.2, v.1 + v.2) := by
    have hinv : modTorusGenB⁻¹ = ⟨!![2, 1; 1, 1], by decide⟩ := inv_eq_of_mul_eq_one_right
      (Subtype.ext (by decide))
    simp [evalPair, hinv]
  rcases a with ⟨⟨ia, hia⟩, ba⟩
  rcases b with ⟨⟨ib, hib⟩, bb⟩
  rcases ia with _ | _ | ia <;> rcases ib with _ | _ | ib <;> try omega
  all_goals cases ba <;> cases bb
  all_goals try exact absurd rfl hne
  all_goals
    simp only [ppLetter, coneOf, cMPlus, cMMinus, cNPlus, cNMinus, ha0t, ha0f, ha1t,
      ha1f] at hv ⊢
    omega

private lemma ppWord_mem_coneOf :
    ∀ (L : List (Fin 2 × Bool)), FreeGroup.IsReduced L →
      ∀ (a : Fin 2 × Bool) (t : List (Fin 2 × Bool)),
        L = a :: t → ∃ v₀ : ℤ × ℤ, (v₀ = (1, 1) ∨ v₀ = (-1, 1)) ∧
          coneOf a (evalPair ((L.map ppLetter).prod) v₀)
  | [], _, _, _, h => by simp at h
  | [a], _, a', [], h => by
    have ha : a = a' := by simpa using h
    subst ha
    have ha0t : evalPair modTorusGenA (1, 1) = (2, 3) := by simp [evalPair, modTorusGenA]
    have ha0f : evalPair modTorusGenA⁻¹ (-1, 1) = (-3, 2) := by
      have hinv : modTorusGenA⁻¹ = ⟨!![2, -1; -1, 1], by decide⟩ := inv_eq_of_mul_eq_one_right
        (Subtype.ext (by decide))
      simp [evalPair, hinv]
    have ha1t : evalPair modTorusGenB (-1, 1) = (-2, 3) := by simp [evalPair, modTorusGenB]
    have ha1f : evalPair modTorusGenB⁻¹ (1, 1) = (3, 2) := by
      have hinv : modTorusGenB⁻¹ = ⟨!![2, 1; 1, 1], by decide⟩ := inv_eq_of_mul_eq_one_right
        (Subtype.ext (by decide))
      simp [evalPair, hinv]
    rcases a with ⟨⟨ia, hia⟩, ba⟩
    rcases ia with _ | _ | ia <;> try omega
    · cases ba
      · refine ⟨(-1, 1), Or.inr rfl, ?_⟩
        simp [ppLetter, coneOf, cMMinus, ha0f]
      · refine ⟨(1, 1), Or.inl rfl, ?_⟩
        simp [ppLetter, coneOf, cMPlus, ha0t]
    · cases ba
      · refine ⟨(1, 1), Or.inl rfl, ?_⟩
        simp [ppLetter, coneOf, cNMinus, ha1f]
      · refine ⟨(-1, 1), Or.inr rfl, ?_⟩
        simp [ppLetter, coneOf, cNPlus, ha1t]
  | a :: b :: t, hred, a', t', h => by
    have ha : a = a' := (List.cons.inj h).1
    subst ha
    have hred_bt : FreeGroup.IsReduced (b :: t) := (List.isChain_cons_cons.mp hred).2
    have hne : a ≠ (b.1, !b.2) := by
      intro heq
      have hch := (List.isChain_cons_cons.mp hred).1
      rw [heq] at hch
      have h2 := hch rfl
      cases b.2 <;> simp at h2
    obtain ⟨v₀, hv₀, hcone⟩ := ppWord_mem_coneOf (b :: t) hred_bt b t rfl
    refine ⟨v₀, hv₀, ?_⟩
    rw [List.map_cons, List.prod_cons, evalPair_mul]
    exact ppLetter_step hne hcone

private lemma lift_mk_eq_prod_ppLetter (L : List (Fin 2 × Bool)) :
    FreeGroup.lift ![modTorusGenA, modTorusGenB] (FreeGroup.mk L) = (L.map ppLetter).prod := by
  induction L with
  | nil => simp
  | cons hd tl ih =>
    have hcons : FreeGroup.mk (hd :: tl) = FreeGroup.mk [hd] * FreeGroup.mk tl := rfl
    rw [hcons, map_mul, ih, List.map_cons, List.prod_cons]
    congr 1
    rcases hd with ⟨⟨i, hi⟩, b⟩
    rcases i with _ | _ | i <;> try omega
    · cases b <;> simp [ppLetter]
    · cases b <;> simp [ppLetter]

private lemma freeGroup_lift_modTorus_injective :
    Function.Injective (sl2zToPSL2R.comp (FreeGroup.lift ![modTorusGenA, modTorusGenB])) := by
  refine (injective_iff_map_eq_one _).mpr fun w hw ↦ ?_
  by_contra hw_ne
  have hnil : w.toWord ≠ [] := fun h ↦ hw_ne (FreeGroup.toWord_eq_nil_iff.mp h)
  obtain ⟨a, t, hat⟩ : ∃ a t, w.toWord = a :: t := by
    cases h : w.toWord with
    | nil => exact absurd h hnil
    | cons a t => exact ⟨a, t, rfl⟩
  obtain ⟨v₀, hv₀, hcone⟩ := ppWord_mem_coneOf w.toWord FreeGroup.isReduced_toWord a t hat
  have hlift_eq : FreeGroup.lift ![modTorusGenA, modTorusGenB] w =
      (w.toWord.map ppLetter).prod := by
    conv_lhs => rw [← FreeGroup.mk_toWord (x := w)]
    exact lift_mk_eq_prod_ppLetter w.toWord
  have hmem : FreeGroup.lift ![modTorusGenA, modTorusGenB] w ∈ Subgroup.center SL(2, ℤ) := by
    rw [← sl2zToPSL2R_ker]
    exact hw
  rcases Matrix.SpecialLinearGroup.mem_center_iff_eq_one_or_eq_neg_one.mp hmem with h1 | hm1
  · rw [← hlift_eq, h1] at hcone
    have hev : evalPair (1 : SL(2, ℤ)) v₀ = v₀ := by simp [evalPair]
    rw [hev] at hcone
    rcases hv₀ with rfl | rfl <;>
      · rcases a with ⟨⟨ia, _⟩, ba⟩; rcases ia with _ | _ | _ <;> try omega
        · cases ba <;> simp only [coneOf, cMPlus, cMMinus] at hcone <;> omega
        · cases ba <;> simp only [coneOf, cNPlus, cNMinus] at hcone <;> omega
  · rw [← hlift_eq, hm1] at hcone
    have hev : evalPair (-1 : SL(2, ℤ)) v₀ = (-v₀.1, -v₀.2) := by
      simp [evalPair]
    rw [hev] at hcone
    rcases hv₀ with rfl | rfl <;>
      · rcases a with ⟨⟨ia, _⟩, ba⟩; rcases ia with _ | _ | _ <;> try omega
        · cases ba <;> simp only [coneOf, cMPlus, cMMinus] at hcone <;> omega
        · cases ba <;> simp only [coneOf, cNPlus, cNMinus] at hcone <;> omega

private lemma freeGroup_lift_modTorus_range :
    (sl2zToPSL2R.comp (FreeGroup.lift ![modTorusGenA, modTorusGenB])).range =
      modularCommSubgroupPSL := by
  let H : Subgroup PSL(2, ℤ) :=
    Subgroup.closure {(modTorusGenA : PSL(2, ℤ)), (modTorusGenB : PSL(2, ℤ))}
  have hH_le : H ≤ mod6Character.ker := by
    rw [Subgroup.closure_le]
    rintro g (rfl | rfl)
    · exact modTorusGenA_mem
    · exact modTorusGenB_mem
  have hconj_S_A : (_root_.ModularGroup.S : PSL(2, ℤ)) * modTorusGenA *
      (_root_.ModularGroup.S : PSL(2, ℤ))⁻¹ = (modTorusGenA : PSL(2, ℤ))⁻¹ := by
    have hmat : _root_.ModularGroup.S * modTorusGenA * _root_.ModularGroup.S⁻¹ =
        modTorusGenA⁻¹ := Subtype.ext (by decide)
    have := congrArg (QuotientGroup.mk' (Subgroup.center SL(2, ℤ))) hmat
    simpa [QuotientGroup.mk_mul, QuotientGroup.mk_inv] using this
  have hconj_S_B : (_root_.ModularGroup.S : PSL(2, ℤ)) * modTorusGenB *
      (_root_.ModularGroup.S : PSL(2, ℤ))⁻¹ = (modTorusGenB : PSL(2, ℤ))⁻¹ := by
    have hmat : _root_.ModularGroup.S * modTorusGenB * _root_.ModularGroup.S⁻¹ =
        modTorusGenB⁻¹ := Subtype.ext (by decide)
    have := congrArg (QuotientGroup.mk' (Subgroup.center SL(2, ℤ))) hmat
    simpa [QuotientGroup.mk_mul, QuotientGroup.mk_inv] using this
  have hconj_T_A : (_root_.ModularGroup.T : PSL(2, ℤ)) * modTorusGenA *
      (_root_.ModularGroup.T : PSL(2, ℤ))⁻¹ = (modTorusGenB : PSL(2, ℤ))⁻¹ := by
    have hmat : _root_.ModularGroup.T * modTorusGenA * _root_.ModularGroup.T⁻¹ =
        modTorusGenB⁻¹ := Subtype.ext (by decide)
    have := congrArg (QuotientGroup.mk' (Subgroup.center SL(2, ℤ))) hmat
    simpa [QuotientGroup.mk_mul, QuotientGroup.mk_inv] using this
  have hconj_T_B : (_root_.ModularGroup.T : PSL(2, ℤ)) * modTorusGenB *
      (_root_.ModularGroup.T : PSL(2, ℤ))⁻¹ =
      (modTorusGenA : PSL(2, ℤ)) * modTorusGenB := by
    have hmat : _root_.ModularGroup.T * modTorusGenB * _root_.ModularGroup.T⁻¹ =
        modTorusGenA * modTorusGenB := Subtype.ext (by decide)
    have := congrArg (QuotientGroup.mk' (Subgroup.center SL(2, ℤ))) hmat
    simpa [QuotientGroup.mk_mul, QuotientGroup.mk_inv] using this
  have hconj_Tinv_A : (_root_.ModularGroup.T : PSL(2, ℤ))⁻¹ * modTorusGenA *
      (_root_.ModularGroup.T : PSL(2, ℤ)) =
      (modTorusGenB : PSL(2, ℤ)) * modTorusGenA := by
    have hmat : _root_.ModularGroup.T⁻¹ * modTorusGenA * _root_.ModularGroup.T =
        modTorusGenB * modTorusGenA := Subtype.ext (by decide)
    have := congrArg (QuotientGroup.mk' (Subgroup.center SL(2, ℤ))) hmat
    simpa [QuotientGroup.mk_mul, QuotientGroup.mk_inv] using this
  have hconj_Tinv_B : (_root_.ModularGroup.T : PSL(2, ℤ))⁻¹ * modTorusGenB *
      (_root_.ModularGroup.T : PSL(2, ℤ)) = (modTorusGenA : PSL(2, ℤ))⁻¹ := by
    have hmat : _root_.ModularGroup.T⁻¹ * modTorusGenB * _root_.ModularGroup.T =
        modTorusGenA⁻¹ := Subtype.ext (by decide)
    have := congrArg (QuotientGroup.mk' (Subgroup.center SL(2, ℤ))) hmat
    simpa [QuotientGroup.mk_mul, QuotientGroup.mk_inv] using this
  have hconj_mul : ∀ (x a b : PSL(2, ℤ)),
      x * (a * b) * x⁻¹ = (x * a * x⁻¹) * (x * b * x⁻¹) := fun _ _ _ ↦ by group
  have hconj_inv : ∀ (x a : PSL(2, ℤ)),
      x * a⁻¹ * x⁻¹ = (x * a * x⁻¹)⁻¹ := fun _ _ ↦ by group
  have hH_norm : H.Normal := ⟨fun n hn g ↦ by
    have hg : g ∈ Subgroup.closure
        {(_root_.ModularGroup.S : PSL(2, ℤ)), (_root_.ModularGroup.T : PSL(2, ℤ))} := by
      rw [TauCeti.ModularGroup.closure_coe_S_coe_T]; trivial
    suffices ∀ {m : PSL(2, ℤ)}, m ∈ H → g * m * g⁻¹ ∈ H ∧ g⁻¹ * m * g ∈ H from (this hn).1
    induction hg using Subgroup.closure_induction with
    | mem x hx =>
      intro m hm
      rcases hx with rfl | rfl
      · have hS : ∀ {k : PSL(2, ℤ)}, k ∈ H → (_root_.ModularGroup.S : PSL(2, ℤ)) * k *
            (_root_.ModularGroup.S : PSL(2, ℤ))⁻¹ ∈ H := fun {k} hk ↦ by
          induction hk using Subgroup.closure_induction with
          | mem y hy =>
            rcases hy with rfl | rfl
            · rw [hconj_S_A]; exact H.inv_mem (Subgroup.subset_closure (Or.inl rfl))
            · rw [hconj_S_B]; exact H.inv_mem (Subgroup.subset_closure (Or.inr rfl))
          | one => simp
          | mul a b _ _ iha ihb => rw [hconj_mul]; exact H.mul_mem iha ihb
          | inv a _ iha => rw [hconj_inv]; exact H.inv_mem iha
        refine ⟨hS hm, ?_⟩
        rw [TauCeti.ModularGroup.coe_S_inv]
        simpa [TauCeti.ModularGroup.coe_S_inv] using hS hm
      · refine ⟨?_, ?_⟩
        · induction hm using Subgroup.closure_induction with
          | mem y hy =>
            rcases hy with rfl | rfl
            · rw [hconj_T_A]; exact H.inv_mem (Subgroup.subset_closure (Or.inr rfl))
            · rw [hconj_T_B]
              exact H.mul_mem (Subgroup.subset_closure (Or.inl rfl))
                (Subgroup.subset_closure (Or.inr rfl))
          | one => simp
          | mul a b _ _ iha ihb => rw [hconj_mul]; exact H.mul_mem iha ihb
          | inv a _ iha => rw [hconj_inv]; exact H.inv_mem iha
        · induction hm using Subgroup.closure_induction with
          | mem y hy =>
            rcases hy with rfl | rfl
            · rw [hconj_Tinv_A]
              exact H.mul_mem (Subgroup.subset_closure (Or.inr rfl))
                (Subgroup.subset_closure (Or.inl rfl))
            · rw [hconj_Tinv_B]; exact H.inv_mem (Subgroup.subset_closure (Or.inl rfl))
          | one => simp
          | mul a b _ _ iha ihb =>
            have h := hconj_mul (_root_.ModularGroup.T : PSL(2, ℤ))⁻¹ a b
            rw [inv_inv] at h
            rw [h]
            exact H.mul_mem iha ihb
          | inv a _ iha =>
            have h := hconj_inv (_root_.ModularGroup.T : PSL(2, ℤ))⁻¹ a
            rw [inv_inv] at h
            rw [h]
            exact H.inv_mem iha
    | one => intro m hm; simpa using hm
    | mul a b _ _ iha ihb =>
      intro m hm
      refine ⟨?_, ?_⟩
      · simpa [mul_assoc] using (iha (ihb hm).1).1
      · simpa [mul_assoc] using (ihb (iha hm).2).2
    | inv a _ iha =>
      intro m hm
      exact ⟨by simpa using (iha hm).2, by simpa using (iha hm).1⟩⟩
  have hT6_H : (_root_.ModularGroup.T : PSL(2, ℤ)) ^ (6 : ℤ) ∈ H := by
    have hmat : modTorusGenB⁻¹ * modTorusGenA⁻¹ * modTorusGenB * modTorusGenA =
        -_root_.ModularGroup.T ^ (6 : ℤ) := Subtype.ext (by decide)
    have hpsl : (_root_.ModularGroup.T : PSL(2, ℤ)) ^ (6 : ℤ) =
        (modTorusGenB : PSL(2, ℤ))⁻¹ * (modTorusGenA : PSL(2, ℤ))⁻¹ *
          modTorusGenB * modTorusGenA := by
      have := congrArg (QuotientGroup.mk' (Subgroup.center SL(2, ℤ))) hmat
      rw [QuotientGroup.mk'_apply, QuotientGroup.mk'_apply,
        Matrix.ProjectiveSpecialLinearGroup.mk_neg (_root_.ModularGroup.T ^ (6 : ℤ)),
        QuotientGroup.mk_zpow] at this
      simpa [QuotientGroup.mk_mul, QuotientGroup.mk_inv] using this.symm
    rw [hpsl]
    exact H.mul_mem (H.mul_mem (H.mul_mem
      (H.inv_mem (Subgroup.subset_closure (Or.inr rfl)))
      (H.inv_mem (Subgroup.subset_closure (Or.inl rfl))))
      (Subgroup.subset_closure (Or.inr rfl)))
      (Subgroup.subset_closure (Or.inl rfl))
  have hST_comm : (QuotientGroup.mk (_root_.ModularGroup.S : PSL(2, ℤ)) : PSL(2, ℤ) ⧸ H) *
      QuotientGroup.mk (_root_.ModularGroup.T : PSL(2, ℤ)) =
      QuotientGroup.mk (_root_.ModularGroup.T : PSL(2, ℤ)) *
        QuotientGroup.mk (_root_.ModularGroup.S : PSL(2, ℤ)) := by
    have hmat : _root_.ModularGroup.S * _root_.ModularGroup.T⁻¹ * _root_.ModularGroup.S *
        _root_.ModularGroup.T = -modTorusGenA := Subtype.ext (by decide)
    have hmem : (_root_.ModularGroup.S : PSL(2, ℤ)) * (_root_.ModularGroup.T : PSL(2, ℤ))⁻¹ *
        (_root_.ModularGroup.S : PSL(2, ℤ)) * (_root_.ModularGroup.T : PSL(2, ℤ)) ∈ H := by
      have hpsl : (_root_.ModularGroup.S : PSL(2, ℤ)) * (_root_.ModularGroup.T : PSL(2, ℤ))⁻¹ *
          (_root_.ModularGroup.S : PSL(2, ℤ)) * (_root_.ModularGroup.T : PSL(2, ℤ)) =
          (modTorusGenA : PSL(2, ℤ)) := by
        rw [← Matrix.ProjectiveSpecialLinearGroup.mk_neg modTorusGenA, ← hmat]
        simp [QuotientGroup.mk_mul, QuotientGroup.mk_inv]
      rw [hpsl]
      exact Subgroup.subset_closure (Or.inl rfl)
    have hq1 : (QuotientGroup.mk (_root_.ModularGroup.S : PSL(2, ℤ)) : PSL(2, ℤ) ⧸ H) *
        (QuotientGroup.mk (_root_.ModularGroup.T : PSL(2, ℤ)))⁻¹ *
        QuotientGroup.mk (_root_.ModularGroup.S : PSL(2, ℤ)) *
        QuotientGroup.mk (_root_.ModularGroup.T : PSL(2, ℤ)) = 1 :=
      (QuotientGroup.eq_one_iff _).mpr hmem
    have hSinv : (QuotientGroup.mk (_root_.ModularGroup.S : PSL(2, ℤ)) : PSL(2, ℤ) ⧸ H)⁻¹ =
        QuotientGroup.mk (_root_.ModularGroup.S : PSL(2, ℤ)) := by
      rw [← QuotientGroup.mk_inv, TauCeti.ModularGroup.coe_S_inv]
    calc
      (QuotientGroup.mk (_root_.ModularGroup.S : PSL(2, ℤ)) : PSL(2, ℤ) ⧸ H) *
          QuotientGroup.mk (_root_.ModularGroup.T : PSL(2, ℤ))
          = QuotientGroup.mk (_root_.ModularGroup.T : PSL(2, ℤ)) *
              ((QuotientGroup.mk (_root_.ModularGroup.S : PSL(2, ℤ)))⁻¹ *
                (QuotientGroup.mk (_root_.ModularGroup.S : PSL(2, ℤ)) *
                  (QuotientGroup.mk (_root_.ModularGroup.T : PSL(2, ℤ)))⁻¹ *
                  QuotientGroup.mk (_root_.ModularGroup.S : PSL(2, ℤ)) *
                  QuotientGroup.mk (_root_.ModularGroup.T : PSL(2, ℤ)))) := by group
      _ = QuotientGroup.mk (_root_.ModularGroup.T : PSL(2, ℤ)) *
            (QuotientGroup.mk (_root_.ModularGroup.S : PSL(2, ℤ)) : PSL(2, ℤ) ⧸ H) := by
          rw [hq1, mul_one, hSinv]
  have hker_le : mod6Character.ker ≤ H := by
    intro g hg
    have hpow : ∃ k : ℤ,
        (QuotientGroup.mk g : PSL(2, ℤ) ⧸ H) =
          QuotientGroup.mk ((_root_.ModularGroup.T : PSL(2, ℤ)) ^ k) := by
      let Tq : PSL(2, ℤ) ⧸ H := QuotientGroup.mk (_root_.ModularGroup.T : PSL(2, ℤ))
      have hSq : (QuotientGroup.mk (_root_.ModularGroup.S : PSL(2, ℤ)) : PSL(2, ℤ) ⧸ H) =
          Tq ^ (-3 : ℤ) := by
        have hTS3 : (Tq * QuotientGroup.mk (_root_.ModularGroup.S : PSL(2, ℤ))) ^ 3 = 1 := by
          rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_pow,
            TauCeti.ModularGroup.coe_T_mul_coe_S_pow_three, QuotientGroup.mk_one]
        have hS2 : (QuotientGroup.mk (_root_.ModularGroup.S : PSL(2, ℤ)) :
            PSL(2, ℤ) ⧸ H) ^ 2 = 1 := by
          rw [← QuotientGroup.mk_pow, TauCeti.ModularGroup.coe_S_sq, QuotientGroup.mk_one]
        have hS3 : (QuotientGroup.mk (_root_.ModularGroup.S : PSL(2, ℤ)) :
            PSL(2, ℤ) ⧸ H) ^ 3 = QuotientGroup.mk (_root_.ModularGroup.S : PSL(2, ℤ)) := by
          rw [pow_succ', hS2, mul_one]
        have hcomm_mul : (Tq * QuotientGroup.mk (_root_.ModularGroup.S : PSL(2, ℤ))) ^ 3 =
            Tq ^ (3 : ℤ) * (QuotientGroup.mk (_root_.ModularGroup.S : PSL(2, ℤ))) ^ 3 := by
          have hc : Commute Tq (QuotientGroup.mk (_root_.ModularGroup.S : PSL(2, ℤ))) :=
            hST_comm.symm
          simpa using hc.mul_pow 3
        rw [hcomm_mul, hS3] at hTS3
        calc
          QuotientGroup.mk (_root_.ModularGroup.S : PSL(2, ℤ))
              = (Tq ^ (3 : ℤ))⁻¹ *
                  (Tq ^ (3 : ℤ) * QuotientGroup.mk (_root_.ModularGroup.S : PSL(2, ℤ))) := by
            group
          _ = (Tq ^ (3 : ℤ))⁻¹ := by rw [hTS3, mul_one]
          _ = Tq ^ (-3 : ℤ) := by rw [zpow_neg]
      have hsub : QuotientGroup.mk g ∈ Subgroup.zpowers Tq := by
        have hgen : g ∈ Subgroup.closure {(_root_.ModularGroup.S : PSL(2, ℤ)),
            (_root_.ModularGroup.T : PSL(2, ℤ))} := by
          rw [TauCeti.ModularGroup.closure_coe_S_coe_T]; trivial
        refine Subgroup.closure_induction
          (p := fun x _ ↦ (QuotientGroup.mk x : PSL(2, ℤ) ⧸ H) ∈ Subgroup.zpowers Tq)
          (fun x hx ↦ ?_) ⟨0, by simp⟩
          (fun a b _ _ ⟨k₁, hk₁⟩ ⟨k₂, hk₂⟩ ↦ ⟨k₁ + k₂, by
            dsimp only at hk₁ hk₂ ⊢; rw [zpow_add, hk₁, hk₂, QuotientGroup.mk_mul]⟩)
          (fun a _ ⟨k, hk⟩ ↦ ⟨-k, by
            dsimp only at hk ⊢; rw [zpow_neg, hk, QuotientGroup.mk_inv]⟩) hgen
        rcases hx with rfl | rfl
        · exact ⟨-3, hSq.symm⟩
        · exact ⟨1, by simp [Tq]⟩
      obtain ⟨k, hk⟩ := hsub
      exact ⟨k, by simpa [Tq, QuotientGroup.mk_zpow] using hk.symm⟩
    obtain ⟨k, hk⟩ := hpow
    have hmem_T : (_root_.ModularGroup.T : PSL(2, ℤ)) ^ k ∈ H := by
      have h6_ker : mod6Character ((_root_.ModularGroup.T : PSL(2, ℤ)) ^ k) = 1 := by
        have h' : g⁻¹ * (_root_.ModularGroup.T : PSL(2, ℤ)) ^ k ∈ H := QuotientGroup.eq.mp hk
        have hg_div : mod6Character (g⁻¹ * (_root_.ModularGroup.T : PSL(2, ℤ)) ^ k) = 1 :=
          hH_le h'
        rw [map_mul, map_inv, hg, inv_one, one_mul] at hg_div
        exact hg_div
      rw [map_zpow, mod6Character_T] at h6_ker
      have hk6 : (6 : ℤ) ∣ k := by
        have h1 : (k : ZMod 6) * 5 = 0 := by
          change (Multiplicative.ofAdd (k • (5 : ZMod 6)) : Multiplicative (ZMod 6)) = 1 at h6_ker
          simpa [zsmul_eq_mul] using h6_ker
        have h55 : (5 : ZMod 6) * 5 = 1 := by decide
        have h2 : (k : ZMod 6) = 0 := by
          calc
            (k : ZMod 6) = (k : ZMod 6) * (5 * 5) := by rw [h55, mul_one]
            _ = ((k : ZMod 6) * 5) * 5 := by ring
            _ = 0 := by rw [h1, zero_mul]
        exact (ZMod.intCast_zmod_eq_zero_iff_dvd k 6).mp h2
      obtain ⟨m, rfl⟩ := hk6
      rw [zpow_mul]
      exact Subgroup.zpow_mem H hT6_H m
    have hq_inv : g⁻¹ * (_root_.ModularGroup.T : PSL(2, ℤ)) ^ k ∈ H := QuotientGroup.eq.mp hk
    have hinv_g : g⁻¹ ∈ H := by
      have := H.mul_mem hq_inv (H.inv_mem hmem_T)
      simpa [mul_assoc] using this
    exact inv_inv g ▸ H.inv_mem hinv_g
  ext γ
  constructor
  · rintro ⟨w, rfl⟩
    change sl2zToPSL2R (FreeGroup.lift ![modTorusGenA, modTorusGenB] w) ∈ modularCommSubgroupPSL
    refine Subgroup.mem_map_of_mem _ ?_
    rw [mem_modularCommSubgroupSL_iff]
    refine hH_le ?_
    induction w using FreeGroup.induction_on with
    | one => simp
    | of i =>
      fin_cases i
      · simpa using Subgroup.subset_closure (Or.inl rfl)
      · simpa using Subgroup.subset_closure (Or.inr rfl)
    | inv_of i =>
      fin_cases i
      · simpa using H.inv_mem (Subgroup.subset_closure (Or.inl rfl))
      · simpa using H.inv_mem (Subgroup.subset_closure (Or.inr rfl))
    | mul x y hx hy =>
      simpa [map_mul, QuotientGroup.mk_mul] using H.mul_mem hx hy
  · rintro ⟨M, hM, rfl⟩
    have hM_H : (M : PSL(2, ℤ)) ∈ H := hker_le hM
    have hrange_eq : H =
        (FreeGroup.lift ![(modTorusGenA : PSL(2, ℤ)), (modTorusGenB : PSL(2, ℤ))]).range := by
      refine le_antisymm ?_ ?_
      · rw [Subgroup.closure_le]
        rintro g (rfl | rfl)
        · exact ⟨FreeGroup.of 0, by simp⟩
        · exact ⟨FreeGroup.of 1, by simp⟩
      · rintro _ ⟨w, rfl⟩
        induction w using FreeGroup.induction_on with
        | one => simp
        | of i =>
          fin_cases i
          · simpa using Subgroup.subset_closure (Or.inl rfl)
          · simpa using Subgroup.subset_closure (Or.inr rfl)
        | inv_of i =>
          fin_cases i
          · simpa using H.inv_mem (Subgroup.subset_closure (Or.inl rfl))
          · simpa using H.inv_mem (Subgroup.subset_closure (Or.inr rfl))
        | mul x y hx hy => simpa [map_mul] using H.mul_mem hx hy
    rw [hrange_eq] at hM_H
    obtain ⟨w, hw⟩ := hM_H
    refine ⟨w, ?_⟩
    have hmap_mk :
        (QuotientGroup.mk' (Subgroup.center SL(2, ℤ))).comp
          (FreeGroup.lift ![modTorusGenA, modTorusGenB]) =
        FreeGroup.lift ![(modTorusGenA : PSL(2, ℤ)), (modTorusGenB : PSL(2, ℤ))] := by
      refine FreeGroup.ext_hom _ _ fun i ↦ ?_
      fin_cases i <;> simp
    have hmap_w := DFunLike.congr_fun hmap_mk w
    rw [MonoidHom.comp_apply, QuotientGroup.mk'_apply] at hmap_w
    rw [MonoidHom.comp_apply, ← psl2zToPSL2R_mk, hmap_w, hw, psl2zToPSL2R_mk]

private def orientableOneOneEquivModularComm : Orientable 1 1 ≃* modularCommSubgroupPSL :=
  let φ : FreeGroup (Fin 2) →* modularCommSubgroupPSL :=
    (sl2zToPSL2R.comp (FreeGroup.lift ![modTorusGenA, modTorusGenB])).codRestrict
      modularCommSubgroupPSL fun w ↦ by
        rw [← freeGroup_lift_modTorus_range]
        exact ⟨w, rfl⟩
  have hbij : Function.Bijective φ := by
    refine ⟨fun w₁ w₂ h ↦ freeGroup_lift_modTorus_injective (congrArg Subtype.val h), fun y ↦ ?_⟩
    have hy : y.1 ∈ (sl2zToPSL2R.comp (FreeGroup.lift ![modTorusGenA, modTorusGenB])).range :=
      freeGroup_lift_modTorus_range.symm ▸ y.2
    obtain ⟨w, hw⟩ := hy
    exact ⟨w, Subtype.ext hw⟩
  orientableOneOneEquivFreeGroup.trans (MulEquiv.ofBijective φ hbij)

private lemma orientableOneOneEquivModularComm_a :
    (orientableOneOneEquivModularComm (Orientable.a 1 1 0) : PSL(2, ℝ)) =
      sl2zToPSL2R modTorusGenA := by
  change sl2zToPSL2R (FreeGroup.lift ![modTorusGenA, modTorusGenB]
    (orientableOneOneEquivFreeGroup (Orientable.a 1 1 0))) = _
  have ha : orientableOneOneEquivFreeGroup (Orientable.a 1 1 0) = FreeGroup.of 0 := by
    change Orientable.lift _ _ _ _ (Orientable.a 1 1 0) = _
    simp
  rw [ha]; simp

private lemma orientableOneOneEquivModularComm_b :
    (orientableOneOneEquivModularComm (Orientable.b 1 1 0) : PSL(2, ℝ)) =
      sl2zToPSL2R modTorusGenB := by
  change sl2zToPSL2R (FreeGroup.lift ![modTorusGenA, modTorusGenB]
    (orientableOneOneEquivFreeGroup (Orientable.b 1 1 0))) = _
  have hb : orientableOneOneEquivFreeGroup (Orientable.b 1 1 0) = FreeGroup.of 1 := by
    change Orientable.lift _ _ _ _ (Orientable.b 1 1 0) = _
    simp
  rw [hb]; simp

private lemma modularComm_peripheral_eq :
    (orientableOneOneEquivModularComm (Orientable.peripheral 1 1 0) : PSL(2, ℝ)) =
      upperRightHom 6 := by
  have hp_comm : Orientable.peripheral 1 1 0 =
      ((Orientable.a 1 1 0)⁻¹ * (Orientable.b 1 1 0)⁻¹ *
        Orientable.a 1 1 0 * Orientable.b 1 1 0)⁻¹ := by
    have hrel := Orientable.orientableWord_a_b_peripheral 1 1
    rw [orientableWord_def, List.ofFn_succ, List.ofFn_zero, List.ofFn_succ, List.ofFn_zero,
      List.prod_cons, List.prod_nil, mul_one, List.prod_cons, List.prod_nil, mul_one] at hrel
    exact eq_inv_of_mul_eq_one_right hrel
  rw [hp_comm, map_inv, map_mul, map_mul, map_mul, map_inv, map_inv,
    Subgroup.coe_inv, Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_mul,
    Subgroup.coe_inv, Subgroup.coe_inv, orientableOneOneEquivModularComm_a,
    orientableOneOneEquivModularComm_b, mul_inv_rev, mul_inv_rev, mul_inv_rev, inv_inv,
    inv_inv, ← map_inv, ← map_inv, ← map_mul, ← map_mul, ← map_mul]
  have hmat : modTorusGenB⁻¹ * (modTorusGenA⁻¹ * (modTorusGenB * modTorusGenA)) =
      -_root_.ModularGroup.T ^ (6 : ℤ) := Subtype.ext (by decide)
  rw [hmat, sl2zToPSL2R_neg, sl2zToPSL2R_T_zpow]
  norm_num

private lemma sl2z_trace_two_conj_T (M : SL(2, ℤ))
    (htr : (M : Matrix (Fin 2) (Fin 2) ℤ).trace = 2) :
    ∃ (U : SL(2, ℤ)) (m : ℤ), M = U * _root_.ModularGroup.T ^ m * U⁻¹ := by
  let a := M 0 0
  let b := M 0 1
  let c := M 1 0
  let d := M 1 1
  have hdet : a * d - b * c = 1 := by
    have h := M.det_coe
    rw [Matrix.det_fin_two] at h
    exact h
  have htr' : a + d = 2 := by
    simpa [a, d, Matrix.trace, Fin.sum_univ_two] using htr
  have hd : d = 2 - a := by linarith
  have hbc : b * c = -(a - 1) ^ 2 := by
    rw [hd] at hdet
    calc
      b * c = a * (2 - a) - 1 := by linarith [hdet]
      _ = -(a - 1) ^ 2 := by ring
  by_cases hc : c = 0
  · have ha1 : a = 1 := by
      have : (a - 1) ^ 2 = 0 := by rw [← neg_eq_zero, ← hbc, hc, mul_zero]
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp this)
    have hd1 : d = 1 := by omega
    refine ⟨1, b, Subtype.ext ?_⟩
    have hT := Matrix.SpecialLinearGroup.coe_mul_T_zpow (1 : SL(2, ℤ)) b
    rw [one_mul] at hT
    rw [one_mul, inv_one, mul_one, hT]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [a, b, c, d, ha1, hd1, hc]
  · let g : ℤ := (Int.gcd (a - 1) c : ℤ)
    have hg_pos : 0 < g := Int.natCast_pos.mpr (Int.gcd_pos_of_ne_zero_right (a - 1) hc)
    have hg_dvd1 : g ∣ a - 1 := Int.gcd_dvd_left (a - 1) c
    have hg_dvd2 : g ∣ c := Int.gcd_dvd_right (a - 1) c
    let p : ℤ := (a - 1) / g
    let q : ℤ := c / g
    have hp : a - 1 = g * p := (Int.mul_ediv_cancel' hg_dvd1).symm
    have hq : c = g * q := (Int.mul_ediv_cancel' hg_dvd2).symm
    have hgcd_pq : Int.gcd p q = 1 := by
      have hmul_gcd : Int.gcd (g * p) (g * q) = g.natAbs * Int.gcd p q :=
        Int.gcd_mul_left g p q
      rw [← hp, ← hq] at hmul_gcd
      change g.natAbs = g.natAbs * Int.gcd p q at hmul_gcd
      have hpos_nat : 0 < g.natAbs := Int.natAbs_pos.mpr hg_pos.ne'
      exact (Nat.eq_of_mul_eq_mul_left hpos_nat ((mul_one g.natAbs).trans hmul_gcd)).symm
    have hbez : p * Int.gcdA p q + q * Int.gcdB p q = 1 := by
      have h := Int.gcd_eq_gcd_ab p q
      rw [hgcd_pq] at h
      push_cast at h
      exact h.symm
    let r : ℤ := -Int.gcdB p q
    let s : ℤ := Int.gcdA p q
    have h11 : p * s - r * q = 1 := by
      calc
        p * s - r * q = p * Int.gcdA p q + q * Int.gcdB p q := by
          dsimp only [r, s]; ring
        _ = 1 := hbez
    have hU_det : (!![p, r; q, s] : Matrix (Fin 2) (Fin 2) ℤ).det = 1 := by
      rw [Matrix.det_fin_two]
      exact h11
    let U : SL(2, ℤ) := ⟨!![p, r; q, s], hU_det⟩
    let M' : SL(2, ℤ) := U⁻¹ * M * U
    have hUinv_det : (!![s, -r; -q, p] : Matrix (Fin 2) (Fin 2) ℤ).det = 1 := by
      rw [Matrix.det_fin_two]
      calc
        s * p - -r * -q = p * s - r * q := by ring
        _ = 1 := h11
    have hUinv : (U⁻¹ : SL(2, ℤ)) = ⟨!![s, -r; -q, p], hUinv_det⟩ := by
      refine inv_eq_of_mul_eq_one_right (Subtype.ext ?_)
      change (U : Matrix (Fin 2) (Fin 2) ℤ) * !![s, -r; -q, p] = 1
      ext i j
      rw [Matrix.mul_apply, Fin.sum_univ_two]
      have h00 : p * s + -(r * q) = 1 := by linarith [h11]
      have h01 : -(p * r) + r * p = 0 := by ring
      have h10 : q * s + -(s * q) = 0 := by ring
      have h11_ : -(q * r) + s * p = 1 := by linarith [h11]
      fin_cases i <;> fin_cases j <;> simp [U, h00, h01, h10, h11_]
    have hMp : a * p + b * q = p := by
      apply mul_left_cancel₀ hg_pos.ne'
      have h1 : g * (a * p + b * q) = a * (a - 1) + b * c := by
        calc
          g * (a * p + b * q) = a * (g * p) + b * (g * q) := by ring
          _ = a * (a - 1) + b * c := by rw [← hp, ← hq]
      have h2 : a * (a - 1) + b * c = a - 1 := by rw [hbc]; ring
      rw [h1, h2, hp]
    have hMq : c * p + d * q = q := by
      apply mul_left_cancel₀ hg_pos.ne'
      have h1 : g * (c * p + d * q) = c * (a - 1) + d * c := by
        calc
          g * (c * p + d * q) = c * (g * p) + d * (g * q) := by ring
          _ = c * (a - 1) + d * c := by rw [← hp, ← hq]
      have h2 : c * (a - 1) + d * c = c := by
        calc
          c * (a - 1) + d * c = c * (a + d - 1) := by ring
          _ = c * (2 - 1) := by rw [htr']
          _ = c := by ring
      rw [h1, h2, hq]
    have hMU00 : ((M : Matrix (Fin 2) (Fin 2) ℤ) * (U : Matrix (Fin 2) (Fin 2) ℤ)) 0 0 =
        p := by
      have : ((M : Matrix (Fin 2) (Fin 2) ℤ) * (U : Matrix (Fin 2) (Fin 2) ℤ)) 0 0 =
          a * p + b * q := by
        simp [Matrix.mul_apply, Fin.sum_univ_two, U, a, b]
      rw [this, hMp]
    have hMU10 : ((M : Matrix (Fin 2) (Fin 2) ℤ) * (U : Matrix (Fin 2) (Fin 2) ℤ)) 1 0 =
        q := by
      have : ((M : Matrix (Fin 2) (Fin 2) ℤ) * (U : Matrix (Fin 2) (Fin 2) ℤ)) 1 0 =
          c * p + d * q := by
        simp [Matrix.mul_apply, Fin.sum_univ_two, U, c, d]
      rw [this, hMq]
    have hmulM : (M' : Matrix (Fin 2) (Fin 2) ℤ) =
        ((U⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) *
          ((M : Matrix (Fin 2) (Fin 2) ℤ) * (U : Matrix (Fin 2) (Fin 2) ℤ)) := by
      simp [M', Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_assoc]
    have hM'10 : M' 1 0 = 0 := by
      rw [hmulM, Matrix.mul_apply, Fin.sum_univ_two, hMU00, hMU10, hUinv]
      simp; ring
    have hM'00 : M' 0 0 = 1 := by
      rw [hmulM, Matrix.mul_apply, Fin.sum_univ_two, hMU00, hMU10, hUinv]
      have hsp : s * p + -(r * q) = 1 := by
        calc
          s * p + -(r * q) = p * s - r * q := by ring
          _ = 1 := h11
      simpa using hsp
    have hM'tr : (M' : Matrix (Fin 2) (Fin 2) ℤ).trace = 2 := by
      have h1 : (M' : Matrix (Fin 2) (Fin 2) ℤ) =
          (U⁻¹ : SL(2, ℤ)) * (M : Matrix (Fin 2) (Fin 2) ℤ) * U := rfl
      have hinv : (U : Matrix (Fin 2) (Fin 2) ℤ) *
          ((U⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) = 1 := by
        rw [← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel, Matrix.SpecialLinearGroup.coe_one]
      rw [h1, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hinv, one_mul, htr]
    have hM'11 : M' 1 1 = 1 := by
      have htr2 : M' 0 0 + M' 1 1 = 2 := by
        simpa [Matrix.trace, Fin.sum_univ_two] using hM'tr
      omega
    have hM'_eq : M' = _root_.ModularGroup.T ^ (M' 0 1) := Subtype.ext <| by
      have hT := Matrix.SpecialLinearGroup.coe_mul_T_zpow (1 : SL(2, ℤ)) (M' 0 1)
      rw [one_mul] at hT
      rw [hT]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [hM'00, hM'10, hM'11]
    refine ⟨U, M' 0 1, ?_⟩
    rw [← hM'_eq]
    dsimp only [M']
    group

private lemma essential_of_modularComm_two_lt_abs_trace {x : Orientable 1 1}
    (hx : IsEssentialElement x) {M : SL(2, ℤ)} (hM : M ∈ modularCommSubgroupSL)
    (hM_eq : sl2zToPSL2R M = (orientableOneOneEquivModularComm x : PSL(2, ℝ))) :
    2 < |(M : Matrix (Fin 2) (Fin 2) ℤ).trace| := by
  by_contra hgt
  have hle : |(M : Matrix (Fin 2) (Fin 2) ℤ).trace| ≤ 2 := le_of_not_gt hgt
  have htr_cases : (M : Matrix (Fin 2) (Fin 2) ℤ).trace = 0 ∨
      (M : Matrix (Fin 2) (Fin 2) ℤ).trace = 1 ∨
      (M : Matrix (Fin 2) (Fin 2) ℤ).trace = -1 ∨
      (M : Matrix (Fin 2) (Fin 2) ℤ).trace = 2 ∨
      (M : Matrix (Fin 2) (Fin 2) ℤ).trace = -2 := by
    rw [abs_le] at hle
    omega
  have hsq_free : ∀ z : FreeGroup (Fin 2), ∀ m : ℕ, 0 < m → z ^ m = 1 → z = 1 := by
    intro z m hm hzm
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
    have hnorm := norm_pow_eq_reduceCyclically_pmt z n
    rw [hzm] at hnorm
    simp only [FreeGroup.norm_one] at hnorm
    have hc0 : (FreeGroup.reduceCyclically.conjugator z.toWord).length = 0 := by omega
    have hr0 : (FreeGroup.reduceCyclically z.toWord).length = 0 := by
      have : (n + 1) * (FreeGroup.reduceCyclically z.toWord).length = 0 := by omega
      exact (Nat.mul_eq_zero.mp this).resolve_left (Nat.succ_ne_zero n)
    have hc_nil : FreeGroup.reduceCyclically.conjugator z.toWord = [] :=
      List.length_eq_zero_iff.mp hc0
    have hr_nil : FreeGroup.reduceCyclically z.toWord = [] :=
      List.length_eq_zero_iff.mp hr0
    have hconj := FreeGroup.reduceCyclically.conj_conjugator_reduceCyclically z.toWord
    have hinv_nil : FreeGroup.invRev (α := Fin 2) [] = [] := rfl
    rw [hc_nil, hr_nil, List.nil_append, List.nil_append, hinv_nil] at hconj
    exact FreeGroup.toWord_eq_nil_iff.mp hconj.symm
  let γ : modularCommSubgroupPSL := orientableOneOneEquivModularComm x
  have hγ_eq : sl2zToPSL2R M = (γ : PSL(2, ℝ)) := hM_eq
  have hx_conj_T : ∀ (M₁ : SL(2, ℤ)), M₁ ∈ modularCommSubgroupSL →
      sl2zToPSL2R M₁ = (γ : PSL(2, ℝ)) →
      (M₁ : Matrix (Fin 2) (Fin 2) ℤ).trace = 2 → False := by
    intro M₁ hM₁ hM₁_eq htr₁
    obtain ⟨U, m, hUM⟩ := sl2z_trace_two_conj_T M₁ htr₁
    have hm6 : (6 : ℤ) ∣ m := by
      have hc := mem_modularCommSubgroupSL_iff.mp hM₁
      rw [hUM, QuotientGroup.mk_mul, QuotientGroup.mk_mul, QuotientGroup.mk_inv,
        QuotientGroup.mk_zpow, map_mul, map_mul, map_inv, map_zpow, mod6Character_T] at hc
      rw [mul_comm (mod6Character _), mul_inv_cancel_right] at hc
      have h1 : (m : ZMod 6) * 5 = 0 := by
        change (Multiplicative.ofAdd (m • (5 : ZMod 6)) : Multiplicative (ZMod 6)) = 1 at hc
        simpa [zsmul_eq_mul] using hc
      have h55 : (5 : ZMod 6) * 5 = 1 := by decide
      have h2 : (m : ZMod 6) = 0 := by
        calc
          (m : ZMod 6) = (m : ZMod 6) * (5 * 5) := by rw [h55, mul_one]
          _ = ((m : ZMod 6) * 5) * 5 := by ring
          _ = 0 := by rw [h1, zero_mul]
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd m 6).mp h2
    obtain ⟨k, rfl⟩ := hm6
    obtain ⟨r, -, hr_mem⟩ := exists_right_shift_mem_modularCommSubgroupSL U
    let U' : SL(2, ℤ) := U * _root_.ModularGroup.T ^ r
    have hM₁_conj : M₁ = U' * (_root_.ModularGroup.T ^ (6 : ℤ)) ^ k * U'⁻¹ := by
      have hTcomm : _root_.ModularGroup.T ^ r * (_root_.ModularGroup.T ^ (6 : ℤ)) ^ k *
          (_root_.ModularGroup.T ^ r)⁻¹ = (_root_.ModularGroup.T ^ (6 : ℤ)) ^ k := by
        rw [← zpow_natCast, ← zpow_mul, ← zpow_add, ← zpow_sub]
        congr 1; ring
      calc
        M₁ = U * _root_.ModularGroup.T ^ (6 * k) * U⁻¹ := hUM
        _ = U * (_root_.ModularGroup.T ^ r * (_root_.ModularGroup.T ^ (6 : ℤ)) ^ k *
              (_root_.ModularGroup.T ^ r)⁻¹) * U⁻¹ := by
          rw [hTcomm, zpow_mul]
        _ = U' * (_root_.ModularGroup.T ^ (6 : ℤ)) ^ k * U'⁻¹ := by
          dsimp only [U']; group
    let h_elem : Orientable 1 1 := orientableOneOneEquivModularComm.symm
      ⟨sl2zToPSL2R U', Subgroup.mem_map_of_mem _ hr_mem⟩
    have hxp : x = h_elem * (Orientable.peripheral 1 1 0) ^ k * h_elem⁻¹ := by
      apply orientableOneOneEquivModularComm.injective
      apply Subtype.ext
      rw [map_mul, map_mul, map_inv, map_zpow, Subgroup.coe_mul, Subgroup.coe_mul,
        Subgroup.coe_inv, Subgroup.coe_zpow, modularComm_peripheral_eq,
        show (6 : ℝ) = ((6 : ℤ) : ℝ) by norm_num, ← sl2zToPSL2R_T_zpow 6]
      have hh_eq : (orientableOneOneEquivModularComm h_elem : PSL(2, ℝ)) = sl2zToPSL2R U' := by
        simp [h_elem]
      change (γ : PSL(2, ℝ)) = _
      rw [hh_eq, ← hM₁_eq, hM₁_conj, map_mul, map_mul, map_inv, map_zpow]
    exact hx.2 ⟨0, k, h_elem, hxp⟩
  rcases htr_cases with htr0 | htr1 | htrm1 | htr2 | htrm2
  · have hM2 : M ^ 2 = -1 := Subtype.ext <| by
      have h := Matrix.sq_eq_trace_smul_sub_det_smul_one_fin_two
        (M : Matrix (Fin 2) (Fin 2) ℤ)
      rw [htr0, M.det_coe, zero_smul, one_smul, zero_sub] at h
      exact h
    have hγ2 : γ ^ 2 = 1 := Subtype.ext <| by
      change (γ : PSL(2, ℝ)) ^ 2 = 1
      rw [← hγ_eq, ← map_pow, hM2, sl2zToPSL2R_neg, map_one]
    have hx2 : (orientableOneOneEquivFreeGroup x) ^ 2 = 1 := by
      have := congrArg (fun t ↦ orientableOneOneEquivFreeGroup
        (orientableOneOneEquivModularComm.symm t)) hγ2
      simpa [γ, map_pow, MulEquiv.symm_apply_apply] using this
    exact hx.1 (orientableOneOneEquivFreeGroup.injective
      ((hsq_free _ 2 (by decide) hx2).trans (map_one _).symm))
  · have hM3 : M ^ 3 = -1 := Subtype.ext <| by
      let A : Matrix (Fin 2) (Fin 2) ℤ := M
      have hsq : A ^ 2 = A - 1 := by
        have h := Matrix.sq_eq_trace_smul_sub_det_smul_one_fin_two A
        rw [htr1, M.det_coe, one_smul, one_smul] at h
        exact h
      change A ^ 3 = -1
      calc
        A ^ 3 = A ^ 2 * A := pow_succ A 2
        _ = (A - 1) * A := by rw [hsq]
        _ = A ^ 2 - A := by rw [sub_mul, one_mul, ← sq]
        _ = -1 := by rw [hsq]; abel
    have hγ3 : γ ^ 3 = 1 := Subtype.ext <| by
      change (γ : PSL(2, ℝ)) ^ 3 = 1
      rw [← hγ_eq, ← map_pow, hM3, sl2zToPSL2R_neg, map_one]
    have hx3 : (orientableOneOneEquivFreeGroup x) ^ 3 = 1 := by
      have := congrArg (fun t ↦ orientableOneOneEquivFreeGroup
        (orientableOneOneEquivModularComm.symm t)) hγ3
      simpa [γ, map_pow, MulEquiv.symm_apply_apply] using this
    exact hx.1 (orientableOneOneEquivFreeGroup.injective
      ((hsq_free _ 3 (by decide) hx3).trans (map_one _).symm))
  · have hM3 : M ^ 3 = 1 := Subtype.ext <| by
      let A : Matrix (Fin 2) (Fin 2) ℤ := M
      have hsq : A ^ 2 = -A - 1 := by
        have h := Matrix.sq_eq_trace_smul_sub_det_smul_one_fin_two A
        rw [htrm1, M.det_coe, neg_one_smul, one_smul] at h
        exact h
      change A ^ 3 = 1
      calc
        A ^ 3 = A ^ 2 * A := pow_succ A 2
        _ = (-A - 1) * A := by rw [hsq]
        _ = -A ^ 2 - A := by rw [sub_mul, neg_mul, one_mul, ← sq]
        _ = 1 := by rw [hsq]; abel
    have hγ3 : γ ^ 3 = 1 := Subtype.ext <| by
      change (γ : PSL(2, ℝ)) ^ 3 = 1
      rw [← hγ_eq, ← map_pow, hM3, map_one]
    have hx3 : (orientableOneOneEquivFreeGroup x) ^ 3 = 1 := by
      have := congrArg (fun t ↦ orientableOneOneEquivFreeGroup
        (orientableOneOneEquivModularComm.symm t)) hγ3
      simpa [γ, map_pow, MulEquiv.symm_apply_apply] using this
    exact hx.1 (orientableOneOneEquivFreeGroup.injective
      ((hsq_free _ 3 (by decide) hx3).trans (map_one _).symm))
  · exact hx_conj_T M hM hγ_eq htr2
  · have hnegM : -M ∈ modularCommSubgroupSL := by
      rw [mem_modularCommSubgroupSL_iff, Matrix.ProjectiveSpecialLinearGroup.mk_neg]
      exact hM
    have htr_neg : ((-M : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ).trace = 2 := by
      change (-(M : Matrix (Fin 2) (Fin 2) ℤ)).trace = 2
      rw [Matrix.trace_neg, htrm2]; norm_num
    exact hx_conj_T (-M) hnegM (by rw [sl2zToPSL2R_neg, hγ_eq]) htr_neg

private lemma isCompact_uhp_rect {A B C : ℝ} (hB : 0 < B) :
    IsCompact {z : ℍ | |z.re| ≤ A ∧ B ≤ z.im ∧ z.im ≤ C} := by
  rw [UpperHalfPlane.isEmbedding_coe.isCompact_iff]
  let S_prod : Set (ℝ × ℝ) := Set.Icc (-A) A ×ˢ Set.Icc B C
  have hS_comp : IsCompact S_prod := isCompact_Icc.prod isCompact_Icc
  have heq : (UpperHalfPlane.coe : ℍ → ℂ) ''
      {z : ℍ | |z.re| ≤ A ∧ B ≤ z.im ∧ z.im ≤ C} =
      Complex.equivRealProdCLM.toHomeomorph.symm '' S_prod := by
    ext w
    simp only [Set.mem_image, Set.mem_ofPred_eq, S_prod, Set.mem_prod, Set.mem_Icc]
    constructor
    · rintro ⟨z, ⟨hz1, hz2, hz3⟩, rfl⟩
      refine ⟨((z : ℂ).re, (z : ℂ).im), ⟨abs_le.mp hz1, hz2, hz3⟩, ?_⟩
      apply Complex.ext <;> simp
    · rintro ⟨⟨x, y⟩, ⟨hx, hy1, hy2⟩, rfl⟩
      have hy_pos : 0 < (Complex.equivRealProdCLM.toHomeomorph.symm (x, y)).im := by
        simpa using hB.trans_le hy1
      refine ⟨⟨Complex.equivRealProdCLM.toHomeomorph.symm (x, y), hy_pos⟩, ?_, rfl⟩
      refine ⟨abs_le.mpr ?_, ?_, ?_⟩
      · simpa using hx
      · simpa using hy1
      · simpa using hy2
  rw [heq]
  exact hS_comp.image Complex.equivRealProdCLM.toHomeomorph.symm.continuous

/-- The punctured modular torus `ℍ / Γ'` (`Γ' ≤ PSL(2, ℝ)` index `6`, `FreeGroup (Fin 2) ≃* Γ'`),
with one cusp (`L 0 = 0`) generated by `T^6` and Nielsen core `Set.univ` of area `2π`. -/
def puncturedModularTorus : MarkedBorderedSurface 1 1 ![0] where
  group := modularCommSubgroupPSL
  discrete := Subgroup.discreteTopology_map_sl2zToPSL2R modularCommSubgroupSL
  cancelSMul := isCancelSMul_modularCommSubgroupPSL
  marking := orientableOneOneEquivModularComm
  euler_pos := by decide
  length_nonneg := fun i ↦ by
    have hi : i = 0 := Subsingleton.elim i 0
    subst hi; simp
  peripheral_type := fun i ↦ by
    have hi : i = 0 := Subsingleton.elim i 0
    subst hi
    refine Or.inr ⟨rfl, ?_, ?_⟩
    · rw [show (orientableOneOneEquivModularComm (Orientable.peripheral 1 1 0) : PSL(2, ℝ)) =
          upperRightHom 6 from modularComm_peripheral_eq]
      exact Matrix.ProjectiveSpecialLinearGroup.isParabolic_iff_exists_conj_upperRightHom.mpr
        ⟨1, 6, by norm_num, by simp⟩
    · refine ⟨fun h1 ↦ ?_, fun δ k hk heq ↦ ?_⟩
      · have h2 := congrArg (fun g : modularCommSubgroupPSL ↦ (g : PSL(2, ℝ))) h1
        rw [modularComm_peripheral_eq, Subgroup.coe_one, ← map_one sl2zToPSL2R,
          show (6 : ℝ) = ((6 : ℤ) : ℝ) by norm_num, ← sl2zToPSL2R_T_zpow 6] at h2
        have h3 : ((_root_.ModularGroup.T ^ (6 : ℤ) : SL(2, ℤ)) : PSL(2, ℤ)) = 1 := by
          refine psl2zToPSL2R_injective ?_; simpa [psl2zToPSL2R_mk] using h2
        have h4 : (6 : ℤ) = 0 := (TauCeti.ModularGroup.coe_T_zpow_eq_one_iff 6).mp
          (by simpa [QuotientGroup.mk_zpow] using h3)
        omega
      · obtain ⟨M, hM, hM_eq⟩ := δ.2
        have hpow : sl2zToPSL2R (M ^ k) = upperRightHom ((6 : ℤ) : ℝ) := by
          have := congrArg (fun g : modularCommSubgroupPSL ↦ (g : PSL(2, ℝ))) heq.symm
          rw [Subgroup.coe_pow, ← hM_eq, ← map_pow] at this
          simpa [modularComm_peripheral_eq] using this
        rw [← sl2zToPSL2R_T_zpow 6] at hpow
        have hpsl : ((M : PSL(2, ℤ)) ^ k) = (_root_.ModularGroup.T : PSL(2, ℤ)) ^ (6 : ℤ) := by
          refine psl2zToPSL2R_injective ?_
          simpa [psl2zToPSL2R_mk] using hpow
        have hcomm_psl : (M : PSL(2, ℤ)) * (_root_.ModularGroup.T : PSL(2, ℤ)) ^ (6 : ℤ) =
            (_root_.ModularGroup.T : PSL(2, ℤ)) ^ (6 : ℤ) * (M : PSL(2, ℤ)) := by
          rw [← hpsl, ← pow_succ', ← pow_succ]
        have hc1 : (M : Matrix (Fin 2) (Fin 2) ℤ) *
            ((_root_.ModularGroup.T ^ (6 : ℤ) : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) =
            ((_root_.ModularGroup.T ^ (6 : ℤ) : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) * M ∨
            (M : Matrix (Fin 2) (Fin 2) ℤ) *
            ((_root_.ModularGroup.T ^ (6 : ℤ) : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) =
            -((_root_.ModularGroup.T ^ (6 : ℤ) : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) * M := by
          have hker : M * _root_.ModularGroup.T ^ (6 : ℤ) * M⁻¹ *
              (_root_.ModularGroup.T ^ (6 : ℤ))⁻¹ ∈ Subgroup.center SL(2, ℤ) := by
            refine (QuotientGroup.eq_one_iff _).mp ?_
            simp only [QuotientGroup.mk_mul, QuotientGroup.mk_inv, QuotientGroup.mk_zpow,
              hcomm_psl, mul_inv_cancel_right, mul_inv_cancel]
          rcases Matrix.SpecialLinearGroup.mem_center_iff_eq_one_or_eq_neg_one.mp hker with
              h1 | hm1
          · left
            have h' := congrArg (fun x : SL(2, ℤ) ↦ x * _root_.ModularGroup.T ^ (6 : ℤ) * M) h1
            have h'' : M * _root_.ModularGroup.T ^ (6 : ℤ) =
                _root_.ModularGroup.T ^ (6 : ℤ) * M := by simpa [mul_assoc] using h'
            exact congrArg Subtype.val h''
          · right
            have h' := congrArg (fun x : SL(2, ℤ) ↦ x * _root_.ModularGroup.T ^ (6 : ℤ) * M) hm1
            have h'' : M * _root_.ModularGroup.T ^ (6 : ℤ) =
                -(_root_.ModularGroup.T ^ (6 : ℤ)) * M := by simpa [mul_assoc] using h'
            exact congrArg Subtype.val h''
        have hT6 : ((_root_.ModularGroup.T ^ (6 : ℤ) : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) =
            !![1, 6; 0, 1] := by
          have hT := Matrix.SpecialLinearGroup.coe_mul_T_zpow (1 : SL(2, ℤ)) 6
          simpa using hT
        have hM10 : M 1 0 = 0 := by
          rcases hc1 with h | h
          · have h00 := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℤ ↦ A 0 0) h
            rw [hT6] at h00
            simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
              Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h00
            omega
          · have h10 := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℤ ↦ A 1 0) h
            have h00 := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℤ ↦ A 0 0) h
            have h11 := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℤ ↦ A 1 1) h
            rw [hT6] at h10 h00 h11
            simp only [Matrix.neg_apply, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
              Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h10 h00 h11
            have hdet := M.det_coe
            rw [Matrix.det_fin_two] at hdet
            omega
        have hM_diag : M 0 0 * M 1 1 = 1 := by
          have hdet := M.det_coe
          rw [Matrix.det_fin_two, hM10, mul_zero, sub_zero] at hdet
          exact hdet
        have hM_pm : (M 0 0 = 1 ∧ M 1 1 = 1) ∨ (M 0 0 = -1 ∧ M 1 1 = -1) :=
          Int.mul_eq_one_iff_eq_one_or_neg_one.mp hM_diag
        obtain ⟨m, hm_eq⟩ : ∃ m : ℤ, (M : PSL(2, ℤ)) =
            (_root_.ModularGroup.T : PSL(2, ℤ)) ^ m := by
          rcases hM_pm with ⟨h00, h11⟩ | ⟨h00, h11⟩
          · refine ⟨M 0 1, ?_⟩
            have hmat : M = _root_.ModularGroup.T ^ (M 0 1) := Subtype.ext <| by
              have hT := Matrix.SpecialLinearGroup.coe_mul_T_zpow (1 : SL(2, ℤ)) (M 0 1)
              rw [one_mul] at hT
              rw [hT]
              ext r c; fin_cases r <;> fin_cases c <;> simp [h00, hM10, h11]
            have hmk := congrArg (QuotientGroup.mk' (Subgroup.center SL(2, ℤ))) hmat
            simpa [QuotientGroup.mk_zpow] using hmk
          · refine ⟨-M 0 1, ?_⟩
            have hmat : -M = _root_.ModularGroup.T ^ (-M 0 1) := Subtype.ext <| by
              have hT := Matrix.SpecialLinearGroup.coe_mul_T_zpow (1 : SL(2, ℤ)) (-M 0 1)
              rw [one_mul] at hT
              rw [hT]
              ext r c; fin_cases r <;> fin_cases c <;> simp [h00, hM10, h11]
            have hmk := congrArg (QuotientGroup.mk' (Subgroup.center SL(2, ℤ))) hmat
            rw [QuotientGroup.mk'_apply, QuotientGroup.mk'_apply,
              Matrix.ProjectiveSpecialLinearGroup.mk_neg M, QuotientGroup.mk_zpow] at hmk
            exact hmk
        have hm6 : (6 : ℤ) ∣ m := by
          have hc := mem_modularCommSubgroupSL_iff.mp hM
          rw [hm_eq, map_zpow, mod6Character_T] at hc
          have h1 : (m : ZMod 6) * 5 = 0 := by
            change (Multiplicative.ofAdd (m • (5 : ZMod 6)) : Multiplicative (ZMod 6)) = 1 at hc
            simpa [zsmul_eq_mul] using hc
          have h55 : (5 : ZMod 6) * 5 = 1 := by decide
          have h2 : (m : ZMod 6) = 0 := by
            calc
              (m : ZMod 6) = (m : ZMod 6) * (5 * 5) := by rw [h55, mul_one]
              _ = ((m : ZMod 6) * 5) * 5 := by ring
              _ = 0 := by rw [h1, zero_mul]
          exact (ZMod.intCast_zmod_eq_zero_iff_dvd m 6).mp h2
        rw [hm_eq, ← zpow_natCast, ← zpow_mul] at hpsl
        have hmk6 : m * (k : ℤ) = 6 := by
          have hsub : (_root_.ModularGroup.T : PSL(2, ℤ)) ^ (m * (k : ℤ) - 6) = 1 := by
            rw [zpow_sub, hpsl, mul_inv_cancel]
          exact sub_eq_zero.mp ((TauCeti.ModularGroup.coe_T_zpow_eq_one_iff _).mp hsub)
        obtain ⟨q, rfl⟩ := hm6
        have hqk : q * (k : ℤ) = 1 := by linarith
        have hk1 : (k : ℤ) = 1 ∨ (k : ℤ) = -1 := by
          rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp hqk with ⟨_, h'⟩ | ⟨_, h'⟩
          · exact Or.inl h'
          · exact Or.inr h'
        omega
  peripheral_nonconj := fun i j hij ↦ absurd (Subsingleton.elim i j) hij
  essential_hyperbolic := fun x hx ↦ by
    let γ : modularCommSubgroupPSL := orientableOneOneEquivModularComm x
    obtain ⟨M, hM, hM_eq⟩ := γ.2
    have hgt := essential_of_modularComm_two_lt_abs_trace hx hM hM_eq
    rw [← hM_eq]
    exact (two_mul_cosh_pslTranslationLength_sl2z hgt).1
  core := Set.univ
  core_closed := isClosed_univ
  core_nonempty := univ_nonempty
  core_convex := fun _ _ _ _ _ _ _ ↦ trivial
  core_invariant := fun _ ↦ by ext z; simp
  frontier_core_eq := by simp [frontier_univ]
  peripheral_axes_simple := fun i hi ↦ by
    have h0 : i = 0 := Subsingleton.elim i 0
    subst h0; simp at hi
  peripheral_axes_disjoint := fun i j hij ↦ absurd (Subsingleton.elim i j) hij
  core_covolume_eq := by
    have : DiscreteTopology modularCommSubgroupPSL :=
      Subgroup.discreteTopology_map_sl2zToPSL2R modularCommSubgroupSL
    have : IsCancelSMul modularCommSubgroupPSL ℍ := isCancelSMul_modularCommSubgroupPSL
    have : modularCommSubgroupSL.FiniteIndex := ⟨by rw [modularCommSubgroupSL_index]; norm_num⟩
    have : HasFundamentalDomain psl2zToPSL2R.range ℍ volume :=
      ⟨_root_.ModularGroup.fdo, TauCeti.ModularGroup.isFundamentalDomain_fdo_psl2zToPSL2RRange⟩
    obtain ⟨p, hp⟩ := Subgroup.exists_isFundamentalDomain_dirichletDomain modularCommSubgroupPSL
    refine ⟨dirichletDomain modularCommSubgroupPSL p, hp, ?_⟩
    rw [inter_univ, ← hp.covolume_eq_volume]
    change covolume (modularCommSubgroupSL.map sl2zToPSL2R) ℍ volume = _
    rw [MeasureTheory.covolume_eq_index_mul_covolume
        (Subgroup.map_sl2zToPSL2R_le_range_psl2zToPSL2R modularCommSubgroupSL),
      TauCeti.ModularGroup.covolume_psl2zToPSL2RRange]
    have hrel_idx : ((modularCommSubgroupSL.map sl2zToPSL2R).subgroupOf
        psl2zToPSL2R.range).index = 6 := by
      change (modularCommSubgroupSL.map sl2zToPSL2R).relIndex psl2zToPSL2R.range = 6
      rw [Subgroup.relIndex_map_sl2zToPSL2R]
      have hwc : modularCommSubgroupSL.withCenter = modularCommSubgroupSL := by
        rw [Subgroup.withCenter_def, sup_eq_left]
        intro g hg
        rw [mem_modularCommSubgroupSL_iff]
        have htriv : (g : PSL(2, ℤ)) = 1 := (QuotientGroup.eq_one_iff g).mpr hg
        rw [htriv, map_one]
      rw [hwc, modularCommSubgroupSL_index]
    rw [hrel_idx]
    change ((6 : ℕ) : ℝ≥0∞) * ENNReal.ofReal (Real.pi / 3) =
      ENNReal.ofReal (2 * Real.pi * (2 * ((1 : ℕ) : ℝ) - 2 + ((1 : ℕ) : ℝ)))
    rw [← ENNReal.ofReal_natCast 6, ← ENNReal.ofReal_mul (by positivity)]
    congr 1; norm_num; ring
  finite_essential_length_le := fun L_bound ↦ by
    classical
    have : DiscreteTopology modularCommSubgroupPSL :=
      Subgroup.discreteTopology_map_sl2zToPSL2R modularCommSubgroupSL
    have : ProperlyDiscontinuousSMul modularCommSubgroupPSL ℍ := inferInstance
    let R : ℝ := max L_bound 0
    have hR : 0 ≤ R := le_max_right _ _
    let B₀ : ℝ := Real.sqrt 3 / 2
    have hB₀_pos : 0 < B₀ := by positivity
    let C₀ : ℝ := Real.sqrt (2 * Real.cosh R + 1)
    have : 0 < C₀ := Real.sqrt_pos.mpr (by positivity [Real.cosh_pos R])
    let K_box : Set ℍ := {z : ℍ | |z.re| ≤ 6 ∧ B₀ ≤ z.im ∧ z.im ≤ C₀}
    let L_box : Set ℍ :=
      {z : ℍ | |z.re| ≤ 6 + 2 * C₀ * Real.cosh R ∧
        B₀ / (2 * Real.cosh R) ≤ z.im ∧ z.im ≤ 2 * C₀ * Real.cosh R}
    have hK_comp : IsCompact K_box := isCompact_uhp_rect hB₀_pos
    have hL_comp : IsCompact L_box := isCompact_uhp_rect (by positivity [Real.cosh_pos R])
    have hfin_G : {γ : modularCommSubgroupPSL | (γ • K_box ∩ L_box).Nonempty}.Finite :=
      properlyDiscontinuousSMul_iff.mp inferInstance hK_comp hL_comp
    let f : modularCommSubgroupPSL → EssentialCurve 1 1 := fun γ ↦
      let x := orientableOneOneEquivModularComm.symm γ
      if hx : IsEssentialElement x then Quotient.mk (unorientedConjSetoid 1 1) ⟨x, hx⟩
      else Quotient.mk (unorientedConjSetoid 1 1) ⟨Orientable.a 1 1 0, isEssentialElement_a0_pmt⟩
    refine (hfin_G.image f).subset fun η hη ↦ ?_
    induction η using Quotient.inductionOn with | h x =>
    have hlen_le : pslTranslationLength (orientableOneOneEquivModularComm x.1 : PSL(2, ℝ)) ≤
        L_bound := hη
    let γ : modularCommSubgroupPSL := orientableOneOneEquivModularComm x.1
    obtain ⟨M, hM_mem, hM_eq⟩ := γ.2
    have hM_hyp := essential_of_modularComm_two_lt_abs_trace x.2 hM_mem hM_eq
    let M_R : SL(2, ℝ) := Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) M
    have htr_R : 2 < |(M_R : Matrix (Fin 2) (Fin 2) ℝ).trace| := by
      have hcast : (M_R : Matrix (Fin 2) (Fin 2) ℝ).trace =
          ((M : Matrix (Fin 2) (Fin 2) ℤ).trace : ℝ) := by
        simp [M_R, Matrix.trace, Fin.sum_univ_two]
      rw [hcast, ← Int.cast_abs]
      exact_mod_cast hM_hyp
    obtain ⟨σ, s, _, heq_dil⟩ := exists_eq_conj_dilation_of_two_lt_abs_trace htr_R
    have hγ_dil : (γ : PSL(2, ℝ)) = σ * ↑(dilation s) * σ⁻¹ := by
      rw [← hM_eq, sl2zToPSL2R_apply]; exact heq_dil
    let z₀ : ℍ := σ • UpperHalfPlane.I
    have hdist_z₀ : dist ((γ : PSL(2, ℝ)) • z₀) z₀ ≤ R := by
      have h1 : (γ : PSL(2, ℝ)) • z₀ = σ • (dilation s • UpperHalfPlane.I) := by
        rw [hγ_dil, mul_smul, mul_smul, inv_smul_smul, pslMk_smul]
      rw [h1, dist_smul, dist_dilation_smul_I]
      have htr_len : pslTranslationLength (γ : PSL(2, ℝ)) = |s| := by
        rw [hγ_dil, pslTranslationLength_conj, pslTranslationLength_dilation]
      exact htr_len ▸ hlen_le.trans (le_max_left _ _)
    obtain ⟨U, hU_fd⟩ := _root_.ModularGroup.exists_smul_mem_fd z₀
    let w : ℍ := U • z₀
    have hw_re : |w.re| ≤ 1 / 2 := hU_fd.2
    have hw_im : B₀ ≤ w.im := by
      have h34 := _root_.ModularGroup.three_le_four_mul_im_sq_of_mem_fd hU_fd
      have hsq : B₀ ^ 2 ≤ w.im ^ 2 := by
        rw [show B₀ ^ 2 = 3 / 4 by dsimp only [B₀]; ring_nf; rw [Real.sq_sqrt (by norm_num)]; ring]
        linarith
      exact le_of_sq_le_sq hsq w.im_pos.le
    obtain ⟨r, hr_lt, hr_mem⟩ := exists_left_shift_mem_modularCommSubgroupSL U
    let U' : SL(2, ℤ) := _root_.ModularGroup.T ^ r * U
    let u' : modularCommSubgroupPSL := ⟨sl2zToPSL2R U', Subgroup.mem_map_of_mem _ hr_mem⟩
    let γ'' : modularCommSubgroupPSL := u' * γ * u'⁻¹
    let w' : ℍ := u'.1 • z₀
    have hw'_eq : w' = (r : ℝ) +ᵥ w := by
      have hu' : u'.1 = sl2zToPSL2R (_root_.ModularGroup.T ^ (r : ℤ)) * sl2zToPSL2R U := by
        change sl2zToPSL2R (_root_.ModularGroup.T ^ r * U) = _
        rw [map_mul, zpow_natCast]
      dsimp only [w', w]
      rw [hu', mul_smul, sl2zToPSL2R_T_zpow, upperRightHom_smul, sl2zToPSL2R_smul,
        Int.cast_natCast]
    have hw'_re : |w'.re| ≤ 6 := by
      have hre : w'.re = (r : ℝ) + w.re := by
        rw [hw'_eq]; simp
      rw [hre]
      have hr5 : (r : ℝ) ≤ 5 := by exact_mod_cast Nat.le_of_lt_succ hr_lt
      have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
      have := abs_add_le (r : ℝ) w.re
      rw [abs_of_nonneg hr0] at this
      linarith
    have hw'_im_ge : B₀ ≤ w'.im := by
      have him : w'.im = w.im := by
        rw [hw'_eq]; simp
      linarith
    let M'' : SL(2, ℤ) := U' * M * U'⁻¹
    have hM''_eq : sl2zToPSL2R M'' = (γ'' : PSL(2, ℝ)) := by
      change sl2zToPSL2R (U' * M * U'⁻¹) = u'.1 * (γ : PSL(2, ℝ)) * u'.1⁻¹
      rw [map_mul, map_mul, map_inv, hM_eq]
    have hM''_tr : (M'' : Matrix (Fin 2) (Fin 2) ℤ).trace =
        (M : Matrix (Fin 2) (Fin 2) ℤ).trace := by
      have h1 : (M'' : Matrix (Fin 2) (Fin 2) ℤ) =
          (U' : Matrix (Fin 2) (Fin 2) ℤ) * (M : Matrix (Fin 2) (Fin 2) ℤ) *
            ((U'⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) := rfl
      have hinv : ((U'⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) *
          (U' : Matrix (Fin 2) (Fin 2) ℤ) = 1 := by
        rw [← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel, Matrix.SpecialLinearGroup.coe_one]
      rw [h1, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hinv, one_mul]
    have hM''_10_ne : M'' 1 0 ≠ 0 := by
      intro h0
      have hdet := M''.det_coe
      rw [Matrix.det_fin_two, h0, mul_zero, sub_zero] at hdet
      have hpm : (M'' 0 0 = 1 ∧ M'' 1 1 = 1) ∨ (M'' 0 0 = -1 ∧ M'' 1 1 = -1) :=
        Int.mul_eq_one_iff_eq_one_or_neg_one.mp hdet
      have htr2 : |(M'' : Matrix (Fin 2) (Fin 2) ℤ).trace| ≤ 2 := by
        have htr_sum : (M'' : Matrix (Fin 2) (Fin 2) ℤ).trace = M'' 0 0 + M'' 1 1 := by
          simp [Matrix.trace, Fin.sum_univ_two]
        rw [htr_sum]
        rcases hpm with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] <;> decide
      rw [hM''_tr] at htr2
      omega
    let z' : ℍ := γ'' • w'
    have hdist_z' : dist z' w' ≤ R := by
      have h1 : (γ'' : PSL(2, ℝ)) • w' = u'.1 • ((γ : PSL(2, ℝ)) • z₀) := by
        change (u'.1 * (γ : PSL(2, ℝ)) * u'.1⁻¹) • (u'.1 • z₀) = _
        rw [mul_smul, mul_smul, inv_smul_smul]
      change dist ((γ'' : PSL(2, ℝ)) • w') w' ≤ R
      rw [h1, dist_smul]
      exact hdist_z₀
    have hz'_im_le : z'.im ≤ 1 / w'.im := by
      let M''_R : SL(2, ℝ) := Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) M''
      have hz'_eq : z' = M''_R • w' := by
        change (γ'' : PSL(2, ℝ)) • w' = _
        rw [← hM''_eq, sl2zToPSL2R_apply, pslMk_smul]
      rw [hz'_eq, MulAction.compHom_smul_def, UpperHalfPlane.im_smul_eq_div_normSq,
        det_mapGL, Units.val_one, abs_one, one_mul]
      have hdenom : w'.im ^ 2 ≤ Complex.normSq (denom (mapGL ℝ M''_R) (w' : ℂ)) := by
        have him : (denom (mapGL ℝ M''_R) (w' : ℂ)).im =
            ((M'' 1 0 : ℤ) : ℝ) * w'.im := by
          simp [denom, M''_R, Complex.mul_im]
        have hnsq : (denom (mapGL ℝ M''_R) (w' : ℂ)).im ^ 2 ≤
            Complex.normSq (denom (mapGL ℝ M''_R) (w' : ℂ)) := by
          rw [Complex.normSq_apply, ← sq, ← sq]
          exact le_add_of_nonneg_left (sq_nonneg _)
        have habs : (1 : ℝ) ≤ |((M'' 1 0 : ℤ) : ℝ)| := by
          have : (1 : ℤ) ≤ |M'' 1 0| := Int.one_le_abs hM''_10_ne
          exact_mod_cast this
        have hsq_le : w'.im ^ 2 ≤ (((M'' 1 0 : ℤ) : ℝ) * w'.im) ^ 2 := by
          have hmul : w'.im ≤ |((M'' 1 0 : ℤ) : ℝ)| * w'.im :=
            le_mul_of_one_le_left w'.im_pos.le habs
          rw [mul_pow, ← sq_abs ((M'' 1 0 : ℤ) : ℝ)]
          nlinarith [w'.im_pos]
        rw [him] at hnsq
        exact hsq_le.trans hnsq
      have hdiv := div_le_div_of_nonneg_left w'.im_pos.le (sq_pos_of_pos w'.im_pos) hdenom
      rw [sq, div_mul_cancel_left₀ w'.im_pos.ne'] at hdiv
      rw [one_div]
      exact hdiv
    have hcosh_le : ((z'.re - w'.re) ^ 2 + z'.im ^ 2 + w'.im ^ 2) / (2 * z'.im * w'.im) ≤
        Real.cosh R := by
      rw [← UpperHalfPlane.cosh_dist' z' w']
      exact Real.cosh_le_cosh.mpr (by simpa [abs_of_nonneg dist_nonneg, abs_of_nonneg hR] using
        hdist_z')
    have hcosh_mul : (z'.re - w'.re) ^ 2 + z'.im ^ 2 + w'.im ^ 2 ≤
        2 * z'.im * w'.im * Real.cosh R := by
      rw [div_le_iff₀ (by positivity [z'.im_pos, w'.im_pos])] at hcosh_le
      linarith
    have hw'_im_le : w'.im ≤ C₀ := by
      have : w'.im ^ 2 ≤ 2 * z'.im * w'.im * Real.cosh R := by
        nlinarith [sq_nonneg (z'.re - w'.re), sq_nonneg z'.im]
      have hzw : z'.im * w'.im ≤ 1 := by
        calc
          z'.im * w'.im ≤ (1 / w'.im) * w'.im := mul_le_mul_of_nonneg_right hz'_im_le w'.im_pos.le
          _ = 1 := one_div_mul_cancel w'.im_pos.ne'
      have hsq2 : w'.im ^ 2 ≤ 2 * Real.cosh R := by
        nlinarith [Real.cosh_pos R]
      have hsq3 : w'.im ^ 2 ≤ C₀ ^ 2 := by
        rw [show C₀ ^ 2 = 2 * Real.cosh R + 1 by exact Real.sq_sqrt (by positivity)]
        linarith
      exact le_of_sq_le_sq hsq3 (by positivity)
    have hw'_K : w' ∈ K_box := ⟨hw'_re, hw'_im_ge, hw'_im_le⟩
    have hz'_L : z' ∈ L_box := by
      have hz'_ge : B₀ / (2 * Real.cosh R) ≤ z'.im := by
        rw [div_le_iff₀ (by positivity [Real.cosh_pos R])]
        have : w'.im ^ 2 ≤ 2 * z'.im * w'.im * Real.cosh R := by
          nlinarith [sq_nonneg (z'.re - w'.re), sq_nonneg z'.im]
        have h2 : w'.im ≤ 2 * z'.im * Real.cosh R := by nlinarith [w'.im_pos]
        linarith
      have hz'_le : z'.im ≤ 2 * C₀ * Real.cosh R := by
        have : z'.im ^ 2 ≤ 2 * z'.im * w'.im * Real.cosh R := by
          nlinarith [sq_nonneg (z'.re - w'.re), sq_nonneg w'.im]
        have h2 : z'.im ≤ 2 * w'.im * Real.cosh R := by nlinarith [z'.im_pos]
        nlinarith [Real.cosh_pos R]
      have hz'_re : |z'.re| ≤ 6 + 2 * C₀ * Real.cosh R := by
        have : (z'.re - w'.re) ^ 2 ≤ 2 * z'.im * w'.im * Real.cosh R := by
          nlinarith [sq_nonneg z'.im, sq_nonneg w'.im]
        have h2 : (z'.re - w'.re) ^ 2 ≤ (2 * C₀ * Real.cosh R) ^ 2 := by
          have hmul : 2 * z'.im * w'.im * Real.cosh R ≤
              2 * (2 * C₀ * Real.cosh R) * C₀ * Real.cosh R := by
            gcongr
          nlinarith [Real.cosh_pos R]
        have hdiff : |z'.re - w'.re| ≤ 2 * C₀ * Real.cosh R :=
          abs_le.mpr (abs_le_of_sq_le_sq' h2 (by positivity))
        have heq_re : z'.re = (z'.re - w'.re) + w'.re := by ring
        calc
          |z'.re| = |(z'.re - w'.re) + w'.re| := congrArg abs heq_re
          _ ≤ |z'.re - w'.re| + |w'.re| := abs_add_le _ _
          _ ≤ 2 * C₀ * Real.cosh R + 6 := add_le_add hdiff hw'_re
          _ = 6 + 2 * C₀ * Real.cosh R := add_comm _ _
      exact ⟨hz'_re, hz'_ge, hz'_le⟩
    have hγ''_mem : γ'' ∈ {γ : modularCommSubgroupPSL | (γ • K_box ∩ L_box).Nonempty} :=
      ⟨z', ⟨w', hw'_K, rfl⟩, hz'_L⟩
    refine ⟨γ'', hγ''_mem, ?_⟩
    let h_el : Orientable 1 1 := orientableOneOneEquivModularComm.symm u'
    let x'' : Orientable 1 1 := orientableOneOneEquivModularComm.symm γ''
    have hx''_eq : x'' = h_el * x.1 * h_el⁻¹ := by
      dsimp only [x'', γ'', h_el, γ]
      simp only [map_mul, map_inv, MulEquiv.symm_apply_apply]
    have hx''_ess : IsEssentialElement x'' := by
      refine ⟨fun h1 ↦ x.2.1 ?_, fun ⟨i, k, a, ha⟩ ↦ x.2.2 ⟨i, k, h_el⁻¹ * a, ?_⟩⟩
      · rw [hx''_eq] at h1
        have := congrArg (fun t ↦ h_el⁻¹ * t * h_el) h1
        simpa [mul_assoc] using this
      · rw [hx''_eq] at ha
        have := congrArg (fun t ↦ h_el⁻¹ * t * h_el) ha
        simpa [mul_assoc] using this
    have hf_eq : f γ'' = Quotient.mk (unorientedConjSetoid 1 1) ⟨x'', hx''_ess⟩ :=
      dite_eq_left hx''_ess
    rw [hf_eq]
    refine Quotient.sound (s := unorientedConjSetoid 1 1) ⟨h_el⁻¹, Or.inl ?_⟩
    dsimp only
    rw [hx''_eq]; group

/-- Image of the first handle generator `a₀` of `puncturedModularTorus` in `PSL(2, ℝ)`. -/
theorem puncturedModularTorus_a :
    (puncturedModularTorus.marking (Orientable.a 1 1 0) : PSL(2, ℝ)) =
      sl2zToPSL2R ⟨!![1, 1; 1, 2], by decide⟩ :=
  orientableOneOneEquivModularComm_a

/-- Image of the second handle generator `b₀` of `puncturedModularTorus` in `PSL(2, ℝ)`. -/
theorem puncturedModularTorus_b :
    (puncturedModularTorus.marking (Orientable.b 1 1 0) : PSL(2, ℝ)) =
      sl2zToPSL2R ⟨!![1, -1; -1, 2], by decide⟩ :=
  orientableOneOneEquivModularComm_b

end PaperLib.WeilPetersson
