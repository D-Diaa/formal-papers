/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Field.ZMod
public import PaperLib.NumberTheory.Iwasawa.SouleChernTower.CyclicTorusKunneth
public import PaperLib.NumberTheory.Iwasawa.SouleChernTower.SolomonPartitionBound
public import PaperLib.NumberTheory.Iwasawa.SouleChernTower.TorusWeylCohomology

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import PaperLib.NumberTheory.Iwasawa.SouleChernTower.TorusKunnethBase

/-!
# Pure Torus Künneth Ring, Graded-Commutative Weyl Action, and Mod-`2` Cyclic Cup-Square

Establishes the pure torus Künneth equivalence, the Koszul graded-commutative Weyl `S_N`-action
on Künneth polynomials, and the mod-`2` cyclic cup-square identity under standard Lean axioms
(`[propext, Classical.choice, Quot.sound]`):

1. **Pure Torus Künneth Equivalence**:
   * `torusKunnethEquiv`: iterated Künneth isomorphism
     `(DegTuple N d → k) ≃ₗ[k] H^d(Fin N → C, k)` for any finite cyclic group `C = ⟨g⟩` with
     `(Nat.card C : k) = 0`, mapping basis vectors `Pi.single e 1` to the ordered cup-product
     monomials `torusOrderedClass k g hg hcard N e.1`.
2. **Graded-Commutative Weyl Action**:
   * `cohomologyRingMap_permTorusHom_torusOrderedClass`: exact Koszul sign law for `permTorusHom`
     acting on `torusOrderedClass`, yielding orbit-determination, swap-antisymmetry on
     `firstKFinset N k`, and swap-symmetry on its complement for every Weyl-invariant class
     (`polyOf_weyl_properties`).
3. **Mod-`2` Cyclic Cup-Square & Multiplication Additivity**:
   * `trivialCup_cyclicGenOne_self_mod_two`: `u ⌣ u = ((Nat.card C / 2 : ℕ) : ZMod 2) • t` for
     every finite cyclic group `C` of even order (`u^2 = 0` when `4 ∣ |C|`, `u^2 = t` when
     `|C| ≡ 2 mod 4`).
   * `map_mul_cyclicGenOne`: `mul^*(u) = pr₁^*(u) + pr₂^*(u)` over any commutative ring `k` with
     `(Nat.card C : k) = 0`.
   * `cohomologyRing_mul_comm_mod_two`: commutativity of `CohomologyRing (ZMod 2) G`.

## References

* D. Quillen, *On the cohomology and K-theory of the general linear groups over a finite field*,
  Ann. of Math. (2) **96** (1972), 552–586, Sections 5–9.
-/

public noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory Rep groupCohomology MvPolynomial
open Rep.FiniteCyclicGroup
open TauCeti (cyclicLog pow_cyclicLog cyclicLog_lt cyclicLog_pow cyclicLog_mul)
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.CyclicCohomologyRing
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.CyclicTorusKunneth
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.TorusKunnethBase
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.TorusWeylCohomology
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.SolomonPartitionBound
open scoped BigOperators

namespace PaperLib.NumberTheory.Iwasawa.SouleChernTower.TorusWeylKunneth

/-! ### 1. Pure Torus Künneth Equivalence and Ordered Cup Monomials -/

section PureTorusKunneth

/-- Coordinate splitting isomorphism `(Fin (N + 1) → C) ≃* C × (Fin N → C)`
(`\label{def:sct-twk-kunneth}`). -/
@[expose] def torusSplitEquiv (C : Type u) [Group C] (N : ℕ) :
    (Fin (N + 1) → C) ≃* C × (Fin N → C) where
  toFun u := (u 0, fun i ↦ u i.succ)
  invFun p := Fin.cons p.1 p.2
  left_inv u := funext fun i ↦ by cases i using Fin.cases <;> rfl
  right_inv p := Prod.ext rfl (funext fun _ ↦ rfl)
  map_mul' _ _ := rfl

/-- Degree-tuple splitting equivalence `Σ p : Fin (d + 1), DegTuple N (d - p) ≃ DegTuple (N + 1) d`
(`\label{def:sct-twk-kunneth}`). -/
private def degTupleSplitEquiv (N d : ℕ) :
    (Σ p : Fin (d + 1), DegTuple N (d - p.val)) ≃ DegTuple (N + 1) d where
  toFun pe := ⟨Fin.cons pe.1.val pe.2.1, by
    rw [Fin.sum_univ_succ, Fin.cons_zero]
    simp only [Fin.cons_succ]
    have h1 := pe.2.2
    have h2 := pe.1.isLt
    omega⟩
  invFun e :=
    ⟨⟨e.1 0, by
      have h := Finset.single_le_sum (f := e.1) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ 0)
      rw [e.2] at h; omega⟩,
     ⟨fun i ↦ e.1 i.succ, by
      have h := e.2
      rw [Fin.sum_univ_succ] at h
      dsimp only
      omega⟩⟩
  left_inv := fun ⟨p, e⟩ ↦ Sigma.ext (Fin.ext rfl) (heq_of_eq (Subtype.ext (funext fun _ ↦ rfl)))
  right_inv e := Subtype.ext <| funext fun i ↦ by cases i using Fin.cases <;> rfl

/-- Ordered cup-product monomial `∏_{i=0}^{N-1} pr_i^*(γ_{e_i})` in `CohomologyRing k (Fin N → C)`
(`\label{def:sct-twk-kunneth}`). -/
@[expose] def torusOrderedClass (k : Type u) {C : Type u} [CommRing k] [CommGroup C] [Fintype C]
    (g : C) (hg : ∀ x, x ∈ Subgroup.zpowers g) (hcard : (Nat.card C : k) = 0)
    (N : ℕ) (e : Fin N → ℕ) : CohomologyRing k (Fin N → C) :=
  ((List.finRange N).map fun i ↦
    cohomologyRingMap (k := k) (Pi.evalMonoidHom (fun _ ↦ C) i)
      (DirectSum.of (fun m ↦ (groupCohomology (Rep.trivial k C k) m : Type u)) (e i)
        (cyclicGen k g hg hcard (e i)))).prod

@[simp] theorem torusOrderedClass_zero (k : Type u) {C : Type u} [CommRing k] [CommGroup C]
    [Fintype C] (g : C) (hg : ∀ x, x ∈ Subgroup.zpowers g) (hcard : (Nat.card C : k) = 0)
    (e : Fin 0 → ℕ) : torusOrderedClass k g hg hcard 0 e = 1 := by
  simp [torusOrderedClass]

theorem torusOrderedClass_eq_prod (k : Type u) {C : Type u} [CommRing k] [CommGroup C] [Fintype C]
    (g : C) (hg : ∀ x, x ∈ Subgroup.zpowers g) (hcard : (Nat.card C : k) = 0)
    (N : ℕ) (e : Fin N → ℕ) :
    torusOrderedClass k g hg hcard N e =
      ((List.finRange N).map fun i ↦
        cohomologyRingMap (k := k) (Pi.evalMonoidHom (fun _ ↦ C) i)
          (DirectSum.of (fun m ↦ (groupCohomology (Rep.trivial k C k) m : Type u)) (e i)
            (cyclicGen k g hg hcard (e i)))).prod := rfl

theorem torusOrderedClass_two (k : Type u) {C : Type u} [CommRing k] [CommGroup C] [Fintype C]
    (g : C) (hg : ∀ x, x ∈ Subgroup.zpowers g) (hcard : (Nat.card C : k) = 0) (e : Fin 2 → ℕ) :
    torusOrderedClass k g hg hcard 2 e =
      cohomologyRingMap (k := k) (Pi.evalMonoidHom (fun _ ↦ C) (0 : Fin 2))
        (DirectSum.of (fun m ↦ (groupCohomology (Rep.trivial k C k) m : Type u)) (e 0)
          (cyclicGen k g hg hcard (e 0))) *
      cohomologyRingMap (k := k) (Pi.evalMonoidHom (fun _ ↦ C) (1 : Fin 2))
        (DirectSum.of (fun m ↦ (groupCohomology (Rep.trivial k C k) m : Type u)) (e 1)
          (cyclicGen k g hg hcard (e 1))) := by
  simp [torusOrderedClass, List.finRange_succ]

/-- **Pure Torus Iterated Künneth Isomorphism**:
`(DegTuple N d → k) ≃ₗ[k] H^d(Fin N → C, k)` for any finite cyclic group `C = ⟨g⟩` with
`(Nat.card C : k) = 0` (`\label{thm:sct-twk-kunneth}`). -/
def torusKunnethEquiv (k : Type u) {C : Type u} [CommRing k] [CommGroup C] [Fintype C]
    (g : C) (hg : ∀ x, x ∈ Subgroup.zpowers g) (hcard : (Nat.card C : k) = 0) :
    ∀ (N d : ℕ), (DegTuple N d → k) ≃ₗ[k]
      groupCohomology (Rep.trivial k (Fin N → C) k) d
  | 0, 0 =>
    let e0 : (DegTuple 0 0 → k) ≃ₗ[k] k :=
      { toFun := fun f ↦ f ⟨Fin.elim0, rfl⟩
        invFun := fun r _ ↦ r
        left_inv := fun f ↦ funext fun ⟨_, _⟩ ↦
          congrArg f (Subtype.ext (funext fun i ↦ Fin.elim0 i))
        right_inv := fun _ ↦ rfl
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    e0.trans (H0IsoOfIsTrivial (Rep.trivial k (Fin 0 → C) k)).symm.toLinearEquiv
  | 0, d + 1 =>
    let ePUnit : (Fin 0 → C) ≃* PUnit.{u + 1} :=
      { toFun := fun _ ↦ PUnit.unit
        invFun := fun _ i ↦ Fin.elim0 i
        left_inv := fun _ ↦ funext fun i ↦ Fin.elim0 i
        right_inv := fun _ ↦ rfl
        map_mul' := fun _ _ ↦ rfl }
    let iso0 := groupCohomology.mapIso (A := Rep.trivial k PUnit.{u + 1} k)
      (B := Rep.trivial k (Fin 0 → C) k) ePUnit (LinearEquiv.refl k k) (fun _ ↦ rfl) (d + 1)
    have hsub1 : Subsingleton (DegTuple 0 (d + 1) → k) :=
      ⟨fun _ _ ↦ funext fun e ↦ absurd e.2 (by simp)⟩
    have hsubP : Subsingleton (groupCohomology (Rep.trivial k PUnit.{u + 1} k) (d + 1)) :=
      subsingleton_groupCohomology_punit k d
    have hsub2 : Subsingleton (groupCohomology (Rep.trivial k (Fin 0 → C) k) (d + 1)) :=
      ⟨fun x y ↦ iso0.toLinearEquiv.injective (@Subsingleton.elim _ hsubP _ _)⟩
    { toFun := fun _ ↦ 0
      invFun := fun _ ↦ 0
      left_inv := fun _ ↦ @Subsingleton.elim _ hsub1 _ _
      right_inv := fun _ ↦ @Subsingleton.elim _ hsub2 _ _
      map_add' := fun _ _ ↦ (add_zero 0).symm
      map_smul' := fun _ _ ↦ (smul_zero _).symm }
  | N + 1, d =>
    let eSplit := torusSplitEquiv C N
    let isoSplit := groupCohomology.mapIso
      (A := Rep.trivial k (C × (Fin N → C)) k)
      (B := Rep.trivial k (Fin (N + 1) → C) k)
      eSplit (LinearEquiv.refl k k) (fun _ ↦ rfl) d
    let eDom : (DegTuple (N + 1) d → k) ≃ₗ[k]
        (∀ p : Fin (d + 1), DegTuple N (d - p.val) → k) :=
      (LinearEquiv.funCongrLeft k k (degTupleSplitEquiv N d)).trans
        { toFun := fun f p e ↦ f ⟨p, e⟩
          invFun := fun f pe ↦ f pe.1 pe.2
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
    let eIH : (∀ p : Fin (d + 1), DegTuple N (d - p.val) → k) ≃ₗ[k]
        (∀ p : Fin (d + 1), groupCohomology (Rep.trivial k (Fin N → C) k) (d - p.val)) :=
      LinearEquiv.piCongrRight fun p ↦ torusKunnethEquiv k g hg hcard N (d - p.val)
    (eDom.trans (eIH.trans (cyclicProdKunnethEquiv k g hg (Fin N → C) hcard d))).trans
      isoSplit.symm.toLinearEquiv

private lemma directSum_of_trivialCup_eq' {k G : Type u} [CommRing k] [Group G]
    {p q d : ℕ} (h : p + q = d) (x : groupCohomology (Rep.trivial k G k) p)
    (y : groupCohomology (Rep.trivial k G k) q) :
    DirectSum.of (fun m ↦ (groupCohomology (Rep.trivial k G k) m : Type u)) d
      (trivialCup k G p q d h x y) =
    DirectSum.of (fun m ↦ (groupCohomology (Rep.trivial k G k) m : Type u)) (p + q)
      (trivialCup k G p q (p + q) rfl x y) := by
  subst h; rfl

/-- Evaluation of `torusKunnethEquiv` on a single basis vector `Pi.single e 1` recovers
`torusOrderedClass k g hg hcard N e.1` in `CohomologyRing` (`\label{thm:sct-twk-kunneth}`). -/
theorem of_torusKunnethEquiv_single (k : Type u) {C : Type u} [CommRing k] [CommGroup C]
    [Fintype C] (g : C) (hg : ∀ x, x ∈ Subgroup.zpowers g) (hcard : (Nat.card C : k) = 0) :
    ∀ (N d : ℕ) (e : DegTuple N d),
      DirectSum.of (fun m ↦ (groupCohomology (Rep.trivial k (Fin N → C) k) m : Type u)) d
        (torusKunnethEquiv k g hg hcard N d (Pi.single e 1)) =
        torusOrderedClass k g hg hcard N e.1 := by
  intro N
  induction N with
  | zero =>
    intro d e
    cases d with
    | zero =>
      have he : e = ⟨Fin.elim0, rfl⟩ := Subtype.ext (funext fun i ↦ Fin.elim0 i)
      subst he
      simp only [torusKunnethEquiv, torusOrderedClass, List.finRange_zero, List.map_nil,
        List.prod_nil, LinearEquiv.trans_apply, LinearEquiv.coe_mk, LinearMap.coe_mk,
        AddHom.coe_mk, Pi.single_eq_same]
      rfl
    | succ d => exact absurd e.2 (by simp)
  | succ N ih =>
    intro d e
    set p : Fin (d + 1) := (degTupleSplitEquiv N d).symm e |>.1
    set e' : DegTuple N (d - p.val) := (degTupleSplitEquiv N d).symm e |>.2
    have he_eq : e = degTupleSplitEquiv N d ⟨p, e'⟩ :=
      ((degTupleSplitEquiv N d).apply_symm_apply e).symm
    let eSplit := torusSplitEquiv C N
    let isoSplit := groupCohomology.mapIso
      (A := Rep.trivial k (C × (Fin N → C)) k)
      (B := Rep.trivial k (Fin (N + 1) → C) k)
      eSplit (LinearEquiv.refl k k) (fun _ ↦ rfl) d
    have hiso_eq : isoSplit.inv =
        groupCohomology.map eSplit.toMonoidHom (𝟙 (Rep.trivial k (Fin (N + 1) → C) k)) d :=
      groupCohomology.map_congr rfl (LinearMap.ext fun _ ↦ rfl) d
    have hstep : torusKunnethEquiv k g hg hcard (N + 1) d (Pi.single e 1) =
        groupCohomology.map eSplit.toMonoidHom (𝟙 (Rep.trivial k (Fin (N + 1) → C) k)) d
          (trivialCup k (C × (Fin N → C)) p.val (d - p.val) d (by omega)
            (groupCohomology.map (MonoidHom.fst C (Fin N → C))
              (resTrivialSelf k (MonoidHom.fst C (Fin N → C))) p.val
              (cyclicGen k g hg hcard p.val))
            (groupCohomology.map (MonoidHom.snd C (Fin N → C))
              (resTrivialSelf k (MonoidHom.snd C (Fin N → C))) (d - p.val)
              (torusKunnethEquiv k g hg hcard N (d - p.val) (Pi.single e' 1)))) := by
      change isoSplit.inv (cyclicProdKunnethEquiv k g hg (Fin N → C) hcard d
        (fun q ↦ torusKunnethEquiv k g hg hcard N (d - q.val)
          (fun f ↦ Pi.single (M := fun _ : DegTuple (N + 1) d ↦ k) e (1 : k)
            (degTupleSplitEquiv N d ⟨q, f⟩)))) = _
      rw [hiso_eq, cyclicProdKunnethEquiv_apply]
      congr 1
      refine Finset.sum_eq_single p (fun q _ hqp ↦ ?_) (fun hm ↦ absurd (Finset.mem_univ _) hm)
        |>.trans ?_
      · have hzero : (fun f : DegTuple N (d - q.val) ↦
            Pi.single (M := fun _ : DegTuple (N + 1) d ↦ k) e (1 : k)
              (degTupleSplitEquiv N d ⟨q, f⟩)) = 0 := by
          funext f
          refine Pi.single_eq_of_ne (fun heq ↦ hqp ?_) _
          exact congrArg Sigma.fst ((degTupleSplitEquiv N d).injective (heq.trans he_eq))
        rw [hzero, map_zero, map_zero, map_zero]
      · congr 2; congr 1
        funext f
        by_cases hf : f = e'
        · subst hf; rw [← he_eq, Pi.single_eq_same, Pi.single_eq_same]
        · rw [Pi.single_eq_of_ne hf]
          refine Pi.single_eq_of_ne (fun heq ↦ hf ?_) _
          have h1 := (degTupleSplitEquiv N d).injective (heq.trans he_eq)
          exact eq_of_heq (Sigma.ext_iff.mp h1).2
    rw [hstep, ← cohomologyRingMap_of eSplit.toMonoidHom d]
    have hcup_of : DirectSum.of (fun m ↦ (groupCohomology
          (Rep.trivial k (C × (Fin N → C)) k) m : Type u)) d
        (trivialCup k (C × (Fin N → C)) p.val (d - p.val) d (by omega)
          (groupCohomology.map (MonoidHom.fst C (Fin N → C))
            (resTrivialSelf k (MonoidHom.fst C (Fin N → C))) p.val
            (cyclicGen k g hg hcard p.val))
          (groupCohomology.map (MonoidHom.snd C (Fin N → C))
            (resTrivialSelf k (MonoidHom.snd C (Fin N → C))) (d - p.val)
            (torusKunnethEquiv k g hg hcard N (d - p.val) (Pi.single e' 1)))) =
        cohomologyRingMap (k := k) (MonoidHom.fst C (Fin N → C))
          (DirectSum.of (fun m ↦ (groupCohomology (Rep.trivial k C k) m : Type u)) p.val
            (cyclicGen k g hg hcard p.val)) *
        cohomologyRingMap (k := k) (MonoidHom.snd C (Fin N → C))
          (DirectSum.of (fun m ↦ (groupCohomology (Rep.trivial k (Fin N → C) k) m : Type u))
            (d - p.val)
            (torusKunnethEquiv k g hg hcard N (d - p.val) (Pi.single e' 1))) := by
      rw [cohomologyRingMap_of, cohomologyRingMap_of, DirectSum.of_mul_of]
      have hres1 : resTrivialSelf k (MonoidHom.fst C (Fin N → C)) = 𝟙 _ :=
        Rep.hom_ext <| Representation.IntertwiningMap.ext <| LinearMap.ext fun _ ↦ rfl
      have hres2 : resTrivialSelf k (MonoidHom.snd C (Fin N → C)) = 𝟙 _ :=
        Rep.hom_ext <| Representation.IntertwiningMap.ext <| LinearMap.ext fun _ ↦ rfl
      rw [hres1, hres2]
      exact directSum_of_trivialCup_eq' (Nat.add_sub_of_le (Nat.le_of_lt_succ p.isLt)) _ _
    rw [hcup_of, map_mul, ih (d - p.val) e',
      ← AlgHom.comp_apply, ← cohomologyRingMap_comp, ← AlgHom.comp_apply, ← cohomologyRingMap_comp]
    have hfst : (MonoidHom.fst C (Fin N → C)).comp eSplit.toMonoidHom =
        Pi.evalMonoidHom (fun _ ↦ C) (0 : Fin (N + 1)) := MonoidHom.ext fun _ ↦ rfl
    rw [hfst]
    simp only [torusOrderedClass, List.finRange_succ, List.map_cons, List.prod_cons,
      List.map_map, map_list_prod]
    congr 1; congr 1
    refine List.map_congr_left fun i _ ↦ ?_
    change cohomologyRingMap (k := k)
        ((MonoidHom.snd C (Fin N → C)).comp eSplit.toMonoidHom)
        (cohomologyRingMap (k := k) (Pi.evalMonoidHom (fun _ ↦ C) i) _) = _
    rw [← AlgHom.comp_apply, ← cohomologyRingMap_comp]
    have hcoord : (Pi.evalMonoidHom (fun _ ↦ C) i).comp
        ((MonoidHom.snd C (Fin N → C)).comp eSplit.toMonoidHom) =
        Pi.evalMonoidHom (fun _ ↦ C) i.succ := MonoidHom.ext fun _ ↦ rfl
    rw [hcoord]; rfl

/-- Full expansion of `torusKunnethEquiv` in `CohomologyRing` (`\label{thm:sct-twk-kunneth}`). -/
theorem of_torusKunnethEquiv (k : Type u) {C : Type u} [CommRing k] [CommGroup C] [Fintype C]
    (g : C) (hg : ∀ x, x ∈ Subgroup.zpowers g) (hcard : (Nat.card C : k) = 0)
    (N d : ℕ) (v : DegTuple N d → k) :
    DirectSum.of (fun m ↦ (groupCohomology (Rep.trivial k (Fin N → C) k) m : Type u)) d
      (torusKunnethEquiv k g hg hcard N d v) =
      ∑ e : DegTuple N d, v e • torusOrderedClass k g hg hcard N e.1 := by
  classical
  have hv : v = ∑ e : DegTuple N d, v e • Pi.single e (1 : k) := by
    funext e; simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hv]
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [map_smul, DirectSum.of_smul, of_torusKunnethEquiv_single]

end PureTorusKunneth

/-! ### 2. Graded-Commutative Weyl Action on `torusOrderedClass` and `polyOf` -/

section WeylAction

/-- Number of odd-degree inversions of `π : Equiv.Perm (Fin N)` with respect to degrees `e`
(`\label{def:sct-twk-weyl}`). -/
@[expose] def oddInvCount {N : ℕ} (e : Fin N → ℕ) (π : Equiv.Perm (Fin N)) : ℕ :=
  ((Finset.univ : Finset (Fin N × Fin N)).filter
    fun p ↦ p.1 < p.2 ∧ π p.2 < π p.1 ∧ Odd (e p.1) ∧ Odd (e p.2)).card

private lemma invCount_eq_zero_imp_eq_one {N : ℕ} (π : Equiv.Perm (Fin N))
    (h0 : ∀ i j : Fin N, i < j → ¬ π j < π i) : π = 1 := by
  cases N with
  | zero => exact Equiv.ext fun i ↦ Fin.elim0 i
  | succ M =>
    have hmono : StrictMono π := fun i j hij ↦
      lt_of_le_of_ne (not_lt.1 (h0 i j hij)) (π.injective.ne (ne_of_lt hij))
    have hge : ∀ i : Fin (M + 1), i.val ≤ (π i).val := by
      intro i
      induction i using Fin.induction with
      | zero => exact Nat.zero_le _
      | succ j ih =>
        have hlt : (π j.castSucc).val < (π j.succ).val := hmono Fin.castSucc_lt_succ
        rw [Fin.val_castSucc] at ih
        change j.val + 1 ≤ (π j.succ).val; omega
    have hsum : ∑ i : Fin (M + 1), (π i).val = ∑ i : Fin (M + 1), i.val :=
      Equiv.sum_comp π (fun i : Fin (M + 1) ↦ i.val)
    apply Equiv.ext; intro i
    by_contra hne
    have hlt : i.val < (π i).val := lt_of_le_of_ne (hge i) (fun h ↦ hne (Fin.ext h.symm))
    have hgt : ∑ j : Fin (M + 1), j.val < ∑ j : Fin (M + 1), (π j).val :=
      Finset.sum_lt_sum (fun j _ ↦ hge j) ⟨i, Finset.mem_univ i, hlt⟩
    omega

private lemma exists_adj_descent {N : ℕ} (π : Equiv.Perm (Fin N)) (h : π ≠ 1) :
    ∃ (i : ℕ) (hi : i + 1 < N), π ⟨i + 1, hi⟩ < π ⟨i, by omega⟩ := by
  by_contra hno
  push Not at hno
  apply h
  refine invCount_eq_zero_imp_eq_one π fun a b hab ↦ ?_
  have hstep : ∀ d : ℕ, ∀ (a' : ℕ) (ha : a' + d < N),
      π ⟨a', by omega⟩ ≤ π ⟨a' + d, ha⟩ := by
    intro d
    induction d with
    | zero => intro a' ha; exact le_rfl
    | succ d ih =>
      intro a' ha
      have h1 := ih a' (by omega)
      have h2 := hno (a' + d) ha
      exact le_trans h1 h2
  have hle := hstep (b.val - a.val) a.val (by omega)
  have hb : (⟨a.val + (b.val - a.val), by omega⟩ : Fin N) = b := Fin.ext (by dsimp; omega)
  rw [hb] at hle
  exact not_lt.2 hle

private lemma list_prod_swap_adj {k G : Type u} [CommRing k] [Group G] {N : ℕ}
    (deg : Fin N → ℕ)
    (val : ∀ i : Fin N, groupCohomology (Rep.trivial k G k) (deg i))
    (i : ℕ) (hi : i + 1 < N) (π : Equiv.Perm (Fin N)) :
    let i0 : Fin N := ⟨i, by omega⟩
    let i1 : Fin N := ⟨i + 1, hi⟩
    let s : Equiv.Perm (Fin N) := Equiv.swap i0 i1
    ((List.finRange N).map fun j ↦
      DirectSum.of (fun m ↦ (groupCohomology (Rep.trivial k G k) m : Type u))
        (deg (π j)) (val (π j))).prod =
      (-1 : k) ^ (deg (π i0) * deg (π i1)) •
        ((List.finRange N).map fun j ↦
          DirectSum.of (fun m ↦ (groupCohomology (Rep.trivial k G k) m : Type u))
            (deg (π (s j))) (val (π (s j)))).prod := by
  intro i0 i1 s
  let f : Fin N → CohomologyRing k G := fun j ↦
    DirectSum.of (fun m ↦ (groupCohomology (Rep.trivial k G k) m : Type u))
      (deg (π j)) (val (π j))
  let g : Fin N → CohomologyRing k G := fun j ↦ f (s j)
  have hlen_take : ((List.finRange N).take i).length = i := by simp; omega
  have hsplit : List.finRange N =
      (List.finRange N).take i ++ [i0, i1] ++ (List.finRange N).drop (i + 2) := by
    refine List.ext_getElem (by simp; omega) fun n hn1 hn2 ↦ ?_
    simp only [List.getElem_finRange]
    by_cases h1 : n < i
    · rw [List.getElem_append_left (by simp [hlen_take]; omega),
        List.getElem_append_left (by omega), List.getElem_take, List.getElem_finRange]
    · by_cases h2 : n = i
      · subst h2
        rw [List.getElem_append_left (by simp [hlen_take]),
          List.getElem_append_right (by omega)]
        simp [hlen_take, i0]
      · by_cases h3 : n = i + 1
        · subst h3
          rw [List.getElem_append_left (by simp [hlen_take]),
            List.getElem_append_right (by omega)]
          simp [hlen_take, i1]
        · rw [List.getElem_append_right (by simp [hlen_take]; omega),
            List.getElem_drop, List.getElem_finRange]
          ext; dsimp; simp only [List.length_append, hlen_take, List.length_cons, List.length_nil]
          omega
  have htake : ((List.finRange N).take i).map g = ((List.finRange N).take i).map f := by
    refine List.map_congr_left fun j hj ↦ ?_
    have hj_lt : j.val < i := by
      have ⟨n, hn, hgn⟩ := List.mem_iff_getElem.1 hj
      rw [List.getElem_take, List.getElem_finRange] at hgn
      rw [hlen_take] at hn
      rw [← hgn]; exact hn
    have hne0 : j ≠ i0 := fun h ↦ by rw [h] at hj_lt; dsimp [i0] at hj_lt; omega
    have hne1 : j ≠ i1 := fun h ↦ by rw [h] at hj_lt; dsimp [i1] at hj_lt; omega
    simp only [g, s, Equiv.swap_apply_of_ne_of_ne hne0 hne1]
  have hdrop : ((List.finRange N).drop (i + 2)).map g = ((List.finRange N).drop (i + 2)).map f := by
    refine List.map_congr_left fun j hj ↦ ?_
    have hj_ge : i + 2 ≤ j.val := by
      have ⟨n, hn, hgn⟩ := List.mem_iff_getElem.1 hj
      rw [List.getElem_drop, List.getElem_finRange] at hgn
      rw [← hgn]; dsimp; omega
    have hne0 : j ≠ i0 := fun h ↦ by rw [h] at hj_ge; dsimp [i0] at hj_ge; omega
    have hne1 : j ≠ i1 := fun h ↦ by rw [h] at hj_ge; dsimp [i1] at hj_ge; omega
    simp only [g, s, Equiv.swap_apply_of_ne_of_ne hne0 hne1]
  change ((List.finRange N).map f).prod = (-1 : k) ^ (deg (π i0) * deg (π i1)) •
    ((List.finRange N).map g).prod
  conv_lhs => rw [hsplit]
  conv_rhs => rw [hsplit]
  simp only [List.map_append, List.prod_append, htake, hdrop, List.map_cons, List.map_nil,
    List.prod_cons, List.prod_nil, mul_one, g, s, Equiv.swap_apply_left, Equiv.swap_apply_right]
  have hcomm : f i0 * f i1 = (-1 : k) ^ (deg (π i0) * deg (π i1)) • (f i1 * f i0) :=
    of_mul_of_gradedComm (deg (π i0)) (deg (π i1)) (val (π i0)) (val (π i1))
  rw [hcomm, mul_smul_comm, smul_mul_assoc]

/-- **Graded-Commutative Weyl Action on `torusOrderedClass`**:
`w^*(torusOrderedClass e) = (-1)^(oddInvCount e w⁻¹) • torusOrderedClass (e ∘ w)`
(`\label{thm:sct-twk-weyl}`). -/
theorem cohomologyRingMap_permTorusHom_torusOrderedClass (k : Type u) {C : Type u} [CommRing k]
    [CommGroup C] [Fintype C] (g : C) (hg : ∀ x, x ∈ Subgroup.zpowers g)
    (hcard : (Nat.card C : k) = 0) {N : ℕ} (w : Equiv.Perm (Fin N)) (e : Fin N → ℕ) :
    cohomologyRingMap (k := k) (permTorusHom C N w) (torusOrderedClass k g hg hcard N e) =
      (-1 : k) ^ oddInvCount e w.symm • torusOrderedClass k g hg hcard N (e ∘ w) := by
  classical
  let x : Fin N → CohomologyRing k (Fin N → C) := fun j ↦
    cohomologyRingMap (k := k) (Pi.evalMonoidHom (fun _ ↦ C) j)
      (DirectSum.of (fun m ↦ (groupCohomology (Rep.trivial k C k) m : Type u)) (e (w j))
        (cyclicGen k g hg hcard (e (w j))))
  let val : ∀ j : Fin N, groupCohomology (Rep.trivial k (Fin N → C) k) (e (w j)) := fun j ↦
    groupCohomology.map (Pi.evalMonoidHom (fun _ ↦ C) j) (𝟙 _) (e (w j))
      (cyclicGen k g hg hcard (e (w j)))
  have hx_eq : ∀ j : Fin N, x j =
      DirectSum.of (fun m ↦ (groupCohomology (Rep.trivial k (Fin N → C) k) m : Type u))
        (e (w j)) (val j) := fun j ↦ cohomologyRingMap_of _ _ _
  have hLHS : cohomologyRingMap (k := k) (permTorusHom C N w)
      (torusOrderedClass k g hg hcard N e) =
      ((List.finRange N).map fun j ↦ x (w.symm j)).prod := by
    rw [torusOrderedClass, map_list_prod, List.map_map]
    congr 1; refine List.map_congr_left fun j _ ↦ ?_
    change cohomologyRingMap (k := k) (permTorusHom C N w)
        (cohomologyRingMap (k := k) (Pi.evalMonoidHom (fun _ ↦ C) j) _) = _
    rw [← AlgHom.comp_apply, ← cohomologyRingMap_comp]
    have hcomp : (Pi.evalMonoidHom (fun _ ↦ C) j).comp (permTorusHom C N w) =
        Pi.evalMonoidHom (fun _ ↦ C) (w.symm j) := MonoidHom.ext fun _ ↦ rfl
    rw [hcomp]; dsimp [x]; rw [Equiv.apply_symm_apply]
  have hRHS : torusOrderedClass k g hg hcard N (e ∘ w) = ((List.finRange N).map x).prod := rfl
  rw [hLHS, hRHS]
  let totInv (π : Equiv.Perm (Fin N)) : ℕ :=
    ((Finset.univ : Finset (Fin N × Fin N)).filter fun p ↦ p.1 < p.2 ∧ π p.2 < π p.1).card
  have hodd1 : oddInvCount (fun j ↦ e (w j)) (1 : Equiv.Perm (Fin N)) = 0 := by
    rw [oddInvCount, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro ⟨a, b⟩ _ ⟨h1, h2, _⟩; exact lt_asymm h1 h2
  have hmain : ∀ m : ℕ, ∀ π : Equiv.Perm (Fin N), totInv π ≤ m →
      ((List.finRange N).map fun j ↦ x (π j)).prod =
        (-1 : k) ^ oddInvCount (fun j ↦ e (w (π j))) π • ((List.finRange N).map x).prod := by
    intro m
    induction m with
    | zero =>
      intro π hπ
      have h1 : π = 1 := invCount_eq_zero_imp_eq_one π fun a b hab hlt ↦ by
        have hpos : 0 < totInv π :=
          Finset.card_pos.2 ⟨(a, b), Finset.mem_filter.2 ⟨Finset.mem_univ _, hab, hlt⟩⟩
        omega
      subst h1
      simp only [Equiv.Perm.coe_one, id_eq, hodd1, pow_zero, one_smul]
    | succ m ih =>
      intro π hπ
      by_cases h1 : π = 1
      · subst h1
        simp only [Equiv.Perm.coe_one, id_eq, hodd1, pow_zero, one_smul]
      · obtain ⟨i, hi, hdesc⟩ := exists_adj_descent π h1
        let i0 : Fin N := ⟨i, by omega⟩
        let i1 : Fin N := ⟨i + 1, hi⟩
        let s : Equiv.Perm (Fin N) := Equiv.swap i0 i1
        let π' : Equiv.Perm (Fin N) := π * s
        have hi01 : i0 < i1 := Fin.mk_lt_mk.2 (Nat.lt_succ_self i)
        have hswap_step : ((List.finRange N).map fun j ↦ x (π j)).prod =
            (-1 : k) ^ (e (w (π i0)) * e (w (π i1))) •
              ((List.finRange N).map fun j ↦ x (π' j)).prod := by
          simp_rw [hx_eq]
          exact list_prod_swap_adj (fun j ↦ e (w j)) val i hi π
        let S : Finset (Fin N × Fin N) :=
          Finset.univ.filter fun p ↦ p.1 < p.2 ∧ π p.2 < π p.1
        let S' : Finset (Fin N × Fin N) :=
          Finset.univ.filter fun p ↦ p.1 < p.2 ∧ π' p.2 < π' p.1
        have hord : ∀ x y : Fin N, x < y → (x, y) ≠ (i0, i1) → s x < s y := by
          intro a b hab hne
          by_cases ha0 : a = i0
          · subst ha0
            have hb1 : b ≠ i1 := fun h ↦ hne (Prod.ext rfl h)
            have hb_gt : i1.val < b.val := by
              have hlt : i0.val < b.val := hab
              have hne' : b.val ≠ i1.val := fun h ↦ hb1 (Fin.ext h)
              dsimp only [i0, i1] at hlt hne' ⊢; omega
            rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne (ne_of_gt hab) hb1]
            exact Fin.mk_lt_mk.2 hb_gt
          · by_cases ha1 : a = i1
            · subst ha1
              have hb0 : b ≠ i0 := ne_of_gt (lt_trans hi01 hab)
              rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hb0 (ne_of_gt hab)]
              exact lt_trans hi01 hab
            · by_cases hb0 : b = i0
              · subst hb0
                rw [Equiv.swap_apply_of_ne_of_ne ha0 ha1, Equiv.swap_apply_left]
                exact lt_trans hab hi01
              · by_cases hb1 : b = i1
                · subst hb1
                  have ha_lt : a.val < i0.val := by
                    have hlt : a.val < i1.val := hab
                    have hne' : a.val ≠ i0.val := fun h ↦ ha0 (Fin.ext h)
                    dsimp only [i0, i1] at hlt hne' ⊢; omega
                  rw [Equiv.swap_apply_of_ne_of_ne ha0 ha1, Equiv.swap_apply_right]
                  exact Fin.mk_lt_mk.2 ha_lt
                · rw [Equiv.swap_apply_of_ne_of_ne ha0 ha1, Equiv.swap_apply_of_ne_of_ne hb0 hb1]
                  exact hab
        have hs_bij : ∀ p : Fin N × Fin N,
            p ∈ S' ↔ (s p.1, s p.2) ∈ S.erase (i0, i1) := fun ⟨a, b⟩ ↦ by
          dsimp only [S, S', π']
          rw [Finset.mem_filter, Finset.mem_erase, Finset.mem_filter]
          simp only [Finset.mem_univ, true_and, Equiv.Perm.mul_apply]
          constructor
          · rintro ⟨hab, hlt⟩
            have hne : (a, b) ≠ (i0, i1) := by
              intro h; obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
              simp only [s, Equiv.swap_apply_left, Equiv.swap_apply_right] at hlt
              exact lt_asymm hdesc hlt
            refine ⟨fun h ↦ lt_asymm hi01 (by
                have h1 := congrArg s (congrArg Prod.fst h)
                have h2 := congrArg s (congrArg Prod.snd h)
                simp only [s, Equiv.swap_apply_self, Equiv.swap_apply_left,
                  Equiv.swap_apply_right] at h1 h2
                rwa [h1, h2] at hab),
              hord a b hab hne, hlt⟩
          · rintro ⟨hne, hsab, hlt⟩
            have hab : a < b := by
              have := hord (s a) (s b) hsab hne
              simpa [s] using this
            exact ⟨hab, hlt⟩
        have hS'_card : totInv π' = totInv π - 1 := by
          have hi_mem : (i0, i1) ∈ S := Finset.mem_filter.2 ⟨Finset.mem_univ _, hi01, hdesc⟩
          have hcard_eq : S'.card = (S.erase (i0, i1)).card :=
            Finset.card_bij (fun p _ ↦ (s p.1, s p.2))
              (fun p hp ↦ (hs_bij p).1 hp)
              (fun p₁ _ p₂ _ h ↦ Prod.ext (s.injective (congrArg Prod.fst h))
                (s.injective (congrArg Prod.snd h)))
              (fun q hq ↦ ⟨(s q.1, s q.2), (hs_bij _).2 (by simpa [s] using hq),
                Prod.ext (by simp [s]) (by simp [s])⟩)
          change S'.card = S.card - 1
          rw [hcard_eq, Finset.card_erase_of_mem hi_mem]
        have hrec := ih π' (by omega)
        let O : Finset (Fin N × Fin N) :=
          Finset.univ.filter fun p ↦
            p.1 < p.2 ∧ π p.2 < π p.1 ∧ Odd (e (w (π p.1))) ∧ Odd (e (w (π p.2)))
        let O' : Finset (Fin N × Fin N) :=
          Finset.univ.filter fun p ↦
            p.1 < p.2 ∧ π' p.2 < π' p.1 ∧ Odd (e (w (π' p.1))) ∧ Odd (e (w (π' p.2)))
        have hO'_card : O'.card = (O.erase (i0, i1)).card := by
          refine Finset.card_bij (fun p _ ↦ (s p.1, s p.2))
            (fun p hp ↦ ?_)
            (fun p₁ _ p₂ _ h ↦ Prod.ext (s.injective (congrArg Prod.fst h))
              (s.injective (congrArg Prod.snd h)))
            (fun q hq ↦ ⟨(s q.1, s q.2), ?_, Prod.ext (by simp [s]) (by simp [s])⟩)
          · have hp' := Finset.mem_filter.1 hp
            have hS := (hs_bij p).1 (Finset.mem_filter.2 ⟨Finset.mem_univ _, hp'.2.1, hp'.2.2.1⟩)
            rw [Finset.mem_erase] at hS
            have hS2 := Finset.mem_filter.1 hS.2
            exact Finset.mem_erase.2 ⟨hS.1, Finset.mem_filter.2
              ⟨Finset.mem_univ _, hS2.2.1, hS2.2.2, hp'.2.2.2.1, hp'.2.2.2.2⟩⟩
          · rw [Finset.mem_erase] at hq
            have hq2 := Finset.mem_filter.1 hq.2
            have hq_mem : q ∈ S.erase (i0, i1) :=
              Finset.mem_erase.2 ⟨hq.1, Finset.mem_filter.2 ⟨Finset.mem_univ _, hq2.2.1, hq2.2.2.1⟩⟩
            have hS := (hs_bij (s q.1, s q.2)).2 (by simpa [s] using hq_mem)
            have hS' := Finset.mem_filter.1 hS
            refine Finset.mem_filter.2 ⟨Finset.mem_univ _, hS'.2.1, hS'.2.2, ?_, ?_⟩
            · simpa [π', s] using hq2.2.2.2.1
            · simpa [π', s] using hq2.2.2.2.2
        have hodd_rel : (-1 : k) ^ (e (w (π i0)) * e (w (π i1))) * (-1 : k) ^ O'.card =
            (-1 : k) ^ O.card := by
          by_cases hboth : Odd (e (w (π i0))) ∧ Odd (e (w (π i1)))
          · have hmem : (i0, i1) ∈ O :=
              Finset.mem_filter.2 ⟨Finset.mem_univ _, hi01, hdesc, hboth.1, hboth.2⟩
            have hpos : 0 < O.card := Finset.card_pos.2 ⟨_, hmem⟩
            have hOeq : O'.card + 1 = O.card := by
              rw [hO'_card, Finset.card_erase_of_mem hmem]; omega
            rw [Odd.neg_one_pow (hboth.1.mul hboth.2), ← pow_succ', hOeq]
          · have hnot : (i0, i1) ∉ O := fun hm ↦ hboth (Finset.mem_filter.1 hm).2.2.2
            have hOeq : O'.card = O.card := by rw [hO'_card, Finset.erase_eq_of_notMem hnot]
            have hev : Even (e (w (π i0)) * e (w (π i1))) := by
              rw [not_and_or, Nat.not_odd_iff_even, Nat.not_odd_iff_even] at hboth
              rcases hboth with h0 | h1
              · exact h0.mul_right _
              · exact h1.mul_left _
            rw [Even.neg_one_pow hev, one_mul, hOeq]
        rw [hswap_step, hrec, smul_smul]
        exact congrArg (· • ((List.finRange N).map x).prod) hodd_rel
  have hres := hmain (totInv w.symm) w.symm le_rfl
  simpa only [Equiv.apply_symm_apply] using hres

/-- Weyl-invariance coordinate law on `DegTuple N d → k`:
if `x = torusKunnethEquiv v` is fixed by `permTorusHom C N w`, then
`v (e ∘ w) = (-1)^(oddInvCount e w⁻¹) • v e` (`\label{prop:sct-twk-weyl-coord}`). -/
theorem weyl_invariant_coord_law (k : Type u) {C : Type u} [CommRing k] [CommGroup C] [Fintype C]
    (g : C) (hg : ∀ x, x ∈ Subgroup.zpowers g) (hcard : (Nat.card C : k) = 0)
    {N d : ℕ} (v : DegTuple N d → k) (w : Equiv.Perm (Fin N))
    (hinv : groupCohomology.map (permTorusHom C N w)
      (𝟙 (Rep.trivial k (Fin N → C) k)) d (torusKunnethEquiv k g hg hcard N d v) =
      torusKunnethEquiv k g hg hcard N d v)
    (e : DegTuple N d) :
    v ⟨e.1 ∘ w, (Equiv.sum_comp w e.1).trans e.2⟩ = (-1 : k) ^ oddInvCount e.1 w.symm • v e := by
  let ePerm : DegTuple N d ≃ DegTuple N d :=
    { toFun := fun f ↦ ⟨f.1 ∘ w, (Equiv.sum_comp w f.1).trans f.2⟩
      invFun := fun f ↦ ⟨f.1 ∘ w.symm, (Equiv.sum_comp w.symm f.1).trans f.2⟩
      left_inv := fun f ↦ Subtype.ext (funext fun i ↦ by simp)
      right_inv := fun f ↦ Subtype.ext (funext fun i ↦ by simp) }
  let v' : DegTuple N d → k := fun f ↦
    (-1 : k) ^ oddInvCount (ePerm.symm f).1 w.symm • v (ePerm.symm f)
  have hring : DirectSum.of (fun m ↦ (groupCohomology (Rep.trivial k (Fin N → C) k) m : Type u)) d
      (torusKunnethEquiv k g hg hcard N d v') =
      DirectSum.of (fun m ↦ (groupCohomology (Rep.trivial k (Fin N → C) k) m : Type u)) d
        (torusKunnethEquiv k g hg hcard N d v) := by
    rw [of_torusKunnethEquiv]
    have h1 : cohomologyRingMap (k := k) (permTorusHom C N w)
        (DirectSum.of (fun m ↦ (groupCohomology (Rep.trivial k (Fin N → C) k) m : Type u)) d
          (torusKunnethEquiv k g hg hcard N d v)) =
        DirectSum.of (fun m ↦ (groupCohomology (Rep.trivial k (Fin N → C) k) m : Type u)) d
          (torusKunnethEquiv k g hg hcard N d v) := by
      rw [cohomologyRingMap_of, hinv]
    rw [← h1, of_torusKunnethEquiv, map_sum, ← Equiv.sum_comp ePerm]
    refine Finset.sum_congr rfl fun f _ ↦ ?_
    rw [map_smul, cohomologyRingMap_permTorusHom_torusOrderedClass, smul_smul, mul_comm,
      ← smul_smul]
    simp only [v', Equiv.symm_apply_apply]
    rw [smul_smul, smul_eq_mul]
    rfl
  have hv_eq : v' = v :=
    (torusKunnethEquiv k g hg hcard N d).injective (DirectSum.of_injective d hring)
  have hpt : v' (ePerm e) = v (ePerm e) := congrFun hv_eq (ePerm e)
  simp only [v', Equiv.symm_apply_apply] at hpt
  exact hpt.symm

/-- **Orbit-Determination, Swap-Antisymmetry, and Swap-Symmetry of `polyOf`** for every
Weyl-invariant torus cohomology class (`\label{thm:sct-twk-poly-weyl}`). -/
theorem polyOf_weyl_properties (k : Type u) {C : Type u} [CommRing k] [CommGroup C] [Fintype C]
    (g : C) (hg : ∀ x, x ∈ Subgroup.zpowers g) (hcard : (Nat.card C : k) = 0)
    {N d : ℕ} (v : DegTuple N d → k)
    (hinv : ∀ w : Equiv.Perm (Fin N),
      groupCohomology.map (permTorusHom C N w)
        (𝟙 (Rep.trivial k (Fin N → C) k)) d (torusKunnethEquiv k g hg hcard N d v) =
      torusKunnethEquiv k g hg hcard N d v) :
    (∀ I : Finset (Fin N), polyOf (firstKFinset N I.card) v = 0 → polyOf I v = 0) ∧
    (∀ (m : ℕ) (a b : Fin N), a < b → b.val < m →
      MvPolynomial.rename (Equiv.swap a b) (polyOf (firstKFinset N m) v) =
        -polyOf (firstKFinset N m) v) ∧
    (∀ (m : ℕ) (a b : Fin N), m ≤ a.val → m ≤ b.val →
      MvPolynomial.rename (Equiv.swap a b) (polyOf (firstKFinset N m) v) =
        polyOf (firstKFinset N m) v) := by
  classical
  have hrename_gen : ∀ (I : Finset (Fin N)) (w : Equiv.Perm (Fin N)) (s : k),
      (∀ e : DegTuple N d, oddSupp e = I.image w →
        (-1 : k) ^ oddInvCount e.1 w.symm = s) →
      MvPolynomial.rename w (polyOf I v) = s • polyOf (I.image w) v := by
    intro I w s hs
    simp only [polyOf_eq_sum, map_sum, MvPolynomial.rename_monomial, Finset.smul_sum,
      MvPolynomial.smul_monomial, smul_eq_mul]
    let ePerm : DegTuple N d ≃ DegTuple N d :=
      { toFun := fun f ↦ ⟨f.1 ∘ w.symm, (Equiv.sum_comp w.symm f.1).trans f.2⟩
        invFun := fun f ↦ ⟨f.1 ∘ w, (Equiv.sum_comp w f.1).trans f.2⟩
        left_inv := fun f ↦ Subtype.ext (funext fun i ↦ by simp)
        right_inv := fun f ↦ Subtype.ext (funext fun i ↦ by simp) }
    have hsupp : ∀ f : DegTuple N d, oddSupp (ePerm f) = (oddSupp f).image w := fun f ↦ by
      ext j
      simp only [mem_oddSupp, Finset.mem_image]
      constructor
      · intro h; exact ⟨w.symm j, h, w.apply_symm_apply j⟩
      · rintro ⟨i, hi, rfl⟩; simpa [ePerm] using hi
    refine Finset.sum_nbij' (fun f ↦ ePerm f) (fun f ↦ ePerm.symm f) ?_ ?_ ?_ ?_ ?_
    · intro f hf
      rw [Finset.mem_filter] at hf ⊢
      exact ⟨Finset.mem_univ _, by rw [hsupp, hf.2]⟩
    · intro f hf
      rw [Finset.mem_filter] at hf ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      have h1 := hsupp (ePerm.symm f)
      rw [Equiv.apply_symm_apply, hf.2] at h1
      exact Finset.image_injective w.injective h1.symm
    · intro f _; exact ePerm.symm_apply_apply f
    · intro f _; exact ePerm.apply_symm_apply f
    · intro f hf
      have hf' : oddSupp (ePerm f) = I.image w := by rw [hsupp, (Finset.mem_filter.1 hf).2]
      have hdom : Finsupp.mapDomain w (Finsupp.equivFunOnFinite.symm (evenExp f)) =
          Finsupp.equivFunOnFinite.symm (evenExp (ePerm f)) := by
        rw [← Finsupp.equivMapDomain_eq_mapDomain]
        ext j; rw [Finsupp.equivMapDomain_apply]; rfl
      have hlaw := weyl_invariant_coord_law k g hg hcard v w (hinv w) (ePerm f)
      have hff : (⟨(ePerm f).1 ∘ w, (Equiv.sum_comp w (ePerm f).1).trans (ePerm f).2⟩ :
          DegTuple N d) = f := Subtype.ext (funext fun i ↦ by simp [ePerm])
      rw [hff, hs (ePerm f) hf', smul_eq_mul] at hlaw
      rw [hdom, hlaw]
  refine ⟨?_, ?_, ?_⟩
  · -- (1) Orbit-determination: pick order-preserving `w : Equiv.Perm (Fin N)` sending `I_m` to `I`
    intro I h0
    let m := I.card
    let eI : Fin m ≃o I := I.orderIsoOfFin rfl
    have hcardK : (firstKFinset N m).card = m := by
      have hbij : firstKFinset N m = (Finset.univ : Finset (Fin m)).map
          ⟨Fin.castLE (by simpa using Finset.card_le_univ I),
            Fin.castLE_injective _⟩ := by
        ext x
        simp only [mem_firstKFinset, Finset.mem_map, Finset.mem_univ, true_and]
        exact ⟨fun hx ↦ ⟨⟨x.val, hx⟩, Fin.ext rfl⟩, fun ⟨i, hi⟩ ↦ by rw [← hi]; exact i.isLt⟩
      rw [hbij, Finset.card_map, Finset.card_univ, Fintype.card_fin]
    have hcardC : (Finset.univ \ firstKFinset N m).card = (Finset.univ \ I).card := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_sdiff, Finset.inter_univ, hcardK]
    let eK : firstKFinset N m ≃ I :=
      { toFun := fun x ↦ eI ⟨x.1.val, (Finset.mem_filter.1 x.2).2⟩
        invFun := fun y ↦ ⟨⟨(eI.symm y).val, by
            have := (eI.symm y).isLt; have := Finset.card_le_univ I; simp at this; omega⟩,
          Finset.mem_filter.2 ⟨Finset.mem_univ _, (eI.symm y).isLt⟩⟩
        left_inv := fun x ↦ Subtype.ext (Fin.ext (by simp))
        right_inv := fun y ↦ by simp }
    let eC : (Finset.univ \ firstKFinset N m : Finset (Fin N)) ≃
        (Finset.univ \ I : Finset (Fin N)) :=
      Fintype.equivOfCardEq (by rw [Fintype.card_coe, Fintype.card_coe]; exact hcardC)
    let w : Equiv.Perm (Fin N) :=
      (Equiv.sumCompl (· ∈ firstKFinset N m)).symm.trans
        ((Equiv.sumCongr eK
          (Equiv.trans
            { toFun := fun x ↦ ⟨x.1, Finset.mem_sdiff.2 ⟨Finset.mem_univ _, x.2⟩⟩
              invFun := fun x ↦ ⟨x.1, (Finset.mem_sdiff.1 x.2).2⟩
              left_inv := fun _ ↦ rfl
              right_inv := fun _ ↦ rfl }
            (eC.trans
              { toFun := fun x ↦ ⟨x.1, (Finset.mem_sdiff.1 x.2).2⟩
                invFun := fun x ↦ ⟨x.1, Finset.mem_sdiff.2 ⟨Finset.mem_univ _, x.2⟩⟩
                left_inv := fun _ ↦ rfl
                right_inv := fun _ ↦ rfl }))).trans
          (Equiv.sumCompl (· ∈ I)))
    have hw_mem : ∀ (x : Fin N) (hx : x ∈ firstKFinset N m),
        w x = (eI ⟨x.val, (Finset.mem_filter.1 hx).2⟩).1 :=
      fun x hx ↦ by simp [w, eK, hx]
    have hw_im : (firstKFinset N m).image w = I := by
      ext y
      simp only [Finset.mem_image]
      constructor
      · rintro ⟨x, hx, rfl⟩; rw [hw_mem x hx]; exact (eI _).2
      · intro hy
        let x : Fin N := ⟨(eI.symm ⟨y, hy⟩).val, by
          have := (eI.symm ⟨y, hy⟩).isLt; have := Finset.card_le_univ I; simp at this; omega⟩
        have hx : x ∈ firstKFinset N m := Finset.mem_filter.2 ⟨Finset.mem_univ _, (eI.symm _).isLt⟩
        refine ⟨x, hx, ?_⟩
        rw [hw_mem x hx]
        have : (⟨x.val, (Finset.mem_filter.1 hx).2⟩ : Fin m) = eI.symm ⟨y, hy⟩ := Fin.ext rfl
        rw [this, OrderIso.apply_symm_apply]
    have hw_mono : ∀ a ∈ firstKFinset N m, ∀ b ∈ firstKFinset N m, a < b → w a < w b := by
      intro a ha b hb hab
      rw [hw_mem a ha, hw_mem b hb]
      exact eI.strictMono (Fin.mk_lt_mk.2 hab)
    have h1 := hrename_gen (firstKFinset N m) w 1 fun e he ↦ by
      have h0cnt : oddInvCount e.1 w.symm = 0 := by
        rw [oddInvCount, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro ⟨i, j⟩ _ ⟨hij, hlt, hoi, hoj⟩
        have hiI : i ∈ I := by
          rw [← hw_im, ← he]; exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hoi⟩
        have hjI : j ∈ I := by
          rw [← hw_im, ← he]; exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hoj⟩
        have hwi : w.symm i ∈ firstKFinset N m := by
          rw [← hw_im, Finset.mem_image] at hiI
          obtain ⟨a, ha, rfl⟩ := hiI; simpa using ha
        have hwj : w.symm j ∈ firstKFinset N m := by
          rw [← hw_im, Finset.mem_image] at hjI
          obtain ⟨b, hb, rfl⟩ := hjI; simpa using hb
        have hgt := hw_mono (w.symm j) hwj (w.symm i) hwi hlt
        rw [w.apply_symm_apply, w.apply_symm_apply] at hgt
        exact lt_asymm hij hgt
      rw [h0cnt, pow_zero]
    rw [hw_im, one_smul, h0, map_zero] at h1
    exact h1.symm
  · -- (2) Swap-antisymmetry on `firstKFinset N m`
    intro m a b hab hb
    have him : (firstKFinset N m).image (Equiv.swap a b) = firstKFinset N m := by
      ext j
      simp only [Finset.mem_image, mem_firstKFinset]
      constructor
      · rintro ⟨i, hi, rfl⟩
        by_cases hia : i = a
        · subst hia; simp [hb]
        · by_cases hib : i = b
          · subst hib; rw [Equiv.swap_apply_right]; exact lt_trans hab hb
          · rwa [Equiv.swap_apply_of_ne_of_ne hia hib]
      · intro hj
        refine ⟨Equiv.swap a b j, ?_, Equiv.swap_apply_self a b j⟩
        by_cases hja : j = a
        · subst hja; simp [hb]
        · by_cases hjb : j = b
          · subst hjb; rw [Equiv.swap_apply_right]; exact lt_trans hab hb
          · rwa [Equiv.swap_apply_of_ne_of_ne hja hjb]
    have h1 := hrename_gen (firstKFinset N m) (Equiv.swap a b) (-1) fun e he ↦ by
      rw [him] at he
      have hset : (Finset.univ.filter fun p : Fin N × Fin N ↦
            p.1 < p.2 ∧ Equiv.swap a b p.2 < Equiv.swap a b p.1 ∧
            Odd (e.1 p.1) ∧ Odd (e.1 p.2)) =
          (ltPairs N m).filter fun p ↦ ¬ Equiv.swap a b p.1 < Equiv.swap a b p.2 := by
        ext ⟨i, j⟩
        simp only [Finset.mem_filter, mem_ltPairs, Finset.mem_univ, true_and]
        have hi_iff : Odd (e.1 i) ↔ i ∈ firstKFinset N m := by
          rw [← he]; simp
        have hj_iff : Odd (e.1 j) ↔ j ∈ firstKFinset N m := by
          rw [← he]; simp
        rw [hi_iff, hj_iff]
        constructor
        · rintro ⟨hij, hlt, hi, hj⟩
          exact ⟨⟨hi, hj, hij⟩, not_lt.2 (le_of_lt hlt)⟩
        · rintro ⟨⟨hi, hj, hij⟩, hnot⟩
          have hne : Equiv.swap a b i ≠ Equiv.swap a b j :=
            (Equiv.swap a b).injective.ne (ne_of_lt hij)
          exact ⟨hij, lt_of_le_of_ne (not_lt.1 hnot) hne.symm, hi, hj⟩
      let mid := Finset.univ.filter fun c : Fin N ↦ a < c ∧ c < b
      let midA := mid.image fun c ↦ (a, c)
      let midB := mid.image fun c ↦ (c, b)
      have hinv_eq : ((ltPairs N m).filter fun p ↦ ¬ Equiv.swap a b p.1 < Equiv.swap a b p.2) =
          insert (a, b) (midA ∪ midB) := by
        ext ⟨i, j⟩
        simp only [midA, midB, mid, Finset.mem_insert, Finset.mem_union,
          Finset.mem_image, Finset.mem_filter, mem_ltPairs, mem_firstKFinset, Finset.mem_univ,
          true_and, Prod.mk.injEq]
        constructor
        · rintro ⟨⟨hi, hj, hij⟩, hnot⟩
          by_cases hia : i = a
          · subst hia
            by_cases hjb : j = b
            · exact Or.inl ⟨rfl, hjb⟩
            · right; left; refine ⟨j, ⟨hij, ?_⟩, rfl, rfl⟩
              rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne (ne_of_gt hij) hjb] at hnot
              exact lt_of_le_of_ne (not_lt.1 hnot) hjb
          · by_cases hjb : j = b
            · subst hjb
              right; right; refine ⟨i, ⟨?_, hij⟩, rfl, rfl⟩
              rw [Equiv.swap_apply_of_ne_of_ne hia (ne_of_lt hij), Equiv.swap_apply_right] at hnot
              exact lt_of_le_of_ne (not_lt.1 hnot) (Ne.symm hia)
            · exfalso
              by_cases hib : i = b
              · subst hib
                rw [Equiv.swap_apply_right,
                  Equiv.swap_apply_of_ne_of_ne (ne_of_gt (lt_trans hab hij)) hjb] at hnot
                exact hnot (lt_trans hab hij)
              · by_cases hja : j = a
                · subst hja
                  rw [Equiv.swap_apply_of_ne_of_ne hia (ne_of_lt (lt_trans hij hab)),
                    Equiv.swap_apply_left] at hnot
                  exact hnot (lt_trans hij hab)
                · rw [Equiv.swap_apply_of_ne_of_ne hia hib,
                    Equiv.swap_apply_of_ne_of_ne hja hjb] at hnot
                  exact hnot hij
        · rintro (⟨rfl, rfl⟩ | ⟨c, ⟨hac, hcb⟩, rfl, rfl⟩ | ⟨c, ⟨hac, hcb⟩, rfl, rfl⟩)
          · refine ⟨⟨lt_trans hab hb, hb, hab⟩, ?_⟩
            rw [Equiv.swap_apply_left, Equiv.swap_apply_right]; exact not_lt.2 (le_of_lt hab)
          · refine ⟨⟨lt_trans hab hb, lt_trans hcb hb, hac⟩, ?_⟩
            rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne (ne_of_gt hac) (ne_of_lt hcb)]
            exact not_lt.2 (le_of_lt hcb)
          · refine ⟨⟨lt_trans hcb hb, hb, hcb⟩, ?_⟩
            rw [Equiv.swap_apply_of_ne_of_ne (ne_of_gt hac) (ne_of_lt hcb), Equiv.swap_apply_right]
            exact not_lt.2 (le_of_lt hac)
      have hab_not : (a, b) ∉ midA ∪ midB := fun h ↦ by
        rcases Finset.mem_union.1 h with h1 | h2
        · obtain ⟨c, hc, hce⟩ := Finset.mem_image.1 h1
          exact ne_of_lt (Finset.mem_filter.1 hc).2.2 (congrArg Prod.snd hce)
        · obtain ⟨c, hc, hce⟩ := Finset.mem_image.1 h2
          exact ne_of_lt (Finset.mem_filter.1 hc).2.1 (congrArg Prod.fst hce).symm
      have hdisj : Disjoint midA midB := Finset.disjoint_left.2 fun p h1 h2 ↦ by
        obtain ⟨_, _, rfl⟩ := Finset.mem_image.1 h1
        obtain ⟨c, hc, hce⟩ := Finset.mem_image.1 h2
        exact ne_of_gt (Finset.mem_filter.1 hc).2.1 (congrArg Prod.fst hce)
      have hcnt : oddInvCount e.1 (Equiv.swap a b).symm = 2 * mid.card + 1 := by
        rw [Equiv.symm_swap, oddInvCount, hset, hinv_eq, Finset.card_insert_of_notMem hab_not,
          Finset.card_union_of_disjoint hdisj,
          Finset.card_image_of_injective _ (fun _ _ h ↦ congrArg Prod.snd h),
          Finset.card_image_of_injective _ (fun _ _ h ↦ congrArg Prod.fst h)]
        omega
      rw [hcnt, Odd.neg_one_pow ⟨mid.card, rfl⟩]
    rw [him, neg_one_smul] at h1
    exact h1
  · -- (3) Swap-symmetry on complement `Fin N \ firstKFinset N m`
    intro m a b ha hb
    have him : (firstKFinset N m).image (Equiv.swap a b) = firstKFinset N m := by
      ext j
      simp only [Finset.mem_image, mem_firstKFinset]
      constructor
      · rintro ⟨i, hi, rfl⟩
        have hne1 : i ≠ a := fun h ↦ by rw [h] at hi; omega
        have hne2 : i ≠ b := fun h ↦ by rw [h] at hi; omega
        rwa [Equiv.swap_apply_of_ne_of_ne hne1 hne2]
      · intro hj
        have hne1 : j ≠ a := fun h ↦ by rw [h] at hj; omega
        have hne2 : j ≠ b := fun h ↦ by rw [h] at hj; omega
        exact ⟨j, hj, Equiv.swap_apply_of_ne_of_ne hne1 hne2⟩
    have h1 := hrename_gen (firstKFinset N m) (Equiv.swap a b) 1 fun e he ↦ by
      rw [him] at he
      have h0cnt : oddInvCount e.1 (Equiv.swap a b).symm = 0 := by
        rw [Equiv.symm_swap, oddInvCount, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro ⟨i, j⟩ _ ⟨hij, hlt, hoi, hoj⟩
        dsimp only at hij hlt hoi hoj
        have hi : i.val < m := by
          have : i ∈ oddSupp e := Finset.mem_filter.2 ⟨Finset.mem_univ _, hoi⟩
          rw [he] at this; exact (Finset.mem_filter.1 this).2
        have hj : j.val < m := by
          have : j ∈ oddSupp e := Finset.mem_filter.2 ⟨Finset.mem_univ _, hoj⟩
          rw [he] at this; exact (Finset.mem_filter.1 this).2
        rw [Equiv.swap_apply_of_ne_of_ne (fun h ↦ by rw [h] at hj; omega)
              (fun h ↦ by rw [h] at hj; omega),
            Equiv.swap_apply_of_ne_of_ne (fun h ↦ by rw [h] at hi; omega)
              (fun h ↦ by rw [h] at hi; omega)] at hlt
        exact lt_asymm hij hlt
      rw [h0cnt, pow_zero]
    rw [him, one_smul] at h1
    exact h1

end WeylAction

/-! ### 3. Mod-`2` Cyclic Cup-Square and Multiplication Additivity on `H^1` -/

section ModTwoCyclicAlgebra

private lemma cochainCupWith_trivial_lid' {R H : Type u} [CommRing R] [Group H]
    {p q r : ℕ} (hpq : p + q = r) (f : (Fin p → H) → R) (g : (Fin q → H) → R)
    (x : Fin r → H) :
    cochainCupWith (M := Rep.trivial R H R) (N := Rep.trivial R H R) (P := Rep.trivial R H R)
      (λ_ (Rep.trivial R H R)).hom p q r hpq f g x =
      f (fun i ↦ x ⟨i.val, by omega⟩) * g (fun j ↦ x ⟨p + j.val, by omega⟩) := by
  have hp : ∀ (n : ℕ) (a : R),
      prefixProd n (⇑(Representation.trivial R H R) ∘ x) a = a := by
    intro n a; induction n with
    | zero => rw [prefixProd_zero]; rfl
    | succ n ih => rw [prefixProd_def]; dsimp only; split_ifs <;> simp [mul_apply_eq_comp, ih]
  simp [cochainCupWith_apply, cochainCup_apply, Rep.hom_hom_leftUnitor, smul_eq_mul, hp]

private lemma tri_add_eq (a b : ℕ) :
    (a + b) * (a + b - 1) / 2 = a * (a - 1) / 2 + b * (b - 1) / 2 + a * b := by
  have hev : ∀ n : ℕ, 2 ∣ n * (n - 1) := fun n ↦ by
    cases n with
    | zero => simp
    | succ m =>
      rw [Nat.add_sub_cancel]
      rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · exact ⟨(2 * k + 1) * k, by ring⟩
      · exact ⟨(k + 1) * (2 * k + 1), by ring⟩
  have h1 : 2 * (a * (a - 1) / 2) = a * (a - 1) := Nat.mul_div_cancel' (hev a)
  have h2 : 2 * (b * (b - 1) / 2) = b * (b - 1) := Nat.mul_div_cancel' (hev b)
  have h3 : 2 * ((a + b) * (a + b - 1) / 2) = (a + b) * (a + b - 1) := Nat.mul_div_cancel' (hev _)
  have hpol : (a + b) * (a + b - 1) = a * (a - 1) + b * (b - 1) + 2 * (a * b) := by
    cases a with
    | zero => simp
    | succ a' =>
      cases b with
      | zero => simp
      | succ b' =>
        simp only [Nat.add_sub_cancel]
        have : a' + 1 + (b' + 1) - 1 = a' + b' + 1 := by omega
        rw [this]; ring
  omega

private lemma tri_add_even_mod_two {n r : ℕ} (hn : 2 ∣ n) :
    (((n + r) * (n + r - 1) / 2 : ℕ) : ZMod 2) =
      ((r * (r - 1) / 2 : ℕ) : ZMod 2) + ((n / 2 : ℕ) : ZMod 2) := by
  obtain ⟨m, rfl⟩ := hn
  have h1 := tri_add_eq (2 * m) r
  rw [h1]
  have hm : 2 * m * (2 * m - 1) / 2 = m * (2 * m - 1) := by
    rw [mul_assoc, Nat.mul_div_right _ (by decide)]
  rw [hm, Nat.mul_div_right _ (by decide)]
  push_cast
  have h20 : (2 : ZMod 2) = 0 := by decide
  cases m with
  | zero => simp
  | succ m' =>
    have hodd : (2 * (m' + 1) - 1 : ℕ) = 2 * m' + 1 := by omega
    rw [hodd]; push_cast; rw [h20]; ring

/-- **Mod-`2` Cyclic Cup-Square Formula**: for every finite cyclic group `C = ⟨g⟩` of even order,
`u ⌣ u = ((Nat.card C / 2 : ℕ) : ZMod 2) • t` in `H^2(C; ZMod 2)`
(`\label{thm:sct-twk-cup-sq}`). -/
theorem trivialCup_cyclicGenOne_self_mod_two {C : Type} [CommGroup C] [Fintype C]
    (g : C) (hg : ∀ x, x ∈ Subgroup.zpowers g) (hcard : (Nat.card C : ZMod 2) = 0) :
    trivialCup (ZMod 2) C 1 1 2 rfl (cyclicGenOne (ZMod 2) g hg hcard)
      (cyclicGenOne (ZMod 2) g hg hcard) =
      ((Nat.card C / 2 : ℕ) : ZMod 2) • cyclicGenTwo (ZMod 2) g hg := by
  let A := Rep.trivial (ZMod 2) C (ZMod 2)
  have hd1 : inhomogeneousCochains.d A 1 (cyclicLogCochain (ZMod 2) g hg) = 0 := by
    funext v
    change inhomogeneousCochains.d A 1 (cyclicLogCochain (ZMod 2) g hg) v = (0 : ZMod 2)
    simp only [A, inhomogeneousCochains.d_hom_apply, Representation.trivial_apply]
    have hlc : ∀ x : Fin 1 → C,
        cyclicLogCochain (ZMod 2) g hg x = (cyclicLog g hg (x 0) : ZMod 2) :=
      fun _ ↦ rfl
    simp only [hlc]
    rw [Fin.sum_univ_two]
    have hc0 : Fin.contractNth 0 (· * ·) v 0 = v 0 * v 1 := rfl
    have hc1 : Fin.contractNth 1 (· * ·) v 0 = v 0 := rfl
    rw [hc0, hc1, cyclicLog_mul]; simp only [Fin.val_zero, Fin.val_one, Fin.succ_zero_eq_one]
    have hlt0 := cyclicLog_lt g hg (v 0); have hlt1 := cyclicLog_lt g hg (v 1)
    have hord : (orderOf g : ZMod 2) = 0 := by rwa [orderOf_eq_card_of_forall_mem_zpowers hg]
    by_cases h : orderOf g ≤ cyclicLog g hg (v 0) + cyclicLog g hg (v 1)
    · rw [Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt (by omega), Nat.cast_sub h, hord, sub_zero]
      push_cast; ring
    · rw [Nat.mod_eq_of_lt (not_le.1 h)]; push_cast; ring
  have hu_eq : cyclicGenOne (ZMod 2) g hg hcard =
      π A 1 (cocyclesMk (cyclicLogCochain (ZMod 2) g hg) hd1) := by
    rw [cyclicGenOne_eq_H1π]; change π A 1 ((isoCocycles₁ A).inv _) = _
    congr 1; apply (inhomogeneousCochains A).moduleCat_iCycles_injective 1
    change iCocycles A 1 _ = iCocycles A 1 _
    rw [← cocyclesMk₁_eq, iCocycles_mk, iCocycles_mk]; funext v
    change (partialNormCocycle A g hg ⟨1, _⟩ : C → ZMod 2) (v 0) = (cyclicLog g hg (v 0) : ZMod 2)
    rw [partialNormCocycle_apply]
    simp only [A, Representation.trivial_apply, Finset.sum_const, Finset.card_range, nsmul_one]
  let cProd : cocycles₂ A :=
    ⟨fun p ↦ (cyclicLog g hg p.1 : ZMod 2) * (cyclicLog g hg p.2 : ZMod 2),
      (mem_cocycles₂_iff _).2 fun x y z ↦ by
        simp only [A, Representation.trivial_apply]
        have hord : (orderOf g : ZMod 2) = 0 := by rwa [orderOf_eq_card_of_forall_mem_zpowers hg]
        have hlog_mul : ∀ a b : C,
            (cyclicLog g hg (a * b) : ZMod 2) =
              (cyclicLog g hg a : ZMod 2) + (cyclicLog g hg b : ZMod 2) := fun a b ↦ by
          rw [cyclicLog_mul]
          have h1 := cyclicLog_lt g hg a; have h2 := cyclicLog_lt g hg b
          by_cases h : orderOf g ≤ cyclicLog g hg a + cyclicLog g hg b
          · rw [Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt (by omega), Nat.cast_sub h, hord, sub_zero]
            push_cast; ring
          · rw [Nat.mod_eq_of_lt (not_le.1 h)]; push_cast; ring
        rw [hlog_mul x y, hlog_mul y z]; ring⟩
  have hcup_H2π : trivialCup (ZMod 2) C 1 1 2 rfl (cyclicGenOne (ZMod 2) g hg hcard)
      (cyclicGenOne (ZMod 2) g hg hcard) = H2π A cProd := by
    rw [hu_eq, trivialCup_def, cupWith_π_π]
    change π A 2 _ = π A 2 ((isoCocycles₂ A).inv cProd)
    congr 1; apply (inhomogeneousCochains A).moduleCat_iCycles_injective 2
    change iCocycles A 2 _ = iCocycles A 2 _
    rw [iCocycles_mk, isoCocycles₂_inv_comp_iCocycles_apply]
    funext v; rw [cochainCupWith_trivial_lid', iCocycles_mk]; rfl
  rw [hcup_H2π, cyclicGenTwo_eq_H2π, ← map_smul, H2π_eq_iff]
  have h2dvd : 2 ∣ orderOf g := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg]
    exact (ZMod.natCast_eq_zero_iff (Nat.card C) 2).1 hcard
  refine ⟨fun x ↦ ((cyclicLog g hg x * (cyclicLog g hg x - 1) / 2 : ℕ) : ZMod 2),
    funext fun ⟨x, y⟩ ↦ ?_⟩
  change (((cyclicLog g hg y * (cyclicLog g hg y - 1) / 2 : ℕ) : ZMod 2) -
      ((cyclicLog g hg (x * y) * (cyclicLog g hg (x * y) - 1) / 2 : ℕ) : ZMod 2) +
      ((cyclicLog g hg x * (cyclicLog g hg x - 1) / 2 : ℕ) : ZMod 2)) =
    ((cyclicLog g hg x : ZMod 2) * (cyclicLog g hg y : ZMod 2)) -
      ((Nat.card C / 2 : ℕ) : ZMod 2) •
        (carryCocycle A g hg ⟨1, by simp [A, Rep.applyAsHom, sub_hom]⟩ (x, y))
  rw [carryCocycle_apply, cyclicLog_mul, ← orderOf_eq_card_of_forall_mem_zpowers hg]
  set N := orderOf g
  set a := cyclicLog g hg x; set b := cyclicLog g hg y
  have ha : a < N := cyclicLog_lt g hg x; have hb : b < N := cyclicLog_lt g hg y
  have h20 : (2 : ZMod 2) = 0 := by decide
  have htri := congrArg (Nat.cast : ℕ → ZMod 2) (tri_add_eq a b)
  push_cast at htri
  have hsub : ∀ p q : ZMod 2, p - q = p + q := fun p q ↦ by
    have : -q = q := by
      have hq : q + q = 0 := by rw [← two_mul, h20, zero_mul]
      exact eq_of_sub_eq_zero (by rw [sub_eq_add_neg]; linear_combination -hq)
    rw [sub_eq_add_neg, this]
  by_cases h : N ≤ a + b
  · rw [ite_eq_left h, smul_eq_mul, mul_one, Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt (by omega)]
    have hsplit := tri_add_even_mod_two (r := a + b - N) h2dvd
    rw [Nat.add_sub_of_le h] at hsplit
    rw [hsub, hsub]
    linear_combination htri - hsplit +
      (((b * (b - 1) / 2 : ℕ) : ZMod 2) + ((a * (a - 1) / 2 : ℕ) : ZMod 2) -
        ((N / 2 : ℕ) : ZMod 2)) * h20
  · rw [ite_eq_right h, smul_zero, sub_zero, Nat.mod_eq_of_lt (not_le.1 h)]
    rw [hsub]
    linear_combination htri +
      (((b * (b - 1) / 2 : ℕ) : ZMod 2) + ((a * (a - 1) / 2 : ℕ) : ZMod 2)) * h20

/-- **Multiplication Additivity in `H^1(C × C, k)`**:
`mul^*(cyclicGenOne) = pr₁^*(cyclicGenOne) + pr₂^*(cyclicGenOne)`
(`\label{lem:sct-twk-mul-h1}`). -/
theorem map_mul_cyclicGenOne {k C : Type u} [CommRing k] [CommGroup C] [Fintype C]
    (g : C) (hg : ∀ x, x ∈ Subgroup.zpowers g) (hcard : (Nat.card C : k) = 0) :
    groupCohomology.map (mulMonoidHom : C × C →* C) (𝟙 (Rep.trivial k (C × C) k)) 1
        (cyclicGenOne k g hg hcard) =
      groupCohomology.map (MonoidHom.fst C C) (𝟙 (Rep.trivial k (C × C) k)) 1
        (cyclicGenOne k g hg hcard) +
      groupCohomology.map (MonoidHom.snd C C) (𝟙 (Rep.trivial k (C × C) k)) 1
        (cyclicGenOne k g hg hcard) := by
  let A := Rep.trivial k C k
  let B := Rep.trivial k (C × C) k
  have hmap_H1π : ∀ (φ : C × C →* C) (z : cocycles₁ A),
      groupCohomology.map φ (𝟙 B) 1 (H1π A z) =
        H1π B ⟨fun p ↦ z (φ p), (mem_cocycles₁_iff _).2 fun x y ↦ by
          simpa only [A, B, Rep.trivial_ρ_apply, Representation.trivial_apply, map_mul] using
            (mem_cocycles₁_iff z).1 z.2 (φ x) (φ y)⟩ := fun φ z ↦ by
    change groupCohomology.map φ (𝟙 B) 1 (π A 1 ((isoCocycles₁ A).inv z)) =
      π B 1 ((isoCocycles₁ B).inv _)
    rw [π_map_apply φ (𝟙 B) 1 ((isoCocycles₁ A).inv z)]
    congr 1; apply (inhomogeneousCochains B).moduleCat_iCycles_injective 1
    change iCocycles B 1 _ = iCocycles B 1 _
    rw [(inhomogeneousCochains A).moduleCat_iCycles_cyclesMap_apply 1,
      ← cocyclesMk₁_eq, ← cocyclesMk₁_eq, iCocycles_mk, iCocycles_mk]
    rfl
  rw [cyclicGenOne_eq_H1π, hmap_H1π, hmap_H1π, hmap_H1π, ← map_add]
  congr 1; apply Subtype.ext; funext ⟨x, y⟩
  let u1 : LinearMap.ker (Rep.trivial k C k).norm.asHom.hom.toLinearMap :=
    ⟨1, norm_trivial_one_eq_zero k hcard⟩
  change (partialNormCocycle (Rep.trivial k C k) g hg u1 : C → k) (x * y) =
    (partialNormCocycle (Rep.trivial k C k) g hg u1 : C → k) x +
    (partialNormCocycle (Rep.trivial k C k) g hg u1 : C → k) y
  rw [partialNormCocycle_apply, partialNormCocycle_apply, partialNormCocycle_apply]
  simp only [Representation.trivial_apply, Finset.sum_const, Finset.card_range, nsmul_one,
    cyclicLog_mul, u1]
  have h1 := cyclicLog_lt g hg x; have h2 := cyclicLog_lt g hg y
  have hord : (orderOf g : k) = 0 := by rwa [orderOf_eq_card_of_forall_mem_zpowers hg]
  by_cases h : orderOf g ≤ cyclicLog g hg x + cyclicLog g hg y
  · rw [Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt (by omega), Nat.cast_sub h, hord, sub_zero]
    push_cast; ring
  · rw [Nat.mod_eq_of_lt (not_le.1 h)]; push_cast; ring

/-- Commutativity of multiplication in `CohomologyRing (ZMod 2) G`
(`\label{lem:sct-twk-comm-mod2}`). -/
theorem cohomologyRing_mul_comm_mod_two {G : Type} [Group G]
    (x y : CohomologyRing (ZMod 2) G) : x * y = y * x := by
  induction x using DirectSum.induction_on with
  | zero => simp
  | of p a =>
    induction y using DirectSum.induction_on with
    | zero => simp
    | of q b =>
      rw [of_mul_of_gradedComm p q a b]
      have hneg1 : (-1 : ZMod 2) = 1 := by decide
      rw [hneg1, one_pow, one_smul]
    | add y₁ y₂ h₁ h₂ => rw [mul_add, add_mul, h₁, h₂]
  | add x₁ x₂ h₁ h₂ => rw [add_mul, mul_add, h₁, h₂]

end ModTwoCyclicAlgebra

/-! ### 4. Ground Witnesses and Sharpness -/

section GroundAndSharpness

/-- Ground witnesses and sharpness for `TorusWeylKunneth`:
1. Over `Fq = ZMod 3` (`q ≡ 3 mod 4`), the cyclic cup-square `u ⌣ u = t ≠ 0` in
   `H^2((ZMod 3)ˣ; ZMod 2)` (sharp contrast with `q ≡ 1 mod 4` where `u ⌣ u = 0`);
2. `oddInvCount ![1, 3] (Equiv.swap 0 1) = 1` (`\label{prop:sct-twk-ground}`). -/
theorem ground_and_sharpness_torusWeylKunneth :
    (∃ (g : (ZMod 3)ˣ) (hg : ∀ x, x ∈ Subgroup.zpowers g)
        (hcard : (Nat.card (ZMod 3)ˣ : ZMod 2) = 0),
      trivialCup (ZMod 2) (ZMod 3)ˣ 1 1 2 rfl (cyclicGenOne (ZMod 2) g hg hcard)
        (cyclicGenOne (ZMod 2) g hg hcard) = cyclicGenTwo (ZMod 2) g hg) ∧
    oddInvCount ![1, 3] (Equiv.swap (0 : Fin 2) 1) = 1 := by
  have _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod 3)ˣ)
  have hcard : Nat.card (ZMod 3)ˣ = 2 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_units, ZMod.card]
  have hcard2 : (Nat.card (ZMod 3)ˣ : ZMod 2) = 0 := by rw [hcard]; decide
  refine ⟨⟨g, hg, hcard2, ?_⟩, by decide⟩
  have h := trivialCup_cyclicGenOne_self_mod_two g hg hcard2
  rw [hcard] at h
  simpa using h

end GroundAndSharpness

end PaperLib.NumberTheory.Iwasawa.SouleChernTower.TorusWeylKunneth
