/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
-/
module

public import Mathlib.Algebra.Regular.SMul
public import PaperLib.AlgebraicTopology.Homotopy.PostnikovHurewicz.PureWeightResolution

import Mathlib.Algebra.Homology.SingleHomology
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Data.Finsupp.Fintype
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.RepresentationTheory.Coinvariants
import Mathlib.RepresentationTheory.Homological.FiniteCyclic
import Mathlib.RepresentationTheory.Homological.GroupHomology.FiniteCyclic
import Mathlib.RepresentationTheory.Rep.Iso
import TauCeti.RepresentationTheory.Homological.GroupHomology.FiniteCyclic
import TauCeti.RepresentationTheory.Rep.CoinvariantsTensor

/-!
# Pure-Weight Resolutions and Power-Map Eigenweights for Cyclic Groups

This module constructs `PureWeightRes` instances for infinite cyclic groups and finite cyclic
groups (when `|G|` is a nonzerodivisor in `R`), and computes the exact action of the `k`-th power
map on the group homology `H_n(G, R)` of any finite cyclic group over any commutative ring `R`.

## Main definitions

* `pureWeightResInfiniteCyclic`: pure-degree
  pure-weight resolution of length `1` for any infinite cyclic group.
* `pureWeightResFiniteCyclic`: 2-periodic pure-weight
  resolution for any finite cyclic group `G` when `IsSMulRegular R (Nat.card G : R)`.

## Main results

* `groupHomologyZpowMap_finiteCyclic_odd`:
  on `H_{2j-1}(G, R)` (`j ≥ 1`), `(ψ_k)_* = k ^ j • 𝟙` for any commutative ring `R`.
* `groupHomologyZpowMap_finiteCyclic_even`:
  on `H_{2j}(G, R)`, `(ψ_k)_* = k ^ j • 𝟙` for any commutative ring `R`.

## References

* K. S. Brown, *Cohomology of Groups*, GTM 87, Springer, 1982, Chapter I, §6 and Chapter III, §1.
-/

public section

noncomputable section

open CategoryTheory Limits ZeroObject Representation
open scoped MonoidAlgebra

universe u

open PaperLib.AlgebraicTopology.Homotopy.PostnikovHurewicz.PureWeightResolution

namespace PaperLib.AlgebraicTopology.Homotopy.PostnikovHurewicz.CyclicPowerWeight

/-! ### 1. Group-ring power endomorphisms, augmentation, and norm identities -/

private def zpowAlgHom (R : Type u) [CommRing R] {G : Type u} [CommGroup G] (k : ℤ) :
    MonoidAlgebra R G →ₐ[R] MonoidAlgebra R G :=
  MonoidAlgebra.mapDomainAlgHom R R (zpowGroupHom G k)

private theorem zpowAlgHom_single (R : Type u) [CommRing R] {G : Type u} [CommGroup G]
    (k : ℤ) (g : G) (r : R) :
    zpowAlgHom R k (MonoidAlgebra.single g r) = MonoidAlgebra.single (g ^ k) r := by
  simp [zpowAlgHom, MonoidAlgebra.mapDomainAlgHom_apply, MonoidAlgebra.mapDomain_single]

private def augLin (R : Type u) [CommRing R] (G : Type u) :
    MonoidAlgebra R G →ₗ[R] R :=
  (Finsupp.linearCombination R (fun _ : G ↦ (1 : R))) ∘ₗ
    (MonoidAlgebra.coeffLinearEquiv R).toLinearMap

private theorem augLin_single (R : Type u) [CommRing R] {G : Type u}
    (g : G) (r : R) : augLin R G (MonoidAlgebra.single g r) = r := by
  change Finsupp.linearCombination R _ (Finsupp.single g r) = r
  simp

private def augHom (R : Type u) [CommRing R] (G : Type u) [CommGroup G] :
    MonoidAlgebra R G →ₐ[R] R where
  toFun := augLin R G
  map_one' := augLin_single R 1 1
  map_mul' x y := by
    induction x using MonoidAlgebra.induction_linear with
    | zero => simp
    | add a b ha hb => rw [add_mul, map_add, map_add, add_mul, ha, hb]
    | single g r =>
      induction y using MonoidAlgebra.induction_linear with
      | zero => simp
      | add c d hc hd => rw [mul_add, map_add, map_add, mul_add, hc, hd]
      | single h s => simp [MonoidAlgebra.single_mul_single, augLin_single]
  map_zero' := map_zero (augLin R G)
  map_add' := map_add (augLin R G)
  commutes' r := by
    change augLin R G (algebraMap R (MonoidAlgebra R G) r) = r
    rw [Algebra.algebraMap_eq_smul_one, map_smul, show (1 : MonoidAlgebra R G) =
      MonoidAlgebra.single 1 1 from rfl, augLin_single, smul_eq_mul, mul_one]

private theorem augHom_single (R : Type u) [CommRing R] {G : Type u} [CommGroup G]
    (g : G) (r : R) : augHom R G (MonoidAlgebra.single g r) = r :=
  augLin_single R g r

private theorem augHom_zpowAlgHom (R : Type u) [CommRing R] {G : Type u} [CommGroup G]
    (k : ℤ) (x : MonoidAlgebra R G) :
    augHom R G (zpowAlgHom R k x) = augHom R G x := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]
  | single g r => rw [zpowAlgHom_single, augHom_single, augHom_single]

private theorem leftRegular_apply_eq_single_mul (R : Type u) [CommRing R] {G : Type u} [CommGroup G]
    (g : G) (x : MonoidAlgebra R G) :
    (Representation.leftRegular R G) g x = MonoidAlgebra.single g (1 : R) * x := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => simp [map_add, mul_add, ha, hb]
  | single h r => simp [MonoidAlgebra.single_mul_single]

private def sigmaElem (R : Type u) [CommRing R] {G : Type u} [CommGroup G] (h : G) :
    ℤ → MonoidAlgebra R G
  | Int.ofNat n => ∑ i ∈ Finset.range n, MonoidAlgebra.single (h ^ i) (1 : R)
  | Int.negSucc n =>
    - ∑ i ∈ Finset.range (n + 1), MonoidAlgebra.single (h ^ (-((i : ℤ) + 1))) (1 : R)

private theorem single_sub_one_mul_sigmaElem (R : Type u) [CommRing R] {G : Type u} [CommGroup G]
    (h : G) (k : ℤ) :
    (MonoidAlgebra.single h (1 : R) - 1) * sigmaElem R h k =
      MonoidAlgebra.single (h ^ k) (1 : R) - 1 := by
  cases k with
  | ofNat n =>
    simp only [sigmaElem, Finset.mul_sum, sub_mul, one_mul, MonoidAlgebra.single_mul_single,
      mul_one, ← pow_succ']
    rw [Finset.sum_range_sub (fun i ↦ MonoidAlgebra.single (h ^ i) (1 : R)) n, pow_zero]
    simp [MonoidAlgebra.one_def]
  | negSucc n =>
    simp only [sigmaElem, mul_neg, Finset.mul_sum, sub_mul, one_mul,
      MonoidAlgebra.single_mul_single, mul_one, ← Finset.sum_neg_distrib, neg_sub]
    have hstep : ∀ i : ℕ, h * h ^ (-((i : ℤ) + 1)) = h ^ (-(i : ℤ)) := fun i ↦ by
      rw [← zpow_one_add]
      congr 1
      omega
    have hsum : ∑ i ∈ Finset.range (n + 1),
        (MonoidAlgebra.single (h ^ (-((i : ℤ) + 1))) (1 : R) -
          MonoidAlgebra.single (h * h ^ (-((i : ℤ) + 1))) (1 : R)) =
        ∑ i ∈ Finset.range (n + 1),
          (MonoidAlgebra.single (h ^ (-((i + 1 : ℕ) : ℤ))) (1 : R) -
            MonoidAlgebra.single (h ^ (-(i : ℤ))) (1 : R)) :=
      Finset.sum_congr rfl fun i _ ↦ by
        rw [hstep i]
        push_cast
        rfl
    rw [hsum, Finset.sum_range_sub
      (fun i ↦ MonoidAlgebra.single (h ^ (-(i : ℤ))) (1 : R)) (n + 1)]
    simp [Int.negSucc_eq, MonoidAlgebra.one_def]

private theorem sigmaElem_add_one (R : Type u) [CommRing R] {G : Type u} [CommGroup G]
    (h : G) (t : ℤ) :
    sigmaElem R h (t + 1) - sigmaElem R h t = MonoidAlgebra.single (h ^ t) (1 : R) := by
  cases t with
  | ofNat n =>
    change sigmaElem R h (Int.ofNat (n + 1)) - sigmaElem R h (Int.ofNat n) = _
    simp [sigmaElem, Finset.sum_range_succ]
  | negSucc n =>
    cases n with
    | zero =>
      change sigmaElem R h (Int.ofNat 0) - sigmaElem R h (Int.negSucc 0) = _
      simp [sigmaElem]
    | succ m =>
      change sigmaElem R h (Int.negSucc m) - sigmaElem R h (Int.negSucc (m + 1)) = _
      simp only [sigmaElem, Finset.sum_range_succ, sub_neg_eq_add, neg_add_cancel_left]
      congr 2

private theorem augHom_sigmaElem (R : Type u) [CommRing R] {G : Type u} [CommGroup G]
    (h : G) (k : ℤ) : augHom R G (sigmaElem R h k) = (k : R) := by
  cases k with
  | ofNat n => simp [sigmaElem, augHom_single]
  | negSucc n => simp [sigmaElem, augHom_single, Int.negSucc_eq]

private def normElem (R : Type u) [CommRing R] (G : Type u) [Fintype G] :
    MonoidAlgebra R G :=
  ∑ x : G, MonoidAlgebra.single x (1 : R)

private theorem single_mul_normElem (R : Type u) [CommRing R] {G : Type u} [CommGroup G]
    [Fintype G] (y : G) :
    MonoidAlgebra.single y (1 : R) * normElem R G = normElem R G := by
  simp only [normElem, Finset.mul_sum, MonoidAlgebra.single_mul_single, mul_one]
  exact Fintype.sum_equiv (Equiv.mulLeft y) _ _ fun _ ↦ rfl

private theorem leftRegular_norm_apply (R : Type u) [CommRing R] {G : Type u} [CommGroup G]
    [Fintype G] (x : MonoidAlgebra R G) :
    (Rep.leftRegular R G).norm.asHom.hom x = normElem R G * x := by
  change (∑ g : G, (Representation.leftRegular R G) g) x = normElem R G * x
  simp only [LinearMap.coe_sum, Finset.sum_apply, normElem, Finset.sum_mul,
    leftRegular_apply_eq_single_mul]

private def finOrderEquiv {G : Type u} [CommGroup G] [Fintype G]
    (h : G) (hh : ∀ x, x ∈ Subgroup.zpowers h) : Fin (Fintype.card G) ≃ G :=
  have hord : orderOf h = Fintype.card G := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hh, Nat.card_eq_fintype_card]
  Equiv.ofBijective (fun a : Fin (Fintype.card G) ↦ h ^ (a : ℕ))
    ((Fintype.bijective_iff_injective_and_card _).2
      ⟨fun a b hab ↦ Fin.ext <| by
        dsimp only at hab
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact pow_ne_one_of_lt_orderOf (by omega) (by omega : b.1 - a.1 < orderOf h)
            (by rw [← mul_right_inj (h ^ a.1), ← pow_add, Nat.add_sub_of_le hlt.le, mul_one, hab])
        · exact pow_ne_one_of_lt_orderOf (by omega) (by omega : a.1 - b.1 < orderOf h)
            (by rw [← mul_right_inj (h ^ b.1), ← pow_add, Nat.add_sub_of_le hgt.le, mul_one,
              hab.symm]),
       Fintype.card_fin _⟩)

private theorem zpowAlgHom_normElem_mul_sigmaElem (R : Type u) [CommRing R] {G : Type u}
    [CommGroup G] [Fintype G] (h : G) (hh : ∀ x, x ∈ Subgroup.zpowers h) (k : ℤ) :
    zpowAlgHom R k (normElem R G) * sigmaElem R h k = (k : R) • normElem R G := by
  let d := Fintype.card G
  have hd_pos : 0 < d := Fintype.card_pos
  have hord : orderOf h = d := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hh, Nat.card_eq_fintype_card]
  have hpow_d : h ^ d = 1 := by rw [← hord, pow_orderOf_eq_one]
  let eG : Fin d ≃ G := finOrderEquiv h hh
  have hN : normElem R G = ∑ a : Fin d, MonoidAlgebra.single (h ^ (a : ℕ)) (1 : R) := by
    unfold normElem
    exact (Fintype.sum_equiv eG (fun a ↦ MonoidAlgebra.single (h ^ (a : ℕ)) (1 : R))
      (fun x ↦ MonoidAlgebra.single x (1 : R)) fun _ ↦ rfl).symm
  have hnat : ∀ m : ℕ, zpowAlgHom R (m : ℤ) (normElem R G) * sigmaElem R h (m : ℤ) =
      (m : R) • normElem R G := fun m ↦ by
    rcases Nat.eq_zero_or_pos m with rfl | hm_pos
    · simp [sigmaElem]
    have hL : zpowAlgHom R (m : ℤ) (normElem R G) * sigmaElem R h (m : ℤ) =
        ∑ p : Fin d × Fin m, MonoidAlgebra.single (h ^ (m * p.1.1 + p.2.1)) (1 : R) := by
      rw [hN, map_sum]
      change (∑ a : Fin d, zpowAlgHom R (m : ℤ) (MonoidAlgebra.single (h ^ (a : ℕ)) (1 : R))) *
          (∑ b ∈ Finset.range m, MonoidAlgebra.single (h ^ b) (1 : R)) = _
      rw [← Fin.sum_univ_eq_sum_range, Finset.sum_mul_sum, ← Finset.sum_product']
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [zpowAlgHom_single, zpow_natCast, ← pow_mul, mul_comm p.1.1 m,
        MonoidAlgebra.single_mul_single, mul_one, pow_add]
    rw [hL]
    let e₁ : Fin d × Fin m ≃ Fin (m * d) :=
      { toFun p := ⟨m * p.1.1 + p.2.1, by nlinarith [p.1.2, p.2.2]⟩
        invFun k := ⟨⟨k.1 / m, Nat.div_lt_of_lt_mul k.2⟩, ⟨k.1 % m, Nat.mod_lt _ hm_pos⟩⟩
        left_inv p := Prod.ext
          (Fin.ext (by
            dsimp only
            rw [Nat.mul_add_div hm_pos, Nat.div_eq_of_lt p.2.2, add_zero]))
          (Fin.ext (by
            dsimp only
            rw [Nat.mul_add_mod, Nat.mod_eq_of_lt p.2.2]))
        right_inv k := Fin.ext (Nat.div_add_mod k.1 m) }
    let e₂ : Fin m × Fin d ≃ Fin (m * d) :=
      { toFun q := ⟨d * q.1.1 + q.2.1, by nlinarith [q.1.2, q.2.2]⟩
        invFun k :=
          ⟨⟨k.1 / d, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq k.2 (mul_comm m d))⟩,
           ⟨k.1 % d, Nat.mod_lt _ hd_pos⟩⟩
        left_inv q := Prod.ext
          (Fin.ext (by
            dsimp only
            rw [Nat.mul_add_div hd_pos, Nat.div_eq_of_lt q.2.2, add_zero]))
          (Fin.ext (by
            dsimp only
            rw [Nat.mul_add_mod, Nat.mod_eq_of_lt q.2.2]))
        right_inv k := Fin.ext (Nat.div_add_mod k.1 d) }
    rw [Fintype.sum_equiv (e₁.trans e₂.symm) _
        (fun q : Fin m × Fin d ↦ MonoidAlgebra.single (h ^ (q.2 : ℕ)) (1 : R))
        (fun p ↦ by
          have hv : m * p.1.1 + p.2.1 =
              d * ((e₁.trans e₂.symm) p).1.1 + ((e₁.trans e₂.symm) p).2.1 :=
            (congrArg Fin.val (e₂.apply_symm_apply (e₁ p))).symm
          rw [hv, pow_add, pow_mul, hpow_d, one_pow, one_mul]),
      Fintype.sum_prod_type]
    dsimp only
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← hN, ← Nat.cast_smul_eq_nsmul R]
  cases k with
  | ofNat m => simpa using hnat m
  | negSucc n =>
    set m := n + 1
    have hNinv : zpowAlgHom R (-(m : ℤ)) (normElem R G) =
        zpowAlgHom R (m : ℤ) (normElem R G) := by
      simp only [normElem, map_sum, zpowAlgHom_single]
      exact Fintype.sum_equiv (Equiv.inv G) _ _ fun x ↦ by simp [zpow_neg]
    have hsig : sigmaElem R h (Int.negSucc n) =
        -(MonoidAlgebra.single (h ^ (-(m : ℤ))) (1 : R) * sigmaElem R h (m : ℤ)) := by
      change -(∑ i ∈ Finset.range m, MonoidAlgebra.single (h ^ (-((i : ℤ) + 1))) (1 : R)) =
        -(MonoidAlgebra.single (h ^ (-(m : ℤ))) (1 : R) *
          ∑ i ∈ Finset.range m, MonoidAlgebra.single (h ^ i) (1 : R))
      congr 1
      rw [← Fin.sum_univ_eq_sum_range, ← Fin.sum_univ_eq_sum_range, Finset.mul_sum]
      refine Fintype.sum_equiv Fin.revPerm _ _ fun i ↦ ?_
      rw [MonoidAlgebra.single_mul_single, mul_one, ← zpow_natCast, ← zpow_add]
      congr 2
      simp only [Fin.revPerm_apply, Fin.val_rev]
      omega
    have hshift : zpowAlgHom R (m : ℤ) (normElem R G) *
        MonoidAlgebra.single (h ^ (-(m : ℤ))) (1 : R) = zpowAlgHom R (m : ℤ) (normElem R G) := by
      have : MonoidAlgebra.single (h ^ (-(m : ℤ))) (1 : R) =
          zpowAlgHom R (m : ℤ) (MonoidAlgebra.single h⁻¹ (1 : R)) := by
        rw [zpowAlgHom_single, inv_zpow, ← zpow_neg]
      rw [this, ← map_mul, mul_comm, single_mul_normElem]
    rw [show Int.negSucc n = -(m : ℤ) by omega, hNinv, ← show Int.negSucc n = -(m : ℤ) by omega,
      hsig, mul_neg, ← mul_assoc, hshift, hnat m, ← neg_smul, Int.negSucc_eq]
    push_cast
    simp [m]

private def leftRegularZpowMulHom (R : Type u) [CommRing R] {G : Type u} [CommGroup G]
    (k : ℤ) (c : MonoidAlgebra R G) :
    Rep.leftRegular R G ⟶ Rep.res (zpowGroupHom G k) (Rep.leftRegular R G) :=
  Rep.ofHom
    { toFun x := zpowAlgHom R k x * c
      map_add' x y := by rw [map_add, add_mul]
      map_smul' r x := by simp
      isIntertwining' g := by
        apply LinearMap.ext
        intro x
        change zpowAlgHom R k ((Representation.leftRegular R G) g x) * c =
          (Representation.leftRegular R G) (g ^ k) (zpowAlgHom R k x * c)
        rw [leftRegular_apply_eq_single_mul, leftRegular_apply_eq_single_mul, map_mul,
          zpowAlgHom_single, mul_assoc] }

private theorem coinvariants_leftRegular_mk_eq (R : Type u) [CommRing R] {G : Type u} [CommGroup G]
    (a : R) (x : MonoidAlgebra R G) :
    (coinvariantsTprodLeftRegularLEquiv (Rep.trivial R G R).ρ).toModuleIso.hom.hom
        (Rep.coinvariantsTensorMk (Rep.trivial R G R) (Rep.leftRegular R G) a x) =
      augHom R G x * a := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, map_add, add_mul, hx, hy]
  | single y r =>
    simp [augHom_single, smul_eq_mul,
      ofCoinvariantsTprodLeftRegular_mk_tmul_single (Rep.trivial R G R).ρ a y r]

private theorem coinvariants_leftRegularZpowMulHom (R : Type u) [CommRing R] {G : Type u}
    [CommGroup G] (k : ℤ) (c : MonoidAlgebra R G) :
    (zpowGroupHom G k).coinvariantsTensorMap (trivialResHom R (zpowGroupHom G k))
        (leftRegularZpowMulHom R k c) ≫
        (coinvariantsTprodLeftRegularLEquiv (Rep.trivial R G R).ρ).toModuleIso.hom =
      (coinvariantsTprodLeftRegularLEquiv (Rep.trivial R G R).ρ).toModuleIso.hom ≫
        ((augHom R G c) • 𝟙 (ModuleCat.of R R)) := by
  refine Rep.coinvariantsTensor_hom_ext (LinearMap.ext₂ fun a x ↦ ?_)
  simp only [LinearMap.compr₂_apply, ModuleCat.hom_comp, LinearMap.comp_apply,
    ModuleCat.hom_smul, ModuleCat.hom_id, LinearMap.smul_apply, LinearMap.id_apply, smul_eq_mul]
  change (coinvariantsTprodLeftRegularLEquiv (Rep.trivial R G R).ρ).toModuleIso.hom.hom
      (((zpowGroupHom G k).coinvariantsTensorMap (trivialResHom R (zpowGroupHom G k))
        (leftRegularZpowMulHom R k c)).hom
        (Rep.coinvariantsTensorMk (Rep.trivial R G R) (Rep.leftRegular R G) a x)) =
    augHom R G c * (coinvariantsTprodLeftRegularLEquiv (Rep.trivial R G R).ρ).toModuleIso.hom.hom
      (Rep.coinvariantsTensorMk (Rep.trivial R G R) (Rep.leftRegular R G) a x)
  rw [MonoidHom.coinvariantsTensorMap_mk, trivialResHom_apply]
  change (coinvariantsTprodLeftRegularLEquiv (Rep.trivial R G R).ρ).toModuleIso.hom.hom
      (Rep.coinvariantsTensorMk (Rep.trivial R G R) (Rep.leftRegular R G) a
        (zpowAlgHom R k x * c)) = _
  rw [coinvariants_leftRegular_mk_eq, coinvariants_leftRegular_mk_eq, map_mul, augHom_zpowAlgHom]
  ring

/-! ### 2. Infinite cyclic groups -/

/-- For an infinite cyclic group `G` generated by `g`, the standard length-1 resolution
`0 → R[G] --(ρ(g⁻¹)-1)--> R[G] → R → 0` is a pure-degree pure-weight resolution. -/
def pureWeightResInfiniteCyclic (R : Type u) [CommRing R] {G : Type u} [CommGroup G]
    (g : G) (hg : ∀ x, x ∈ Subgroup.zpowers g) (hg' : ¬ IsOfFinOrder g) :
    PureWeightRes R G :=
  let hgen : G := g⁻¹
  have hh : ∀ x, x ∈ Subgroup.zpowers hgen := fun x ↦ by
    rw [Subgroup.zpowers_inv]
    exact hg x
  have hpow_inj : Function.Injective (fun t : ℤ ↦ hgen ^ t) := fun a b hab ↦ by
    dsimp only at hab
    by_contra hne
    have hfin : IsOfFinOrder hgen := by
      rw [isOfFinOrder_iff_pow_eq_one]
      refine ⟨(a - b).natAbs, Int.natAbs_pos.2 (sub_ne_zero.2 hne), ?_⟩
      have h1 : hgen ^ (a - b) = 1 := by rw [zpow_sub, hab, mul_inv_cancel]
      rcases Int.natAbs_eq (a - b) with hpos | hneg
      · rw [← zpow_natCast, ← hpos]
        exact h1
      · have hneg' : ((a - b).natAbs : ℤ) = -(a - b) := by omega
        rw [← zpow_natCast, hneg', zpow_neg, h1, inv_one]
    exact hg' (isOfFinOrder_inv_iff.1 hfin)
  let logH : G → ℤ := fun x ↦ (hh x).choose
  have hlog : ∀ x : G, hgen ^ (logH x) = x := fun x ↦ (hh x).choose_spec
  have hlog_pow : ∀ t : ℤ, logH (hgen ^ t) = t := fun t ↦ hpow_inj (hlog (hgen ^ t))
  let diff1 : Rep.leftRegular R G ⟶ Rep.leftRegular R G :=
    Rep.applyAsHom (Rep.leftRegular R G) hgen - 𝟙 _
  have hdiff1 : ∀ x : MonoidAlgebra R G,
      diff1.hom x = (MonoidAlgebra.single hgen (1 : R) - 1) * x := fun x ↦ by
    simp [diff1, Rep.sub_hom, Rep.applyAsHom, leftRegular_apply_eq_single_mul, sub_mul]
  let K : ChainComplex (Rep.{u} R G) ℕ :=
    { X := fun n ↦ match n with | 0 => Rep.leftRegular R G | 1 => Rep.leftRegular R G | _ + 2 => 0
      d i j := match i, j with | 1, 0 => diff1 | _, _ => 0
      shape i j hij := by
        rcases i with _ | _ | _
        · rcases j with _ | _
          · rfl
          · rfl
        · rcases j with _ | _
          · exact absurd rfl hij
          · rfl
        · rcases j with _ | _
          · rfl
          · rfl
      d_comp_d' i j k hij hjk := by
        obtain rfl : j + 1 = i := by simpa using hij
        obtain rfl : k + 1 = j := by simpa using hjk
        cases k with
        | zero => simp
        | succ _ => simp }
  let aug : Rep.leftRegular R G ⟶ Rep.trivial R G R :=
    Rep.ofHom
      { toFun x := augHom R G x
        map_add' := map_add _
        map_smul' := map_smul _
        isIntertwining' y := by
          apply LinearMap.ext
          intro x
          change augHom R G ((Representation.leftRegular R G) y x) = augHom R G x
          rw [leftRegular_apply_eq_single_mul, map_mul, augHom_single, one_mul] }
  let πK : K ⟶ (ChainComplex.single₀ (Rep.{u} R G)).obj (Rep.trivial R G R) :=
    { f n := match n with | 0 => aug | _ + 1 => 0
      comm' i j h := by
        obtain rfl : j + 1 = i := by simpa using h
        cases j with
        | zero =>
          refine Rep.hom_ext (IntertwiningMap.ext (LinearMap.ext fun x ↦ ?_))
          dsimp only [K]
          change (0 : R) = augHom R G (diff1.hom x)
          rw [hdiff1, map_mul, map_sub, augHom_single, map_one, sub_self, zero_mul]
        | succ j => simp }
  let s : R →ₗ[R] (K.X 0).V := MonoidAlgebra.lsingle 1
  let h0 : MonoidAlgebra R G →ₗ[R] MonoidAlgebra R G :=
    (Finsupp.linearCombination R fun x : G ↦ sigmaElem R hgen (logH x)) ∘ₗ
      (MonoidAlgebra.coeffLinearEquiv R).toLinearMap
  have h0_single : ∀ x : G, h0 (MonoidAlgebra.single x (1 : R)) = sigmaElem R hgen (logH x) :=
    fun x ↦ by
      change Finsupp.linearCombination R _ (Finsupp.single x (1 : R)) = _
      simp
  let hMap : ∀ n, (K.X n).V →ₗ[R] (K.X (n + 1)).V := fun n ↦ match n with | 0 => h0 | _ + 1 => 0
  have hε_s : ∀ r, (πK.f 0).hom (s r) = r := fun r ↦ augHom_single R 1 r
  have hdh0 : ∀ x : (K.X 0).V, (K.d 1 0).hom (hMap 0 x) + s ((πK.f 0).hom x) = x := fun x ↦ by
    change diff1.hom (h0 x) + MonoidAlgebra.lsingle 1 (augHom R G x) = x
    induction x using MonoidAlgebra.induction_linear with
    | zero => simp
    | add a b ha hb =>
      simp only [map_add]
      rw [add_add_add_comm, ha, hb]
    | single y r =>
      have hsm : MonoidAlgebra.single y r = r • MonoidAlgebra.single y (1 : R) := by simp
      rw [hsm, map_smul, map_smul, map_smul, map_smul, ← smul_add]
      congr 1
      rw [hdiff1, h0_single, single_sub_one_mul_sigmaElem, hlog, augHom_single]
      simp [MonoidAlgebra.one_def]
  have hdh_succ : ∀ n (x : (K.X (n + 1)).V),
      (K.d (n + 2) (n + 1)).hom (hMap (n + 1) x) +
        hMap n ((K.d (n + 1) n).hom x) = x := fun n x ↦ by
    cases n with
    | zero =>
      change 0 + h0 (diff1.hom x) = x
      rw [zero_add]
      induction x using MonoidAlgebra.induction_linear with
      | zero => simp
      | add a b ha hb => simp only [map_add, ha, hb]
      | single y r =>
        have hsm : MonoidAlgebra.single y r = r • MonoidAlgebra.single y (1 : R) := by simp
        rw [hsm, map_smul, map_smul]
        congr 1
        rw [hdiff1, sub_mul, one_mul, MonoidAlgebra.single_mul_single, mul_one, map_sub,
          h0_single, h0_single]
        have hl : logH (hgen * y) = logH y + 1 := by
          conv_lhs => rw [← hlog y]
          rw [← zpow_one_add, add_comm 1, hlog_pow]
        rw [hl, sigmaElem_add_one, hlog]
    | succ n =>
      have hsub : Subsingleton (K.X (n + 2)).V :=
        ModuleCat.subsingleton_of_isZero
          ((forget₂ (Rep.{u} R G) (ModuleCat R)).map_isZero (isZero_zero _))
      exact hsub.elim _ _
  let P : ProjectiveResolution (Rep.trivial R G R) :=
    { complex := K
      projective n := match n with
        | 0 => inferInstanceAs (Projective (Rep.leftRegular R G))
        | 1 => inferInstanceAs (Projective (Rep.leftRegular R G))
        | _ + 2 => Projective.of_iso (zeroIsoFreePEmpty R G).symm inferInstance
      π := πK
      quasiIso := quasiIso_of_contractingHomotopy K πK s hMap hε_s hdh0 hdh_succ }
  let C := K.coinvariantsTensorObj (Rep.trivial R G R)
  have hC_d1 : C.d 1 0 = 0 := by
    let he := (coinvariantsTprodLeftRegularLEquiv (Rep.trivial R G R).ρ).toModuleIso
    rw [← cancel_mono he.hom, zero_comp]
    refine Rep.coinvariantsTensor_hom_ext (LinearMap.ext₂ fun a x ↦ ?_)
    simp only [LinearMap.compr₂_apply, ModuleCat.hom_comp, LinearMap.comp_apply]
    change he.hom.hom
      (Rep.coinvariantsTensorMk (Rep.trivial R G R) (Rep.leftRegular R G) a (diff1.hom x)) = 0
    rw [coinvariants_leftRegular_mk_eq, hdiff1, map_mul, map_sub, augHom_single, map_one,
      sub_self, zero_mul, zero_mul]
  let πC (w : ℕ) : C ⟶ C :=
    { f n := if n = w then 𝟙 (C.X n) else 0
      comm' i j h := by
        obtain rfl : j + 1 = i := by simpa using h
        cases j with
        | zero => simp [hC_d1]
        | succ j =>
          exact (((Rep.coinvariantsTensor R G).obj _).map_isZero (isZero_zero _)).eq_of_src _ _ }
  let eC0 : C.X 0 ≅ ModuleCat.of R R :=
    (coinvariantsTprodLeftRegularLEquiv (Rep.trivial R G R).ρ).toModuleIso
  { P := P
    idx := fun n ↦ match n with | 0 => PUnit.{u + 1} | 1 => PUnit.{u + 1} | _ + 2 => PEmpty.{u + 1}
    fintypeIdx := fun n ↦ match n with
      | 0 => inferInstance | 1 => inferInstance | _ + 2 => inferInstance
    freeIso := fun n ↦ match n with
      | 0 => leftRegularIsoFreePUnit R G
      | 1 => leftRegularIsoFreePUnit R G
      | _ + 2 => zeroIsoFreePEmpty R G
    s := s
    h := hMap
    ε_s := hε_s
    dh_zero := hdh0
    dh_succ := hdh_succ
    α k :=
      { f n := match n with
          | 0 => leftRegularZpowMulHom R k 1
          | 1 => leftRegularZpowMulHom R k (sigmaElem R hgen k)
          | _ + 2 => 0
        comm' i j h := by
          obtain rfl : j + 1 = i := by simpa using h
          cases j with
          | zero =>
            refine Rep.hom_ext (IntertwiningMap.ext (LinearMap.ext fun x ↦ ?_))
            change diff1.hom (zpowAlgHom R k x * sigmaElem R hgen k) =
              zpowAlgHom R k (diff1.hom x) * 1
            rw [hdiff1, hdiff1, mul_one, map_mul, map_sub, zpowAlgHom_single, map_one,
              ← single_sub_one_mul_sigmaElem]
            ring
          | succ j => exact (isZero_zero _).eq_of_src _ _ }
    α_zero k := by
      refine Rep.hom_ext (IntertwiningMap.ext (LinearMap.ext fun x ↦ ?_))
      change augHom R G (zpowAlgHom R k x * 1) = augHom R G x
      rw [mul_one, augHom_zpowAlgHom]
    π := πC
    π_eq_zero_of_lt w n h := by simp [πC, Nat.ne_of_lt h]
    π_sum n := by
      rw [Finset.sum_eq_single n (fun w _ hw ↦ by simp [πC, hw.symm])
        (fun h ↦ absurd (Finset.mem_range.2 (Nat.lt_succ_self n)) h)]
      simp only [πC, ↓reduceIte]
      rfl
    π_mul u v := by
      ext n : 1
      by_cases huv : u = v
      · subst huv
        by_cases hnu : n = u
        · simp only [HomologicalComplex.comp_f, πC, hnu, ↓reduceIte]
          exact Category.id_comp _
        · simp [πC, hnu]
      · by_cases hnu : n = u
        · simp [πC, hnu, huv]
        · simp [πC, hnu, huv]
    π_zpow k n := by
      rw [Finset.sum_eq_single n (fun w _ hw ↦ by simp [πC, hw.symm])
        (fun h ↦ absurd (Finset.mem_range.2 (Nat.lt_succ_self n)) h)]
      simp only [πC, ↓reduceIte]
      rcases n with _ | _ | n
      · have h := coinvariants_leftRegularZpowMulHom R k (1 : MonoidAlgebra R G)
        rw [map_one, one_smul] at h
        rw [MonoidHom.coinvariantsTensorChainMap_f, ← cancel_mono eC0.hom]
        dsimp only [C, K, eC0, HomologicalComplex.coinvariantsTensorObj,
          Functor.mapHomologicalComplex_obj_X]
        rw [h, pow_zero, one_smul, Category.comp_id, Category.id_comp]
      · have h := coinvariants_leftRegularZpowMulHom R k (sigmaElem R hgen k)
        rw [augHom_sigmaElem] at h
        rw [MonoidHom.coinvariantsTensorChainMap_f, ← cancel_mono eC0.hom]
        dsimp only [C, K, eC0, HomologicalComplex.coinvariantsTensorObj,
          Functor.mapHomologicalComplex_obj_X]
        rw [h, pow_one, Linear.comp_smul, Linear.smul_comp, Category.comp_id, Category.id_comp]
      · exact (((Rep.coinvariantsTensor R G).obj _).map_isZero (isZero_zero _)).eq_of_src _ _
    r₀ :=
      { f n := match n with | 0 => eC0.hom | _ + 1 => 0
        comm' i j h := by
          obtain rfl : j + 1 = i := by simpa using h
          cases j with
          | zero =>
            have h0 : (0 : C.X 1 ⟶ ((ChainComplex.single₀ (ModuleCat.{u} R)).obj
                (ModuleCat.of R R)).X 1) ≫
                ((ChainComplex.single₀ (ModuleCat.{u} R)).obj (ModuleCat.of R R)).d 1 0 = 0 :=
              zero_comp
            exact h0.trans (by rw [hC_d1, zero_comp])
          | succ j => simp }
    i₀ :=
      { f n := match n with | 0 => eC0.inv | _ + 1 => 0
        comm' i j h := by
          obtain rfl : j + 1 = i := by simpa using h
          cases j with
          | zero => exact (HomologicalComplex.isZero_single_obj_X _ 0 _ 1 (by omega)).eq_of_src _ _
          | succ j => simp }
    r₀_comp_i₀ := by
      ext n : 1
      cases n with
      | zero => exact eC0.hom_inv_id
      | succ n => simp [πC]
    π_one_homology q hq := by
      have hf : (πC 1).f q = (0 : C ⟶ C).f q := by simp [πC, show q ≠ 1 by omega]
      rw [homologyMap_eq_of_f_eq hf, HomologicalComplex.homologyMap_zero] }

/-- The infinite-cyclic resolution `pureWeightResInfiniteCyclic` has pure degree. -/
theorem pureWeightResInfiniteCyclic_isPureDeg (R : Type u) [CommRing R] {G : Type u} [CommGroup G]
    (g : G) (hg : ∀ x, x ∈ Subgroup.zpowers g) (hinf : ¬IsOfFinOrder g) :
    (pureWeightResInfiniteCyclic R g hg hinf).IsPureDeg := by
  intro w n hwn
  dsimp only [pureWeightResInfiniteCyclic]
  exact ite_eq_right fun h ↦ absurd h.symm hwn

/-! ### 3. Finite cyclic groups -/

private theorem finiteCyclic_d_apply (R : Type u) [CommRing R] {G : Type u} [CommGroup G]
    [Fintype G] (hgen : G) (hh : ∀ x, x ∈ Subgroup.zpowers hgen) (j : ℕ)
    (x : MonoidAlgebra R G) :
    ((Rep.FiniteCyclicGroup.resolution R hgen hh).complex.d (j + 1) j).hom x =
      if Even (j + 1) then normElem R G * x
      else (MonoidAlgebra.single hgen (1 : R) - 1) * x := by
  by_cases hj : Even (j + 1)
  · simp only [hj, ↓reduceIte]
    have hd : (Rep.FiniteCyclicGroup.resolution R hgen hh).complex.d (j + 1) j =
        (Rep.leftRegular R G).norm.asHom := by
      simp [Rep.FiniteCyclicGroup.resolution, Rep.FiniteCyclicGroup.chainComplexFunctor,
        HomologicalComplex.alternatingConst_d, hj]
      rfl
    exact (congrArg (fun f : Rep.leftRegular R G ⟶ Rep.leftRegular R G ↦ f.hom x) hd).trans
      (leftRegular_norm_apply R x)
  · simp only [hj, ↓reduceIte]
    have hd : (Rep.FiniteCyclicGroup.resolution R hgen hh).complex.d (j + 1) j =
        Rep.applyAsHom (Rep.leftRegular R G) hgen - 𝟙 _ := by
      simp [Rep.FiniteCyclicGroup.resolution, Rep.FiniteCyclicGroup.chainComplexFunctor,
        HomologicalComplex.alternatingConst_d, hj]
      rfl
    refine (congrArg (fun f : Rep.leftRegular R G ⟶ Rep.leftRegular R G ↦ f.hom x) hd).trans ?_
    change ((Representation.leftRegular R G) hgen x) - x = _
    rw [leftRegular_apply_eq_single_mul, sub_mul, one_mul]

private theorem finiteCyclic_pi_zero_apply (R : Type u) [CommRing R] {G : Type u} [CommGroup G]
    [Fintype G] (hgen : G) (hh : ∀ x, x ∈ Subgroup.zpowers hgen) (x : MonoidAlgebra R G) :
    (((Rep.FiniteCyclicGroup.resolution R hgen hh).π.f 0).hom x : R) = augHom R G x := by
  have hlin : ((Rep.FiniteCyclicGroup.resolution R hgen hh).π.f 0).hom.toLinearMap =
      augLin R G := by
    refine MonoidAlgebra.lhom_ext' fun y ↦ LinearMap.ext_ring ?_
    change ((Rep.trivial R G R).leftRegularHom (1 : R)).hom (MonoidAlgebra.single y 1) =
      augLin R G (MonoidAlgebra.single y 1)
    simp [augLin_single]
  exact LinearMap.congr_fun hlin x

private def finiteCyclicZpowLift (R : Type u) [CommRing R] {G : Type u} [CommGroup G] [Fintype G]
    (g : G) (hg : ∀ x, x ∈ Subgroup.zpowers g) (k : ℤ) :
    (Rep.FiniteCyclicGroup.resolution R g⁻¹
        ((@Subgroup.zpowers_inv G ..).symm ▸ hg)).complex ⟶
      ((Rep.resFunctor (zpowGroupHom G k)).mapHomologicalComplex _).obj
        (Rep.FiniteCyclicGroup.resolution R g⁻¹
          ((@Subgroup.zpowers_inv G ..).symm ▸ hg)).complex where
  f n :=
    if Even n then (k : R) ^ (n / 2) • leftRegularZpowMulHom R k 1
    else (k : R) ^ (n / 2) • leftRegularZpowMulHom R k (sigmaElem R g⁻¹ k)
  comm' i j h := by
    obtain rfl : j + 1 = i := by simpa using h
    have hh : ∀ x, x ∈ Subgroup.zpowers g⁻¹ := fun x ↦ by
      rw [Subgroup.zpowers_inv]
      exact hg x
    refine Rep.hom_ext (IntertwiningMap.ext (LinearMap.ext fun x ↦ ?_))
    let x' : MonoidAlgebra R G := x
    by_cases hj : Even (j + 1)
    · have hje : ¬ Even j := by rwa [Nat.even_add_one] at hj
      have hdiv : (j + 1) / 2 = j / 2 + 1 := by
        obtain ⟨m, rfl⟩ := Nat.not_even_iff_odd.1 hje
        omega
      have hd1 := finiteCyclic_d_apply R g⁻¹ hh j
        ((k : R) ^ ((j + 1) / 2) • (zpowAlgHom R k x' * 1))
      simp only [hj, ↓reduceIte] at hd1
      have hd2 := finiteCyclic_d_apply R g⁻¹ hh j x'
      simp only [hj, ↓reduceIte] at hd2
      simp only [hj, hje, ↓reduceIte]
      refine hd1.trans ?_
      change normElem R G * ((k : R) ^ ((j + 1) / 2) • (zpowAlgHom R k x' * 1)) =
        (k : R) ^ (j / 2) •
          (zpowAlgHom R k
            (((Rep.FiniteCyclicGroup.resolution R g⁻¹ hh).complex.d (j + 1) j).hom x') *
              sigmaElem R g⁻¹ k)
      rw [hd2, hdiv, pow_succ, map_mul, mul_right_comm,
        zpowAlgHom_normElem_mul_sigmaElem R g⁻¹ hh k, mul_one,
        smul_mul_assoc, mul_smul_comm, smul_smul]
    · have hje : Even j := by rwa [Nat.even_add_one, not_not] at hj
      have hdiv : (j + 1) / 2 = j / 2 := by
        obtain ⟨m, rfl⟩ := hje
        omega
      have hd1 := finiteCyclic_d_apply R g⁻¹ hh j
        ((k : R) ^ ((j + 1) / 2) • (zpowAlgHom R k x' * sigmaElem R g⁻¹ k))
      simp only [hj, ↓reduceIte] at hd1
      have hd2 := finiteCyclic_d_apply R g⁻¹ hh j x'
      simp only [hj, ↓reduceIte] at hd2
      simp only [hj, hje, ↓reduceIte]
      refine hd1.trans ?_
      change (MonoidAlgebra.single g⁻¹ (1 : R) - 1) *
          ((k : R) ^ ((j + 1) / 2) • (zpowAlgHom R k x' * sigmaElem R g⁻¹ k)) =
        (k : R) ^ (j / 2) •
          (zpowAlgHom R k
            (((Rep.FiniteCyclicGroup.resolution R g⁻¹ hh).complex.d (j + 1) j).hom x') * 1)
      rw [hd2, hdiv, mul_one, map_mul, map_sub, zpowAlgHom_single, map_one,
        ← single_sub_one_mul_sigmaElem, mul_smul_comm]
      congr 1
      ring

private theorem finiteCyclicZpowLift_zero (R : Type u) [CommRing R] {G : Type u} [CommGroup G]
    [Fintype G] (g : G) (hg : ∀ x, x ∈ Subgroup.zpowers g) (k : ℤ) :
    (finiteCyclicZpowLift R g hg k).f 0 ≫
        (Rep.resFunctor (zpowGroupHom G k)).map
          ((Rep.FiniteCyclicGroup.resolution R g⁻¹
            ((@Subgroup.zpowers_inv G ..).symm ▸ hg)).π.f 0) =
      (Rep.FiniteCyclicGroup.resolution R g⁻¹
        ((@Subgroup.zpowers_inv G ..).symm ▸ hg)).π.f 0 ≫
          trivialResHom R (zpowGroupHom G k) := by
  have hh : ∀ x, x ∈ Subgroup.zpowers g⁻¹ := fun x ↦ by
    rw [Subgroup.zpowers_inv]
    exact hg x
  refine Rep.hom_ext (IntertwiningMap.ext (LinearMap.ext fun x ↦ ?_))
  let x' : MonoidAlgebra R G := x
  simp only [finiteCyclicZpowLift, Even.zero, ↓reduceIte, Nat.zero_div, pow_zero, one_smul]
  have h1 := finiteCyclic_pi_zero_apply R g⁻¹ hh (zpowAlgHom R k x' * 1)
  have h2 := finiteCyclic_pi_zero_apply R g⁻¹ hh x'
  refine h1.trans (Eq.trans ?_ h2.symm)
  rw [mul_one, augHom_zpowAlgHom]

private theorem finiteCyclicZpowLift_coinvariants_f (R : Type u) [CommRing R] {G : Type u}
    [CommGroup G] [Fintype G] (g : G) (hg : ∀ x, x ∈ Subgroup.zpowers g) (k : ℤ) (n : ℕ) :
    ((zpowGroupHom G k).coinvariantsTensorChainMap (trivialResHom R (zpowGroupHom G k))
        (finiteCyclicZpowLift R g hg k)).f n =
      (k : R) ^ ((n + 1) / 2) • 𝟙 _ := by
  have hh : ∀ x, x ∈ Subgroup.zpowers g⁻¹ := fun x ↦ by
    rw [Subgroup.zpowers_inv]
    exact hg x
  let e : ((Rep.coinvariantsTensor R G).obj (Rep.trivial R G R)).obj
        ((Rep.FiniteCyclicGroup.resolution R g⁻¹ hh).complex.X n) ≅ ModuleCat.of R R :=
    (coinvariantsTprodLeftRegularLEquiv (Rep.trivial R G R).ρ).toModuleIso
  rw [MonoidHom.coinvariantsTensorChainMap_f]
  dsimp only [HomologicalComplex.coinvariantsTensorObj, Functor.mapHomologicalComplex_obj_X]
  rw [← cancel_mono e.hom, Linear.smul_comp, Category.id_comp]
  dsimp only [finiteCyclicZpowLift]
  have hsm : ∀ (c : R)
      (f : Rep.leftRegular R G ⟶ Rep.res (zpowGroupHom G k) (Rep.leftRegular R G)),
      (zpowGroupHom G k).coinvariantsTensorMap (trivialResHom R (zpowGroupHom G k)) (c • f) =
        c • (zpowGroupHom G k).coinvariantsTensorMap (trivialResHom R (zpowGroupHom G k)) f :=
    fun c f ↦ Rep.coinvariantsTensor_hom_ext (LinearMap.ext₂ fun a x ↦ by
      simp only [LinearMap.compr₂_apply, ModuleCat.hom_smul, LinearMap.smul_apply]
      change ((zpowGroupHom G k).coinvariantsTensorMap (trivialResHom R (zpowGroupHom G k))
          (c • f)).hom (Rep.coinvariantsTensorMk (Rep.trivial R G R) (Rep.leftRegular R G) a x) =
        c • ((zpowGroupHom G k).coinvariantsTensorMap (trivialResHom R (zpowGroupHom G k)) f).hom
          (Rep.coinvariantsTensorMk (Rep.trivial R G R) (Rep.leftRegular R G) a x)
      rw [MonoidHom.coinvariantsTensorMap_mk, MonoidHom.coinvariantsTensorMap_mk]
      exact map_smul _ c _)
  by_cases hn : Even n
  · simp only [hn, ↓reduceIte]
    have hdiv : (n + 1) / 2 = n / 2 := by
      obtain ⟨m, rfl⟩ := hn
      omega
    have hgoal : (zpowGroupHom G k).coinvariantsTensorMap (trivialResHom R (zpowGroupHom G k))
          ((k : R) ^ (n / 2) • leftRegularZpowMulHom R k 1) ≫
          (coinvariantsTprodLeftRegularLEquiv (Rep.trivial R G R).ρ).toModuleIso.hom =
        (k : R) ^ ((n + 1) / 2) •
          (coinvariantsTprodLeftRegularLEquiv (Rep.trivial R G R).ρ).toModuleIso.hom := by
      rw [hsm, Linear.smul_comp, coinvariants_leftRegularZpowMulHom, map_one, one_smul,
        Category.comp_id, hdiv]
    exact hgoal
  · simp only [hn, ↓reduceIte]
    have hdiv : (n + 1) / 2 = n / 2 + 1 := by
      obtain ⟨m, rfl⟩ := Nat.not_even_iff_odd.1 hn
      omega
    have hgoal : (zpowGroupHom G k).coinvariantsTensorMap (trivialResHom R (zpowGroupHom G k))
          ((k : R) ^ (n / 2) • leftRegularZpowMulHom R k (sigmaElem R g⁻¹ k)) ≫
          (coinvariantsTprodLeftRegularLEquiv (Rep.trivial R G R).ρ).toModuleIso.hom =
        (k : R) ^ ((n + 1) / 2) •
          (coinvariantsTprodLeftRegularLEquiv (Rep.trivial R G R).ρ).toModuleIso.hom := by
      rw [hsm, Linear.smul_comp, coinvariants_leftRegularZpowMulHom, augHom_sigmaElem,
        Linear.comp_smul, Category.comp_id, smul_smul, hdiv, pow_succ]
    exact hgoal

private theorem groupHomologyZpowMap_finiteCyclic_deg (R : Type u) [CommRing R] {G : Type u}
    [CommGroup G] [Finite G] (g : G) (hg : ∀ x, x ∈ Subgroup.zpowers g) (k : ℤ) (n : ℕ) :
    groupHomologyZpowMap R G k n =
      (k : R) ^ ((n + 1) / 2) • 𝟙 (groupHomology (Rep.trivial R G R) n) := by
  let _ := Fintype.ofFinite G
  let P := Rep.FiniteCyclicGroup.resolution R g⁻¹ ((@Subgroup.zpowers_inv G ..).symm ▸ hg)
  let C := P.complex.coinvariantsTensorObj (Rep.trivial R G R)
  let e := groupHomologyIso (Rep.trivial R G R) n P
  have hzero : (finiteCyclicZpowLift R g hg k).f 0 ≫
      (Rep.resFunctor (zpowGroupHom G k)).map (P.π.f 0) = P.π.f 0 := by
    have h := finiteCyclicZpowLift_zero R g hg k
    refine Rep.hom_ext (IntertwiningMap.ext (LinearMap.ext fun x ↦ ?_))
    exact congrArg (fun f : P.complex.X 0 ⟶ _ ↦ f.hom x) h
  have hnat : groupHomologyZpowMap R G k n ≫ e.hom =
      e.hom ≫ HomologicalComplex.homologyMap ((zpowGroupHom G k).coinvariantsTensorChainMap
        (trivialResHom R (zpowGroupHom G k)) (finiteCyclicZpowLift R g hg k)) n :=
    (zpowGroupHom G k).groupHomologyIso_hom_naturality (trivialResHom R (zpowGroupHom G k))
      P P (finiteCyclicZpowLift R g hg k) hzero n
  have hH : HomologicalComplex.homologyMap
      ((zpowGroupHom G k).coinvariantsTensorChainMap (trivialResHom R (zpowGroupHom G k))
        (finiteCyclicZpowLift R g hg k)) n =
      (k : R) ^ ((n + 1) / 2) • 𝟙 (C.homology n) := by
    rw [homologyMap_eq_of_f_eq (g := (k : R) ^ ((n + 1) / 2) • 𝟙 C)
      (finiteCyclicZpowLift_coinvariants_f R g hg k n),
      homologyMap_smul, HomologicalComplex.homologyMap_id]
  rw [hH, Linear.comp_smul, Category.comp_id, ← Category.id_comp e.hom, ← Linear.smul_comp] at hnat
  exact (cancel_mono e.hom).1 hnat

/-- For any finite cyclic group `G` and any commutative ring `R`, the `k`-th power map acts on
`H_{2j-1}(G, R)` (`j ≥ 1`) as multiplication by `k ^ j`. -/
theorem groupHomologyZpowMap_finiteCyclic_odd (R : Type u) [CommRing R] {G : Type u}
    [CommGroup G] [Finite G] (g : G) (hg : ∀ x, x ∈ Subgroup.zpowers g) (k : ℤ) (j : ℕ)
    (hj : 1 ≤ j) :
    groupHomologyZpowMap R G k (2 * j - 1) =
      (k : R) ^ j • 𝟙 (groupHomology (Rep.trivial R G R) (2 * j - 1)) := by
  simpa [show (2 * j - 1 + 1) / 2 = j by omega] using
    groupHomologyZpowMap_finiteCyclic_deg R g hg k (2 * j - 1)

/-- For any finite cyclic group `G` and any commutative ring `R`, the `k`-th power map acts on
`H_{2j}(G, R)` as multiplication by `k ^ j` (in particular, weight `1` at `H₂`). -/
theorem groupHomologyZpowMap_finiteCyclic_even (R : Type u) [CommRing R] {G : Type u}
    [CommGroup G] [Finite G] (g : G) (hg : ∀ x, x ∈ Subgroup.zpowers g) (k : ℤ) (j : ℕ) :
    groupHomologyZpowMap R G k (2 * j) =
      (k : R) ^ j • 𝟙 (groupHomology (Rep.trivial R G R) (2 * j)) := by
  simpa [show (2 * j + 1) / 2 = j by omega] using
    groupHomologyZpowMap_finiteCyclic_deg R g hg k (2 * j)

/-- Pure-weight resolution for a finite cyclic group `G` when `|G|` is a non-zerodivisor in `R`. -/
def pureWeightResFiniteCyclic (R : Type u) [CommRing R] {G : Type u} [CommGroup G] [Fintype G]
    (g : G) (hg : ∀ x, x ∈ Subgroup.zpowers g) (hreg : IsSMulRegular R (Nat.card G : R)) :
    PureWeightRes R G :=
  let hgen : G := g⁻¹
  have hh : ∀ x, x ∈ Subgroup.zpowers hgen := fun x ↦ by
    rw [Subgroup.zpowers_inv]
    exact hg x
  let d := Fintype.card G
  have hd_pos : 0 < d := Fintype.card_pos
  have hord : orderOf hgen = d := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hh, Nat.card_eq_fintype_card]
  have hpow_d : hgen ^ d = 1 := by rw [← hord, pow_orderOf_eq_one]
  let eG : Fin d ≃ G := finOrderEquiv hgen hh
  let P := Rep.FiniteCyclicGroup.resolution R hgen hh
  let s : R →ₗ[R] (P.complex.X 0).V := MonoidAlgebra.lsingle 1
  let h0 : MonoidAlgebra R G →ₗ[R] MonoidAlgebra R G :=
    (Finsupp.linearCombination R fun x : G ↦ sigmaElem R hgen (eG.symm x : ℕ)) ∘ₗ
      (MonoidAlgebra.coeffLinearEquiv R).toLinearMap
  let h1 : MonoidAlgebra R G →ₗ[R] MonoidAlgebra R G :=
    (Finsupp.linearCombination R fun x : G ↦
      if (eG.symm x : ℕ) + 1 = d then MonoidAlgebra.single (1 : G) (1 : R) else 0) ∘ₗ
      (MonoidAlgebra.coeffLinearEquiv R).toLinearMap
  have h0_single : ∀ a : Fin d,
      h0 (MonoidAlgebra.single (hgen ^ (a : ℕ)) (1 : R)) = sigmaElem R hgen (a : ℕ) := fun a ↦ by
    change Finsupp.linearCombination R _ (Finsupp.single (eG a) (1 : R)) = _
    simp
  have h1_single : ∀ a : Fin d,
      h1 (MonoidAlgebra.single (hgen ^ (a : ℕ)) (1 : R)) =
        if (a : ℕ) + 1 = d then MonoidAlgebra.single (1 : G) (1 : R) else 0 := fun a ↦ by
    change Finsupp.linearCombination R _ (Finsupp.single (eG a) (1 : R)) = _
    simp
  have hdh0_base : ∀ x : MonoidAlgebra R G,
      (MonoidAlgebra.single hgen (1 : R) - 1) * h0 x + MonoidAlgebra.lsingle 1 (augHom R G x) =
        x := fun x ↦ by
    induction x using MonoidAlgebra.induction_linear with
    | zero => simp
    | add a b ha hb =>
      simp only [map_add, mul_add]
      rw [add_add_add_comm, ha, hb]
    | single y r =>
      obtain ⟨a, rfl⟩ := eG.surjective y
      have hsm : MonoidAlgebra.single (eG a) r =
          r • MonoidAlgebra.single (hgen ^ (a : ℕ)) (1 : R) := by simp [eG, finOrderEquiv]
      rw [hsm, map_smul, map_smul, map_smul, mul_smul_comm, ← smul_add]
      congr 1
      rw [h0_single, single_sub_one_mul_sigmaElem, zpow_natCast, augHom_single]
      simp [MonoidAlgebra.one_def]
  have hdh1_base : ∀ x : MonoidAlgebra R G,
      normElem R G * h1 x + h0 ((MonoidAlgebra.single hgen (1 : R) - 1) * x) = x := fun x ↦ by
    induction x using MonoidAlgebra.induction_linear with
    | zero => simp
    | add a b ha hb =>
      simp only [map_add, mul_add]
      rw [add_add_add_comm, ha, hb]
    | single y r =>
      obtain ⟨a, rfl⟩ := eG.surjective y
      have hsm : MonoidAlgebra.single (eG a) r =
          r • MonoidAlgebra.single (hgen ^ (a : ℕ)) (1 : R) := by simp [eG, finOrderEquiv]
      rw [hsm, map_smul, mul_smul_comm, mul_smul_comm, map_smul, ← smul_add]
      congr 1
      have hmul : (MonoidAlgebra.single hgen (1 : R) - 1) *
            MonoidAlgebra.single (hgen ^ (a : ℕ)) 1 =
          MonoidAlgebra.single (hgen ^ ((a : ℕ) + 1)) (1 : R) -
            MonoidAlgebra.single (hgen ^ (a : ℕ)) (1 : R) := by
        rw [sub_mul, one_mul, MonoidAlgebra.single_mul_single, mul_one, pow_succ']
      rw [hmul, map_sub, h1_single, h0_single]
      by_cases ha : (a : ℕ) + 1 = d
      · simp only [ha, ↓reduceIte, hpow_d]
        have h00 : h0 (MonoidAlgebra.single (1 : G) (1 : R)) = 0 := by
          simpa [sigmaElem] using h0_single ⟨0, hd_pos⟩
        have hN : normElem R G =
            ∑ i ∈ Finset.range ((a : ℕ) + 1), MonoidAlgebra.single (hgen ^ i) (1 : R) := by
          rw [ha]
          unfold normElem
          rw [(Fintype.sum_equiv eG (fun b ↦ MonoidAlgebra.single (hgen ^ (b : ℕ)) (1 : R))
            (fun z ↦ MonoidAlgebra.single z (1 : R)) fun _ ↦ rfl).symm]
          exact Fin.sum_univ_eq_sum_range (fun i ↦ MonoidAlgebra.single (hgen ^ i) (1 : R)) d
        rw [h00, zero_sub, show MonoidAlgebra.single (1 : G) (1 : R) = 1 from rfl, mul_one, hN]
        simp [sigmaElem, Finset.sum_range_succ]
      · simp only [ha, ↓reduceIte, mul_zero, zero_add]
        have hstep := h0_single ⟨(a : ℕ) + 1, by omega⟩
        simp only at hstep
        rw [hstep]
        simp [sigmaElem, Finset.sum_range_succ]
  have hh1_norm : ∀ x : MonoidAlgebra R G,
      h1 (normElem R G * x) = MonoidAlgebra.lsingle 1 (augHom R G x) := fun x ↦ by
    induction x using MonoidAlgebra.induction_linear with
    | zero => simp
    | add a b ha hb => simp [mul_add, map_add, ha, hb]
    | single y r =>
      have hsm : MonoidAlgebra.single y r = r • MonoidAlgebra.single y (1 : R) := by simp
      rw [hsm, mul_smul_comm, map_smul, map_smul, map_smul]
      congr 1
      rw [mul_comm (normElem R G), single_mul_normElem, augHom_single]
      have hN : normElem R G = ∑ a : Fin d, MonoidAlgebra.single (hgen ^ (a : ℕ)) (1 : R) := by
        unfold normElem
        exact (Fintype.sum_equiv eG (fun b ↦ MonoidAlgebra.single (hgen ^ (b : ℕ)) (1 : R))
          (fun z ↦ MonoidAlgebra.single z (1 : R)) fun _ ↦ rfl).symm
      rw [hN, map_sum, Finset.sum_eq_single ⟨d - 1, by omega⟩]
      · rw [h1_single]
        simp [Nat.sub_add_cancel hd_pos]
      · intro a _ ha
        rw [h1_single]
        simp [show (a : ℕ) + 1 ≠ d from fun h ↦ ha (Fin.ext (by
          dsimp only
          omega))]
      · intro h
        exact absurd (Finset.mem_univ _) h
  let C := P.complex.coinvariantsTensorObj (Rep.trivial R G R)
  let eC := Rep.FiniteCyclicGroup.coinvariantsTensorResolutionIso (Rep.trivial R G R) g hg
  have hC_d_odd : ∀ j : ℕ, C.d (2 * j + 1) (2 * j) = 0 := fun j ↦ by
    rw [← cancel_mono (eC.hom.f (2 * j)), zero_comp, ← eC.hom.comm (2 * j + 1) (2 * j)]
    have hd : (Rep.FiniteCyclicGroup.moduleCatChainComplex (Rep.trivial R G R) g).d
        (2 * j + 1) (2 * j) = 0 := by
      have hrel : (ComplexShape.down ℕ).Rel (2 * j + 1) (2 * j) := rfl
      have hodd : ¬ Even (2 * j + 1) := Nat.not_even_iff_odd.2 ⟨j, rfl⟩
      simp only [Rep.FiniteCyclicGroup.moduleCatChainComplex,
        HomologicalComplex.alternatingConst_d, hrel, hodd, ↓reduceIte]
      refine ModuleCat.hom_ext (LinearMap.ext fun x ↦ ?_)
      change (Rep.applyAsHom (Rep.trivial R G R) g - 𝟙 _).hom x = 0
      simp [Rep.sub_hom, Rep.applyAsHom]
    rw [hd, comp_zero]
  let πC (w : ℕ) : C ⟶ C :=
    { f n := if (n + 1) / 2 = w then 𝟙 (C.X n) else 0
      comm' i j h := by
        obtain rfl : j + 1 = i := by simpa using h
        by_cases hj : Even (j + 1)
        · have hdiv : (j + 1 + 1) / 2 = (j + 1) / 2 := by
            obtain ⟨m, rfl⟩ := Nat.even_add_one.1 hj |> Nat.not_even_iff_odd.1
            omega
          by_cases hw : (j + 1) / 2 = w
          · simp [hdiv, hw]
          · simp [hdiv, hw]
        · obtain ⟨m, hm⟩ := Nat.not_even_iff_odd.1 hj
          have hj2 : j = 2 * m := by omega
          subst hj2
          simp [hC_d_odd m] }
  let eC0 : C.X 0 ≅ ModuleCat.of R R :=
    (coinvariantsTprodLeftRegularLEquiv (Rep.trivial R G R).ρ).toModuleIso
  { P := P
    idx _ := PUnit.{u + 1}
    fintypeIdx _ := inferInstance
    freeIso _ := leftRegularIsoFreePUnit R G
    s := s
    h n := if Even n then h0 else h1
    ε_s r := (finiteCyclic_pi_zero_apply R hgen hh (s r)).trans (augHom_single R 1 r)
    dh_zero x := by
      let x' : MonoidAlgebra R G := x
      let a : MonoidAlgebra R G := (P.complex.d 1 0).hom (h0 x')
      have ha : a = (MonoidAlgebra.single hgen 1 - 1) * h0 x' := by
        have hd := finiteCyclic_d_apply R hgen hh 0 (h0 x')
        have h1 : ¬ Even (0 + 1) := Nat.not_even_one
        simp only [h1, ↓reduceIte] at hd
        exact hd
      let b : MonoidAlgebra R G := s ((P.π.f 0).hom x')
      have hb : b = MonoidAlgebra.lsingle 1 (augHom R G x') :=
        congrArg (MonoidAlgebra.lsingle 1) (finiteCyclic_pi_zero_apply R hgen hh x')
      have hgoal : a + b = x' := by
        rw [ha, hb]
        exact hdh0_base x'
      exact hgoal
    dh_succ n x := by
      let x' : MonoidAlgebra R G := x
      by_cases hn : Even n
      · have hn1 : ¬ Even (n + 1) := by
          rw [Nat.even_add_one]
          exact not_not.2 hn
        have hn2 : Even (n + 2) := Nat.even_add_one.2 hn1
        let a : MonoidAlgebra R G := (P.complex.d (n + 2) (n + 1)).hom (h1 x')
        let b : MonoidAlgebra R G := (P.complex.d (n + 1) n).hom x'
        have ha : a = normElem R G * h1 x' := by
          have hd1 := finiteCyclic_d_apply R hgen hh (n + 1) (h1 x')
          simp only [hn2, ↓reduceIte] at hd1
          exact hd1
        have hb : b = (MonoidAlgebra.single hgen 1 - 1) * x' := by
          have hd2 := finiteCyclic_d_apply R hgen hh n x'
          simp only [hn1, ↓reduceIte] at hd2
          exact hd2
        let lhs1 : MonoidAlgebra R G :=
          (P.complex.d (n + 2) (n + 1)).hom ((if Even (n + 1) then h0 else h1) x')
        have heq1 : lhs1 = a := by
          dsimp only [lhs1]
          simp only [hn1, ↓reduceIte]
          rfl
        have heq2 : (if Even n then h0 else h1) b = h0 b := by simp only [hn, ↓reduceIte]
        have hgoal : lhs1 + (if Even n then h0 else h1) b = x' := by
          rw [heq1, heq2, ha, hb]
          exact hdh1_base x'
        exact hgoal
      · have hn1 : Even (n + 1) := Nat.even_add_one.2 hn
        have hn2 : ¬ Even (n + 2) := Nat.even_add_one.not.2 (not_not.2 hn1)
        let a : MonoidAlgebra R G := (P.complex.d (n + 2) (n + 1)).hom (h0 x')
        let b : MonoidAlgebra R G := (P.complex.d (n + 1) n).hom x'
        have ha : a = (MonoidAlgebra.single hgen 1 - 1) * h0 x' := by
          have hd1 := finiteCyclic_d_apply R hgen hh (n + 1) (h0 x')
          simp only [hn2, ↓reduceIte] at hd1
          exact hd1
        have hb : b = normElem R G * x' := by
          have hd2 := finiteCyclic_d_apply R hgen hh n x'
          simp only [hn1, ↓reduceIte] at hd2
          exact hd2
        let lhs1 : MonoidAlgebra R G :=
          (P.complex.d (n + 2) (n + 1)).hom ((if Even (n + 1) then h0 else h1) x')
        have heq1 : lhs1 = a := by
          dsimp only [lhs1]
          simp only [hn1, ↓reduceIte]
          rfl
        have heq2 : (if Even n then h0 else h1) b = h1 b := by simp only [hn, ↓reduceIte]
        have hgoal : lhs1 + (if Even n then h0 else h1) b = x' := by
          rw [heq1, heq2, ha, hb, hh1_norm]
          exact hdh0_base x'
        exact hgoal
    α := finiteCyclicZpowLift R g hg
    α_zero := finiteCyclicZpowLift_zero R g hg
    π := πC
    π_eq_zero_of_lt w n h := by simp [πC, show (n + 1) / 2 ≠ w by omega]
    π_sum n := by
      rw [Finset.sum_eq_single ((n + 1) / 2)
        (fun w _ hw ↦ by simp [πC, hw.symm])
        (fun h ↦ absurd (Finset.mem_range.2 (by omega)) h)]
      simp only [πC, ↓reduceIte]
      rfl
    π_mul u v := by
      ext n : 1
      by_cases huv : u = v
      · subst huv
        by_cases hnu : (n + 1) / 2 = u
        · simp only [HomologicalComplex.comp_f, πC, hnu, ↓reduceIte]
          exact Category.id_comp _
        · simp [πC, hnu]
      · by_cases hnu : (n + 1) / 2 = u
        · simp [πC, hnu, huv]
        · simp [πC, hnu, huv]
    π_zpow k n := by
      rw [Finset.sum_eq_single ((n + 1) / 2)
        (fun w _ hw ↦ by simp [πC, hw.symm])
        (fun h ↦ absurd (Finset.mem_range.2 (by omega)) h)]
      simp only [πC, ↓reduceIte]
      exact finiteCyclicZpowLift_coinvariants_f R g hg k n
    r₀ :=
      { f n := match n with | 0 => eC0.hom | _ + 1 => 0
        comm' i j h := by
          obtain rfl : j + 1 = i := by simpa using h
          cases j with
          | zero =>
            have h0 : (0 : C.X 1 ⟶ ((ChainComplex.single₀ (ModuleCat.{u} R)).obj
                (ModuleCat.of R R)).X 1) ≫
                ((ChainComplex.single₀ (ModuleCat.{u} R)).obj (ModuleCat.of R R)).d 1 0 = 0 :=
              zero_comp
            exact h0.trans (by rw [hC_d_odd 0, zero_comp])
          | succ j => simp }
    i₀ :=
      { f n := match n with | 0 => eC0.inv | _ + 1 => 0
        comm' i j h := by
          obtain rfl : j + 1 = i := by simpa using h
          cases j with
          | zero => exact (HomologicalComplex.isZero_single_obj_X _ 0 _ 1 (by omega)).eq_of_src _ _
          | succ j => simp }
    r₀_comp_i₀ := by
      ext n : 1
      cases n with
      | zero => exact eC0.hom_inv_id
      | succ n => simp [πC]
    π_one_homology q hq := by
      by_cases hq2 : q = 2
      · subst hq2
        have : NeZero (2 : ℕ) := ⟨by omega⟩
        have : IsCyclic G := ⟨⟨g, hg⟩⟩
        have hsub : Subsingleton (groupHomology (Rep.trivial R G R) 2) :=
          Rep.FiniteCyclicGroup.subsingleton_groupHomology_trivial_of_even R R hreg 2 ⟨1, rfl⟩
        have hz : IsZero (C.homology 2) :=
          (ModuleCat.isZero_iff_subsingleton.2 hsub).of_iso
            (groupHomologyIso (Rep.trivial R G R) 2 P).symm
        exact hz.eq_of_src _ _
      · have hf : (πC 1).f q = (0 : C ⟶ C).f q := by simp [πC, show (q + 1) / 2 ≠ 1 by omega]
        rw [homologyMap_eq_of_f_eq hf, HomologicalComplex.homologyMap_zero] }

end PaperLib.AlgebraicTopology.Homotopy.PostnikovHurewicz.CyclicPowerWeight
