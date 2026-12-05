/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Iwasawa.SouleChernTower.CyclicCohomologyRing

import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Tensor Projective Resolution `P_•(C) ⊗ B_•(H)` for Products with a Finite Cyclic Group

For a finite cyclic group `C = ⟨g⟩`, an arbitrary group `H`, and a commutative ring `k`, this
module constructs the explicit free `k[C × H]`-resolution `cyclicProdResolution k g hg H` of the
trivial representation `Rep.trivial k (C × H) k` obtained by tensoring the two-periodic resolution
`P_•(C)` with the bar resolution `B_•(H)`, together with its explicit `k`-linear contracting
homotopy `sH + sC`.
-/

public noncomputable section

open CategoryTheory Limits MonoidalCategory Rep groupCohomology
open Rep.FiniteCyclicGroup
open TauCeti (cyclicLog pow_cyclicLog cyclicLog_lt cyclicLog_pow cyclicLog_mul)
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.CyclicCohomologyRing

namespace PaperLib.NumberTheory.Iwasawa.SouleChernTower.CyclicProdResolution

universe u

/-- Basis index type `Σ p : Fin (d + 1), Fin (d - p) → H` for the degree-`d` term of the tensor
resolution `P_•(C) ⊗ B_•(H)` (`\label{def:sct-cpr-complex}`). -/
abbrev ProdIdx (H : Type u) (d : ℕ) : Type u :=
  Σ p : Fin (d + 1), Fin (d - p.val) → H

/-- Canonical empty tuple `Fin (n - n) → H` (`\label{def:sct-cpr-complex}`). -/
@[expose] def emptyH (H : Type u) (n : ℕ) : Fin (n - n) → H :=
  fun i ↦ absurd i.2 (by simp)

private theorem eq_emptyH (H : Type u) (n : ℕ) (h : Fin (n - n) → H) : h = emptyH H n :=
  funext fun i ↦ absurd i.2 (by simp)

private theorem eq_emptyH_last (H : Type u) (n : ℕ) (h : Fin (n - (Fin.last n).val) → H) :
    h = emptyH H n :=
  funext fun i ↦ absurd i.2 (by simp)

/-- `Finsupp.mapRange` distributes over finite sums for additive maps. -/
theorem mapRange_finset_sum {α M N ι : Type*} [AddCommMonoid M] [AddCommMonoid N]
    (f : M →+ N) (s : Finset ι) (g : ι → α →₀ M) :
    Finsupp.mapRange f (map_zero f) (∑ i ∈ s, g i) =
      ∑ i ∈ s, Finsupp.mapRange f (map_zero f) (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finsupp.mapRange_add (map_add f), ih, Finset.sum_insert ha]

/-- `Finsupp.mapRange (m * ·)` commutes with `k`-scalar multiplication. -/
theorem mapRange_mulLeft_smul {α R M : Type*} [CommRing R] [Monoid M]
    (m : MonoidAlgebra R M) (r : R) (u : α →₀ MonoidAlgebra R M) :
    (r • u).mapRange (m * ·) (mul_zero m) = r • u.mapRange (m * ·) (mul_zero m) := by
  ext a; simp [Finsupp.mapRange_apply]

private theorem mapRange_mul_sum {α R M ι : Type*} [CommRing R] [Monoid M]
    (m : MonoidAlgebra R M) (s : Finset ι) (g : ι → α →₀ MonoidAlgebra R M) :
    (∑ i ∈ s, g i).mapRange (m * ·) (mul_zero m) =
      ∑ i ∈ s, (g i).mapRange (m * ·) (mul_zero m) :=
  mapRange_finset_sum (AddMonoidHom.mulLeft m) s g

section BasicAlgebra

variable (k : Type u) (C : Type u) [CommRing k] [CommGroup C] (H : Type u) [Group H]

/-- Left `k`-algebra inclusion `k[C] →ₐ[k] k[C × H]` (`\label{def:sct-cpr-complex}`). -/
@[expose] def inlMA : MonoidAlgebra k C →ₐ[k] MonoidAlgebra k (C × H) :=
  MonoidAlgebra.mapDomainAlgHom k k (MonoidHom.inl C H)

/-- Right `k`-algebra inclusion `k[H] →ₐ[k] k[C × H]` (`\label{def:sct-cpr-complex}`). -/
@[expose] def inrMA : MonoidAlgebra k H →ₐ[k] MonoidAlgebra k (C × H) :=
  MonoidAlgebra.mapDomainAlgHom k k (MonoidHom.inr C H)

theorem inlMA_single (c : C) (r : k) :
    inlMA k C H (MonoidAlgebra.single c r) = MonoidAlgebra.single (c, (1 : H)) r := by
  simp [inlMA, MonoidAlgebra.mapDomainAlgHom_apply, MonoidAlgebra.mapDomain_single]

theorem inrMA_single (x : H) (r : k) :
    inrMA k C H (MonoidAlgebra.single x r) = MonoidAlgebra.single ((1 : C), x) r := by
  simp [inrMA, MonoidAlgebra.mapDomainAlgHom_apply, MonoidAlgebra.mapDomain_single]

theorem inlMA_mul_inrMA_comm (a : MonoidAlgebra k C) (b : MonoidAlgebra k H) :
    inlMA k C H a * inrMA k C H b = inrMA k C H b * inlMA k C H a := by
  induction a using MonoidAlgebra.induction_on with
  | of c =>
    rw [MonoidAlgebra.of_apply]
    induction b using MonoidAlgebra.induction_on with
    | of x =>
      rw [MonoidAlgebra.of_apply]
      simp only [inlMA_single, inrMA_single, MonoidAlgebra.single_mul_single, one_mul,
        Prod.mk_mul_mk, mul_one]
    | add _ _ h₁ h₂ => rw [map_add, mul_add, add_mul, h₁, h₂]
    | smul _ _ h => rw [map_smul, mul_smul_comm, smul_mul_assoc, h]
  | add _ _ h₁ h₂ => rw [map_add, add_mul, mul_add, h₁, h₂]
  | smul _ _ h => rw [map_smul, smul_mul_assoc, mul_smul_comm, h]

theorem map_free_single_mul {α β : Type u}
    (f : free k (C × H) α ⟶ free k (C × H) β) (a : α) (m : MonoidAlgebra k (C × H)) :
    f.hom (Finsupp.single a m) =
      (f.hom (Finsupp.single a (MonoidAlgebra.single 1 1))).mapRange (m * ·) (mul_zero m) := by
  induction m using MonoidAlgebra.induction_on with
  | of g₀ =>
    rw [MonoidAlgebra.of_apply,
      show Finsupp.single a (MonoidAlgebra.single g₀ (1 : k)) =
          (free k (C × H) α).ρ g₀ (Finsupp.single a (MonoidAlgebra.single 1 1))
        by simp [Rep.free, Representation.ofMulAction_single], Rep.hom_comm_apply]
    induction f.hom (Finsupp.single a (MonoidAlgebra.single 1 1))
        using Finsupp.induction_linear with
    | zero => simp
    | add _ _ h₁ h₂ => rw [map_add, Finsupp.mapRange_add (mul_add _), h₁, h₂]
    | single b y =>
      rw [Finsupp.mapRange_single]
      induction y using MonoidAlgebra.induction_on with
      | of z =>
        rw [MonoidAlgebra.of_apply, MonoidAlgebra.single_mul_single, one_mul]
        simp [Rep.free, Representation.ofMulAction_single]
      | add _ _ h₁ h₂ => rw [Finsupp.single_add, map_add, mul_add, Finsupp.single_add, h₁, h₂]
      | smul _ _ hy =>
        rw [← Finsupp.smul_single, map_smul, mul_smul_comm, ← Finsupp.smul_single, hy]
  | add _ _ h₁ h₂ =>
    rw [Finsupp.single_add, map_add, h₁, h₂]; ext b; simp [Finsupp.mapRange_apply, add_mul]
  | smul _ _ hm =>
    rw [← Finsupp.smul_single, map_smul, hm]; ext b; simp [Finsupp.mapRange_apply]

/-- Vertical (signed bar) differential `∂_V` on `P_•(C) ⊗ B_•(H)`
(`\label{def:sct-cpr-complex}`). -/
@[expose] def prodDiffV (d : ℕ) :
    free k (C × H) (ProdIdx H (d + 1)) ⟶ free k (C × H) (ProdIdx H d) :=
  freeLift k (C × H) _ fun ⟨p, h⟩ ↦
    Fin.lastCases (motive := fun p : Fin (d + 2) ↦ (Fin (d + 1 - p.val) → H) →
        free k (C × H) (ProdIdx H d))
      (fun _ ↦ 0)
      (fun r h' ↦
        (-1 : k) ^ r.val • (
          Finsupp.single ⟨r, fun i ↦
              (h' ∘ Fin.cast (Nat.succ_sub (Nat.le_of_lt_succ r.2)).symm) i.succ⟩
            (MonoidAlgebra.single (1,
              (h' ∘ Fin.cast (Nat.succ_sub (Nat.le_of_lt_succ r.2)).symm) 0) 1) +
          ∑ j : Fin ((d - r.val) + 1),
            Finsupp.single ⟨r, j.contractNth (· * ·)
                (h' ∘ Fin.cast (Nat.succ_sub (Nat.le_of_lt_succ r.2)).symm)⟩
              (MonoidAlgebra.single (1, 1) ((-1 : k) ^ (j.val + 1))))) p h

theorem prodDiffV_single_last (d : ℕ) (h : Fin (d + 1 - (Fin.last (d + 1)).val) → H) :
    (prodDiffV k C H d).hom (Finsupp.single ⟨Fin.last (d + 1), h⟩ (MonoidAlgebra.single 1 1)) = 0 :=
  by simp [prodDiffV]

theorem prodDiffV_single_castSucc (d : ℕ) (r : Fin (d + 1)) (h : Fin (d + 1 - r.castSucc.val) → H) :
    (prodDiffV k C H d).hom (Finsupp.single ⟨r.castSucc, h⟩ (MonoidAlgebra.single 1 1)) =
      (-1 : k) ^ r.val • (
        Finsupp.single ⟨r, fun i ↦ (h ∘ Fin.cast (Nat.succ_sub (Nat.le_of_lt_succ r.2)).symm)
            i.succ⟩ (MonoidAlgebra.single ((1 : C),
              (h ∘ Fin.cast (Nat.succ_sub (Nat.le_of_lt_succ r.2)).symm) 0) 1) +
        ∑ j : Fin ((d - r.val) + 1), Finsupp.single ⟨r, j.contractNth (· * ·)
            (h ∘ Fin.cast (Nat.succ_sub (Nat.le_of_lt_succ r.2)).symm)⟩
          (MonoidAlgebra.single ((1 : C), (1 : H)) ((-1 : k) ^ (j.val + 1)))) := by
  simp [prodDiffV]

theorem prodDiffV_single_of_val_eq_last (d : ℕ) (p : Fin (d + 2)) (hp : p.val = d + 1)
    (h : Fin (d + 1 - p.val) → H) :
    (prodDiffV k C H d).hom (Finsupp.single ⟨p, h⟩ (MonoidAlgebra.single 1 1)) = 0 := by
  obtain rfl : p = Fin.last (d + 1) := Fin.ext hp; exact prodDiffV_single_last k C H d h

theorem prodDiffV_single_of_val_eq (d : ℕ) (p : Fin (d + 2)) (r : Fin (d + 1))
    (hp : p.val = r.val) (h : Fin (d + 1 - p.val) → H) :
    (prodDiffV k C H d).hom (Finsupp.single ⟨p, h⟩ (MonoidAlgebra.single 1 1)) =
      (-1 : k) ^ r.val • (
        Finsupp.single ⟨r, fun i ↦ (h ∘ Fin.cast (by omega : d - r.val + 1 = d + 1 - p.val))
            i.succ⟩ (MonoidAlgebra.single ((1 : C),
              (h ∘ Fin.cast (by omega : d - r.val + 1 = d + 1 - p.val)) 0) 1) +
        ∑ j : Fin ((d - r.val) + 1), Finsupp.single ⟨r, j.contractNth (· * ·)
            (h ∘ Fin.cast (by omega : d - r.val + 1 = d + 1 - p.val))⟩
          (MonoidAlgebra.single ((1 : C), (1 : H)) ((-1 : k) ^ (j.val + 1)))) := by
  obtain rfl : p = r.castSucc := Fin.ext hp; exact prodDiffV_single_castSucc k C H d r h

private theorem prodDiffV_comp_prodDiffV_shift (s q : ℕ) (h : Fin (s + q + 2 - s) → H) :
    (prodDiffV k C H (s + q)).hom ((prodDiffV k C H (s + q + 1)).hom
      (Finsupp.single ⟨⟨s, by omega⟩, h⟩ (MonoidAlgebra.single 1 1))) = 0 := by
  let embed : ∀ m : ℕ, free k H (Fin m → H) →ₗ[k]
      free k (C × H) (ProdIdx H (s + m)) := fun m ↦
    Finsupp.lmapDomain (MonoidAlgebra k (C × H)) k (fun (v : Fin m → H) ↦
      (⟨⟨s, by omega⟩, v ∘ Fin.cast (by dsimp; omega)⟩ : ProdIdx H (s + m))) ∘ₗ
    Finsupp.mapRange.linearMap (inrMA k C H).toLinearMap
  have hbar0 : (Rep.barComplex.d k H q).hom ((Rep.barComplex.d k H (q + 1)).hom
      (Finsupp.single (h ∘ Fin.cast (by omega)) (MonoidAlgebra.single 1 1))) = 0 := by
    have hd2 := ConcreteCategory.congr_hom ((Rep.barComplex k H).d_comp_d (q + 1 + 1) (q + 1) q)
      (Finsupp.single (h ∘ Fin.cast (by omega)) (MonoidAlgebra.single 1 1))
    simpa [Rep.barComplex.d_def] using hd2
  have hcomm : ∀ (m : ℕ) (u : free k H (Fin (m + 1) → H)),
      (prodDiffV k C H (s + m)).hom (embed (m + 1) u) =
        (-1 : k) ^ s • embed m ((Rep.barComplex.d k H m).hom u) := by
    intro m u
    induction u using Finsupp.induction_linear with
    | zero => simp
    | add _ _ hu₁ hu₂ => simp [hu₁, hu₂, smul_add]
    | single v a =>
      induction a using MonoidAlgebra.induction_on with
      | of x =>
        rw [MonoidAlgebra.of_apply]
        have h1 : embed (m + 1) (Finsupp.single v (MonoidAlgebra.single x 1)) =
            Finsupp.single ⟨⟨s, by omega⟩, v ∘ Fin.cast (by dsimp; omega)⟩
              (inrMA k C H (MonoidAlgebra.single x 1)) := by simp [embed]
        have hsH : Finsupp.single v (MonoidAlgebra.single x (1 : k)) =
            (free k H (Fin (m + 1) → H)).ρ x
              (Finsupp.single v (MonoidAlgebra.single 1 1)) := by
          simp [Rep.free, Representation.ofMulAction_single]
        have hact : ∀ (w : Fin m → H) (y : H) (c : k),
            embed m ((free k H (Fin m → H)).ρ x
              (Finsupp.single w (MonoidAlgebra.single y c))) =
            Finsupp.single ⟨⟨s, by omega⟩, w ∘ Fin.cast (by dsimp; omega)⟩
              (MonoidAlgebra.single (1, x * y) c) := fun w y c ↦ by
          simp [embed, Rep.free, Representation.ofMulAction_single, inrMA_single]
        rw [h1, map_free_single_mul,
          prodDiffV_single_of_val_eq k C H (s + m) ⟨s, by omega⟩ ⟨s, by omega⟩ rfl,
          hsH, Rep.hom_comm_apply, Rep.barComplex.d_single,
          mapRange_mulLeft_smul, Finsupp.mapRange_add (mul_add _), Finsupp.mapRange_single,
          mapRange_mul_sum, map_add, map_sum, map_add, map_sum,
          hact, Finset.sum_congr rfl fun j _ ↦ hact _ _ _]
        simp only [inrMA_single, Finsupp.mapRange_single, MonoidAlgebra.single_mul_single,
          Prod.mk_mul_mk, one_mul, mul_one]
        refine congrArg ((-1 : k) ^ s • ·) (congrArg₂ (· + ·) ?_ ?_)
        · congr 1
        · refine Finset.sum_nbij'
            (fun j ↦ j.cast (by omega)) (fun j ↦ j.cast (by omega))
            (fun _ _ ↦ Finset.mem_univ _) (fun _ _ ↦ Finset.mem_univ _)
            (fun _ _ ↦ by ext; rfl) (fun _ _ ↦ by ext; rfl) fun j _ ↦ ?_
          congr 1
      | add _ _ h₁ h₂ => simp only [Finsupp.single_add, map_add, h₁, h₂, smul_add]
      | smul _ _ ha =>
        rw [← Finsupp.smul_single, map_smul, map_smul, map_smul, ha, map_smul, smul_comm]
  have h1 : embed (q + 2) (Finsupp.single (h ∘ Fin.cast (by omega))
      (MonoidAlgebra.single 1 1)) =
      Finsupp.single ⟨⟨s, by omega⟩, h⟩ (MonoidAlgebra.single 1 1) := by
    simp only [embed, LinearMap.comp_apply, Finsupp.mapRange.linearMap_apply,
      Finsupp.mapRange_single, AlgHom.toLinearMap_apply, inrMA_single,
      Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
    congr 1
  rw [← h1]
  change (prodDiffV k C H (s + q)).hom ((prodDiffV k C H (s + (q + 1))).hom
    (embed ((q + 1) + 1) _)) = 0
  rw [hcomm (q + 1), map_smul, hcomm q, hbar0, map_zero, smul_zero, smul_zero]

private theorem prodDiffV_comp_prodDiffV (d : ℕ) :
    prodDiffV k C H (d + 1) ≫ prodDiffV k C H d = 0 := by
  refine free_ext _ _ _ _ _ fun ⟨p, h⟩ ↦ ?_
  rw [Rep.hom_comp, Representation.IntertwiningMap.comp_apply, Rep.zero_hom]
  change (prodDiffV k C H d).hom ((prodDiffV k C H (d + 1)).hom
    (Finsupp.single ⟨p, h⟩ (MonoidAlgebra.single 1 1))) = 0
  refine Fin.lastCases (motive := fun p : Fin (d + 3) ↦ ∀ h : Fin (d + 2 - p.val) → H,
      (prodDiffV k C H d).hom ((prodDiffV k C H (d + 1)).hom
        (Finsupp.single ⟨p, h⟩ (MonoidAlgebra.single 1 1))) = 0)
    (fun h ↦ by rw [prodDiffV_single_last, map_zero])
    (fun r ↦ Fin.lastCases (motive := fun r : Fin (d + 2) ↦
        ∀ h : Fin (d + 2 - r.castSucc.val) → H,
          (prodDiffV k C H d).hom ((prodDiffV k C H (d + 1)).hom
            (Finsupp.single ⟨r.castSucc, h⟩ (MonoidAlgebra.single 1 1))) = 0)
      (fun h ↦ by
        rw [prodDiffV_single_castSucc, map_smul, map_add, map_sum,
          map_free_single_mul, prodDiffV_single_last, Finsupp.mapRange_zero, zero_add,
          Finset.sum_eq_zero (fun _ _ ↦ by
            rw [map_free_single_mul, prodDiffV_single_last, Finsupp.mapRange_zero]), smul_zero])
      (fun s h ↦ by
        obtain ⟨q, hq⟩ : ∃ q, d = s.val + q := ⟨d - s.val, by omega⟩
        have hstep : ∀ (d' : ℕ) (_ : d' = s.val + q) (p' : Fin (d' + 3))
            (_ : p'.val = s.val) (h' : Fin (d' + 2 - p'.val) → H),
            (prodDiffV k C H d').hom ((prodDiffV k C H (d' + 1)).hom
              (Finsupp.single ⟨p', h'⟩ (MonoidAlgebra.single 1 1))) = 0 := by
          rintro _ rfl ⟨pv, hlt⟩ hp' h'; dsimp only at hp'; subst hp'
          exact prodDiffV_comp_prodDiffV_shift k C H s.val q h'
        exact hstep d hq s.castSucc.castSucc rfl h) r) p h

/-- Augmentation `ε : (P_•(C) ⊗ B_•(H))_0 ⟶ Rep.trivial k (C × H) k`
(`\label{def:sct-cpr-complex}`). -/
@[expose] def cyclicProdAug : free k (C × H) (ProdIdx H 0) ⟶ Rep.trivial k (C × H) k :=
  freeLift k (C × H) (Rep.trivial k (C × H) k) fun _ ↦ (1 : k)

@[simp] theorem cyclicProdAug_single_one (h : Fin (0 - (0 : Fin 1).val) → H) :
    (cyclicProdAug k C H).hom (Finsupp.single ⟨0, h⟩ (MonoidAlgebra.single (1 : C × H) 1)) = 1 := by
  simp [cyclicProdAug]

private def forgetSec :
    (forget₂ (Rep.{u} k (C × H)) (ModuleCat.{u} k)).obj (Rep.trivial k (C × H) k) ⟶
    (forget₂ (Rep.{u} k (C × H)) (ModuleCat.{u} k)).obj (free k (C × H) (ProdIdx H 0)) :=
  ModuleCat.ofHom (LinearMap.toSpanSingleton k (free k (C × H) (ProdIdx H 0)).V
    (Finsupp.single (⟨0, emptyH H 0⟩ : ProdIdx H 0) (MonoidAlgebra.single (1, 1) 1)))

private theorem forgetSec_comp_aug :
    forgetSec k C H ≫ (forget₂ _ (ModuleCat.{u} k)).map (cyclicProdAug k C H) =
      𝟙 ((forget₂ (Rep.{u} k (C × H)) (ModuleCat.{u} k)).obj (Rep.trivial k (C × H) k)) := by
  refine ConcreteCategory.hom_ext _ _ fun (x : k) ↦ ?_
  change (cyclicProdAug k C H).hom (LinearMap.toSpanSingleton k _ _ x) = x
  rw [LinearMap.toSpanSingleton_apply, map_smul]; simp [cyclicProdAug]

/-- Contracting homotopy `sH` along the bar factor `B_•(H)` (`\label{def:sct-cpr-homotopy}`). -/
private def prodHomotopyH (d : ℕ) :
    (free k (C × H) (ProdIdx H d)).V →ₗ[k] (free k (C × H) (ProdIdx H (d + 1))).V :=
  Finsupp.lsum k fun ⟨p, h⟩ ↦
    (Finsupp.lsum k fun cx : C × H ↦
      LinearMap.toSpanSingleton k _
        ((-1 : k) ^ p.val • Finsupp.single
          ⟨p.castSucc, (Fin.cons cx.2 h) ∘ Fin.cast (Nat.succ_sub (Nat.le_of_lt_succ p.2))⟩
          (MonoidAlgebra.single (cx.1, (1 : H)) 1))) ∘ₗ
      (MonoidAlgebra.coeffLinearEquiv k).toLinearMap

private theorem prodHomotopyH_single (d : ℕ) (p : Fin (d + 1)) (h : Fin (d - p.val) → H)
    (c : C) (x : H) :
    prodHomotopyH k C H d (Finsupp.single ⟨p, h⟩ (MonoidAlgebra.single (c, x) 1)) =
      (-1 : k) ^ p.val • Finsupp.single
        ⟨p.castSucc, (Fin.cons x h) ∘ Fin.cast (Nat.succ_sub (Nat.le_of_lt_succ p.2))⟩
        (MonoidAlgebra.single (c, (1 : H)) 1) := by
  simp [prodHomotopyH]

private theorem prodHomotopyH_mul_inlMA (d : ℕ) (p : Fin (d + 1)) (h : Fin (d - p.val) → H)
    (c : C) (x : H) (a : MonoidAlgebra k C) :
    prodHomotopyH k C H d
        (Finsupp.single ⟨p, h⟩ (MonoidAlgebra.single (c, x) 1 * inlMA k C H a)) =
      (-1 : k) ^ p.val • Finsupp.single
        ⟨p.castSucc, (Fin.cons x h) ∘ Fin.cast (Nat.succ_sub (Nat.le_of_lt_succ p.2))⟩
        (MonoidAlgebra.single (c, (1 : H)) 1 * inlMA k C H a) := by
  induction a using MonoidAlgebra.induction_on with
  | of y =>
    rw [MonoidAlgebra.of_apply, inlMA_single, MonoidAlgebra.single_mul_single,
      MonoidAlgebra.single_mul_single, Prod.mk_mul_mk, Prod.mk_mul_mk, one_mul, mul_one, mul_one,
      prodHomotopyH_single]
  | add _ _ h₁ h₂ => simp only [map_add, mul_add, Finsupp.single_add, h₁, h₂, smul_add]
  | smul _ _ ha =>
    rw [map_smul, mul_smul_comm, mul_smul_comm, ← Finsupp.smul_single, ← Finsupp.smul_single,
      map_smul, ha, smul_comm]

private theorem geomSumMA_mul_sub_one_nat (g : C) (n : ℕ) :
    geomSumMA k g n * (MonoidAlgebra.single g (1 : k) - MonoidAlgebra.single 1 1) =
      MonoidAlgebra.single (g ^ n) 1 - MonoidAlgebra.single 1 1 := by
  induction n with
  | zero =>
    rw [show geomSumMA k g 0 = 0 from Finset.sum_range_zero _, zero_mul, pow_zero, sub_self]
  | succ n ih =>
    rw [show geomSumMA k g (n + 1) = geomSumMA k g n + MonoidAlgebra.single (g ^ n) 1 from
      Finset.sum_range_succ _ n, add_mul, ih, mul_sub]
    simp only [MonoidAlgebra.single_mul_single, mul_one, pow_succ]; abel

end BasicAlgebra

section FiniteCyclicComplex

variable (k : Type u) {C : Type u} [CommRing k] [CommGroup C] [Fintype C]
  (g : C) (hg : ∀ x, x ∈ Subgroup.zpowers g) (H : Type u) [Group H]

/-- Degree-`p` periodic differential multiplier in `MonoidAlgebra k C`: `g - 1` for odd `p`,
norm `∑ c, c` for even `p` (`\label{def:sct-cpr-complex}`). -/
@[expose] def perDiffElem (p : ℕ) : MonoidAlgebra k C :=
  if Odd p then MonoidAlgebra.single g 1 - MonoidAlgebra.single 1 1
  else ∑ c : C, MonoidAlgebra.single c 1

@[simp] theorem perDiffElem_of_odd {p : ℕ} (hp : Odd p) :
    perDiffElem k g p = MonoidAlgebra.single g 1 - MonoidAlgebra.single 1 1 := ite_eq_left hp

@[simp] theorem perDiffElem_of_even {p : ℕ} (hp : ¬ Odd p) :
    perDiffElem k g p = ∑ c : C, MonoidAlgebra.single c 1 := ite_eq_right hp

theorem perDiffElem_mul_succ (p : ℕ) :
    perDiffElem k g p * perDiffElem k g (p + 1) = 0 := by
  have hnorm_g : MonoidAlgebra.single g (1 : k) * (∑ c : C, MonoidAlgebra.single c (1 : k)) =
      ∑ c : C, MonoidAlgebra.single c (1 : k) := by
    rw [Finset.mul_sum]
    refine Finset.sum_nbij' (fun c ↦ g * c) (fun c ↦ g⁻¹ * c)
      (fun _ _ ↦ Finset.mem_univ _) (fun _ _ ↦ Finset.mem_univ _)
      (fun c _ ↦ by group) (fun c _ ↦ by group) fun c _ ↦ by
      rw [MonoidAlgebra.single_mul_single, one_mul]
  have hgn : (MonoidAlgebra.single g (1 : k) - MonoidAlgebra.single 1 1) *
      (∑ c : C, MonoidAlgebra.single c (1 : k)) = 0 := by
    rw [sub_mul, hnorm_g, ← MonoidAlgebra.one_def, one_mul, sub_self]
  by_cases hp : Odd p
  · have hp1 : ¬ Odd (p + 1) := Nat.not_odd_iff_even.mpr hp.add_one
    simp only [perDiffElem, hp, hp1, ↓reduceIte]; exact hgn
  · have hp1 : Odd (p + 1) := (Nat.not_odd_iff_even.mp hp).add_one
    simp only [perDiffElem, hp, hp1, ↓reduceIte, mul_comm]; exact hgn

/-- Horizontal differential `∂_H` on `P_•(C) ⊗ B_•(H)` (`\label{def:sct-cpr-complex}`). -/
@[expose] def prodDiffH (d : ℕ) :
    free k (C × H) (ProdIdx H (d + 1)) ⟶ free k (C × H) (ProdIdx H d) :=
  freeLift k (C × H) _ fun ⟨p, h⟩ ↦
    Fin.cases (motive := fun p : Fin (d + 2) ↦ (Fin (d + 1 - p.val) → H) →
        free k (C × H) (ProdIdx H d))
      (fun _ ↦ 0)
      (fun r h' ↦ Finsupp.single ⟨r, h' ∘ Fin.cast (Nat.succ_sub_succ_eq_sub d r.val).symm⟩
        (inlMA k C H (perDiffElem k g (r.val + 1)))) p h

/-- Total differential `∂ = ∂_H + ∂_V` on `P_•(C) ⊗ B_•(H)`
(`\label{def:sct-cpr-complex}`). -/
@[expose] def prodDiff (d : ℕ) :
    free k (C × H) (ProdIdx H (d + 1)) ⟶ free k (C × H) (ProdIdx H d) :=
  prodDiffH k g H d + prodDiffV k C H d

@[simp] theorem prodDiff_eq_add (d : ℕ) :
    prodDiff k g H d = prodDiffH k g H d + prodDiffV k C H d := rfl

@[simp] theorem prodDiffH_single_zero (d : ℕ) (h : Fin (d + 1 - (0 : Fin (d + 2)).val) → H) :
    (prodDiffH k g H d).hom (Finsupp.single ⟨0, h⟩ (MonoidAlgebra.single 1 1)) = 0 := by
  simp [prodDiffH]; rfl

@[simp] theorem prodDiffH_single_succ (d : ℕ) (r : Fin (d + 1))
    (h : Fin (d + 1 - r.succ.val) → H) :
    (prodDiffH k g H d).hom (Finsupp.single ⟨r.succ, h⟩ (MonoidAlgebra.single 1 1)) =
      Finsupp.single ⟨r, h ∘ Fin.cast (Nat.succ_sub_succ_eq_sub d r.val).symm⟩
        (inlMA k C H (perDiffElem k g (r.val + 1))) := by
  simp [prodDiffH]; rfl

theorem prodDiffH_single_of_val_eq_zero (d : ℕ) (p : Fin (d + 2)) (hp : p.val = 0)
    (h : Fin (d + 1 - p.val) → H) :
    (prodDiffH k g H d).hom (Finsupp.single ⟨p, h⟩ (MonoidAlgebra.single 1 1)) = 0 := by
  obtain rfl : p = 0 := Fin.ext hp
  exact prodDiffH_single_zero k g H d h

theorem prodDiffH_single_of_val_eq_succ (d : ℕ) (p : Fin (d + 2)) (r : Fin (d + 1))
    (hp : p.val = r.val + 1) (h : Fin (d + 1 - p.val) → H) :
    (prodDiffH k g H d).hom (Finsupp.single ⟨p, h⟩ (MonoidAlgebra.single 1 1)) =
      Finsupp.single ⟨r, h ∘ Fin.cast (by omega)⟩
        (inlMA k C H (perDiffElem k g (r.val + 1))) := by
  obtain rfl : p = r.succ := Fin.ext hp
  exact prodDiffH_single_succ k g H d r h

private theorem prodDiffH_comp_prodDiffH (d : ℕ) :
    prodDiffH k g H (d + 1) ≫ prodDiffH k g H d = 0 := by
  refine free_ext _ _ _ _ _ fun ⟨p, h⟩ ↦ ?_
  rw [Rep.hom_comp, Representation.IntertwiningMap.comp_apply, Rep.zero_hom]
  change (prodDiffH k g H d).hom ((prodDiffH k g H (d + 1)).hom
    (Finsupp.single ⟨p, h⟩ (MonoidAlgebra.single 1 1))) = 0
  refine Fin.cases (motive := fun p : Fin (d + 3) ↦ ∀ h : Fin (d + 2 - p.val) → H,
      (prodDiffH k g H d).hom ((prodDiffH k g H (d + 1)).hom
        (Finsupp.single ⟨p, h⟩ (MonoidAlgebra.single 1 1))) = 0)
    (fun h ↦ by rw [prodDiffH_single_zero, map_zero])
    (fun r ↦ Fin.cases (motive := fun r : Fin (d + 2) ↦ ∀ h : Fin (d + 2 - r.succ.val) → H,
        (prodDiffH k g H d).hom ((prodDiffH k g H (d + 1)).hom
          (Finsupp.single ⟨r.succ, h⟩ (MonoidAlgebra.single 1 1))) = 0)
      (fun h ↦ by rw [prodDiffH_single_succ, map_free_single_mul, prodDiffH_single_zero,
        Finsupp.mapRange_zero])
      (fun s h ↦ by
        rw [prodDiffH_single_succ, map_free_single_mul, prodDiffH_single_succ,
          Finsupp.mapRange_single, ← map_mul,
          show perDiffElem k g (s.succ.val + 1) * perDiffElem k g (s.val + 1) = 0 by
            rw [Fin.val_succ, mul_comm]; exact perDiffElem_mul_succ k g (s.val + 1),
          map_zero, Finsupp.single_zero]) r) p h

private theorem prodDiffH_comp_prodDiffV_add (d : ℕ) :
    prodDiffH k g H (d + 1) ≫ prodDiffV k C H d +
      prodDiffV k C H (d + 1) ≫ prodDiffH k g H d = 0 := by
  refine free_ext _ _ _ _ _ fun ⟨p, h⟩ ↦ ?_
  rw [Rep.add_hom, Rep.hom_comp, Rep.hom_comp, Rep.zero_hom]
  change (prodDiffV k C H d).hom ((prodDiffH k g H (d + 1)).hom
      (Finsupp.single ⟨p, h⟩ (MonoidAlgebra.single 1 1))) +
    (prodDiffH k g H d).hom ((prodDiffV k C H (d + 1)).hom
      (Finsupp.single ⟨p, h⟩ (MonoidAlgebra.single 1 1))) = 0
  refine Fin.cases (motive := fun p : Fin (d + 3) ↦ ∀ h : Fin (d + 2 - p.val) → H,
      (prodDiffV k C H d).hom ((prodDiffH k g H (d + 1)).hom
          (Finsupp.single ⟨p, h⟩ (MonoidAlgebra.single 1 1))) +
        (prodDiffH k g H d).hom ((prodDiffV k C H (d + 1)).hom
          (Finsupp.single ⟨p, h⟩ (MonoidAlgebra.single 1 1))) = 0)
    (fun h ↦ by
      rw [prodDiffH_single_zero, map_zero, zero_add,
        prodDiffV_single_of_val_eq k C H (d + 1) 0 0 rfl,
        map_smul, map_add, map_sum, map_free_single_mul, prodDiffH_single_zero,
        Finsupp.mapRange_zero, zero_add,
        Finset.sum_eq_zero (fun _ _ ↦ by
          rw [map_free_single_mul, prodDiffH_single_zero, Finsupp.mapRange_zero]), smul_zero])
    (fun r ↦ Fin.lastCases (motive := fun r : Fin (d + 2) ↦
        ∀ h : Fin (d + 2 - r.succ.val) → H,
          (prodDiffV k C H d).hom ((prodDiffH k g H (d + 1)).hom
              (Finsupp.single ⟨r.succ, h⟩ (MonoidAlgebra.single 1 1))) +
            (prodDiffH k g H d).hom ((prodDiffV k C H (d + 1)).hom
              (Finsupp.single ⟨r.succ, h⟩ (MonoidAlgebra.single 1 1))) = 0)
      (fun h ↦ by
        rw [prodDiffH_single_succ, map_free_single_mul, prodDiffV_single_last,
          Finsupp.mapRange_zero, zero_add,
          prodDiffV_single_of_val_eq_last k C H (d + 1) (Fin.last (d + 1)).succ rfl, map_zero])
      (fun s h ↦ by
        rw [prodDiffH_single_succ, map_free_single_mul, prodDiffV_single_castSucc,
          prodDiffV_single_of_val_eq k C H (d + 1) s.castSucc.succ s.succ rfl,
          map_smul, map_add, map_sum, map_free_single_mul, prodDiffH_single_succ,
          mapRange_mulLeft_smul, Finsupp.mapRange_add (mul_add _), Finsupp.mapRange_single,
          Finsupp.mapRange_single, mapRange_mul_sum]
        simp only [Finsupp.mapRange_single, Fin.val_castSucc]
        have hcomm1 (x : H) (c : k) :
            inlMA k C H (perDiffElem k g (s.val + 1)) * MonoidAlgebra.single (1, x) c =
              MonoidAlgebra.single (1, x) c * inlMA k C H (perDiffElem k g (s.val + 1)) := by
          rw [← inrMA_single, inlMA_mul_inrMA_comm]
        have hsz : d + 1 - s.succ.val + 1 = d + 2 - s.castSucc.succ.val := by
          simp only [Fin.val_succ, Fin.val_castSucc]; omega
        have hsum2 : (∑ j : Fin (d + 1 - s.succ.val + 1), (prodDiffH k g H d).hom (Finsupp.single
              ⟨s.succ, j.contractNth (· * ·) (h ∘ Fin.cast hsz)⟩
              (MonoidAlgebra.single ((1 : C), (1 : H)) ((-1 : k) ^ (j.val + 1))))) =
            ∑ j : Fin (d + 1 - s.succ.val + 1), Finsupp.single (⟨s, (j.contractNth (· * ·)
                (h ∘ Fin.cast hsz)) ∘ Fin.cast (Nat.succ_sub_succ_eq_sub d s.val).symm⟩ :
                ProdIdx H d) (MonoidAlgebra.single ((1 : C), (1 : H)) ((-1 : k) ^ (j.val + 1)) *
                inlMA k C H (perDiffElem k g (s.val + 1))) :=
          Finset.sum_congr rfl fun j _ ↦ by
            rw [map_free_single_mul, prodDiffH_single_succ, Finsupp.mapRange_single]
        have hhead : (fun i : Fin (d - s.val) ↦ ((h ∘ Fin.cast (Nat.succ_sub_succ_eq_sub (d + 1)
                s.castSucc.val).symm) ∘ Fin.cast (Nat.succ_sub (Nat.le_of_lt_succ s.2)).symm)
              i.succ) = (fun i : Fin (d + 1 - s.succ.val) ↦ (h ∘ Fin.cast hsz) i.succ) ∘
              Fin.cast (Nat.succ_sub_succ_eq_sub d s.val).symm := funext fun _ ↦ rfl
        have h0val : ((h ∘ Fin.cast (Nat.succ_sub_succ_eq_sub (d + 1) s.castSucc.val).symm) ∘
              Fin.cast (Nat.succ_sub (Nat.le_of_lt_succ s.2)).symm) 0 = (h ∘ Fin.cast hsz) 0 := rfl
        rw [hcomm1, hhead, h0val, hsum2]
        have hsum_eq : ∑ j : Fin (d - s.val + 1), Finsupp.single (⟨s, j.contractNth (· * ·)
                ((h ∘ Fin.cast (Nat.succ_sub_succ_eq_sub (d + 1) s.castSucc.val).symm) ∘
                  Fin.cast (Nat.succ_sub (Nat.le_of_lt_succ s.2)).symm)⟩ : ProdIdx H d)
              (inlMA k C H (perDiffElem k g (s.val + 1)) *
                MonoidAlgebra.single ((1 : C), (1 : H)) ((-1 : k) ^ (j.val + 1))) =
            ∑ j : Fin (d + 1 - s.succ.val + 1), Finsupp.single (⟨s, (j.contractNth (· * ·)
                (h ∘ Fin.cast hsz)) ∘ Fin.cast (Nat.succ_sub_succ_eq_sub d s.val).symm⟩ :
                ProdIdx H d) (MonoidAlgebra.single ((1 : C), (1 : H)) ((-1 : k) ^ (j.val + 1)) *
                inlMA k C H (perDiffElem k g (s.val + 1))) := by
          refine Finset.sum_nbij'
            (fun j ↦ j.cast (congrArg (· + 1) (Nat.succ_sub_succ_eq_sub d s.val).symm))
            (fun j ↦ j.cast (congrArg (· + 1) (Nat.succ_sub_succ_eq_sub d s.val)))
            (fun _ _ ↦ Finset.mem_univ _) (fun _ _ ↦ Finset.mem_univ _)
            (fun _ _ ↦ by ext; rfl) (fun _ _ ↦ by ext; rfl) fun j _ ↦ by rw [hcomm1]; congr 1
        rw [hsum_eq, show (-1 : k) ^ s.succ.val = -((-1 : k) ^ s.val) by
          rw [Fin.val_succ, pow_succ, mul_neg_one], neg_smul, add_neg_cancel]) r) p h

theorem prodDiff_comp_prodDiff (d : ℕ) :
    prodDiff k g H (d + 1) ≫ prodDiff k g H d = 0 := by
  rw [prodDiff, prodDiff, Preadditive.add_comp, Preadditive.comp_add, Preadditive.comp_add,
    prodDiffH_comp_prodDiffH, prodDiffV_comp_prodDiffV, zero_add, add_zero]
  exact prodDiffH_comp_prodDiffV_add k g H d

/-- The tensor chain complex `P_•(C) ⊗ B_•(H)` in `Rep k (C × H)`
(`\label{def:sct-cpr-complex}`). -/
@[expose] def cyclicProdComplex : ChainComplex (Rep k (C × H)) ℕ :=
  ChainComplex.of (fun d ↦ free k (C × H) (ProdIdx H d)) (prodDiff k g H)
    (prodDiff_comp_prodDiff k g H)

theorem prodDiff_zero_comp_aug :
    prodDiff k g H 0 ≫ cyclicProdAug k C H = 0 := by
  refine free_ext _ _ _ _ _ fun ⟨p, h⟩ ↦ ?_
  have hact (c : C) (x : H) (r : k) (y : Fin (0 - 0) → H) :
      (cyclicProdAug k C H).hom (Finsupp.single ⟨0, y⟩ (MonoidAlgebra.single (c, x) r)) = r := by
    have hs : Finsupp.single (⟨0, y⟩ : ProdIdx H 0) (MonoidAlgebra.single (c, x) r) =
        r • (free k (C × H) (ProdIdx H 0)).ρ (c, x)
          (Finsupp.single ⟨0, y⟩ (MonoidAlgebra.single 1 1)) := by
      simp [Rep.free, Representation.ofMulAction_single, Finsupp.smul_single,
        MonoidAlgebra.smul_single]
    rw [hs, map_smul, Rep.hom_comm_apply]; simp [cyclicProdAug]
  rw [Rep.hom_comp, Representation.IntertwiningMap.comp_apply, Rep.zero_hom]
  change (cyclicProdAug k C H).hom ((prodDiffH k g H 0).hom
      (Finsupp.single ⟨p, h⟩ (MonoidAlgebra.single 1 1)) +
    (prodDiffV k C H 0).hom (Finsupp.single ⟨p, h⟩ (MonoidAlgebra.single 1 1))) = 0
  rw [map_add]
  fin_cases p
  · rw [prodDiffH_single_of_val_eq_zero k g H 0 _ rfl, map_zero, zero_add,
      prodDiffV_single_of_val_eq k C H 0 _ 0 rfl,
      show (-1 : k) ^ (0 : Fin 1).val = 1 from pow_zero _, one_smul,
      show (∑ j : Fin (0 - (0 : Fin 1).val + 1), _) = _ from Fin.sum_univ_one _,
      map_add, hact, hact]; simp
  · rw [prodDiffV_single_of_val_eq_last k C H 0 _ rfl, map_zero, add_zero,
      prodDiffH_single_of_val_eq_succ k g H 0 _ 0 rfl]
    simp only [Fin.val_zero, zero_add, perDiffElem, odd_one, ↓reduceIte, map_sub, inlMA_single,
      Finsupp.single_sub, map_sub, hact, sub_self]

private def sPerElem (d : ℕ) (c : C) : MonoidAlgebra k C :=
  if Even d then geomSumMA k g (cyclicLog g hg c)
  else if cyclicLog g hg c + 1 = orderOf g then MonoidAlgebra.single 1 1 else 0

private def sPerSum (d : ℕ) (c : C) : MonoidAlgebra k C →ₗ[k] MonoidAlgebra k C :=
  (Finsupp.lsum k fun y : C ↦ LinearMap.toSpanSingleton k _ (sPerElem k g hg d (c * y))) ∘ₗ
    (MonoidAlgebra.coeffLinearEquiv k).toLinearMap

private theorem sPerSum_single (d : ℕ) (c y : C) (r : k) :
    sPerSum k g hg d c (MonoidAlgebra.single y r) = r • sPerElem k g hg d (c * y) := by
  simp [sPerSum]

/-- Contracting homotopy `sC` along the periodic factor `P_•(C)` at `q = 0`
(`\label{def:sct-cpr-homotopy}`). -/
private def prodHomotopyC (d : ℕ) :
    (free k (C × H) (ProdIdx H d)).V →ₗ[k] (free k (C × H) (ProdIdx H (d + 1))).V :=
  Finsupp.lsum k fun ⟨p, _⟩ ↦
    if p = Fin.last d then
      (Finsupp.lsum k fun cx : C × H ↦
        LinearMap.toSpanSingleton k _
          (Finsupp.single ⟨Fin.last (d + 1), emptyH H (d + 1)⟩
            (inlMA k C H (sPerElem k g hg d cx.1)))) ∘ₗ
        (MonoidAlgebra.coeffLinearEquiv k).toLinearMap
    else 0

private theorem prodHomotopyC_single_last (d : ℕ) (h : Fin (d - (Fin.last d).val) → H)
    (c : C) (x : H) :
    prodHomotopyC k g hg H d (Finsupp.single ⟨Fin.last d, h⟩ (MonoidAlgebra.single (c, x) 1)) =
      Finsupp.single ⟨Fin.last (d + 1), emptyH H (d + 1)⟩ (inlMA k C H (sPerElem k g hg d c)) := by
  simp [prodHomotopyC]

private theorem prodHomotopyC_single_of_val_eq_last (d : ℕ) (p : Fin (d + 1)) (hp : p.val = d)
    (h : Fin (d - p.val) → H) (c : C) (x : H) :
    prodHomotopyC k g hg H d (Finsupp.single ⟨p, h⟩ (MonoidAlgebra.single (c, x) 1)) =
      Finsupp.single ⟨Fin.last (d + 1), emptyH H (d + 1)⟩ (inlMA k C H (sPerElem k g hg d c)) := by
  obtain rfl : p = Fin.last d := Fin.ext hp; exact prodHomotopyC_single_last k g hg H d h c x

private theorem prodHomotopyC_single_ne_last (d : ℕ) (p : Fin (d + 1)) (hp : p ≠ Fin.last d)
    (h : Fin (d - p.val) → H) (m : MonoidAlgebra k (C × H)) :
    prodHomotopyC k g hg H d (Finsupp.single ⟨p, h⟩ m) = 0 := by simp [prodHomotopyC, hp]

private theorem prodHomotopyC_mul_inlMA (d : ℕ) (c : C) (x : H) (a : MonoidAlgebra k C) :
    prodHomotopyC k g hg H d (Finsupp.single ⟨Fin.last d, emptyH H d⟩
        (MonoidAlgebra.single (c, x) 1 * inlMA k C H a)) =
      Finsupp.single ⟨Fin.last (d + 1), emptyH H (d + 1)⟩
        (inlMA k C H (sPerSum k g hg d c a)) := by
  induction a using MonoidAlgebra.induction_on with
  | of y =>
    rw [MonoidAlgebra.of_apply, inlMA_single, MonoidAlgebra.single_mul_single, Prod.mk_mul_mk,
      one_mul, mul_one, prodHomotopyC_single_last, sPerSum_single, one_smul]
  | add _ _ h₁ h₂ =>
    rw [map_add, mul_add, Finsupp.single_add, map_add, h₁, h₂, map_add, map_add, Finsupp.single_add]
  | smul _ _ ha =>
    rw [map_smul, mul_smul_comm, ← Finsupp.smul_single, map_smul, ha, map_smul, map_smul,
      Finsupp.smul_single]

private theorem prodHomotopy_zero (u : free k (C × H) (ProdIdx H 0)) :
    (prodDiff k g H 0).hom ((prodHomotopyH k C H 0 + prodHomotopyC k g hg H 0) u) =
      u - (cyclicProdAug k C H).hom u •
        Finsupp.single ⟨0, emptyH H 0⟩ (MonoidAlgebra.single (1, 1) 1) := by
  induction u using Finsupp.induction_linear with
  | zero => simp
  | add _ _ h₁ h₂ => simp only [map_add, add_smul, h₁, h₂]; abel
  | single idx m =>
    rcases idx with ⟨p, h⟩
    obtain rfl : p = 0 := Fin.eq_zero p
    obtain rfl : h = emptyH H 0 := eq_emptyH H 0 h
    induction m using MonoidAlgebra.induction_on with
    | of cx =>
      rw [MonoidAlgebra.of_apply]; rcases cx with ⟨c, x⟩
      have hp0 : (-1 : k) ^ (0 : Fin 1).val = 1 := pow_zero _
      rw [LinearMap.add_apply, map_add, prodHomotopyH_single, hp0, one_smul,
        prodHomotopyC_single_of_val_eq_last k g hg H 0 0 rfl]
      simp only [prodDiff, Rep.add_hom, Representation.IntertwiningMap.coe_add, Pi.add_apply]
      have hH1 : ∀ h1 : Fin (0 + 1 - (0 : Fin 1).castSucc.val) → H,
          (prodDiffH k g H 0).hom
            (Finsupp.single ⟨(0 : Fin 1).castSucc, h1⟩ (MonoidAlgebra.single (c, 1) 1)) = 0 :=
        fun h1 ↦ by
          rw [map_free_single_mul, prodDiffH_single_of_val_eq_zero k g H 0 _ rfl,
            Finsupp.mapRange_zero]
      have hV1 : (prodDiffV k C H 0).hom
          (Finsupp.single ⟨(0 : Fin 1).castSucc, (Fin.cons x (emptyH H 0)) ∘
            Fin.cast (Nat.succ_sub (Nat.le_of_lt_succ (0 : Fin 1).2))⟩
            (MonoidAlgebra.single (c, 1) 1)) =
          Finsupp.single ⟨0, emptyH H 0⟩ (MonoidAlgebra.single (c, x) 1) -
            Finsupp.single ⟨0, emptyH H 0⟩ (MonoidAlgebra.single (c, 1) 1) := by
        rw [map_free_single_mul, prodDiffV_single_castSucc, hp0, one_smul,
          show (∑ j : Fin (0 - (0 : Fin 1).val + 1), _) = _ from Fin.sum_univ_one _]
        simp only [Finsupp.mapRange_add (mul_add _), Finsupp.mapRange_single,
          MonoidAlgebra.single_mul_single, Prod.mk_mul_mk, mul_one, one_mul, Fin.val_zero,
          zero_add, pow_one, mul_neg_one]
        rw [eq_emptyH H 0 (fun i ↦ _), eq_emptyH H 0 (Fin.contractNth 0 _ _),
          show (((Fin.cons x (emptyH H 0)) ∘ Fin.cast (Nat.succ_sub (Nat.le_of_lt_succ
            (0 : Fin 1).2))) ∘ Fin.cast (Nat.succ_sub (Nat.le_of_lt_succ (0 : Fin 1).2)).symm) 0 =
            x from rfl, sub_eq_add_neg, ← Finsupp.single_neg, ← MonoidAlgebra.single_neg]
      have hH2 : (prodDiffH k g H 0).hom
          (Finsupp.single ⟨Fin.last 1, emptyH H 1⟩ (inlMA k C H (sPerElem k g hg 0 c))) =
          Finsupp.single ⟨0, emptyH H 0⟩ (MonoidAlgebra.single (c, 1) 1) -
            Finsupp.single ⟨0, emptyH H 0⟩ (MonoidAlgebra.single (1, 1) 1) := by
        rw [map_free_single_mul, prodDiffH_single_of_val_eq_succ k g H 0 (Fin.last 1) 0 rfl,
          Finsupp.mapRange_single, ← map_mul,
          show sPerElem k g hg 0 c * perDiffElem k g ((0 : Fin 1).val + 1) =
              MonoidAlgebra.single c 1 - MonoidAlgebra.single 1 1 by
            simp only [sPerElem, Even.zero, Fin.val_zero, zero_add, perDiffElem, odd_one,
              ↓reduceIte]
            rw [geomSumMA_mul_sub_one_nat, pow_cyclicLog],
          eq_emptyH H 0 (emptyH H 1 ∘ _), map_sub, inlMA_single, inlMA_single, Finsupp.single_sub]
      have hV2 : (prodDiffV k C H 0).hom
          (Finsupp.single ⟨Fin.last 1, emptyH H 1⟩ (inlMA k C H (sPerElem k g hg 0 c))) = 0 := by
        rw [map_free_single_mul, prodDiffV_single_last, Finsupp.mapRange_zero]
      have haug : (cyclicProdAug k C H).hom
          (Finsupp.single ⟨0, emptyH H 0⟩ (MonoidAlgebra.single (c, x) 1)) = 1 := by
        rw [show Finsupp.single (⟨0, emptyH H 0⟩ : ProdIdx H 0) (MonoidAlgebra.single (c, x)
              (1 : k)) = (free k (C × H) (ProdIdx H 0)).ρ (c, x) (Finsupp.single ⟨0, emptyH H 0⟩
              (MonoidAlgebra.single 1 1)) by simp [Rep.free, Representation.ofMulAction_single],
          Rep.hom_comm_apply]; simp [cyclicProdAug]
      rw [hH1, hV1, hH2, hV2, haug, one_smul]; abel
    | add _ _ h₁ h₂ => simp only [Finsupp.single_add, map_add, add_smul, h₁, h₂]; abel
    | smul _ _ hm =>
      rw [← Finsupp.smul_single, map_smul, map_smul, map_smul, hm, smul_sub, smul_smul,
        smul_eq_mul]

private theorem prodHomotopy_succ (d : ℕ) (u : free k (C × H) (ProdIdx H (d + 1))) :
    (prodDiff k g H (d + 1)).hom
        ((prodHomotopyH k C H (d + 1) + prodHomotopyC k g hg H (d + 1)) u) +
      (prodHomotopyH k C H d + prodHomotopyC k g hg H d) ((prodDiff k g H d).hom u) = u := by
  induction u using Finsupp.induction_linear with
  | zero => simp
  | add u₁ u₂ h₁ h₂ =>
    simp only [map_add]
    have := congrArg₂ (· + ·) h₁ h₂; rw [← this]; abel
  | single idx m =>
    rcases idx with ⟨p, h⟩
    induction m using MonoidAlgebra.induction_on with
    | of cx =>
      rw [MonoidAlgebra.of_apply]; rcases cx with ⟨c, x⟩
      refine Fin.lastCases (motive := fun p : Fin (d + 2) ↦ ∀ h : Fin (d + 1 - p.val) → H,
          (prodDiff k g H (d + 1)).hom
              ((prodHomotopyH k C H (d + 1) + prodHomotopyC k g hg H (d + 1))
                (Finsupp.single ⟨p, h⟩ (MonoidAlgebra.single (c, x) 1))) +
            (prodHomotopyH k C H d + prodHomotopyC k g hg H d)
              ((prodDiff k g H d).hom
                (Finsupp.single ⟨p, h⟩ (MonoidAlgebra.single (c, x) 1))) =
            Finsupp.single ⟨p, h⟩ (MonoidAlgebra.single (c, x) 1))
        (fun h ↦ by
          obtain rfl : h = emptyH H (d + 1) := eq_emptyH_last H (d + 1) h
          let w : free k (C × H) (ProdIdx H (d + 1)) :=
            Finsupp.single ⟨Fin.last (d + 1), emptyH H (d + 1)⟩ (MonoidAlgebra.single (c, x) 1)
          have hH_sH : (prodDiffH k g H (d + 1)).hom (prodHomotopyH k C H (d + 1) w) +
              prodHomotopyH k C H d ((prodDiffH k g H d).hom w) = 0 := by
            dsimp only [w]
            rw [prodHomotopyH_single, map_smul, map_free_single_mul,
              prodDiffH_single_of_val_eq_succ k g H (d + 1) (Fin.last (d + 1)).castSucc
                (Fin.last d).castSucc (by simp),
              Finsupp.mapRange_single, map_free_single_mul,
              prodDiffH_single_of_val_eq_succ k g H d (Fin.last (d + 1)) (Fin.last d) (by simp),
              Finsupp.mapRange_single, prodHomotopyH_mul_inlMA]
            have hidx_eq : ((Fin.cons x (emptyH H (d + 1))) ∘ Fin.cast (Nat.succ_sub
                  (Nat.le_of_lt_succ (Fin.last (d + 1)).2))) ∘ Fin.cast (by simp :
                  d + 1 - (Fin.last d).castSucc.val = d + 2 - (Fin.last (d + 1)).castSucc.val) =
                (Fin.cons x (emptyH H (d + 1) ∘ Fin.cast (by simp : d - (Fin.last d).val =
                  d + 1 - (Fin.last (d + 1)).val))) ∘
                  Fin.cast (Nat.succ_sub (Nat.le_of_lt_succ (Fin.last d).2)) := by
              funext i
              have hi : i.val = 0 := by have := i.2; simp at this; omega
              rw [show i = ⟨0, hi ▸ i.2⟩ from Fin.ext hi]; rfl
            rw [hidx_eq, show perDiffElem k g ((Fin.last d).castSucc.val + 1) =
                perDiffElem k g ((Fin.last d).val + 1) from rfl, ← add_smul,
              show (-1 : k) ^ (Fin.last (d + 1)).val + (-1 : k) ^ (Fin.last d).val = 0 by
                simp [pow_succ], zero_smul]
          have hV_sH : (prodDiffV k C H (d + 1)).hom (prodHomotopyH k C H (d + 1) w) =
              w - Finsupp.single ⟨Fin.last (d + 1), emptyH H (d + 1)⟩
                (MonoidAlgebra.single (c, 1) 1) := by
            dsimp only [w]
            rw [prodHomotopyH_single, map_smul, map_free_single_mul, prodDiffV_single_castSucc,
              mapRange_mulLeft_smul, Finsupp.mapRange_add (mul_add _), Finsupp.mapRange_single]
            have hsum1 : ∀ f : Fin (d + 1 - (Fin.last (d + 1)).val + 1) → H,
                (∑ j : Fin (d + 1 - (Fin.last (d + 1)).val + 1),
                  Finsupp.single (⟨Fin.last (d + 1), j.contractNth (· * ·) f⟩ : ProdIdx H (d + 1))
                    (MonoidAlgebra.single ((1 : C), (1 : H)) ((-1 : k) ^ (j.val + 1)))) =
                Finsupp.single (⟨Fin.last (d + 1), emptyH H (d + 1)⟩ : ProdIdx H (d + 1))
                  (MonoidAlgebra.single ((1 : C), (1 : H)) (-1 : k)) := fun f ↦ by
              rw [← Equiv.sum_comp (finCongr (by simp : 1 = d + 1 - (Fin.last (d + 1)).val + 1)),
                Fin.sum_univ_one]
              congr 1; · congr 1; exact eq_emptyH_last H (d + 1) _
              · simp
            rw [hsum1, Finsupp.mapRange_single]
            simp only [smul_smul, ← pow_add, ← two_mul, Even.neg_one_pow (even_two_mul _),
              one_smul, MonoidAlgebra.single_mul_single, Prod.mk_mul_mk, mul_one, one_mul]
            rw [eq_emptyH_last H (d + 1) (fun i ↦ _), show (((Fin.cons x (emptyH H (d + 1))) ∘
                Fin.cast (Nat.succ_sub (Nat.le_of_lt_succ (Fin.last (d + 1)).2))) ∘
                Fin.cast (Nat.succ_sub (Nat.le_of_lt_succ (Fin.last (d + 1)).2)).symm) 0 = x
                from rfl, sub_eq_add_neg, ← Finsupp.single_neg, ← MonoidAlgebra.single_neg]
          have hC_term : (prodDiffH k g H (d + 1)).hom (prodHomotopyC k g hg H (d + 1) w) +
              prodHomotopyC k g hg H d ((prodDiffH k g H d).hom w) =
              Finsupp.single ⟨Fin.last (d + 1), emptyH H (d + 1)⟩
                (MonoidAlgebra.single (c, 1) 1) := by
            dsimp only [w]
            rw [prodHomotopyC_single_last, map_free_single_mul,
              prodDiffH_single_of_val_eq_succ k g H (d + 1) (Fin.last (d + 2))
                (Fin.last (d + 1)) (by simp),
              Finsupp.mapRange_single, ← map_mul, map_free_single_mul,
              prodDiffH_single_of_val_eq_succ k g H d (Fin.last (d + 1)) (Fin.last d) (by simp),
              Finsupp.mapRange_single]
            rw [show emptyH H (d + 1) ∘ Fin.cast (by simp : d - (Fin.last d).val =
                  d + 1 - (Fin.last (d + 1)).val) = emptyH H d from eq_emptyH_last H d _,
              show emptyH H (d + 2) ∘ Fin.cast (by simp : d + 1 - (Fin.last (d + 1)).val =
                  d + 2 - (Fin.last (d + 2)).val) = emptyH H (d + 1) from
                eq_emptyH_last H (d + 1) _,
              prodHomotopyC_mul_inlMA, ← Finsupp.single_add, ← map_add, Fin.val_last, Fin.val_last]
            suffices hkey : sPerElem k g hg (d + 1) c * perDiffElem k g (d + 2) +
                sPerSum k g hg d c (perDiffElem k g (d + 1)) = MonoidAlgebra.single c 1 by
              rw [hkey, inlMA_single]
            rcases Nat.even_or_odd d with hd | hd
            · have hd1 : Odd (d + 1) := hd.add_one
              simp only [sPerElem, Nat.not_even_iff_odd.mpr hd1, hd, perDiffElem,
                Nat.not_odd_iff_even.mpr (hd.add even_two), hd1, ↓reduceIte, map_sub,
                sPerSum_single, one_smul, mul_one]
              have hlt := cyclicLog_lt g hg c
              have hcg : cyclicLog g hg (c * g) = (cyclicLog g hg c + 1) % orderOf g := by
                rw [cyclicLog_mul, show cyclicLog g hg g = 1 % orderOf g by
                  simpa using cyclicLog_pow g hg 1, Nat.add_mod_mod]
              by_cases htop : cyclicLog g hg c + 1 = orderOf g
              · simp only [htop, ↓reduceIte, ← MonoidAlgebra.one_def (R := k) (M := C), one_mul,
                  hcg, Nat.mod_self, show geomSumMA k g 0 = 0 from Finset.sum_range_zero _,
                  zero_sub]
                have hN : ∑ y : C, MonoidAlgebra.single y (1 : k) =
                    geomSumMA k g (orderOf g) :=
                  Finset.sum_nbij' (cyclicLog g hg) (fun l ↦ g ^ l)
                    (fun y _ ↦ Finset.mem_range.2 (cyclicLog_lt g hg y))
                    (fun _ _ ↦ Finset.mem_univ _) (fun y _ ↦ pow_cyclicLog g hg y)
                    (fun l hl ↦ by rw [cyclicLog_pow, Nat.mod_eq_of_lt (Finset.mem_range.1 hl)])
                    (fun y _ ↦ by rw [pow_cyclicLog])
                rw [hN, ← htop, show geomSumMA k g (cyclicLog g hg c + 1) =
                  geomSumMA k g (cyclicLog g hg c) + MonoidAlgebra.single (g ^ cyclicLog g hg c) 1
                  from Finset.sum_range_succ _ _, pow_cyclicLog]; abel
              · simp only [htop, ↓reduceIte, zero_mul, zero_add, hcg,
                  Nat.mod_eq_of_lt (by omega : cyclicLog g hg c + 1 < orderOf g)]
                rw [show geomSumMA k g (cyclicLog g hg c + 1) =
                  geomSumMA k g (cyclicLog g hg c) + MonoidAlgebra.single (g ^ cyclicLog g hg c) 1
                  from Finset.sum_range_succ _ _, pow_cyclicLog]; abel
            · have hd1 : Even (d + 1) := hd.add_one; have hd2 : Odd (d + 2) := hd1.add_one
              simp only [sPerElem, hd1, Nat.not_even_iff_odd.mpr hd, perDiffElem, hd2,
                Nat.not_odd_iff_even.mpr hd1, ↓reduceIte, map_sum, sPerSum_single, one_smul]
              have h2 : ∑ y : C, (if cyclicLog g hg (c * y) + 1 = orderOf g then
                    MonoidAlgebra.single (1 : C) (1 : k) else 0) = MonoidAlgebra.single 1 1 := by
                have hord_pos : 0 < orderOf g := orderOf_pos g
                refine (Finset.sum_eq_single (c⁻¹ * g ^ (orderOf g - 1)) (fun y _ hy ↦ ?_)
                  (fun hm ↦ absurd (Finset.mem_univ _) hm)).trans ?_
                · split_ifs with heq
                  · exfalso; apply hy
                    have hcy : c * y = g ^ (orderOf g - 1) := by
                      rw [← pow_cyclicLog g hg (c * y),
                        show cyclicLog g hg (c * y) = orderOf g - 1 by omega]
                    calc y = c⁻¹ * (c * y) := by group
                      _ = c⁻¹ * g ^ (orderOf g - 1) := by rw [hcy]
                  · rfl
                · have hcond : cyclicLog g hg (c * (c⁻¹ * g ^ (orderOf g - 1))) + 1 =
                      orderOf g := by
                    rw [show c * (c⁻¹ * g ^ (orderOf g - 1)) = g ^ (orderOf g - 1) by group,
                      cyclicLog_pow, Nat.mod_eq_of_lt (by omega)]; omega
                  simp only [hcond, ↓reduceIte]
              rw [geomSumMA_mul_sub_one_nat, pow_cyclicLog, h2]; abel
          have hV_sC : (prodDiffV k C H (d + 1)).hom (prodHomotopyC k g hg H (d + 1) w) = 0 := by
            dsimp only [w]
            rw [prodHomotopyC_single_last, map_free_single_mul, prodDiffV_single_last,
              Finsupp.mapRange_zero]
          have hV_d : (prodDiffV k C H d).hom w = 0 := by
            dsimp only [w]; rw [map_free_single_mul, prodDiffV_single_last, Finsupp.mapRange_zero]
          simp only [show (Finsupp.single ⟨Fin.last (d + 1), emptyH H (d + 1)⟩
              (MonoidAlgebra.single (c, x) 1)) = w from rfl, LinearMap.add_apply, map_add,
            prodDiff, Rep.add_hom, Representation.IntertwiningMap.coe_add, Pi.add_apply,
            hV_d, add_zero, hV_sC]
          have hsum := congrArg₂ (· + ·) (congrArg₂ (· + ·) hH_sH hV_sH) hC_term
          rw [zero_add, sub_add_cancel] at hsum; conv_rhs => rw [← hsum]
          abel)
        (fun r h ↦ by
          have hsC0 : prodHomotopyC k g hg H (d + 1)
              (Finsupp.single ⟨r.castSucc, h⟩ (MonoidAlgebra.single (c, x) 1)) = 0 :=
            prodHomotopyC_single_ne_last k g hg H (d + 1) r.castSucc (Fin.castSucc_ne_last r) h _
          have hsC_dH : prodHomotopyC k g hg H d ((prodDiffH k g H d).hom
              (Finsupp.single ⟨r.castSucc, h⟩ (MonoidAlgebra.single (c, x) 1))) = 0 := by
            refine Fin.cases (motive := fun r : Fin (d + 1) ↦
                ∀ h : Fin (d + 1 - r.castSucc.val) → H,
                  prodHomotopyC k g hg H d ((prodDiffH k g H d).hom
                    (Finsupp.single ⟨r.castSucc, h⟩ (MonoidAlgebra.single (c, x) 1))) = 0)
              (fun h ↦ by
                rw [map_free_single_mul, prodDiffH_single_of_val_eq_zero k g H d _ rfl,
                  Finsupp.mapRange_zero, map_zero])
              (fun s h ↦ by
                rw [map_free_single_mul,
                  prodDiffH_single_of_val_eq_succ k g H d s.succ.castSucc s.castSucc rfl,
                  Finsupp.mapRange_single]
                exact prodHomotopyC_single_ne_last k g hg H d s.castSucc
                  (Fin.castSucc_ne_last s) _ _) r h
          have hsC_dV : prodHomotopyC k g hg H d ((prodDiffV k C H d).hom
              (Finsupp.single ⟨r.castSucc, h⟩ (MonoidAlgebra.single (c, x) 1))) = 0 := by
            rw [map_free_single_mul, prodDiffV_single_castSucc, mapRange_mulLeft_smul,
              Finsupp.mapRange_add (mul_add _), map_smul, map_add, Finsupp.mapRange_single,
              mapRange_mul_sum, map_sum]
            simp only [Finsupp.mapRange_single, MonoidAlgebra.single_mul_single, Prod.mk_mul_mk,
              mul_one, one_mul]
            by_cases hr : r = Fin.last d
            · subst hr
              have hsz : d - (Fin.last d).val + 1 = 1 := by simp
              rw [← Equiv.sum_comp (finCongr hsz.symm), Fin.sum_univ_one]
              simp only [Fin.val_zero, zero_add, pow_one, finCongr_apply, Fin.val_cast]
              rw [show MonoidAlgebra.single (c, x) (-1 : k) =
                  (-1 : k) • MonoidAlgebra.single (c, x) (1 : k) by simp,
                ← Finsupp.smul_single, map_smul, prodHomotopyC_single_last,
                prodHomotopyC_single_last, neg_one_smul, add_neg_cancel, smul_zero]
            · rw [prodHomotopyC_single_ne_last k g hg H d r hr, zero_add,
                Finset.sum_eq_zero fun _ _ ↦ prodHomotopyC_single_ne_last k g hg H d r hr _ _,
                smul_zero]
          have hH_sH : (prodDiffH k g H (d + 1)).hom (prodHomotopyH k C H (d + 1)
                (Finsupp.single ⟨r.castSucc, h⟩ (MonoidAlgebra.single (c, x) 1))) +
              prodHomotopyH k C H d ((prodDiffH k g H d).hom
                (Finsupp.single ⟨r.castSucc, h⟩ (MonoidAlgebra.single (c, x) 1))) = 0 := by
            refine Fin.cases (motive := fun r : Fin (d + 1) ↦
                ∀ h : Fin (d + 1 - r.castSucc.val) → H,
                  (prodDiffH k g H (d + 1)).hom (prodHomotopyH k C H (d + 1)
                      (Finsupp.single ⟨r.castSucc, h⟩ (MonoidAlgebra.single (c, x) 1))) +
                    prodHomotopyH k C H d ((prodDiffH k g H d).hom
                      (Finsupp.single ⟨r.castSucc, h⟩ (MonoidAlgebra.single (c, x) 1))) = 0)
              (fun h ↦ by
                rw [prodHomotopyH_single, map_smul, map_free_single_mul,
                  prodDiffH_single_of_val_eq_zero k g H (d + 1) _ rfl,
                  Finsupp.mapRange_zero, smul_zero, zero_add, map_free_single_mul,
                  prodDiffH_single_of_val_eq_zero k g H d _ rfl, Finsupp.mapRange_zero, map_zero])
              (fun s h ↦ by
                rw [prodHomotopyH_single, map_smul, map_free_single_mul,
                  prodDiffH_single_of_val_eq_succ k g H (d + 1) s.succ.castSucc.castSucc
                    s.castSucc.castSucc rfl,
                  Finsupp.mapRange_single, map_free_single_mul,
                  prodDiffH_single_of_val_eq_succ k g H d s.succ.castSucc s.castSucc rfl,
                  Finsupp.mapRange_single, prodHomotopyH_mul_inlMA]
                have hsz1 : d + 1 - s.castSucc.castSucc.val =
                    d + 2 - s.succ.castSucc.castSucc.val := by
                  simp only [Fin.val_succ, Fin.val_castSucc]; omega
                have hsz2 : d - s.castSucc.val = d + 1 - s.succ.castSucc.val := by
                  simp only [Fin.val_succ, Fin.val_castSucc]; omega
                have hidx_eq :
                    ((Fin.cons x h) ∘ Fin.cast (Nat.succ_sub
                        (Nat.le_of_lt_succ s.succ.castSucc.2))) ∘ Fin.cast hsz1 =
                    (Fin.cons x (h ∘ Fin.cast hsz2)) ∘
                      Fin.cast (Nat.succ_sub (Nat.le_of_lt_succ s.castSucc.2)) := by
                  funext i
                  obtain ⟨j, rfl⟩ := (Fin.castOrderIso
                    (Nat.succ_sub (Nat.le_of_lt_succ s.castSucc.2))).symm.surjective i
                  refine Fin.cases ?_ (fun l ↦ ?_) j
                  · change (Fin.cons (α := fun _ ↦ H) x h) 0 =
                      (Fin.cons (α := fun _ ↦ H) x _) 0; rfl
                  · change (Fin.cons (α := fun _ ↦ H) x h) (l.cast hsz2).succ =
                      (Fin.cons (α := fun _ ↦ H) x _) l.succ; rfl
                have hpeq : perDiffElem k g (s.castSucc.castSucc.val + 1) =
                    perDiffElem k g (s.castSucc.val + 1) := rfl
                have hsign : (-1 : k) ^ s.succ.castSucc.val + (-1 : k) ^ s.castSucc.val = 0 := by
                  simp [pow_succ]
                rw [hidx_eq, hpeq, ← add_smul, hsign, zero_smul]) r h
          have hV_sH : (prodDiffV k C H (d + 1)).hom (prodHomotopyH k C H (d + 1)
                (Finsupp.single ⟨r.castSucc, h⟩ (MonoidAlgebra.single (c, x) 1))) +
              prodHomotopyH k C H d ((prodDiffV k C H d).hom
                (Finsupp.single ⟨r.castSucc, h⟩ (MonoidAlgebra.single (c, x) 1))) =
              Finsupp.single ⟨r.castSucc, h⟩ (MonoidAlgebra.single (c, x) 1) := by
            let q := d - r.val
            let h'' : Fin (q + 1) → H :=
              h ∘ Fin.cast (Nat.succ_sub (Nat.le_of_lt_succ r.2)).symm
            rw [prodHomotopyH_single, map_smul, map_free_single_mul, prodDiffV_single_castSucc,
              map_free_single_mul, prodDiffV_single_castSucc, mapRange_mulLeft_smul,
              Finsupp.mapRange_add (mul_add _), Finsupp.mapRange_single, mapRange_mulLeft_smul,
              Finsupp.mapRange_add (mul_add _), Finsupp.mapRange_single,
              mapRange_mul_sum, mapRange_mul_sum]
            simp only [Finsupp.mapRange_single, smul_smul, ← pow_add,
              ← two_mul, Even.neg_one_pow (even_two_mul _), one_smul, map_smul, map_add, map_sum,
              MonoidAlgebra.single_mul_single, Prod.mk_mul_mk, mul_one, one_mul, Fin.val_castSucc]
            rw [Fin.sum_univ_succ]
            have hcons0 : ((Fin.cons x h ∘ Fin.cast (Nat.succ_sub (Nat.le_of_lt_succ
                r.castSucc.2))) ∘ Fin.cast (Nat.succ_sub (Nat.le_of_lt_succ r.castSucc.2)).symm) =
                Fin.cons x h := by funext i; rfl
            have hcons_c0 : Fin.contractNth 0 (· * ·) (Fin.cons x h) =
                (Fin.cons (x * h'' 0) (fun i : Fin q ↦ h'' i.succ)) ∘
                  Fin.cast (Nat.succ_sub (Nat.le_of_lt_succ r.2)) := by
              funext i
              obtain ⟨j, rfl⟩ := (Fin.castOrderIso
                (Nat.succ_sub (Nat.le_of_lt_succ r.2))).symm.surjective i
              refine Fin.cases ?_ (fun l ↦ ?_) j
              · change Fin.contractNth 0 (· * ·) (Fin.cons x h)
                    ⟨0, by simp only [Fin.val_castSucc]; omega⟩ = x * h'' 0
                rw [Fin.contractNth_apply_of_eq 0 _ _ _ rfl]; rfl
              · change Fin.contractNth 0 (· * ·) (Fin.cons x h)
                    (l.succ.cast (Nat.succ_sub (Nat.le_of_lt_succ r.2)).symm) = h'' l.succ
                rw [Fin.contractNth_apply_of_gt (0 : Fin (d + 1 - r.castSucc.val + 1)) (· * ·)
                  (Fin.cons x h) (l.succ.cast (Nat.succ_sub (Nat.le_of_lt_succ r.2)).symm)
                  (by simp)]; rfl
            have hcons_csucc (j : Fin (q + 1)) :
                Fin.contractNth (j.cast (Nat.succ_sub (Nat.le_of_lt_succ r.2)).symm).succ (· * ·)
                  (Fin.cons x h) =
                (Fin.cons x (j.contractNth (· * ·) h'')) ∘
                  Fin.cast (Nat.succ_sub (Nat.le_of_lt_succ r.2)) := by
              funext i
              obtain ⟨l, rfl⟩ := (Fin.castOrderIso
                (Nat.succ_sub (Nat.le_of_lt_succ r.2))).symm.surjective i
              refine Fin.cases ?_ (fun m ↦ ?_) l
              · change Fin.contractNth _ (· * ·) (Fin.cons x h)
                    ⟨0, by simp only [Fin.val_castSucc]; omega⟩ = x
                rw [Fin.contractNth_apply_of_lt _ _ _ _ (Nat.succ_pos _)]; rfl
              · change Fin.contractNth _ (· * ·) (Fin.cons x h)
                    (m.succ.cast (Nat.succ_sub (Nat.le_of_lt_succ r.2)).symm) =
                  j.contractNth (· * ·) h'' m
                rcases lt_trichotomy m.val j.val with hlt | heq | hgt
                · rw [Fin.contractNth_apply_of_lt _ _ _ _ (Nat.succ_lt_succ hlt),
                    Fin.contractNth_apply_of_lt _ _ _ _ hlt]; rfl
                · rw [Fin.contractNth_apply_of_eq _ _ _ _ (by simp [heq]),
                    Fin.contractNth_apply_of_eq _ _ _ _ heq]; rfl
                · rw [Fin.contractNth_apply_of_gt _ _ _ _ (Nat.succ_lt_succ hgt),
                    Fin.contractNth_apply_of_gt _ _ _ _ hgt]; rfl
            rw [hcons0, hcons_c0, prodHomotopyH_single, smul_add,
              smul_smul, ← pow_add, ← two_mul, Even.neg_one_pow (even_two_mul _), one_smul,
              Finset.smul_sum]
            simp only [Fin.cons_zero, Fin.cons_succ]
            have hsum_j : ∑ j : Fin (d + 1 - r.val),
                Finsupp.single (⟨r.castSucc, Fin.contractNth j.succ (· * ·) (Fin.cons x h)⟩ :
                  ProdIdx H (d + 1))
                  (MonoidAlgebra.single (c, (1 : H)) ((-1 : k) ^ (j.succ.val + 1))) =
                -(∑ j : Fin (q + 1), (-1 : k) ^ r.val • prodHomotopyH k C H d
                    (Finsupp.single (⟨r, j.contractNth (· * ·) h''⟩ : ProdIdx H d)
                      (MonoidAlgebra.single (c, x) ((-1 : k) ^ (j.val + 1))))) := by
              rw [← Finset.sum_neg_distrib]
              refine Finset.sum_nbij'
                (fun j ↦ j.cast (Nat.succ_sub (Nat.le_of_lt_succ r.2)))
                (fun j ↦ j.cast (Nat.succ_sub (Nat.le_of_lt_succ r.2)).symm)
                (fun _ _ ↦ Finset.mem_univ _) (fun _ _ ↦ Finset.mem_univ _)
                (fun _ _ ↦ by ext; rfl) (fun _ _ ↦ by ext; rfl) fun j _ ↦ ?_
              have hsc : Finsupp.single (⟨r, (j.cast (Nat.succ_sub
                      (Nat.le_of_lt_succ r.2))).contractNth (· * ·) h''⟩ : ProdIdx H d)
                    (MonoidAlgebra.single (c, x) ((-1 : k) ^ ((j.cast (Nat.succ_sub
                      (Nat.le_of_lt_succ r.2))).val + 1))) = (-1 : k) ^ (j.val + 1) •
                    Finsupp.single (⟨r, (j.cast (Nat.succ_sub (Nat.le_of_lt_succ r.2))).contractNth
                      (· * ·) h''⟩ : ProdIdx H d) (MonoidAlgebra.single (c, x) 1) := by
                rw [Finsupp.smul_single, MonoidAlgebra.smul_single, smul_eq_mul, mul_one]; rfl
              rw [hsc, map_smul, prodHomotopyH_single, smul_smul, smul_smul,
                show (-1 : k) ^ r.val * (-1 : k) ^ (j.val + 1) * (-1 : k) ^ r.val =
                    (-1 : k) ^ (j.val + 1) by
                  rw [mul_right_comm, ← pow_add, ← two_mul,
                    Even.neg_one_pow (even_two_mul _), one_mul],
                ← neg_smul, Finsupp.smul_single, MonoidAlgebra.smul_single, smul_eq_mul,
                mul_one, Fin.val_succ, pow_succ, mul_neg_one]
              congr 1; exact Sigma.ext rfl (heq_of_eq
                (hcons_csucc (j.cast (Nat.succ_sub (Nat.le_of_lt_succ r.2)))))
            rw [hsum_j, Fin.val_zero, zero_add, pow_one,
              show MonoidAlgebra.single (c, (1 : H)) (-1 : k) =
                -(MonoidAlgebra.single (c, (1 : H)) (1 : k)) by simp, Finsupp.single_neg]
            let A : free k (C × H) (ProdIdx H (d + 1)) :=
              Finsupp.single ⟨r.castSucc, (Fin.cons (x * h'' 0) fun i ↦ h'' i.succ) ∘
                Fin.cast (Nat.succ_sub (Nat.le_of_lt_succ r.2))⟩ (MonoidAlgebra.single (c, 1) 1)
            let B : free k (C × H) (ProdIdx H (d + 1)) := ∑ j : Fin (q + 1), (-1 : k) ^ r.val •
              prodHomotopyH k C H d (Finsupp.single ⟨r, j.contractNth (· * ·) h''⟩
                (MonoidAlgebra.single (c, x) ((-1 : k) ^ (j.val + 1))))
            change Finsupp.single ⟨r.castSucc, h⟩ (MonoidAlgebra.single (c, x) 1) +
                (-A + -B) + (A + B) =
              Finsupp.single ⟨r.castSucc, h⟩ (MonoidAlgebra.single (c, x) 1)
            abel
          simp only [LinearMap.add_apply, map_add, prodDiff, Rep.add_hom,
            Representation.IntertwiningMap.coe_add, Pi.add_apply, hsC0, add_zero, hsC_dH, hsC_dV]
          have hsum := congrArg₂ (· + ·) hH_sH hV_sH
          rw [zero_add] at hsum; conv_rhs => rw [← hsum]
          abel) p h
    | add _ _ h₁ h₂ =>
      simp only [Finsupp.single_add, map_add]
      have := congrArg₂ (· + ·) h₁ h₂; rw [← this]; abel
    | smul _ _ hm =>
      rw [← Finsupp.smul_single, map_smul, map_smul, map_smul, map_smul, ← smul_add, hm]

/-- Augmentation chain map `cyclicProdComplex ⟶ single₀ (Rep.trivial k (C × H) k)`
(`\label{thm:sct-cpr-resolution}`). -/
@[expose] def cyclicProdAugToSingle₀ :
    cyclicProdComplex k g H ⟶ (ChainComplex.single₀ _).obj (Rep.trivial k (C × H) k) :=
  ((cyclicProdComplex k g H).toSingle₀Equiv _).symm
    ⟨cyclicProdAug k C H, prodDiff_zero_comp_aug k g H⟩

include hg

theorem cyclicProdAugToSingle₀_quasiIso : QuasiIso (cyclicProdAugToSingle₀ k g H) := by
  rw [← HomologicalComplex.quasiIso_map_iff_of_preservesHomology _ (forget₂ _ (ModuleCat.{u} k))]
  let F := (forget₂ (Rep.{u} k (C × H)) (ModuleCat.{u} k)).mapHomologicalComplex
    (ComplexShape.down ℕ)
  let C₀ := F.obj (cyclicProdComplex k g H)
  let M₀ := (forget₂ (Rep.{u} k (C × H)) (ModuleCat.{u} k)).obj (Rep.trivial k (C × H) k)
  let hhom : C₀ ⟶ (ChainComplex.single₀ (ModuleCat.{u} k)).obj M₀ :=
    F.map (cyclicProdAugToSingle₀ k g H) ≫
      (HomologicalComplex.singleMapHomologicalComplex (forget₂ _ (ModuleCat.{u} k))
        (ComplexShape.down ℕ) 0).hom.app (Rep.trivial k (C × H) k)
  have hhom0 : hhom.f 0 = (forget₂ _ (ModuleCat.{u} k)).map (cyclicProdAug k C H) := by
    change (forget₂ _ (ModuleCat.{u} k)).map ((cyclicProdAugToSingle₀ k g H).f 0) ≫ 𝟙 _ = _
    rw [Category.comp_id]
    exact congrArg _ (ChainComplex.toSingle₀Equiv_symm_apply_f_zero _ _)
  let hinv : (ChainComplex.single₀ (ModuleCat.{u} k)).obj M₀ ⟶ C₀ :=
    (ChainComplex.fromSingle₀Equiv C₀ M₀).symm (forgetSec k C H)
  let ht : ∀ i j, C₀.X i ⟶ C₀.X j := fun i j ↦
    if hij : i + 1 = j then
      ModuleCat.ofHom (-(prodHomotopyH k C H i + prodHomotopyC k g hg H i)) ≫
        eqToHom (by subst hij; rfl)
    else 0
  have hht (n : ℕ) : ht n (n + 1) =
      ModuleCat.ofHom (-(prodHomotopyH k C H n + prodHomotopyC k g hg H n)) := by
    apply ModuleCat.hom_ext; refine LinearMap.ext fun u ↦ ?_
    dsimp only [ht]; rw [dite_eq_left rfl]; rfl
  have hd (n : ℕ) : C₀.d (n + 1) n = (forget₂ _ (ModuleCat.{u} k)).map (prodDiff k g H n) :=
    congrArg (forget₂ (Rep.{u} k (C × H)) (ModuleCat.{u} k)).map
      (ChainComplex.of_d (fun d ↦ free k (C × H) (ProdIdx H d)) (prodDiff k g H) n)
  let he : HomotopyEquiv C₀ ((ChainComplex.single₀ (ModuleCat.{u} k)).obj M₀) :=
    { hom := hhom
      inv := hinv
      homotopyHomInvId :=
        { hom := ht
          zero := fun i j h ↦ dite_eq_right_iff.mpr fun hij ↦ absurd hij h
          comm := fun i ↦ by
            cases i with
            | zero =>
              rw [dNext_eq_zero _ _ (by simp),
                prevD_eq _ (show (ComplexShape.down ℕ).Rel 1 0 from rfl), HomologicalComplex.comp_f,
                HomologicalComplex.id_f, zero_add, hhom0,
                show hinv.f 0 = forgetSec k C H from
                  ChainComplex.fromSingle₀Equiv_symm_apply_f_zero _, hht 0, hd 0]
              apply ModuleCat.hom_ext
              refine LinearMap.ext fun (u : (free k (C × H) (ProdIdx H 0)).V) ↦ ?_
              change ((cyclicProdAug k C H).hom u : k) •
                  Finsupp.single (⟨0, emptyH H 0⟩ : ProdIdx H 0) (MonoidAlgebra.single (1, 1) 1) =
                (prodDiff k g H 0).hom
                  ((-(prodHomotopyH k C H 0 + prodHomotopyC k g hg H 0)) u) + u
              rw [LinearMap.neg_apply, map_neg, prodHomotopy_zero]; abel
            | succ d =>
              rw [dNext_eq _ (show (ComplexShape.down ℕ).Rel (d + 1) d from rfl),
                prevD_eq _ (show (ComplexShape.down ℕ).Rel (d + 2) (d + 1) from rfl),
                HomologicalComplex.comp_f, HomologicalComplex.id_f,
                show hinv.f (d + 1) = 0 from ChainComplex.fromSingle₀Equiv_symm_apply_f_succ _ d,
                comp_zero, hht d, hht (d + 1), hd d, hd (d + 1)]
              apply ModuleCat.hom_ext
              refine LinearMap.ext fun (u : (free k (C × H) (ProdIdx H (d + 1))).V) ↦ ?_
              let a := (prodDiff k g H (d + 1)).hom
                ((prodHomotopyH k C H (d + 1) + prodHomotopyC k g hg H (d + 1)) u)
              let b := (prodHomotopyH k C H d + prodHomotopyC k g hg H d) ((prodDiff k g H d).hom u)
              have hab : a + b = u := prodHomotopy_succ k g hg H d u
              change (0 : (free k (C × H) (ProdIdx H (d + 1))).V) =
                (-(prodHomotopyH k C H d + prodHomotopyC k g hg H d)) ((prodDiff k g H d).hom u) +
                (prodDiff k g H (d + 1)).hom
                  ((-(prodHomotopyH k C H (d + 1) + prodHomotopyC k g hg H (d + 1))) u) + u
              simp only [LinearMap.neg_apply, map_neg]
              change 0 = -b + -a + u; rw [← hab]; abel }
      homotopyInvHomId := Homotopy.ofEq (HomologicalComplex.hom_ext _ _ fun i ↦ by
        cases i with
        | zero =>
          exact (HomologicalComplex.comp_f _ _ 0).trans ((congrArg₂ (· ≫ ·)
            (ChainComplex.fromSingle₀Equiv_symm_apply_f_zero _) hhom0).trans
            ((forgetSec_comp_aug k C H).trans
              (HomologicalComplex.id_f ((ChainComplex.single₀ (ModuleCat.{u} k)).obj M₀) 0).symm))
        | succ d =>
          exact (HomologicalComplex.isZero_single_obj_X _ _ _ _ (by simp)).eq_of_src _ _) }
  exact quasiIso_of_comp_right (hφφ' := he.quasiIso_hom)

/-- Free projective resolution `P_•(C) ⊗ B_•(H)` of `Rep.trivial k (C × H) k`
(`\label{thm:sct-cpr-resolution}`). -/
@[expose] def cyclicProdResolution : ProjectiveResolution (Rep.trivial k (C × H) k) where
  complex := cyclicProdComplex k g H
  projective n := (inferInstance : Projective (free k (C × H) (ProdIdx H n)))
  π := cyclicProdAugToSingle₀ k g H
  quasiIso := cyclicProdAugToSingle₀_quasiIso k g hg H

theorem cyclicProdResolution_π_f_zero :
    (cyclicProdResolution k g hg H).π.f 0 = cyclicProdAug k C H :=
  ChainComplex.toSingle₀Equiv_symm_apply_f_zero _ _

@[simp] theorem cyclicProdResolution_complex_d (d : ℕ) :
    (cyclicProdResolution k g hg H).complex.d (d + 1) d = prodDiff k g H d :=
  ChainComplex.of_d (fun d ↦ free k (C × H) (ProdIdx H d)) (prodDiff k g H) d
end FiniteCyclicComplex
end PaperLib.NumberTheory.Iwasawa.SouleChernTower.CyclicProdResolution
