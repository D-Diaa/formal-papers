/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic
public import PaperLib.NumberTheory.Iwasawa.SouleChern.TorusWeyl
public import PaperLib.NumberTheory.Iwasawa.SouleChernTower.ProductKunnethDetect

import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Sylow
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import PaperLib.NumberTheory.Iwasawa.SouleChernTower.CyclicTorusKunneth
import PaperLib.NumberTheory.Iwasawa.SouleChernTower.WreathCohomDetect
import TauCeti.RepresentationTheory.Homological.GroupCohomology.Corestriction

/-!
# Torus and `GL_2`-Block Mod-`ℓ` Cohomology Detection for `GL_N(𝔽_q)`

Building on `ProductKunnethDetect` and `WreathCohomDetect`, proves universal mod-`ℓ` cohomology
detection of `GL_N(Fq)` for every finite field `Fq`, rank `N`, degree `d`, and prime `ℓ ∣ |Fq| - 1`
under standard Lean axioms (`[propext, Classical.choice, Quot.sound]`):

1. **Block-Repeat and Block-Wreath Embeddings with Vandermonde Conjugation**:
   `blockRepeatHom`, `gl2BlockHom`, `blockWreathHom`, explicit `ℓ × ℓ` Vandermonde conjugation
   `V_ζ ⊗ I_k` over `Fq`, and `map_blockRepeatHom_injective` via `WreathCohomDetect`.
2. **Universal Torus Detection (`ℓ ≠ 2 ∨ |Fq| ≡ 1 mod 4`)**:
   `map_diagonalTorusHom_injective_of_dvd_sub_one`: `res_{T_N}^{GL_N}` is injective on
   `H^d(GL_N(Fq); ZMod ℓ)` for all `N, d`.
3. **Universal `GL_2`-Block Detection (`ℓ = 2`, `|Fq| ≡ 3 mod 4`)**:
   `map_gl2BlockHom_injective_mod_two` and `gl2BlockHom_diagonalTorus_equiv`:
   `res_{GL_2^{⌊N/2⌋} × GL_{N%2}}^{GL_N}` is injective on `H^d(GL_N(Fq); ZMod 2)` for all `N, d`.

## References

* D. Quillen, *On the cohomology and K-theory of the general linear groups over a finite field*,
  Ann. of Math. (2) **96** (1972), 552–586, Sections 5–9.
* M. Nakaoka, *Cohomology mod `p` of the `p`-fold symmetric products of spheres*, J. Math. Soc.
  Japan **8** (1956), 197–229.
-/

public noncomputable section

open CategoryTheory Matrix Rep groupCohomology
open PaperLib.NumberTheory.Iwasawa.SouleChern.Simplicial
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.CyclicProdResolution
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.CyclicTorusKunneth
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.ProductKunnethDetect
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.TorusKunnethBase
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.WreathCohomDetect
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.WreathTensorBar
open scoped BigOperators

namespace PaperLib.NumberTheory.Iwasawa.SouleChernTower.TorusSylowDetect

/-! ### 1. Block-Repeat, Block-Wreath, and Vandermonde Conjugation -/

section BlockWreathVandermonde

private lemma padicValNat_eq_fact' {r : ℕ} [Fact r.Prime] (n : ℕ) :
    padicValNat r n = n.factorization r :=
  Nat.padicValNat_def.trans (Nat.factorization_def n Fact.out).symm

/-- `m`-fold block-diagonal embedding `(Fin m → GL_k(R)) →* GL_{m * k}(R)` indexed by
`finProdFinEquiv : Fin m × Fin k ≃ Fin (m * k)` (`\label{def:sct-tsd-block}`). -/
@[expose] def blockRepeatHom (R : Type*) [CommRing R] (m k : ℕ) :
    (Fin m → GL (Fin k) R) →* GL (Fin (m * k)) R where
  toFun B :=
    { val := Matrix.of fun i j ↦
        let pi := finProdFinEquiv.symm i
        let pj := finProdFinEquiv.symm j
        if pi.1 = pj.1 then (B pi.1 : Matrix (Fin k) (Fin k) R) pi.2 pj.2 else 0
      inv := Matrix.of fun i j ↦
        let pi := finProdFinEquiv.symm i
        let pj := finProdFinEquiv.symm j
        if pi.1 = pj.1 then ((B pi.1)⁻¹ : Matrix (Fin k) (Fin k) R) pi.2 pj.2 else 0
      val_inv := by
        ext i j
        obtain ⟨⟨a, r⟩, rfl⟩ := finProdFinEquiv.surjective i
        obtain ⟨⟨b, s⟩, rfl⟩ := finProdFinEquiv.surjective j
        simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply,
          finProdFinEquiv.symm_apply_apply, Equiv.apply_eq_iff_eq, Prod.mk.injEq]
        rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
        simp only [finProdFinEquiv.symm_apply_apply]
        rw [Finset.sum_eq_single a]
        · simp only [↓reduceIte]
          by_cases hab : a = b
          · subst hab; simp only [↓reduceIte, true_and]
            have h := congrFun (congrFun (B a).val_inv r) s
            simpa [Matrix.mul_apply, Matrix.one_apply] using h
          · simp [hab]
        · intro c _ hca; simp [Ne.symm hca]
        · intro hm; exact absurd (Finset.mem_univ a) hm
      inv_val := by
        ext i j
        obtain ⟨⟨a, r⟩, rfl⟩ := finProdFinEquiv.surjective i
        obtain ⟨⟨b, s⟩, rfl⟩ := finProdFinEquiv.surjective j
        simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply,
          finProdFinEquiv.symm_apply_apply, Equiv.apply_eq_iff_eq, Prod.mk.injEq]
        rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
        simp only [finProdFinEquiv.symm_apply_apply]
        rw [Finset.sum_eq_single a]
        · simp only [↓reduceIte]
          by_cases hab : a = b
          · subst hab; simp only [↓reduceIte, true_and]
            have h := congrFun (congrFun (B a).inv_val r) s
            simpa [Matrix.mul_apply, Matrix.one_apply] using h
          · simp [hab]
        · intro c _ hca; simp [Ne.symm hca]
        · intro hm; exact absurd (Finset.mem_univ a) hm }
  map_one' := by
    apply Units.ext; ext i j
    obtain ⟨⟨a, r⟩, rfl⟩ := finProdFinEquiv.surjective i
    obtain ⟨⟨b, s⟩, rfl⟩ := finProdFinEquiv.surjective j
    simp only [Matrix.of_apply, finProdFinEquiv.symm_apply_apply, Pi.one_apply, Units.val_one,
      Matrix.one_apply, Equiv.apply_eq_iff_eq, Prod.mk.injEq]
    by_cases hab : a = b
    · subst hab; simp
    · simp [hab]
  map_mul' B₁ B₂ := by
    apply Units.ext; ext i j
    obtain ⟨⟨a, r⟩, rfl⟩ := finProdFinEquiv.surjective i
    obtain ⟨⟨b, s⟩, rfl⟩ := finProdFinEquiv.surjective j
    simp only [Units.val_mul, Matrix.mul_apply, Matrix.of_apply, finProdFinEquiv.symm_apply_apply,
      Pi.mul_apply]
    rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
    simp only [finProdFinEquiv.symm_apply_apply]
    rw [Finset.sum_eq_single a]
    · simp only [↓reduceIte]
      by_cases hab : a = b
      · subst hab; simp
      · simp [hab]
    · intro c _ hca; simp [Ne.symm hca]
    · intro hm; exact absurd (Finset.mem_univ a) hm

@[simp] theorem coe_blockRepeatHom_apply (R : Type*) [CommRing R] (m k : ℕ)
    (B : Fin m → GL (Fin k) R) (a b : Fin m) (r s : Fin k) :
    (blockRepeatHom R m k B : Matrix (Fin (m * k)) (Fin (m * k)) R)
        (finProdFinEquiv (a, r)) (finProdFinEquiv (b, s)) =
      if a = b then (B a : Matrix (Fin k) (Fin k) R) r s else 0 := by
  simp only [blockRepeatHom, MonoidHom.coe_mk, OneHom.coe_mk, Matrix.of_apply,
    finProdFinEquiv.symm_apply_apply]

/-- Block-diagonal `GL_2^{⌊N/2⌋} × GL_{N%2}` embedding into `GL_N(R)`
(`\label{def:sct-tsd-block}`). -/
@[expose] def gl2BlockHom (R : Type*) [CommRing R] (N : ℕ) :
    (Fin (N / 2) → GL (Fin 2) R) × (Fin (N % 2) → Rˣ) →* GL (Fin N) R :=
  ((finCongr (by omega : N / 2 * 2 + N % 2 = N)).reindexGL R).toMonoidHom.comp
    ((blockDirectSumHom R (N / 2 * 2) (N % 2)).comp
      ((blockRepeatHom R (N / 2) 2).prodMap (diagonalTorusHom R (N % 2))))

private def blockCycPermHom (R : Type*) [CommRing R] (p k : ℕ) [NeZero p] :
    Cyc p →* GL (Fin (p * k)) R where
  toFun c :=
    let σ : Equiv.Perm (Fin (p * k)) :=
      (finProdFinEquiv.symm.trans ((MulAction.toPerm c).prodCongr (Equiv.refl (Fin k)))).trans
        finProdFinEquiv
    weylPermHom R (p * k) σ
  map_one' := by
    have h1 : (finProdFinEquiv.symm.trans
        ((MulAction.toPerm (1 : Cyc p)).prodCongr (Equiv.refl (Fin k)))).trans finProdFinEquiv =
        (1 : Equiv.Perm (Fin (p * k))) := by
      ext i; obtain ⟨⟨a, r⟩, rfl⟩ := finProdFinEquiv.surjective i; simp
    rw [h1, map_one]
  map_mul' c₁ c₂ := by
    let σ (c : Cyc p) : Equiv.Perm (Fin (p * k)) :=
      (finProdFinEquiv.symm.trans ((MulAction.toPerm c).prodCongr (Equiv.refl (Fin k)))).trans
        finProdFinEquiv
    change weylPermHom R (p * k) (σ (c₁ * c₂)) =
      weylPermHom R (p * k) (σ c₁) * weylPermHom R (p * k) (σ c₂)
    rw [← map_mul]; congr 1
    ext i; obtain ⟨⟨a, r⟩, rfl⟩ := finProdFinEquiv.surjective i
    simp [σ, mul_smul]

private lemma coe_blockCycPermHom (R : Type*) [CommRing R] (p k : ℕ) [NeZero p]
    (c : Cyc p) (a b : Fin p) (r s : Fin k) :
    (blockCycPermHom R p k c : Matrix (Fin (p * k)) (Fin (p * k)) R)
        (finProdFinEquiv (a, r)) (finProdFinEquiv (b, s)) =
      if c⁻¹ • a = b ∧ r = s then 1 else 0 := by
  change (weylPermHom R (p * k) _ : Matrix (Fin (p * k)) (Fin (p * k)) R) _ _ = _
  rw [coe_weylPermHom]
  simp only [Equiv.Perm.permMatrix]
  have heq :
      (((finProdFinEquiv.symm.trans
          ((MulAction.toPerm c).prodCongr (Equiv.refl (Fin k)))).trans finProdFinEquiv)⁻¹
        (finProdFinEquiv (a, r)) = finProdFinEquiv (b, s)) ↔
      (c⁻¹ • a = b ∧ r = s) := by
    have hinv :
        ((finProdFinEquiv.symm.trans
          ((MulAction.toPerm c).prodCongr (Equiv.refl (Fin k)))).trans finProdFinEquiv)⁻¹
          (finProdFinEquiv (a, r)) = finProdFinEquiv (c⁻¹ • a, r) := by
      change (finProdFinEquiv.symm.trans
        (((MulAction.toPerm c).prodCongr (Equiv.refl (Fin k))).symm.trans finProdFinEquiv))
        (finProdFinEquiv (a, r)) = _
      simp [Equiv.prodCongr_symm]
    rw [hinv, Equiv.apply_eq_iff_eq, Prod.mk.injEq]
  by_cases h : c⁻¹ • a = b ∧ r = s
  · simp [h, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply]
  · simp [h, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply]

private def blockWreathHom (R : Type*) [CommRing R] (p k : ℕ) [NeZero p]
    {H : Type} [Group H] (ι : H →* GL (Fin k) R) :
    WreathCyc H p →* GL (Fin (p * k)) R where
  toFun x := blockRepeatHom R p k (fun i ↦ ι (x.left i)) * blockCycPermHom R p k x.right
  map_one' := by
    have h1 : (fun i : Fin p ↦ ι ((1 : WreathCyc H p).left i)) = 1 := funext fun _ ↦ map_one ι
    change blockRepeatHom R p k (fun i ↦ ι ((1 : WreathCyc H p).left i)) *
      blockCycPermHom R p k (1 : Cyc p) = 1
    rw [h1, map_one, map_one, mul_one]
  map_mul' x y := by
    have hswap : blockCycPermHom R p k x.right * blockRepeatHom R p k (fun i ↦ ι (y.left i)) =
        blockRepeatHom R p k (fun i ↦ ι (y.left (x.right⁻¹ • i))) *
          blockCycPermHom R p k x.right := by
      apply Units.ext; ext i j
      obtain ⟨⟨a, r⟩, rfl⟩ := finProdFinEquiv.surjective i
      obtain ⟨⟨b, s⟩, rfl⟩ := finProdFinEquiv.surjective j
      simp only [Units.val_mul, Matrix.mul_apply]
      rw [← Equiv.sum_comp finProdFinEquiv, ← Equiv.sum_comp finProdFinEquiv,
        Fintype.sum_prod_type, Fintype.sum_prod_type]
      rw [Finset.sum_eq_single (x.right⁻¹ • a)]
      · rw [Finset.sum_eq_single r]
        · rw [coe_blockCycPermHom, coe_blockRepeatHom_apply]
          simp only [and_self, ↓reduceIte, one_mul]
          symm
          rw [Finset.sum_eq_single a]
          · rw [Finset.sum_eq_single s]
            · rw [coe_blockRepeatHom_apply, coe_blockCycPermHom]
              by_cases hab : x.right⁻¹ • a = b <;> simp [hab]
            · intro s' _ hs'
              rw [coe_blockCycPermHom, ite_eq_right (fun h ↦ hs' h.2), mul_zero]
            · intro hm; exact absurd (Finset.mem_univ s) hm
          · intro c _ hca
            refine Finset.sum_eq_zero fun s' _ ↦ ?_
            rw [coe_blockRepeatHom_apply, ite_eq_right (Ne.symm hca), zero_mul]
          · intro hm; exact absurd (Finset.mem_univ a) hm
        · intro r' _ hr'
          rw [coe_blockCycPermHom, ite_eq_right (fun h ↦ hr' h.2.symm), zero_mul]
        · intro hm; exact absurd (Finset.mem_univ r) hm
      · intro c _ hc
        refine Finset.sum_eq_zero fun r' _ ↦ ?_
        rw [coe_blockCycPermHom, ite_eq_right (fun h ↦ hc h.1.symm), zero_mul]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    have hleft : (fun i : Fin p ↦ ι ((x * y).left i)) =
        (fun i ↦ ι (x.left i)) * (fun i ↦ ι (y.left (x.right⁻¹ • i))) := by
      funext i
      rw [Pi.mul_apply, ← map_mul]
      exact congrArg ι (TauCeti.PermutationWreathProduct.mul_left x y i)
    simp only [SemidirectProduct.mul_right, hleft, map_mul, mul_assoc]
    rw [← mul_assoc (blockCycPermHom R p k x.right), hswap, mul_assoc]

private lemma coe_blockWreathHom_apply (R : Type*) [CommRing R] (p k : ℕ) [NeZero p]
    {H : Type} [Group H] (ι : H →* GL (Fin k) R) (z : WreathCyc H p)
    (a b : Fin p) (r s : Fin k) :
    (blockWreathHom R p k ι z : Matrix (Fin (p * k)) (Fin (p * k)) R)
        (finProdFinEquiv (a, r)) (finProdFinEquiv (b, s)) =
      if z.right⁻¹ • a = b then (ι (z.left a) : Matrix (Fin k) (Fin k) R) r s else 0 := by
  change ∑ t : Fin (p * k),
      (blockRepeatHom R p k (fun i ↦ ι (z.left i)) : Matrix _ _ R) (finProdFinEquiv (a, r)) t *
      (blockCycPermHom R p k z.right : Matrix _ _ R) t (finProdFinEquiv (b, s)) = _
  rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single a]
  · rw [Finset.sum_eq_single s]
    · rw [coe_blockRepeatHom_apply, coe_blockCycPermHom]
      by_cases hab : z.right⁻¹ • a = b <;> simp [hab]
    · intro s' _ hs'; rw [coe_blockCycPermHom, ite_eq_right (fun h ↦ hs' h.2), mul_zero]
    · intro hm; exact absurd (Finset.mem_univ s) hm
  · intro c _ hca
    refine Finset.sum_eq_zero fun s' _ ↦ ?_
    rw [coe_blockRepeatHom_apply, ite_eq_right (Ne.symm hca), zero_mul]
  · intro hm; exact absurd (Finset.mem_univ a) hm

private lemma blockWreathHom_injective (R : Type*) [CommRing R] [Nontrivial R]
    (p k : ℕ) [NeZero p] (hk : 1 ≤ k) {H : Type} [Group H] (ι : H →* GL (Fin k) R)
    (hι : Function.Injective ι) : Function.Injective (blockWreathHom R p k ι) := by
  intro x y hxy
  have hentry (a b : Fin p) (r s : Fin k) :
      (if x.right⁻¹ • a = b then (ι (x.left a) : Matrix (Fin k) (Fin k) R) r s else 0) =
      (if y.right⁻¹ • a = b then (ι (y.left a) : Matrix (Fin k) (Fin k) R) r s else 0) := by
    rw [← coe_blockWreathHom_apply, ← coe_blockWreathHom_apply, hxy]
  have hright : x.right = y.right := by
    have hinv_eq : x.right⁻¹ • (⟨0, NeZero.pos p⟩ : Fin p) =
        y.right⁻¹ • (⟨0, NeZero.pos p⟩ : Fin p) := by
      by_contra hne
      let r0 : Fin k := ⟨0, hk⟩
      have hrow : ∀ s : Fin k,
          (ι (x.left ⟨0, NeZero.pos p⟩) : Matrix (Fin k) (Fin k) R) r0 s = 0 := fun s ↦ by
        have h := hentry ⟨0, NeZero.pos p⟩ (x.right⁻¹ • ⟨0, NeZero.pos p⟩) r0 s
        simp only [↓reduceIte, ite_eq_right (Ne.symm hne)] at h
        exact h
      have h1 := congrFun (congrFun (ι (x.left ⟨0, NeZero.pos p⟩)).val_inv r0) r0
      simp only [Matrix.mul_apply, Matrix.one_apply_eq] at h1
      have h0 : ∑ s : Fin k,
          (ι (x.left ⟨0, NeZero.pos p⟩) : Matrix (Fin k) (Fin k) R) r0 s *
            (ι (x.left ⟨0, NeZero.pos p⟩)).inv s r0 = 0 :=
        Finset.sum_eq_zero fun s _ ↦ by rw [hrow s, zero_mul]
      rw [h0] at h1
      exact zero_ne_one h1
    have hv := congrArg Fin.val hinv_eq
    simp only [cyc_smul_val, zero_add] at hv
    have hmod : (Multiplicative.toAdd x.right⁻¹).val = (Multiplicative.toAdd y.right⁻¹).val := by
      rwa [Nat.mod_eq_of_lt (ZMod.val_lt _), Nat.mod_eq_of_lt (ZMod.val_lt _)] at hv
    exact inv_injective (Multiplicative.toAdd.injective (ZMod.val_injective p hmod))
  apply SemidirectProduct.ext _ hright
  funext a
  apply hι; apply Units.ext; ext r s
  have h := hentry a (x.right⁻¹ • a) r s
  simp only [hright, ↓reduceIte] at h
  exact h

private lemma zpow_eq_of_modEq_orderOf {G : Type*} [Group G] {g : G} {m n k : ℕ}
    (hord : orderOf g = k) (hmod : m ≡ n [MOD k]) : g ^ m = g ^ n := by
  have hz : (m : ℤ) ≡ (n : ℤ) [ZMOD orderOf g] := by
    rw [hord]; exact Int.natCast_modEq_iff.2 hmod
  simpa using (zpow_eq_zpow_iff_modEq (x := g)).2 hz

private lemma exists_block_vandermonde_conj {Fq : Type} [Field Fq] [Fintype Fq]
    {ℓ : ℕ} (hℓ : ℓ.Prime) [NeZero ℓ] (hdvd : ℓ ∣ Fintype.card Fq - 1) (k : ℕ)
    {H : Type} [Group H] (ι : H →* GL (Fin k) Fq) :
    ∃ (g : GL (Fin (ℓ * k)) Fq) (δ : (Cyc ℓ × H) →* (Fin ℓ → GL (Fin k) Fq)),
      (MulAut.conj g).toMonoidHom.comp ((blockWreathHom Fq ℓ k ι).comp (wreathDiagIncl H ℓ)) =
        (blockRepeatHom Fq ℓ k).comp δ := by
  classical
  have hcardU : Nat.card Fqˣ = Fintype.card Fq - 1 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_units]
  have hℓFq : (ℓ : Fq) ≠ 0 := by
    intro h0
    have hr : ringChar Fq = ℓ := by
      have hdv : ringChar Fq ∣ ℓ := (ringChar.spec Fq ℓ).1 (by simpa using h0)
      have hp : (ringChar Fq).Prime :=
        (CharP.char_is_prime_or_zero Fq (ringChar Fq)).resolve_right fun hz ↦ by
          rw [hz] at hdv; exact absurd (Nat.eq_zero_of_zero_dvd hdv) hℓ.ne_zero
      exact (Nat.prime_dvd_prime_iff_eq hp hℓ).1 hdv
    have _ : CharP Fq ℓ := by rw [← hr]; exact ringChar.charP Fq
    obtain ⟨e, _, he⟩ := FiniteField.card Fq ℓ
    have hdivq : ℓ ∣ Fintype.card Fq := by rw [he]; exact dvd_pow_self ℓ e.pos.ne'
    have hq : 2 ≤ Fintype.card Fq := Fintype.one_lt_card
    have h1 : ℓ ∣ 1 := by
      have : Fintype.card Fq - (Fintype.card Fq - 1) = 1 := by omega
      rw [← this]; exact Nat.dvd_sub hdivq hdvd
    exact hℓ.not_dvd_one h1
  obtain ⟨u, hu⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := Fqˣ)
  let ζ : Fqˣ := u ^ ((Fintype.card Fq - 1) / ℓ)
  have hζ_ord : orderOf ζ = ℓ := by
    have hqpos : 0 < (Fintype.card Fq - 1) / ℓ :=
      Nat.div_pos (Nat.le_of_dvd (by have := Fintype.one_lt_card (α := Fq); omega) hdvd) hℓ.pos
    rw [orderOf_pow' u hqpos.ne', hu, hcardU, Nat.gcd_eq_right (Nat.div_dvd_of_dvd hdvd)]
    exact Nat.div_div_self hdvd (by have := Fintype.one_lt_card (α := Fq); omega)
  have hζ_pow : (ζ : Fq) ^ ℓ = 1 := by
    have h : ζ ^ ℓ = 1 := by rw [← hζ_ord, pow_orderOf_eq_one]
    simpa only [Units.val_pow_eq_pow_val, Units.val_one] using congrArg Units.val h
  have hζ_inv_pow : ((ζ⁻¹ : Fqˣ) : Fq) ^ ℓ = 1 := by
    have h : (ζ⁻¹) ^ ℓ = 1 := by rw [inv_pow, ← hζ_ord, pow_orderOf_eq_one, inv_one]
    simpa only [Units.val_pow_eq_pow_val, Units.val_one] using congrArg Units.val h
  have hgeom : ∀ (a c : Fin ℓ),
      ∑ b : Fin ℓ, ((ζ : Fq) ^ (a.val * b.val)) * (((ζ⁻¹ : Fqˣ) : Fq) ^ (b.val * c.val)) =
        if a = c then (ℓ : Fq) else 0 := fun a c ↦ by
    let w : Fqˣ := ζ ^ a.val * (ζ⁻¹) ^ c.val
    have hterm : ∀ b : Fin ℓ,
        ((ζ : Fq) ^ (a.val * b.val)) * (((ζ⁻¹ : Fqˣ) : Fq) ^ (b.val * c.val)) =
          (w : Fq) ^ b.val := fun b ↦ by
      simp only [w, Units.val_mul, Units.val_pow_eq_pow_val, mul_pow, ← pow_mul]
      congr 2; ring
    simp_rw [hterm]
    by_cases hac : a = c
    · subst hac
      have hw1 : (w : Fq) = 1 := by
        have : w = 1 := by simp [w]
        rw [this, Units.val_one]
      simp [hw1]
    · rw [ite_eq_right hac]
      have hw_ne1 : (w : Fq) ≠ 1 := by
        intro hw1
        have hw1' : w = 1 := Units.ext hw1
        have hpow_eq : ζ ^ a.val = ζ ^ c.val := by
          have := congrArg (· * ζ ^ c.val) hw1'
          simpa [w, mul_assoc, ← mul_pow] using this
        have hmod : (a.val : ℤ) ≡ (c.val : ℤ) [ZMOD orderOf ζ] :=
          (zpow_eq_zpow_iff_modEq (x := ζ)).1 (by simpa using hpow_eq)
        rw [hζ_ord] at hmod
        have hnat : a.val ≡ c.val [MOD ℓ] := Int.natCast_modEq_iff.1 hmod
        rw [Nat.ModEq, Nat.mod_eq_of_lt a.isLt, Nat.mod_eq_of_lt c.isLt] at hnat
        exact hac (Fin.ext hnat)
      have hw_pow : (w : Fq) ^ ℓ = 1 := by
        simp only [w, Units.val_mul, Units.val_pow_eq_pow_val, mul_pow, ← pow_mul]
        rw [mul_comm a.val ℓ, pow_mul, hζ_pow, one_pow, one_mul,
          mul_comm c.val ℓ, pow_mul, hζ_inv_pow, one_pow]
      have hmul : ((w : Fq) - 1) * ∑ b : Fin ℓ, (w : Fq) ^ b.val = 0 := by
        rw [Fin.sum_univ_eq_sum_range (fun n ↦ (w : Fq) ^ n) ℓ, mul_comm, geom_sum_mul,
          hw_pow, sub_self]
      exact (mul_eq_zero.1 hmul).resolve_left (sub_ne_zero.2 hw_ne1)
  have hgeom' : ∀ (a c : Fin ℓ),
      ∑ b : Fin ℓ, (((ζ⁻¹ : Fqˣ) : Fq) ^ (a.val * b.val)) * ((ζ : Fq) ^ (b.val * c.val)) =
        if a = c then (ℓ : Fq) else 0 := fun a c ↦ by
    have h := hgeom c a
    have heq : ∑ b : Fin ℓ,
          (((ζ⁻¹ : Fqˣ) : Fq) ^ (a.val * b.val)) * ((ζ : Fq) ^ (b.val * c.val)) =
        ∑ b : Fin ℓ,
          ((ζ : Fq) ^ (c.val * b.val)) * (((ζ⁻¹ : Fqˣ) : Fq) ^ (b.val * a.val)) :=
      Finset.sum_congr rfl fun b _ ↦ by
        rw [mul_comm (((ζ⁻¹ : Fqˣ) : Fq) ^ _), mul_comm b.val c.val, mul_comm a.val b.val]
    rw [heq, h]
    by_cases hac : a = c
    · subst hac; simp
    · simp [hac, Ne.symm hac]
  let gV : GL (Fin (ℓ * k)) Fq :=
    { val := Matrix.of fun i j ↦
        let pi := finProdFinEquiv.symm i
        let pj := finProdFinEquiv.symm j
        if pi.2 = pj.2 then (ζ : Fq) ^ (pi.1.val * pj.1.val) else 0
      inv := Matrix.of fun i j ↦
        let pi := finProdFinEquiv.symm i
        let pj := finProdFinEquiv.symm j
        if pi.2 = pj.2 then (ℓ : Fq)⁻¹ * ((ζ⁻¹ : Fqˣ) : Fq) ^ (pi.1.val * pj.1.val) else 0
      val_inv := by
        ext i j
        obtain ⟨⟨a, r⟩, rfl⟩ := finProdFinEquiv.surjective i
        obtain ⟨⟨c, s⟩, rfl⟩ := finProdFinEquiv.surjective j
        simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply,
          finProdFinEquiv.symm_apply_apply, Equiv.apply_eq_iff_eq, Prod.mk.injEq]
        rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
        simp only [finProdFinEquiv.symm_apply_apply]
        have hinner : ∀ b : Fin ℓ,
            ∑ t : Fin k,
              (if r = t then (ζ : Fq) ^ (a.val * b.val) else 0) *
              (if t = s then (ℓ : Fq)⁻¹ * ((ζ⁻¹ : Fqˣ) : Fq) ^ (b.val * c.val) else 0) =
            if r = s then
              (ℓ : Fq)⁻¹ * (((ζ : Fq) ^ (a.val * b.val)) *
                (((ζ⁻¹ : Fqˣ) : Fq) ^ (b.val * c.val))) else 0 := fun b ↦ by
          rw [Finset.sum_eq_single r]
          · simp only [↓reduceIte]
            by_cases hrs : r = s
            · subst hrs; simp only [↓reduceIte]; ring
            · simp [hrs]
          · intro t _ htr; simp [Ne.symm htr]
          · intro hm; exact absurd (Finset.mem_univ r) hm
        simp_rw [hinner]
        by_cases hrs : r = s
        · subst hrs
          simp only [↓reduceIte, and_true, ← Finset.mul_sum, hgeom a c]
          by_cases hac : a = c
          · subst hac; simp [inv_mul_cancel₀ hℓFq]
          · simp [hac]
        · simp [hrs]
      inv_val := by
        ext i j
        obtain ⟨⟨a, r⟩, rfl⟩ := finProdFinEquiv.surjective i
        obtain ⟨⟨c, s⟩, rfl⟩ := finProdFinEquiv.surjective j
        simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply,
          finProdFinEquiv.symm_apply_apply, Equiv.apply_eq_iff_eq, Prod.mk.injEq]
        rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
        simp only [finProdFinEquiv.symm_apply_apply]
        have hinner : ∀ b : Fin ℓ,
            ∑ t : Fin k,
              (if r = t then (ℓ : Fq)⁻¹ * ((ζ⁻¹ : Fqˣ) : Fq) ^ (a.val * b.val) else 0) *
              (if t = s then (ζ : Fq) ^ (b.val * c.val) else 0) =
            if r = s then
              (ℓ : Fq)⁻¹ * ((((ζ⁻¹ : Fqˣ) : Fq) ^ (a.val * b.val)) *
                ((ζ : Fq) ^ (b.val * c.val))) else 0 := fun b ↦ by
          rw [Finset.sum_eq_single r]
          · simp only [↓reduceIte]
            by_cases hrs : r = s
            · subst hrs; simp only [↓reduceIte]; ring
            · simp [hrs]
          · intro t _ htr; simp [Ne.symm htr]
          · intro hm; exact absurd (Finset.mem_univ r) hm
        simp_rw [hinner]
        by_cases hrs : r = s
        · subst hrs
          simp only [↓reduceIte, and_true, ← Finset.mul_sum, hgeom' a c]
          by_cases hac : a = c
          · subst hac; simp [inv_mul_cancel₀ hℓFq]
          · simp [hac]
        · simp [hrs] }
  have hgV_apply : ∀ (p q : Fin ℓ) (u v : Fin k),
      (gV : Matrix (Fin (ℓ * k)) (Fin (ℓ * k)) Fq)
          (finProdFinEquiv (p, u)) (finProdFinEquiv (q, v)) =
        if u = v then (ζ : Fq) ^ (p.val * q.val) else 0 := fun p q u v ↦ by
    simp only [gV, Matrix.of_apply, finProdFinEquiv.symm_apply_apply]
  let scMat (u : Fqˣ) : GL (Fin k) Fq := diagonalTorusHom Fq k (fun _ ↦ u)
  let δ : (Cyc ℓ × H) →* (Fin ℓ → GL (Fin k) Fq) :=
    { toFun := fun ch a ↦ scMat (ζ ^ (a.val * (Multiplicative.toAdd ch.1).val)) * ι ch.2
      map_one' := by
        funext a
        change scMat (ζ ^ (a.val * (0 : ZMod ℓ).val)) * ι 1 = 1
        rw [ZMod.val_zero, mul_zero, pow_zero, map_one, mul_one]
        change diagonalTorusHom Fq k 1 = 1
        exact map_one _
      map_mul' := fun ⟨c₁, h₁⟩ ⟨c₂, h₂⟩ ↦ by
        funext a
        have hpow_add : ζ ^ (a.val * (Multiplicative.toAdd (c₁ * c₂)).val) =
            ζ ^ (a.val * (Multiplicative.toAdd c₁).val) *
              ζ ^ (a.val * (Multiplicative.toAdd c₂).val) := by
          rw [← pow_add, ← mul_add, toAdd_mul, ZMod.val_add]
          exact zpow_eq_of_modEq_orderOf hζ_ord
            (Nat.ModEq.mul_left _ (Nat.mod_modEq _ ℓ))
        have hcomm : ∀ (u : Fqˣ) (M : GL (Fin k) Fq), M * scMat u = scMat u * M := fun u M ↦ by
          apply Units.ext; ext r s
          simp only [Units.val_mul, scMat, coe_diagonalTorusHom, Matrix.mul_diagonal,
            Matrix.diagonal_mul, mul_comm]
        have hsc_mul : ∀ u₁ u₂ : Fqˣ, scMat (u₁ * u₂) = scMat u₁ * scMat u₂ := fun u₁ u₂ ↦ by
          simp only [scMat, ← map_mul]; rfl
        change scMat (ζ ^ (a.val * (Multiplicative.toAdd (c₁ * c₂)).val)) * ι (h₁ * h₂) =
          (scMat (ζ ^ (a.val * (Multiplicative.toAdd c₁).val)) * ι h₁) *
            (scMat (ζ ^ (a.val * (Multiplicative.toAdd c₂).val)) * ι h₂)
        rw [hpow_add, map_mul, hsc_mul]
        calc scMat (ζ ^ (a.val * (Multiplicative.toAdd c₁).val)) *
              scMat (ζ ^ (a.val * (Multiplicative.toAdd c₂).val)) * (ι h₁ * ι h₂)
            = scMat (ζ ^ (a.val * (Multiplicative.toAdd c₁).val)) *
                (scMat (ζ ^ (a.val * (Multiplicative.toAdd c₂).val)) * ι h₁) * ι h₂ := by
              simp only [mul_assoc]
          _ = scMat (ζ ^ (a.val * (Multiplicative.toAdd c₁).val)) *
                (ι h₁ * scMat (ζ ^ (a.val * (Multiplicative.toAdd c₂).val))) * ι h₂ := by
              rw [hcomm]
          _ = (scMat (ζ ^ (a.val * (Multiplicative.toAdd c₁).val)) * ι h₁) *
                (scMat (ζ ^ (a.val * (Multiplicative.toAdd c₂).val)) * ι h₂) := by
              simp only [mul_assoc] }
  refine ⟨gV, δ, MonoidHom.ext fun ⟨c, h⟩ ↦ ?_⟩
  change gV * blockWreathHom Fq ℓ k ι (wreathDiagIncl H ℓ (c, h)) * gV⁻¹ =
    blockRepeatHom Fq ℓ k (δ (c, h))
  refine mul_inv_eq_iff_eq_mul.2 (Units.ext <| Matrix.ext fun i j ↦ ?_)
  obtain ⟨⟨a, r⟩, rfl⟩ := finProdFinEquiv.surjective i
  obtain ⟨⟨b, s⟩, rfl⟩ := finProdFinEquiv.surjective j
  have hLHS : ((gV * blockWreathHom Fq ℓ k ι (wreathDiagIncl H ℓ (c, h)) : GL (Fin (ℓ * k)) Fq) :
        Matrix _ _ Fq) (finProdFinEquiv (a, r)) (finProdFinEquiv (b, s)) =
      (ζ : Fq) ^ (a.val * (c • b).val) * (ι h : Matrix (Fin k) (Fin k) Fq) r s := by
    simp only [Units.val_mul, Matrix.mul_apply]
    rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single (c • b)]
    · rw [Finset.sum_eq_single r]
      · rw [hgV_apply, coe_blockWreathHom_apply]
        simp [inv_smul_smul, wreathDiagIncl_apply]
      · intro r' _ hr'
        rw [hgV_apply, ite_eq_right (Ne.symm hr'), zero_mul]
      · intro hm; exact absurd (Finset.mem_univ r) hm
    · intro p' _ hp'
      refine Finset.sum_eq_zero fun r' _ ↦ ?_
      rw [coe_blockWreathHom_apply]
      have hne : (wreathDiagIncl H ℓ (c, h)).right⁻¹ • p' ≠ b := fun h' ↦
        hp' (by change c⁻¹ • p' = b at h'; rw [← h', smul_inv_smul])
      rw [ite_eq_right hne, mul_zero]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  have hRHS : ((blockRepeatHom Fq ℓ k (δ (c, h)) * gV : GL (Fin (ℓ * k)) Fq) : Matrix _ _ Fq)
        (finProdFinEquiv (a, r)) (finProdFinEquiv (b, s)) =
      ((ζ : Fq) ^ (a.val * (Multiplicative.toAdd c).val) *
        (ι h : Matrix (Fin k) (Fin k) Fq) r s) * (ζ : Fq) ^ (a.val * b.val) := by
    simp only [Units.val_mul, Matrix.mul_apply]
    rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single a]
    · rw [Finset.sum_eq_single s]
      · rw [coe_blockRepeatHom_apply, hgV_apply]
        simp only [↓reduceIte, δ, MonoidHom.coe_mk, OneHom.coe_mk, Units.val_mul, scMat,
          coe_diagonalTorusHom, Matrix.diagonal_mul, Units.val_pow_eq_pow_val]
      · intro s' _ hs'
        rw [hgV_apply, ite_eq_right hs', mul_zero]
      · intro hm; exact absurd (Finset.mem_univ s) hm
    · intro p' _ hp'
      refine Finset.sum_eq_zero fun s' _ ↦ ?_
      rw [coe_blockRepeatHom_apply, ite_eq_right (Ne.symm hp'), zero_mul]
    · intro hm; exact absurd (Finset.mem_univ a) hm
  rw [hLHS, hRHS]
  have hpow_cb : (ζ : Fq) ^ (a.val * (c • b).val) =
      (ζ : Fq) ^ (a.val * (Multiplicative.toAdd c).val) * (ζ : Fq) ^ (a.val * b.val) := by
    rw [← pow_add, ← mul_add, cyc_smul_val]
    have hmod : a.val * ((b.val + (Multiplicative.toAdd c).val) % ℓ) ≡
        a.val * ((Multiplicative.toAdd c).val + b.val) [MOD ℓ] := by
      rw [add_comm (Multiplicative.toAdd c).val b.val]
      exact Nat.ModEq.mul_left _ (Nat.mod_modEq _ ℓ)
    have h := zpow_eq_of_modEq_orderOf hζ_ord hmod
    simpa only [Units.val_pow_eq_pow_val] using congrArg Units.val h
  rw [hpow_cb]; ring

/-- **Block-Wreath Detection Step**: whenever prime `ℓ ∣ |Fq| - 1`, `1 ≤ k`, and
`v_ℓ(|GL_{ℓ k}(Fq)|) = ℓ · v_ℓ(|GL_k(Fq)|) + 1`, the block-diagonal restriction
`blockRepeatHom Fq ℓ k : (Fin ℓ → GL_k(Fq)) →* GL_{ℓ k}(Fq)` is injective on
`H^d(GL_{ℓ k}(Fq); ZMod ℓ)` for every degree `d` (`\label{thm:sct-tsd-block-repeat}`). -/
theorem map_blockRepeatHom_injective {Fq : Type} [Field Fq] [Fintype Fq]
    {ℓ : ℕ} (hℓ : ℓ.Prime) (hdvd : ℓ ∣ Fintype.card Fq - 1) {k : ℕ} (hk : 1 ≤ k)
    (hval : (Nat.card (GL (Fin (ℓ * k)) Fq)).factorization ℓ =
      ℓ * (Nat.card (GL (Fin k) Fq)).factorization ℓ + 1) (d : ℕ) :
    Function.Injective
      (groupCohomology.map
        (A := Rep.trivial (ZMod ℓ) (GL (Fin (ℓ * k)) Fq) (ZMod ℓ))
        (B := Rep.trivial (ZMod ℓ) (Fin ℓ → GL (Fin k) Fq) (ZMod ℓ))
        (blockRepeatHom Fq ℓ k) (𝟙 _) d) := by
  classical
  have _ : Fact ℓ.Prime := ⟨hℓ⟩
  have _ : NeZero ℓ := ⟨hℓ.ne_zero⟩
  obtain ⟨Pk⟩ : Nonempty (Sylow ℓ (GL (Fin k) Fq)) := inferInstance
  let H := (Pk : Subgroup (GL (Fin k) Fq))
  let ιH : H →* GL (Fin k) Fq := (Pk : Subgroup (GL (Fin k) Fq)).subtype
  let ιW : WreathCyc H ℓ →* GL (Fin (ℓ * k)) Fq := blockWreathHom Fq ℓ k ιH
  have hPk_card : Nat.card H = ℓ ^ (Nat.card (GL (Fin k) Fq)).factorization ℓ :=
    Pk.card_eq_multiplicity
  have hW_card :
      Nat.card (WreathCyc H ℓ) = ℓ ^ (Nat.card (GL (Fin (ℓ * k)) Fq)).factorization ℓ := by
    have hcard : Nat.card (WreathCyc H ℓ) = Nat.card (Fin ℓ → H) * Nat.card (Cyc ℓ) := by
      rw [← Nat.card_prod]
      exact Nat.card_congr
        { toFun := fun x ↦ (x.left, x.right)
          invFun := fun p ↦ SemidirectProduct.mk p.1 p.2
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
    rw [hcard, Nat.card_fun, Nat.card_eq_fintype_card (α := Fin ℓ), Fintype.card_fin,
      hPk_card, natCard_cyc, ← pow_mul, hval, pow_succ, mul_comm ℓ _]
  have hW_inj : Function.Injective
      (groupCohomology.map
        (A := Rep.trivial (ZMod ℓ) (GL (Fin (ℓ * k)) Fq) (ZMod ℓ))
        (B := Rep.trivial (ZMod ℓ) (WreathCyc H ℓ) (ZMod ℓ))
        ιW (𝟙 _) d) :=
    map_id_injective_of_sylow_embed ιW
      (blockWreathHom_injective Fq ℓ k hk ιH Subtype.val_injective) hW_card d
  obtain ⟨gV, δ, hconj⟩ := exists_block_vandermonde_conj hℓ hdvd k ιH
  have hbase_hom : ιW.comp (wreathBaseIncl H ℓ) =
      (blockRepeatHom Fq ℓ k).comp (piMapMonoidHom fun _ : Fin ℓ ↦ ιH) := by
    apply MonoidHom.ext; intro f
    change blockRepeatHom Fq ℓ k (fun i ↦ ιH (f i)) * blockCycPermHom Fq ℓ k 1 = _
    rw [map_one, mul_one]; rfl
  intro x y hxy
  apply sub_eq_zero.1
  set z := x - y
  have hz_rep : groupCohomology.map
      (A := Rep.trivial (ZMod ℓ) (GL (Fin (ℓ * k)) Fq) (ZMod ℓ))
      (B := Rep.trivial (ZMod ℓ) (Fin ℓ → GL (Fin k) Fq) (ZMod ℓ))
      (blockRepeatHom Fq ℓ k) (𝟙 _) d z = 0 := by
    rw [map_sub, hxy, sub_self]
  apply hW_inj
  rw [map_zero]
  set zW := groupCohomology.map
    (A := Rep.trivial (ZMod ℓ) (GL (Fin (ℓ * k)) Fq) (ZMod ℓ))
    (B := Rep.trivial (ZMod ℓ) (WreathCyc H ℓ) (ZMod ℓ))
    ιW (𝟙 _) d z
  have hbase0 : groupCohomology.map (wreathBaseIncl H ℓ)
      (resTrivialSelf (ZMod ℓ) (wreathBaseIncl H ℓ)) d zW = 0 := by
    have hres : resTrivialSelf (ZMod ℓ) (wreathBaseIncl H ℓ) = 𝟙 _ :=
      Rep.hom_ext <| Representation.IntertwiningMap.ext <| LinearMap.ext fun _ ↦ rfl
    rw [hres]
    have hcomp1 := groupCohomology.map_comp ιW (wreathBaseIncl H ℓ)
      (A := Rep.trivial (ZMod ℓ) (GL (Fin (ℓ * k)) Fq) (ZMod ℓ))
      (B := Rep.trivial (ZMod ℓ) (WreathCyc H ℓ) (ZMod ℓ))
      (C := Rep.trivial (ZMod ℓ) (Fin ℓ → H) (ZMod ℓ)) (𝟙 _) (𝟙 _) d
    have hcomp2 := groupCohomology.map_comp (blockRepeatHom Fq ℓ k)
      (piMapMonoidHom fun _ : Fin ℓ ↦ ιH)
      (A := Rep.trivial (ZMod ℓ) (GL (Fin (ℓ * k)) Fq) (ZMod ℓ))
      (B := Rep.trivial (ZMod ℓ) (Fin ℓ → GL (Fin k) Fq) (ZMod ℓ))
      (C := Rep.trivial (ZMod ℓ) (Fin ℓ → H) (ZMod ℓ)) (𝟙 _) (𝟙 _) d
    have h1 := ConcreteCategory.congr_hom hcomp1 z
    have h2 := ConcreteCategory.congr_hom hcomp2 z
    have h3 := ConcreteCategory.congr_hom
      (groupCohomology.map_congr
        (A := Rep.trivial (ZMod ℓ) (GL (Fin (ℓ * k)) Fq) (ZMod ℓ))
        (B := Rep.trivial (ZMod ℓ) (Fin ℓ → H) (ZMod ℓ))
        (φ := 𝟙 _) (ψ := 𝟙 _) hbase_hom rfl d) z
    have h1' : groupCohomology.map (A := Rep.trivial (ZMod ℓ) (WreathCyc H ℓ) (ZMod ℓ))
        (B := Rep.trivial (ZMod ℓ) (Fin ℓ → H) (ZMod ℓ)) (wreathBaseIncl H ℓ) (𝟙 _) d zW =
      groupCohomology.map (A := Rep.trivial (ZMod ℓ) (GL (Fin (ℓ * k)) Fq) (ZMod ℓ))
        (B := Rep.trivial (ZMod ℓ) (Fin ℓ → H) (ZMod ℓ)) (ιW.comp (wreathBaseIncl H ℓ)) (𝟙 _) d z :=
      h1.symm.trans (ConcreteCategory.congr_hom (groupCohomology.map_congr rfl rfl d) z)
    have h2' : groupCohomology.map (A := Rep.trivial (ZMod ℓ) (GL (Fin (ℓ * k)) Fq) (ZMod ℓ))
        (B := Rep.trivial (ZMod ℓ) (Fin ℓ → H) (ZMod ℓ))
        ((blockRepeatHom Fq ℓ k).comp (piMapMonoidHom fun _ : Fin ℓ ↦ ιH)) (𝟙 _) d z =
      groupCohomology.map (A := Rep.trivial (ZMod ℓ) (Fin ℓ → GL (Fin k) Fq) (ZMod ℓ))
        (B := Rep.trivial (ZMod ℓ) (Fin ℓ → H) (ZMod ℓ))
        (piMapMonoidHom fun _ : Fin ℓ ↦ ιH) (𝟙 _) d
        (groupCohomology.map (A := Rep.trivial (ZMod ℓ) (GL (Fin (ℓ * k)) Fq) (ZMod ℓ))
          (B := Rep.trivial (ZMod ℓ) (Fin ℓ → GL (Fin k) Fq) (ZMod ℓ))
          (blockRepeatHom Fq ℓ k) (𝟙 _) d z) :=
      (ConcreteCategory.congr_hom (groupCohomology.map_congr rfl rfl d) z).trans h2
    rw [h1', h3, h2', hz_rep, map_zero]
  have hdiag0 : groupCohomology.map (wreathDiagIncl H ℓ)
      (resTrivialSelf (ZMod ℓ) (wreathDiagIncl H ℓ)) d zW = 0 := by
    have hres : resTrivialSelf (ZMod ℓ) (wreathDiagIncl H ℓ) = 𝟙 _ :=
      Rep.hom_ext <| Representation.IntertwiningMap.ext <| LinearMap.ext fun _ ↦ rfl
    rw [hres]
    have hcomp1 := groupCohomology.map_comp ιW (wreathDiagIncl H ℓ)
      (A := Rep.trivial (ZMod ℓ) (GL (Fin (ℓ * k)) Fq) (ZMod ℓ))
      (B := Rep.trivial (ZMod ℓ) (WreathCyc H ℓ) (ZMod ℓ))
      (C := Rep.trivial (ZMod ℓ) (Cyc ℓ × H) (ZMod ℓ)) (𝟙 _) (𝟙 _) d
    have hcomp2 := groupCohomology.map_comp (MulAut.conj gV).toMonoidHom
      (ιW.comp (wreathDiagIncl H ℓ))
      (A := Rep.trivial (ZMod ℓ) (GL (Fin (ℓ * k)) Fq) (ZMod ℓ))
      (B := Rep.trivial (ZMod ℓ) (GL (Fin (ℓ * k)) Fq) (ZMod ℓ))
      (C := Rep.trivial (ZMod ℓ) (Cyc ℓ × H) (ZMod ℓ)) (𝟙 _) (𝟙 _) d
    have hcomp3 := groupCohomology.map_comp (blockRepeatHom Fq ℓ k) δ
      (A := Rep.trivial (ZMod ℓ) (GL (Fin (ℓ * k)) Fq) (ZMod ℓ))
      (B := Rep.trivial (ZMod ℓ) (Fin ℓ → GL (Fin k) Fq) (ZMod ℓ))
      (C := Rep.trivial (ZMod ℓ) (Cyc ℓ × H) (ZMod ℓ)) (𝟙 _) (𝟙 _) d
    have hconj_id : groupCohomology.map (A := Rep.trivial (ZMod ℓ) (GL (Fin (ℓ * k)) Fq) (ZMod ℓ))
        (B := Rep.trivial (ZMod ℓ) (GL (Fin (ℓ * k)) Fq) (ZMod ℓ))
        (MulAut.conj gV).toMonoidHom (𝟙 _) d = 𝟙 _ :=
      (groupCohomology.map_congr rfl rfl d).trans
        (groupCohomology_map_conj_eq_id (k := ZMod ℓ) gV d)
    have h1 := ConcreteCategory.congr_hom hcomp1 z
    have h2 := ConcreteCategory.congr_hom hcomp2 z
    have h3 := ConcreteCategory.congr_hom hcomp3 z
    have hcg := ConcreteCategory.congr_hom
      (groupCohomology.map_congr
        (A := Rep.trivial (ZMod ℓ) (GL (Fin (ℓ * k)) Fq) (ZMod ℓ))
        (B := Rep.trivial (ZMod ℓ) (Cyc ℓ × H) (ZMod ℓ))
        (φ := 𝟙 _) (ψ := 𝟙 _) hconj rfl d) z
    have h1' : groupCohomology.map (A := Rep.trivial (ZMod ℓ) (WreathCyc H ℓ) (ZMod ℓ))
        (B := Rep.trivial (ZMod ℓ) (Cyc ℓ × H) (ZMod ℓ)) (wreathDiagIncl H ℓ) (𝟙 _) d zW =
      groupCohomology.map (A := Rep.trivial (ZMod ℓ) (GL (Fin (ℓ * k)) Fq) (ZMod ℓ))
        (B := Rep.trivial (ZMod ℓ) (Cyc ℓ × H) (ZMod ℓ))
        (ιW.comp (wreathDiagIncl H ℓ)) (𝟙 _) d z :=
      h1.symm.trans (ConcreteCategory.congr_hom (groupCohomology.map_congr rfl rfl d) z)
    have h2' : groupCohomology.map (A := Rep.trivial (ZMod ℓ) (GL (Fin (ℓ * k)) Fq) (ZMod ℓ))
        (B := Rep.trivial (ZMod ℓ) (Cyc ℓ × H) (ZMod ℓ))
        (ιW.comp (wreathDiagIncl H ℓ)) (𝟙 _) d z =
      groupCohomology.map (A := Rep.trivial (ZMod ℓ) (GL (Fin (ℓ * k)) Fq) (ZMod ℓ))
        (B := Rep.trivial (ZMod ℓ) (Cyc ℓ × H) (ZMod ℓ))
        ((MulAut.conj gV).toMonoidHom.comp (ιW.comp (wreathDiagIncl H ℓ))) (𝟙 _) d z := by
      have hm := (ConcreteCategory.congr_hom (groupCohomology.map_congr rfl rfl d) z).trans h2
      rw [hconj_id] at hm
      exact hm.symm
    have h3' : groupCohomology.map (A := Rep.trivial (ZMod ℓ) (GL (Fin (ℓ * k)) Fq) (ZMod ℓ))
        (B := Rep.trivial (ZMod ℓ) (Cyc ℓ × H) (ZMod ℓ))
        ((blockRepeatHom Fq ℓ k).comp δ) (𝟙 _) d z =
      groupCohomology.map (A := Rep.trivial (ZMod ℓ) (Fin ℓ → GL (Fin k) Fq) (ZMod ℓ))
        (B := Rep.trivial (ZMod ℓ) (Cyc ℓ × H) (ZMod ℓ)) δ (𝟙 _) d
        (groupCohomology.map (A := Rep.trivial (ZMod ℓ) (GL (Fin (ℓ * k)) Fq) (ZMod ℓ))
          (B := Rep.trivial (ZMod ℓ) (Fin ℓ → GL (Fin k) Fq) (ZMod ℓ))
          (blockRepeatHom Fq ℓ k) (𝟙 _) d z) :=
      (ConcreteCategory.congr_hom (groupCohomology.map_congr rfl rfl d) z).trans h3
    rw [h1', h2', hcg, h3', hz_rep, map_zero]
  exact wreath_cohom_detect H hℓ d zW hbase0 hdiag0

end BlockWreathVandermonde

/-! ### 2. Main Detection Theorems for `GL_N(𝔽_q)` (All `N, d` and All Primes `ℓ ∣ q - 1`) -/

section MainDetectionTheorems

private lemma map_blockDirectSumHom_injective_of_val_add {Fq : Type} [Field Fq] [Finite Fq]
    {ℓ : ℕ} [Fact ℓ.Prime] {a b : ℕ}
    (hval : (Nat.card (GL (Fin (a + b)) Fq)).factorization ℓ =
      (Nat.card (GL (Fin a) Fq)).factorization ℓ + (Nat.card (GL (Fin b) Fq)).factorization ℓ)
    (d : ℕ) :
    Function.Injective
      (groupCohomology.map
        (A := Rep.trivial (ZMod ℓ) (GL (Fin (a + b)) Fq) (ZMod ℓ))
        (B := Rep.trivial (ZMod ℓ) (GL (Fin a) Fq × GL (Fin b) Fq) (ZMod ℓ))
        (blockDirectSumHom Fq a b) (𝟙 _) d) := by
  classical
  have hℓ : ℓ.Prime := Fact.out
  let ι := blockDirectSumHom Fq a b
  have hinj : Function.Injective ι := blockDirectSumHom_injective Fq a b
  let R : Subgroup (GL (Fin (a + b)) Fq) := ι.range
  have hcardR : Nat.card R = Nat.card (GL (Fin a) Fq) * Nat.card (GL (Fin b) Fq) := by
    rw [← Nat.card_prod]
    exact (Nat.card_congr (Equiv.ofBijective ι.rangeRestrict
      ⟨fun _ _ h ↦ hinj (congrArg Subtype.val h),
       fun ⟨_, x, hx⟩ ↦ ⟨x, Subtype.ext hx⟩⟩)).symm
  have hmul := Subgroup.card_mul_index R
  have hRne : Nat.card R ≠ 0 := Nat.card_pos.ne'
  have hine : R.index ≠ 0 := Subgroup.index_ne_zero_of_finite
  have hfact := congrArg (fun n ↦ n.factorization ℓ) hmul
  rw [Nat.factorization_mul hRne hine, Finsupp.add_apply, hcardR,
    Nat.factorization_mul Nat.card_pos.ne' Nat.card_pos.ne', Finsupp.add_apply, hval] at hfact
  have hv0 : R.index.factorization ℓ = 0 := by omega
  have hndvd : ¬ ℓ ∣ R.index := fun h ↦ by
    have h1 : 1 ≤ R.index.factorization ℓ :=
      (hℓ.pow_dvd_iff_le_factorization hine).1 (by rwa [pow_one])
    omega
  have hcop : Nat.Coprime R.index ℓ := (hℓ.coprime_iff_not_dvd.2 hndvd).symm
  have hR_inj : Function.Injective
      (groupCohomology.map
        (A := Rep.trivial (ZMod ℓ) (GL (Fin (a + b)) Fq) (ZMod ℓ))
        (B := Rep.trivial (ZMod ℓ) R (ZMod ℓ))
        R.subtype (𝟙 _) d) := by
    intro x y hxy
    apply sub_eq_zero.1
    refine TauCeti.groupCohomology.eq_zero_of_nsmul_eq_zero_of_map_eq_zero R hcop
      (by
        rw [← Nat.cast_smul_eq_nsmul (ZMod ℓ), ZMod.natCast_self, zero_smul] :
        ℓ • (x - y) = 0)
      ?_
    have h0 : groupCohomology.map
        (A := Rep.trivial (ZMod ℓ) (GL (Fin (a + b)) Fq) (ZMod ℓ))
        (B := Rep.trivial (ZMod ℓ) R (ZMod ℓ)) R.subtype (𝟙 _) d (x - y) = 0 := by
      rw [map_sub, hxy, sub_self]
    exact h0
  let eR : (GL (Fin a) Fq × GL (Fin b) Fq) ≃* R :=
    MulEquiv.ofBijective ι.rangeRestrict
      ⟨fun _ _ h ↦ hinj (congrArg Subtype.val h), fun ⟨_, x, hx⟩ ↦ ⟨x, Subtype.ext hx⟩⟩
  have hhom : R.subtype.comp eR.toMonoidHom = ι := MonoidHom.ext fun _ ↦ rfl
  have hcg := groupCohomology.map_congr
    (A := Rep.trivial (ZMod ℓ) (GL (Fin (a + b)) Fq) (ZMod ℓ))
    (B := Rep.trivial (ZMod ℓ) (GL (Fin a) Fq × GL (Fin b) Fq) (ZMod ℓ))
    (φ := 𝟙 _) (ψ := 𝟙 _) hhom rfl d
  rw [← hcg]
  exact map_comp_injective R.subtype eR.toMonoidHom d hR_inj (map_mulEquiv_injective eR d)

private lemma map_of_comp_injective {k G₁ G₂ G₃ : Type} [CommRing k]
    [Group G₁] [Group G₂] [Group G₃] (f : G₂ →* G₃) (g : G₁ →* G₂) (d : ℕ)
    (h : Function.Injective
      (groupCohomology.map (A := Rep.trivial k G₃ k) (B := Rep.trivial k G₁ k)
        (f.comp g) (𝟙 _) d)) :
    Function.Injective
      (groupCohomology.map (A := Rep.trivial k G₃ k) (B := Rep.trivial k G₂ k) f (𝟙 _) d) := by
  have hcomp := groupCohomology.map_comp f g
    (A := Rep.trivial k G₃ k) (B := Rep.trivial k G₂ k) (C := Rep.trivial k G₁ k)
    (𝟙 _) (𝟙 _) d
  have hcg : groupCohomology.map
      (A := Rep.trivial k G₃ k) (B := Rep.trivial k G₁ k) (f.comp g) (𝟙 _) d =
      groupCohomology.map (A := Rep.trivial k G₃ k) (B := Rep.trivial k G₂ k) f (𝟙 _) d ≫
      groupCohomology.map (A := Rep.trivial k G₂ k) (B := Rep.trivial k G₁ k) g (𝟙 _) d := by
    rw [← hcomp]
    exact groupCohomology.map_congr rfl rfl d
  rw [hcg] at h
  exact Function.Injective.of_comp h

/-- **Maximal-Torus Mod-`ℓ` Cohomology Detection for `GL_N(𝔽_q)`**:
for every finite field `Fq`, every prime `ℓ ∣ |Fq| - 1` with `ℓ ≠ 2 ∨ |Fq| ≡ 1 (mod 4)`, every
rank `N`, and every degree `d`, restriction along `diagonalTorusHom Fq N` is injective on
`H^d(GL_N(Fq); ZMod ℓ)` (`\label{thm:sct-tsd-torus}`). -/
theorem map_diagonalTorusHom_injective_of_dvd_sub_one {Fq : Type} [Field Fq] [Fintype Fq]
    {ℓ : ℕ} (hℓ : ℓ.Prime) (hdvd : ℓ ∣ Fintype.card Fq - 1)
    (hcase : ℓ ≠ 2 ∨ Fintype.card Fq % 4 = 1) (N : ℕ) :
    ∀ d : ℕ, Function.Injective
      (groupCohomology.map
        (A := Rep.trivial (ZMod ℓ) (GL (Fin N) Fq) (ZMod ℓ))
        (B := Rep.trivial (ZMod ℓ) (Fin N → Fqˣ) (ZMod ℓ))
        (diagonalTorusHom Fq N) (𝟙 _) d) := by
  classical
  have _ : Fact ℓ.Prime := ⟨hℓ⟩
  have _ : NeZero ℓ := ⟨hℓ.ne_zero⟩
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    intro d
    rcases N with _ | _ | N'
    · let e0 : (Fin 0 → Fqˣ) ≃* GL (Fin 0) Fq :=
        MulEquiv.ofBijective (diagonalTorusHom Fq 0)
          ⟨diagonalTorusHom_injective Fq 0,
           fun g ↦ ⟨Fin.elim0, Units.ext <| Matrix.ext fun i _ ↦ Fin.elim0 i⟩⟩
      exact map_mulEquiv_injective e0 d
    · let e1 : (Fin 1 → Fqˣ) ≃* GL (Fin 1) Fq :=
        MulEquiv.ofBijective (diagonalTorusHom Fq 1)
          ⟨diagonalTorusHom_injective Fq 1, fun g ↦ by
            have h00 : (g : Matrix (Fin 1) (Fin 1) Fq) 0 0 ≠ 0 := by
              intro h0
              have h1 := congrFun (congrFun g.val_inv 0) 0
              simp [Matrix.mul_apply, h0] at h1
            refine ⟨fun _ ↦ Units.mk0 ((g : Matrix (Fin 1) (Fin 1) Fq) 0 0) h00,
              Units.ext <| Matrix.ext fun i j ↦ ?_⟩
            fin_cases i; fin_cases j; simp [coe_diagonalTorusHom]⟩
      exact map_mulEquiv_injective e1 d
    · set M := N' + 2
      by_cases hpow : ∃ t : ℕ, M = ℓ ^ t
      · obtain ⟨t, ht⟩ := hpow
        have htpos : 1 ≤ t := by
          rcases Nat.eq_zero_or_pos t with rfl | hp
          · simp at ht; omega
          · exact hp
        let s := t - 1
        have hts : t = s + 1 := by omega
        have hM_eq : M = ℓ * ℓ ^ s := by rw [ht, hts, pow_succ']
        have hk_lt : ℓ ^ s < M := by
          have : 1 < ℓ := hℓ.one_lt
          have hpos : 0 < ℓ ^ s := pow_pos hℓ.pos s
          rw [hM_eq]; nlinarith
        have hk_pos : 1 ≤ ℓ ^ s := pow_pos hℓ.pos s
        have hval_step :
            (Nat.card (GL (Fin (ℓ * ℓ ^ s)) Fq)).factorization ℓ =
              ℓ * (Nat.card (GL (Fin (ℓ ^ s)) Fq)).factorization ℓ + 1 := by
          have h1 := padicValNat_card_GL_field_of_dvd_sub_one (ℓ := ℓ) Fq hdvd hcase (ℓ * ℓ ^ s)
          have h2 := padicValNat_card_GL_field_of_dvd_sub_one (ℓ := ℓ) Fq hdvd hcase (ℓ ^ s)
          simp only [padicValNat_eq_fact'] at h1 h2
          rw [h1, h2, ← pow_succ', fact_pow_succ hℓ s]
          ring
        have hrep_inj := map_blockRepeatHom_injective hℓ hdvd hk_pos hval_step d
        have hpi_inj := groupCohomology_map_piMap_injective (k := ZMod ℓ)
          (diagonalTorusHom Fq (ℓ ^ s)) (ih (ℓ ^ s) hk_lt) ℓ d
        let eGL : GL (Fin (ℓ * ℓ ^ s)) Fq ≃* GL (Fin M) Fq :=
          (finCongr hM_eq.symm).reindexGL Fq
        let eT : (Fin ℓ → (Fin (ℓ ^ s) → Fqˣ)) ≃* (Fin M → Fqˣ) :=
          { toFun := fun u i ↦
              let p := finProdFinEquiv.symm (finCongr hM_eq i)
              u p.1 p.2
            invFun := fun v a r ↦ v (finCongr hM_eq.symm (finProdFinEquiv (a, r)))
            left_inv := fun u ↦ funext fun a ↦ funext fun r ↦ by
              simp only [finCongr_apply, Fin.cast_cast, Fin.cast_eq_self,
                finProdFinEquiv.symm_apply_apply]
            right_inv := fun v ↦ funext fun i ↦ by
              simp only [finProdFinEquiv.apply_symm_apply, finCongr_apply, Fin.cast_cast,
                Fin.cast_eq_self]
            map_mul' := fun _ _ ↦ rfl }
        have hsq : eGL.toMonoidHom.comp ((blockRepeatHom Fq ℓ (ℓ ^ s)).comp
              (piMapMonoidHom fun _ : Fin ℓ ↦ diagonalTorusHom Fq (ℓ ^ s))) =
            (diagonalTorusHom Fq M).comp eT.toMonoidHom := by
          apply MonoidHom.ext; intro u; apply Units.ext; ext i j
          obtain ⟨i', rfl⟩ := (finCongr hM_eq.symm).surjective i
          obtain ⟨j', rfl⟩ := (finCongr hM_eq.symm).surjective j
          obtain ⟨⟨a, r⟩, rfl⟩ := finProdFinEquiv.surjective i'
          obtain ⟨⟨b, s'⟩, rfl⟩ := finProdFinEquiv.surjective j'
          have hpi : ∀ a : Fin ℓ,
              (piMapMonoidHom fun _ : Fin ℓ ↦ diagonalTorusHom Fq (ℓ ^ s)) u a =
                diagonalTorusHom Fq (ℓ ^ s) (u a) := fun _ ↦ rfl
          simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, eGL, Equiv.coe_reindexGL,
            Matrix.submatrix_apply, Equiv.symm_apply_apply, coe_blockRepeatHom_apply, hpi,
            coe_diagonalTorusHom, Matrix.diagonal_apply, Equiv.apply_eq_iff_eq, Prod.mk.injEq]
          by_cases hab : a = b
          · subst hab
            by_cases hrs : r = s'
            · subst hrs
              simp only [and_self, ↓reduceIte, eT, MulEquiv.coe_mk, Equiv.coe_fn_mk,
                finCongr_apply, Fin.cast_cast, Fin.cast_eq_self,
                finProdFinEquiv.symm_apply_apply]
            · simp [hrs]
          · simp [hab]
        have hLHS_inj : Function.Injective
            (groupCohomology.map
              (A := Rep.trivial (ZMod ℓ) (GL (Fin M) Fq) (ZMod ℓ))
              (B := Rep.trivial (ZMod ℓ) (Fin ℓ → (Fin (ℓ ^ s) → Fqˣ)) (ZMod ℓ))
              (eGL.toMonoidHom.comp ((blockRepeatHom Fq ℓ (ℓ ^ s)).comp
                (piMapMonoidHom fun _ : Fin ℓ ↦ diagonalTorusHom Fq (ℓ ^ s)))) (𝟙 _) d) :=
          map_comp_injective eGL.toMonoidHom _ d (map_mulEquiv_injective eGL d)
            (map_comp_injective (blockRepeatHom Fq ℓ (ℓ ^ s)) _ d hrep_inj hpi_inj)
        have hcg := groupCohomology.map_congr
          (A := Rep.trivial (ZMod ℓ) (GL (Fin M) Fq) (ZMod ℓ))
          (B := Rep.trivial (ZMod ℓ) (Fin ℓ → (Fin (ℓ ^ s) → Fqˣ)) (ZMod ℓ))
          (φ := 𝟙 _) (ψ := 𝟙 _) hsq rfl d
        rw [hcg] at hLHS_inj
        exact map_of_comp_injective (diagonalTorusHom Fq M) eT.toMonoidHom d hLHS_inj
      · push Not at hpow
        obtain ⟨a, b, ha, hb, hab, hfact⟩ := exists_block_split_of_not_pow hℓ (by omega) hpow
        have hval_add :
            (Nat.card (GL (Fin (a + b)) Fq)).factorization ℓ =
              (Nat.card (GL (Fin a) Fq)).factorization ℓ +
                (Nat.card (GL (Fin b) Fq)).factorization ℓ := by
          have h1 := padicValNat_card_GL_field_of_dvd_sub_one (ℓ := ℓ) Fq hdvd hcase (a + b)
          have h2 := padicValNat_card_GL_field_of_dvd_sub_one (ℓ := ℓ) Fq hdvd hcase a
          have h3 := padicValNat_card_GL_field_of_dvd_sub_one (ℓ := ℓ) Fq hdvd hcase b
          simp only [padicValNat_eq_fact'] at h1 h2 h3
          rw [h1, h2, h3, hab, hfact, ← hab]
          ring
        have hblk_inj := map_blockDirectSumHom_injective_of_val_add (Fq := Fq) (ℓ := ℓ) hval_add d
        have hprod_inj := groupCohomology_map_prodMap_injective (k := ZMod ℓ)
          (diagonalTorusHom Fq a) (diagonalTorusHom Fq b)
          (ih a (by omega)) (ih b (by omega)) d
        let eGL : GL (Fin (a + b)) Fq ≃* GL (Fin M) Fq := (finCongr hab).reindexGL Fq
        let eT : ((Fin a → Fqˣ) × (Fin b → Fqˣ)) ≃* (Fin M → Fqˣ) :=
          { toFun := fun uv i ↦ Sum.elim uv.1 uv.2 (finSumFinEquiv.symm (finCongr hab.symm i))
            invFun := fun w ↦
              (fun i ↦ w (finCongr hab (finSumFinEquiv (Sum.inl i))),
               fun j ↦ w (finCongr hab (finSumFinEquiv (Sum.inr j))))
            left_inv := fun ⟨u, v⟩ ↦ Prod.ext
              (funext fun i ↦ by simp)
              (funext fun j ↦ by simp)
            right_inv := fun w ↦ funext fun i ↦ by
              obtain ⟨i', rfl⟩ := (finCongr hab).surjective i
              obtain ⟨x, rfl⟩ := finSumFinEquiv.surjective i'
              cases x <;> simp
            map_mul' := fun ⟨u₁, v₁⟩ ⟨u₂, v₂⟩ ↦ funext fun i ↦ by
              obtain ⟨i', rfl⟩ := (finCongr hab).surjective i
              obtain ⟨x, rfl⟩ := finSumFinEquiv.surjective i'
              cases x <;> simp }
        have hsq : eGL.toMonoidHom.comp ((blockDirectSumHom Fq a b).comp
              ((diagonalTorusHom Fq a).prodMap (diagonalTorusHom Fq b))) =
            (diagonalTorusHom Fq M).comp eT.toMonoidHom := by
          apply MonoidHom.ext; intro ⟨u, v⟩; apply Units.ext; ext i j
          obtain ⟨i', rfl⟩ := (finCongr hab).surjective i
          obtain ⟨j', rfl⟩ := (finCongr hab).surjective j
          simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, eGL, Equiv.coe_reindexGL,
            Matrix.submatrix_apply, Equiv.symm_apply_apply]
          change (blockDirectSumHom Fq a b (diagonalTorusHom Fq a u, diagonalTorusHom Fq b v) :
              Matrix (Fin (a + b)) (Fin (a + b)) Fq) i' j' =
            (diagonalTorusHom Fq M (eT (u, v)) : Matrix (Fin M) (Fin M) Fq)
              (finCongr hab i') (finCongr hab j')
          rw [blockDirectSumHom_diagonalTorusHom, coe_diagonalTorusHom, coe_diagonalTorusHom,
            Matrix.diagonal_apply, Matrix.diagonal_apply]
          simp only [Equiv.apply_eq_iff_eq]
          by_cases hij : i' = j'
          · subst hij; simp [eT]
          · simp [hij]
        have hLHS_inj : Function.Injective
            (groupCohomology.map
              (A := Rep.trivial (ZMod ℓ) (GL (Fin M) Fq) (ZMod ℓ))
              (B := Rep.trivial (ZMod ℓ) ((Fin a → Fqˣ) × (Fin b → Fqˣ)) (ZMod ℓ))
              (eGL.toMonoidHom.comp ((blockDirectSumHom Fq a b).comp
                ((diagonalTorusHom Fq a).prodMap (diagonalTorusHom Fq b)))) (𝟙 _) d) :=
          map_comp_injective eGL.toMonoidHom _ d (map_mulEquiv_injective eGL d)
            (map_comp_injective (blockDirectSumHom Fq a b) _ d hblk_inj hprod_inj)
        have hcg := groupCohomology.map_congr
          (A := Rep.trivial (ZMod ℓ) (GL (Fin M) Fq) (ZMod ℓ))
          (B := Rep.trivial (ZMod ℓ) ((Fin a → Fqˣ) × (Fin b → Fqˣ)) (ZMod ℓ))
          (φ := 𝟙 _) (ψ := 𝟙 _) hsq rfl d
        rw [hcg] at hLHS_inj
        exact map_of_comp_injective (diagonalTorusHom Fq M) eT.toMonoidHom d hLHS_inj

private lemma coe_blockDirectSumHom_inl_inl (R : Type*) [CommRing R] (a b : ℕ)
    (A : GL (Fin a) R) (B : GL (Fin b) R) (i j : Fin a) :
    (blockDirectSumHom R a b (A, B) : Matrix (Fin (a + b)) (Fin (a + b)) R)
        (finSumFinEquiv (Sum.inl i)) (finSumFinEquiv (Sum.inl j)) =
      (A : Matrix (Fin a) (Fin a) R) i j := by
  change ((finSumFinEquiv.reindexGL R) (TauCeti.fromBlocksGL (A, B)) :
      Matrix (Fin (a + b)) (Fin (a + b)) R)
      (finSumFinEquiv (Sum.inl i)) (finSumFinEquiv (Sum.inl j)) = _
  simp [Equiv.coe_reindexGL, TauCeti.coe_fromBlocksGL]

private lemma coe_blockDirectSumHom_inl_inr (R : Type*) [CommRing R] (a b : ℕ)
    (A : GL (Fin a) R) (B : GL (Fin b) R) (i : Fin a) (j : Fin b) :
    (blockDirectSumHom R a b (A, B) : Matrix (Fin (a + b)) (Fin (a + b)) R)
        (finSumFinEquiv (Sum.inl i)) (finSumFinEquiv (Sum.inr j)) = 0 := by
  change ((finSumFinEquiv.reindexGL R) (TauCeti.fromBlocksGL (A, B)) :
      Matrix (Fin (a + b)) (Fin (a + b)) R)
      (finSumFinEquiv (Sum.inl i)) (finSumFinEquiv (Sum.inr j)) = _
  simp [Equiv.coe_reindexGL, TauCeti.coe_fromBlocksGL]

private lemma coe_blockDirectSumHom_inr_inl (R : Type*) [CommRing R] (a b : ℕ)
    (A : GL (Fin a) R) (B : GL (Fin b) R) (i : Fin b) (j : Fin a) :
    (blockDirectSumHom R a b (A, B) : Matrix (Fin (a + b)) (Fin (a + b)) R)
        (finSumFinEquiv (Sum.inr i)) (finSumFinEquiv (Sum.inl j)) = 0 := by
  change ((finSumFinEquiv.reindexGL R) (TauCeti.fromBlocksGL (A, B)) :
      Matrix (Fin (a + b)) (Fin (a + b)) R)
      (finSumFinEquiv (Sum.inr i)) (finSumFinEquiv (Sum.inl j)) = _
  simp [Equiv.coe_reindexGL, TauCeti.coe_fromBlocksGL]

private lemma coe_blockDirectSumHom_inr_inr (R : Type*) [CommRing R] (a b : ℕ)
    (A : GL (Fin a) R) (B : GL (Fin b) R) (i j : Fin b) :
    (blockDirectSumHom R a b (A, B) : Matrix (Fin (a + b)) (Fin (a + b)) R)
        (finSumFinEquiv (Sum.inr i)) (finSumFinEquiv (Sum.inr j)) =
      (B : Matrix (Fin b) (Fin b) R) i j := by
  change ((finSumFinEquiv.reindexGL R) (TauCeti.fromBlocksGL (A, B)) :
      Matrix (Fin (a + b)) (Fin (a + b)) R)
      (finSumFinEquiv (Sum.inr i)) (finSumFinEquiv (Sum.inr j)) = _
  simp [Equiv.coe_reindexGL, TauCeti.coe_fromBlocksGL]

private lemma map_gl2Blocks_injective_mod_two {Fq : Type} [Field Fq] [Fintype Fq]
    (hq3 : Fintype.card Fq % 4 = 3) (m : ℕ) :
    ∀ d : ℕ, Function.Injective
      (groupCohomology.map
        (A := Rep.trivial (ZMod 2) (GL (Fin (m * 2)) Fq) (ZMod 2))
        (B := Rep.trivial (ZMod 2) (Fin m → GL (Fin 2) Fq) (ZMod 2))
        (blockRepeatHom Fq m 2) (𝟙 _) d) := by
  classical
  have _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hdvd2 : 2 ∣ Fintype.card Fq - 1 := by
    have := Fintype.one_lt_card (α := Fq); omega
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro d
    rcases m with _ | _ | m'
    · let e0 : (Fin 0 → GL (Fin 2) Fq) ≃* GL (Fin (0 * 2)) Fq :=
        MulEquiv.ofBijective (blockRepeatHom Fq 0 2)
          ⟨fun _ _ _ ↦ funext fun i ↦ Fin.elim0 i,
           fun g ↦ ⟨Fin.elim0, Units.ext <| Matrix.ext fun i _ ↦ Fin.elim0 i⟩⟩
      exact map_mulEquiv_injective e0 d
    · let e1 : (Fin 1 → GL (Fin 2) Fq) ≃* GL (Fin (1 * 2)) Fq :=
        MulEquiv.ofBijective (blockRepeatHom Fq 1 2)
          ⟨fun B₁ B₂ h ↦ funext fun a ↦ by
              obtain rfl : a = 0 := Fin.eq_zero a
              apply Units.ext; ext r s
              have h' := congrFun (congrFun (congrArg (fun M : GL (Fin (1 * 2)) Fq ↦
                (M : Matrix (Fin (1 * 2)) (Fin (1 * 2)) Fq)) h)
                (finProdFinEquiv (0, r))) (finProdFinEquiv (0, s))
              rw [coe_blockRepeatHom_apply, coe_blockRepeatHom_apply] at h'
              simpa using h',
           fun g ↦ ⟨fun _ ↦ ((finCongr (one_mul 2)).reindexGL Fq) g,
             Units.ext <| Matrix.ext fun i j ↦ by
              obtain ⟨⟨a, r⟩, rfl⟩ := finProdFinEquiv.surjective i
              obtain ⟨⟨b, s⟩, rfl⟩ := finProdFinEquiv.surjective j
              obtain rfl : a = 0 := Fin.eq_zero a
              obtain rfl : b = 0 := Fin.eq_zero b
              rw [coe_blockRepeatHom_apply]
              simp only [↓reduceIte, Equiv.coe_reindexGL, Matrix.submatrix_apply]
              congr 1⟩⟩
      exact map_mulEquiv_injective e1 d
    · set M := m' + 2
      by_cases hpow : ∃ t : ℕ, M = 2 ^ t
      · obtain ⟨t, ht⟩ := hpow
        have htpos : 1 ≤ t := by
          rcases Nat.eq_zero_or_pos t with rfl | hp
          · simp at ht; omega
          · exact hp
        let s := t - 1
        have hts : t = s + 1 := by omega
        have hM_eq : M = 2 * 2 ^ s := by rw [ht, hts, pow_succ']
        have hk_lt : 2 ^ s < M := by
          have hpos : 0 < 2 ^ s := pow_pos (by decide : 0 < 2) s
          rw [hM_eq]; omega
        let K := 2 ^ s * 2
        have hK_pos : 1 ≤ K := by
          have : 1 ≤ 2 ^ s := pow_pos (by decide : 0 < 2) s; omega
        have h2K : 2 * K = M * 2 := by dsimp [K]; rw [hM_eq]; ring
        have hval_step :
            (Nat.card (GL (Fin (2 * K)) Fq)).factorization 2 =
              2 * (Nat.card (GL (Fin K) Fq)).factorization 2 + 1 := by
          have h1 := padicValNat_two_card_GL_mod_four_eq_three Fq hq3 (2 * K)
          have h2 := padicValNat_two_card_GL_mod_four_eq_three Fq hq3 K
          simp only [padicValNat_eq_fact'] at h1 h2
          have hd1 : 2 * K / 2 = 2 ^ (s + 1) := by dsimp [K]; rw [pow_succ']; omega
          have hm1 : 2 * K % 2 = 0 := by omega
          have hd2 : K / 2 = 2 ^ s := by dsimp [K]; omega
          have hm2 : K % 2 = 0 := by omega
          rw [hd1, hm1, add_zero] at h1
          rw [hd2, hm2, add_zero] at h2
          rw [h1, h2, fact_pow_succ Nat.prime_two s, pow_succ']
          ring
        have hrep_inj := map_blockRepeatHom_injective Nat.prime_two hdvd2 hK_pos hval_step d
        have hpi_inj := groupCohomology_map_piMap_injective (k := ZMod 2)
          (blockRepeatHom Fq (2 ^ s) 2) (ih (2 ^ s) hk_lt) 2 d
        let eGL : GL (Fin (2 * K)) Fq ≃* GL (Fin (M * 2)) Fq := (finCongr h2K).reindexGL Fq
        let eB : (Fin 2 → (Fin (2 ^ s) → GL (Fin 2) Fq)) ≃* (Fin M → GL (Fin 2) Fq) :=
          { toFun := fun u i ↦
              let p := finProdFinEquiv.symm (finCongr hM_eq i)
              u p.1 p.2
            invFun := fun v a r ↦ v (finCongr hM_eq.symm (finProdFinEquiv (a, r)))
            left_inv := fun u ↦ funext fun a ↦ funext fun r ↦ by
              simp only [finCongr_apply, Fin.cast_cast, Fin.cast_eq_self,
                finProdFinEquiv.symm_apply_apply]
            right_inv := fun v ↦ funext fun i ↦ by
              simp only [finProdFinEquiv.apply_symm_apply, finCongr_apply, Fin.cast_cast,
                Fin.cast_eq_self]
            map_mul' := fun _ _ ↦ rfl }
        have hidx_eq : ∀ (a : Fin 2) (b : Fin (2 ^ s)) (r : Fin 2),
            finCongr h2K (finProdFinEquiv (a, finProdFinEquiv (b, r))) =
              finProdFinEquiv (finCongr hM_eq.symm (finProdFinEquiv (a, b)), r) := fun a b r ↦ by
          ext
          simp only [finCongr_apply, Fin.val_cast, finProdFinEquiv, Equiv.coe_fn_mk]
          dsimp [K]; ring
        have hsq : eGL.toMonoidHom.comp ((blockRepeatHom Fq 2 K).comp
              (piMapMonoidHom fun _ : Fin 2 ↦ blockRepeatHom Fq (2 ^ s) 2)) =
            (blockRepeatHom Fq M 2).comp eB.toMonoidHom := by
          apply MonoidHom.ext; intro u; apply Units.ext; ext i j
          obtain ⟨i', rfl⟩ := (finCongr h2K).surjective i
          obtain ⟨j', rfl⟩ := (finCongr h2K).surjective j
          obtain ⟨⟨a₁, x₁⟩, rfl⟩ := finProdFinEquiv.surjective i'
          obtain ⟨⟨a₂, x₂⟩, rfl⟩ := finProdFinEquiv.surjective j'
          obtain ⟨⟨b₁, r₁⟩, rfl⟩ := finProdFinEquiv.surjective x₁
          obtain ⟨⟨b₂, r₂⟩, rfl⟩ := finProdFinEquiv.surjective x₂
          have hpi : ∀ a : Fin 2,
              (piMapMonoidHom fun _ : Fin 2 ↦ blockRepeatHom Fq (2 ^ s) 2) u a =
                blockRepeatHom Fq (2 ^ s) 2 (u a) := fun _ ↦ rfl
          simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, eGL, Equiv.coe_reindexGL,
            Matrix.submatrix_apply, Equiv.symm_apply_apply, coe_blockRepeatHom_apply, hpi]
          rw [hidx_eq a₁ b₁ r₁, hidx_eq a₂ b₂ r₂, coe_blockRepeatHom_apply]
          have hpair :
              (finCongr hM_eq.symm (finProdFinEquiv (a₁, b₁)) =
                finCongr hM_eq.symm (finProdFinEquiv (a₂, b₂))) ↔ (a₁ = a₂ ∧ b₁ = b₂) := by
            simp
          by_cases ha : a₁ = a₂
          · subst ha
            by_cases hb : b₁ = b₂
            · subst hb
              simp only [↓reduceIte, eB, MulEquiv.coe_mk, Equiv.coe_fn_mk, finCongr_apply,
                Fin.cast_cast, Fin.cast_eq_self, finProdFinEquiv.symm_apply_apply]
            · simp only [↓reduceIte, ite_eq_right hb]
              rw [ite_eq_right (fun h ↦ hb (hpair.1 h).2)]
          · rw [ite_eq_right ha, ite_eq_right (fun h ↦ ha (hpair.1 h).1)]
        have hLHS_inj : Function.Injective
            (groupCohomology.map
              (A := Rep.trivial (ZMod 2) (GL (Fin (M * 2)) Fq) (ZMod 2))
              (B := Rep.trivial (ZMod 2) (Fin 2 → (Fin (2 ^ s) → GL (Fin 2) Fq)) (ZMod 2))
              (eGL.toMonoidHom.comp ((blockRepeatHom Fq 2 K).comp
                (piMapMonoidHom fun _ : Fin 2 ↦ blockRepeatHom Fq (2 ^ s) 2))) (𝟙 _) d) :=
          map_comp_injective eGL.toMonoidHom _ d (map_mulEquiv_injective eGL d)
            (map_comp_injective (blockRepeatHom Fq 2 K) _ d hrep_inj hpi_inj)
        have hcg := groupCohomology.map_congr
          (A := Rep.trivial (ZMod 2) (GL (Fin (M * 2)) Fq) (ZMod 2))
          (B := Rep.trivial (ZMod 2) (Fin 2 → (Fin (2 ^ s) → GL (Fin 2) Fq)) (ZMod 2))
          (φ := 𝟙 _) (ψ := 𝟙 _) hsq rfl d
        rw [hcg] at hLHS_inj
        exact map_of_comp_injective (blockRepeatHom Fq M 2) eB.toMonoidHom d hLHS_inj
      · push Not at hpow
        obtain ⟨a, b, ha, hb, hab, hfact⟩ :=
          exists_block_split_of_not_pow Nat.prime_two (by omega) hpow
        have hab2 : a * 2 + b * 2 = M * 2 := by omega
        have hval_add :
            (Nat.card (GL (Fin (a * 2 + b * 2)) Fq)).factorization 2 =
              (Nat.card (GL (Fin (a * 2)) Fq)).factorization 2 +
                (Nat.card (GL (Fin (b * 2)) Fq)).factorization 2 := by
          have h1 := padicValNat_two_card_GL_mod_four_eq_three Fq hq3 (a * 2 + b * 2)
          have h2 := padicValNat_two_card_GL_mod_four_eq_three Fq hq3 (a * 2)
          have h3 := padicValNat_two_card_GL_mod_four_eq_three Fq hq3 (b * 2)
          simp only [padicValNat_eq_fact'] at h1 h2 h3
          rw [show (a * 2 + b * 2) / 2 = a + b by omega, show (a * 2 + b * 2) % 2 = 0 by omega,
            add_zero, hab, hfact, ← hab] at h1
          rw [show a * 2 / 2 = a by omega, show a * 2 % 2 = 0 by omega, add_zero] at h2
          rw [show b * 2 / 2 = b by omega, show b * 2 % 2 = 0 by omega, add_zero] at h3
          rw [h1, h2, h3]; ring
        have hblk_inj := map_blockDirectSumHom_injective_of_val_add (Fq := Fq) (ℓ := 2) hval_add d
        have hprod_inj := groupCohomology_map_prodMap_injective (k := ZMod 2)
          (blockRepeatHom Fq a 2) (blockRepeatHom Fq b 2)
          (ih a (by omega)) (ih b (by omega)) d
        let eGL : GL (Fin (a * 2 + b * 2)) Fq ≃* GL (Fin (M * 2)) Fq :=
          (finCongr hab2).reindexGL Fq
        let eB : ((Fin a → GL (Fin 2) Fq) × (Fin b → GL (Fin 2) Fq)) ≃*
            (Fin M → GL (Fin 2) Fq) :=
          { toFun := fun uv i ↦ Sum.elim uv.1 uv.2 (finSumFinEquiv.symm (finCongr hab.symm i))
            invFun := fun w ↦
              (fun i ↦ w (finCongr hab (finSumFinEquiv (Sum.inl i))),
               fun j ↦ w (finCongr hab (finSumFinEquiv (Sum.inr j))))
            left_inv := fun ⟨u, v⟩ ↦ Prod.ext
              (funext fun i ↦ by simp)
              (funext fun j ↦ by simp)
            right_inv := fun w ↦ funext fun i ↦ by
              obtain ⟨i', rfl⟩ := (finCongr hab).surjective i
              obtain ⟨x, rfl⟩ := finSumFinEquiv.surjective i'
              cases x <;> simp
            map_mul' := fun ⟨u₁, v₁⟩ ⟨u₂, v₂⟩ ↦ funext fun i ↦ by
              obtain ⟨i', rfl⟩ := (finCongr hab).surjective i
              obtain ⟨x, rfl⟩ := finSumFinEquiv.surjective i'
              cases x <;> simp }
        have hidx_inl : ∀ (p : Fin a) (r : Fin 2),
            finCongr hab2 (finSumFinEquiv (Sum.inl (finProdFinEquiv (p, r)))) =
              finProdFinEquiv (finCongr hab (finSumFinEquiv (Sum.inl p)), r) := fun p r ↦ by
          ext; simp [finProdFinEquiv]
        have hidx_inr : ∀ (p : Fin b) (r : Fin 2),
            finCongr hab2 (finSumFinEquiv (Sum.inr (finProdFinEquiv (p, r)))) =
              finProdFinEquiv (finCongr hab (finSumFinEquiv (Sum.inr p)), r) := fun p r ↦ by
          ext
          simp only [finCongr_apply, Fin.val_cast, finSumFinEquiv_apply_right, Fin.val_natAdd,
            finProdFinEquiv, Equiv.coe_fn_mk]
          ring
        have hsq : eGL.toMonoidHom.comp ((blockDirectSumHom Fq (a * 2) (b * 2)).comp
              ((blockRepeatHom Fq a 2).prodMap (blockRepeatHom Fq b 2))) =
            (blockRepeatHom Fq M 2).comp eB.toMonoidHom := by
          apply MonoidHom.ext; intro ⟨u, v⟩; apply Units.ext; ext i j
          obtain ⟨i', rfl⟩ := (finCongr hab2).surjective i
          obtain ⟨j', rfl⟩ := (finCongr hab2).surjective j
          obtain ⟨xi, rfl⟩ := finSumFinEquiv.surjective i'
          obtain ⟨xj, rfl⟩ := finSumFinEquiv.surjective j'
          simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, eGL, Equiv.coe_reindexGL,
            Matrix.submatrix_apply, Equiv.symm_apply_apply]
          change (blockDirectSumHom Fq (a * 2) (b * 2)
              (blockRepeatHom Fq a 2 u, blockRepeatHom Fq b 2 v) :
                Matrix (Fin (a * 2 + b * 2)) (Fin (a * 2 + b * 2)) Fq)
              (finSumFinEquiv xi) (finSumFinEquiv xj) =
            (blockRepeatHom Fq M 2 (eB (u, v)) : Matrix (Fin (M * 2)) (Fin (M * 2)) Fq)
              (finCongr hab2 (finSumFinEquiv xi)) (finCongr hab2 (finSumFinEquiv xj))
          rcases xi with xi | xi <;> rcases xj with xj | xj
          · obtain ⟨⟨p₁, r₁⟩, rfl⟩ := finProdFinEquiv.surjective xi
            obtain ⟨⟨p₂, r₂⟩, rfl⟩ := finProdFinEquiv.surjective xj
            rw [coe_blockDirectSumHom_inl_inl, hidx_inl p₁ r₁, hidx_inl p₂ r₂,
              coe_blockRepeatHom_apply, coe_blockRepeatHom_apply]
            by_cases hp : p₁ = p₂
            · subst hp; simp [eB]
            · simp [hp]
          · obtain ⟨⟨p₁, r₁⟩, rfl⟩ := finProdFinEquiv.surjective xi
            obtain ⟨⟨p₂, r₂⟩, rfl⟩ := finProdFinEquiv.surjective xj
            rw [coe_blockDirectSumHom_inl_inr, hidx_inl p₁ r₁, hidx_inr p₂ r₂,
              coe_blockRepeatHom_apply]
            have hne : finCongr hab (finSumFinEquiv (Sum.inl p₁)) ≠
                finCongr hab (finSumFinEquiv (Sum.inr p₂)) := fun h ↦ by
              have hv := congrArg Fin.val h
              have := p₁.isLt; simp at hv; omega
            rw [ite_eq_right hne]
          · obtain ⟨⟨p₁, r₁⟩, rfl⟩ := finProdFinEquiv.surjective xi
            obtain ⟨⟨p₂, r₂⟩, rfl⟩ := finProdFinEquiv.surjective xj
            rw [coe_blockDirectSumHom_inr_inl, hidx_inr p₁ r₁, hidx_inl p₂ r₂,
              coe_blockRepeatHom_apply]
            have hne : finCongr hab (finSumFinEquiv (Sum.inr p₁)) ≠
                finCongr hab (finSumFinEquiv (Sum.inl p₂)) := fun h ↦ by
              have hv := congrArg Fin.val h
              have := p₂.isLt; simp at hv; omega
            rw [ite_eq_right hne]
          · obtain ⟨⟨p₁, r₁⟩, rfl⟩ := finProdFinEquiv.surjective xi
            obtain ⟨⟨p₂, r₂⟩, rfl⟩ := finProdFinEquiv.surjective xj
            rw [coe_blockDirectSumHom_inr_inr, hidx_inr p₁ r₁, hidx_inr p₂ r₂,
              coe_blockRepeatHom_apply, coe_blockRepeatHom_apply]
            by_cases hp : p₁ = p₂
            · subst hp; simp [eB]
            · simp [hp]
        have hLHS_inj : Function.Injective
            (groupCohomology.map
              (A := Rep.trivial (ZMod 2) (GL (Fin (M * 2)) Fq) (ZMod 2))
              (B := Rep.trivial (ZMod 2)
                ((Fin a → GL (Fin 2) Fq) × (Fin b → GL (Fin 2) Fq)) (ZMod 2))
              (eGL.toMonoidHom.comp ((blockDirectSumHom Fq (a * 2) (b * 2)).comp
                ((blockRepeatHom Fq a 2).prodMap (blockRepeatHom Fq b 2)))) (𝟙 _) d) :=
          map_comp_injective eGL.toMonoidHom _ d (map_mulEquiv_injective eGL d)
            (map_comp_injective (blockDirectSumHom Fq (a * 2) (b * 2)) _ d hblk_inj hprod_inj)
        have hcg := groupCohomology.map_congr
          (A := Rep.trivial (ZMod 2) (GL (Fin (M * 2)) Fq) (ZMod 2))
          (B := Rep.trivial (ZMod 2)
            ((Fin a → GL (Fin 2) Fq) × (Fin b → GL (Fin 2) Fq)) (ZMod 2))
          (φ := 𝟙 _) (ψ := 𝟙 _) hsq rfl d
        rw [hcg] at hLHS_inj
        exact map_of_comp_injective (blockRepeatHom Fq M 2) eB.toMonoidHom d hLHS_inj

/-- **Block-`GL_2` Mod-`2` Cohomology Detection for `GL_N(𝔽_q)` (`q ≡ 3 mod 4`)**:
for every finite field `Fq` with `|Fq| ≡ 3 (mod 4)`, every rank `N`, and every degree `d`,
restriction along `gl2BlockHom Fq N` is injective on `H^d(GL_N(Fq); ZMod 2)`
(`\label{thm:sct-tsd-gl2-block}`). -/
theorem map_gl2BlockHom_injective_mod_two {Fq : Type} [Field Fq] [Fintype Fq]
    (hq3 : Fintype.card Fq % 4 = 3) (N d : ℕ) :
    Function.Injective
      (groupCohomology.map
        (A := Rep.trivial (ZMod 2) (GL (Fin N) Fq) (ZMod 2))
        (B := Rep.trivial (ZMod 2)
          ((Fin (N / 2) → GL (Fin 2) Fq) × (Fin (N % 2) → Fqˣ)) (ZMod 2))
        (gl2BlockHom Fq N) (𝟙 _) d) := by
  classical
  have _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hval_split :
      (Nat.card (GL (Fin (N / 2 * 2 + N % 2)) Fq)).factorization 2 =
        (Nat.card (GL (Fin (N / 2 * 2)) Fq)).factorization 2 +
          (Nat.card (GL (Fin (N % 2)) Fq)).factorization 2 := by
    have h1 := padicValNat_two_card_GL_mod_four_eq_three Fq hq3 (N / 2 * 2 + N % 2)
    have h2 := padicValNat_two_card_GL_mod_four_eq_three Fq hq3 (N / 2 * 2)
    have h3 := padicValNat_two_card_GL_mod_four_eq_three Fq hq3 (N % 2)
    simp only [padicValNat_eq_fact'] at h1 h2 h3
    rw [show (N / 2 * 2 + N % 2) / 2 = N / 2 by omega,
      show (N / 2 * 2 + N % 2) % 2 = N % 2 by omega] at h1
    rw [show N / 2 * 2 / 2 = N / 2 by omega, show N / 2 * 2 % 2 = 0 by omega, add_zero] at h2
    rw [show (N % 2) / 2 = 0 by omega, show (N % 2) % 2 = N % 2 by omega] at h3
    simp only [zero_mul, Nat.factorial_zero, Nat.factorization_one, Finsupp.zero_apply,
      add_zero, zero_add] at h3
    rw [h1, h2, h3]
  have hblk_inj := map_blockDirectSumHom_injective_of_val_add (Fq := Fq) (ℓ := 2) hval_split d
  have hdiag_rem : ∀ k : ℕ, Function.Injective
      (groupCohomology.map
        (A := Rep.trivial (ZMod 2) (GL (Fin (N % 2)) Fq) (ZMod 2))
        (B := Rep.trivial (ZMod 2) (Fin (N % 2) → Fqˣ) (ZMod 2))
        (diagonalTorusHom Fq (N % 2)) (𝟙 _) k) := fun k ↦ by
    have hmod : N % 2 = 0 ∨ N % 2 = 1 := by omega
    rcases hmod with h0 | h1
    · let e0 : (Fin (N % 2) → Fqˣ) ≃* GL (Fin (N % 2)) Fq :=
        MulEquiv.ofBijective (diagonalTorusHom Fq (N % 2))
          ⟨diagonalTorusHom_injective Fq _, fun g ↦
            ⟨fun i ↦ absurd i.isLt (by omega),
              Units.ext <| Matrix.ext fun i _ ↦ absurd i.isLt (by omega)⟩⟩
      exact map_mulEquiv_injective e0 k
    · let e1 : (Fin (N % 2) → Fqˣ) ≃* GL (Fin (N % 2)) Fq :=
        MulEquiv.ofBijective (diagonalTorusHom Fq (N % 2))
          ⟨diagonalTorusHom_injective Fq _, fun g ↦ by
            let i0 : Fin (N % 2) := ⟨0, by omega⟩
            have h00 : (g : Matrix (Fin (N % 2)) (Fin (N % 2)) Fq) i0 i0 ≠ 0 := by
              intro hz
              have hinv := congrFun (congrFun g.val_inv i0) i0
              simp only [Matrix.mul_apply, Matrix.one_apply_eq] at hinv
              have hsum0 : ∑ j : Fin (N % 2),
                  (g : Matrix _ _ Fq) i0 j * g.inv j i0 = 0 :=
                Finset.sum_eq_zero fun j _ ↦ by
                  have hj : j = i0 := Fin.ext (by have := j.isLt; dsimp [i0]; omega)
                  rw [hj, hz, zero_mul]
              rw [hsum0] at hinv
              exact zero_ne_one hinv
            refine ⟨fun _ ↦ Units.mk0 ((g : Matrix _ _ Fq) i0 i0) h00,
              Units.ext <| Matrix.ext fun i j ↦ ?_⟩
            have hi : i = i0 := Fin.ext (by have := i.isLt; dsimp [i0]; omega)
            have hj : j = i0 := Fin.ext (by have := j.isLt; dsimp [i0]; omega)
            rw [hi, hj]; simp [coe_diagonalTorusHom]⟩
      exact map_mulEquiv_injective e1 k
  have hprod_inj := groupCohomology_map_prodMap_injective (k := ZMod 2)
    (blockRepeatHom Fq (N / 2) 2) (diagonalTorusHom Fq (N % 2))
    (map_gl2Blocks_injective_mod_two hq3 (N / 2)) hdiag_rem d
  let eGL : GL (Fin (N / 2 * 2 + N % 2)) Fq ≃* GL (Fin N) Fq :=
    (finCongr (by omega : N / 2 * 2 + N % 2 = N)).reindexGL Fq
  exact map_comp_injective eGL.toMonoidHom _ d (map_mulEquiv_injective eGL d)
    (map_comp_injective (blockDirectSumHom Fq (N / 2 * 2) (N % 2)) _ d hblk_inj hprod_inj)

/-- Torus compatibility of `gl2BlockHom`: restricting each `GL_2` block to its diagonal torus
recovers `diagonalTorusHom Fq N` up to the canonical coordinate isomorphism
`((Fin (N / 2) → Fin 2 → Fqˣ) × (Fin (N % 2) → Fqˣ)) ≃* (Fin N → Fqˣ)`
(`\label{prop:sct-tsd-gl2-torus}`). -/
theorem gl2BlockHom_diagonalTorus_equiv (R : Type*) [CommRing R] (N : ℕ) :
    ∃ eT : ((Fin (N / 2) → (Fin 2 → Rˣ)) × (Fin (N % 2) → Rˣ)) ≃* (Fin N → Rˣ),
      (gl2BlockHom R N).comp
          ((piMapMonoidHom fun _ : Fin (N / 2) ↦ diagonalTorusHom R 2).prodMap
            (MonoidHom.id (Fin (N % 2) → Rˣ))) =
        (diagonalTorusHom R N).comp eT.toMonoidHom := by
  have hN : N / 2 * 2 + N % 2 = N := by omega
  let eIdx : (Fin (N / 2) × Fin 2) ⊕ Fin (N % 2) ≃ Fin N :=
    (Equiv.sumCongr finProdFinEquiv (Equiv.refl _)).trans (finSumFinEquiv.trans (finCongr hN))
  let eT : ((Fin (N / 2) → (Fin 2 → Rˣ)) × (Fin (N % 2) → Rˣ)) ≃* (Fin N → Rˣ) :=
    { toFun := fun uv i ↦ match eIdx.symm i with
        | Sum.inl p => uv.1 p.1 p.2
        | Sum.inr r => uv.2 r
      invFun := fun w ↦
        (fun a b ↦ w (eIdx (Sum.inl (a, b))), fun r ↦ w (eIdx (Sum.inr r)))
      left_inv := fun ⟨u, v⟩ ↦ Prod.ext
        (funext fun a ↦ funext fun b ↦ by simp [eIdx.symm_apply_apply])
        (funext fun r ↦ by simp [eIdx.symm_apply_apply])
      right_inv := fun w ↦ funext fun i ↦ by
        obtain ⟨x, rfl⟩ := eIdx.surjective i
        cases x <;> simp [eIdx.symm_apply_apply]
      map_mul' := fun ⟨u₁, v₁⟩ ⟨u₂, v₂⟩ ↦ funext fun i ↦ by
        obtain ⟨x, rfl⟩ := eIdx.surjective i
        cases x <;> simp [eIdx.symm_apply_apply] }
  refine ⟨eT, MonoidHom.ext fun ⟨u, v⟩ ↦ Units.ext <| Matrix.ext fun i j ↦ ?_⟩
  obtain ⟨xi, rfl⟩ := eIdx.surjective i
  obtain ⟨xj, rfl⟩ := eIdx.surjective j
  simp only [MonoidHom.comp_apply, gl2BlockHom, MulEquiv.coe_toMonoidHom, Equiv.coe_reindexGL,
    Matrix.submatrix_apply]
  change (blockDirectSumHom R (N / 2 * 2) (N % 2)
      (blockRepeatHom R (N / 2) 2 (fun a ↦ diagonalTorusHom R 2 (u a)),
       diagonalTorusHom R (N % 2) v) :
      Matrix (Fin (N / 2 * 2 + N % 2)) (Fin (N / 2 * 2 + N % 2)) R)
      ((finCongr hN).symm (eIdx xi)) ((finCongr hN).symm (eIdx xj)) =
    (diagonalTorusHom R N (eT (u, v)) : Matrix (Fin N) (Fin N) R) (eIdx xi) (eIdx xj)
  rw [coe_diagonalTorusHom, Matrix.diagonal_apply]
  simp only [Equiv.apply_eq_iff_eq]
  have heInl : ∀ p : Fin (N / 2) × Fin 2,
      (finCongr hN).symm (eIdx (Sum.inl p)) = finSumFinEquiv (Sum.inl (finProdFinEquiv p)) :=
    fun p ↦ by simp [eIdx]
  have heInr : ∀ r : Fin (N % 2),
      (finCongr hN).symm (eIdx (Sum.inr r)) = finSumFinEquiv (Sum.inr r) :=
    fun r ↦ by simp [eIdx]
  rcases xi with ⟨a₁, b₁⟩ | r₁ <;> rcases xj with ⟨a₂, b₂⟩ | r₂
  · rw [heInl, heInl, coe_blockDirectSumHom_inl_inl, coe_blockRepeatHom_apply]
    simp only [coe_diagonalTorusHom, Matrix.diagonal_apply, Sum.inl.injEq, Prod.mk.injEq]
    by_cases ha : a₁ = a₂
    · subst ha
      by_cases hb : b₁ = b₂
      · subst hb; simp [eT]
      · simp [hb]
    · simp [ha]
  · rw [heInl, heInr, coe_blockDirectSumHom_inl_inr]; simp
  · rw [heInr, heInl, coe_blockDirectSumHom_inr_inl]; simp
  · rw [heInr, heInr, coe_blockDirectSumHom_inr_inr, coe_diagonalTorusHom, Matrix.diagonal_apply]
    by_cases hr : r₁ = r₂
    · subst hr; simp [eT]
    · simp [hr]

end MainDetectionTheorems

/-! ### 3. Ground Witnesses and Sharpness -/

section GroundAndSharpness

/-- Ground witnesses and sharpness for `TorusSylowDetect`:
1. `res_{T_3}^{GL_3(𝔽_7)}` is injective on `H^4(-; ZMod 3)` (odd `ℓ = 3 ∣ 6`, `N = ℓ`);
2. `res_{T_4}^{GL_4(𝔽_5)}` is injective on `H^3(-; ZMod 2)` (`ℓ = 2`, `5 ≡ 1 mod 4`);
3. `res_{GL_2^2 × GL_1}^{GL_5(𝔽_3)}` is injective on `H^3(-; ZMod 2)` (`ℓ = 2`, `3 ≡ 3 mod 4`);
4. Sharpness: `blockRepeatHom (ZMod 3) 2 2` is injective on `H^3(GL_4(𝔽_3); ZMod 2)`
   (`\label{prop:sct-tsd-ground}`). -/
theorem ground_and_sharpness_torusSylowDetect :
    Function.Injective
        (groupCohomology.map
          (A := Rep.trivial (ZMod 3) (GL (Fin 3) (ZMod 7)) (ZMod 3))
          (B := Rep.trivial (ZMod 3) (Fin 3 → (ZMod 7)ˣ) (ZMod 3))
          (diagonalTorusHom (ZMod 7) 3) (𝟙 _) 4) ∧
      Function.Injective
        (groupCohomology.map
          (A := Rep.trivial (ZMod 2) (GL (Fin 4) (ZMod 5)) (ZMod 2))
          (B := Rep.trivial (ZMod 2) (Fin 4 → (ZMod 5)ˣ) (ZMod 2))
          (diagonalTorusHom (ZMod 5) 4) (𝟙 _) 3) ∧
      Function.Injective
        (groupCohomology.map
          (A := Rep.trivial (ZMod 2) (GL (Fin 5) (ZMod 3)) (ZMod 2))
          (B := Rep.trivial (ZMod 2)
            ((Fin (5 / 2) → GL (Fin 2) (ZMod 3)) × (Fin (5 % 2) → (ZMod 3)ˣ)) (ZMod 2))
          (gl2BlockHom (ZMod 3) 5) (𝟙 _) 3) ∧
      Function.Injective
        (groupCohomology.map
          (A := Rep.trivial (ZMod 2) (GL (Fin (2 * 2)) (ZMod 3)) (ZMod 2))
          (B := Rep.trivial (ZMod 2) (Fin 2 → GL (Fin 2) (ZMod 3)) (ZMod 2))
          (blockRepeatHom (ZMod 3) 2 2) (𝟙 _) 3) := by
  have _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have _ : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  have _ : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩
  refine ⟨map_diagonalTorusHom_injective_of_dvd_sub_one (Fq := ZMod 7) (ℓ := 3)
      Nat.prime_three (by decide) (Or.inl (by decide)) 3 4,
    map_diagonalTorusHom_injective_of_dvd_sub_one (Fq := ZMod 5) (ℓ := 2)
      Nat.prime_two (by decide) (Or.inr (by decide)) 4 3,
    map_gl2BlockHom_injective_mod_two (Fq := ZMod 3) (by decide) 5 3,
    map_gl2Blocks_injective_mod_two (Fq := ZMod 3) (by decide) 2 3⟩

end GroundAndSharpness

end PaperLib.NumberTheory.Iwasawa.SouleChernTower.TorusSylowDetect
