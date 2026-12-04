/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import PaperLib.Algebra.KTheory.QuillenFiniteField.GlCohomWreath
public import PaperLib.GroupTheory.GroupCohomology.InnerConjugation
public import PaperLib.RepresentationTheory.Homological.CupProduct.Ring
public import PaperLib.RepresentationTheory.Homological.Mackey

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.RepresentationTheory.Homological.GroupCohomology.Corestriction

/-!
# Parabolic Transfer Evaluation, Abelian Corestriction Vanishing, and DFT Wreath Detection

This module provides the three cohomological engines shared across Quillen's (1972) odd-`ℓ` and
dyadic (`ℓ = 2`, `q ≡ 1, 3 mod 4`) cohomology theorems for `GL_N(F)`:

1. **Abelian Prime-Order Corestriction Vanishing (`corestriction_eq_zero_of_exists_prime_order`)**:
   If `T` is a finite abelian group, `S ≤ T`, and there exists `g ∈ T \ S` with `g ^ ℓ = 1`
   (`ℓ` prime), then `S' = S ⊔ ⟨g⟩ ≃* S × ⟨g⟩` splits with index `ℓ`, forcing
   `cor_S^T : H^n(S; ZMod ℓ) → H^n(T; ZMod ℓ)` to vanish identically in every degree `n`.
2. **Parabolic Subgroups and Exact Mackey Evaluation (`parabolicSubgroup`, `parabolicFst`,
   `parabolicSnd`, `parabolicTransferClass`, `res_parabolicTransferClass_eq_sum`)**:
   Constructs the maximal parabolic subgroup `P_{r, N-r} ≤ GL_N(F)` stabilizing the first `r`
   coordinates, its Levi projections `parabolicFst` and `parabolicSnd`, the parabolic transfer
   class `cor_P^{GL_N}(π₁^*(e_r) ⌣ π₂^*(c))`, and evaluates its restriction to any finite abelian
   block-diagonal subgroup `T ≤ GL_N(F)` whose prime-order elements act irreducibly on each of
   the `m = N / r` blocks of size `r`: every non-coordinate double coset vanishes by (1), leaving
   the exact `m`-term sum over the `m` coordinate blocks!
3. **Inner Conjugation on `CohomologyRing` and Block-DFT Wreath Detection
   (`cohomologyRingMap_eq_of_conj`, `wreath_step_detection_of_diag_conj`,
   `dftBlockMatrix`, `dftBlockMatrix_conj_diag_shift`)**:
   Proves that inner conjugation acts trivially on `CohomologyRing`, combines this with
   `GlCohomWreath.nakaoka_wreath_detection_ring`, and constructs the explicit `ℓ × ℓ` block
   Vandermonde / DFT matrix in `GL (ZMod ℓ × Fin d) R` conjugating `G × C_ℓ` into `G ^ ℓ`
   whenever `G` contains a primitive `ℓ`-th root of unity scalar `ζ • I_d`.

## References

* K. S. Brown, *Cohomology of Groups*, GTM **87**, Springer, 1982, Ch. III §9.
* D. Quillen, *On the cohomology and $K$-theory of the general linear groups over a finite field*,
  Ann. of Math. (2) **96** (1972), 552–586, §§4–8.
-/

public noncomputable section

open CategoryTheory Limits MonoidalCategory Module TauCeti
open scoped BigOperators DirectSum

namespace PaperLib.Algebra.KTheory.QuillenFiniteField

/-! ### 1. Abelian Prime-Order Corestriction Vanishing -/

section AbelianCorestrictionVanishing

/-- **Abelian Prime-Order Corestriction Vanishing**: in any finite abelian group `T`, if `S ≤ T`
misses an element `g ∈ T` with `g ^ ℓ = 1` (`ℓ` prime), then `cor_S^T = 0` on mod-`ℓ` cohomology
in every degree `n`. -/
theorem corestriction_eq_zero_of_exists_prime_order {T : Type} [CommGroup T] [Finite T]
    (ℓ : ℕ) [Fact ℓ.Prime] (S : Subgroup T) (g : T) (hg_not : g ∉ S) (hg_pow : g ^ ℓ = 1)
    (n : ℕ) :
    TauCeti.groupCohomology.corestriction S (Rep.trivial (ZMod ℓ) T (ZMod ℓ)) n = 0 := by
  have hp : ℓ.Prime := Fact.out
  have hg_ne : g ≠ 1 := fun h1 ↦ hg_not (h1 ▸ S.one_mem)
  have hord : orderOf g = ℓ := by
    have hdvd : orderOf g ∣ ℓ := orderOf_dvd_of_pow_eq_one hg_pow
    rcases hp.eq_one_or_self_of_dvd _ hdvd with h1 | hℓ
    · exact absurd (orderOf_eq_one_iff.mp h1) hg_ne
    · exact hℓ
  have hdisj : Disjoint S (Subgroup.zpowers g) := by
    rw [disjoint_iff, eq_bot_iff]
    intro x ⟨hxS, hxz⟩
    rw [Subgroup.mem_bot]
    by_contra hx1
    have hle : Subgroup.zpowers x ≤ Subgroup.zpowers g := Subgroup.zpowers_le.mpr hxz
    have hcard_g : Nat.card (Subgroup.zpowers g) = ℓ := by rw [Nat.card_zpowers, hord]
    have hcard_x : Nat.card (Subgroup.zpowers x) ∣ ℓ := by
      rw [← hcard_g]; exact Subgroup.card_dvd_of_le hle
    have hx_ne1 : Nat.card (Subgroup.zpowers x) ≠ 1 := by
      rw [Nat.card_zpowers]; exact fun h ↦ hx1 (orderOf_eq_one_iff.mp h)
    have hcard_eq : Nat.card (Subgroup.zpowers x) = ℓ :=
      (hp.eq_one_or_self_of_dvd _ hcard_x).resolve_left hx_ne1
    have htop : Subgroup.zpowers x = Subgroup.zpowers g :=
      Subgroup.eq_of_le_of_card_ge hle (by rw [hcard_eq, hcard_g])
    have hg_in_x : g ∈ Subgroup.zpowers x := htop.symm ▸ Subgroup.mem_zpowers g
    exact hg_not ((Subgroup.zpowers_le.mpr hxS) hg_in_x)
  let S' : Subgroup T := S ⊔ Subgroup.zpowers g
  have hle : S ≤ S' := le_sup_left
  -- Explicit splitting `eSplit : S × zpowers g ≃* S'`:
  have hmul_mem : ∀ (a : S) (b : Subgroup.zpowers g), a.1 * b.1 ∈ S' := fun a b ↦
    S'.mul_mem (Subgroup.mem_sup_left a.2) (Subgroup.mem_sup_right b.2)
  have hsurj : ∀ y : S', ∃ (a : S) (b : Subgroup.zpowers g), a.1 * b.1 = y.1 := by
    let H : Subgroup T :=
      { carrier := {t | ∃ a ∈ S, ∃ b ∈ Subgroup.zpowers g, a * b = t}
        mul_mem' := by
          rintro _ _ ⟨a₁, ha₁, b₁, hb₁, rfl⟩ ⟨a₂, ha₂, b₂, hb₂, rfl⟩
          exact ⟨a₁ * a₂, S.mul_mem ha₁ ha₂, b₁ * b₂, (Subgroup.zpowers g).mul_mem hb₁ hb₂,
            mul_mul_mul_comm a₁ a₂ b₁ b₂⟩
        one_mem' := ⟨1, S.one_mem, 1, (Subgroup.zpowers g).one_mem, one_mul 1⟩
        inv_mem' := by
          rintro _ ⟨a, ha, b, hb, rfl⟩
          exact ⟨a⁻¹, S.inv_mem ha, b⁻¹, (Subgroup.zpowers g).inv_mem hb, by
            rw [mul_inv_rev, mul_comm]⟩ }
    have hS'le : S' ≤ H := sup_le
      (fun a ha ↦ ⟨a, ha, 1, (Subgroup.zpowers g).one_mem, mul_one a⟩)
      (fun b hb ↦ ⟨1, S.one_mem, b, hb, one_mul b⟩)
    intro y
    rcases hS'le y.2 with ⟨a, ha, b, hb, hab⟩
    exact ⟨⟨a, ha⟩, ⟨b, hb⟩, hab⟩
  have hinj : Function.Injective fun p : S × Subgroup.zpowers g ↦
      (⟨p.1.1 * p.2.1, hmul_mem p.1 p.2⟩ : S') := by
    rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h
    have heq : a₁.1 * b₁.1 = a₂.1 * b₂.1 := congrArg Subtype.val h
    have hmem : a₂.1⁻¹ * a₁.1 = b₂.1 * b₁.1⁻¹ := by
      have h1 := congrArg (a₂.1⁻¹ * ·) heq
      have h2 := congrArg (· * b₁.1⁻¹) h1
      simpa [mul_assoc] using h2
    have hbot : a₂.1⁻¹ * a₁.1 = 1 := by
      have hS : a₂.1⁻¹ * a₁.1 ∈ S := S.mul_mem (S.inv_mem a₂.2) a₁.2
      have hZ : a₂.1⁻¹ * a₁.1 ∈ Subgroup.zpowers g :=
        hmem ▸ (Subgroup.zpowers g).mul_mem b₂.2 ((Subgroup.zpowers g).inv_mem b₁.2)
      have hinf : a₂.1⁻¹ * a₁.1 ∈ S ⊓ Subgroup.zpowers g := ⟨hS, hZ⟩
      rw [disjoint_iff.mp hdisj] at hinf
      exact Subgroup.mem_bot.mp hinf
    have ha : a₁ = a₂ := Subtype.ext (inv_mul_eq_one.mp hbot).symm
    have hb : b₁ = b₂ := Subtype.ext (by
      rw [hbot] at hmem; exact (mul_inv_eq_one.mp hmem.symm).symm)
    exact Prod.ext ha hb
  let eSplit : S × Subgroup.zpowers g ≃* S' :=
    MulEquiv.ofBijective
      ({ toFun := fun p ↦ ⟨p.1.1 * p.2.1, hmul_mem p.1 p.2⟩
         map_one' := Subtype.ext (one_mul 1)
         map_mul' := fun p q ↦ Subtype.ext (mul_mul_mul_comm p.1.1 q.1.1 p.2.1 q.2.1) } :
        S × Subgroup.zpowers g →* S')
      ⟨hinj, fun y ↦ by rcases hsurj y with ⟨a, b, hab⟩; exact ⟨(a, b), Subtype.ext hab⟩⟩
  let φ₁ : S →* S' := Subgroup.inclusion hle
  let φ₂ : S' →* T := S'.subtype
  let φ₃ : S →* T := S.subtype
  have h₁ : Function.Injective φ₁ := Subgroup.inclusion_injective hle
  have h₂ : Function.Injective φ₂ := Subtype.val_injective
  have hcomp : φ₂.comp φ₁ = φ₃ := rfl
  -- Compute `φ₁.range.index = ℓ`:
  have hcard_S' : Nat.card S' = Nat.card S * ℓ := by
    rw [← Nat.card_congr eSplit.toEquiv, Nat.card_prod, Nat.card_zpowers, hord]
  have hcard_r : Nat.card φ₁.range = Nat.card S :=
    (Nat.card_congr (MonoidHom.ofInjective h₁).toEquiv).symm
  have hidx : φ₁.range.index = ℓ := by
    have hmul := Subgroup.card_mul_index φ₁.range
    rw [hcard_r, hcard_S'] at hmul
    exact Nat.eq_of_mul_eq_mul_left Nat.card_pos hmul
  -- Construct retraction `ret : S' →* φ₁.range` with `ret ∘ φ₁.range.subtype = id`:
  let ret : S' →* φ₁.range :=
    (MonoidHom.ofInjective h₁).toMonoidHom.comp
      ((MonoidHom.fst S (Subgroup.zpowers g)).comp eSplit.symm.toMonoidHom)
  have hret_sec : ret.comp φ₁.range.subtype = MonoidHom.id φ₁.range := by
    ext x
    rcases x with ⟨y, ⟨a, rfl⟩⟩
    have hsplit : eSplit.symm (φ₁ a) = (a, 1) :=
      eSplit.injective (by
        rw [eSplit.apply_symm_apply]
        exact Subtype.ext (mul_one a.1).symm)
    simp [ret, hsplit, MonoidHom.ofInjective]; rfl
  -- Show `corestriction φ₁.range (res φ₂ M) n = 0`:
  let M := Rep.trivial (ZMod ℓ) T (ZMod ℓ)
  have hcor1_zero : TauCeti.groupCohomology.corestriction φ₁.range (Rep.res φ₂ M) n = 0 := by
    ext ξ
    let A1 := Rep.res φ₁.range.subtype (Rep.res φ₂ M)
    let A2 := Rep.res φ₂ M
    let y : groupCohomology A2 n :=
      groupCohomology.map (A := A1) (B := A2) ret (𝟙 A2) n ξ
    have hres_ret : groupCohomology.map (A := A2) (B := A1) φ₁.range.subtype (𝟙 A1) n y = ξ := by
      have hcomp_m := groupCohomology.map_comp (A := A1) (B := A2) (C := A1)
        ret φ₁.range.subtype (𝟙 A2) (𝟙 A1) n
      have hcongr := groupCohomology.map_congr (A := A1) (B := A1)
        (φ := (Rep.resFunctor φ₁.range.subtype).map (𝟙 A2) ≫ 𝟙 A1) (ψ := 𝟙 A1) hret_sec (by rfl) n
      have h1 : groupCohomology.map (A := A1) (B := A1) (MonoidHom.id φ₁.range) (𝟙 A1) n = 𝟙 _ :=
        groupCohomology.map_id n
      exact ConcreteCategory.congr_hom (hcomp_m.symm.trans (hcongr.trans h1)) ξ
    have hcor_res := ConcreteCategory.congr_hom
      (TauCeti.groupCohomology.map_subtype_id_comp_corestriction φ₁.range A2 n) y
    simp only [ConcreteCategory.comp_apply] at hcor_res
    rw [hres_ret, hidx] at hcor_res
    change (TauCeti.groupCohomology.corestriction φ₁.range A2 n) ξ = 0
    rw [hcor_res]
    change (ℓ : ℕ) • y = 0
    rw [← Nat.cast_smul_eq_nsmul (ZMod ℓ), ZMod.natCast_self, zero_smul]
  -- Apply `corestriction_trans` to get `corestriction φ₃.range M n = 0`, then identify `φ₃.range`.
  have htrans := TauCeti.groupCohomology.corestriction_trans h₁ h₂ hcomp M n
  rw [hcor1_zero, Limits.zero_comp, Limits.comp_zero] at htrans
  have hcor3_zero : TauCeti.groupCohomology.corestriction φ₃.range M n = 0 := by
    have hepi : Epi (groupCohomology.mapIso (B := Rep.res φ₁ (Rep.res φ₂ M))
        (A := Rep.res φ₃.range.subtype M)
        (MonoidHom.ofInjective (hcomp ▸ h₂.comp h₁ : Function.Injective φ₃))
        (LinearEquiv.refl (ZMod ℓ) M)
        (fun _ ↦ LinearMap.ext fun _ ↦ rfl) n).hom := inferInstance
    exact (cancel_epi _).mp (htrans.symm.trans (Limits.comp_zero).symm)
  -- Identify `φ₃.range = S`:
  have htr : ∀ (H : Subgroup T), φ₃.range = H →
      TauCeti.groupCohomology.corestriction H M n = 0 := by
    rintro _ rfl; exact hcor3_zero
  exact htr S (Subgroup.range_subtype S)

end AbelianCorestrictionVanishing

/-! ### 2. Parabolic Subgroups and Exact Mackey Evaluation on Block-Diagonal Tori -/

section ParabolicTransfer

/-- Maximal parabolic subgroup `P_{r, N-r} ≤ GL_N(F)` stabilizing the subspace
`{v : Fin N → F | ∀ i, r ≤ i.val → v i = 0}` (block upper-triangular matrices). -/
def parabolicSubgroup (F : Type*) [Field F] (r N : ℕ) :
    Subgroup (Matrix.GeneralLinearGroup (Fin N) F) where
  carrier := {g | ∀ (i j : Fin N), r ≤ i.val → j.val < r → g.1 i j = 0}
  one_mem' := fun i j hi hj ↦ by
    change (1 : Matrix (Fin N) (Fin N) F) i j = 0
    rw [Matrix.one_apply, ite_eq_right]; intro h; subst h; omega
  mul_mem' := fun {a b} ha hb i j hi hj ↦ by
    change (a.1 * b.1) i j = 0
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    by_cases hk : k.val < r
    · rw [ha i k hi hk, zero_mul]
    · rw [hb k j (by omega) hj, mul_zero]
  inv_mem' := fun {g} hg i j hi hj ↦ by
    -- `g` maps the subspace `W = {v | ∀ i ≥ r, v i = 0}` injectively into itself; by finite
    -- dimensionality `g(W) = W`, so `g⁻¹(W) = W`!
    let W : Submodule F (Fin N → F) :=
      { carrier := {v | ∀ k : Fin N, r ≤ k.val → v k = 0}
        add_mem' := fun ha hb k hk ↦ by simp [ha k hk, hb k hk]
        zero_mem' := fun _ _ ↦ rfl
        smul_mem' := fun c _ ha k hk ↦ by simp [ha k hk] }
    let Lg : (Fin N → F) ≃ₗ[F] (Fin N → F) :=
      LinearEquiv.ofLinearMap (Matrix.toLin' g.1) (Matrix.toLin' g⁻¹.1)
        (by rw [← Matrix.toLin'_mul,
              show g.1 * g⁻¹.1 = 1 from congrArg Units.val (mul_inv_cancel g), Matrix.toLin'_one])
        (by rw [← Matrix.toLin'_mul,
              show g⁻¹.1 * g.1 = 1 from congrArg Units.val (inv_mul_cancel g), Matrix.toLin'_one])
    have hmap_le : Submodule.map Lg.toLinearMap W ≤ W := by
      rintro _ ⟨v, hv, rfl⟩ k hk
      change (g.1.mulVec v) k = 0
      rw [Matrix.mulVec, dotProduct]
      refine Finset.sum_eq_zero fun l _ ↦ ?_
      by_cases hl : l.val < r
      · rw [hg k l hk hl, zero_mul]
      · rw [hv l (by omega), mul_zero]
    have hfin_eq : Module.finrank F (Submodule.map Lg.toLinearMap W) = Module.finrank F W :=
      LinearEquiv.finrank_eq (Lg.submoduleMap W).symm
    have hmap_eq : Submodule.map Lg.toLinearMap W = W :=
      Submodule.eq_of_le_of_finrank_eq hmap_le hfin_eq
    have hej : Pi.single j (1 : F) ∈ W := fun k hk ↦ by
      rw [Pi.single_apply, ite_eq_right]; intro h; subst h; omega
    rw [← hmap_eq] at hej
    rcases hej with ⟨v, hv, hgv⟩
    have hv_eq : Lg.symm (Pi.single j (1 : F)) = v := by
      rw [← hgv]; exact Lg.symm_apply_apply v
    have hres : (g⁻¹.1.mulVec (Pi.single j (1 : F))) i = 0 := by
      change (Lg.symm (Pi.single j (1 : F))) i = 0
      rw [hv_eq]; exact hv i hi
    simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using hres

theorem mem_parabolicSubgroup_iff {F : Type*} [Field F] {r N : ℕ}
    {g : Matrix.GeneralLinearGroup (Fin N) F} :
    g ∈ parabolicSubgroup F r N ↔ ∀ (i j : Fin N), r ≤ i.val → j.val < r → g.1 i j = 0 := by
  rfl

/-- Splitting a `Fin N` sum into `Fin r` and `Fin (N - r)` (`r ≤ N`). -/
private lemma fin_sum_split {M : Type*} [AddCommMonoid M] {r N : ℕ} (hr : r ≤ N) (f : Fin N → M) :
    ∑ k : Fin N, f k =
      (∑ k : Fin r, f ⟨k.val, by omega⟩) +
      (∑ k : Fin (N - r), f ⟨r + k.val, by omega⟩) := by
  let e : Fin r ⊕ Fin (N - r) ≃ Fin N :=
    finSumFinEquiv.trans (finCongr (by omega))
  rw [← e.sum_comp, Fintype.sum_sum_type]
  rfl

private lemma parabolic_mul_fst {F : Type*} [Field F] {r N : ℕ} (hr : r ≤ N)
    (a b : parabolicSubgroup F r N) (i j : Fin r) :
    (a.1.1 * b.1.1) ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ =
      ∑ k : Fin r, a.1.1 ⟨i.val, by omega⟩ ⟨k.val, by omega⟩ *
        b.1.1 ⟨k.val, by omega⟩ ⟨j.val, by omega⟩ := by
  rw [Matrix.mul_apply, fin_sum_split hr]
  have htail : ∑ k : Fin (N - r), a.1.1 ⟨i.val, by omega⟩ ⟨r + k.val, by omega⟩ *
      b.1.1 ⟨r + k.val, by omega⟩ ⟨j.val, by omega⟩ = 0 :=
    Finset.sum_eq_zero fun k _ ↦ by
      rw [b.2 ⟨r + k.val, by omega⟩ ⟨j.val, by omega⟩ (by simp) j.isLt, mul_zero]
  rw [htail, add_zero]

private lemma parabolic_mul_snd {F : Type*} [Field F] {r N : ℕ} (hr : r ≤ N)
    (a b : parabolicSubgroup F r N) (i j : Fin (N - r)) :
    (a.1.1 * b.1.1) ⟨r + i.val, by omega⟩ ⟨r + j.val, by omega⟩ =
      ∑ k : Fin (N - r), a.1.1 ⟨r + i.val, by omega⟩ ⟨r + k.val, by omega⟩ *
        b.1.1 ⟨r + k.val, by omega⟩ ⟨r + j.val, by omega⟩ := by
  rw [Matrix.mul_apply, fin_sum_split hr]
  have hhead : ∑ k : Fin r, a.1.1 ⟨r + i.val, by omega⟩ ⟨k.val, by omega⟩ *
      b.1.1 ⟨k.val, by omega⟩ ⟨r + j.val, by omega⟩ = 0 :=
    Finset.sum_eq_zero fun k _ ↦ by
      rw [a.2 ⟨r + i.val, by omega⟩ ⟨k.val, by omega⟩ (by simp) k.isLt, zero_mul]
  rw [hhead, zero_add]

/-- Top-left `r × r` Levi projection `parabolicSubgroup F r N →* GL (Fin r) F` (`r ≤ N`). -/
def parabolicFst {F : Type*} [Field F] {r N : ℕ} (hr : r ≤ N) :
    parabolicSubgroup F r N →* Matrix.GeneralLinearGroup (Fin r) F where
  toFun g :=
    { val := Matrix.of fun i j ↦ g.1.1 ⟨i.val, by omega⟩ ⟨j.val, by omega⟩
      inv := Matrix.of fun i j ↦ g⁻¹.1.1 ⟨i.val, by omega⟩ ⟨j.val, by omega⟩
      val_inv := by
        ext i j
        rw [Matrix.mul_apply]
        have hmul := (parabolic_mul_fst hr g g⁻¹ i j).symm
        rw [show g.1.1 * g⁻¹.1.1 = 1 from congrArg Units.val (mul_inv_cancel g.1)] at hmul
        simpa [Matrix.one_apply, Fin.ext_iff] using hmul
      inv_val := by
        ext i j
        rw [Matrix.mul_apply]
        have hmul := (parabolic_mul_fst hr g⁻¹ g i j).symm
        rw [show g⁻¹.1.1 * g.1.1 = 1 from congrArg Units.val (inv_mul_cancel g.1)] at hmul
        simpa [Matrix.one_apply, Fin.ext_iff] using hmul }
  map_one' := by
    apply Units.ext; ext i j
    simp [Matrix.one_apply, Fin.ext_iff]
  map_mul' a b := by
    apply Units.ext; ext i j
    rw [Units.val_mul, Matrix.mul_apply]
    exact parabolic_mul_fst hr a b i j

@[simp]
theorem parabolicFst_val_apply {F : Type*} [Field F] {r N : ℕ} (hr : r ≤ N)
    (g : parabolicSubgroup F r N) (i j : Fin r) :
    (parabolicFst hr g).1 i j = g.1.1 ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ := by rfl

/-- Bottom-right `(N - r) × (N - r)` Levi projection
`parabolicSubgroup F r N →* GL (Fin (N - r)) F` (`r ≤ N`). -/
def parabolicSnd {F : Type*} [Field F] {r N : ℕ} (hr : r ≤ N) :
    parabolicSubgroup F r N →* Matrix.GeneralLinearGroup (Fin (N - r)) F where
  toFun g :=
    { val := Matrix.of fun i j ↦ g.1.1 ⟨r + i.val, by omega⟩ ⟨r + j.val, by omega⟩
      inv := Matrix.of fun i j ↦ g⁻¹.1.1 ⟨r + i.val, by omega⟩ ⟨r + j.val, by omega⟩
      val_inv := by
        ext i j
        rw [Matrix.mul_apply]
        have hmul := (parabolic_mul_snd hr g g⁻¹ i j).symm
        rw [show g.1.1 * g⁻¹.1.1 = 1 from congrArg Units.val (mul_inv_cancel g.1)] at hmul
        simpa [Matrix.one_apply, Fin.ext_iff] using hmul
      inv_val := by
        ext i j
        rw [Matrix.mul_apply]
        have hmul := (parabolic_mul_snd hr g⁻¹ g i j).symm
        rw [show g⁻¹.1.1 * g.1.1 = 1 from congrArg Units.val (inv_mul_cancel g.1)] at hmul
        simpa [Matrix.one_apply, Fin.ext_iff] using hmul }
  map_one' := by
    apply Units.ext; ext i j
    simp [Matrix.one_apply, Fin.ext_iff]
  map_mul' a b := by
    apply Units.ext; ext i j
    rw [Units.val_mul, Matrix.mul_apply]
    exact parabolic_mul_snd hr a b i j

@[simp]
theorem parabolicSnd_val_apply {F : Type*} [Field F] {r N : ℕ} (hr : r ≤ N)
    (g : parabolicSubgroup F r N) (i j : Fin (N - r)) :
    (parabolicSnd hr g).1 i j = g.1.1 ⟨r + i.val, by omega⟩ ⟨r + j.val, by omega⟩ := by rfl

/-- Standard `r`-dimensional coordinate subspace `{v : Fin N → F | ∀ k, r ≤ k.val → v k = 0}`. -/
def stdCoordSubspace (F : Type*) [Field F] (r N : ℕ) : Submodule F (Fin N → F) where
  carrier := {v | ∀ k : Fin N, r ≤ k.val → v k = 0}
  add_mem' := fun ha hb k hk ↦ by simp [ha k hk, hb k hk]
  zero_mem' := fun _ _ ↦ rfl
  smul_mem' := fun _ _ ha k hk ↦ by simp [ha k hk]

theorem mem_stdCoordSubspace_iff {F : Type*} [Field F] {r N : ℕ} {v : Fin N → F} :
    v ∈ stdCoordSubspace F r N ↔ ∀ k : Fin N, r ≤ k.val → v k = 0 := by rfl

/-- `i`-th `r`-dimensional block coordinate subspace
`{v : Fin N → F | ∀ k, ¬ (i * r ≤ k.val ∧ k.val < (i + 1) * r) → v k = 0}`. -/
def blockCoordSubspace (F : Type*) [Field F] (r N : ℕ) (i : ℕ) : Submodule F (Fin N → F) where
  carrier := {v | ∀ k : Fin N, ¬ (i * r ≤ k.val ∧ k.val < (i + 1) * r) → v k = 0}
  add_mem' := fun ha hb k hk ↦ by simp [ha k hk, hb k hk]
  zero_mem' := fun _ _ ↦ rfl
  smul_mem' := fun _ _ ha k hk ↦ by simp [ha k hk]

theorem mem_blockCoordSubspace_iff {F : Type*} [Field F] {r N i : ℕ} {v : Fin N → F} :
    v ∈ blockCoordSubspace F r N i ↔
      ∀ k : Fin N, ¬ (i * r ≤ k.val ∧ k.val < (i + 1) * r) → v k = 0 := by rfl

/-- Tail coordinate subspace `{v : Fin N → F | ∀ k, k.val < m * r → v k = 0}`. -/
@[expose] def tailCoordSubspace (F : Type*) [Field F] (r m N : ℕ) : Submodule F (Fin N → F) where
  carrier := {v | ∀ k : Fin N, k.val < m * r → v k = 0}
  add_mem' := fun ha hb k hk ↦ by simp [ha k hk, hb k hk]
  zero_mem' := fun _ _ ↦ rfl
  smul_mem' := fun _ _ ha k hk ↦ by simp [ha k hk]

theorem mem_tailCoordSubspace_iff {F : Type*} [Field F] {r m N : ℕ} {v : Fin N → F} :
    v ∈ tailCoordSubspace F r m N ↔ ∀ k : Fin N, k.val < m * r → v k = 0 := Iff.rfl

private lemma finrank_stdCoordSubspace (F : Type*) [Field F] {r N : ℕ} (hr : r ≤ N) :
    Module.finrank F (stdCoordSubspace F r N) = r := by
  let e : (Fin r → F) ≃ₗ[F] stdCoordSubspace F r N :=
    { toFun := fun v ↦ ⟨fun k ↦ if hk : k.val < r then v ⟨k.val, hk⟩ else 0,
        fun k hk ↦ by simp [show ¬ k.val < r by omega]⟩
      invFun := fun w i ↦ w.1 ⟨i.val, by omega⟩
      map_add' := fun _ _ ↦ Subtype.ext <| funext fun k ↦ by
        dsimp only; by_cases hk : k.val < r <;> simp [hk]
      map_smul' := fun _ _ ↦ Subtype.ext <| funext fun k ↦ by
        dsimp only; by_cases hk : k.val < r <;> simp [hk]
      left_inv := fun v ↦ funext fun i ↦ by simp [i.isLt]
      right_inv := fun w ↦ Subtype.ext <| funext fun k ↦ by
        dsimp only
        by_cases hk : k.val < r
        · simp [hk]
        · simp [hk, w.2 k (by omega)] }
  rw [← e.finrank_eq, Module.finrank_fin_fun]

private lemma finrank_blockCoordSubspace (F : Type*) [Field F] {r N i : ℕ}
    (hi : (i + 1) * r ≤ N) :
    Module.finrank F (blockCoordSubspace F r N i) = r := by
  let e : (Fin r → F) ≃ₗ[F] blockCoordSubspace F r N i :=
    { toFun := fun v ↦ ⟨fun k ↦ if hk : i * r ≤ k.val ∧ k.val < (i + 1) * r then
          v ⟨k.val - i * r, by rw [Nat.add_mul, one_mul] at hk; omega⟩ else 0,
        fun k hk ↦ by simp [hk]⟩
      invFun := fun w j ↦ w.1 ⟨i * r + j.val, by
        have := j.isLt; nlinarith⟩
      map_add' := fun _ _ ↦ Subtype.ext <| funext fun k ↦ by
        dsimp only; by_cases hk : i * r ≤ k.val ∧ k.val < (i + 1) * r <;> simp [hk]
      map_smul' := fun _ _ ↦ Subtype.ext <| funext fun k ↦ by
        dsimp only; by_cases hk : i * r ≤ k.val ∧ k.val < (i + 1) * r <;> simp [hk]
      left_inv := fun v ↦ funext fun j ↦ by
        have hj : i * r ≤ i * r + j.val ∧ i * r + j.val < (i + 1) * r := by
          have := j.isLt; constructor <;> nlinarith
        simp [hj]
      right_inv := fun w ↦ Subtype.ext <| funext fun k ↦ by
        dsimp only
        by_cases hk : i * r ≤ k.val ∧ k.val < (i + 1) * r
        · rw [dite_eq_left hk]; exact congrArg w.1 (Fin.ext (by dsimp only; omega))
        · rw [dite_eq_right hk, w.2 k hk] }
  rw [← e.finrank_eq, Module.finrank_fin_fun]

private lemma finrank_tailCoordSubspace (F : Type*) [Field F] {r m N : ℕ} (hm : m * r ≤ N) :
    Module.finrank F (tailCoordSubspace F r m N) = N - m * r := by
  let e : (Fin (N - m * r) → F) ≃ₗ[F] tailCoordSubspace F r m N :=
    { toFun := fun v ↦ ⟨fun k ↦ if hk : m * r ≤ k.val then v ⟨k.val - m * r, by omega⟩ else 0,
        fun k hk ↦ by dsimp only; rw [dite_eq_right (by omega)]⟩
      invFun := fun w j ↦ w.1 ⟨m * r + j.val, by omega⟩
      map_add' := fun _ _ ↦ Subtype.ext <| funext fun k ↦ by
        dsimp only; by_cases hk : m * r ≤ k.val <;> simp [hk]
      map_smul' := fun _ _ ↦ Subtype.ext <| funext fun k ↦ by
        dsimp only; by_cases hk : m * r ≤ k.val <;> simp [hk]
      left_inv := fun v ↦ funext fun j ↦ by simp
      right_inv := fun w ↦ Subtype.ext <| funext fun k ↦ by
        dsimp only
        by_cases hk : m * r ≤ k.val
        · rw [dite_eq_left hk]; exact congrArg w.1 (Fin.ext (by dsimp only; omega))
        · rw [dite_eq_right hk, w.2 k (by omega)] }
  rw [← e.finrank_eq, Module.finrank_fin_fun]

private lemma mem_parabolicSubgroup_iff_mapsTo_std {F : Type*} [Field F] {r N : ℕ}
    (g : Matrix.GeneralLinearGroup (Fin N) F) :
    g ∈ parabolicSubgroup F r N ↔
      ∀ v ∈ stdCoordSubspace F r N, g.1.mulVec v ∈ stdCoordSubspace F r N := by
  constructor
  · intro hg v hv i hi
    rw [Matrix.mulVec, dotProduct]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    by_cases hj : j.val < r
    · rw [hg i j hi hj, zero_mul]
    · rw [hv j (by omega), mul_zero]
  · intro h i j hi hj
    have hej : Pi.single j (1 : F) ∈ stdCoordSubspace F r N := fun k hk ↦ by
      rw [Pi.single_apply, ite_eq_right]; intro hkj; subst hkj; omega
    simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using h _ hej i hi

/-- Pure linear-algebraic classification of `(T, P)`-double cosets stabilized by all block
generators `g i`: any `u ∈ GL_N(F)` with `u⁻¹ * g i * u ∈ P` for all `i` must map the standard
`r`-plane onto one of the `m` coordinate blocks `blockCoordSubspace F r N i₀`, hence lies in the
double coset of `s i₀`. -/
private lemma parabolic_block_doubleCoset_exists {F : Type} [Field F] {r N m : ℕ}
    (hr : 1 ≤ r) (hrN : r ≤ N) (hm_le : m * r ≤ N) (hm_lt : N < (m + 1) * r)
    (T : Subgroup (Matrix.GeneralLinearGroup (Fin N) F))
    (g : Fin m → T)
    (hg_out : ∀ (i : Fin m) (v : Fin N → F) (k : Fin N),
      ¬ (i.val * r ≤ k.val ∧ k.val < (i.val + 1) * r) → ((g i).1.1.mulVec v) k = v k)
    (hg_in : ∀ (i : Fin m) (v : Fin N → F) (k : Fin N),
      (i.val * r ≤ k.val ∧ k.val < (i.val + 1) * r) →
        ((g i).1.1.mulVec v) k =
          ((g i).1.1.mulVec (fun j ↦
            if i.val * r ≤ j.val ∧ j.val < (i.val + 1) * r then v j else 0)) k)
    (hg_nofix : ∀ (i : Fin m) (v : Fin N → F),
      v ∈ blockCoordSubspace F r N i.val → v ≠ 0 → (g i).1.1.mulVec v ≠ v)
    (hg_irred : ∀ (i : Fin m) (U : Submodule F (Fin N → F)),
      U ≤ blockCoordSubspace F r N i.val →
      (∀ v ∈ U, (g i).1.1.mulVec v ∈ U) →
      (∃ v ∈ U, v ≠ 0) → U = blockCoordSubspace F r N i.val)
    (s : Fin m → Matrix.GeneralLinearGroup (Fin N) F)
    (hs_map : ∀ (i : Fin m) (v : Fin N → F),
      (s i).1.mulVec v ∈ blockCoordSubspace F r N i.val ↔ v ∈ stdCoordSubspace F r N)
    (u : Matrix.GeneralLinearGroup (Fin N) F)
    (hall : ∀ i : Fin m, u⁻¹ * (g i).1 * u ∈ parabolicSubgroup F r N) :
    ∃ i₀ : Fin m, DoubleCoset.mk T (parabolicSubgroup F r N) (s i₀) =
      DoubleCoset.mk T (parabolicSubgroup F r N) u := by
  classical
  let P := parabolicSubgroup F r N
  let V : Submodule F (Fin N → F) := Submodule.map (Matrix.toLin' u.1) (stdCoordSubspace F r N)
  have hV_inv : ∀ (i : Fin m) (v : Fin N → F), v ∈ V → (g i).1.1.mulVec v ∈ V := by
    rintro i _ ⟨v, hv, rfl⟩
    have hgi := (mem_parabolicSubgroup_iff_mapsTo_std _).mp (hall i) v hv
    refine ⟨(u⁻¹ * (g i).1 * u).1.mulVec v, hgi, ?_⟩
    change u.1.mulVec ((u⁻¹ * (g i).1 * u).1.mulVec v) = (g i).1.1.mulVec (u.1.mulVec v)
    simp only [Units.val_mul, Matrix.mulVec_mulVec, ← Matrix.mul_assoc,
      show u.1 * u⁻¹.1 = 1 from congrArg Units.val (mul_inv_cancel u), Matrix.one_mul]
  let Lu : (Fin N → F) ≃ₗ[F] (Fin N → F) :=
    LinearEquiv.ofLinearMap (Matrix.toLin' u.1) (Matrix.toLin' u⁻¹.1)
      (by rw [← Matrix.toLin'_mul,
            show u.1 * u⁻¹.1 = 1 from congrArg Units.val (mul_inv_cancel u), Matrix.toLin'_one])
      (by rw [← Matrix.toLin'_mul,
            show u⁻¹.1 * u.1 = 1 from congrArg Units.val (inv_mul_cancel u), Matrix.toLin'_one])
  have hV_dim : Module.finrank F V = r := by
    have h1 : Module.finrank F V = Module.finrank F (stdCoordSubspace F r N) :=
      LinearEquiv.finrank_eq (Lu.submoduleMap (stdCoordSubspace F r N)).symm
    rw [h1, finrank_stdCoordSubspace F hrN]
  have hnot_tail : ¬ V ≤ tailCoordSubspace F r m N := fun hle ↦ by
    have hdim := Submodule.finrank_mono hle
    rw [hV_dim, finrank_tailCoordSubspace F hm_le] at hdim
    rw [Nat.add_mul, one_mul] at hm_lt
    omega
  rw [IsConcreteLE.not_le_iff_exists] at hnot_tail
  rcases hnot_tail with ⟨v, hvV, hv_nt⟩
  have hex_k : ∃ k : Fin N, k.val < m * r ∧ v k ≠ 0 := by
    by_contra h0; push Not at h0; exact hv_nt h0
  rcases hex_k with ⟨k₀, hk₀_lt, hvk₀⟩
  let i₀ : Fin m := ⟨k₀.val / r, (Nat.div_lt_iff_lt_mul hr).mpr hk₀_lt⟩
  have hk₀_in : i₀.val * r ≤ k₀.val ∧ k₀.val < (i₀.val + 1) * r := by
    dsimp only [i₀]
    have hdiv := Nat.div_add_mod k₀.val r
    have hmod := Nat.mod_lt k₀.val hr
    have hcomm : k₀.val / r * r = r * (k₀.val / r) := Nat.mul_comm _ _
    rw [Nat.add_mul, one_mul]; omega
  let w : Fin N → F := (g i₀).1.1.mulVec v - v
  have hwV : w ∈ V := V.sub_mem (hV_inv i₀ v hvV) hvV
  have hwB : w ∈ blockCoordSubspace F r N i₀.val := fun k hk ↦ by
    simp [w, hg_out i₀ v k hk]
  have hw_ne : w ≠ 0 := by
    let v_blk : Fin N → F := fun j ↦
      if i₀.val * r ≤ j.val ∧ j.val < (i₀.val + 1) * r then v j else 0
    have hv_blk_mem : v_blk ∈ blockCoordSubspace F r N i₀.val := fun k hk ↦ by simp [v_blk, hk]
    have hv_blk_ne : v_blk ≠ 0 := fun h0 ↦
      hvk₀ (by simpa [v_blk, hk₀_in] using congrFun h0 k₀)
    have hne_blk := hg_nofix i₀ v_blk hv_blk_mem hv_blk_ne
    intro hw0; apply hne_blk; funext k
    by_cases hk : i₀.val * r ≤ k.val ∧ k.val < (i₀.val + 1) * r
    · have hwk := sub_eq_zero.mp (congrFun hw0 k)
      rw [hg_in i₀ v k hk] at hwk
      simpa [v_blk, hk] using hwk
    · rw [hg_out i₀ v_blk k hk]
  have hU_eq : V ⊓ blockCoordSubspace F r N i₀.val = blockCoordSubspace F r N i₀.val :=
    hg_irred i₀ (V ⊓ blockCoordSubspace F r N i₀.val) inf_le_right
      (fun x hx ↦ ⟨hV_inv i₀ x hx.1, fun k hk ↦ by rw [hg_out i₀ x k hk]; exact hx.2 k hk⟩)
      ⟨w, ⟨hwV, hwB⟩, hw_ne⟩
  have hB_le_V : blockCoordSubspace F r N i₀.val ≤ V := by rw [← hU_eq]; exact inf_le_left
  have hi₀_le : (i₀.val + 1) * r ≤ N := by have : i₀.val + 1 ≤ m := i₀.isLt; nlinarith
  have hV_eq_B : blockCoordSubspace F r N i₀.val = V :=
    Submodule.eq_of_le_of_finrank_eq hB_le_V (by rw [finrank_blockCoordSubspace F hi₀_le, hV_dim])
  have hmemP : (s i₀)⁻¹ * u ∈ P := by
    rw [mem_parabolicSubgroup_iff_mapsTo_std]
    intro x hx
    have hux : u.1.mulVec x ∈ V := ⟨x, hx, rfl⟩
    rw [← hV_eq_B] at hux
    have heq : (s i₀).1.mulVec (((s i₀)⁻¹ * u).1.mulVec x) = u.1.mulVec x := by
      simp only [Units.val_mul, Matrix.mulVec_mulVec, ← Matrix.mul_assoc,
        show (s i₀).1 * (s i₀)⁻¹.1 = 1 from congrArg Units.val (mul_inv_cancel (s i₀)),
        Matrix.one_mul]
    rw [← heq, hs_map i₀] at hux
    exact hux
  refine ⟨i₀, ?_⟩
  rw [DoubleCoset.eq]
  exact ⟨1, T.one_mem, (s i₀)⁻¹ * u, hmemP, by simp⟩

/-- Distinct coordinate-block representatives `s i` define pairwise distinct `(T, P)`-double
cosets. -/
private lemma parabolic_block_doubleCoset_injective {F : Type} [Field F] {r N m : ℕ}
    (hr : 1 ≤ r) (hrN : r ≤ N)
    (T : Subgroup (Matrix.GeneralLinearGroup (Fin N) F))
    (s : Fin m → Matrix.GeneralLinearGroup (Fin N) F)
    (hs_map : ∀ (i : Fin m) (v : Fin N → F),
      (s i).1.mulVec v ∈ blockCoordSubspace F r N i.val ↔ v ∈ stdCoordSubspace F r N)
    (hT_stab : ∀ (i : Fin m) (t : T), (s i)⁻¹ * t.1 * s i ∈ parabolicSubgroup F r N) :
    Function.Injective fun i : Fin m ↦ DoubleCoset.mk T (parabolicSubgroup F r N) (s i) := by
  classical
  let P := parabolicSubgroup F r N
  intro i j hij
  have hij' := hij.symm
  rw [DoubleCoset.eq] at hij'
  rcases hij' with ⟨t, ht, p, hp, htp⟩
  by_contra hne
  let e0 : Fin N → F := Pi.single ⟨0, by omega⟩ (1 : F)
  have he0_std : e0 ∈ stdCoordSubspace F r N := fun k hk ↦ by
    dsimp only [e0]; rw [Pi.single_apply, ite_eq_right]; intro h; subst h; simp at hk; omega
  have hsi_mem : (s i).1.mulVec e0 ∈ blockCoordSubspace F r N i.val := (hs_map i e0).mpr he0_std
  have hsi_ne : (s i).1.mulVec e0 ≠ 0 := fun h0 ↦ by
    have h1 : e0 = 0 := by
      calc e0 = (s i)⁻¹.1.mulVec ((s i).1.mulVec e0) := by
            rw [Matrix.mulVec_mulVec,
              show (s i)⁻¹.1 * (s i).1 = 1 from congrArg Units.val (inv_mul_cancel (s i)),
              Matrix.one_mulVec]
        _ = 0 := by rw [h0, Matrix.mulVec_zero]
    have := congrFun h1 ⟨0, by omega⟩
    simp [e0] at this
  have hsj_mem : (s i).1.mulVec e0 ∈ blockCoordSubspace F r N j.val := by
    have htsj : (s i).1.mulVec e0 = t.1.mulVec ((s j).1.mulVec (p.1.mulVec e0)) := by
      rw [htp]; simp [Units.val_mul, Matrix.mulVec_mulVec, Matrix.mul_assoc]
    have hp_std : p.1.mulVec e0 ∈ stdCoordSubspace F r N :=
      (mem_parabolicSubgroup_iff_mapsTo_std p).mp hp e0 he0_std
    have hT_sj : (s j)⁻¹ * t * s j ∈ P := hT_stab j ⟨t, ht⟩
    have hres_std : ((s j)⁻¹ * t * s j).1.mulVec (p.1.mulVec e0) ∈ stdCoordSubspace F r N :=
      (mem_parabolicSubgroup_iff_mapsTo_std _).mp hT_sj _ hp_std
    rw [htsj]
    have heq : t.1.mulVec ((s j).1.mulVec (p.1.mulVec e0)) =
        (s j).1.mulVec (((s j)⁻¹ * t * s j).1.mulVec (p.1.mulVec e0)) := by
      simp only [Units.val_mul, Matrix.mulVec_mulVec, ← Matrix.mul_assoc,
        show (s j).1 * (s j)⁻¹.1 = 1 from congrArg Units.val (mul_inv_cancel (s j)),
        Matrix.one_mul]
    rw [heq, hs_map j]; exact hres_std
  apply hsi_ne; funext k
  by_cases hk : i.val * r ≤ k.val ∧ k.val < (i.val + 1) * r
  · refine hsj_mem k ?_; rintro ⟨h1, h2⟩
    have hne_val : i.val ≠ j.val := fun h ↦ hne (Fin.ext h)
    rcases lt_or_gt_of_ne hne_val with hlt | hgt
    · have : (i.val + 1) * r ≤ j.val * r := Nat.mul_le_mul_right r hlt; omega
    · have : (j.val + 1) * r ≤ i.val * r := Nat.mul_le_mul_right r hgt; omega
  · exact hsi_mem k hk

/-- Helper combining `groupCohomology.map_comp` and `groupCohomology.map_congr` with opaque
homomorphism parameters to avoid unfolding non-exposed subgroup maps in module mode. -/
private lemma groupCohomology_map_comp_eq {k P K T : Type} [CommRing k]
    [Group P] [Group K] [Group T]
    {A : Rep k P} {B : Rep k K} {C : Rep k T}
    (f : K →* P) (g : T →* K) (h : T →* P)
    (φ : Rep.res f A ⟶ B) (ψ : Rep.res g B ⟶ C) (χ : Rep.res h A ⟶ C)
    (hfg : f.comp g = h)
    (hlin : ∀ x : A.V, (Rep.Hom.hom ψ) ((Rep.Hom.hom φ) x) = (Rep.Hom.hom χ) x)
    (d : ℕ) :
    groupCohomology.map f φ d ≫ groupCohomology.map g ψ d =
      groupCohomology.map h χ d := by
  rw [← groupCohomology.map_comp]
  exact groupCohomology.map_congr hfg (LinearMap.ext hlin) d

/-- When `K = ⊤`, corestriction from `K` to `T` agrees with restriction along the isomorphism
`t ↦ ⟨t, _⟩ : T →* K`. -/
private lemma corestriction_eq_map_of_eq_top {k T : Type} [CommRing k] [Group T] [Finite T]
    (K : Subgroup T) (hK : K = ⊤) (M : Rep k T) (d : ℕ) :
    TauCeti.groupCohomology.corestriction K M d =
      groupCohomology.map (A := Rep.res K.subtype M) (B := M)
        ({ toFun := fun t ↦ ⟨t, hK ▸ Subgroup.mem_top t⟩
           map_one' := rfl
           map_mul' := fun _ _ ↦ rfl } : T →* K)
        (Rep.ofHom ⟨LinearMap.id, fun _ ↦ rfl⟩) d := by
  subst hK
  let eTop : T →* (⊤ : Subgroup T) :=
    { toFun := fun t ↦ ⟨t, Subgroup.mem_top t⟩
      map_one' := rfl
      map_mul' := fun _ _ ↦ rfl }
  let φTop : Rep.res eTop (Rep.res (⊤ : Subgroup T).subtype M) ⟶ M :=
    Rep.ofHom ⟨LinearMap.id, fun _ ↦ rfl⟩
  have h1 := TauCeti.groupCohomology.map_subtype_id_comp_corestriction (⊤ : Subgroup T) M d
  rw [Subgroup.index_top, one_smul] at h1
  have hsec : eTop.comp (⊤ : Subgroup T).subtype = MonoidHom.id (⊤ : Subgroup T) := by
    ext x; rfl
  have h2 : groupCohomology.map eTop φTop d ≫
      groupCohomology.map (⊤ : Subgroup T).subtype (𝟙 (Rep.res (⊤ : Subgroup T).subtype M)) d =
      𝟙 _ :=
    (groupCohomology_map_comp_eq eTop (⊤ : Subgroup T).subtype (MonoidHom.id _)
      φTop (𝟙 _) (𝟙 _) hsec (fun _ ↦ rfl) d).trans (groupCohomology.map_id d)
  calc TauCeti.groupCohomology.corestriction (⊤ : Subgroup T) M d
      = 𝟙 _ ≫ TauCeti.groupCohomology.corestriction (⊤ : Subgroup T) M d :=
          (Category.id_comp _).symm
    _ = (groupCohomology.map eTop φTop d ≫
          groupCohomology.map (⊤ : Subgroup T).subtype (𝟙 _) d) ≫
          TauCeti.groupCohomology.corestriction (⊤ : Subgroup T) M d := by rw [h2]
    _ = groupCohomology.map eTop φTop d ≫
          (groupCohomology.map (⊤ : Subgroup T).subtype (𝟙 _) d ≫
            TauCeti.groupCohomology.corestriction (⊤ : Subgroup T) M d) := Category.assoc _ _ _
    _ = groupCohomology.map eTop φTop d := by rw [h1, Category.comp_id]

/-- When `s⁻¹ * t * s ∈ P` for all `t ∈ T` and `A` has trivial `G`-action, the Mackey summand at
`s` reduces to restriction along conjugation `t ↦ s⁻¹ * t * s : T →* P`. -/
private lemma mackeySummandMap_eq_conj_of_stab_gen {k G : Type} [CommRing k] [Group G] [Finite G]
    (P T : Subgroup G) (s : G) (hT_stab : ∀ t : T, s⁻¹ * t.1 * s ∈ P)
    (A : Rep k G) (hA : ∀ g : G, A.ρ g = 1) (d : ℕ) :
    groupCohomology.mackeySummandMap P T s A d =
      groupCohomology.map
        ({ toFun := fun t : T ↦ ⟨s⁻¹ * t.1 * s, hT_stab t⟩
           map_one' := Subtype.ext (by simp)
           map_mul' := fun a b ↦ Subtype.ext (by simp [mul_assoc]) } : T →* P)
        (Rep.ofHom ⟨LinearMap.id, fun _ ↦ by
          ext x
          change A.ρ _ x = A.ρ _ x
          rw [hA, hA]⟩) d := by
  let K : Subgroup T := (TauCeti.mackeySubgroup s P T).subgroupOf T
  have hK_top : K = ⊤ := by
    rw [eq_top_iff]; intro t _
    change t.1 ∈ TauCeti.mackeySubgroup s P T
    rw [TauCeti.mem_mackeySubgroup_iff]
    exact ⟨t.2, hT_stab t⟩
  let eTop : T →* K :=
    { toFun := fun t ↦ ⟨t, hK_top ▸ Subgroup.mem_top t⟩
      map_one' := rfl
      map_mul' := fun _ _ ↦ rfl }
  let φTop : Rep.res eTop (Rep.res K.subtype (Rep.res T.subtype A)) ⟶ Rep.res T.subtype A :=
    Rep.ofHom ⟨LinearMap.id, fun _ ↦ rfl⟩
  have hm : groupCohomology.mackeySummandMap P T s A d =
      groupCohomology.mackeyConjRes P T s A d ≫
        TauCeti.groupCohomology.corestriction K (Rep.res T.subtype A) d := by
    ext ξ; exact groupCohomology.mackeySummandMap_apply P T s A d ξ
  rw [hm, corestriction_eq_map_of_eq_top K hK_top (Rep.res T.subtype A) d,
    groupCohomology.mackeyConjRes_def]
  exact groupCohomology_map_comp_eq (TauCeti.mackeyToH s P T) eTop
    ({ toFun := fun t : T ↦ ⟨s⁻¹ * t.1 * s, hT_stab t⟩
       map_one' := Subtype.ext (by simp)
       map_mul' := fun a b ↦ Subtype.ext (by simp [mul_assoc]) } : T →* P)
    (Rep.mackeyConjIso P T s A).hom φTop
    (Rep.ofHom ⟨LinearMap.id, fun _ ↦ by
      ext x; change A.ρ _ x = A.ρ _ x; rw [hA, hA]⟩)
    (MonoidHom.ext fun t ↦ Subtype.ext (TauCeti.coe_mackeyToH_apply s P T (eTop t)))
    (fun x ↦ by
      change (Rep.Hom.hom φTop) ((Rep.Hom.hom (Rep.mackeyConjIso P T s A).hom) x) = x
      rw [Rep.mackeyConjIso_hom_hom_apply, hA s]; rfl) d

/-- Specialization of `mackeySummandMap_eq_conj_of_stab_gen` to the trivial representation. -/
private lemma mackeySummandMap_eq_conj_of_stab {k G : Type} [CommRing k] [Group G] [Finite G]
    (P T : Subgroup G) (s : G) (hT_stab : ∀ t : T, s⁻¹ * t.1 * s ∈ P) (d : ℕ)
    (ξ : groupCohomology (Rep.res P.subtype (Rep.trivial k G k)) d) :
    groupCohomology.mackeySummandMap P T s (Rep.trivial k G k) d ξ =
      groupCohomology.map
        ({ toFun := fun t : T ↦ ⟨s⁻¹ * t.1 * s, hT_stab t⟩
           map_one' := Subtype.ext (by simp)
           map_mul' := fun a b ↦ Subtype.ext (by simp [mul_assoc]) } : T →* P)
        (𝟙 (Rep.res T.subtype (Rep.trivial k G k))) d ξ := by
  have h1 := mackeySummandMap_eq_conj_of_stab_gen P T s hT_stab (Rep.trivial k G k)
    (fun _ ↦ rfl) d
  have h2 := groupCohomology.map_congr
    (A := Rep.res P.subtype (Rep.trivial k G k))
    (B := Rep.res T.subtype (Rep.trivial k G k))
    (f := ({ toFun := fun t : T ↦ ⟨s⁻¹ * t.1 * s, hT_stab t⟩
             map_one' := Subtype.ext (by simp)
             map_mul' := fun a b ↦ Subtype.ext (by simp [mul_assoc]) } : T →* P))
    (g := ({ toFun := fun t : T ↦ ⟨s⁻¹ * t.1 * s, hT_stab t⟩
             map_one' := Subtype.ext (by simp)
             map_mul' := fun a b ↦ Subtype.ext (by simp [mul_assoc]) } : T →* P))
    (φ := Rep.ofHom ⟨LinearMap.id, fun _ ↦ rfl⟩)
    (ψ := 𝟙 (Rep.res T.subtype (Rep.trivial k G k))) rfl rfl d
  exact ConcreteCategory.congr_hom (h1.trans h2) ξ

/-- **Exact Parabolic-Transfer Mackey Evaluation**: for a finite field `F`, prime `ℓ`, block size
`r ≥ 1`, `m = N / r` (so `m * r ≤ N < (m + 1) * r`), and an abelian subgroup `T ≤ GL_N(F)` whose
order-`ℓ` elements `g i` act irreducibly on block `i` and trivially elsewhere, together with
representatives `s i ∈ GL_N(F)` mapping `W_0` onto block `i` and stabilizing `T` inside
`s i · P · (s i)⁻¹`, the restriction of `cor_P^{GL_N}(ξ)` to `T` is the exact `m`-term sum over
the `m` coordinate blocks! -/
theorem res_parabolic_corestriction_eq_sum {F : Type} [Field F] [Finite F]
    (ℓ : ℕ) [Fact ℓ.Prime] {r N m : ℕ} (hr : 1 ≤ r) (hrN : r ≤ N)
    (hm_le : m * r ≤ N) (hm_lt : N < (m + 1) * r)
    (T : Subgroup (Matrix.GeneralLinearGroup (Fin N) F))
    (hT_comm : ∀ a b : T, a * b = b * a)
    (g : Fin m → T) (hg_pow : ∀ i : Fin m, (g i) ^ ℓ = 1)
    (hg_out : ∀ (i : Fin m) (v : Fin N → F) (k : Fin N),
      ¬ (i.val * r ≤ k.val ∧ k.val < (i.val + 1) * r) →
        ((g i).1.1.mulVec v) k = v k)
    (hg_in : ∀ (i : Fin m) (v : Fin N → F) (k : Fin N),
      (i.val * r ≤ k.val ∧ k.val < (i.val + 1) * r) →
        ((g i).1.1.mulVec v) k =
          ((g i).1.1.mulVec (fun j ↦
            if i.val * r ≤ j.val ∧ j.val < (i.val + 1) * r then v j else 0)) k)
    (hg_nofix : ∀ (i : Fin m) (v : Fin N → F),
      v ∈ blockCoordSubspace F r N i.val → v ≠ 0 → (g i).1.1.mulVec v ≠ v)
    (hg_irred : ∀ (i : Fin m) (U : Submodule F (Fin N → F)),
      U ≤ blockCoordSubspace F r N i.val →
      (∀ v ∈ U, (g i).1.1.mulVec v ∈ U) →
      (∃ v ∈ U, v ≠ 0) → U = blockCoordSubspace F r N i.val)
    (s : Fin m → Matrix.GeneralLinearGroup (Fin N) F)
    (hs_map : ∀ (i : Fin m) (v : Fin N → F),
      (s i).1.mulVec v ∈ blockCoordSubspace F r N i.val ↔ v ∈ stdCoordSubspace F r N)
    (hT_stab : ∀ (i : Fin m) (t : T),
      (s i)⁻¹ * t.1 * s i ∈ parabolicSubgroup F r N)
    (d : ℕ)
    (ξ : groupCohomology (Rep.res (parabolicSubgroup F r N).subtype
      (Rep.trivial (ZMod ℓ) (Matrix.GeneralLinearGroup (Fin N) F) (ZMod ℓ))) d) :
    let P := parabolicSubgroup F r N
    let A := Rep.trivial (ZMod ℓ) (Matrix.GeneralLinearGroup (Fin N) F) (ZMod ℓ)
    groupCohomology.map T.subtype (𝟙 (Rep.res T.subtype A)) d
        (TauCeti.groupCohomology.corestriction P A d ξ) =
      ∑ i : Fin m,
        groupCohomology.map
          ({ toFun := fun t : T ↦ ⟨(s i)⁻¹ * t.1 * s i, hT_stab i t⟩
             map_one' := Subtype.ext (by simp)
             map_mul' := fun a b ↦ Subtype.ext (by simp [mul_assoc]) } : T →* P)
          (𝟙 (Rep.res T.subtype A)) d ξ := by
  classical
  intro P A
  let : CommGroup T := { (inferInstance : Group T) with mul_comm := hT_comm }
  let : Fintype (DoubleCoset.Quotient (T : Set (Matrix.GeneralLinearGroup (Fin N) F))
      (P : Set (Matrix.GeneralLinearGroup (Fin N) F))) := Fintype.ofFinite _
  have hmack := ConcreteCategory.congr_hom
    (groupCohomology.corestriction_comp_res_eq_sum_mackeySummandMap_out P T A d) ξ
  simp only [ConcreteCategory.comp_apply, ModuleCat.hom_sum, LinearMap.sum_apply] at hmack
  rw [hmack]
  have hvanish : ∀ (D : DoubleCoset.Quotient (T : Set (Matrix.GeneralLinearGroup (Fin N) F))
      (P : Set (Matrix.GeneralLinearGroup (Fin N) F))),
      (∀ i : Fin m, DoubleCoset.mk T P (s i) ≠ D) →
      groupCohomology.mackeySummandMap P T D.out A d ξ = 0 := by
    intro D hnot
    let Ku : Subgroup T := (TauCeti.mackeySubgroup D.out P T).subgroupOf T
    suffices hmiss : ∃ i : Fin m, g i ∉ Ku by
      rcases hmiss with ⟨i, hi⟩
      rw [groupCohomology.mackeySummandMap_apply]
      exact ConcreteCategory.congr_hom
        (corestriction_eq_zero_of_exists_prime_order ℓ Ku (g i) hi (hg_pow i) d) _
    by_contra hall; push Not at hall
    have hallP : ∀ i : Fin m, D.out⁻¹ * (g i).1 * D.out ∈ P := fun i ↦ by
      have hi : (g i).1 ∈ TauCeti.mackeySubgroup D.out P T := hall i
      exact (TauCeti.mem_mackeySubgroup_iff.mp hi).2
    obtain ⟨i₀, hi₀⟩ := parabolic_block_doubleCoset_exists hr hrN hm_le hm_lt T g hg_out hg_in
      hg_nofix hg_irred s hs_map D.out hallP
    exact hnot i₀ (hi₀.trans (DoubleCoset.out_eq' D))
  have hD_inj : Function.Injective fun i : Fin m ↦ DoubleCoset.mk T P (s i) :=
    parabolic_block_doubleCoset_injective hr hrN T s hs_map hT_stab
  have hsum_img : ∑ D : DoubleCoset.Quotient (T : Set (Matrix.GeneralLinearGroup (Fin N) F))
      (P : Set (Matrix.GeneralLinearGroup (Fin N) F)),
      groupCohomology.mackeySummandMap P T D.out A d ξ =
      ∑ i : Fin m, groupCohomology.mackeySummandMap P T (s i) A d ξ := by
    let img := Finset.univ.image fun i : Fin m ↦ DoubleCoset.mk T P (s i)
    rw [← Finset.sum_subset (Finset.subset_univ img) (fun D _ hD ↦ by
      refine hvanish D fun i hi ↦ hD (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, hi⟩))]
    rw [Finset.sum_image (fun i _ j _ hij ↦ hD_inj hij)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hmk_eq : DoubleCoset.mk T P (DoubleCoset.mk T P (s i)).out =
        DoubleCoset.mk T P (s i) :=
      DoubleCoset.out_eq' _
    exact ConcreteCategory.congr_hom (groupCohomology.mackeySummandMap_eq_of_mk_eq P T hmk_eq A d) ξ
  rw [hsum_img]
  exact Finset.sum_congr rfl fun i _ ↦
    mackeySummandMap_eq_conj_of_stab P T (s i) (hT_stab i) d ξ

end ParabolicTransfer

/-! ### 3. Inner Conjugation on `CohomologyRing` and Block-DFT Wreath Detection -/

section DftWreathDetection

/-- Inner conjugation acts trivially on `CohomologyRing k G`, so conjugate homomorphisms
`f₂ x = g⁻¹ * f₁ x * g` induce identical `k`-algebra maps on `CohomologyRing`. -/
theorem cohomologyRingMap_eq_of_conj {k G H : Type} [CommRing k] [Group G] [Group H]
    {f₁ f₂ : H →* G} (g : G) (hconj : ∀ x : H, f₂ x = g⁻¹ * f₁ x * g) :
    groupCohomology.cohomologyRingMap (k := k) f₂ =
      groupCohomology.cohomologyRingMap (k := k) f₁ := by
  apply DirectSum.algHom_ext
  intro n α
  rw [groupCohomology.cohomologyRingMap_of, groupCohomology.cohomologyRingMap_of]
  congr 1
  have hmap := groupCohomology.map_eq_of_conj (k := k)
    (A := Rep.trivial k G k) (B := Rep.trivial k H k)
    (f := f₁) (f' := f₂) (φ := 𝟙 _) (φ' := 𝟙 _) g hconj (fun _ ↦ rfl) n
  exact ConcreteCategory.congr_hom hmap α

/-- **One-Step Wreath Detection via Ambient Diagonal Conjugation**: if `ι : CyclicWreath G ℓ →* Γ`
maps `wreathDiagHom G ℓ` to a homomorphism conjugate in `Γ` to a map factoring through
`ι ∘ wreathBaseIncl G ℓ`, then `res_{Base}(y) = 0` alone forces `res_W(y) = 0` in
`CohomologyRing (ZMod ℓ) Γ`! -/
theorem wreath_step_detection_of_diag_conj {G Γ : Type} [Group G] [Finite G] [Group Γ]
    (ℓ : ℕ) [Fact ℓ.Prime] (ι : CyclicWreath G ℓ →* Γ)
    (V : Γ) (ψ : G × CyclicGrp ℓ →* (ZMod ℓ → G))
    (hconj : ∀ x : G × CyclicGrp ℓ,
      ι (wreathDiagHom G ℓ x) = V⁻¹ * ι (wreathBaseIncl G ℓ (ψ x)) * V)
    (y : groupCohomology.CohomologyRing (ZMod ℓ) Γ)
    (hB : groupCohomology.cohomologyRingMap (k := ZMod ℓ) (ι.comp (wreathBaseIncl G ℓ)) y = 0) :
    groupCohomology.cohomologyRingMap (k := ZMod ℓ) ι y = 0 := by
  apply nakaoka_wreath_detection_ring G ℓ
  · rw [← AlgHom.comp_apply, ← groupCohomology.cohomologyRingMap_comp]; exact hB
  · rw [← AlgHom.comp_apply, ← groupCohomology.cohomologyRingMap_comp]
    have hceq := cohomologyRingMap_eq_of_conj (k := ZMod ℓ)
      (f₁ := (ι.comp (wreathBaseIncl G ℓ)).comp ψ) (f₂ := ι.comp (wreathDiagHom G ℓ)) V hconj
    rw [hceq, groupCohomology.cohomologyRingMap_comp, AlgHom.comp_apply, hB, map_zero]

/-- Explicit `ℓ × ℓ` block Vandermonde / DFT matrix in `GL (ZMod ℓ × Fin d) R` for an invertible
`ℓ : R` and an `ℓ`-th root of unity `ζ : Rˣ` with vanishing nontrivial geometric sums. -/
def dftBlockMatrix {R : Type*} [CommRing R] (ℓ d : ℕ) [NeZero ℓ]
    (ζ : Rˣ) (hζ_pow : ζ ^ ℓ = 1) (hℓ_unit : IsUnit (ℓ : R))
    (hsum : ∀ a : ZMod ℓ, a ≠ 0 → ∑ b : ZMod ℓ, (ζ : R) ^ (a.val * b.val) = 0) :
    Matrix.GeneralLinearGroup (ZMod ℓ × Fin d) R :=
  let invℓ : R := ((hℓ_unit.unit⁻¹ : Rˣ) : R)
  let ζinv : R := ((ζ⁻¹ : Rˣ) : R)
  have hinvℓ : invℓ * (ℓ : R) = 1 := by
    simp [invℓ]
  have hζ_val_pow : (ζ : R) ^ ℓ = 1 := by
    rw [← Units.val_pow_eq_pow_val, hζ_pow, Units.val_one]
  have hpow_zmod : ∀ (n m : ℕ), n % ℓ = m % ℓ → (ζ : R) ^ n = (ζ : R) ^ m := fun n m hnm ↦ by
    have h1 : (ζ : R) ^ n = (ζ : R) ^ (n % ℓ) := by
      conv_lhs => rw [← Nat.div_add_mod n ℓ]
      rw [pow_add, pow_mul, hζ_val_pow, one_pow, one_mul]
    have h2 : (ζ : R) ^ m = (ζ : R) ^ (m % ℓ) := by
      conv_lhs => rw [← Nat.div_add_mod m ℓ]
      rw [pow_add, pow_mul, hζ_val_pow, one_pow, one_mul]
    rw [h1, h2, hnm]
  have hpow_inv : ∀ (k : ℕ), ζinv ^ k * (ζ : R) ^ k = 1 := fun k ↦ by
    rw [← mul_pow, show ζinv * (ζ : R) = 1 from congrArg Units.val (inv_mul_cancel ζ), one_pow]
  have horth : ∀ (a b : ZMod ℓ),
      invℓ * ∑ k : ZMod ℓ, (ζ : R) ^ (a.val * k.val) * ζinv ^ (k.val * b.val) =
        if a = b then 1 else 0 := fun a b ↦ by
    by_cases hab : a = b
    · subst hab
      rw [ite_eq_left rfl]
      have hterm : ∀ k : ZMod ℓ, (ζ : R) ^ (a.val * k.val) * ζinv ^ (k.val * a.val) = 1 :=
        fun k ↦ by rw [mul_comm k.val a.val, mul_comm, hpow_inv]
      rw [Finset.sum_congr rfl fun k _ ↦ hterm k, Finset.sum_const, Finset.card_univ,
        ZMod.card ℓ, nsmul_eq_mul, mul_one, hinvℓ]
    · rw [ite_eq_right hab]
      have hne : a - b ≠ 0 := sub_ne_zero.mpr hab
      have hterm : ∀ k : ZMod ℓ,
          (ζ : R) ^ (a.val * k.val) * ζinv ^ (k.val * b.val) =
            (ζ : R) ^ ((a - b).val * k.val) := fun k ↦ by
        have hmul : (ζ : R) ^ ((a - b).val * k.val) * (ζ : R) ^ (k.val * b.val) =
            (ζ : R) ^ (a.val * k.val) := by
          rw [← pow_add]
          apply hpow_zmod
          have hz : (((a - b).val * k.val + k.val * b.val : ℕ) : ZMod ℓ) =
              ((a.val * k.val : ℕ) : ZMod ℓ) := by
            push_cast
            simp only [ZMod.natCast_zmod_val]
            ring
          exact (ZMod.natCast_eq_natCast_iff' _ _ _).mp hz
        calc (ζ : R) ^ (a.val * k.val) * ζinv ^ (k.val * b.val)
            = ((ζ : R) ^ ((a - b).val * k.val) * (ζ : R) ^ (k.val * b.val)) *
                ζinv ^ (k.val * b.val) := by rw [hmul]
          _ = (ζ : R) ^ ((a - b).val * k.val) *
                (ζinv ^ (k.val * b.val) * (ζ : R) ^ (k.val * b.val)) := by ring
          _ = (ζ : R) ^ ((a - b).val * k.val) := by rw [hpow_inv, mul_one]
      rw [Finset.sum_congr rfl fun k _ ↦ hterm k, hsum (a - b) hne, mul_zero]
  { val := Matrix.of fun p q ↦ if p.2 = q.2 then (ζ : R) ^ (p.1.val * q.1.val) else 0
    inv := Matrix.of fun p q ↦ if p.2 = q.2 then invℓ * ζinv ^ (p.1.val * q.1.val) else 0
    val_inv := by
      ext ⟨a, i⟩ ⟨b, j⟩
      rw [Matrix.mul_apply, Matrix.one_apply, Fintype.sum_prod_type]
      simp only [Matrix.of_apply]
      by_cases hij : i = j
      · subst hij
        have hinner : ∀ k : ZMod ℓ, ∑ l : Fin d,
            (if i = l then (ζ : R) ^ (a.val * k.val) else 0) *
            (if l = i then invℓ * ζinv ^ (k.val * b.val) else 0) =
            invℓ * ((ζ : R) ^ (a.val * k.val) * ζinv ^ (k.val * b.val)) := fun k ↦ by
          rw [Finset.sum_eq_single i]
          · simp; ring
          · intro l _ hli; simp [hli.symm]
          · intro h; exact absurd (Finset.mem_univ i) h
        rw [Finset.sum_congr rfl fun k _ ↦ hinner k, ← Finset.mul_sum, horth a b]
        by_cases hab : a = b <;> simp [hab]
      · rw [ite_eq_right (fun h ↦ hij (congrArg Prod.snd h))]
        refine Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun l _ ↦ ?_
        by_cases hil : i = l
        · subst hil; simp [hij]
        · simp [hil]
    inv_val := by
      ext ⟨a, i⟩ ⟨b, j⟩
      rw [Matrix.mul_apply, Matrix.one_apply, Fintype.sum_prod_type]
      simp only [Matrix.of_apply]
      by_cases hij : i = j
      · subst hij
        have hinner : ∀ k : ZMod ℓ, ∑ l : Fin d,
            (if i = l then invℓ * ζinv ^ (a.val * k.val) else 0) *
            (if l = i then (ζ : R) ^ (k.val * b.val) else 0) =
            invℓ * ((ζ : R) ^ (b.val * k.val) * ζinv ^ (k.val * a.val)) := fun k ↦ by
          rw [Finset.sum_eq_single i]
          · simp [mul_comm b.val k.val, mul_comm a.val k.val]; ring
          · intro l _ hli; simp [hli.symm]
          · intro h; exact absurd (Finset.mem_univ i) h
        rw [Finset.sum_congr rfl fun k _ ↦ hinner k, ← Finset.mul_sum, horth b a]
        by_cases hab : a = b <;> simp [hab, eq_comm]
      · rw [ite_eq_right (fun h ↦ hij (congrArg Prod.snd h))]
        refine Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun l _ ↦ ?_
        by_cases hil : i = l
        · subst hil; simp [hij]
        · simp [hil] }

/-- **Block-DFT Conjugation of Diagonal × Cyclic Shift into Block-Diagonal**:
for any `g : Matrix (Fin d) (Fin d) R` and `c : ZMod ℓ`, conjugating the block-monomial matrix
`(a, i), (b, j) ↦ if a = b + c then g i j else 0` by `V = dftBlockMatrix ℓ d ζ ...` yields the
exact block-diagonal matrix `blockDiag (fun a : ZMod ℓ ↦ (ζ : R) ^ (a.val * c.val) • g)`! -/
theorem dftBlockMatrix_conj_diag_shift {R : Type*} [CommRing R] (ℓ d : ℕ) [NeZero ℓ]
    (ζ : Rˣ) (hζ_pow : ζ ^ ℓ = 1) (hℓ_unit : IsUnit (ℓ : R))
    (hsum : ∀ a : ZMod ℓ, a ≠ 0 → ∑ b : ZMod ℓ, (ζ : R) ^ (a.val * b.val) = 0)
    (g : Matrix (Fin d) (Fin d) R) (c : ZMod ℓ) :
    let V := dftBlockMatrix ℓ d ζ hζ_pow hℓ_unit hsum
    let D : Matrix (ZMod ℓ × Fin d) (ZMod ℓ × Fin d) R :=
      fun p q ↦ if p.1 = q.1 + c then g p.2 q.2 else 0
    V.1 * D * V⁻¹.1 = fun p q ↦
      if p.1 = q.1 then (ζ : R) ^ (p.1.val * c.val) * g p.2 q.2 else 0 := by
  intro V D
  let invℓ : R := ((hℓ_unit.unit⁻¹ : Rˣ) : R)
  let ζinv : R := ((ζ⁻¹ : Rˣ) : R)
  have hinvℓ : invℓ * (ℓ : R) = 1 := by
    simp [invℓ]
  have hζ_val_pow : (ζ : R) ^ ℓ = 1 := by
    rw [← Units.val_pow_eq_pow_val, hζ_pow, Units.val_one]
  have hpow_zmod : ∀ (n m : ℕ), n % ℓ = m % ℓ → (ζ : R) ^ n = (ζ : R) ^ m := fun n m hnm ↦ by
    have h1 : (ζ : R) ^ n = (ζ : R) ^ (n % ℓ) := by
      conv_lhs => rw [← Nat.div_add_mod n ℓ]
      rw [pow_add, pow_mul, hζ_val_pow, one_pow, one_mul]
    have h2 : (ζ : R) ^ m = (ζ : R) ^ (m % ℓ) := by
      conv_lhs => rw [← Nat.div_add_mod m ℓ]
      rw [pow_add, pow_mul, hζ_val_pow, one_pow, one_mul]
    rw [h1, h2, hnm]
  have hpow_inv : ∀ (k : ℕ), ζinv ^ k * (ζ : R) ^ k = 1 := fun k ↦ by
    rw [← mul_pow, show ζinv * (ζ : R) = 1 from congrArg Units.val (inv_mul_cancel ζ), one_pow]
  -- First compute `(V * D) (a, i) (k, j) = ζ^{a * (k + c)} * g i j`:
  have hVD : ∀ (a k : ZMod ℓ) (i j : Fin d),
      (V.1 * D) (a, i) (k, j) = (ζ : R) ^ (a.val * (k + c).val) * g i j := fun a k i j ↦ by
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single (k + c)]
    · rw [Finset.sum_eq_single i]
      · simp [V, D, dftBlockMatrix]
      · intro l _ hli; simp [V, dftBlockMatrix, hli.symm]
      · intro h; exact absurd (Finset.mem_univ i) h
    · intro b _ hne
      refine Finset.sum_eq_zero fun l _ ↦ ?_
      simp [D, hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  ext ⟨a, i⟩ ⟨b, j⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  have hinner : ∀ k : ZMod ℓ, ∑ l : Fin d, (V.1 * D) (a, i) (k, l) * V⁻¹.1 (k, l) (b, j) =
      (ζ : R) ^ (a.val * c.val) * g i j *
        (invℓ * ((ζ : R) ^ (a.val * k.val) * ζinv ^ (k.val * b.val))) := fun k ↦ by
    rw [Finset.sum_eq_single j]
    · rw [hVD a k i j]
      change (ζ : R) ^ (a.val * (k + c).val) * g i j *
        (if j = j then invℓ * ζinv ^ (k.val * b.val) else 0) = _
      rw [ite_eq_left rfl]
      have hsplit : (ζ : R) ^ (a.val * (k + c).val) =
          (ζ : R) ^ (a.val * c.val) * (ζ : R) ^ (a.val * k.val) := by
        rw [← pow_add]
        apply hpow_zmod
        have hz : ((a.val * (k + c).val : ℕ) : ZMod ℓ) =
            ((a.val * c.val + a.val * k.val : ℕ) : ZMod ℓ) := by
          push_cast; simp only [ZMod.natCast_zmod_val]; ring
        exact (ZMod.natCast_eq_natCast_iff' _ _ _).mp hz
      rw [hsplit]; ring
    · intro l _ hlj; change _ * (if l = j then _ else 0) = 0; rw [ite_eq_right hlj, mul_zero]
    · intro h; exact absurd (Finset.mem_univ j) h
  rw [Finset.sum_congr rfl fun k _ ↦ hinner k, ← Finset.mul_sum, ← Finset.mul_sum]
  by_cases hab : a = b
  · subst hab
    rw [ite_eq_left rfl]
    have h1 : ∀ k : ZMod ℓ, (ζ : R) ^ (a.val * k.val) * ζinv ^ (k.val * a.val) = 1 :=
      fun k ↦ by rw [mul_comm k.val a.val, mul_comm, hpow_inv]
    rw [Finset.sum_congr rfl fun k _ ↦ h1 k, Finset.sum_const, Finset.card_univ, ZMod.card ℓ,
      nsmul_eq_mul, mul_one, hinvℓ, mul_one]
  · rw [ite_eq_right hab]
    have hne : a - b ≠ 0 := sub_ne_zero.mpr hab
    have hterm : ∀ k : ZMod ℓ,
        (ζ : R) ^ (a.val * k.val) * ζinv ^ (k.val * b.val) =
          (ζ : R) ^ ((a - b).val * k.val) := fun k ↦ by
      have hmul : (ζ : R) ^ ((a - b).val * k.val) * (ζ : R) ^ (k.val * b.val) =
          (ζ : R) ^ (a.val * k.val) := by
        rw [← pow_add]
        apply hpow_zmod
        have hz : (((a - b).val * k.val + k.val * b.val : ℕ) : ZMod ℓ) =
            ((a.val * k.val : ℕ) : ZMod ℓ) := by
          push_cast; simp only [ZMod.natCast_zmod_val]; ring
        exact (ZMod.natCast_eq_natCast_iff' _ _ _).mp hz
      calc (ζ : R) ^ (a.val * k.val) * ζinv ^ (k.val * b.val)
          = ((ζ : R) ^ ((a - b).val * k.val) * (ζ : R) ^ (k.val * b.val)) *
              ζinv ^ (k.val * b.val) := by rw [hmul]
        _ = (ζ : R) ^ ((a - b).val * k.val) *
              (ζinv ^ (k.val * b.val) * (ζ : R) ^ (k.val * b.val)) := by ring
        _ = (ζ : R) ^ ((a - b).val * k.val) := by rw [hpow_inv, mul_one]
    rw [Finset.sum_congr rfl fun k _ ↦ hterm k, hsum (a - b) hne, mul_zero, mul_zero]

end DftWreathDetection

end PaperLib.Algebra.KTheory.QuillenFiniteField

