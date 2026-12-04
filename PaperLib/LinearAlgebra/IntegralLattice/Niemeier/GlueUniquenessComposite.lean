/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.LinearAlgebra.IntegralLattice.Rank24.Niemeier
import PaperLib.LinearAlgebra.IntegralLattice.Niemeier.GlueUniquenessMedium
import Mathlib.Data.ZMod.Basic
import Mathlib.InformationTheory.Hamming
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.LinearAlgebra.FiniteBilinearModule.Orthogonal.Complement

/-!
# Glue-Code Uniqueness for `A₅⁴ D₄`, `A₃⁸`, and All Five Medium-Large Niemeier Types

This module proves unconditionally, under standard Lean axioms, that for the two composite-modulus
medium-large rootful Niemeier root systems `A₅⁴ D₄` and `A₃⁸`
(`TauCeti.RootfulNiemeierType.a5FourthD4` and `.a3Eighth`), every Lagrangian root-free glue
subgroup `H` of `r.glueModule` produces a glued lattice isometric to `r.lattice`, and combines
these with `GlueUniquenessMedium` into a single theorem covering all five medium-large types
`A₇² D₅²`, `A₆⁴`, `A₅⁴ D₄`, `A₄⁶`, and `A₃⁸`.

## Main results

* `PaperLib.NiemeierClassification.nonempty_isometry_gluedLattice_a5FourthD4`
* `PaperLib.NiemeierClassification.nonempty_isometry_gluedLattice_a3Eighth`
* `PaperLib.NiemeierClassification.nonempty_isometry_gluedLattice_of_isMedium`
-/

public section

namespace PaperLib.NiemeierClassification

open TauCeti TauCeti.DynkinType TauCeti.IntegralLattice

/-! ### Local cardinality, permutation, and glue-module helpers -/

private theorem natCard_of_isLagrangian (r : RootfulNiemeierType)
    {H : AddSubgroup r.glueModule} (hH : r.glueModule.IsLagrangian H) :
    Nat.card H = r.glueOrder :=
  Nat.pow_left_injective (by decide : 2 ≠ 0) <| by
    dsimp only
    rw [FiniteBilinearModule.IsLagrangian.card_sq _ hH.toFiniteBilinearModule
      (isNondegenerate_pi_glueAlphabet _ _), r.glueOrder_sq_eq_natCard_glueModule]

private theorem addSubgroup_eq_of_le_of_natCard_eq {G : Type*} [AddCommGroup G] [Finite G]
    {K H : AddSubgroup G} (hle : K ≤ H) (hcard : Nat.card K = Nat.card H) : K = H := by
  have : Fintype G := Fintype.ofFinite G; classical
  exact SetLike.coe_injective <| Set.Finite.eq_of_subset_of_card_le (Set.toFinite _) hle
    (by simpa [Nat.card_eq_fintype_card] using hcard.ge)

private theorem exists_int_two_mul_eq_sum_glueMinimum {ι : Type*} [Fintype ι]
    {t : ι → DynkinType} {ht : ∀ i, (t i).IsSimplyLaced}
    {w : FiniteQuadraticModule.pi fun i ↦ (t i).glueAlphabet (ht i)}
    (hq : (FiniteQuadraticModule.pi fun i ↦ (t i).glueAlphabet (ht i)).quadratic w = 0) :
    ∃ k : ℤ, ∑ i, (t i).glueMinimum (ht i) (w i) = 2 * (k : ℚ) := by
  rw [quadratic_pi_glueAlphabet_eq_sum_glueMinimum_div_two, AddCircle.coe_eq_zero_iff] at hq
  obtain ⟨k, hk⟩ := hq; simp only [zsmul_eq_mul, mul_one] at hk; exact ⟨k, by linarith⟩

private theorem units_smul_units_smul {G : Type*} [AddCommGroup G] (u : ℤˣ) (x : G) :
    u • u • x = x := by rcases Int.units_eq_one_or u with rfl | rfl <;> simp

private theorem hammingNorm_comp_perm {α : Type*} [Zero α] [DecidableEq α] {m : ℕ}
    (σ : Equiv.Perm (Fin m)) (x : Fin m → α) : hammingNorm (fun i ↦ x (σ i)) = hammingNorm x :=
  Finset.card_bij (fun i _ ↦ σ i) (fun i hi ↦ by simpa using hi)
    (fun _ _ _ _ h ↦ σ.injective h) fun j hj ↦ ⟨σ.symm j, by simpa using hj, by simp⟩

private theorem ofEq_self {A : FiniteQuadraticModule} (h : A = A) (x : A) :
    FiniteQuadraticModule.Isometry.ofEq h x = x := by
  rw [FiniteQuadraticModule.Isometry.ofEq_rfl]; rfl

private theorem ofEq_heq {A B : FiniteQuadraticModule} (h : A = B) (x : A) :
    HEq (FiniteQuadraticModule.Isometry.ofEq h x) x := by
  cases h; rw [FiniteQuadraticModule.Isometry.ofEq_rfl]; exact HEq.rfl

private noncomputable def gluedLattice_isometry_of_subgroup_eq {m : ℕ} {t : Fin m → DynkinType}
    {ht : ∀ i, (t i).IsSimplyLaced} (hv : ∀ i, (t i).Valid)
    {H K : AddSubgroup (FiniteQuadraticModule.pi fun i ↦ (t i).glueAlphabet (ht i))}
    (hH : (FiniteQuadraticModule.pi fun i ↦ (t i).glueAlphabet (ht i)).IsIsotropic H)
    (hK : (FiniteQuadraticModule.pi fun i ↦ (t i).glueAlphabet (ht i)).IsIsotropic K)
    (heq : H = K) : Isometry (gluedLattice t ht hv H hH) (gluedLattice t ht hv K hK) := by
  subst heq; exact Isometry.refl _

private def permTail {k : ℕ} (p : Equiv.Perm (Fin k)) : Equiv.Perm (Fin (k + k)) where
  toFun i := if h : i.1 < k then i else Fin.natAdd k (p ⟨i.1 - k, by omega⟩)
  invFun i := if h : i.1 < k then i else Fin.natAdd k (p.symm ⟨i.1 - k, by omega⟩)
  left_inv i := by
    dsimp only; split_ifs with h1 h2; · rfl
    · simp [Fin.natAdd] at h2
    · ext; simp [Fin.natAdd]; omega
  right_inv i := by
    dsimp only; split_ifs with h1 h2; · rfl
    · simp [Fin.natAdd] at h2
    · ext; simp [Fin.natAdd]; omega

private theorem permTail_symm_castLE {k : ℕ} (p : Equiv.Perm (Fin k)) (j : Fin k) :
    (permTail p).symm (Fin.castLE (by omega) j) = Fin.castLE (by omega) j := by
  change (if h : j.1 < k then Fin.castLE _ j else _) = _; simp [j.2]

private theorem permTail_symm_natAdd {k : ℕ} (p : Equiv.Perm (Fin k)) (j : Fin k) :
    (permTail p).symm (Fin.natAdd k j) = Fin.natAdd k (p.symm j) := by
  change (if h : (Fin.natAdd k j).1 < k then _ else _) = _
  simp only [Fin.val_natAdd, dite_eq_right (show ¬(k + j.1 < k) by omega),
    Nat.add_sub_cancel_left, Fin.eta]

/-! ### Case 3: `A₅⁴ D₄` (`a5FourthD4`) -/

private def zmod6EquivProd : ZMod 6 ≃+ ZMod 3 × ZMod 2 where
  toFun a := (ZMod.castHom (by decide : 3 ∣ 6) (ZMod 3) a,
    ZMod.castHom (by decide : 2 ∣ 6) (ZMod 2) a)
  invFun p := 4 * (p.1.val : ZMod 6) + 3 * (p.2.val : ZMod 6)
  left_inv := by decide
  right_inv := by decide
  map_add' := by decide

private theorem a5FourthD4_tetracode_unique (K : AddSubgroup (Fin 4 → ZMod 3))
    (hcard : Nat.card K = 9) (hwt : ∀ x ∈ K, x ≠ 0 → 3 ≤ hammingNorm x) :
    ∃ (u : Fin 4 → ℤˣ) (σ : Equiv.Perm (Fin 4)),
      ![(2 : ZMod 3), 0, 2, 1] ∈ K.map (signedPermAddEquiv (n := 2) u σ).toAddMonoidHom ∧
      ![(0 : ZMod 3), 2, 2, 2] ∈ K.map (signedPermAddEquiv (n := 2) u σ).toAddMonoidHom := by
  obtain ⟨σ₀, v, hvK, hv_sys⟩ :=
    systematic_basis_zmod (by decide : Nat.Prime 3) (by decide : 2 ≤ 4) K (by norm_num [hcard])
  let K₁ := K.map (signedPermAddEquiv (n := 2) (fun _ ↦ 1) σ₀.symm).toAddMonoidHom
  let r₀ : Fin 4 → ZMod 3 := fun j ↦ v 0 (σ₀ j)
  let r₁ : Fin 4 → ZMod 3 := fun j ↦ v 1 (σ₀ j)
  have hr₀ : r₀ ∈ K₁ := ⟨v 0, hvK 0, by ext j; simp [signedPermAddEquiv_apply, r₀]⟩
  have hr₁ : r₁ ∈ K₁ := ⟨v 1, hvK 1, by ext j; simp [signedPermAddEquiv_apply, r₁]⟩
  have hwt₁ : ∀ x ∈ K₁, x ≠ 0 → 3 ≤ hammingNorm x := by
    rintro _ ⟨x, hx, rfl⟩ hx0
    have hfun : (signedPermAddEquiv (n := 2) (fun _ ↦ 1) σ₀.symm x : Fin 4 → ZMod 3) =
        fun j ↦ x (σ₀ j) := funext fun j ↦ by simp [signedPermAddEquiv_apply]
    have hn : hammingNorm (signedPermAddEquiv (n := 2) (fun _ ↦ 1) σ₀.symm x) =
        hammingNorm x := hfun ▸ hammingNorm_comp_perm σ₀ x
    exact hn ▸ hwt x hx fun h ↦ hx0 (by rw [h, map_zero])
  have hnz : ∀ (x : Fin 4 → ZMod 3) (i j : Fin 4), x ∈ K₁ → x ≠ 0 → i ≠ j →
      x i = 0 → x j ≠ 0 := fun x i j hx hx0 hij hi hj ↦ by
    have hsub : (Finset.univ.filter fun l : Fin 4 ↦ x l ≠ 0) ⊆ (Finset.univ.erase i).erase j := by
      intro l hl; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl
      simp only [Finset.mem_erase, Finset.mem_univ, and_true]
      exact ⟨fun h ↦ hl (h ▸ hj), fun h ↦ hl (h ▸ hi)⟩
    have hle := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ _⟩),
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin] at hle
    have h3 := hwt₁ x hx hx0; rw [hammingNorm] at h3; omega
  have hr00 : r₀ 0 = 1 := hv_sys 0 0; have hr01 : r₀ 1 = 0 := hv_sys 0 1
  have hr10 : r₁ 0 = 0 := hv_sys 1 0; have hr11 : r₁ 1 = 1 := hv_sys 1 1
  have hr0ne : r₀ ≠ 0 := fun h ↦ (by decide : (1 : ZMod 3) ≠ 0) (by simpa [h] using hr00.symm)
  have hr1ne : r₁ ≠ 0 := fun h ↦ (by decide : (1 : ZMod 3) ≠ 0) (by simpa [h] using hr11.symm)
  have hr02 : r₀ 2 ≠ 0 := hnz r₀ 1 2 hr₀ hr0ne (by decide) hr01
  have hr03 : r₀ 3 ≠ 0 := hnz r₀ 1 3 hr₀ hr0ne (by decide) hr01
  have hr12 : r₁ 2 ≠ 0 := hnz r₁ 0 2 hr₁ hr1ne (by decide) hr10
  have hr13 : r₁ 3 ≠ 0 := hnz r₁ 0 3 hr₁ hr1ne (by decide) hr10
  let u2 : ℤˣ := if r₀ 2 = 1 then 1 else -1; let u3 : ℤˣ := if r₀ 3 = 2 then 1 else -1
  have hnz3 : ∀ a : ZMod 3, a ≠ 0 → a = 1 ∨ a = 2 := by decide
  have hu0 : u2 • r₀ 2 = 1 ∧ u3 • r₀ 3 = 2 :=
    ⟨by dsimp only [u2]; rcases hnz3 _ hr02 with h | h <;> (rw [h]; decide),
     by dsimp only [u3]; rcases hnz3 _ hr03 with h | h <;> (rw [h]; decide)⟩
  have h12_ne : (u2 • r₁ 2 = 1 ∧ u3 • r₁ 3 = 1) ∨ (u2 • r₁ 2 = 2 ∧ u3 • r₁ 3 = 2) := by
    have hsm : ∀ (v : ℤˣ) (a : ZMod 3), a ≠ 0 → v • a = 1 ∨ v • a = 2 := fun v a ha ↦ by
      rcases Int.units_eq_one_or v with rfl | rfl <;> rcases hnz3 a ha with rfl | rfl <;> decide
    have hc : ∀ (v : ℤˣ) (a : ZMod 3), v • a = 0 → a = 0 := fun v a h ↦ by
      simpa [units_smul_units_smul] using congrArg (v • ·) h
    rcases hsm u2 _ hr12 with h2 | h2 <;> rcases hsm u3 _ hr13 with h3 | h3
    · exact Or.inl ⟨h2, h3⟩
    · exact False.elim <| hnz _ 2 3 (K₁.sub_mem hr₁ hr₀)
        (fun h ↦ (by decide : (1 : ZMod 3) ≠ 0)
          (by have := congrFun h 1; simp [hr11, hr01] at this))
        (by decide) (hc u2 _ (by change u2 • (r₁ 2 - r₀ 2) = 0; rw [smul_sub, h2, hu0.1]; decide))
        (hc u3 _ (by change u3 • (r₁ 3 - r₀ 3) = 0; rw [smul_sub, h3, hu0.2]; decide))
    · exact False.elim <| hnz _ 2 3 (K₁.add_mem hr₁ hr₀)
        (fun h ↦ (by decide : (1 : ZMod 3) ≠ 0)
          (by have := congrFun h 1; simp [hr11, hr01] at this))
        (by decide) (hc u2 _ (by change u2 • (r₁ 2 + r₀ 2) = 0; rw [smul_add, h2, hu0.1]; decide))
        (hc u3 _ (by change u3 • (r₁ 3 + r₀ 3) = 0; rw [smul_add, h3, hu0.2]; decide))
    · exact Or.inr ⟨h2, h3⟩
  let u1 : ℤˣ := if u2 • r₁ 2 = 1 then 1 else -1; let uFin : Fin 4 → ℤˣ := ![1, u1, u2, u3]
  obtain ⟨u, σ, hEq⟩ := exists_signedPerm_trans ⟨fun _ ↦ 1, σ₀.symm, rfl⟩ ⟨uFin, Equiv.refl _, rfl⟩
  have hn1 : -(1 : ZMod 3) = 2 := by decide
  have hn2 : -(2 : ZMod 3) = 1 := by decide
  refine ⟨u, σ, ?_, ?_⟩
  · rw [hEq]; refine ⟨-r₀, K₁.neg_mem hr₀, ?_⟩
    ext i; fin_cases i <;>
      simp [signedPermAddEquiv_apply, uFin, hr00, hr01, hu0.1, hu0.2, smul_neg, hn1, hn2]
  · rw [hEq]
    refine ⟨-(u1 • r₁), K₁.neg_mem ((Units.smul_def u1 r₁).symm ▸ K₁.zsmul_mem hr₁ _), ?_⟩
    have h1 : -(u1 • u2 • r₁ 2) = 2 ∧ -(u1 • u3 • r₁ 3) = 2 := by
      dsimp only [u1]; rcases h12_ne with ⟨h2, h3⟩ | ⟨h2, h3⟩ <;> (rw [h2, h3]; decide)
    ext i; fin_cases i
    · change (1 : ℤˣ) • -(u1 • r₁ 0) = 0; simp [hr10]
    · change u1 • -(u1 • r₁ 1) = 2; rw [smul_neg, units_smul_units_smul, hr11, hn1]
    · change u2 • -(u1 • r₁ 2) = 2; rw [smul_neg, smul_comm, h1.1]
    · change u3 • -(u1 • r₁ 3) = 2; rw [smul_neg, smul_comm, h1.2]

private theorem a5FourthD4_K2_proj_surj
    (K₂ : AddSubgroup ((Fin 4 → ZMod 2) × (D 4).glueAlphabet (isSimplyLaced_D 4)))
    (hcard₂ : Nat.card K₂ = 8)
    (hiso₂ : ∀ p ∈ K₂, ∃ k : ℤ,
      (3 / 2 : ℚ) * (hammingNorm p.1 : ℚ) + (D 4).glueMinimum (isSimplyLaced_D 4) p.2 = 2 * k)
    (hmin₂ : ∀ p ∈ K₂, p ≠ 0 →
      4 ≤ (3 / 2 : ℚ) * (hammingNorm p.1 : ℚ) + (D 4).glueMinimum (isSimplyLaced_D 4) p.2) :
    ∀ y : Fin 4 → ZMod 2, ∑ i, y i = 0 → ∃ d, (y, d) ∈ K₂ := by
  let sumHom : (Fin 4 → ZMod 2) →+ ZMod 2 :=
    AddMonoidHom.mk' (fun y : Fin 4 → ZMod 2 ↦ ∑ i, y i) fun _ _ ↦ Finset.sum_add_distrib
  let Ev : AddSubgroup (Fin 4 → ZMod 2) := sumHom.ker
  have hK₂_ev : ∀ p ∈ K₂, p.1 ∈ Ev := fun ⟨y, d⟩ hp ↦ by
    obtain ⟨k, hk⟩ := hiso₂ (y, d) hp
    have hev : Even (hammingNorm y) := by
      rw [Nat.even_iff]; by_cases hd0 : d = 0
      · rw [hd0, glueMinimum_zero, add_zero] at hk
        have : (3 : ℤ) * hammingNorm y = 4 * k := by
          exact_mod_cast (by linarith : (3 : ℚ) * hammingNorm y = 4 * k)
        omega
      · rw [glueMinimum_D_four_of_ne_zero hd0] at hk
        have : (3 : ℤ) * hammingNorm y = 4 * k - 2 := by
          exact_mod_cast (by linarith : (3 : ℚ) * hammingNorm y = 4 * k - 2)
        omega
    change ∑ i : Fin 4, y i = 0
    have hsum : (∑ i : Fin 4, y i) = ((hammingNorm y : ℕ) : ZMod 2) := by
      simp only [hammingNorm, Finset.card_filter, Fin.sum_univ_four, Nat.cast_add]
      have h1 : ∀ a : ZMod 2, a = ((if a ≠ 0 then 1 else 0 : ℕ) : ZMod 2) := by decide
      rw [← h1 (y 0), ← h1 (y 1), ← h1 (y 2), ← h1 (y 3)]
    rw [hsum, (ZMod.natCast_eq_zero_iff _ _).mpr (even_iff_two_dvd.mp hev)]
  have hEv_card : Nat.card Ev = 8 := by
    have hsurj : Function.Surjective sumHom := fun a ↦
      ⟨![a, 0, 0, 0], by simp [sumHom, Fin.sum_univ_four]⟩
    have h1 := AddSubgroup.card_mul_index Ev
    have h2 : Ev.index = Nat.card (ZMod 2) := (AddSubgroup.index_eq_card Ev).trans
      (Nat.card_congr ((QuotientAddGroup.quotientKerEquivRange sumHom).trans
        (AddEquiv.ofBijective (AddSubgroup.subtype _) ⟨Subtype.val_injective, fun a ↦ by
          obtain ⟨x, rfl⟩ := hsurj a; exact ⟨⟨_, ⟨x, rfl⟩⟩, rfl⟩⟩)).toEquiv)
    rw [h2, Nat.card_fun, Nat.card_zmod, Nat.card_fin] at h1; omega
  let f : K₂ →+ (Fin 4 → ZMod 2) := (AddMonoidHom.fst _ _).comp K₂.subtype
  have hfinj : Function.Injective f := fun ⟨⟨y₁, d₁⟩, h₁⟩ ⟨⟨y₂, d₂⟩, h₂⟩ hEq ↦ by
    have hyEq : y₁ = y₂ := hEq
    refine Subtype.ext <| Prod.ext hyEq ?_
    by_contra hne
    have hsubK₂ : (y₁ - y₂, d₁ - d₂) ∈ K₂ := K₂.sub_mem h₁ h₂
    have hdne : d₁ - d₂ ≠ 0 := sub_ne_zero.mpr hne
    have hne0 : (y₁ - y₂, d₁ - d₂) ≠ 0 := fun h ↦ hdne (congrArg Prod.snd h)
    have hm := hmin₂ (y₁ - y₂, d₁ - d₂) hsubK₂ hne0
    rw [sub_eq_zero.mpr hyEq, hammingNorm_zero, glueMinimum_D_four_of_ne_zero hdne] at hm
    linarith
  have hrange_card : Nat.card f.range = 8 := by
    have hbij : Function.Bijective f.rangeRestrict :=
      ⟨fun _ _ h ↦ hfinj (congrArg Subtype.val h), f.rangeRestrict_surjective⟩
    exact (Nat.card_congr (Equiv.ofBijective f.rangeRestrict hbij)).symm.trans hcard₂
  have heq : f.range = Ev := addSubgroup_eq_of_le_of_natCard_eq
    (by rintro _ ⟨⟨p, hp⟩, rfl⟩; exact hK₂_ev p hp) (hrange_card.trans hEv_card.symm)
  intro y hy
  rcases (heq.symm ▸ (hy : y ∈ Ev) : y ∈ f.range) with ⟨⟨⟨y', d⟩, hp⟩, hy'⟩
  exact ⟨d, (hy' : y' = y) ▸ hp⟩

private theorem a5FourthD4_classify_K2
    (K₂ : AddSubgroup ((Fin 4 → ZMod 2) × (D 4).glueAlphabet (isSimplyLaced_D 4)))
    (hcard₂ : Nat.card K₂ = 8) (σ4 : Equiv.Perm (Fin 4))
    (hiso₂ : ∀ p ∈ K₂, ∃ k : ℤ,
      (3 / 2 : ℚ) * (hammingNorm p.1 : ℚ) + (D 4).glueMinimum (isSimplyLaced_D 4) p.2 = 2 * k)
    (hmin₂ : ∀ p ∈ K₂, p ≠ 0 →
      4 ≤ (3 / 2 : ℚ) * (hammingNorm p.1 : ℚ) + (D 4).glueMinimum (isSimplyLaced_D 4) p.2) :
    ∃ (d₁ d₂ d₃ : (D 4).glueAlphabet (isSimplyLaced_D 4))
      (fD : Isometry ((D 4).rootLattice (isSimplyLaced_D 4))
        ((D 4).rootLattice (isSimplyLaced_D 4)))
      (gD : (D 4).glueAlphabet (isSimplyLaced_D 4) ≃+ (D 4).glueAlphabet (isSimplyLaced_D 4)),
      (∀ x, (D 4).glueAlphabetIsometry (valid_D.mpr le_rfl) (isSimplyLaced_D 4) (gD x) =
        fD.discriminantQuadraticIsometry ((D 4).isEven_rootLattice (isSimplyLaced_D 4))
          ((D 4).glueAlphabetIsometry (valid_D.mpr le_rfl) (isSimplyLaced_D 4) x)) ∧
      (fun i ↦ (![1, 1, 0, 0] : Fin 4 → ZMod 2) (σ4 i), d₁) ∈ K₂ ∧
      (fun i ↦ (![1, 0, 1, 0] : Fin 4 → ZMod 2) (σ4 i), d₂) ∈ K₂ ∧
      (fun i ↦ (![1, 0, 0, 1] : Fin 4 → ZMod 2) (σ4 i), d₃) ∈ K₂ ∧
      gD d₁ = (D 4).glueLabelEquiv (isSimplyLaced_D 4) 1 ∧
      gD d₂ = (D 4).glueLabelEquiv (isSimplyLaced_D 4) 2 ∧
      gD d₃ = (D 4).glueLabelEquiv (isSimplyLaced_D 4) 3 := by
  have hproj_surj := a5FourthD4_K2_proj_surj K₂ hcard₂ hiso₂ hmin₂
  have hcomp_ev : ∀ y : Fin 4 → ZMod 2, ∑ i, y i = 0 → ∑ i, y (σ4 i) = 0 := fun y hy ↦
    (Equiv.sum_comp σ4 y).trans hy
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  have hev4 : ∀ a b c d : ZMod 2, a + b + c + d = 0 →
      ∑ i : Fin 4, (![a, b, c, d] : Fin 4 → ZMod 2) i = 0 := fun a b c d h ↦ by
    simpa [Fin.sum_univ_four] using h
  obtain ⟨d₁, h₁⟩ := hproj_surj _ (hcomp_ev ![1, 1, 0, 0] (hev4 1 1 0 0 (by simp [h11])))
  obtain ⟨d₂, h₂⟩ := hproj_surj _ (hcomp_ev ![1, 0, 1, 0] (hev4 1 0 1 0 (by simp [h11])))
  obtain ⟨d₃, h₃⟩ := hproj_surj _ (hcomp_ev ![1, 0, 0, 1] (hev4 1 0 0 1 (by simp [h11])))
  have hnz_wt2 : ∀ p ∈ K₂, hammingNorm p.1 = 2 → p.2 ≠ 0 := fun p hp hw2 hd0 ↦ by
    have hm := hmin₂ p hp fun h ↦ by
      have hy0 : p.1 = 0 := congrArg Prod.fst h
      rw [hy0, hammingNorm_zero] at hw2; omega
    rw [hw2, hd0, glueMinimum_zero] at hm; linarith
  have hwt4 : ∀ y : Fin 4 → ZMod 2,
      (if y 0 ≠ 0 then 1 else 0) + (if y 1 ≠ 0 then 1 else 0) +
        (if y 2 ≠ 0 then 1 else 0) + (if y 3 ≠ 0 then 1 else 0) = 2 → hammingNorm y = 2 := by
    intro y hy; simpa [hammingNorm, Finset.card_filter, Fin.sum_univ_four] using hy
  have hdiff_wt : ∀ (a b : Fin 4 → ZMod 2), hammingNorm (a - b) = 2 →
      hammingNorm ((fun i ↦ a (σ4 i)) - (fun i ↦ b (σ4 i))) = 2 := fun a b hab ↦
    (hammingNorm_comp_perm σ4 (a - b)).trans hab
  have hne10 : (1 : ZMod 2) ≠ 0 := one_ne_zero
  have hneg1 : -(1 : ZMod 2) ≠ 0 := neg_ne_zero.mpr one_ne_zero
  have hw1 : hammingNorm (![1, 1, 0, 0] : Fin 4 → ZMod 2) = 2 := hwt4 _ <| by
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hne10, ne_eq,
      not_true_eq_false, not_false_eq_true, ↓reduceIte]
  have hw2 : hammingNorm (![1, 0, 1, 0] : Fin 4 → ZMod 2) = 2 := hwt4 _ <| by
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hne10, ne_eq,
      not_true_eq_false, not_false_eq_true, ↓reduceIte]
  have hw3 : hammingNorm (![1, 0, 0, 1] : Fin 4 → ZMod 2) = 2 := hwt4 _ <| by
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hne10, ne_eq,
      not_true_eq_false, not_false_eq_true, ↓reduceIte]
  have hw12 : hammingNorm ((![1, 1, 0, 0] : Fin 4 → ZMod 2) - ![1, 0, 1, 0]) = 2 := hwt4 _ <| by
    simp only [Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, sub_self,
      sub_zero, zero_sub, hne10, hneg1, ne_eq, not_true_eq_false, not_false_eq_true, ↓reduceIte]
  have hw13 : hammingNorm ((![1, 1, 0, 0] : Fin 4 → ZMod 2) - ![1, 0, 0, 1]) = 2 := hwt4 _ <| by
    simp only [Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, sub_self,
      sub_zero, zero_sub, hne10, hneg1, ne_eq, not_true_eq_false, not_false_eq_true, ↓reduceIte]
  have hw23 : hammingNorm ((![1, 0, 1, 0] : Fin 4 → ZMod 2) - ![1, 0, 0, 1]) = 2 := hwt4 _ <| by
    simp only [Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, sub_self,
      sub_zero, zero_sub, hne10, hneg1, ne_eq, not_true_eq_false, not_false_eq_true, ↓reduceIte]
  have hd12 : d₁ ≠ d₂ := fun h ↦
    hnz_wt2 _ (K₂.sub_mem h₁ h₂)
      (by rw [Prod.fst_sub]; dsimp only; exact hdiff_wt ![1, 1, 0, 0] ![1, 0, 1, 0] hw12)
      (by rw [Prod.snd_sub]; exact sub_eq_zero.mpr h)
  have hd13 : d₁ ≠ d₃ := fun h ↦
    hnz_wt2 _ (K₂.sub_mem h₁ h₃)
      (by rw [Prod.fst_sub]; dsimp only; exact hdiff_wt ![1, 1, 0, 0] ![1, 0, 0, 1] hw13)
      (by rw [Prod.snd_sub]; exact sub_eq_zero.mpr h)
  have hd23 : d₂ ≠ d₃ := fun h ↦
    hnz_wt2 _ (K₂.sub_mem h₂ h₃)
      (by rw [Prod.fst_sub]; dsimp only; exact hdiff_wt ![1, 0, 1, 0] ![1, 0, 0, 1] hw23)
      (by rw [Prod.snd_sub]; exact sub_eq_zero.mpr h)
  obtain ⟨fD, gD, hfgD, hgD1, hgD2, hgD3⟩ := exists_typeD4_isometry_of_distinct
    (hnz_wt2 _ h₁ ((hammingNorm_comp_perm σ4 _).trans hw1))
    (hnz_wt2 _ h₂ ((hammingNorm_comp_perm σ4 _).trans hw2))
    (hnz_wt2 _ h₃ ((hammingNorm_comp_perm σ4 _).trans hw3)) hd12 hd13 hd23
  exact ⟨d₁, d₂, d₃, fD, gD, hfgD, h₁, h₂, h₃, hgD1, hgD2, hgD3⟩

/-- Every Lagrangian root-free glue subgroup for `A₅⁴ D₄` produces a lattice isometric to
`a5FourthD4.lattice`. -/
theorem nonempty_isometry_gluedLattice_a5FourthD4
    (H : AddSubgroup RootfulNiemeierType.a5FourthD4.glueModule)
    (hH : RootfulNiemeierType.a5FourthD4.glueModule.IsLagrangian H)
    (hmin : ∀ w ∈ H, w ≠ 0 →
      4 ≤ ∑ i, (RootfulNiemeierType.a5FourthD4.componentType i).glueMinimum
        (RootfulNiemeierType.a5FourthD4.isSimplyLaced_componentType i) (w i)) :
    Nonempty (Isometry
      (gluedLattice RootfulNiemeierType.a5FourthD4.componentType
        RootfulNiemeierType.a5FourthD4.isSimplyLaced_componentType
        RootfulNiemeierType.a5FourthD4.valid_componentType H hH.isIsotropic)
      RootfulNiemeierType.a5FourthD4.lattice) := by
  let t : Fin 5 → DynkinType := ![A 5, A 5, A 5, A 5, D 4]
  let ht : ∀ i, (t i).IsSimplyLaced := fun i ↦ match i with
    | 0 | 1 | 2 | 3 => isSimplyLaced_A 5 | 4 => isSimplyLaced_D 4
  have hv : ∀ i, (t i).Valid := fun i ↦ by fin_cases i <;> simp [t, valid_A, valid_D]
  have hm : RootfulNiemeierType.a5FourthD4.components.length = 5 := rfl
  have hc : ∀ i : Fin RootfulNiemeierType.a5FourthD4.components.length,
      t (Fin.cast hm i) = RootfulNiemeierType.a5FourthD4.componentType i :=
    fun i ↦ by fin_cases i <;> rfl
  refine nonempty_isometry_of_explicit_family .a5FourthD4 t ht hv hm hc H hH ?_
  let φ := RootfulNiemeierType.a5FourthD4.glueModuleIsometry ht hm hc
  let H₁ := H.map φ.toAddEquiv.toAddMonoidHom
  let H₂ := RootfulNiemeierType.a5FourthD4.glueSubgroup.map φ.toAddEquiv.toAddMonoidHom
  have hL₁ : (FiniteQuadraticModule.pi fun i ↦ (t i).glueAlphabet (ht i)).IsLagrangian H₁ :=
    (FiniteQuadraticModule.Isometry.isLagrangian_map_iff _ φ H).mpr hH
  have hH₂ : (FiniteQuadraticModule.pi fun i ↦ (t i).glueAlphabet (ht i)).IsIsotropic H₂ :=
    (FiniteQuadraticModule.Isometry.isIsotropic_map_iff _ φ _).mpr
      RootfulNiemeierType.a5FourthD4.isIsotropic_glueSubgroup
  have hcard₁ : Nat.card H₁ = 72 :=
    (AddSubgroup.card_map_of_injective φ.toAddEquiv.injective).trans
      (natCard_of_isLagrangian .a5FourthD4 hH)
  have hmin₁ : ∀ w ∈ H₁, w ≠ 0 → 4 ≤ ∑ i : Fin 5, (t i).glueMinimum (ht i) (w i) := by
    rintro _ ⟨w, hw, rfl⟩ hw0
    exact (hmin w hw fun h ↦ hw0 (by rw [h]; exact map_zero φ.toAddEquiv.toAddMonoidHom)).trans_eq
      (RootfulNiemeierType.sum_glueMinimum_glueModuleIsometry .a5FourthD4 ht hm hc w).symm
  let d4Eq := FiniteQuadraticModule.Isometry.ofEq
    (glueAlphabet_D_of_even 4 (isSimplyLaced_D 4) (by decide))
  have hd4_two : ∀ d : (D 4).glueAlphabet (isSimplyLaced_D 4), 2 • d = 0 := fun d ↦
    d4Eq.injective <| by
      rw [map_nsmul, map_zero]; exact (by decide : ∀ p : ZMod 2 × ZMod 2, 2 • p = 0) _
  have hd4_card : Nat.card ((D 4).glueAlphabet (isSimplyLaced_D 4)) = 4 :=
    (Nat.card_congr d4Eq.toAddEquiv.toEquiv).trans (by change Nat.card (ZMod 2 × ZMod 2) = 4; simp)
  let getA : (∀ i, (t i).glueAlphabet (ht i)) → Fin 4 → ZMod 6 := fun w i ↦
    match i with | 0 => w 0 | 1 => w 1 | 2 => w 2 | 3 => w 3
  let ψ : (∀ i, (t i).glueAlphabet (ht i)) ≃+
      (Fin 4 → ZMod 3) × ((Fin 4 → ZMod 2) × (D 4).glueAlphabet (isSimplyLaced_D 4)) :=
    { toFun := fun w ↦ (fun i ↦ (zmod6EquivProd (getA w i)).1,
        (fun i ↦ (zmod6EquivProd (getA w i)).2, w 4))
      invFun := fun p i ↦ match i with
        | 0 => zmod6EquivProd.symm (p.1 0, p.2.1 0) | 1 => zmod6EquivProd.symm (p.1 1, p.2.1 1)
        | 2 => zmod6EquivProd.symm (p.1 2, p.2.1 2) | 3 => zmod6EquivProd.symm (p.1 3, p.2.1 3)
        | 4 => p.2.2
      left_inv := fun w ↦ by
        ext i; fin_cases i <;> first | exact zmod6EquivProd.symm_apply_apply _ | rfl
      right_inv := fun ⟨_, _, _⟩ ↦ Prod.ext
        (funext fun i ↦ by
          fin_cases i <;> exact congrArg Prod.fst (zmod6EquivProd.apply_symm_apply _))
        (Prod.ext (funext fun i ↦ by
          fin_cases i <;> exact congrArg Prod.snd (zmod6EquivProd.apply_symm_apply _)) rfl)
      map_add' := fun _ _ ↦ Prod.ext
        (funext fun i ↦ by fin_cases i <;> exact congrArg Prod.fst (map_add zmod6EquivProd _ _))
        (Prod.ext (funext fun i ↦ by
          fin_cases i <;> exact congrArg Prod.snd (map_add zmod6EquivProd _ _)) rfl) }
  let P := H₁.map ψ.toAddMonoidHom
  let K₃ := P.map (AddMonoidHom.fst _ _); let K₂ := P.map (AddMonoidHom.snd _ _)
  have hP_prod : P = K₃.prod K₂ := by
    refine le_antisymm (fun p hp ↦ ⟨⟨p, hp, rfl⟩, ⟨p, hp, rfl⟩⟩) ?_
    rintro ⟨x, y, d⟩ ⟨⟨_, ⟨w₁, hw₁, rfl⟩, hx⟩, ⟨_, ⟨w₂, hw₂, rfl⟩, hyd⟩⟩
    refine ⟨4 • w₁ + 3 • w₂, H₁.add_mem (H₁.nsmul_mem hw₁ 4) (H₁.nsmul_mem hw₂ 3), ?_⟩
    have h46 : ∀ a : ZMod 6, zmod6EquivProd (4 • a) = ((zmod6EquivProd a).1, 0) := by decide
    have h36 : ∀ a : ZMod 6, zmod6EquivProd (3 • a) = (0, (zmod6EquivProd a).2) := by decide
    have h4d : ∀ z : (D 4).glueAlphabet (isSimplyLaced_D 4), 4 • z = 0 := fun z ↦
      (mul_nsmul z 2 2).trans (by rw [hd4_two z, nsmul_zero])
    have h3d : ∀ z : (D 4).glueAlphabet (isSimplyLaced_D 4), 3 • z = z := fun z ↦
      (add_nsmul z 2 1).trans (by rw [hd4_two z, zero_add, one_nsmul])
    have haddA : ∀ i : Fin 4, getA (4 • w₁ + 3 • w₂) i = 4 • getA w₁ i + 3 • getA w₂ i :=
      fun i ↦ by fin_cases i <;> rfl
    refine Prod.ext (funext fun i ↦ ?_) (Prod.ext (funext fun i ↦ ?_) ?_)
    · change (zmod6EquivProd (getA (4 • w₁ + 3 • w₂) i)).1 = x i
      rw [haddA, map_add, show ∀ p q : ZMod 3 × ZMod 2, (p + q).1 = p.1 + q.1 from fun _ _ ↦ rfl,
        h46, h36, add_zero]; exact congrFun hx i
    · change (zmod6EquivProd (getA (4 • w₁ + 3 • w₂) i)).2 = y i
      rw [haddA, map_add, show ∀ p q : ZMod 3 × ZMod 2, (p + q).2 = p.2 + q.2 from fun _ _ ↦ rfl,
        h46, h36, zero_add]; exact congrFun (congrArg Prod.fst hyd) i
    · exact (congrArg₂ (· + ·) (h4d (w₁ 4)) (h3d (w₂ 4))).trans
        ((zero_add _).trans (congrArg Prod.snd hyd))
  have hcards : Nat.card K₃ = 9 ∧ Nat.card K₂ = 8 := by
    have hmul : Nat.card K₃ * Nat.card K₂ = 72 := by
      have hcP : Nat.card P = 72 := (AddSubgroup.card_map_of_injective ψ.injective).trans hcard₁
      rw [← hcP, hP_prod, ← Nat.card_prod]
      exact (Nat.card_congr (AddSubgroup.prodEquiv K₃ K₂).toEquiv).symm
    have hd3 : Nat.card K₃ ∣ 81 :=
      ⟨K₃.index, (by simp : (81 : ℕ) = Nat.card (Fin 4 → ZMod 3)).trans
        (AddSubgroup.card_mul_index K₃).symm⟩
    have hd2 : Nat.card K₂ ∣ 64 :=
      ⟨K₂.index, (by simp [Nat.card_prod, hd4_card] :
          (64 : ℕ) = Nat.card ((Fin 4 → ZMod 2) × (D 4).glueAlphabet (isSimplyLaced_D 4))).trans
        (AddSubgroup.card_mul_index K₂).symm⟩
    have hle3 : Nat.card K₃ ≤ 9 := Nat.le_of_dvd (by decide)
      ((Nat.Coprime.coprime_dvd_left hd3 (by decide : Nat.Coprime 81 8)).dvd_of_dvd_mul_right
        ⟨Nat.card K₂, by linarith⟩)
    have hle2 : Nat.card K₂ ≤ 8 := Nat.le_of_dvd (by decide)
      ((Nat.Coprime.coprime_dvd_left hd2 (by decide : Nat.Coprime 64 9)).dvd_of_dvd_mul_left
        ⟨Nat.card K₃, by linarith⟩)
    exact ⟨by nlinarith, by nlinarith⟩
  have hmemP : ∀ x y d, x ∈ K₃ → (y, d) ∈ K₂ → ψ.symm (x, (y, d)) ∈ H₁ := fun x y d hx hy ↦ by
    rcases (hP_prod ▸ ⟨hx, hy⟩ : (x, (y, d)) ∈ P) with ⟨w, hw, hwx⟩
    exact (ψ.symm_apply_eq.mpr hwx.symm) ▸ hw
  have hwt₃ : ∀ x ∈ K₃, x ≠ 0 → 3 ≤ hammingNorm x := fun x hx hx0 ↦ by
    have hm := hmin₁ _ (hmemP x 0 0 hx K₂.zero_mem) fun h ↦ hx0 <|
      congrArg Prod.fst ((ψ.apply_symm_apply _).symm.trans (by rw [h, map_zero]))
    have hA5 : ∀ a : ZMod 3, (A 5).glueMinimum (isSimplyLaced_A 5)
        (zmod6EquivProd.symm (a, 0)) = 4 / 3 * ((if a ≠ 0 then 1 else 0 : ℕ) : ℚ) := fun a ↦ by
      rcases (by decide : ∀ z : ZMod 3, z = 0 ∨ z = 1 ∨ z = 2) a with rfl | rfl | rfl
      · rw [glueMinimum_A, show zmod6EquivProd.symm (0, 0) = (0 : ZMod 6) by decide]; norm_num
      · rw [glueMinimum_A, show zmod6EquivProd.symm (1, 0) = (4 : ZMod 6) by decide,
          show (4 : ZMod 6).val = 4 by decide, ite_eq_left (by decide : (1 : ZMod 3) ≠ 0)]; norm_num
      · rw [glueMinimum_A, show zmod6EquivProd.symm (2, 0) = (2 : ZMod 6) by decide,
          show (2 : ZMod 6).val = 2 by decide, ite_eq_left (by decide : (2 : ZMod 3) ≠ 0)]; norm_num
    have hgm : ∑ i : Fin 5, (t i).glueMinimum (ht i) (ψ.symm (x, (0, 0)) i) =
        (4 / 3 : ℚ) * (hammingNorm x : ℚ) := by
      rw [Fin.sum_univ_five]
      change (A 5).glueMinimum _ (zmod6EquivProd.symm (x 0, 0)) +
        (A 5).glueMinimum _ (zmod6EquivProd.symm (x 1, 0)) +
        (A 5).glueMinimum _ (zmod6EquivProd.symm (x 2, 0)) +
        (A 5).glueMinimum _ (zmod6EquivProd.symm (x 3, 0)) +
        (D 4).glueMinimum (isSimplyLaced_D 4) 0 = _
      rw [hA5, hA5, hA5, hA5, glueMinimum_zero]
      simp only [hammingNorm, Finset.card_filter, Fin.sum_univ_four, Nat.cast_add]; ring
    rw [hgm] at hm; exact_mod_cast (by linarith : (3 : ℚ) ≤ hammingNorm x)
  obtain ⟨u4, σ4, hg3_0, hg3_1⟩ := a5FourthD4_tetracode_unique K₃ hcards.1 hwt₃
  have hgm2 : ∀ y d, ∑ i : Fin 5, (t i).glueMinimum (ht i) (ψ.symm (0, (y, d)) i) =
      (3 / 2 : ℚ) * (hammingNorm y : ℚ) + (D 4).glueMinimum (isSimplyLaced_D 4) d := fun y d ↦ by
    have hA5 : ∀ b : ZMod 2, (A 5).glueMinimum (isSimplyLaced_A 5)
        (zmod6EquivProd.symm (0, b)) = 3 / 2 * ((if b ≠ 0 then 1 else 0 : ℕ) : ℚ) := fun b ↦ by
      rcases (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) b with rfl | rfl
      · rw [glueMinimum_A, show zmod6EquivProd.symm (0, 0) = (0 : ZMod 6) by decide]; norm_num
      · rw [glueMinimum_A, show zmod6EquivProd.symm (0, 1) = (3 : ZMod 6) by decide,
          show (3 : ZMod 6).val = 3 by decide, ite_eq_left (by decide : (1 : ZMod 2) ≠ 0)]; norm_num
    rw [Fin.sum_univ_five]
    change (A 5).glueMinimum _ (zmod6EquivProd.symm (0, y 0)) +
      (A 5).glueMinimum _ (zmod6EquivProd.symm (0, y 1)) +
      (A 5).glueMinimum _ (zmod6EquivProd.symm (0, y 2)) +
      (A 5).glueMinimum _ (zmod6EquivProd.symm (0, y 3)) +
      (D 4).glueMinimum (isSimplyLaced_D 4) d = _
    rw [hA5, hA5, hA5, hA5]
    simp only [hammingNorm, Finset.card_filter, Fin.sum_univ_four, Nat.cast_add]; ring
  obtain ⟨d₁, d₂, d₃, fD, gD, hfgD, h₁, h₂, h₃, hgD1, hgD2, hgD3⟩ :=
    a5FourthD4_classify_K2 K₂ hcards.2 σ4
      (fun ⟨y, d⟩ hp ↦ by
        obtain ⟨k, hk⟩ := exists_int_two_mul_eq_sum_glueMinimum
          ((FiniteQuadraticModule.isIsotropic_def _).mp hL₁.isIsotropic _
            (hmemP 0 y d K₃.zero_mem hp))
        rw [hgm2] at hk; exact ⟨k, hk⟩)
      (fun ⟨y, d⟩ hp hp0 ↦ by
        have hm := hmin₁ _ (hmemP 0 y d K₃.zero_mem hp) fun h ↦ hp0 <|
          congrArg Prod.snd ((ψ.apply_symm_apply _).symm.trans (by rw [h, map_zero]))
        rwa [hgm2] at hm)
  let σ5 : Equiv.Perm (Fin 5) :=
    { toFun := fun i ↦ if h : i.1 < 4 then (σ4.symm ⟨i.1, h⟩).castSucc else 4
      invFun := fun i ↦ if h : i.1 < 4 then (σ4 ⟨i.1, h⟩).castSucc else 4
      left_inv := fun i ↦ by fin_cases i <;> simp [Fin.castSucc]
      right_inv := fun i ↦ by fin_cases i <;> simp [Fin.castSucc] }
  have hσ5 : ∀ k : Fin 5, t (σ5 k) = t k := fun k ↦ by
    have ht4 : ∀ j : Fin 4, t j.castSucc = A 5 := fun j ↦ by fin_cases j <;> rfl
    fin_cases k <;> first | exact ht4 _ | rfl
  let cσ := piGlueAlphabetCongr t ht (s := t) (hs := ht) σ5 hσ5
  let H₁' := H₁.map cσ.toAddEquiv.toAddMonoidHom
  have hH₁' : (FiniteQuadraticModule.pi fun i ↦ (t i).glueAlphabet (ht i)).IsIsotropic H₁' :=
    (FiniteQuadraticModule.Isometry.isIsotropic_map_iff _ cσ H₁).mpr hL₁.isIsotropic
  let u4' : Fin 4 → ℤˣ := fun i ↦ u4 (σ4.symm i)
  let gPiFun : ∀ i, (t i).glueAlphabet (ht i) → (t i).glueAlphabet (ht i) := fun i ↦ match i with
    | 0 => (u4' 0 • ·) | 1 => (u4' 1 • ·) | 2 => (u4' 2 • ·) | 3 => (u4' 3 • ·) | 4 => gD
  let gPi : (∀ i, (t i).glueAlphabet (ht i)) ≃+ (∀ i, (t i).glueAlphabet (ht i)) :=
    { toFun := fun w i ↦ gPiFun i (w i)
      invFun := fun w i ↦ match i with
        | 0 => u4' 0 • w 0 | 1 => u4' 1 • w 1 | 2 => u4' 2 • w 2 | 3 => u4' 3 • w 3
        | 4 => gD.symm (w 4)
      left_inv := fun w ↦ by
        ext i; fin_cases i <;> first | exact units_smul_units_smul _ _ | exact gD.symm_apply_apply _
      right_inv := fun w ↦ by
        ext i; fin_cases i <;> first | exact units_smul_units_smul _ _ | exact gD.apply_symm_apply _
      map_add' := fun a b ↦ by
        ext i; fin_cases i <;> first | exact smul_add _ _ _ | exact map_add gD _ _ }
  let K := H₁'.map gPi.toAddMonoidHom
  have hact : ∀ (w : ∀ i, (t i).glueAlphabet (ht i)) (x : Fin 4 → ZMod 3) (y : Fin 4 → ZMod 2)
      (d : (D 4).glueAlphabet (isSimplyLaced_D 4)), ψ w = (x, (y, d)) →
      gPi (cσ w) = ψ.symm (fun i ↦ u4 (σ4.symm i) • x (σ4.symm i),
        (fun i ↦ y (σ4.symm i), gD d)) := fun w x y d hψw ↦ by
    have hsm : ∀ (v : ℤˣ) (a : ZMod 6), zmod6EquivProd (v • a) =
        (v • (zmod6EquivProd a).1, (zmod6EquivProd a).2) := fun v a ↦ by
      rcases Int.units_eq_one_or v with rfl | rfl <;> revert a <;> decide
    have hget : ∀ j : Fin 4, getA w j = zmod6EquivProd.symm (x j, y j) := fun j ↦
      zmod6EquivProd.injective <| (zmod6EquivProd.apply_symm_apply _).symm ▸
        Prod.ext (congrFun (congrArg Prod.fst hψw) j) (congrFun (congrArg (fun p ↦ p.2.1) hψw) j)
    have hgetA_heq : ∀ (v : ∀ i, (t i).glueAlphabet (ht i)) (k : Fin 4),
        HEq (v k.castSucc) (getA v k) := fun v k ↦ by fin_cases k <;> exact HEq.rfl
    have hco : ∀ j : Fin 4, getA (cσ w) j = getA w (σ4.symm j) := fun j ↦ by
      have h1 : HEq (cσ w j.castSucc) (w (σ5 j.castSucc)) := by
        rw [piGlueAlphabetCongr_apply]; exact ofEq_heq _ _
      have hσj : σ5 j.castSucc = (σ4.symm j).castSucc := by simp [σ5, j.2]
      rw [hσj] at h1
      exact eq_of_heq (((hgetA_heq (cσ w) j).symm.trans h1).trans (hgetA_heq w (σ4.symm j)))
    ext i; fin_cases i
    · apply zmod6EquivProd.injective
      change zmod6EquivProd (u4' 0 • getA (cσ w) 0) = zmod6EquivProd (zmod6EquivProd.symm _)
      rw [zmod6EquivProd.apply_symm_apply, hco 0, hget, hsm, zmod6EquivProd.apply_symm_apply]
    · apply zmod6EquivProd.injective
      change zmod6EquivProd (u4' 1 • getA (cσ w) 1) = zmod6EquivProd (zmod6EquivProd.symm _)
      rw [zmod6EquivProd.apply_symm_apply, hco 1, hget, hsm, zmod6EquivProd.apply_symm_apply]
    · apply zmod6EquivProd.injective
      change zmod6EquivProd (u4' 2 • getA (cσ w) 2) = zmod6EquivProd (zmod6EquivProd.symm _)
      rw [zmod6EquivProd.apply_symm_apply, hco 2, hget, hsm, zmod6EquivProd.apply_symm_apply]
    · apply zmod6EquivProd.injective
      change zmod6EquivProd (u4' 3 • getA (cσ w) 3) = zmod6EquivProd (zmod6EquivProd.symm _)
      rw [zmod6EquivProd.apply_symm_apply, hco 3, hget, hsm, zmod6EquivProd.apply_symm_apply]
    · change gD (cσ w 4) = gD d
      rw [piGlueAlphabetCongr_apply, ofEq_self]; exact congrArg gD (congrArg (fun p ↦ p.2.2) hψw)
  have hK_le : H₂ ≤ K := by
    have heq2 : H₂ = AddSubgroup.closure
        {w | ∃ l ∈ RootfulNiemeierType.a5FourthD4.glueWords, decodeGlueWord t ht l = some w} :=
      RootfulNiemeierType.map_glueSubgroup_glueModuleIsometry .a5FourthD4 ht hm hc
    refine heq2 ▸ (AddSubgroup.closure_le K).mpr ?_; rintro w ⟨l, hl, hw⟩
    have hl' : l = [2, 0, 2, 4, 0] ∨ l = [2, 4, 0, 2, 0] ∨ l = [2, 2, 4, 0, 0] ∨
        l = [3, 3, 0, 0, 1] ∨ l = [3, 0, 3, 0, 2] ∨ l = [3, 0, 0, 3, 3] := by
      clear hw; revert l hl; decide
    rw [decodeGlueWord_eq_some_iff] at hw
    have hA : ∀ a : ZMod 6, (((A 5).glueLabelEquiv (isSimplyLaced_A 5)).symm a).val = a.val :=
      fun a ↦ congrArg Fin.val (glueLabelEquiv_A_symm_apply 5 (isSimplyLaced_A 5) a)
    have hD : ∀ j : Fin 4, (((D 4).glueLabelEquiv (isSimplyLaced_D 4)).symm
        ((D 4).glueLabelEquiv (isSimplyLaced_D 4) j)).val = j.val := fun j ↦ by simp
    have hmem_of : ∀ (a0 a1 a2 a3 : ZMod 6) (j : Fin 4) (y : ∀ i, (t i).glueAlphabet (ht i)),
        y ∈ K → y 0 = a0 → y 1 = a1 → y 2 = a2 → y 3 = a3 →
        y 4 = (D 4).glueLabelEquiv (isSimplyLaced_D 4) j →
        [a0.val, a1.val, a2.val, a3.val, j.val] = l → w ∈ K :=
      fun a0 a1 a2 a3 j y hy h0 h1 h2 h3 h4 hlst ↦ by
        have hc' : encodeGlueWord t ht y = l := by
          rw [encodeGlueWord_def]
          simp only [List.ofFn_succ, List.ofFn_zero, Fin.isValue, Fin.succ_zero_eq_one,
            Fin.succ_one_eq_two, Fin.reduceSucc]
          change [(((A 5).glueLabelEquiv (isSimplyLaced_A 5)).symm (y 0)).val,
            (((A 5).glueLabelEquiv (isSimplyLaced_A 5)).symm (y 1)).val,
            (((A 5).glueLabelEquiv (isSimplyLaced_A 5)).symm (y 2)).val,
            (((A 5).glueLabelEquiv (isSimplyLaced_A 5)).symm (y 3)).val,
            (((D 4).glueLabelEquiv (isSimplyLaced_D 4)).symm (y 4)).val] = l
          rw [h0, h1, h2, h3, h4, hA, hA, hA, hA, hD]; exact hlst
        exact (encodeGlueWord_injective t ht (hw.symm.trans hc'.symm)) ▸ hy
    have hK3_mem : ∀ x : Fin 4 → ZMod 3,
        x ∈ K₃.map (signedPermAddEquiv (n := 2) u4 σ4).toAddMonoidHom →
        ψ.symm (x, (0, 0)) ∈ K := fun x ⟨y, hy, hyx⟩ ↦
      ⟨cσ (ψ.symm (y, (0, 0))), ⟨_, hmemP y 0 0 hy K₂.zero_mem, rfl⟩,
        (hact (ψ.symm (y, (0, 0))) y 0 0 (ψ.apply_symm_apply _)).trans <| by
          rw [map_zero]; congr 1
          exact Prod.ext (funext fun i ↦ (signedPermAddEquiv_apply u4 σ4 y i).symm.trans
            (congrFun hyx i)) rfl⟩
    have hK2_mem : ∀ (y : Fin 4 → ZMod 2) (d : (D 4).glueAlphabet (isSimplyLaced_D 4)),
        (fun i ↦ y (σ4 i), d) ∈ K₂ → ψ.symm (0, (y, gD d)) ∈ K := fun y d hy ↦
      ⟨cσ (ψ.symm (0, (fun i ↦ y (σ4 i), d))), ⟨_, hmemP 0 _ d K₃.zero_mem hy, rfl⟩,
        (hact (ψ.symm (0, (fun i ↦ y (σ4 i), d))) 0 _ d (ψ.apply_symm_apply _)).trans <| by
          congr 1; exact Prod.ext (funext fun _ ↦ by simp) (Prod.ext (funext fun _ ↦ by simp) rfl)⟩
    have hm0 := hK3_mem _ hg3_0; have hm1 := hK3_mem _ hg3_1
    have hL0 : (D 4).glueLabelEquiv (isSimplyLaced_D 4) 0 = 0 :=
      (D 4).glueLabelEquiv_zero (isSimplyLaced_D 4)
    have hz00 : zmod6EquivProd.symm (0, 0) = (0 : ZMod 6) := by decide
    have hz10 : zmod6EquivProd.symm (1, 0) = (4 : ZMod 6) := by decide
    have hz20 : zmod6EquivProd.symm (2, 0) = (2 : ZMod 6) := by decide
    have hz01 : zmod6EquivProd.symm (0, 1) = (3 : ZMod 6) := by decide
    rcases hl' with rfl | rfl | rfl | rfl | rfl | rfl
    · exact hmem_of 2 0 2 4 0 _ hm0 hz20 hz00 hz20 hz10 hL0.symm rfl
    · exact hmem_of 2 4 0 2 0 _ (K.add_mem hm0 (K.nsmul_mem hm1 2))
        (by change zmod6EquivProd.symm (2, 0) + 2 • zmod6EquivProd.symm (0, 0) = 2
            rw [hz20, hz00]; decide)
        (by change zmod6EquivProd.symm (0, 0) + 2 • zmod6EquivProd.symm (2, 0) = 4
            rw [hz00, hz20]; decide)
        (by change zmod6EquivProd.symm (2, 0) + 2 • zmod6EquivProd.symm (2, 0) = 0
            rw [hz20]; decide)
        (by change zmod6EquivProd.symm (1, 0) + 2 • zmod6EquivProd.symm (2, 0) = 2
            rw [hz10, hz20]; decide)
        (by change (0 : (D 4).glueAlphabet (isSimplyLaced_D 4)) + 2 • 0 = _; simp [hL0]) rfl
    · exact hmem_of 2 2 4 0 0 _ (K.add_mem hm0 hm1)
        (by change zmod6EquivProd.symm (2, 0) + zmod6EquivProd.symm (0, 0) = 2
            rw [hz20, hz00]; decide)
        (by change zmod6EquivProd.symm (0, 0) + zmod6EquivProd.symm (2, 0) = 2
            rw [hz00, hz20]; decide)
        (by change zmod6EquivProd.symm (2, 0) + zmod6EquivProd.symm (2, 0) = 4
            rw [hz20]; decide)
        (by change zmod6EquivProd.symm (1, 0) + zmod6EquivProd.symm (2, 0) = 0
            rw [hz10, hz20]; decide)
        (by change (0 : (D 4).glueAlphabet (isSimplyLaced_D 4)) + 0 = _; simp [hL0]) rfl
    · exact hmem_of 3 3 0 0 1 _ (hK2_mem _ _ h₁) hz01 hz01 hz00 hz00 hgD1 rfl
    · exact hmem_of 3 0 3 0 2 _ (hK2_mem _ _ h₂) hz01 hz00 hz01 hz00 hgD2 rfl
    · exact hmem_of 3 0 0 3 3 _ (hK2_mem _ _ h₃) hz01 hz00 hz00 hz01 hgD3 rfl
  have hK_eq : K = H₂ := (addSubgroup_eq_of_le_of_natCard_eq hK_le <|
    ((AddSubgroup.card_map_of_injective φ.toAddEquiv.injective).trans
      (natCard_of_isLagrangian .a5FourthD4
        RootfulNiemeierType.a5FourthD4.isLagrangian_glueSubgroup)).trans
      ((AddSubgroup.card_map_of_injective gPi.injective).trans
        ((AddSubgroup.card_map_of_injective cσ.toAddEquiv.injective).trans hcard₁)).symm).symm
  have hK_iso : (FiniteQuadraticModule.pi fun i ↦ (t i).glueAlphabet (ht i)).IsIsotropic K :=
    hK_eq ▸ hH₂
  have eA := gluedLatticeIsometryOfEq t ht hv H₁ hL₁.isIsotropic hv hH₁' σ5 hσ5 fun w ↦
    ⟨fun ⟨x, hx, hx'⟩ ↦ cσ.injective hx' ▸ hx, fun hw ↦ ⟨w, hw, rfl⟩⟩
  have eBC := gluedLatticePiIsometry t ht hv H₁' hH₁' hv hK_iso
    (fun i ↦ match i with
      | 0 => Isometry.unitsSMul (u4' 0) _ | 1 => Isometry.unitsSMul (u4' 1) _
      | 2 => Isometry.unitsSMul (u4' 2) _ | 3 => Isometry.unitsSMul (u4' 3) _ | 4 => fD)
    gPiFun
    (fun i ↦ match i with
      | 0 => fun x ↦ glueAlphabetIsometry_unitsSMul (hv 0) (ht 0) (u4' 0) x
      | 1 => fun x ↦ glueAlphabetIsometry_unitsSMul (hv 1) (ht 1) (u4' 1) x
      | 2 => fun x ↦ glueAlphabetIsometry_unitsSMul (hv 2) (ht 2) (u4' 2) x
      | 3 => fun x ↦ glueAlphabetIsometry_unitsSMul (hv 3) (ht 3) (u4' 3) x
      | 4 => hfgD)
    (fun w ↦ ⟨fun ⟨x, hx, hx'⟩ ↦ gPi.injective hx' ▸ hx, fun hw ↦ ⟨w, hw, rfl⟩⟩)
  exact ⟨(eA.trans eBC).trans (gluedLattice_isometry_of_subgroup_eq hv hK_iso hH₂ hK_eq)⟩

/-! ### Case 5: `A₃⁸` (`a3Eighth`) -/

private def mod2Hom : ZMod 4 →+ ZMod 2 :=
  (ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2)).toAddMonoidHom

private def twoMulHom : ZMod 2 →+ ZMod 4 :=
  AddMonoidHom.mk' (fun a ↦ 2 * (a.val : ZMod 4)) (by decide)

private def piMod2 : (Fin 8 → ZMod 4) →+ (Fin 8 → ZMod 2) :=
  AddMonoidHom.mk' (fun x i ↦ mod2Hom (x i)) fun _ _ ↦ by ext i; exact map_add mod2Hom _ _

private def piTwoMul : (Fin 8 → ZMod 2) →+ (Fin 8 → ZMod 4) :=
  AddMonoidHom.mk' (fun y i ↦ twoMulHom (y i)) fun _ _ ↦ by ext i; exact map_add twoMulHom _ _

private theorem piTwoMul_inj : Function.Injective piTwoMul := fun _ _ h ↦ funext fun i ↦
  (by decide : ∀ a b : ZMod 2, twoMulHom a = twoMulHom b → a = b) _ _ (congrFun h i)

private theorem piTwoMul_piMod2 (x : Fin 8 → ZMod 4) : piTwoMul (piMod2 x) = 2 • x := funext fun i ↦
  (by decide : ∀ a : ZMod 4, twoMulHom (mod2Hom a) = 2 • a) (x i)

private theorem piMod2_piTwoMul (y : Fin 8 → ZMod 2) : piMod2 (piTwoMul y) = 0 := funext fun i ↦
  (by decide : ∀ a : ZMod 2, mod2Hom (twoMulHom a) = 0) (y i)

private theorem a3Eighth_card_K_eq_16 (H : AddSubgroup (Fin 8 → ZMod 4)) (hcard : Nat.card H = 256)
    (hiso : ∀ w ∈ H, ∃ k : ℤ, ∑ i : Fin 8, (A 3).glueMinimum (isSimplyLaced_A 3) (w i) = 2 * k)
    (hmin : ∀ w ∈ H, w ≠ 0 → 4 ≤ ∑ i : Fin 8, (A 3).glueMinimum (isSimplyLaced_A 3) (w i)) :
    Nat.card (H.comap piTwoMul) = 16 ∧ H.map piMod2 = H.comap piTwoMul ∧
      ∀ y ∈ H.comap piTwoMul, y ≠ 0 → 4 ≤ hammingNorm y ∧ Even (hammingNorm y) := by
  let B := H.map piMod2; let K := H.comap piTwoMul
  have hBK : B ≤ K := by
    rintro _ ⟨x, hx, rfl⟩; change piTwoMul (piMod2 x) ∈ H
    rw [piTwoMul_piMod2]; exact H.nsmul_mem hx 2
  have hmul_card : Nat.card B * Nat.card K = 256 := by
    let f : H →+ Fin 8 → ZMod 2 := piMod2.comp H.subtype
    have hrange : f.range = B := by ext y; simp [f, B]
    have hker : Nat.card f.ker = Nat.card K := by
      refine Nat.card_congr
        (Equiv.ofBijective (fun x : K ↦ ⟨⟨piTwoMul x.1, x.2⟩, piMod2_piTwoMul x.1⟩)
          ⟨fun _ _ h ↦ Subtype.ext (piTwoMul_inj (congrArg (fun z ↦ z.1.1) h)),
           fun ⟨⟨w, hw⟩, hw0⟩ ↦ ?_⟩).symm
      choose y hy using fun i : Fin 8 ↦
        (by decide : ∀ b : ZMod 4, mod2Hom b = 0 → ∃ a : ZMod 2, twoMulHom a = b)
          (w i) (congrFun hw0 i)
      exact ⟨⟨y, show piTwoMul y ∈ H from (funext hy : piTwoMul y = w).symm ▸ hw⟩,
        Subtype.ext (Subtype.ext (funext hy))⟩
    have h1 := AddSubgroup.card_mul_index f.ker
    rw [(AddSubgroup.index_eq_card f.ker).trans (Nat.card_congr
      (QuotientAddGroup.quotientKerEquivRange f).toEquiv), hrange, hker, hcard] at h1; linarith
  have hgm_ι : ∀ y : Fin 8 → ZMod 2,
      ∑ i : Fin 8, (A 3).glueMinimum (isSimplyLaced_A 3) (piTwoMul y i) =
        (hammingNorm y : ℚ) := fun y ↦ by
    have h1 : ∀ a : ZMod 2, (A 3).glueMinimum (isSimplyLaced_A 3) (twoMulHom a) =
        if a ≠ 0 then 1 else 0 := fun a ↦ by
      rcases (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) a with rfl | rfl
      · rw [glueMinimum_A, show twoMulHom 0 = (0 : ZMod 4) by decide]; norm_num
      · rw [glueMinimum_A, show twoMulHom 1 = (2 : ZMod 4) by decide,
          show (2 : ZMod 4).val = 2 by decide]; norm_num
    simp only [piTwoMul, AddMonoidHom.mk'_apply, h1, hammingNorm, Finset.card_filter, Nat.cast_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> simp
  have hK_wt : ∀ y ∈ K, y ≠ 0 → 4 ≤ hammingNorm y ∧ Even (hammingNorm y) := fun y hy hy0 ↦ by
    have hm := hmin (piTwoMul y) hy fun h ↦ hy0 (piTwoMul_inj (h.trans (map_zero piTwoMul).symm))
    obtain ⟨m, hm2⟩ := hiso (piTwoMul y) hy; rw [hgm_ι] at hm hm2
    have hm2z : (hammingNorm y : ℤ) = 2 * m := by exact_mod_cast hm2
    exact ⟨by exact_mod_cast hm, Nat.even_iff.mpr (by omega)⟩
  have hK_le16 : Nat.card K ≤ 16 := by
    let δ : Option (Fin 7) → Fin 7 → ZMod 2 := fun o i ↦ o.elim 0 (fun j ↦ if i = j then 1 else 0)
    let pack : K × Option (Fin 7) → (Fin 7 → ZMod 2) := fun ⟨x, o⟩ i ↦ x.1 i.castSucc + δ o i
    have hpack : Function.Injective pack := fun ⟨x, o₁⟩ ⟨y, o₂⟩ hEq ↦ by
      have hxy : x = y := by
        by_contra hne
        have h4 := (hK_wt (x.1 - y.1) (K.sub_mem x.2 y.2)
          (sub_ne_zero.mpr (mt Subtype.ext hne))).1
        let s : Option (Fin 7) → Finset (Fin 8) := fun o ↦ o.elim ∅ (fun j ↦ {j.castSucc})
        have hsub : (Finset.univ.filter fun l : Fin 8 ↦ (x.1 - y.1) l ≠ 0) ⊆
            ({(7 : Fin 8)} ∪ s o₁) ∪ s o₂ := fun l hl ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Pi.sub_apply] at hl
          by_cases hl7 : l = 7
          · simp [hl7]
          · let i : Fin 7 := ⟨l.1, by omega⟩
            have hli : l = i.castSucc := Fin.ext rfl
            by_cases h1 : o₁ = some i
            · simp [hli, h1, s]
            · by_cases h2 : o₂ = some i
              · simp [hli, h2, s]
              · exfalso
                have hd1 : δ o₁ i = 0 := by cases o₁ with | none => rfl | some j =>
                  exact ite_eq_right fun hij ↦ h1 (congrArg some hij.symm)
                have hd2 : δ o₂ i = 0 := by cases o₂ with | none => rfl | some j =>
                  exact ite_eq_right fun hij ↦ h2 (congrArg some hij.symm)
                have hci := congrFun hEq i
                simp only [pack, hd1, hd2, add_zero] at hci
                exact hl (sub_eq_zero.mpr (hli ▸ hci))
        have hsc : ∀ o, (s o).card ≤ 1 := fun o ↦ by cases o <;> simp [s]
        have hle := (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
          (Nat.add_le_add_right (Finset.card_union_le _ _) _))
        rw [Finset.card_singleton] at hle; have := hsc o₁; have := hsc o₂
        rw [hammingNorm] at h4; omega
      subst hxy; refine Prod.ext rfl ?_
      have hδ : ∀ i : Fin 7, δ o₁ i = δ o₂ i := fun i ↦ add_left_cancel (congrFun hEq i)
      cases o₁ with
      | none => cases o₂ with
        | none => rfl
        | some j => exact absurd (by simpa [δ] using hδ j) (by decide : (0 : ZMod 2) ≠ 1)
      | some j₁ => cases o₂ with
        | none => exact absurd (by simpa [δ] using hδ j₁) (by decide : (1 : ZMod 2) ≠ 0)
        | some j₂ =>
          have hj := hδ j₁; simp only [δ, Option.elim_some, ↓reduceIte] at hj
          by_contra hne; rw [ite_eq_right (fun h ↦ hne (congrArg some h))] at hj
          exact (by decide : (1 : ZMod 2) ≠ 0) hj
    have hle := Nat.card_le_card_of_injective pack hpack
    rw [Nat.card_prod, show Nat.card (Option (Fin 7)) = 8 by simp,
      show Nat.card (Fin 7 → ZMod 2) = 128 by simp] at hle; omega
  have hB_le : Nat.card B ≤ Nat.card K :=
    Nat.card_le_card_of_injective _ (AddSubgroup.inclusion_injective hBK)
  have hK16 : Nat.card K = 16 := by nlinarith
  have hB16 : Nat.card B = 16 := by nlinarith
  exact ⟨hK16, addSubgroup_eq_of_le_of_natCard_eq hBK (hB16.trans hK16.symm), hK_wt⟩

private theorem a3Eighth_lift_basis (H₂ : AddSubgroup (Fin 8 → ZMod 4))
    (hH₂_min : ∀ w ∈ H₂, w ≠ 0 → 4 ≤ ∑ i : Fin 8, (A 3).glueMinimum (isSimplyLaced_A 3) (w i))
    (target : Equiv.Perm (Fin 4)) (c : Fin 4 → Fin 8 → ZMod 2)
    (hc_mem_B2 : ∀ k, ∃ w ∈ H₂, piMod2 w = c k) (hc_mem_ι : ∀ k, piTwoMul (c k) ∈ H₂)
    (hcsys : ∀ i j : Fin 4, c i (Fin.castLE (by decide : 4 ≤ 8) j) = if j = i then 1 else 0)
    (hct0 : ∀ k : Fin 4, c k (Fin.natAdd 4 (target k)) = 0)
    (hct1 : ∀ k m : Fin 4, m ≠ k → c k (Fin.natAdd 4 (target m)) = 1) (k : Fin 4) :
    ∃ w ∈ H₂,
      (∀ j : Fin 4, w (Fin.castLE (by decide : 4 ≤ 8) j) = if j = k then 1 else 0) ∧
      w (Fin.natAdd 4 (target k)) = 2 ∧
      ∀ m : Fin 4, m ≠ k →
        (w (Fin.natAdd 4 (target m)) = 1 ∨ w (Fin.natAdd 4 (target m)) = 3) := by
  obtain ⟨w₀, hw₀H, hw₀π⟩ := hc_mem_B2 k
  let w₁ : Fin 8 → ZMod 4 := if w₀ (Fin.castLE (by decide : 4 ≤ 8) k) = 1 then w₀ else -w₀
  have hw₁H : w₁ ∈ H₂ := by dsimp only [w₁]; split_ifs; · exact hw₀H
                            · exact H₂.neg_mem hw₀H
  have hw₁π : piMod2 w₁ = c k := by
    dsimp only [w₁]; split_ifs; · exact hw₀π
    · ext i; simp only [piMod2, AddMonoidHom.mk'_apply, Pi.neg_apply, map_neg,
        show mod2Hom (w₀ i) = c k i from congrFun hw₀π i]
      exact (by decide : ∀ a : ZMod 2, -a = a) (c k i)
  have hw₁k : w₁ (Fin.castLE (by decide : 4 ≤ 8) k) = 1 := by
    rcases (by decide : ∀ a : ZMod 4, mod2Hom a = 1 → a = 1 ∨ a = 3) _
        ((congrFun hw₀π _).trans (by simpa using hcsys k k)) with h | h
    · simp [w₁, h]
    · simp only [w₁, h, show (3 : ZMod 4) ≠ 1 by decide, ↓reduceIte, Pi.neg_apply]; decide
  let s : Fin 4 → Fin 8 → ZMod 4 := fun j ↦
    if w₁ (Fin.castLE (by decide : 4 ≤ 8) j) = 2 then piTwoMul (c j) else 0
  let w : Fin 8 → ZMod 4 := w₁ + ∑ j : Fin 4, s j
  have hwH : w ∈ H₂ := H₂.add_mem hw₁H (H₂.sum_mem fun j _ ↦ by
    dsimp only [s]; split_ifs; · exact hc_mem_ι j
    · exact H₂.zero_mem)
  have hwπ : piMod2 w = c k := by
    rw [map_add, hw₁π, map_sum, Finset.sum_eq_zero (fun j _ ↦ by
      dsimp only [s]; split_ifs; · exact piMod2_piTwoMul (c j)
      · exact map_zero piMod2), add_zero]
  have h2m1 : twoMulHom 1 = 2 := by decide
  have h2m0 : twoMulHom 0 = 0 := by decide
  have hwsys : ∀ j : Fin 4, w (Fin.castLE (by decide : 4 ≤ 8) j) =
      if j = k then 1 else 0 := fun j ↦ by
    have hsum_j : (∑ l : Fin 4, s l (Fin.castLE (by decide : 4 ≤ 8) j)) =
        if w₁ (Fin.castLE (by decide : 4 ≤ 8) j) = 2 then 2 else 0 := by
      rw [Finset.sum_eq_single j]
      · dsimp only [s]; split_ifs
        · change twoMulHom (c j (Fin.castLE _ j)) = 2; rw [hcsys j j, ite_eq_left rfl, h2m1]
        · rfl
      · intro l _ hlj; dsimp only [s]; split_ifs
        · change twoMulHom (c l (Fin.castLE _ j)) = 0
          rw [hcsys l j, ite_eq_right (Ne.symm hlj), h2m0]
        · rfl
      · intro h; exact absurd (Finset.mem_univ j) h
    have hval : w (Fin.castLE (by decide : 4 ≤ 8) j) =
        w₁ (Fin.castLE (by decide : 4 ≤ 8) j) +
          ∑ l : Fin 4, s l (Fin.castLE (by decide : 4 ≤ 8) j) := by
      simp only [w, Pi.add_apply, Finset.sum_apply]
    rw [hval, hsum_j]; by_cases hjk : j = k
    · subst hjk
      rw [hw₁k, ite_eq_left rfl, ite_eq_right (by decide : (1 : ZMod 4) ≠ 2), add_zero]
    · rw [ite_eq_right hjk]
      rcases (by decide : ∀ a : ZMod 4, mod2Hom a = 0 → a = 0 ∨ a = 2) _
          ((congrFun hw₁π _).trans (by rw [hcsys k j, ite_eq_right hjk])) with h | h
      · rw [h, ite_eq_right (by decide : (0 : ZMod 4) ≠ 2)]; decide
      · rw [h, ite_eq_left rfl]; decide
  have hwm : ∀ m : Fin 4, m ≠ k →
      w (Fin.natAdd 4 (target m)) = 1 ∨ w (Fin.natAdd 4 (target m)) = 3 := fun m hmk ↦
    (by decide : ∀ a : ZMod 4, mod2Hom a = 1 → a = 1 ∨ a = 3) _
      ((congrFun hwπ _).trans (hct1 k m hmk))
  have hwk2 : w (Fin.natAdd 4 (target k)) = 2 := by
    refine ((by decide : ∀ a : ZMod 4, mod2Hom a = 0 → a = 0 ∨ a = 2) _
      ((congrFun hwπ _).trans (hct0 k))).resolve_left fun h0 ↦ ?_
    have hm := hH₂_min w hwH fun h ↦
      (by decide : (0 : ZMod 4) ≠ 1) (by simpa [h] using hwsys k)
    have hA3_0 : (A 3).glueMinimum (isSimplyLaced_A 3) (0 : ZMod 4) = 0 := by
      rw [glueMinimum_A]; norm_num
    have hA3_1 : (A 3).glueMinimum (isSimplyLaced_A 3) (1 : ZMod 4) = 3 / 4 := by
      rw [glueMinimum_A, show (1 : ZMod 4).val = 1 by decide]; norm_num
    have hA3_3 : (A 3).glueMinimum (isSimplyLaced_A 3) (3 : ZMod 4) = 3 / 4 := by
      rw [glueMinimum_A, show (3 : ZMod 4).val = 3 by decide]; norm_num
    have hsplit : ∑ i : Fin 8, (A 3).glueMinimum (isSimplyLaced_A 3) (w i) =
        (∑ j : Fin 4, (A 3).glueMinimum (isSimplyLaced_A 3)
          (w (Fin.castLE (by decide : 4 ≤ 8) j))) +
        (∑ m : Fin 4, (A 3).glueMinimum (isSimplyLaced_A 3)
          (w (Fin.natAdd 4 (target m)))) :=
      (Fin.sum_univ_add (a := 4) (b := 4)
        (fun i : Fin 8 ↦ (A 3).glueMinimum (isSimplyLaced_A 3) (w i))).trans <|
        congrArg (_ + ·) (Equiv.sum_comp target
          (fun m : Fin 4 ↦ (A 3).glueMinimum (isSimplyLaced_A 3) (w (Fin.natAdd 4 m)))).symm
    have hs1 : ∑ j : Fin 4, (A 3).glueMinimum (isSimplyLaced_A 3)
        (w (Fin.castLE (by decide : 4 ≤ 8) j)) = 3 / 4 := by
      rw [Finset.sum_eq_single k (fun j _ hjk ↦ by rw [hwsys j, ite_eq_right hjk, hA3_0])
        (fun h ↦ absurd (Finset.mem_univ k) h), hwsys k, ite_eq_left rfl, hA3_1]
    have hs2 : ∑ m : Fin 4, (A 3).glueMinimum (isSimplyLaced_A 3)
        (w (Fin.natAdd 4 (target m))) = 9 / 4 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k), h0, hA3_0, zero_add]
      have hcongr : ∑ m ∈ Finset.univ.erase k,
          (A 3).glueMinimum (isSimplyLaced_A 3) (w (Fin.natAdd 4 (target m))) =
          ∑ _ ∈ Finset.univ.erase k, (3 / 4 : ℚ) :=
        Finset.sum_congr rfl fun m hm ↦ by
          rcases hwm m (Finset.mem_erase.mp hm).1 with h | h <;> rw [h]
          · exact hA3_1
          · exact hA3_3
      rw [hcongr, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ k),
        Finset.card_univ, Fintype.card_fin]
      norm_num
    rw [hsplit, hs1, hs2] at hm; linarith
  exact ⟨w, hwH, hwsys, hwk2, hwm⟩

private theorem a3Eighth_normalize_rows (H₂ : AddSubgroup (Fin 8 → ZMod 4))
    (hH₂_pair : ∀ x ∈ H₂, ∀ y ∈ H₂, ∑ i : Fin 8, x i * y i = 0)
    (w : Fin 4 → Fin 8 → ZMod 4) (hwH : ∀ k, w k ∈ H₂)
    (hwsys : ∀ k j : Fin 4, w k (Fin.castLE (by decide : 4 ≤ 8) j) = if j = k then 1 else 0)
    (hw2 : w 0 5 = 2 ∧ w 1 7 = 2 ∧ w 2 4 = 2 ∧ w 3 6 = 2)
    (hwodd : (w 0 4 = 1 ∨ w 0 4 = 3) ∧ (w 0 6 = 1 ∨ w 0 6 = 3) ∧ (w 0 7 = 1 ∨ w 0 7 = 3) ∧
      (w 1 4 = 1 ∨ w 1 4 = 3) ∧ (w 1 5 = 1 ∨ w 1 5 = 3) ∧
      (w 2 5 = 1 ∨ w 2 5 = 3) ∧ (w 2 6 = 1 ∨ w 2 6 = 3) ∧ (w 2 7 = 1 ∨ w 2 7 = 3) ∧
      (w 3 4 = 1 ∨ w 3 4 = 3) ∧ (w 3 5 = 1 ∨ w 3 5 = 3) ∧ (w 3 7 = 1 ∨ w 3 7 = 3)) :
    ∃ uFin : Fin 8 → ℤˣ,
      ![(1 : ZMod 4), 0, 0, 0, 1, 2, 1, 3] ∈
        H₂.map (signedPermAddEquiv (n := 3) uFin (Equiv.refl _)).toAddMonoidHom ∧
      ![(0 : ZMod 4), 1, 0, 0, 1, 1, 3, 2] ∈
        H₂.map (signedPermAddEquiv (n := 3) uFin (Equiv.refl _)).toAddMonoidHom ∧
      ![(0 : ZMod 4), 0, 1, 0, 2, 3, 3, 3] ∈
        H₂.map (signedPermAddEquiv (n := 3) uFin (Equiv.refl _)).toAddMonoidHom ∧
      ![(0 : ZMod 4), 0, 0, 1, 1, 3, 2, 1] ∈
        H₂.map (signedPermAddEquiv (n := 3) uFin (Equiv.refl _)).toAddMonoidHom := by
  rcases hw2 with ⟨hw05, hw17, hw24, hw36⟩
  rcases hwodd with ⟨hw04, hw06, hw07, hw14, hw15, hw25, hw26, hw27, hw34, hw35, hw37⟩
  let u4 : ℤˣ := if w 0 4 = 1 then 1 else -1
  let u6 : ℤˣ := if w 0 6 = 1 then 1 else -1
  let u7 : ℤˣ := if w 0 7 = 3 then 1 else -1
  let u1 : ℤˣ := if u4 • w 1 4 = 1 then 1 else -1
  let u5 : ℤˣ := if u1 • w 1 5 = 1 then 1 else -1
  let u2 : ℤˣ := if u5 • w 2 5 = 3 then 1 else -1
  let u3 : ℤˣ := if u4 • w 3 4 = 1 then 1 else -1
  let uFin : Fin 8 → ℤˣ := ![1, u1, u2, u3, u4, u5, u6, u7]
  let H₃ := H₂.map (signedPermAddEquiv (n := 3) uFin (Equiv.refl _)).toAddMonoidHom
  have hpair₃ : ∀ x ∈ H₃, ∀ y ∈ H₃, ∑ i : Fin 8, x i * y i = 0 := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩; exact pair_signedPerm_eq _ _ (hH₂_pair x hx y hy)
  let y : Fin 4 → Fin 8 → ZMod 4 := fun k ↦
    signedPermAddEquiv (n := 3) uFin (Equiv.refl _)
      (uFin (Fin.castLE (by decide : 4 ≤ 8) k) • w k)
  have hyH : ∀ k, y k ∈ H₃ := fun k ↦
    ⟨uFin (Fin.castLE (by decide : 4 ≤ 8) k) • w k,
      (Units.smul_def (uFin (Fin.castLE (by decide : 4 ≤ 8) k)) (w k)).symm ▸
        H₂.zsmul_mem (hwH k) (uFin (Fin.castLE (by decide : 4 ≤ 8) k) : ℤ), rfl⟩
  have hy_apply : ∀ (k : Fin 4) (j : Fin 8),
      y k j = uFin j • uFin (Fin.castLE (by decide : 4 ≤ 8) k) • w k j := fun k j ↦ by
    dsimp only [y]
    rw [signedPermAddEquiv_apply, Equiv.refl_symm, Equiv.refl_apply, Pi.smul_apply]
  have hysys : ∀ k j : Fin 4, y k (Fin.castLE (by decide : 4 ≤ 8) j) =
      if j = k then 1 else 0 := fun k j ↦ by
    rw [hy_apply, hwsys k j]
    split_ifs with h
    · subst h; exact units_smul_units_smul _ _
    · rw [smul_zero, smul_zero]
  have hsm_odd : ∀ (v : ℤˣ) (a : ZMod 4), (a = 1 ∨ a = 3) → (v • a = 1 ∨ v • a = 3) :=
    fun v a ha ↦ by
    rcases Int.units_eq_one_or v with rfl | rfl <;> rcases ha with rfl | rfl <;> decide
  have hsm_two : ∀ (v : ℤˣ), v • (2 : ZMod 4) = 2 := fun v ↦ by
    rcases Int.units_eq_one_or v with rfl | rfl <;> decide
  have hn1 : ∀ a : ZMod 4, a = 1 ∨ a = 3 → (if a = 1 then (1 : ℤˣ) else -1) • a = 1 := by
    intro a ha; rcases ha with rfl | rfl <;> decide
  have hn3 : ∀ a : ZMod 4, a = 1 ∨ a = 3 → (if a = 3 then (1 : ℤˣ) else -1) • a = 3 := by
    intro a ha; rcases ha with rfl | rfl <;> decide
  have hy0 : y 0 = ![(1 : ZMod 4), 0, 0, 0, 1, 2, 1, 3] := by
    ext i; fin_cases i
    · exact hysys 0 0
    · exact hysys 0 1
    · exact hysys 0 2
    · exact hysys 0 3
    · rw [hy_apply]; change u4 • (1 : ℤˣ) • w 0 4 = 1
      rw [one_smul]; exact hn1 _ hw04
    · rw [hy_apply]; change u5 • (1 : ℤˣ) • w 0 5 = 2
      rw [hw05, one_smul, hsm_two]
    · rw [hy_apply]; change u6 • (1 : ℤˣ) • w 0 6 = 1
      rw [one_smul]; exact hn1 _ hw06
    · rw [hy_apply]; change u7 • (1 : ℤˣ) • w 0 7 = 3
      rw [one_smul]; exact hn3 _ hw07
  have hy1 : y 1 = ![(0 : ZMod 4), 1, 0, 0, 1, 1, 3, 2] := by
    have h10 : y 1 0 = 0 := hysys 1 0; have h11 : y 1 1 = 1 := hysys 1 1
    have h12 : y 1 2 = 0 := hysys 1 2; have h13 : y 1 3 = 0 := hysys 1 3
    have h14 : y 1 4 = 1 := by
      rw [hy_apply]; change u4 • u1 • w 1 4 = 1
      rw [smul_comm]; exact hn1 _ (hsm_odd u4 _ hw14)
    have h15 : y 1 5 = 1 := by
      rw [hy_apply]; change u5 • u1 • w 1 5 = 1
      exact hn1 _ (hsm_odd u1 _ hw15)
    have h17 : y 1 7 = 2 := by
      rw [hy_apply]; change u7 • u1 • w 1 7 = 2
      rw [hw17, hsm_two, hsm_two]
    have h16 : y 1 6 = 3 := by
      have hp := hpair₃ (y 0) (hyH 0) (y 1) (hyH 1); rw [hy0, Fin.sum_univ_eight] at hp
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, h10, h11, h12, h13,
        h14, h15, h17] at hp
      exact (by decide : ∀ a : ZMod 4,
        1 * 0 + 0 * 1 + 0 * 0 + 0 * 0 + 1 * 1 + 2 * 1 + 1 * a + 3 * 2 = 0 → a = 3) (y 1 6) hp
    ext i; fin_cases i <;>
      first | exact h10 | exact h11 | exact h12 | exact h13
            | exact h14 | exact h15 | exact h16 | exact h17
  have hy2 : y 2 = ![(0 : ZMod 4), 0, 1, 0, 2, 3, 3, 3] := by
    have h20 : y 2 0 = 0 := hysys 2 0; have h21 : y 2 1 = 0 := hysys 2 1
    have h22 : y 2 2 = 1 := hysys 2 2; have h23 : y 2 3 = 0 := hysys 2 3
    have h24 : y 2 4 = 2 := by
      rw [hy_apply]; change u4 • u2 • w 2 4 = 2
      rw [hw24, hsm_two, hsm_two]
    have h25 : y 2 5 = 3 := by
      rw [hy_apply]; change u5 • u2 • w 2 5 = 3
      rw [smul_comm]; exact hn3 _ (hsm_odd u5 _ hw25)
    have hp02 := hpair₃ (y 0) (hyH 0) (y 2) (hyH 2)
    have hp12 := hpair₃ (y 1) (hyH 1) (y 2) (hyH 2)
    rw [hy0, Fin.sum_univ_eight] at hp02; rw [hy1, Fin.sum_univ_eight] at hp12
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, h20, h21, h22, h23,
      h24, h25] at hp02 hp12
    have h267 : y 2 6 = 3 ∧ y 2 7 = 3 := by
      have ho6 : y 2 6 = 1 ∨ y 2 6 = 3 := by
        rw [hy_apply]; exact hsm_odd u6 _ (hsm_odd u2 _ hw26)
      have ho7 : y 2 7 = 1 ∨ y 2 7 = 3 := by
        rw [hy_apply]; exact hsm_odd u7 _ (hsm_odd u2 _ hw27)
      rcases ho6 with h6 | h6 <;> rcases ho7 with h7 | h7 <;>
        rw [h6, h7] at hp02 hp12 <;>
        first | exact ⟨h6, h7⟩ | exact absurd hp02 (by decide) | exact absurd hp12 (by decide)
    ext i; fin_cases i <;>
      first | exact h20 | exact h21 | exact h22 | exact h23
            | exact h24 | exact h25 | exact h267.1 | exact h267.2
  have hy3 : y 3 = ![(0 : ZMod 4), 0, 0, 1, 1, 3, 2, 1] := by
    have h30 : y 3 0 = 0 := hysys 3 0; have h31 : y 3 1 = 0 := hysys 3 1
    have h32 : y 3 2 = 0 := hysys 3 2; have h33 : y 3 3 = 1 := hysys 3 3
    have h34 : y 3 4 = 1 := by
      rw [hy_apply]; change u4 • u3 • w 3 4 = 1
      rw [smul_comm]; exact hn1 _ (hsm_odd u4 _ hw34)
    have h36 : y 3 6 = 2 := by
      rw [hy_apply]; change u6 • u3 • w 3 6 = 2
      rw [hw36, hsm_two, hsm_two]
    have hp03 := hpair₃ (y 0) (hyH 0) (y 3) (hyH 3)
    have hp13 := hpair₃ (y 1) (hyH 1) (y 3) (hyH 3)
    rw [hy0, Fin.sum_univ_eight] at hp03; rw [hy1, Fin.sum_univ_eight] at hp13
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, h30, h31, h32, h33,
      h34, h36] at hp03 hp13
    have h357 : y 3 5 = 3 ∧ y 3 7 = 1 := by
      have ho5 : y 3 5 = 1 ∨ y 3 5 = 3 := by
        rw [hy_apply]; exact hsm_odd u5 _ (hsm_odd u3 _ hw35)
      have ho7 : y 3 7 = 1 ∨ y 3 7 = 3 := by
        rw [hy_apply]; exact hsm_odd u7 _ (hsm_odd u3 _ hw37)
      rcases ho5 with h5 | h5 <;> rcases ho7 with h7 | h7 <;>
        rw [h5, h7] at hp03 hp13 <;>
        first | exact ⟨h5, h7⟩ | exact absurd hp03 (by decide) | exact absurd hp13 (by decide)
    ext i; fin_cases i <;>
      first | exact h30 | exact h31 | exact h32 | exact h33
            | exact h34 | exact h357.1 | exact h36 | exact h357.2
  exact ⟨uFin, hy0 ▸ hyH 0, hy1 ▸ hyH 1, hy2 ▸ hyH 2, hy3 ▸ hyH 3⟩

private theorem a3Eighth_unique_explicit (H : AddSubgroup (Fin 8 → ZMod 4))
    (hcard : Nat.card H = 256) (hpair : ∀ x ∈ H, ∀ y ∈ H, ∑ i : Fin 8, x i * y i = 0)
    (hiso : ∀ w ∈ H, ∃ k : ℤ, ∑ i : Fin 8, (A 3).glueMinimum (isSimplyLaced_A 3) (w i) = 2 * k)
    (hmin : ∀ w ∈ H, w ≠ 0 → 4 ≤ ∑ i : Fin 8, (A 3).glueMinimum (isSimplyLaced_A 3) (w i)) :
    ∃ (u : Fin 8 → ℤˣ) (σ : Equiv.Perm (Fin 8)),
      ![(1 : ZMod 4), 0, 0, 0, 1, 2, 1, 3] ∈
        H.map (signedPermAddEquiv (n := 3) u σ).toAddMonoidHom ∧
      ![(0 : ZMod 4), 1, 0, 0, 1, 1, 3, 2] ∈
        H.map (signedPermAddEquiv (n := 3) u σ).toAddMonoidHom ∧
      ![(0 : ZMod 4), 0, 1, 0, 2, 3, 3, 3] ∈
        H.map (signedPermAddEquiv (n := 3) u σ).toAddMonoidHom ∧
      ![(0 : ZMod 4), 0, 0, 1, 1, 3, 2, 1] ∈
        H.map (signedPermAddEquiv (n := 3) u σ).toAddMonoidHom := by
  let K := H.comap piTwoMul
  obtain ⟨hcardK, hBK_eq, hK_wt⟩ := a3Eighth_card_K_eq_16 H hcard hiso hmin
  obtain ⟨σ₀, b, hbK, hb_sys⟩ :=
    systematic_basis_zmod (by decide : Nat.Prime 2) (by decide : 4 ≤ 8) K
      (by rw [hcardK]; norm_num)
  let H₁ := H.map (signedPermAddEquiv (n := 3) (fun _ ↦ 1) σ₀.symm).toAddMonoidHom
  let b' : Fin 4 → Fin 8 → ZMod 2 := fun k j ↦ b k (σ₀ j)
  have hwt_b' : ∀ x : Fin 8 → ZMod 2, (fun i ↦ x (σ₀.symm i)) ∈ K → x ≠ 0 →
      4 ≤ hammingNorm x ∧ Even (hammingNorm x) := fun x hx hx0 ↦
    hammingNorm_comp_perm σ₀.symm x ▸
      hK_wt _ hx fun h ↦ hx0 (funext fun i ↦ by simpa using congrFun h (σ₀ i))
  have hb'_mem : ∀ k, (fun i ↦ b' k (σ₀.symm i)) ∈ K := fun k ↦ by simpa [b'] using hbK k
  have hrow_z : ∀ k : Fin 4, ∃ z : Fin 4, b' k (Fin.natAdd 4 z) = 0 ∧
      ∀ j : Fin 4, j ≠ z → b' k (Fin.natAdd 4 j) = 1 := fun k ↦ by
    have ⟨hge, hev⟩ := hwt_b' (b' k) (hb'_mem k) fun h ↦
      (by decide : (1 : ZMod 2) ≠ 0) (by
        have := congrFun h (Fin.castLE (by decide : 4 ≤ 8) k)
        simpa [b', hb_sys k k] using this.symm)
    have hsplit : hammingNorm (b' k) = 1 +
        (Finset.univ.filter fun j : Fin 4 ↦ b' k (Fin.natAdd 4 j) ≠ 0).card := by
      have h1 : hammingNorm (b' k) =
          (Finset.univ.filter fun j : Fin 4 ↦ b' k (Fin.castLE (by decide : 4 ≤ 8) j) ≠ 0).card +
          (Finset.univ.filter fun j : Fin 4 ↦ b' k (Fin.natAdd 4 j) ≠ 0).card := by
        simp only [hammingNorm, Finset.card_filter]
        exact Fin.sum_univ_add (a := 4) (b := 4) (fun i : Fin 8 ↦ if b' k i ≠ 0 then 1 else 0)
      have h2 : (Finset.univ.filter fun j : Fin 4 ↦
          b' k (Fin.castLE (by decide : 4 ≤ 8) j) ≠ 0) = {k} := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        change b k (σ₀ (Fin.castLE _ j)) ≠ 0 ↔ j = k
        rw [hb_sys k j]; split_ifs with h <;> simp [h]
      rw [h1, h2, Finset.card_singleton]
    have htail3 : (Finset.univ.filter fun j : Fin 4 ↦ b' k (Fin.natAdd 4 j) ≠ 0).card = 3 := by
      have hle4 : (Finset.univ.filter fun j : Fin 4 ↦ b' k (Fin.natAdd 4 j) ≠ 0).card ≤ 4 :=
        (Finset.card_filter_le _ _).trans_eq (by simp)
      rw [hsplit] at hge hev; rw [Nat.even_iff] at hev; omega
    obtain ⟨z, hz⟩ : ∃ z : Fin 4, b' k (Fin.natAdd 4 z) = 0 := by
      by_contra hno; push Not at hno
      have := (Finset.filter_eq_self.mpr fun j _ ↦ hno j) ▸ htail3; simp at this
    refine ⟨z, hz, fun j hj ↦ by_contra fun hne1 ↦ ?_⟩
    have hj0 : b' k (Fin.natAdd 4 j) = 0 := (by decide : ∀ a : ZMod 2, a ≠ 1 → a = 0) _ hne1
    have hle := Finset.card_le_card (show (Finset.univ.filter fun l : Fin 4 ↦
        b' k (Fin.natAdd 4 l) ≠ 0) ⊆ (Finset.univ.erase z).erase j from fun l hl ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl
      simp only [Finset.mem_erase, Finset.mem_univ, and_true]
      exact ⟨fun h ↦ hl (h ▸ hj0), fun h ↦ hl (h ▸ hz)⟩)
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ _⟩),
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
        Fintype.card_fin] at hle; omega
  choose z hz0 hz1 using hrow_z
  have hz_inj : Function.Injective z := fun i j hij ↦ by_contra fun hne ↦ by
    have h4 := (hwt_b' (b' i + b' j) (K.add_mem (hb'_mem i) (hb'_mem j)) fun h ↦ by
      have := congrFun h (Fin.castLE (by decide : 4 ≤ 8) i)
      simp only [Pi.add_apply, Pi.zero_apply, b', hb_sys i i, hb_sys j i, ↓reduceIte,
        ite_eq_right hne, add_zero] at this; exact (by decide : (1 : ZMod 2) ≠ 0) this).1
    have hsub : (Finset.univ.filter fun l : Fin 8 ↦ (b' i + b' j) l ≠ 0) ⊆
        {Fin.castLE (by decide : 4 ≤ 8) i, Fin.castLE (by decide : 4 ≤ 8) j} := fun l hl ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Pi.add_apply] at hl
      by_cases hlt : l.1 < 4
      · let m : Fin 4 := ⟨l.1, hlt⟩
        have hlm : l = Fin.castLE (by decide : 4 ≤ 8) m := Fin.ext rfl
        rw [hlm] at hl ⊢; change b i (σ₀ (Fin.castLE _ m)) + b j (σ₀ (Fin.castLE _ m)) ≠ 0 at hl
        rw [hb_sys i m, hb_sys j m] at hl
        by_cases hmi : m = i; · simp [hmi]
        by_cases hmj : m = j; · simp [hmj]
        simp [hmi, hmj] at hl
      · let m : Fin 4 := ⟨l.1 - 4, by omega⟩
        rw [show l = Fin.natAdd 4 m from Fin.ext (by simp [m]; omega)] at hl
        by_cases hm : m = z i
        · rw [hm, hz0 i, hij, hz0 j, add_zero] at hl; exact absurd rfl hl
        · rw [hz1 i m hm, hz1 j m (hij ▸ hm)] at hl
          exact absurd (by decide : (1 : ZMod 2) + 1 = 0) hl
    have hle := (Finset.card_le_card hsub).trans Finset.card_le_two; rw [hammingNorm] at h4; omega
  let target : Equiv.Perm (Fin 4) :=
    { toFun := ![1, 3, 0, 2]
      invFun := ![2, 0, 3, 1]
      left_inv := by decide
      right_inv := by decide }
  let p4 : Equiv.Perm (Fin 4) :=
    (Equiv.ofBijective z (Finite.injective_iff_bijective.mp hz_inj)).symm.trans target
  let τ : Equiv.Perm (Fin 8) := permTail p4
  let H₂ := H₁.map (signedPermAddEquiv (n := 3) (fun _ ↦ 1) τ).toAddMonoidHom
  have hH₂_pair : ∀ x ∈ H₂, ∀ y ∈ H₂, ∑ i : Fin 8, x i * y i = 0 := by
    rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩ _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    exact pair_signedPerm_eq _ _ (pair_signedPerm_eq _ _ (hpair x hx y hy))
  have hH₂_min : ∀ w ∈ H₂, w ≠ 0 →
      4 ≤ ∑ i : Fin 8, (A 3).glueMinimum (isSimplyLaced_A 3) (w i) := by
    rintro _ ⟨_, ⟨w, hw, rfl⟩, rfl⟩ hw0
    have hEq : (∑ i : Fin 8, (A 3).glueMinimum (isSimplyLaced_A 3) (w (σ₀ (τ.symm i)))) =
        ∑ i : Fin 8, (A 3).glueMinimum (isSimplyLaced_A 3) (w i) :=
      (Equiv.sum_comp τ.symm (fun i ↦ (A 3).glueMinimum (isSimplyLaced_A 3) (w (σ₀ i)))).trans
        (Equiv.sum_comp σ₀ (fun i ↦ (A 3).glueMinimum (isSimplyLaced_A 3) (w i)))
    simp only [AddEquiv.coe_toAddMonoidHom, signedPermAddEquiv_apply, one_smul, Equiv.symm_symm]
    rw [hEq]
    exact hmin w hw fun h ↦ hw0 (by rw [h, map_zero, map_zero])
  let c : Fin 4 → Fin 8 → ZMod 2 := fun k i ↦ b' k (τ.symm i)
  have hc_mem_B2 : ∀ k, ∃ w ∈ H₂, piMod2 w = c k := fun k ↦ by
    rcases (hBK_eq.symm ▸ hbK k : b k ∈ H.map piMod2) with ⟨x, hx, hxb⟩
    exact ⟨_, ⟨_, ⟨x, hx, rfl⟩, rfl⟩,
      funext fun i ↦ by
        simp [piMod2, signedPermAddEquiv_apply, c, b', ← congrFun hxb (σ₀ (τ.symm i))]⟩
  have hc_mem_ι : ∀ k, piTwoMul (c k) ∈ H₂ := fun k ↦
    ⟨_, ⟨piTwoMul (b k), hbK k, rfl⟩,
      funext fun i ↦ by simp [piTwoMul, signedPermAddEquiv_apply, c, b']⟩
  have hcsys : ∀ i j : Fin 4, c i (Fin.castLE (by decide : 4 ≤ 8) j) =
      if j = i then 1 else 0 := fun i j ↦ by
    change b' i ((permTail (k := 4) p4).symm (Fin.castLE (by omega) j)) = _
    rw [permTail_symm_castLE]; exact hb_sys i j
  have hp4_symm : ∀ m : Fin 4, p4.symm (target m) = z m := fun m ↦ by simp [p4]
  have hct0 : ∀ k : Fin 4, c k (Fin.natAdd 4 (target k)) = 0 := fun k ↦ by
    change b' k ((permTail (k := 4) p4).symm (Fin.natAdd 4 (target k))) = 0
    rw [permTail_symm_natAdd, hp4_symm]; exact hz0 k
  have hct1 : ∀ k m : Fin 4, m ≠ k → c k (Fin.natAdd 4 (target m)) = 1 := fun k m hmk ↦ by
    change b' k ((permTail (k := 4) p4).symm (Fin.natAdd 4 (target m))) = 1
    rw [permTail_symm_natAdd, hp4_symm]; exact hz1 k (z m) fun h ↦ hmk (hz_inj h)
  choose w hwH hwsys hw2 hwodd using fun k ↦
    a3Eighth_lift_basis H₂ hH₂_min target c hc_mem_B2 hc_mem_ι hcsys hct0 hct1 k
  obtain ⟨uFin, hg0, hg1, hg2, hg3⟩ := a3Eighth_normalize_rows H₂ hH₂_pair w hwH hwsys
    ⟨hw2 0, hw2 1, hw2 2, hw2 3⟩
    ⟨hwodd 0 2 (by decide), hwodd 0 3 (by decide), hwodd 0 1 (by decide),
     hwodd 1 2 (by decide), hwodd 1 0 (by decide),
     hwodd 2 0 (by decide), hwodd 2 3 (by decide), hwodd 2 1 (by decide),
     hwodd 3 2 (by decide), hwodd 3 0 (by decide), hwodd 3 1 (by decide)⟩
  obtain ⟨u, σ, hEq⟩ := exists_signedPerm_trans
    (exists_signedPerm_trans ⟨fun _ ↦ 1, σ₀.symm, rfl⟩ ⟨fun _ ↦ 1, τ, rfl⟩)
    ⟨uFin, Equiv.refl _, rfl⟩
  exact ⟨u, σ, hEq ▸ hg0, hEq ▸ hg1, hEq ▸ hg2, hEq ▸ hg3⟩

/-- Every Lagrangian root-free glue subgroup for `A₃⁸` produces a lattice isometric to
`a3Eighth.lattice`. -/
theorem nonempty_isometry_gluedLattice_a3Eighth
    (H : AddSubgroup RootfulNiemeierType.a3Eighth.glueModule)
    (hH : RootfulNiemeierType.a3Eighth.glueModule.IsLagrangian H)
    (hmin : ∀ w ∈ H, w ≠ 0 →
      4 ≤ ∑ i, (RootfulNiemeierType.a3Eighth.componentType i).glueMinimum
        (RootfulNiemeierType.a3Eighth.isSimplyLaced_componentType i) (w i)) :
    Nonempty (Isometry
      (gluedLattice RootfulNiemeierType.a3Eighth.componentType
        RootfulNiemeierType.a3Eighth.isSimplyLaced_componentType
        RootfulNiemeierType.a3Eighth.valid_componentType H hH.isIsotropic)
      RootfulNiemeierType.a3Eighth.lattice) :=
  nonempty_isometry_of_typeA_explicit .a3Eighth (valid_A.mpr (by decide : 1 ≤ 3)) rfl
    (fun i ↦ by fin_cases i <;> rfl) (by decide) H hH hmin fun H₁ hcard hpair hiso hmin₁ ↦ by
      obtain ⟨u, σ, hg0, hg1, hg2, hg3⟩ := a3Eighth_unique_explicit H₁ hcard hpair hiso hmin₁
      refine ⟨u, σ, fun l hl ↦ ?_⟩
      have hl' : l = [3, 2, 0, 0, 1, 0, 1, 1] ∨ l = [3, 1, 2, 0, 0, 1, 0, 1] ∨
          l = [3, 1, 1, 2, 0, 0, 1, 0] ∨ l = [3, 0, 1, 1, 2, 0, 0, 1] ∨
          l = [3, 1, 0, 1, 1, 2, 0, 0] ∨ l = [3, 0, 1, 0, 1, 1, 2, 0] ∨
          l = [3, 0, 0, 1, 0, 1, 1, 2] := by revert l hl; decide
      have hlin : (typeAGlueWordOfDigits 3 8 l : Fin 8 → ZMod 4) =
          l.getD 0 0 • ![(1 : ZMod 4), 0, 0, 0, 1, 2, 1, 3] +
          l.getD 1 0 • ![(0 : ZMod 4), 1, 0, 0, 1, 1, 3, 2] +
          l.getD 2 0 • ![(0 : ZMod 4), 0, 1, 0, 2, 3, 3, 3] +
          l.getD 3 0 • ![(0 : ZMod 4), 0, 0, 1, 1, 3, 2, 1] := by
        rcases hl' with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (ext i; fin_cases i <;> (
          rw [typeAGlueWordOfDigits_apply]; change (_ : ZMod 4) = _; decide))
      exact hlin ▸ AddSubgroup.add_mem _ (AddSubgroup.add_mem _ (AddSubgroup.add_mem _
        (AddSubgroup.nsmul_mem _ hg0 _) (AddSubgroup.nsmul_mem _ hg1 _))
        (AddSubgroup.nsmul_mem _ hg2 _)) (AddSubgroup.nsmul_mem _ hg3 _)

/-! ### Combined medium-large Niemeier glue uniqueness theorem -/

/-- For each of the five medium-large rootful Niemeier types `A₇² D₅²`, `A₆⁴`, `A₅⁴ D₄`, `A₄⁶`,
and `A₃⁸`, every Lagrangian root-free glue subgroup yields a glued lattice isometric to the
standard Niemeier lattice `r.lattice`. -/
theorem nonempty_isometry_gluedLattice_of_isMedium
    (r : RootfulNiemeierType)
    (hr : r ∈ ([.a7SquaredD5Squared, .a6Fourth, .a5FourthD4, .a4Sixth, .a3Eighth] :
      List RootfulNiemeierType))
    (H : AddSubgroup r.glueModule)
    (hH : r.glueModule.IsLagrangian H)
    (hmin : ∀ w ∈ H, w ≠ 0 →
      4 ≤ ∑ i, (r.componentType i).glueMinimum (r.isSimplyLaced_componentType i) (w i)) :
    Nonempty (Isometry
      (gluedLattice r.componentType r.isSimplyLaced_componentType
        r.valid_componentType H hH.isIsotropic)
      r.lattice) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl
  · exact nonempty_isometry_gluedLattice_a7SquaredD5Squared H hH hmin
  · exact nonempty_isometry_gluedLattice_a6Fourth H hH hmin
  · exact nonempty_isometry_gluedLattice_a5FourthD4 H hH hmin
  · exact nonempty_isometry_gluedLattice_a4Sixth H hH hmin
  · exact nonempty_isometry_gluedLattice_a3Eighth H hH hmin

end PaperLib.NiemeierClassification
