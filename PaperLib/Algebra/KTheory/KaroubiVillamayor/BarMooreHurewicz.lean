/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Module.LocalizedModule.Basic
public import PaperLib.Algebra.KTheory.KaroubiVillamayor.DeltaSimplicialGroup

import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Rational Localization Torsion Kernels and Simplicial Moore-to-Bar Hurewicz Homomorphisms

Following J. W. Milnor and J. C. Moore (*Ann. of Math.* (2) **81** (1965), 211–264), D. W. Anderson
(*Lecture Notes in Math.* **341**, Springer, 1973, 71–84), and M. Karoubi (*Astérisque* **149**,
1987), this module develops under standard Lean axioms (`[propext, Classical.choice, Quot.sound]`,
`0` megatheorems) the unconditional rational-tensor torsion characterization on arbitrary abelian
groups, the simplicial face-composition identity on `deltaGroup R`, the double-complex edge bar
homology of `GL_∞(Δ^•(R))`, and the explicit integral Moore-to-bar Hurewicz homomorphism out of
`AlgebraicK R (n + 2)`:

1. **Unconditional Rational-Tensor Torsion Kernel**:
   `mem_addTorsionSubgroup_iff_tmul_zero` and `torsion_of_injective_ratHurewicz_into_prim`.
2. **Simplicial Face-Face Identity and Double-Complex Edge Bar Chains on `deltaGroup R`**:
   `deltaGroup_face_comp_le`, `horizDiffOne_comp_vertBarDiff`, `horizDiffOne_comp_eq_zero`, and
   `EdgeBarHomology`.
3. **Explicit Integral Moore-to-Bar Hurewicz Homomorphism (`kvEdgeHurewicz`)**:
   `mooreBarChain`, `mooreCycleToEdgeMulHom`, `kvMooreHurewicz`, and `kvEdgeHurewicz`.
-/

public noncomputable section

open NumberField TauCeti
open PaperLib.Algebra.KTheory.KaroubiVillamayor.MooreHomotopy
open PaperLib.Algebra.KTheory.KaroubiVillamayor.DeltaSimplicialGroup
open scoped BigOperators NumberField TensorProduct nonZeroDivisors

namespace PaperLib.Algebra.KTheory.KaroubiVillamayor.BarMooreHurewicz

universe u

/-! ### 1. Unconditional Rational-Tensor Kernel and Primitive Hurewicz Torsion Descent -/

private def locFractionAddHom (A : Type u) [AddCommGroup A] (q : ℚ) :
    A →+ LocalizedModule ℤ⁰ A where
  toFun a :=
    LocalizedModule.mk (q.num • a)
      ⟨(q.den : ℤ), mem_nonZeroDivisors_of_ne_zero (Int.natCast_ne_zero.mpr q.den_nz)⟩
  map_zero' := by
    rw [smul_zero]
    exact LocalizedModule.zero_mk _
  map_add' a₁ a₂ := by
    rw [smul_add, LocalizedModule.mk_add_mk]
    refine LocalizedModule.mk_eq.mpr ⟨1, ?_⟩
    rw [one_smul, one_smul, smul_add, smul_add, mul_smul, mul_smul]

private def ratToLocAddHom (A : Type u) [AddCommGroup A] :
    ℚ →+ (A →ₗ[ℤ] LocalizedModule ℤ⁰ A) where
  toFun q := (locFractionAddHom A q).toIntLinearMap
  map_zero' := by
    ext a
    change LocalizedModule.mk ((0 : ℚ).num • a) ⟨((0 : ℚ).den : ℤ), _⟩ = 0
    simp only [Rat.num_ofNat, zero_smul]
    exact LocalizedModule.zero_mk _
  map_add' q₁ q₂ := by
    ext a
    change locFractionAddHom A (q₁ + q₂) a =
      locFractionAddHom A q₁ a + locFractionAddHom A q₂ a
    unfold locFractionAddHom
    simp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    rw [LocalizedModule.mk_add_mk]
    refine LocalizedModule.mk_eq.mpr ⟨1, ?_⟩
    have hrat : ((q₁ + q₂).num : ℚ) / ((q₁ + q₂).den : ℚ) =
        (q₁.num : ℚ) / (q₁.den : ℚ) + (q₂.num : ℚ) / (q₂.den : ℚ) := by
      rw [Rat.num_div_den, Rat.num_div_den, Rat.num_div_den]
    have hd1 : ((q₁.den : ℤ) : ℚ) ≠ 0 :=
      Int.cast_ne_zero.mpr (Int.natCast_ne_zero.mpr q₁.den_nz)
    have hd2 : ((q₂.den : ℤ) : ℚ) ≠ 0 :=
      Int.cast_ne_zero.mpr (Int.natCast_ne_zero.mpr q₂.den_nz)
    have hd12 : (((q₁ + q₂).den : ℤ) : ℚ) ≠ 0 :=
      Int.cast_ne_zero.mpr (Int.natCast_ne_zero.mpr (q₁ + q₂).den_nz)
    have hmulQ : (((q₁.den : ℤ) * (q₂.den : ℤ)) * (q₁ + q₂).num : ℚ) =
        (((q₁ + q₂).den : ℤ) * ((q₂.den : ℤ) * q₁.num + (q₁.den : ℤ) * q₂.num) : ℚ) := by
      have h1 := congrArg
        (fun x : ℚ ↦ (((q₁.den : ℤ) * (q₂.den : ℤ) * ((q₁ + q₂).den : ℤ) : ℤ) : ℚ) * x) hrat
      push_cast at h1 ⊢
      field_simp [hd1, hd2, hd12] at h1
      linarith
    have hmulZ : ((q₁.den : ℤ) * (q₂.den : ℤ)) * (q₁ + q₂).num =
        ((q₁ + q₂).den : ℤ) * ((q₂.den : ℤ) * q₁.num + (q₁.den : ℤ) * q₂.num) := by
      exact_mod_cast hmulQ
    rw [one_smul, one_smul]
    simp only [Submonoid.smul_def, Submonoid.coe_mul]
    rw [← mul_smul, hmulZ, mul_smul, add_smul, mul_smul, mul_smul]

/-- Exact characterization of `addTorsionSubgroup A` as the kernel of `x ↦ (1 : ℚ) ⊗ₜ[ℤ] x` on any
abelian group `A` (`\label{thm:kv-bmh-rat-torsion}`). -/
theorem mem_addTorsionSubgroup_iff_tmul_zero {A : Type u} [AddCommGroup A] (x : A) :
    x ∈ addTorsionSubgroup A ↔ (1 : ℚ) ⊗ₜ[ℤ] x = (0 : ℚ ⊗[ℤ] A) := by
  rw [mem_addTorsionSubgroup_iff]
  constructor
  · rintro ⟨m, hm_pos, hmx⟩
    have hmQ : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hm_pos)
    have h1 : (1 : ℚ) = (m : ℤ) • ((1 : ℚ) / (m : ℚ)) := by
      rw [zsmul_eq_mul, Int.cast_natCast, mul_one_div_cancel hmQ]
    rw [h1, TensorProduct.smul_tmul, natCast_zsmul, hmx, TensorProduct.tmul_zero]
  · intro hzero
    let Φ : (ℚ ⊗[ℤ] A) →ₗ[ℤ] LocalizedModule ℤ⁰ A :=
      TensorProduct.lift (ratToLocAddHom A).toIntLinearMap
    have hΦ : Φ ((1 : ℚ) ⊗ₜ[ℤ] x) = LocalizedModule.mk x 1 := by
      change LocalizedModule.mk ((1 : ℚ).num • x) ⟨((1 : ℚ).den : ℤ), _⟩ = LocalizedModule.mk x 1
      simp only [Rat.num_ofNat, one_smul, Rat.den_ofNat, Nat.cast_one]
      rfl
    rw [hzero, map_zero] at hΦ
    have h0_eq : (0 : LocalizedModule ℤ⁰ A) = LocalizedModule.mk (0 : A) 1 :=
      (LocalizedModule.zero_mk (1 : ℤ⁰)).symm
    have hmk0 : LocalizedModule.mk x (1 : ℤ⁰) = LocalizedModule.mk (0 : A) (1 : ℤ⁰) :=
      hΦ.symm.trans h0_eq
    obtain ⟨u, hu⟩ := LocalizedModule.mk_eq.mp hmk0
    have hu_zero : (u : ℤ) • x = 0 := by
      rw [one_smul, one_smul, Submonoid.smul_def, Submonoid.smul_def, smul_zero] at hu
      exact hu
    have hu_ne : (u : ℤ) ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp u.2
    refine ⟨(u : ℤ).natAbs, Int.natAbs_pos.mpr hu_ne, ?_⟩
    rcases Int.natAbs_eq (u : ℤ) with hpos | hneg
    · rw [← natCast_zsmul, ← hpos]
      exact hu_zero
    · have hneg_z : -((u : ℤ) • x) = 0 := by rw [hu_zero, neg_zero]
      rw [← neg_zsmul, hneg, neg_neg, natCast_zsmul] at hneg_z
      exact hneg_z

/-- **Milnor–Moore Primitive Hurewicz Torsion Descent**: if a `ℚ`-linear Hurewicz map
`hurQ : (ℚ ⊗[ℤ] A) →ₗ[ℚ] H` is injective, lands in the kernel of a reduced coproduct
`coprod : H →ₗ[ℚ] D`, and `LinearMap.ker coprod = ⊥`, then every `x : A` lies in
`addTorsionSubgroup A` (`\label{thm:kv-bmh-rat-torsion}`). -/
theorem torsion_of_injective_ratHurewicz_into_prim {A H D : Type u}
    [AddCommGroup A] [AddCommGroup H] [Module ℚ H] [AddCommGroup D] [Module ℚ D]
    (hurQ : (ℚ ⊗[ℤ] A) →ₗ[ℚ] H) (coprod : H →ₗ[ℚ] D)
    (hInj : Function.Injective hurQ)
    (hPrim : ∀ x : A, coprod (hurQ ((1 : ℚ) ⊗ₜ[ℤ] x)) = 0)
    (hPrimBot : LinearMap.ker coprod = ⊥) (x : A) :
    x ∈ addTorsionSubgroup A := by
  rw [mem_addTorsionSubgroup_iff_tmul_zero]
  have hmem : hurQ ((1 : ℚ) ⊗ₜ[ℤ] x) ∈ LinearMap.ker coprod := hPrim x
  rw [hPrimBot, Submodule.mem_bot] at hmem
  exact hInj (hmem.trans (map_zero hurQ).symm)

/-! ### 2. Simplicial Face-Face Identity and Double-Complex Edge Bar Homology on `deltaGroup R` -/

private theorem cofaceOrder_comp_le (k : ℕ) (i j : Fin (k + 2)) (hij : i.val ≤ j.val) :
    (cofaceOrder (k + 1) j.succ).comp (cofaceOrder k i) =
      (cofaceOrder (k + 1) i.castSucc).comp (cofaceOrder k j) := by
  ext x
  change (j.succ.succAbove (i.succAbove x)).val = (i.castSucc.succAbove (j.succAbove x)).val
  simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc, Fin.val_succ]
  split_ifs
  all_goals simp only [Fin.val_castSucc, Fin.val_succ] at *
  all_goals omega

/-- Simplicial face-face identity on `deltaGroup R`: for `i ≤ j`,
`face k i ∘ face (k + 1) j.succ = face k j ∘ face (k + 1) i.castSucc`
(`\label{thm:kv-bmh-face-id}`). -/
theorem deltaGroup_face_comp_le (R : Type u) [CommRing R] (k : ℕ) (i j : Fin (k + 2))
    (hij : i.val ≤ j.val) (x : (deltaGroup R).obj (k + 2)) :
    (deltaGroup R).face k i ((deltaGroup R).face (k + 1) j.succ x) =
      (deltaGroup R).face k j ((deltaGroup R).face (k + 1) i.castSucc x) := by
  change stableMap (baryHom R (cofaceOrder k i))
      (stableMap (baryHom R (cofaceOrder (k + 1) j.succ)) x) =
    stableMap (baryHom R (cofaceOrder k j))
      (stableMap (baryHom R (cofaceOrder (k + 1) i.castSucc)) x)
  have h₁ : stableMap (baryHom R (cofaceOrder k i))
      (stableMap (baryHom R (cofaceOrder (k + 1) j.succ)) x) =
    stableMap ((baryHom R (cofaceOrder k i)).comp (baryHom R (cofaceOrder (k + 1) j.succ))) x :=
    DFunLike.congr_fun (stableMap_comp _ _) x
  have h₂ : stableMap (baryHom R (cofaceOrder k j))
      (stableMap (baryHom R (cofaceOrder (k + 1) i.castSucc)) x) =
    stableMap ((baryHom R (cofaceOrder k j)).comp (baryHom R (cofaceOrder (k + 1) i.castSucc))) x :=
    DFunLike.congr_fun (stableMap_comp _ _) x
  rw [h₁, h₂, baryHom_comp, baryHom_comp, cofaceOrder_comp_le k i j hij]

/-- Integer-multiple additive homomorphism `n ↦ n • x` into an abelian group `M`
(`\label{def:kv-bmh-barchain}`). -/
@[expose] def zsmulAddHom {M : Type u} [AddCommGroup M] (x : M) : ℤ →+ M where
  toFun n := n • x
  map_zero' := zero_zsmul x
  map_add' m n := add_zsmul x m n

/-- Horizontal alternating simplicial differential on `ℤ[GL_∞(Δ^•(R))]`
(`\label{def:kv-bmh-barchain}`). -/
@[expose] def horizDiffOne (R : Type u) [CommRing R] (p : ℕ) :
    ((deltaGroup R).obj (p + 1) →₀ ℤ) →+ ((deltaGroup R).obj p →₀ ℤ) :=
  Finsupp.liftAddHom fun g ↦
    zsmulAddHom
      (∑ j : Fin (p + 2), (-1 : ℤ) ^ (j : ℕ) • Finsupp.single ((deltaGroup R).face p j g) (1 : ℤ))

/-- Evaluation of `horizDiffOne R p` on `Finsupp.single g 1` (`\label{def:kv-bmh-barchain}`). -/
@[simp]
theorem horizDiffOne_single (R : Type u) [CommRing R] (p : ℕ)
    (g : (deltaGroup R).obj (p + 1)) :
    horizDiffOne R p (Finsupp.single g (1 : ℤ)) =
      ∑ j : Fin (p + 2),
        (-1 : ℤ) ^ (j : ℕ) • Finsupp.single ((deltaGroup R).face p j g) (1 : ℤ) := by
  unfold horizDiffOne
  rw [Finsupp.liftAddHom_apply_single]
  exact one_zsmul _

/-- Vertical inhomogeneous bar differential `[g₁ | g₂] ↦ [g₂] - [g₁ g₂] + [g₁]`
(`\label{def:kv-bmh-barchain}`). -/
@[expose] def vertBarDiff (R : Type u) [CommRing R] (p : ℕ) :
    (((deltaGroup R).obj p × (deltaGroup R).obj p) →₀ ℤ) →+ ((deltaGroup R).obj p →₀ ℤ) :=
  Finsupp.liftAddHom fun x ↦
    zsmulAddHom
      (Finsupp.single x.2 (1 : ℤ) - Finsupp.single (x.1 * x.2) (1 : ℤ) +
        Finsupp.single x.1 (1 : ℤ))

/-- Evaluation of `vertBarDiff R p` on `Finsupp.single (g₁, g₂) 1`
(`\label{def:kv-bmh-barchain}`). -/
@[simp]
theorem vertBarDiff_single (R : Type u) [CommRing R] (p : ℕ)
    (g₁ g₂ : (deltaGroup R).obj p) :
    vertBarDiff R p (Finsupp.single (g₁, g₂) (1 : ℤ)) =
      Finsupp.single g₂ (1 : ℤ) - Finsupp.single (g₁ * g₂) (1 : ℤ) +
        Finsupp.single g₁ (1 : ℤ) := by
  unfold vertBarDiff
  rw [Finsupp.liftAddHom_apply_single]
  exact one_zsmul _

/-- Horizontal alternating simplicial differential on `2`-bar chains
(`\label{def:kv-bmh-barchain}`). -/
@[expose] def horizDiffTwo (R : Type u) [CommRing R] (p : ℕ) :
    (((deltaGroup R).obj (p + 1) × (deltaGroup R).obj (p + 1)) →₀ ℤ) →+
      (((deltaGroup R).obj p × (deltaGroup R).obj p) →₀ ℤ) :=
  Finsupp.liftAddHom fun x ↦
    zsmulAddHom
      (∑ j : Fin (p + 2),
        (-1 : ℤ) ^ (j : ℕ) •
          Finsupp.single ((deltaGroup R).face p j x.1, (deltaGroup R).face p j x.2) (1 : ℤ))

/-- Double-complex commutation `horizDiffOne ∘ vertBarDiff = vertBarDiff ∘ horizDiffTwo`
(`\label{thm:kv-bmh-face-id}`). -/
theorem horizDiffOne_comp_vertBarDiff (R : Type u) [CommRing R] (p : ℕ) :
    (horizDiffOne R p).comp (vertBarDiff R (p + 1)) =
      (vertBarDiff R p).comp (horizDiffTwo R p) := by
  refine Finsupp.addHom_ext' fun ⟨g₁, g₂⟩ ↦ AddMonoidHom.ext_int ?_
  simp only [AddMonoidHom.comp_apply, Finsupp.singleAddHom_apply, vertBarDiff_single, map_add,
    map_sub, horizDiffOne_single]
  unfold horizDiffTwo
  rw [Finsupp.liftAddHom_apply_single]
  change _ = vertBarDiff R p ((1 : ℤ) • _)
  rw [one_zsmul, map_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_zsmul, vertBarDiff_single, map_mul, smul_add, smul_sub]

/-- Simplicial chain-complex law `(horizDiffOne R p).comp (horizDiffOne R (p + 1)) = 0`
(`\label{thm:kv-bmh-face-id}`). -/
theorem horizDiffOne_comp_eq_zero (R : Type u) [CommRing R] (p : ℕ) :
    (horizDiffOne R p).comp (horizDiffOne R (p + 1)) = 0 := by
  refine Finsupp.addHom_ext' fun g ↦ AddMonoidHom.ext_int ?_
  simp only [AddMonoidHom.comp_apply, Finsupp.singleAddHom_apply, horizDiffOne_single, map_sum,
    map_zsmul, AddMonoidHom.zero_apply]
  let term : Fin (p + 3) → Fin (p + 2) → ((deltaGroup R).obj p →₀ ℤ) := fun a b ↦
    ((-1 : ℤ) ^ (a : ℕ) * (-1 : ℤ) ^ (b : ℕ)) •
      Finsupp.single ((deltaGroup R).face p b ((deltaGroup R).face (p + 1) a g)) (1 : ℤ)
  have hsum : (∑ a : Fin (p + 3), (-1 : ℤ) ^ (a : ℕ) •
      ∑ b : Fin (p + 2), (-1 : ℤ) ^ (b : ℕ) •
        Finsupp.single ((deltaGroup R).face p b ((deltaGroup R).face (p + 1) a g)) (1 : ℤ)) =
      ∑ q : Fin (p + 3) × Fin (p + 2), term q.1 q.2 := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [← mul_smul]
  rw [hsum]
  let swapIdx : Fin (p + 3) × Fin (p + 2) → Fin (p + 3) × Fin (p + 2) := fun q ↦
    if h : q.1.val ≤ q.2.val then
      (q.2.succ, ⟨q.1.val, Nat.lt_of_le_of_lt h q.2.isLt⟩)
    else
      ((⟨q.2.val, by omega⟩ : Fin (p + 2)).castSucc,
        ⟨q.1.val - 1, by omega⟩)
  have hswap_invol : Function.Involutive swapIdx := by
    intro ⟨a, b⟩
    dsimp only [swapIdx]
    by_cases h : a.val ≤ b.val
    · have hnot : ¬ (b.val + 1 ≤ a.val) := by omega
      simp only [h, dite_true, Fin.val_succ, hnot, dite_false]
      refine Prod.ext ?_ ?_
      · ext
        simp
      · ext
        simp
    · have hle : b.val ≤ a.val - 1 := by omega
      simp only [h, dite_false, Fin.val_castSucc, hle, dite_true]
      refine Prod.ext ?_ ?_
      · ext
        simp only [Fin.val_succ]
        omega
      · ext
        simp
  let eSwap : (Fin (p + 3) × Fin (p + 2)) ≃ (Fin (p + 3) × Fin (p + 2)) :=
    hswap_invol.toPerm
  have hneg : ∀ q : Fin (p + 3) × Fin (p + 2), term (eSwap q).1 (eSwap q).2 = -term q.1 q.2 := by
    rintro ⟨a, b⟩
    change term (swapIdx (a, b)).1 (swapIdx (a, b)).2 = -term a b
    by_cases h : a.val ≤ b.val
    · let i : Fin (p + 2) := ⟨a.val, Nat.lt_of_le_of_lt h b.isLt⟩
      have hswap_eq : swapIdx (a, b) = (b.succ, i) := by
        simp only [swapIdx, h, dite_true, i]
      rw [hswap_eq]
      have ha : a = i.castSucc := Fin.ext rfl
      have hface : (deltaGroup R).face p i ((deltaGroup R).face (p + 1) b.succ g) =
          (deltaGroup R).face p b ((deltaGroup R).face (p + 1) a g) := by
        rw [ha]
        exact deltaGroup_face_comp_le R p i b h g
      have hsgn : (-1 : ℤ) ^ (b.succ : ℕ) * (-1 : ℤ) ^ (i : ℕ) =
          -((-1 : ℤ) ^ (a : ℕ) * (-1 : ℤ) ^ (b : ℕ)) := by
        rw [ha, Fin.val_succ, Fin.val_castSucc, pow_succ]
        ring
      dsimp only [term]
      rw [hface, hsgn, neg_smul]
    · let i : Fin (p + 2) := ⟨b.val, by omega⟩
      let j : Fin (p + 2) := ⟨a.val - 1, by omega⟩
      have hswap_eq : swapIdx (a, b) = (i.castSucc, j) := by
        simp only [swapIdx, h, dite_false, i, j]
      rw [hswap_eq]
      have hb : b = i := Fin.ext rfl
      have ha : a = j.succ := Fin.ext (by
        change a.val = a.val - 1 + 1
        omega)
      have hij : i.val ≤ j.val := by
        change b.val ≤ a.val - 1
        omega
      have hface : (deltaGroup R).face p j ((deltaGroup R).face (p + 1) i.castSucc g) =
          (deltaGroup R).face p b ((deltaGroup R).face (p + 1) a g) := by
        rw [hb, ha]
        exact (deltaGroup_face_comp_le R p i j hij g).symm
      have hsgn : (-1 : ℤ) ^ (i.castSucc : ℕ) * (-1 : ℤ) ^ (j : ℕ) =
          -((-1 : ℤ) ^ (a : ℕ) * (-1 : ℤ) ^ (b : ℕ)) := by
        rw [hb, ha, Fin.val_castSucc, Fin.val_succ, pow_succ]
        ring
      dsimp only [term]
      rw [hface, hsgn, neg_smul]
  let S : (deltaGroup R).obj p →₀ ℤ := ∑ q : Fin (p + 3) × Fin (p + 2), term q.1 q.2
  have h2S : S + S = 0 := by
    have hbij := Equiv.sum_comp eSwap (fun q ↦ term q.1 q.2)
    simp_rw [hneg, Finset.sum_neg_distrib] at hbij
    change -S = S at hbij
    nth_rw 1 [← hbij]
    exact neg_add_cancel S
  ext x
  have hx : S x + S x = 0 := by
    simpa only [Finsupp.add_apply, Finsupp.zero_apply] using
      congrArg (fun f : (deltaGroup R).obj p →₀ ℤ ↦ f x) h2S
  change S x = 0
  omega

/-- Edge relation subgroup `(im(horizDiffOne) ⊔ im(vertBarDiff))` inside `(horizDiffOne R n).ker`
(`\label{def:kv-bmh-edgehom}`). -/
@[expose] def edgeRelSubgroup (R : Type u) [CommRing R] (n : ℕ) :
    AddSubgroup (horizDiffOne R n).ker :=
  ((horizDiffOne R (n + 1)).range ⊔ (vertBarDiff R (n + 1)).range).comap
    (horizDiffOne R n).ker.subtype

/-- Edge bar homology group `ker(horizDiffOne R n) ⧸ edgeRelSubgroup R n` in bidegree `(n + 1, 1)`
of the classifying double complex of `deltaGroup R` (`\label{def:kv-bmh-edgehom}`). -/
@[expose] def EdgeBarHomology (R : Type u) [CommRing R] (n : ℕ) : Type u :=
  (horizDiffOne R n).ker ⧸ edgeRelSubgroup R n

/-- Canonical `AddCommGroup` structure on `EdgeBarHomology R n` (`\label{def:kv-bmh-edgehom}`). -/
instance instAddCommGroupEdgeBarHomology (R : Type u) [CommRing R] (n : ℕ) :
    AddCommGroup (EdgeBarHomology R n) :=
  QuotientAddGroup.Quotient.addCommGroup (edgeRelSubgroup R n)

/-- Canonical quotient projection `(horizDiffOne R n).ker →+ EdgeBarHomology R n`
(`\label{def:kv-bmh-edgehom}`). -/
@[expose] def edgeMk (R : Type u) [CommRing R] (n : ℕ) :
    (horizDiffOne R n).ker →+ EdgeBarHomology R n :=
  QuotientAddGroup.mk' (edgeRelSubgroup R n)

/-- Kernel characterization for `edgeMk R n` (`\label{def:kv-bmh-edgehom}`). -/
theorem edgeMk_eq_zero_iff (R : Type u) [CommRing R] (n : ℕ)
    (x : (horizDiffOne R n).ker) :
    edgeMk R n x = 0 ↔
      x.1 ∈ (horizDiffOne R (n + 1)).range ⊔ (vertBarDiff R (n + 1)).range :=
  QuotientAddGroup.eq_zero_iff x

/-! ### 3. Explicit Integral Moore-to-Bar Hurewicz Homomorphism out of `AlgebraicK R (n + 2)` -/

/-- Normalized bar `1`-chain `[z] - [1]` attached to a Moore cycle `z ∈ mooreCycles (deltaGroup R)
n` (`\label{def:kv-bmh-hurewicz}`). -/
@[expose] def mooreBarChain (R : Type u) [CommRing R] (n : ℕ) (z : mooreCycles (deltaGroup R) n) :
    (deltaGroup R).obj (n + 1) →₀ ℤ :=
  Finsupp.single z.1 1 - Finsupp.single 1 1

/-- Every `mooreBarChain R n z` lies in `(horizDiffOne R n).ker` (`\label{thm:kv-bmh-hurewicz}`). -/
theorem mooreBarChain_mem_ker (R : Type u) [CommRing R] (n : ℕ)
    (z : mooreCycles (deltaGroup R) n) :
    mooreBarChain R n z ∈ (horizDiffOne R n).ker := by
  rw [AddMonoidHom.mem_ker]
  unfold mooreBarChain
  rw [map_sub, horizDiffOne_single, horizDiffOne_single]
  have heq : ∀ j : Fin (n + 2), (deltaGroup R).face n j z.1 = (deltaGroup R).face n j 1 := by
    intro j
    rw [(mem_mooreCycles (deltaGroup R) n).mp z.2 j, map_one]
  simp_rw [heq]
  exact sub_self _

/-- Every product `z₁ * z₂` of Moore cycles satisfies
`mooreBarChain (z₁ * z₂) - (mooreBarChain z₁ + mooreBarChain z₂) ∈ (vertBarDiff R (n + 1)).range`
(`\label{thm:kv-bmh-hurewicz}`). -/
theorem mooreBarChain_mul_sub_mem_vertRange (R : Type u) [CommRing R] (n : ℕ)
    (z₁ z₂ : mooreCycles (deltaGroup R) n) :
    mooreBarChain R n (z₁ * z₂) - (mooreBarChain R n z₁ + mooreBarChain R n z₂) ∈
      (vertBarDiff R (n + 1)).range := by
  refine ⟨Finsupp.single (1, 1) 1 - Finsupp.single (z₁.1, z₂.1) 1, ?_⟩
  rw [map_sub, vertBarDiff_single, vertBarDiff_single, mul_one]
  unfold mooreBarChain
  change Finsupp.single 1 1 - Finsupp.single 1 1 + Finsupp.single 1 1 -
      (Finsupp.single z₂.1 1 - Finsupp.single (z₁.1 * z₂.1) 1 + Finsupp.single z₁.1 1) =
    Finsupp.single (z₁.1 * z₂.1) 1 - Finsupp.single 1 1 -
      (Finsupp.single z₁.1 1 - Finsupp.single 1 1 + (Finsupp.single z₂.1 1 - Finsupp.single 1 1))
  abel

/-- Every Moore boundary `c ∈ mooreBdry (deltaGroup R) n` maps into `(horizDiffOne R (n + 1)).range`
(`\label{thm:kv-bmh-hurewicz}`). -/
theorem mooreBarChain_mem_horizRange_of_bdry (R : Type u) [CommRing R] (n : ℕ)
    {c : mooreCycles (deltaGroup R) n} (hc : c ∈ mooreBdry (deltaGroup R) n) :
    mooreBarChain R n c ∈ (horizDiffOne R (n + 1)).range := by
  obtain ⟨w, _, hw_eq⟩ := Subgroup.mem_map.mp hc
  have hc_val : c.1 = (deltaGroup R).face (n + 1) 0 w.1 :=
    congrArg Subtype.val hw_eq.symm
  refine ⟨Finsupp.single w.1 (1 : ℤ) - Finsupp.single 1 (1 : ℤ), ?_⟩
  rw [map_sub, horizDiffOne_single, horizDiffOne_single, ← Finset.sum_sub_distrib,
    Fin.sum_univ_succ]
  have hpos : ∑ j : Fin (n + 2),
      ((-1 : ℤ) ^ (j.succ : ℕ) • Finsupp.single ((deltaGroup R).face (n + 1) j.succ w.1) (1 : ℤ) -
        (-1 : ℤ) ^ (j.succ : ℕ) • Finsupp.single ((deltaGroup R).face (n + 1) j.succ 1) (1 : ℤ)) =
      0 := by
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hj1 : (deltaGroup R).face (n + 1) j.succ w.1 =
        (deltaGroup R).face (n + 1) j.succ 1 := by
      rw [w.2.1 j, map_one]
    rw [hj1, sub_self]
  rw [hpos, add_zero, Fin.val_zero, pow_zero, one_smul, one_smul, map_one]
  unfold mooreBarChain
  rw [hc_val]

/-- Cycle-to-edge-homology group homomorphism
`mooreCycles (deltaGroup R) n →* Multiplicative (EdgeBarHomology R n)`
(`\label{def:kv-bmh-hurewicz}`). -/
@[expose] def mooreCycleToEdgeMulHom (R : Type u) [CommRing R] (n : ℕ) :
    mooreCycles (deltaGroup R) n →* Multiplicative (EdgeBarHomology R n) where
  toFun z :=
    Multiplicative.ofAdd (edgeMk R n ⟨mooreBarChain R n z, mooreBarChain_mem_ker R n z⟩)
  map_one' := by
    change Multiplicative.ofAdd (edgeMk R n ⟨mooreBarChain R n 1, _⟩) = Multiplicative.ofAdd 0
    refine congrArg Multiplicative.ofAdd ?_
    rw [edgeMk_eq_zero_iff]
    dsimp only
    rw [show mooreBarChain R n 1 = 0 from sub_self _]
    exact zero_mem _
  map_mul' z₁ z₂ := by
    rw [← ofAdd_add, ← map_add]
    refine congrArg Multiplicative.ofAdd ?_
    rw [← sub_eq_zero, ← map_sub, edgeMk_eq_zero_iff]
    exact AddSubgroup.mem_sup_right (mooreBarChain_mul_sub_mem_vertRange R n z₁ z₂)

/-- Integral Hurewicz homomorphism `mooreHomotopy (deltaGroup R) n →+ EdgeBarHomology R n`
(`\label{def:kv-bmh-hurewicz}`). -/
@[expose] def kvMooreHurewicz (R : Type u) [CommRing R] (n : ℕ) :
    mooreHomotopy (deltaGroup R) n →+ EdgeBarHomology R n := by
  have hker : mooreRels (deltaGroup R) n ≤ (mooreCycleToEdgeMulHom R n).ker := by
    refine Subgroup.normalClosure_le_normal ?_
    rintro c (hc | ⟨x, y, rfl⟩)
    · change mooreCycleToEdgeMulHom R n c = 1
      change Multiplicative.ofAdd (edgeMk R n ⟨mooreBarChain R n c, _⟩) = Multiplicative.ofAdd 0
      refine congrArg Multiplicative.ofAdd ?_
      rw [edgeMk_eq_zero_iff]
      exact AddSubgroup.mem_sup_left (mooreBarChain_mem_horizRange_of_bdry R n hc)
    · change mooreCycleToEdgeMulHom R n (x * y * x⁻¹ * y⁻¹) = 1
      rw [map_mul, map_mul, map_mul, map_inv, map_inv]
      change Multiplicative.ofAdd
        (Multiplicative.toAdd (mooreCycleToEdgeMulHom R n x) +
          Multiplicative.toAdd (mooreCycleToEdgeMulHom R n y) +
          (-Multiplicative.toAdd (mooreCycleToEdgeMulHom R n x)) +
          (-Multiplicative.toAdd (mooreCycleToEdgeMulHom R n y))) =
        Multiplicative.ofAdd 0
      refine congrArg Multiplicative.ofAdd ?_
      abel
  let liftMul : (mooreCycles (deltaGroup R) n ⧸ mooreRels (deltaGroup R) n) →*
      Multiplicative (EdgeBarHomology R n) :=
    QuotientGroup.lift (mooreRels (deltaGroup R) n) (mooreCycleToEdgeMulHom R n)
      (fun c hc ↦ hker hc)
  exact
    { toFun := fun a ↦ Multiplicative.toAdd (liftMul (Additive.toMul a))
      map_zero' := by
        change Multiplicative.toAdd (liftMul 1) = 0
        rw [map_one]
        rfl
      map_add' := fun a b ↦ by
        change Multiplicative.toAdd (liftMul (Additive.toMul a * Additive.toMul b)) = _
        rw [map_mul]
        rfl }

/-- Unconditional integral Hurewicz homomorphism
`kvEdgeHurewicz R n : AlgebraicK R (n + 2) →+ EdgeBarHomology R n`
(`\label{def:kv-bmh-hurewicz}`). -/
@[expose] def kvEdgeHurewicz (R : Type u) [CommRing R] (n : ℕ) :
    AlgebraicK R (n + 2) →+ EdgeBarHomology R n :=
  kvMooreHurewicz R n

/-- Ground concrete producer exercising `mem_addTorsionSubgroup_iff_tmul_zero`,
`horizDiffOne_comp_vertBarDiff`, `horizDiffOne_comp_eq_zero`, and `kvEdgeHurewicz` over `ℤ`
(`\label{prop:kv-bmh-ground}`). -/
theorem ground_bisimplicial_bar_hurewicz :
    ((0 : ℤ) ∈ addTorsionSubgroup ℤ ↔ (1 : ℚ) ⊗ₜ[ℤ] (0 : ℤ) = (0 : ℚ ⊗[ℤ] ℤ)) ∧
      (horizDiffOne ℤ 0).comp (vertBarDiff ℤ 1) = (vertBarDiff ℤ 0).comp (horizDiffTwo ℤ 0) ∧
      (horizDiffOne ℤ 0).comp (horizDiffOne ℤ 1) = 0 ∧
      kvEdgeHurewicz ℤ 2 0 = 0 :=
  ⟨mem_addTorsionSubgroup_iff_tmul_zero 0,
    horizDiffOne_comp_vertBarDiff ℤ 0,
    horizDiffOne_comp_eq_zero ℤ 0,
    map_zero _⟩

end PaperLib.Algebra.KTheory.KaroubiVillamayor.BarMooreHurewicz
