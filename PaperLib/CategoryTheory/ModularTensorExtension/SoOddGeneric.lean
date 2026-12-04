/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.CategoryTheory.ModularTensorExtension.SoOddMetric
import Mathlib.LinearAlgebra.Trace

/-!
# Generic Weyl Character Formula, Spinor Pieri, and Modular Scalars

This file establishes the generic ($s = X$ over `RatFunc ℂ`) representation theory of
$U_q(\mathfrak{so}_{2r+1})$ on `SoOddQMod.spinorPow`:

1. Dual-number ribbon-twist comparison at $s = 1 + \varepsilon$ proving that the $s \to 1$
   reduction of every generic irreducible submodule stays irreducible, yielding the generic Weyl
   character formula (`generic_irred_weyl_char`).
2. Multiplicity-free generic spinor Pieri decomposition (`generic_spinor_pieri`), alcove-internal
   predecessor paths (`isSoOddAlcove_pred`), existence of generic irreducibles for every dominant
   weight, and exact generic character formulas for ribbon twists, open Hopf operators, pivotal
   traces, and Hopf links.
-/

@[expose] public section

namespace CategoryTheory

open DualNumber
open scoped Matrix Kronecker

/-! ### 3. Dual-Number Ribbon Twist and Generic Weyl Character Formula -/

section GenericWeylChar

private lemma dual_mul_eq_zero_of_fst {a b : ℂ[ε]}
    (ha : TrivSqZeroExt.fst a = 0) (hb : TrivSqZeroExt.fst b = 0) : a * b = 0 := by
  apply TrivSqZeroExt.ext
  · simp [ha, hb]
  · simp [ha, hb]

private lemma betaMSMat_eq {r : ℕ} {R : Type*} [CommRing R] {s : Rˣ} {ι : Type} [Fintype ι]
    [DecidableEq ι] (M : SoOddQMod r R s ι) :
    betaMSMat M = soOddSwapDiag M (SoOddQMod.spinor r R s) * thetaMS M := rfl

private lemma soOddDualUnit_fst_map :
    Units.map (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom.toMonoidHom soOddDualUnit = 1 := by
  apply Units.ext
  have h := soOddDualUnit_zpow_fst 1
  rw [zpow_one] at h
  exact h

private lemma soOddEm_dual_fst_map (r n i j : ℕ) :
    (soOddEm (SoOddQMod.spinorPow r ℂ[ε] soOddDualUnit n) i j).map
        (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom =
      soOddEm (SoOddQMod.spinorPow r ℂ 1 n) i j := by
  rw [← soOddEm_baseChange, spinorPow_baseChange_eq, soOddDualUnit_fst_map]

private lemma soOddEs_dual_fst_map (r n i : ℕ) :
    (soOddEs (SoOddQMod.spinorPow r ℂ[ε] soOddDualUnit n) i).map
        (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom =
      soOddEs (SoOddQMod.spinorPow r ℂ 1 n) i := by
  rw [← soOddEs_baseChange, spinorPow_baseChange_eq, soOddDualUnit_fst_map]

private lemma soOddEp_dual_fst_map (r n i j : ℕ) :
    (soOddEp (SoOddQMod.spinorPow r ℂ[ε] soOddDualUnit n) i j).map
        (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom =
      soOddEp (SoOddQMod.spinorPow r ℂ 1 n) i j := by
  rw [← soOddEp_baseChange, spinorPow_baseChange_eq, soOddDualUnit_fst_map]

private lemma soOddCm_dual_fst : TrivSqZeroExt.fst (soOddCm soOddDualUnit) = 0 := by
  rw [soOddCm_def, TrivSqZeroExt.fst_sub]
  have h1 : TrivSqZeroExt.fst ((soOddDualUnit ^ (4 : ℤ) : ℂ[ε]ˣ) : ℂ[ε]) = 1 :=
    soOddDualUnit_zpow_fst 4
  have h2 : TrivSqZeroExt.fst ((soOddDualUnit ^ (-4 : ℤ) : ℂ[ε]ˣ) : ℂ[ε]) = 1 :=
    soOddDualUnit_zpow_fst (-4)
  have heq1 : ((soOddDualUnit ^ (4 : ℕ) : ℂ[ε]ˣ) : ℂ[ε]) =
      ((soOddDualUnit ^ (4 : ℤ) : ℂ[ε]ˣ) : ℂ[ε]) :=
    congrArg Units.val (zpow_natCast soOddDualUnit 4).symm
  have heq2 : ((soOddDualUnit⁻¹ ^ (4 : ℕ) : ℂ[ε]ˣ) : ℂ[ε]) =
      ((soOddDualUnit ^ (-4 : ℤ) : ℂ[ε]ˣ) : ℂ[ε]) :=
    congrArg Units.val (by simp [zpow_neg])
  rw [heq1, heq2, h1, h2, sub_self]

private lemma soOddCs_dual_fst : TrivSqZeroExt.fst (soOddCs soOddDualUnit) = 0 := by
  rw [soOddCs_def, TrivSqZeroExt.fst_sub]
  have h1 : TrivSqZeroExt.fst ((soOddDualUnit ^ (2 : ℤ) : ℂ[ε]ˣ) : ℂ[ε]) = 1 :=
    soOddDualUnit_zpow_fst 2
  have h2 : TrivSqZeroExt.fst ((soOddDualUnit ^ (-2 : ℤ) : ℂ[ε]ˣ) : ℂ[ε]) = 1 :=
    soOddDualUnit_zpow_fst (-2)
  have heq1 : ((soOddDualUnit ^ (2 : ℕ) : ℂ[ε]ˣ) : ℂ[ε]) =
      ((soOddDualUnit ^ (2 : ℤ) : ℂ[ε]ˣ) : ℂ[ε]) :=
    congrArg Units.val (zpow_natCast soOddDualUnit 2).symm
  have heq2 : ((soOddDualUnit⁻¹ ^ (2 : ℕ) : ℂ[ε]ˣ) : ℂ[ε]) =
      ((soOddDualUnit ^ (-2 : ℤ) : ℂ[ε]ˣ) : ℂ[ε]) :=
    congrArg Units.val (by simp [zpow_neg])
  rw [heq1, heq2, h1, h2, sub_self]

private lemma soOddCp_dual_fst : TrivSqZeroExt.fst (soOddCp soOddDualUnit) = 0 := by
  rw [soOddCp_def, TrivSqZeroExt.fst_sub, TrivSqZeroExt.fst_one]
  have heq : ((soOddDualUnit ^ (4 : ℕ) : ℂ[ε]ˣ) : ℂ[ε]) =
      ((soOddDualUnit ^ (4 : ℤ) : ℂ[ε]ˣ) : ℂ[ε]) :=
    congrArg Units.val (zpow_natCast soOddDualUnit 4).symm
  rw [heq, soOddDualUnit_zpow_fst, sub_self]

private lemma betaMSMat_one_toMatrix (r n : ℕ) (c : Fin r → Bool)
    (y x : Fin n → Fin r → Bool) (b : Fin r → Bool) :
    betaMSMat (SoOddQMod.spinorPow r ℂ 1 n) (c, y) (x, b) =
      if c = b ∧ y = x then 1 else 0 := by
  have hcm : soOddCm (1 : ℂˣ) = 0 := by simp [soOddCm_def]
  have hcs : soOddCs (1 : ℂˣ) = 0 := by simp [soOddCs_def]
  have hcp : soOddCp (1 : ℂˣ) = 0 := by simp [soOddCp_def]
  have htb : ∀ i, thetaBlock (SoOddQMod.spinorPow r ℂ 1 n) i = 1 := fun i ↦ by
    rw [thetaBlock_def, thetaBlockDiff_def, hcm, hcs, hcp]; simp
  have htms : thetaMS (SoOddQMod.spinorPow r ℂ 1 n) = 1 := by
    rw [thetaMS_def]
    have hprod : ∀ l : List ℕ, (l.map (thetaBlock (SoOddQMod.spinorPow r ℂ 1 n))).prod = 1 := by
      intro l; induction l with
      | nil => simp
      | cons a t ih => simp [htb a, ih]
    exact hprod _
  rw [betaMSMat_eq, soOddSwapDiag_mul_apply, htms]
  simp only [one_zpow, Units.val_one, one_mul, Matrix.one_apply]
  by_cases h1 : c = b <;> by_cases h2 : y = x <;> simp [h1, h2]

/-- At $s = 1$, `spinorPowBraid` is the symmetric flip permutation. -/
lemma spinorPowBraid_one_toMatrix (r a : ℕ) :
    ∀ (b : ℕ) (y1 : Fin b → Fin r → Bool) (y2 : Fin a → Fin r → Bool)
      (x1 : Fin a → Fin r → Bool) (x2 : Fin b → Fin r → Bool),
      (spinorPowBraid r ℂ 1 a b).toMatrix (y1, y2) (x1, x2) =
        if y1 = x2 ∧ y2 = x1 then 1 else 0
  | 0, y1, y2, x1, x2 => by
    rw [spinorPowBraid_zero_toMatrix]
    have hyx : y1 = x2 := Subsingleton.elim y1 x2
    simp [hyx]
  | b + 1, y1, y2, x1, x2 => by
    rw [spinorPowBraid_succ_toMatrix]
    simp_rw [spinorPowBraid_one_toMatrix r a b, betaMSMat_one_toMatrix]
    rw [Finset.sum_eq_single x1]
    · by_cases h1 : (fun j : Fin b ↦ y1 j.castSucc) = (fun j : Fin b ↦ x2 j.castSucc)
      · by_cases h2 : y1 (Fin.last b) = x2 (Fin.last b)
        · have hyx : y1 = x2 :=
            funext fun j ↦ Fin.lastCases h2 (fun k ↦ congrFun h1 k) j
          by_cases h3 : y2 = x1 <;> simp [h3, hyx]
        · have hyx : y1 ≠ x2 := fun h ↦ h2 (by rw [h])
          simp [h1, h2, hyx]
      · have hyx : y1 ≠ x2 := fun h ↦ h1 (by rw [h])
        simp [h1, hyx]
    · intro z _ hz; simp [hz]
    · intro h; exact (h (Finset.mem_univ _)).elim

/-- At $s = 1$, the ribbon twist `spinorPowTwist r ℂ 1 n` is the identity matrix. -/
theorem spinorPowTwist_one_toMatrix (r n : ℕ) :
    (spinorPowTwist r ℂ 1 n).toMatrix = 1 := by
  ext y x
  rw [spinorPowTwist_toMatrix, Matrix.one_apply]
  simp_rw [spinorPowBraid_one_toMatrix]
  rw [Finset.sum_eq_single x]
  · simp
  · intro u _ hu; simp [hu]
  · intro h; exact (h (Finset.mem_univ _)).elim

private lemma thetaBlockDiff_dual_apply_classical_hw {r n : ℕ} {u : Fin r → ℤ}
    {v₀ : (Fin n → Fin r → Bool) → ℂ} (hv₀ : IsSoOddHW (SoOddQMod.spinorPow r ℂ 1 n) u v₀)
    {i : ℕ} (hi : i < r) (y : (Fin n → Fin r → Bool) × (Fin r → Bool)) (b : Fin r → Bool) :
    ∑ x : Fin n → Fin r → Bool,
      thetaBlockDiff (SoOddQMod.spinorPow r ℂ[ε] soOddDualUnit n) i y (x, b) *
        TrivSqZeroExt.inl (v₀ x) = 0 := by
  let M_ε := SoOddQMod.spinorPow r ℂ[ε] soOddDualUnit n
  have hK : ∀ (A : Matrix (Fin n → Fin r → Bool) (Fin n → Fin r → Bool) ℂ[ε])
      (B : Matrix (Fin r → Bool) (Fin r → Bool) ℂ[ε]) (c : ℂ[ε]),
      TrivSqZeroExt.fst c = 0 →
      A.map (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom *ᵥ v₀ = 0 →
      ∑ x, c * (A ⊗ₖ B) y (x, b) * TrivSqZeroExt.inl (v₀ x) = 0 := by
    intro A B c hc hA
    have hsum_fst : TrivSqZeroExt.fst (∑ x, A y.1 x * TrivSqZeroExt.inl (v₀ x)) = 0 := by
      have h0 : (A.map (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom *ᵥ v₀) y.1 = 0 := by rw [hA]; rfl
      simp only [TrivSqZeroExt.fst_sum, TrivSqZeroExt.fst_mul, TrivSqZeroExt.fst_inl]
      simpa [Matrix.mulVec, dotProduct, Matrix.map_apply] using h0
    calc ∑ x, c * (A ⊗ₖ B) y (x, b) * TrivSqZeroExt.inl (v₀ x)
        = (c * ∑ x, A y.1 x * TrivSqZeroExt.inl (v₀ x)) * B y.2 b := by
          rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          simp only [Matrix.kroneckerMap_apply]; ring
      _ = 0 := by rw [dual_mul_eq_zero_of_fst hc hsum_fst, zero_mul]
  rw [thetaBlockDiff_def]
  simp only [Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, add_mul,
    Finset.sum_mul, Finset.sum_add_distrib]
  have hs1 : ∑ x, ∑ j ∈ Finset.Ioo i r,
      soOddCm soOddDualUnit * (soOddEm M_ε i j ⊗ₖ spinorFm r ℂ[ε] soOddDualUnit i j) y (x, b) *
        TrivSqZeroExt.inl (v₀ x) = 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    simp only [Finset.mem_Ioo] at hj
    refine hK _ _ _ soOddCm_dual_fst ?_
    rw [soOddEm_dual_fst_map]
    exact soOddEm_mulVec_hw hv₀ hj.1 hj.2
  have hs2 : ∑ x, soOddCs soOddDualUnit *
      (soOddEs M_ε i ⊗ₖ spinorFs r ℂ[ε] soOddDualUnit i) y (x, b) *
      TrivSqZeroExt.inl (v₀ x) = 0 := by
    refine hK _ _ _ soOddCs_dual_fst ?_
    rw [soOddEs_dual_fst_map]
    exact soOddEs_mulVec_hw hv₀ hi
  have hs3 : ∑ x, ∑ j ∈ Finset.Ioo i r,
      soOddCp soOddDualUnit * (soOddEp M_ε i j ⊗ₖ spinorFpHat r ℂ[ε] soOddDualUnit i j) y (x, b) *
        TrivSqZeroExt.inl (v₀ x) = 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    simp only [Finset.mem_Ioo] at hj
    refine hK _ _ _ soOddCp_dual_fst ?_
    rw [soOddEp_dual_fst_map]
    exact soOddEp_mulVec_hw hv₀ hj.1 hj.2
  rw [hs1, hs2, hs3, add_zero, add_zero]

private lemma spinorPowBraid_dual_apply_classical_hw {r a : ℕ} {u : Fin r → ℤ}
    {v₀ : (Fin a → Fin r → Bool) → ℂ} (hv₀ : IsSoOddHW (SoOddQMod.spinorPow r ℂ 1 a) u v₀) :
    ∀ (b : ℕ) (y1 : Fin b → Fin r → Bool) (y2 : Fin a → Fin r → Bool) (x2 : Fin b → Fin r → Bool),
      ∑ x1 : Fin a → Fin r → Bool,
        (spinorPowBraid r ℂ[ε] soOddDualUnit a b).toMatrix (y1, y2) (x1, x2) *
          TrivSqZeroExt.inl (v₀ x1) =
        if y1 = x2 then
          ((soOddDualUnit ^ soOddWeightDot r u
            ((SoOddQMod.spinorPow r ℂ[ε] soOddDualUnit b).wt x2) :
            ℂ[ε]ˣ) : ℂ[ε]) * TrivSqZeroExt.inl (v₀ y2)
        else 0 := by
  let M_ε := SoOddQMod.spinorPow r ℂ[ε] soOddDualUnit a
  have htheta : ∀ (y : (Fin a → Fin r → Bool) × (Fin r → Bool)) (c : Fin r → Bool),
      ∑ x, thetaMS M_ε y (x, c) * TrivSqZeroExt.inl (v₀ x) =
        if y.2 = c then TrivSqZeroExt.inl (v₀ y.1) else 0 := by
    have hprod : ∀ (l : List ℕ), (∀ i ∈ l, i < r) →
        ∀ (y : (Fin a → Fin r → Bool) × (Fin r → Bool)) (c : Fin r → Bool),
          ∑ x, (l.map (thetaBlock M_ε)).prod y (x, c) * TrivSqZeroExt.inl (v₀ x) =
            if y.2 = c then TrivSqZeroExt.inl (v₀ y.1) else 0 := by
      intro l hl
      induction l with
      | nil =>
        intro y c
        simp only [List.map_nil, List.prod_nil, Matrix.one_apply]
        rw [Finset.sum_eq_single y.1]
        · rcases y with ⟨y1, y2⟩; by_cases h : y2 = c <;> simp [h]
        · intro x _ hx; have hne : y ≠ (x, c) := fun h ↦ hx (by rw [h]); simp [hne]
        · intro h; exact (h (Finset.mem_univ _)).elim
      | cons i t ih =>
        intro y c
        have hi : i < r := hl i List.mem_cons_self
        have ht : ∀ j ∈ t, j < r := fun j hj ↦ hl j (List.mem_cons_of_mem i hj)
        simp only [List.map_cons, List.prod_cons, Matrix.mul_apply, Finset.sum_mul]
        rw [Finset.sum_comm]
        calc ∑ z, ∑ x, thetaBlock M_ε i y z * (t.map (thetaBlock M_ε)).prod z (x, c) *
                TrivSqZeroExt.inl (v₀ x)
            = ∑ z, thetaBlock M_ε i y z *
                ∑ x, (t.map (thetaBlock M_ε)).prod z (x, c) * TrivSqZeroExt.inl (v₀ x) := by
              refine Finset.sum_congr rfl fun z _ ↦ ?_
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ ↦ mul_assoc _ _ _
          _ = ∑ z, thetaBlock M_ε i y z * (if z.2 = c then TrivSqZeroExt.inl (v₀ z.1) else 0) :=
              Finset.sum_congr rfl fun z _ ↦ by rw [ih ht z c]
          _ = ∑ z1, thetaBlock M_ε i y (z1, c) * TrivSqZeroExt.inl (v₀ z1) := by
              rw [Fintype.sum_prod_type]
              refine Finset.sum_congr rfl fun z1 _ ↦ ?_
              rw [Finset.sum_eq_single c]
              · simp
              · intro d _ hd; simp [hd]
              · intro h; exact (h (Finset.mem_univ _)).elim
          _ = if y.2 = c then TrivSqZeroExt.inl (v₀ y.1) else 0 := by
              simp only [thetaBlock_def, Matrix.add_apply, add_mul, Finset.sum_add_distrib,
                Matrix.one_apply]
              rw [thetaBlockDiff_dual_apply_classical_hw hv₀ hi y c, add_zero]
              rw [Finset.sum_eq_single y.1]
              · rcases y with ⟨y1, y2⟩; by_cases h : y2 = c <;> simp [h]
              · intro z1 _ hz1; have hne : y ≠ (z1, c) := fun h ↦ hz1 (by rw [h]); simp [hne]
              · intro h; exact (h (Finset.mem_univ _)).elim
    intro y c; rw [thetaMS_def]; exact hprod (List.range r) (fun _ hi ↦ List.mem_range.mp hi) y c
  have hbeta : ∀ (c : Fin r → Bool) (y : Fin a → Fin r → Bool) (d : Fin r → Bool),
      ∑ x, betaMSMat M_ε (c, y) (x, d) * TrivSqZeroExt.inl (v₀ x) =
        if c = d then ((soOddDualUnit ^ soOddWeightDot r u (spinorWt r d) : ℂ[ε]ˣ) : ℂ[ε]) *
          TrivSqZeroExt.inl (v₀ y) else 0 := by
    intro c y d
    have h1 : ∑ x, betaMSMat M_ε (c, y) (x, d) * TrivSqZeroExt.inl (v₀ x) =
        ((soOddDualUnit ^ soOddWeightDot r (M_ε.wt y) (spinorWt r c) : ℂ[ε]ˣ) : ℂ[ε]) *
          ∑ x, thetaMS M_ε (y, c) (x, d) * TrivSqZeroExt.inl (v₀ x) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [betaMSMat_eq, soOddSwapDiag_mul_apply, mul_assoc]; rfl
    rw [h1, htheta (y, c) d]
    by_cases hcd : c = d
    · subst hcd
      simp only [↓reduceIte]
      by_cases hvy : v₀ y = 0
      · simp [hvy]
      · have hwt : M_ε.wt y = u := by
          rw [spinorPow_wt_indep, ← spinorPow_wt_indep r ℂ 1 a]; exact hv₀.1 y hvy
        rw [hwt]
    · simp [hcd]
  intro b
  induction b with
  | zero =>
    intro y1 y2 x2
    have hyx : y1 = x2 := Subsingleton.elim y1 x2
    simp only [spinorPowBraid_zero_toMatrix, hyx, ↓reduceIte, SoOddQMod.spinorPow_wt,
      Finset.univ_eq_empty, Finset.sum_empty, soOddWeightDot_zero_right, zpow_zero, Units.val_one,
      one_mul]
    rw [Finset.sum_eq_single y2]
    · simp
    · intro x _ hx; simp [Ne.symm hx]
    · intro h; exact (h (Finset.mem_univ _)).elim
  | succ b ih =>
    intro y1 y2 x2
    simp_rw [spinorPowBraid_succ_toMatrix, Finset.sum_mul]
    rw [Finset.sum_comm]
    calc ∑ z, ∑ x1,
            betaMSMat M_ε (y1 (Fin.last b), y2) (z, x2 (Fin.last b)) *
              (spinorPowBraid r ℂ[ε] soOddDualUnit a b).toMatrix
                (fun j ↦ y1 j.castSucc, z) (x1, fun j ↦ x2 j.castSucc) *
              TrivSqZeroExt.inl (v₀ x1)
        = ∑ z, betaMSMat M_ε (y1 (Fin.last b), y2) (z, x2 (Fin.last b)) *
            ∑ x1, (spinorPowBraid r ℂ[ε] soOddDualUnit a b).toMatrix
              (fun j ↦ y1 j.castSucc, z) (x1, fun j ↦ x2 j.castSucc) *
              TrivSqZeroExt.inl (v₀ x1) := by
          refine Finset.sum_congr rfl fun z _ ↦ ?_
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ mul_assoc _ _ _
      _ = ∑ z, betaMSMat M_ε (y1 (Fin.last b), y2) (z, x2 (Fin.last b)) *
            (if (fun j : Fin b ↦ y1 j.castSucc) = (fun j : Fin b ↦ x2 j.castSucc) then
              ((soOddDualUnit ^ soOddWeightDot r u
                ((SoOddQMod.spinorPow r ℂ[ε] soOddDualUnit b).wt (fun j ↦ x2 j.castSucc)) :
                ℂ[ε]ˣ) : ℂ[ε]) * TrivSqZeroExt.inl (v₀ z)
            else 0) :=
          Finset.sum_congr rfl fun z _ ↦ by rw [ih]
      _ = _ := by
          by_cases hpre : (fun j : Fin b ↦ y1 j.castSucc) = (fun j : Fin b ↦ x2 j.castSucc)
          · simp only [hpre, ↓reduceIte]
            calc ∑ z, betaMSMat M_ε (y1 (Fin.last b), y2) (z, x2 (Fin.last b)) *
                  (((soOddDualUnit ^ soOddWeightDot r u
                    ((SoOddQMod.spinorPow r ℂ[ε] soOddDualUnit b).wt (fun j ↦ x2 j.castSucc)) :
                    ℂ[ε]ˣ) : ℂ[ε]) * TrivSqZeroExt.inl (v₀ z))
                = ((soOddDualUnit ^ soOddWeightDot r u
                    ((SoOddQMod.spinorPow r ℂ[ε] soOddDualUnit b).wt (fun j ↦ x2 j.castSucc)) :
                    ℂ[ε]ˣ) : ℂ[ε]) *
                  ∑ z, betaMSMat M_ε (y1 (Fin.last b), y2) (z, x2 (Fin.last b)) *
                    TrivSqZeroExt.inl (v₀ z) := by
                  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
              _ = _ := by
                  rw [hbeta]
                  by_cases hlast : y1 (Fin.last b) = x2 (Fin.last b)
                  · have hyx : y1 = x2 :=
                      funext fun j ↦ Fin.lastCases hlast (fun k ↦ congrFun hpre k) j
                    simp only [hyx, ↓reduceIte, ← mul_assoc, ← Units.val_mul, ← zpow_add]
                    congr 3
                    rw [← soOddWeightDot_add_right, SoOddQMod.spinorPow_wt, SoOddQMod.spinorPow_wt,
                      Fin.sum_univ_castSucc]
                  · have hyx : y1 ≠ x2 := fun h ↦ hlast (by rw [h])
                    simp [hlast, hyx]
          · have hyx : y1 ≠ x2 := fun h ↦ hpre (by rw [h])
            simp [hpre, hyx]

/-- Dual-number ribbon twist action on the `inl`-embedding of any classical ($s = 1$) highest-weight
vector $v_0$ of weight $u$. -/
theorem spinorPowTwist_dual_apply_classical_hw {r n : ℕ} {u : Fin r → ℤ}
    {v₀ : (Fin n → Fin r → Bool) → ℂ} (hv₀ : IsSoOddHW (SoOddQMod.spinorPow r ℂ 1 n) u v₀)
    (y : Fin n → Fin r → Bool) :
    ∑ x : Fin n → Fin r → Bool,
      (spinorPowTwist r ℂ[ε] soOddDualUnit n).toMatrix y x * TrivSqZeroExt.inl (v₀ x) =
      ((soOddDualUnit ^ soOddCasimir r u : ℂ[ε]ˣ) : ℂ[ε]) * TrivSqZeroExt.inl (v₀ y) := by
  simp_rw [spinorPowTwist_toMatrix, Finset.sum_mul]
  rw [Finset.sum_comm]
  have hterm : ∀ z : Fin n → Fin r → Bool,
      ∑ x, (((soOddDualUnit ^ 2) ^ soOddWeightDot r (soOddTwoRho r)
          ((SoOddQMod.spinorPow r ℂ[ε] soOddDualUnit n).wt z) : ℂ[ε]ˣ) : ℂ[ε]) *
          (spinorPowBraid r ℂ[ε] soOddDualUnit n n).toMatrix (y, z) (x, z) *
          TrivSqZeroExt.inl (v₀ x) =
      if y = z then
        (((soOddDualUnit ^ 2) ^ soOddWeightDot r (soOddTwoRho r)
          ((SoOddQMod.spinorPow r ℂ[ε] soOddDualUnit n).wt z) : ℂ[ε]ˣ) : ℂ[ε]) *
          ((soOddDualUnit ^ soOddWeightDot r u
            ((SoOddQMod.spinorPow r ℂ[ε] soOddDualUnit n).wt z) : ℂ[ε]ˣ) : ℂ[ε]) *
          TrivSqZeroExt.inl (v₀ z)
      else 0 := fun z ↦ by
    calc ∑ x, (((soOddDualUnit ^ 2) ^ soOddWeightDot r (soOddTwoRho r)
            ((SoOddQMod.spinorPow r ℂ[ε] soOddDualUnit n).wt z) : ℂ[ε]ˣ) : ℂ[ε]) *
            (spinorPowBraid r ℂ[ε] soOddDualUnit n n).toMatrix (y, z) (x, z) *
            TrivSqZeroExt.inl (v₀ x)
        = (((soOddDualUnit ^ 2) ^ soOddWeightDot r (soOddTwoRho r)
            ((SoOddQMod.spinorPow r ℂ[ε] soOddDualUnit n).wt z) : ℂ[ε]ˣ) : ℂ[ε]) *
          ∑ x, (spinorPowBraid r ℂ[ε] soOddDualUnit n n).toMatrix (y, z) (x, z) *
            TrivSqZeroExt.inl (v₀ x) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ mul_assoc _ _ _
      _ = _ := by
          rw [spinorPowBraid_dual_apply_classical_hw hv₀ n y z z]
          split_ifs <;> ring
  simp_rw [hterm]
  rw [Finset.sum_eq_single y]
  · simp only [↓reduceIte]
    by_cases hvy : v₀ y = 0
    · simp [hvy]
    · have hwt : (SoOddQMod.spinorPow r ℂ[ε] soOddDualUnit n).wt y = u := by
        rw [spinorPow_wt_indep, ← spinorPow_wt_indep r ℂ 1 n]; exact hv₀.1 y hvy
      rw [hwt, ← Units.val_mul]
      congr 2
      rw [soOddCasimir_def, ← zpow_natCast soOddDualUnit 2, ← zpow_mul, ← zpow_add, add_comm]
      simp
  · intro z _ hz; simp [Ne.symm hz]
  · intro h; exact (h (Finset.mem_univ _)).elim

/-- Every classical highest-weight vector in the $s \to 1$ reduction of a generic irreducible
submodule of highest weight `w` has the same Casimir eigenvalue as `w`. -/
theorem generic_irred_reduce_one_hw_casimir_eq {r n : ℕ}
    (V : Submodule (RatFunc ℂ) ((Fin n → Fin r → Bool) → RatFunc ℂ))
    (hV : IsSoOddIrredSubmod (SoOddQMod.spinorPow r (RatFunc ℂ) soOddRatFuncXUnit n) V)
    {w u : Fin r → ℤ} {v : (Fin n → Fin r → Bool) → RatFunc ℂ}
    (hvV : v ∈ V) (hv0 : v ≠ 0)
    (hv : IsSoOddHW (SoOddQMod.spinorPow r (RatFunc ℂ) soOddRatFuncXUnit n) w v)
    {v₀ : (Fin n → Fin r → Bool) → ℂ} (hv₀R : v₀ ∈ soOddReduce 1 V) (hv₀0 : v₀ ≠ 0)
    (hv₀ : IsSoOddHW (SoOddQMod.spinorPow r ℂ 1 n) u v₀) :
    soOddCasimir r u = soOddCasimir r w := by
  have htw_V : ∀ z ∈ V,
      (spinorPowTwist r (RatFunc ℂ) soOddRatFuncXUnit n).toMatrix *ᵥ z =
        ((soOddRatFuncXUnit ^ soOddCasimir r w : (RatFunc ℂ)ˣ) : RatFunc ℂ) • z := by
    refine irred_hom_scalar_of_apply_hw hV hvV hv0 hv
      (spinorPowTwist r (RatFunc ℂ) soOddRatFuncXUnit n) _ ?_
    ext y
    exact spinorPowTwist_apply_hw hv y
  obtain ⟨v_reg, hv_sat, hv_ev⟩ := hv₀R
  let s_reg := soOddRegXUnit 1 one_ne_zero
  have htw_reg : (spinorPowTwist r (SoOddRegAt 1) s_reg n).toMatrix *ᵥ v_reg =
      ((s_reg ^ soOddCasimir r w : (SoOddRegAt 1)ˣ) : SoOddRegAt 1) • v_reg := by
    ext y
    have hK := congrFun (htw_V (fun x ↦ (v_reg x : RatFunc ℂ)) hv_sat) y
    have hmapT := spinorPowTwist_baseChange (SoOddRegAt 1).val.toRingHom r s_reg n
    rw [soOddRegXUnit_map_subtype] at hmapT
    have hpow : (((s_reg ^ soOddCasimir r w : (SoOddRegAt 1)ˣ) : SoOddRegAt 1) : RatFunc ℂ) =
        ((soOddRatFuncXUnit ^ soOddCasimir r w : (RatFunc ℂ)ˣ) : RatFunc ℂ) := by
      change ((Units.map (SoOddRegAt 1).val.toRingHom.toMonoidHom
        (s_reg ^ soOddCasimir r w) : (RatFunc ℂ)ˣ) : RatFunc ℂ) = _
      rw [map_zpow, soOddRegXUnit_map_subtype]
    have hL : (((spinorPowTwist r (SoOddRegAt 1) s_reg n).toMatrix *ᵥ v_reg) y : RatFunc ℂ) =
        ((spinorPowTwist r (RatFunc ℂ) soOddRatFuncXUnit n).toMatrix *ᵥ
          fun x ↦ (v_reg x : RatFunc ℂ)) y := by
      simp only [Matrix.mulVec, dotProduct]
      change (SoOddRegAt 1).val (∑ x, _) = _
      rw [map_sum]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [map_mul]
      have hT := congrArg (fun M : Matrix _ _ (RatFunc ℂ) ↦ M y x) hmapT
      simpa [Matrix.map_apply] using congrArg (· * (v_reg x : RatFunc ℂ)) hT
    calc (((spinorPowTwist r (SoOddRegAt 1) s_reg n).toMatrix *ᵥ v_reg) y : RatFunc ℂ)
        = ((spinorPowTwist r (RatFunc ℂ) soOddRatFuncXUnit n).toMatrix *ᵥ
            fun x ↦ (v_reg x : RatFunc ℂ)) y := hL
      _ = ((soOddRatFuncXUnit ^ soOddCasimir r w : (RatFunc ℂ)ˣ) : RatFunc ℂ) *
            (v_reg y : RatFunc ℂ) := hK
      _ = (((((s_reg ^ soOddCasimir r w : (SoOddRegAt 1)ˣ) : SoOddRegAt 1) • v_reg) y) :
            RatFunc ℂ) := by
          simp only [Pi.smul_apply, smul_eq_mul]
          rw [Subalgebra.coe_mul, hpow]
  let v_jet : (Fin n → Fin r → Bool) → ℂ[ε] := fun x ↦ soOddJetAt 1 (v_reg x)
  let v₁ : (Fin n → Fin r → Bool) → ℂ := fun x ↦ TrivSqZeroExt.snd (v_jet x)
  have hv_decomp : ∀ x, v_jet x = TrivSqZeroExt.inl (v₀ x) + TrivSqZeroExt.inr (v₁ x) := fun x ↦ by
    apply TrivSqZeroExt.ext
    · simp [v_jet, soOddJetAt_fst, hv_ev x]
    · simp [v₁]
  have htw_jet : ∀ y, ∑ x, (spinorPowTwist r ℂ[ε] soOddDualUnit n).toMatrix y x * v_jet x =
      ((soOddDualUnit ^ soOddCasimir r w : ℂ[ε]ˣ) : ℂ[ε]) * v_jet y := fun y ↦ by
    have h1 := congrArg (soOddJetAt 1) (congrFun htw_reg y)
    have hmapT := spinorPowTwist_baseChange (soOddJetAt 1).toRingHom r s_reg n
    rw [soOddRegXUnit_map_jetAt_one] at hmapT
    have hpow : soOddJetAt 1 ((s_reg ^ soOddCasimir r w : (SoOddRegAt 1)ˣ) : SoOddRegAt 1) =
        ((soOddDualUnit ^ soOddCasimir r w : ℂ[ε]ˣ) : ℂ[ε]) := by
      change ((Units.map (soOddJetAt 1).toRingHom.toMonoidHom
        (s_reg ^ soOddCasimir r w) : ℂ[ε]ˣ) : ℂ[ε]) = _
      rw [map_zpow, soOddRegXUnit_map_jetAt_one]
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, map_sum, map_mul, hpow] at h1
    refine (Finset.sum_congr rfl fun x _ ↦ ?_).symm.trans h1
    have hT := congrArg (fun M : Matrix _ _ ℂ[ε] ↦ M y x) hmapT
    simp only [Matrix.map_apply] at hT
    exact congrArg (· * v_jet x) hT
  have htw_inr : ∀ y,
      ∑ x, (spinorPowTwist r ℂ[ε] soOddDualUnit n).toMatrix y x * TrivSqZeroExt.inr (v₁ x) =
        TrivSqZeroExt.inr (v₁ y) := fun y ↦ by
    have hfstT : (spinorPowTwist r ℂ[ε] soOddDualUnit n).toMatrix.map
        (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom = 1 := by
      rw [spinorPowTwist_baseChange, soOddDualUnit_fst_map, spinorPowTwist_one_toMatrix]
    apply TrivSqZeroExt.ext
    · simp only [TrivSqZeroExt.fst_sum, TrivSqZeroExt.fst_mul, TrivSqZeroExt.fst_inr, mul_zero,
        Finset.sum_const_zero]
    · simp only [TrivSqZeroExt.snd_sum, DualNumber.snd_mul, TrivSqZeroExt.fst_inr, mul_zero,
        TrivSqZeroExt.snd_inr, add_zero]
      have h1 : ∀ x, TrivSqZeroExt.fst ((spinorPowTwist r ℂ[ε] soOddDualUnit n).toMatrix y x) =
          if y = x then 1 else 0 := fun x ↦ by
        have := congrArg (fun M : Matrix _ _ ℂ ↦ M y x) hfstT
        simp only [Matrix.map_apply, Matrix.one_apply] at this
        exact this
      simp_rw [h1]
      rw [Finset.sum_eq_single y]
      · simp
      · intro x _ hx; simp [Ne.symm hx]
      · intro h; exact (h (Finset.mem_univ _)).elim
  obtain ⟨y₀, hy₀⟩ : ∃ y₀, v₀ y₀ ≠ 0 := by
    by_contra h; push Not at h; exact hv₀0 (funext h)
  have heq := htw_jet y₀
  simp_rw [hv_decomp, mul_add, Finset.sum_add_distrib,
    spinorPowTwist_dual_apply_classical_hw hv₀, htw_inr] at heq
  have hsnd := congrArg TrivSqZeroExt.snd heq
  simp only [TrivSqZeroExt.snd_add, DualNumber.snd_mul, soOddDualUnit_zpow_fst,
    soOddDualUnit_zpow_snd, TrivSqZeroExt.fst_inl, TrivSqZeroExt.snd_inl, TrivSqZeroExt.fst_inr,
    TrivSqZeroExt.snd_inr, mul_zero, zero_add, one_mul, add_zero] at hsnd
  have hC : (soOddCasimir r u : ℂ) = (soOddCasimir r w : ℂ) :=
    mul_right_cancel₀ hy₀ (by linear_combination hsnd)
  exact Int.cast_injective hC

/-- **Generic Weyl Character Formula**: for every $r \ge 1$ and every irreducible submodule $V$
of $S^{\otimes n}_X$ over `RatFunc ℂ` containing a nonzero highest-weight vector of weight $w$,
the weight $w$ is dominant (`IsSoOddDom r w`) and $\chi(V) \cdot A_{2\rho} = A_{w + 2\rho}$. -/
theorem generic_irred_weyl_char {r n : ℕ} (hr : 1 ≤ r)
    (V : Submodule (RatFunc ℂ) ((Fin n → Fin r → Bool) → RatFunc ℂ))
    (hV : IsSoOddIrredSubmod (SoOddQMod.spinorPow r (RatFunc ℂ) soOddRatFuncXUnit n) V)
    (w : Fin r → ℤ) (v : (Fin n → Fin r → Bool) → RatFunc ℂ)
    (hvV : v ∈ V) (hv0 : v ≠ 0)
    (hv : IsSoOddHW (SoOddQMod.spinorPow r (RatFunc ℂ) soOddRatFuncXUnit n) w v) :
    IsSoOddDom r w ∧
      soOddSubmodChar (SoOddQMod.spinorPow r (RatFunc ℂ) soOddRatFuncXUnit n) V *
          soOddWeylDen r =
        soOddWeylNum r (w + soOddTwoRho r) := by
  let M_K := SoOddQMod.spinorPow r (RatFunc ℂ) soOddRatFuncXUnit n
  let M_1 := SoOddQMod.spinorPow r ℂ 1 n
  have h1 : Units.mk0 (1 : ℂ) one_ne_zero = 1 := Units.ext rfl
  have hR_sub : IsSoOddSubmod M_1 (soOddReduce 1 V) := by
    have h := soOddReduce_isSoOddSubmod one_ne_zero V hV.1
    rw [h1] at h
    exact h
  have hR_char : soOddSubmodChar M_1 (soOddReduce 1 V) = soOddSubmodChar M_K V := by
    have h := soOddSubmodChar_soOddReduce one_ne_zero V hV.1
    rw [h1] at h
    exact h
  obtain ⟨m, U, hU_irr, hU_sup, hU_ind⟩ :=
    classical_exists_irred_decomp r n (soOddReduce 1 V) hR_sub
  have hU_hw : ∀ j : Fin m, ∃ v₀ ∈ U j, v₀ ≠ 0 ∧ IsSoOddHW M_1 w v₀ := fun j ↦ by
    obtain ⟨u, v₀, hv₀U, hv₀0, hv₀_hw⟩ := exists_soOddHW_of_ne_bot (hU_irr j).1 (hU_irr j).2.1
    have hv₀R : v₀ ∈ soOddReduce 1 V := by rw [← hU_sup]; exact le_iSup U j hv₀U
    have hcas := generic_irred_reduce_one_hw_casimir_eq V hV hvV hv0 hv hv₀R hv₀0 hv₀_hw
    have hu_dom :=
      (PaperLib.CategoryTheory.ModularTensorExtension.classical_irred_weyl_char
        hr (U j) (hU_irr j) u v₀ hv₀U hv₀0 hv₀_hw).1
    have hws_R : soOddWeightSubspace M_1 (soOddReduce 1 V) u ≠ ⊥ := fun hbot ↦ hv₀0 (by
      have hm : v₀ ∈ soOddWeightSubspace M_1 (soOddReduce 1 V) u :=
        ⟨hv₀R, fun x hx ↦ by_contra fun h0 ↦ hx (hv₀_hw.1 x h0)⟩
      rwa [hbot, Submodule.mem_bot] at hm)
    have hws_V : soOddWeightSubspace M_K V u ≠ ⊥ := fun hbot ↦ by
      have hc := congrArg (fun f : AddMonoidAlgebra ℤ (Fin r → ℤ) ↦ f.coeff u) hR_char
      rw [coeff_soOddSubmodChar, coeff_soOddSubmodChar, hbot, finrank_bot, Nat.cast_zero,
        Nat.cast_eq_zero, Submodule.finrank_eq_zero] at hc
      exact hws_R hc
    obtain ⟨l, hl⟩ := irred_weight_eq_sub_fSeqWeight hV hvV hv0 hv hws_V
    have huw : u = w := by
      cases l with
      | nil => simpa using hl
      | cons i l' =>
        exfalso
        have hlt := soOddCasimir_lt_of_sub_fSeqWeight hu_dom (List.cons_ne_nil i l')
          (by rw [hl]; abel)
        omega
    subst huw
    exact ⟨v₀, hv₀U, hv₀0, hv₀_hw⟩
  have hchar_sum : soOddSubmodChar M_K V = ∑ j : Fin m, soOddSubmodChar M_1 (U j) := by
    rw [← hR_char, ← hU_sup]
    exact soOddSubmodChar_iSup_of_indep U (fun j ↦ (hU_irr j).1) hU_ind
  have hm_eq : m = 1 := by
    have hc := congrArg (fun f : AddMonoidAlgebra ℤ (Fin r → ℤ) ↦ f.coeff w) hchar_sum
    rw [coeff_soOddSubmodChar, irred_weightSpace_hw_finrank_eq_one hV hvV hv0 hv,
      AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply] at hc
    have hterm : ∀ j : Fin m, (soOddSubmodChar M_1 (U j)).coeff w = 1 := fun j ↦ by
      obtain ⟨v₀, hv₀U, hv₀0, hv₀_hw⟩ := hU_hw j
      rw [coeff_soOddSubmodChar, irred_weightSpace_hw_finrank_eq_one (hU_irr j) hv₀U hv₀0 hv₀_hw]
      rfl
    simp_rw [hterm] at hc
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
      Nat.cast_one] at hc
    exact Nat.cast_injective hc.symm
  subst hm_eq
  obtain ⟨v₀, hv₀U, hv₀0, hv₀_hw⟩ := hU_hw 0
  have hcl :=
    PaperLib.CategoryTheory.ModularTensorExtension.classical_irred_weyl_char
      hr (U 0) (hU_irr 0) w v₀ hv₀U hv₀0 hv₀_hw
  rw [hchar_sum, Fin.sum_univ_one]
  exact hcl

end GenericWeylChar

/-! ### 4. Tensor-Spinor Submodules, Generic Pieri, Alcove Predecessor, and Generic Scalars -/

section GenericPieriAndScalars

/-- Tensoring a submodule $V \subseteq S^{\otimes n}$ on the right with the spinor module $S$,
realized inside $S^{\otimes (n + 1)}$ via `Fin.snoc`. -/
def tensorSpinorSubmod {r n : ℕ} {K : Type*} [Field K]
    (V : Submodule K ((Fin n → Fin r → Bool) → K)) :
    Submodule K ((Fin (n + 1) → Fin r → Bool) → K) where
  carrier := {u | ∀ b : Fin r → Bool, (fun x ↦ u (Fin.snoc x b)) ∈ V}
  add_mem' {_ _} hu hv b := V.add_mem (hu b) (hv b)
  zero_mem' _ := V.zero_mem
  smul_mem' c {_} hv b := V.smul_mem c (hv b)

@[simp]
lemma mem_tensorSpinorSubmod {r n : ℕ} {K : Type*} [Field K]
    (V : Submodule K ((Fin n → Fin r → Bool) → K)) (u : (Fin (n + 1) → Fin r → Bool) → K) :
    u ∈ tensorSpinorSubmod V ↔ ∀ b : Fin r → Bool, (fun x ↦ u (Fin.snoc x b)) ∈ V := Iff.rfl

private lemma snoc_castSucc_eq {n : ℕ} {α : Type*} (x : Fin n → α) (b : α) :
    (fun j : Fin n ↦ Fin.snoc (α := fun _ ↦ α) x b j.castSucc) = x :=
  funext fun j ↦ Fin.snoc_castSucc (α := fun _ ↦ α) b x j

private lemma fin_snoc_init_last {n : ℕ} {α : Type*} (z : Fin (n + 1) → α) :
    Fin.snoc (α := fun _ ↦ α) (fun j : Fin n ↦ z j.castSucc) (z (Fin.last n)) = z :=
  funext fun j ↦ Fin.lastCases (Fin.snoc_last _ _)
    (fun k ↦ Fin.snoc_castSucc (α := fun _ ↦ α) _ _ k) j

lemma tensorSpinorSubmod_isSoOddSubmod {r n : ℕ} {K : Type*} [Field K] {s : Kˣ}
    {V : Submodule K ((Fin n → Fin r → Bool) → K)}
    (hV : IsSoOddSubmod (SoOddQMod.spinorPow r K s n) V) :
    IsSoOddSubmod (SoOddQMod.spinorPow r K s (n + 1)) (tensorSpinorSubmod V) := by
  let M_n := SoOddQMod.spinorPow r K s n
  let M_s := SoOddQMod.spinorPow r K s (n + 1)
  have hwt_snoc : ∀ x b, M_s.wt (Fin.snoc x b) = M_n.wt x + spinorWt r b := fun x b ↦ by
    simp only [M_s, M_n, SoOddQMod.spinorPow_wt, Fin.sum_univ_castSucc, Fin.snoc_castSucc,
      Fin.snoc_last]
  refine ⟨?_, ?_, ?_⟩
  · intro u hu w b
    have hEq : (fun x ↦ soOddWeightProj M_s w u (Fin.snoc x b)) =
        soOddWeightProj M_n (w - spinorWt r b) (fun x ↦ u (Fin.snoc x b)) := by
      ext x
      rw [soOddWeightProj_apply, soOddWeightProj_apply, hwt_snoc]
      by_cases h : M_n.wt x + spinorWt r b = w
      · have h' : M_n.wt x = w - spinorWt r b := eq_sub_of_add_eq h
        simp [h']
      · have h' : M_n.wt x ≠ w - spinorWt r b := fun heq ↦ h (by rw [heq, sub_add_cancel])
        simp [h, h']
    rw [hEq]; exact hV.1 _ (hu b) _
  · intro i u hu b
    have hEq : (fun y ↦ (M_s.eOp i *ᵥ u) (Fin.snoc y b)) =
        (((s ^ 2) ^ soOddKExp r i (spinorWt r b) : Kˣ) : K) •
          (M_n.eOp i *ᵥ (fun x ↦ u (Fin.snoc x b))) +
        ∑ c : Fin r → Bool, spinorE r K i b c • (fun x ↦ u (Fin.snoc x c)) := by
      ext y
      simp only [Matrix.mulVec, dotProduct, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Finset.sum_apply, Finset.mul_sum]
      rw [Fintype.sum_equiv (finSnocEquiv n (Fin r → Bool)) _
        (fun p ↦ M_s.eOp i (Fin.snoc y b) (Fin.snoc p.1 p.2) * u (Fin.snoc p.1 p.2))
        (fun z ↦ by simp [finSnocEquiv_apply, fin_snoc_init_last])]
      rw [Fintype.sum_prod_type]
      have hterm : ∀ x c,
          M_s.eOp i (Fin.snoc y b) (Fin.snoc x c) * u (Fin.snoc x c) =
          (M_n.eOp i y x * (if b = c then (((s ^ 2) ^ soOddKExp r i (spinorWt r b) : Kˣ) : K)
            else 0)) * u (Fin.snoc x c) +
          (if y = x then 1 else 0) * spinorE r K i b c * u (Fin.snoc x c) := fun x c ↦ by
        rw [SoOddQMod.spinorPow_succ_eOp]
        simp only [snoc_castSucc_eq, Fin.snoc_last, SoOddQMod.kOp_apply, SoOddQMod.spinor_wt, M_n]
        ring
      simp_rw [hterm, Finset.sum_add_distrib]
      congr 1
      · refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [Finset.sum_eq_single b]
        · simp only [↓reduceIte]; ring
        · intro c _ hc; simp [Ne.symm hc]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        rw [Finset.sum_eq_single y]
        · simp
        · intro x _ hx; simp [Ne.symm hx]
        · intro h; exact (h (Finset.mem_univ _)).elim
    rw [hEq]
    exact V.add_mem (V.smul_mem _ (hV.2.1 i _ (hu b)))
      (V.sum_mem fun c _ ↦ V.smul_mem _ (hu c))
  · intro i u hu b
    have hkInv_mem : ∀ v ∈ V, M_n.kInvOp i *ᵥ v ∈ V := fun v hv ↦ by
      have hEq : M_n.kInvOp i *ᵥ v = ∑ w ∈ Finset.univ.image M_n.wt,
          (((s ^ 2) ^ (-soOddKExp r i w) : Kˣ) : K) • soOddWeightProj M_n w v := by
        ext x
        rw [Matrix.mulVec, dotProduct, Finset.sum_apply]
        rw [Finset.sum_eq_single x]
        · rw [SoOddQMod.kInvOp_apply]
          simp only [↓reduceIte, Pi.smul_apply, smul_eq_mul, soOddWeightProj_apply]
          rw [Finset.sum_eq_single (M_n.wt x)]
          · simp
          · intro w _ hw; simp [Ne.symm hw]
          · intro h; exact (h (Finset.mem_image_of_mem M_n.wt (Finset.mem_univ x))).elim
        · intro y _ hy; simp [SoOddQMod.kInvOp_apply, Ne.symm hy]
        · intro h; exact (h (Finset.mem_univ _)).elim
      rw [hEq]
      exact V.sum_mem fun w _ ↦ V.smul_mem _ (hV.1 v hv w)
    have hEq : (fun y ↦ (M_s.fOp i *ᵥ u) (Fin.snoc y b)) =
        M_n.fOp i *ᵥ (fun x ↦ u (Fin.snoc x b)) +
        ∑ c : Fin r → Bool, spinorF r K i b c • (M_n.kInvOp i *ᵥ (fun x ↦ u (Fin.snoc x c))) := by
      ext y
      simp only [Matrix.mulVec, dotProduct, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Finset.sum_apply, Finset.mul_sum]
      rw [Fintype.sum_equiv (finSnocEquiv n (Fin r → Bool)) _
        (fun p ↦ M_s.fOp i (Fin.snoc y b) (Fin.snoc p.1 p.2) * u (Fin.snoc p.1 p.2))
        (fun z ↦ by simp [finSnocEquiv_apply, fin_snoc_init_last])]
      rw [Fintype.sum_prod_type]
      have hterm : ∀ x c,
          M_s.fOp i (Fin.snoc y b) (Fin.snoc x c) * u (Fin.snoc x c) =
          (M_n.fOp i y x * (if b = c then 1 else 0)) * u (Fin.snoc x c) +
          (M_n.kInvOp i y x * spinorF r K i b c) * u (Fin.snoc x c) := fun x c ↦ by
        rw [SoOddQMod.spinorPow_succ_fOp]
        simp only [snoc_castSucc_eq, Fin.snoc_last, M_n]
        ring
      simp_rw [hterm, Finset.sum_add_distrib]
      congr 1
      · refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [Finset.sum_eq_single b]
        · simp
        · intro c _ hc; simp [Ne.symm hc]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun x _ ↦ by ring
    rw [hEq]
    exact V.add_mem (hV.2.2 i _ (hu b))
      (V.sum_mem fun c _ ↦ V.smul_mem _ (hkInv_mem _ (hu c)))

/-- The formal character of `tensorSpinorSubmod V` equals $\chi(V) \cdot \chi_S$. -/
theorem soOddSubmodChar_tensorSpinorSubmod {r n : ℕ} {K : Type*} [Field K] {s : Kˣ}
    (V : Submodule K ((Fin n → Fin r → Bool) → K)) :
    soOddSubmodChar (SoOddQMod.spinorPow r K s (n + 1)) (tensorSpinorSubmod V) =
      soOddSubmodChar (SoOddQMod.spinorPow r K s n) V * soOddSpinorChar r := by
  let M_n := SoOddQMod.spinorPow r K s n
  let M_s := SoOddQMod.spinorPow r K s (n + 1)
  have hwt_snoc : ∀ x b, M_s.wt (Fin.snoc x b) = M_n.wt x + spinorWt r b := fun x b ↦ by
    simp only [M_s, M_n, SoOddQMod.spinorPow_wt, Fin.sum_univ_castSucc, Fin.snoc_castSucc,
      Fin.snoc_last]
  ext w
  rw [coeff_soOddSubmodChar]
  let e : soOddWeightSubspace M_s (tensorSpinorSubmod V) w ≃ₗ[K]
      (∀ b : Fin r → Bool, soOddWeightSubspace M_n V (w - spinorWt r b)) :=
    { toFun := fun u b ↦ ⟨fun x ↦ u.1 (Fin.snoc x b), u.2.1 b, fun x hx ↦
        u.2.2 (Fin.snoc x b) (by rw [hwt_snoc]; intro h; exact hx (eq_sub_of_add_eq h))⟩
      invFun := fun f ↦ ⟨fun z ↦ (f (z (Fin.last n))).1 (fun j ↦ z j.castSucc),
        fun b ↦ by
          have hEq : (fun x ↦ (f (Fin.snoc (α := fun _ ↦ Fin r → Bool) x b (Fin.last n))).1
              (fun j ↦ Fin.snoc (α := fun _ ↦ Fin r → Bool) x b j.castSucc)) = (f b).1 := by
            ext x; rw [Fin.snoc_last, snoc_castSucc_eq]
          rw [hEq]; exact (f b).2.1,
        fun z hz ↦ (f (z (Fin.last n))).2.2 (fun j ↦ z j.castSucc) fun hEq ↦ hz (by
          rw [← fin_snoc_init_last z, hwt_snoc, hEq, sub_add_cancel])⟩
      left_inv := fun u ↦ by
        ext z
        change u.1 (Fin.snoc (fun j : Fin n ↦ z j.castSucc) (z (Fin.last n))) = u.1 z
        rw [fin_snoc_init_last]
      right_inv := fun f ↦ by
        ext b x
        change (f (Fin.snoc (α := fun _ ↦ Fin r → Bool) x b (Fin.last n))).1
          (fun j ↦ Fin.snoc (α := fun _ ↦ Fin r → Bool) x b j.castSucc) = (f b).1 x
        rw [Fin.snoc_last, snoc_castSucc_eq]
      map_add' := fun u v ↦ rfl
      map_smul' := fun c u ↦ rfl }
  rw [LinearEquiv.finrank_eq e, Module.finrank_pi_fintype, Nat.cast_sum]
  rw [soOddSpinorChar_def, Finset.mul_sum, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  refine (Fintype.sum_equiv (spinorNotEquiv r) _ _ fun b ↦ ?_)
  have hwt_not : (fun a ↦ if spinorNotEquiv r b a then (-1 : ℤ) else 1) = spinorWt r b := by
    ext a
    simp only [spinorNotEquiv_apply, spinorWt_apply]
    rcases Bool.eq_false_or_eq_true (b a) with h | h <;> simp [h]
  rw [hwt_not]
  have hmul_single :
      (soOddSubmodChar M_n V * AddMonoidAlgebra.single (spinorWt r b) (1 : ℤ)).coeff w =
      (soOddSubmodChar M_n V).coeff (w - spinorWt r b) := by
    have hchar : soOddSubmodChar M_n V =
        ∑ μ ∈ Finset.univ.image M_n.wt, AddMonoidAlgebra.single μ
          (Module.finrank K (soOddWeightSubspace M_n V μ) : ℤ) := by
      ext μ
      rw [coeff_soOddSubmodChar, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
      simp only [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
      by_cases hμ : μ ∈ Finset.univ.image M_n.wt
      · rw [Finset.sum_eq_single μ]
        · simp
        · intro u _ hu; simp [hu]
        · intro h; exact (h hμ).elim
      · rw [Finset.sum_eq_zero]
        · symm
          have hbot : soOddWeightSubspace M_n V μ = ⊥ := by
            rw [Submodule.eq_bot_iff]
            intro v hv
            ext x
            apply hv.2 x
            intro hwx
            exact hμ (Finset.mem_image.mpr ⟨x, Finset.mem_univ x, hwx⟩)
          rw [hbot, finrank_bot, Nat.cast_zero]
        · intro u hu
          have hne : u ≠ μ := fun h ↦ hμ (h ▸ hu)
          simp [hne]
    rw [hchar, Finset.sum_mul]
    simp_rw [AddMonoidAlgebra.single_mul_single, mul_one]
    rw [AddMonoidAlgebra.coeff_sum, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply,
      Finsupp.finsetSum_apply]
    refine Finset.sum_congr rfl fun μ _ ↦ ?_
    simp only [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    by_cases h : μ + spinorWt r b = w
    · have h' : μ = w - spinorWt r b := eq_sub_of_add_eq h
      simp [h']
    · have h' : μ ≠ w - spinorWt r b := fun heq ↦ h (by rw [heq, sub_add_cancel])
      simp [h, h']
  rw [hmul_single, coeff_soOddSubmodChar]

/-- **Generic Multiplicity-Free Spinor Pieri Decomposition**: for $r \ge 1$ and any generic
irreducible $V \subseteq S^{\otimes n}_X$ of highest weight $w$, `tensorSpinorSubmod V` decomposes
into pairwise orthogonal generic irreducibles $W_b$ indexed by
`{b : Fin r → Bool // IsSoOddDom r (w + spinorWt r b)}` of highest weights $w + \mathrm{wt}(b)$,
with canonical pairwise-orthogonal idempotent projectors summing to the projector onto
`tensorSpinorSubmod V`. -/
theorem generic_spinor_pieri {r n : ℕ} (hr : 1 ≤ r)
    (V : Submodule (RatFunc ℂ) ((Fin n → Fin r → Bool) → RatFunc ℂ))
    (hV : IsSoOddIrredSubmod (SoOddQMod.spinorPow r (RatFunc ℂ) soOddRatFuncXUnit n) V)
    (w : Fin r → ℤ) (v : (Fin n → Fin r → Bool) → RatFunc ℂ)
    (hvV : v ∈ V) (hv0 : v ≠ 0)
    (hv : IsSoOddHW (SoOddQMod.spinorPow r (RatFunc ℂ) soOddRatFuncXUnit n) w v) :
    ∃ (W : {b : Fin r → Bool // IsSoOddDom r (w + spinorWt r b)} →
        Submodule (RatFunc ℂ) ((Fin (n + 1) → Fin r → Bool) → RatFunc ℂ))
      (P : {b : Fin r → Bool // IsSoOddDom r (w + spinorWt r b)} →
        SoOddQHom (SoOddQMod.spinorPow r (RatFunc ℂ) soOddRatFuncXUnit (n + 1))
          (SoOddQMod.spinorPow r (RatFunc ℂ) soOddRatFuncXUnit (n + 1))),
      (∀ b, IsSoOddIrredSubmod (SoOddQMod.spinorPow r (RatFunc ℂ) soOddRatFuncXUnit (n + 1))
        (W b)) ∧
      (∀ b, ∃ u ∈ W b, u ≠ 0 ∧
        IsSoOddHW (SoOddQMod.spinorPow r (RatFunc ℂ) soOddRatFuncXUnit (n + 1))
          (w + spinorWt r b.1) u) ∧
      (⨆ b, W b) = tensorSpinorSubmod V ∧
      (∀ b, (P b).comp (P b) = P b) ∧
      (∀ b u, (P b).toMatrix *ᵥ u ∈ W b) ∧
      (∀ b, ∀ u ∈ W b, (P b).toMatrix *ᵥ u = u) ∧
      (∀ b₁ b₂, b₁ ≠ b₂ → (P b₁).comp (P b₂) = SoOddQHom.zero _ _) ∧
      (∀ u ∈ tensorSpinorSubmod V, (∑ b, (P b).toMatrix) *ᵥ u = u) := by
  let M_n := SoOddQMod.spinorPow r (RatFunc ℂ) soOddRatFuncXUnit n
  let M_s := SoOddQMod.spinorPow r (RatFunc ℂ) soOddRatFuncXUnit (n + 1)
  have ⟨hw_dom, hV_char⟩ := generic_irred_weyl_char hr V hV w v hvV hv0 hv
  obtain ⟨m, U, hU_irr, hU_sup, hU_orth, hU_ind⟩ :=
    generic_exists_irred_decomp r (n + 1) (tensorSpinorSubmod V)
      (tensorSpinorSubmod_isSoOddSubmod hV.1)
  have hU_hw_ex : ∀ j : Fin m, ∃ u v_j, v_j ∈ U j ∧ v_j ≠ 0 ∧ IsSoOddHW M_s u v_j := fun j ↦
    exists_soOddHW_of_ne_bot (hU_irr j).1 (hU_irr j).2.1
  let wtU : Fin m → Fin r → ℤ := fun j ↦ (hU_hw_ex j).choose
  have hU_dom_char : ∀ j : Fin m,
      IsSoOddDom r (wtU j) ∧
        soOddSubmodChar M_s (U j) * soOddWeylDen r = soOddWeylNum r (wtU j + soOddTwoRho r) := by
    intro j
    obtain ⟨v_j, hvjU, hvj0, hvj_hw⟩ := (hU_hw_ex j).choose_spec
    exact generic_irred_weyl_char hr (U j) (hU_irr j) (wtU j) v_j hvjU hvj0 hvj_hw
  have hnum_eq : ∑ j : Fin m, soOddWeylNum r (wtU j + soOddTwoRho r) =
      ∑ b ∈ Finset.univ.filter (fun b : Fin r → Bool ↦ IsSoOddDom r (w + spinorWt r b)),
        soOddWeylNum r ((w + spinorWt r b) + soOddTwoRho r) := by
    have hL : ∑ j : Fin m, soOddWeylNum r (wtU j + soOddTwoRho r) =
        soOddSubmodChar M_s (tensorSpinorSubmod V) * soOddWeylDen r := by
      rw [← hU_sup, soOddSubmodChar_iSup_of_indep U (fun j ↦ (hU_irr j).1) hU_ind, Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ ↦ (hU_dom_char j).2.symm
    rw [hL, soOddSubmodChar_tensorSpinorSubmod, mul_comm (soOddSubmodChar M_n V), mul_assoc,
      hV_char, soOddSpinorChar_mul_weylNum hw_dom]
    refine Finset.sum_bij (fun δ _ ↦ spinorNotEquiv r δ) ?_ ?_ ?_ ?_
    · intro δ hδ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hδ ⊢
      have hEq : w + spinorWt r (spinorNotEquiv r δ) = fun a ↦ w a + if δ a then -1 else 1 := by
        ext a
        simp only [Pi.add_apply, spinorWt_apply, spinorNotEquiv_apply]
        rcases Bool.eq_false_or_eq_true (δ a) with h | h <;> simp [h]
      rwa [hEq]
    · intro δ₁ _ δ₂ _ h; exact (spinorNotEquiv r).injective h
    · intro b hb
      refine ⟨spinorNotEquiv r b, ?_, by ext a; simp [spinorNotEquiv_apply]⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
      have hEq : (fun a ↦ w a + if spinorNotEquiv r b a then -1 else 1) = w + spinorWt r b := by
        ext a
        simp only [Pi.add_apply, spinorWt_apply, spinorNotEquiv_apply]
        rcases Bool.eq_false_or_eq_true (b a) with h | h <;> simp [h]
      rwa [hEq]
    · intro δ _
      congr 1; ext a
      simp only [Pi.add_apply, spinorWt_apply, spinorNotEquiv_apply]
      rcases Bool.eq_false_or_eq_true (δ a) with h | h <;> simp [h]
  have hcount : ∀ μ : Fin r → ℤ, IsSoOddDom r μ →
      ((Finset.univ.filter fun j : Fin m ↦ wtU j = μ).card : ℤ) =
        if ∃ b : Fin r → Bool, w + spinorWt r b = μ then 1 else 0 := by
    intro μ hμ
    have hcoeff := congrArg (fun f : AddMonoidAlgebra ℤ (Fin r → ℤ) ↦ f.coeff (μ + soOddTwoRho r))
      hnum_eq
    rw [AddMonoidAlgebra.coeff_sum, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply,
      Finsupp.finsetSum_apply] at hcoeff
    have hL : ∑ j : Fin m, (soOddWeylNum r (wtU j + soOddTwoRho r)).coeff (μ + soOddTwoRho r) =
        ((Finset.univ.filter fun j : Fin m ↦ wtU j = μ).card : ℤ) := by
      have hterm : ∀ j : Fin m,
          (soOddWeylNum r (wtU j + soOddTwoRho r)).coeff (μ + soOddTwoRho r) =
            if wtU j = μ then 1 else 0 := fun j ↦ by
        rw [coeff_soOddWeylNum_dom hμ (hU_dom_char j).1]
        by_cases h : wtU j = μ
        · simp [h]
        · simp [h, Ne.symm h]
      simp_rw [hterm]
      rw [Finset.sum_boole]
    have hR : ∑ b ∈ Finset.univ.filter (fun b : Fin r → Bool ↦ IsSoOddDom r (w + spinorWt r b)),
          (soOddWeylNum r ((w + spinorWt r b) + soOddTwoRho r)).coeff (μ + soOddTwoRho r) =
        if ∃ b : Fin r → Bool, w + spinorWt r b = μ then 1 else 0 := by
      by_cases hex : ∃ b : Fin r → Bool, w + spinorWt r b = μ
      · obtain ⟨b₀, hb₀⟩ := hex
        simp only [show ∃ b, w + spinorWt r b = μ from ⟨b₀, hb₀⟩, ↓reduceIte]
        have hb₀_mem : b₀ ∈ Finset.univ.filter
            (fun b : Fin r → Bool ↦ IsSoOddDom r (w + spinorWt r b)) := by
          simp [hb₀, hμ]
        rw [Finset.sum_eq_single b₀]
        · rw [hb₀, coeff_soOddWeylNum_dom hμ hμ]; simp
        · intro b hb hne
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
          rw [coeff_soOddWeylNum_dom hμ hb]
          have hne' : μ ≠ w + spinorWt r b := fun heq ↦ hne (by
            funext a
            have ha := congrFun (hb₀.trans heq) a
            simp only [Pi.add_apply, spinorWt_apply] at ha
            cases h1 : b₀ a <;> cases h2 : b a <;> simp [h1, h2] at ha ⊢)
          simp [hne']
        · intro h; exact (h hb₀_mem).elim
      · simp only [hex, ↓reduceIte]
        refine Finset.sum_eq_zero fun b hb ↦ ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
        rw [coeff_soOddWeylNum_dom hμ hb]
        have hne : μ ≠ w + spinorWt r b := fun h ↦ hex ⟨b, h.symm⟩
        simp [hne]
    rw [hL, hR] at hcoeff
    exact hcoeff
  have hex_j : ∀ b : {b : Fin r → Bool // IsSoOddDom r (w + spinorWt r b)},
      ∃ j : Fin m, wtU j = w + spinorWt r b.1 := fun b ↦ by
    have hc := hcount (w + spinorWt r b.1) b.2
    simp only [show ∃ b' : Fin r → Bool, w + spinorWt r b' = w + spinorWt r b.1 from ⟨b.1, rfl⟩,
      ↓reduceIte] at hc
    have hcard : (Finset.univ.filter fun j : Fin m ↦ wtU j = w + spinorWt r b.1).card = 1 :=
      Int.ofNat.inj hc
    obtain ⟨j, hj⟩ := Finset.card_pos.mp (by rw [hcard]; exact Nat.zero_lt_one)
    exact ⟨j, (Finset.mem_filter.mp hj).2⟩
  let idx : {b : Fin r → Bool // IsSoOddDom r (w + spinorWt r b)} → Fin m := fun b ↦
    (hex_j b).choose
  have hidx_wt : ∀ b, wtU (idx b) = w + spinorWt r b.1 := fun b ↦ (hex_j b).choose_spec
  have hidx_inj : Function.Injective idx := fun b₁ b₂ hEq ↦ by
    apply Subtype.ext
    have h1 : w + spinorWt r b₁.1 = w + spinorWt r b₂.1 := by
      rw [← hidx_wt b₁, ← hidx_wt b₂, hEq]
    funext a
    have ha := congrFun h1 a
    simp only [Pi.add_apply, spinorWt_apply] at ha
    cases h1' : b₁.1 a <;> cases h2' : b₂.1 a <;> simp [h1', h2'] at ha ⊢
  have hidx_surj : Function.Surjective idx := fun j ↦ by
    have hc := hcount (wtU j) (hU_dom_char j).1
    have hpos : 0 < (Finset.univ.filter fun k : Fin m ↦ wtU k = wtU j).card :=
      Finset.card_pos.mpr ⟨j, by simp⟩
    have hex_b : ∃ b : Fin r → Bool, w + spinorWt r b = wtU j := by
      by_contra hno
      simp only [hno, ↓reduceIte] at hc
      have : (Finset.univ.filter fun k : Fin m ↦ wtU k = wtU j).card = 0 := Int.ofNat.inj hc
      omega
    obtain ⟨b0, hb0⟩ := hex_b
    let b : {b : Fin r → Bool // IsSoOddDom r (w + spinorWt r b)} :=
      ⟨b0, hb0.symm ▸ (hU_dom_char j).1⟩
    refine ⟨b, ?_⟩
    have hcard1 : (Finset.univ.filter fun k : Fin m ↦ wtU k = wtU j).card = 1 := by
      simp only [show ∃ b' : Fin r → Bool, w + spinorWt r b' = wtU j from ⟨b0, hb0⟩,
        ↓reduceIte] at hc
      exact Int.ofNat.inj hc
    have hmem1 : idx b ∈ Finset.univ.filter (fun k : Fin m ↦ wtU k = wtU j) := by
      simp [hidx_wt b, b, hb0]
    have hmem2 : j ∈ Finset.univ.filter (fun k : Fin m ↦ wtU k = wtU j) := by simp
    exact Finset.card_le_one.mp hcard1.le (idx b) hmem1 j hmem2
  let W : {b : Fin r → Bool // IsSoOddDom r (w + spinorWt r b)} →
      Submodule (RatFunc ℂ) ((Fin (n + 1) → Fin r → Bool) → RatFunc ℂ) := fun b ↦ U (idx b)
  have hP_ex := fun b ↦ generic_exists_orthProj r (n + 1) (W b) (hU_irr (idx b)).1
  let P := fun b ↦ (hP_ex b).choose
  have hP_spec : ∀ b, (P b).comp (P b) = P b ∧ (∀ u, (P b).toMatrix *ᵥ u ∈ W b) ∧
      (∀ u ∈ W b, (P b).toMatrix *ᵥ u = u) ∧
      (∀ u ∈ soOddOrthComp soOddRatFuncConj
        (fun x ↦ ((soOddRatFuncXUnit ^ spinorPowMetricExp r (n + 1) x : (RatFunc ℂ)ˣ) : RatFunc ℂ))
        (W b), (P b).toMatrix *ᵥ u = 0) := fun b ↦ (hP_ex b).choose_spec
  have hsup_W : (⨆ b, W b) = tensorSpinorSubmod V := by
    rw [← hU_sup]
    apply le_antisymm
    · exact iSup_le fun b ↦ le_iSup U (idx b)
    · refine iSup_le fun j ↦ ?_
      obtain ⟨b, rfl⟩ := hidx_surj j
      exact le_iSup W b
  refine ⟨W, P, fun b ↦ hU_irr (idx b), fun b ↦ ?_, hsup_W,
    fun b ↦ (hP_spec b).1, fun b ↦ (hP_spec b).2.1, fun b ↦ (hP_spec b).2.2.1,
    fun b₁ b₂ hne ↦ ?_, fun u hu ↦ ?_⟩
  · obtain ⟨u, huU, hu0, hu_hw⟩ := (hU_hw_ex (idx b)).choose_spec
    change IsSoOddHW M_s (wtU (idx b)) u at hu_hw
    rw [hidx_wt b] at hu_hw
    exact ⟨u, huU, hu0, hu_hw⟩
  · ext y x
    have h1 : (P b₁).toMatrix *ᵥ ((P b₂).toMatrix *ᵥ Pi.single x (1 : RatFunc ℂ)) = 0 := by
      refine (hP_spec b₁).2.2.2 _ fun z hz ↦ ?_
      exact hU_orth (idx b₁) (idx b₂) (fun h ↦ hne (hidx_inj h)) z hz _ ((hP_spec b₂).2.1 _)
    rw [Matrix.mulVec_mulVec] at h1
    simpa [SoOddQHom.comp_toMatrix, SoOddQHom.zero_toMatrix, Matrix.mulVec_single] using
      congrFun h1 y
  · rw [← hsup_W] at hu
    refine Submodule.iSup_induction (motive := fun z ↦ (∑ b, (P b).toMatrix) *ᵥ z = z) _ hu
      (fun b₀ z hz ↦ ?_) (by simp)
      (fun z₁ z₂ h₁ h₂ ↦ by rw [Matrix.mulVec_add, h₁, h₂])
    have hsum_mv : (∑ b, (P b).toMatrix) *ᵥ z = ∑ b, (P b).toMatrix *ᵥ z := by
      ext y
      simp only [Matrix.mulVec, dotProduct, Finset.sum_apply, Matrix.sum_apply, Finset.sum_mul]
      exact Finset.sum_comm
    rw [hsum_mv, Finset.sum_eq_single b₀]
    · exact (hP_spec b₀).2.2.1 z hz
    · intro b _ hb
      exact (hP_spec b).2.2.2 z fun v' hv' ↦
        hU_orth (idx b) (idx b₀) (fun h ↦ hb (hidx_inj h)) v' hv' z hz
    · intro h; exact (h (Finset.mem_univ _)).elim

/-- Alcove-internal predecessor step: for any dominant weight $w$ with $w_0 > 0$, subtracting
`spinorWt r (fun a ↦ decide (0 < w a))` stays dominant, decreases $w_0$ by $1$, and preserves
`IsSoOddAlcove r k`. -/
lemma isSoOddAlcove_pred {r : ℕ} (hr : 1 ≤ r) {w : Fin r → ℤ} (hw : IsSoOddDom r w)
    (hw0 : 0 < w ⟨0, hr⟩) :
    let b : Fin r → Bool := fun a ↦ decide (0 < w a)
    let w' : Fin r → ℤ := w - spinorWt r b
    IsSoOddDom r w' ∧ w' + spinorWt r b = w ∧ w' ⟨0, hr⟩ = w ⟨0, hr⟩ - 1 ∧
      ∀ k : ℕ, IsSoOddAlcove r k w → IsSoOddAlcove r k w' := by
  intro b w'
  have hval : ∀ a : Fin r, w' a = if 0 < w a then w a - 1 else 1 := fun a ↦ by
    have hge := hw.2.1 a
    simp only [w', b, Pi.sub_apply, spinorWt_apply]
    by_cases h : 0 < w a
    · simp [h]
    · simp [h]; omega
  have hdom : IsSoOddDom r w' := by
    refine ⟨fun a c ↦ ?_, fun a ↦ ?_, fun a c hac ↦ ?_⟩
    · have hp := hw.1 a c; have ha := hw.2.1 a; have hc := hw.2.1 c
      rw [hval a, hval c]
      split_ifs <;> omega
    · rw [hval a]; split_ifs <;> omega
    · have hle := hw.2.2 a c hac; have hp := hw.1 a c; have ha := hw.2.1 a; have hc := hw.2.1 c
      rw [hval a, hval c]
      split_ifs <;> omega
  refine ⟨hdom, sub_add_cancel w (spinorWt r b), by simp [hval ⟨0, hr⟩, hw0], fun k halk ↦ ?_⟩
  refine ⟨hdom.1, fun a ↦ ⟨hdom.2.1 a, ?_⟩, hdom.2.2, fun hr2 ↦ ?_⟩
  · have hle0 := hdom.2.2 ⟨0, hr⟩ a (Nat.zero_le a.1)
    have h0k := (halk.2.1 ⟨0, hr⟩).2
    have h0eq : w' ⟨0, hr⟩ = w ⟨0, hr⟩ - 1 := by simp [hval ⟨0, hr⟩, hw0]
    omega
  · have h01 := halk.2.2.2 hr2
    have h0eq : w' ⟨0, hr⟩ = w ⟨0, hr⟩ - 1 := by simp [hval ⟨0, hr⟩, hw0]
    have h1 := hval ⟨1, hr2⟩
    have h1ge := hw.2.1 ⟨1, hr2⟩
    rw [h0eq, h1]
    split_ifs <;> omega

/-- Existence of a generic irreducible submodule of $S^{\otimes (w_0)}$ with highest weight $w$ for
every dominant weight $w$. -/
theorem generic_exists_irred_of_dom {r : ℕ} (hr : 1 ≤ r) (w : Fin r → ℤ) (hw : IsSoOddDom r w) :
    ∃ (V : Submodule (RatFunc ℂ) ((Fin (w ⟨0, hr⟩).toNat → Fin r → Bool) → RatFunc ℂ)),
      IsSoOddIrredSubmod
        (SoOddQMod.spinorPow r (RatFunc ℂ) soOddRatFuncXUnit (w ⟨0, hr⟩).toNat) V ∧
      ∃ v ∈ V, v ≠ 0 ∧
        IsSoOddHW (SoOddQMod.spinorPow r (RatFunc ℂ) soOddRatFuncXUnit (w ⟨0, hr⟩).toNat) w v := by
  suffices h : ∀ n : ℕ, ∀ w : Fin r → ℤ, IsSoOddDom r w → w ⟨0, hr⟩ = n →
      ∃ (V : Submodule (RatFunc ℂ) ((Fin n → Fin r → Bool) → RatFunc ℂ)),
        IsSoOddIrredSubmod (SoOddQMod.spinorPow r (RatFunc ℂ) soOddRatFuncXUnit n) V ∧
        ∃ v ∈ V, v ≠ 0 ∧
          IsSoOddHW (SoOddQMod.spinorPow r (RatFunc ℂ) soOddRatFuncXUnit n) w v by
    have hn : w ⟨0, hr⟩ = ((w ⟨0, hr⟩).toNat : ℤ) := (Int.toNat_of_nonneg (hw.2.1 ⟨0, hr⟩)).symm
    exact h (w ⟨0, hr⟩).toNat w hw hn
  intro n
  induction n with
  | zero =>
    intro w hw hw0
    have hw_zero : w = 0 := by
      ext a
      have hle := hw.2.2 ⟨0, hr⟩ a (Nat.zero_le a.1)
      have hge := hw.2.1 a
      simp only [Pi.zero_apply]; omega
    subst hw_zero
    refine ⟨⊤, ?_, fun _ ↦ 1, Submodule.mem_top, fun h0 ↦ one_ne_zero (congrFun h0 Fin.elim0),
      fun x _ ↦ by simp [SoOddQMod.spinorPow_wt],
      fun i ↦ by ext y; simp [SoOddQMod.spinorPow_zero_eOp]⟩
    refine ⟨⟨fun _ _ _ ↦ trivial, fun _ _ _ ↦ trivial, fun _ _ _ ↦ trivial⟩, ?_, fun U _ _ ↦ ?_⟩
    · intro hbot
      have h1 : (fun _ : Fin 0 → Fin r → Bool ↦ (1 : RatFunc ℂ)) ∈
          (⊥ : Submodule (RatFunc ℂ) ((Fin 0 → Fin r → Bool) → RatFunc ℂ)) := by
        rw [← hbot]; trivial
      exact one_ne_zero (congrFun ((Submodule.mem_bot (RatFunc ℂ)).mp h1) Fin.elim0)
    · by_cases hU : U = ⊥
      · exact Or.inl hU
      · right
        obtain ⟨u, huU, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hU
        have hc : u Fin.elim0 ≠ 0 := fun h ↦
          hu0 (by ext x; rw [Subsingleton.elim x Fin.elim0, h]; rfl)
        rw [eq_top_iff]
        intro z _
        have hEq : z = (z Fin.elim0 / u Fin.elim0) • u := by
          ext x
          rw [Subsingleton.elim x Fin.elim0, Pi.smul_apply, smul_eq_mul, div_mul_cancel₀ _ hc]
        rw [hEq]
        exact U.smul_mem _ huU
  | succ n ih =>
    intro w hw hw0
    have hpred := isSoOddAlcove_pred hr hw (by omega)
    let b : Fin r → Bool := fun a ↦ decide (0 < w a)
    let w' : Fin r → ℤ := w - spinorWt r b
    have hw'0 : w' ⟨0, hr⟩ = n := by
      have h1 : w' ⟨0, hr⟩ = w ⟨0, hr⟩ - 1 := hpred.2.2.1
      omega
    obtain ⟨V', hV'_irr, v', hv'V, hv'0, hv'_hw⟩ := ih w' hpred.1 hw'0
    obtain ⟨W, _, hW_irr, hW_hw, _, _, _, _, _, _⟩ :=
      generic_spinor_pieri hr V' hV'_irr w' v' hv'V hv'0 hv'_hw
    let bsub : {c : Fin r → Bool // IsSoOddDom r (w' + spinorWt r c)} :=
      ⟨b, by rw [hpred.2.1]; exact hw⟩
    refine ⟨W bsub, hW_irr bsub, ?_⟩
    obtain ⟨u, huW, hu0, hu_hw⟩ := hW_hw bsub
    rw [show w' + spinorWt r bsub.1 = w from hpred.2.1] at hu_hw
    exact ⟨u, huW, hu0, hu_hw⟩

/-- Character evaluation homomorphism `AddMonoidAlgebra ℤ (Fin r → ℤ) →+* R` sending
$e^\nu \mapsto (s^2)^{\langle \mu, \nu \rangle}$. -/
noncomputable def soOddCharEvalUnit {r : ℕ} {R : Type*} [CommRing R] (s : Rˣ) (μ : Fin r → ℤ) :
    AddMonoidAlgebra ℤ (Fin r → ℤ) →+* R :=
  (AddMonoidAlgebra.lift ℤ R (Fin r → ℤ)
    { toFun := fun (ν : Multiplicative (Fin r → ℤ)) ↦
        (((s ^ 2) ^ soOddWeightDot r μ (Multiplicative.toAdd ν) : Rˣ) : R)
      map_one' := by simp
      map_mul' := fun ν₁ ν₂ ↦ by
        simp only [toAdd_mul, soOddWeightDot_add_right, zpow_add, Units.val_mul] }).toRingHom

@[simp]
lemma soOddCharEvalUnit_single {r : ℕ} {R : Type*} [CommRing R] (s : Rˣ) (μ ν : Fin r → ℤ)
    (c : ℤ) :
    soOddCharEvalUnit s μ (AddMonoidAlgebra.single ν c) =
      (c : R) * (((s ^ 2) ^ soOddWeightDot r μ ν : Rˣ) : R) := by
  simp [soOddCharEvalUnit, zsmul_eq_mul]

/-- The trace of an idempotent matrix over a field equals the dimension of its range. -/
private lemma trace_idempotent_eq_finrank {K : Type*} [Field K] {κ : Type*} [Fintype κ]
    [DecidableEq κ] (A : Matrix κ κ K) (hA : A * A = A) :
    Matrix.trace A = (Module.finrank K (LinearMap.range A.toLin') : K) := by
  let f : (κ → K) →ₗ[K] (κ → K) := A.toLin'
  have hf2 : ∀ v, f (f v) = f v := fun v ↦ by
    change A *ᵥ (A *ᵥ v) = A *ᵥ v
    rw [Matrix.mulVec_mulVec, hA]
  let W := LinearMap.range f
  let U := LinearMap.ker f
  have hsup : W ⊔ U = ⊤ := by
    rw [eq_top_iff]
    intro v _
    refine Submodule.mem_sup.mpr ⟨f v, ⟨v, rfl⟩, v - f v, ?_, by abel⟩
    rw [LinearMap.mem_ker, map_sub, hf2, sub_self]
  have hdisj : Disjoint W U := by
    rw [Submodule.disjoint_def]
    rintro _ ⟨v, rfl⟩ hv
    rw [LinearMap.mem_ker] at hv
    rw [← hf2 v, hv]
  let e : (W × U) ≃ₗ[K] (κ → K) :=
    LinearEquiv.ofBijective
      { toFun := fun p ↦ p.1.1 + p.2.1
        map_add' := fun p q ↦ by simp; abel
        map_smul' := fun c p ↦ by simp [smul_add] }
      ⟨fun ⟨w₁, u₁⟩ ⟨w₂, u₂⟩ hEq ↦ by
          have hdiff : w₁.1 - w₂.1 = u₂.1 - u₁.1 := by
            have := congrArg (fun z ↦ z - w₂.1 - u₁.1) hEq
            simpa [sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using this
          have h0 : w₁.1 - w₂.1 = 0 :=
            Submodule.disjoint_def.mp hdisj _ (W.sub_mem w₁.2 w₂.2)
              (hdiff ▸ U.sub_mem u₂.2 u₁.2)
          have hw : w₁ = w₂ := Subtype.ext (sub_eq_zero.mp h0)
          have hu : u₁ = u₂ := Subtype.ext (sub_eq_zero.mp (by rw [← hdiff, h0])).symm
          exact Prod.ext hw hu,
        fun v ↦ by
          have hv : v ∈ W ⊔ U := by rw [hsup]; trivial
          obtain ⟨w, hw, u, hu, hEq⟩ := Submodule.mem_sup.mp hv
          exact ⟨(⟨w, hw⟩, ⟨u, hu⟩), hEq⟩⟩
  let bW := Module.finBasis K W
  let bU := Module.finBasis K U
  let b : Module.Basis (Fin (Module.finrank K W) ⊕ Fin (Module.finrank K U)) K (κ → K) :=
    (bW.prod bU).map e
  rw [← Matrix.trace_toLin'_eq A, LinearMap.trace_eq_matrix_trace K b f, Matrix.trace,
    Fintype.sum_sum_type]
  have h1 : ∀ i : Fin (Module.finrank K W),
      LinearMap.toMatrix b b f (Sum.inl i) (Sum.inl i) = 1 := fun i ↦ by
    rw [LinearMap.toMatrix_apply]
    have hfb : f (b (Sum.inl i)) = b (Sum.inl i) := by
      have hbi : b (Sum.inl i) = (bW i).1 := by
        simp only [b, Module.Basis.map_apply, Module.Basis.prod_apply]
        change (bW i).1 + (0 : U).1 = (bW i).1
        simp
      rw [hbi]
      obtain ⟨v, hv⟩ := (bW i).2
      rw [← hv, hf2]
    rw [hfb, b.repr_self, Finsupp.single_eq_same]
  have h2 : ∀ j : Fin (Module.finrank K U),
      LinearMap.toMatrix b b f (Sum.inr j) (Sum.inr j) = 0 := fun j ↦ by
    rw [LinearMap.toMatrix_apply]
    have hfb : f (b (Sum.inr j)) = 0 := by
      have hbj : b (Sum.inr j) = (bU j).1 := by
        simp only [b, Module.Basis.map_apply, Module.Basis.prod_apply]
        change (0 : W).1 + (bU j).1 = (bU j).1
        simp
      rw [hbj]
      exact (bU j).2
    rw [hfb, map_zero, Finsupp.zero_apply]
  simp only [Matrix.diag, h1, h2, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one, mul_zero, add_zero]
  rfl

/-- Weighted diagonal trace of an idempotent `SoOddQHom` projector onto a submodule `U` equals
`soOddCharEvalUnit` applied to `soOddSubmodChar M U`. -/
theorem soOddProj_weighted_trace {r b : ℕ} {K : Type*} [Field K] {s : Kˣ}
    {U : Submodule K ((Fin b → Fin r → Bool) → K)}
    (p : SoOddQHom (SoOddQMod.spinorPow r K s b) (SoOddQMod.spinorPow r K s b))
    (hp2 : p.comp p = p) (hp_mem : ∀ v, p.toMatrix *ᵥ v ∈ U) (hp_id : ∀ v ∈ U, p.toMatrix *ᵥ v = v)
    (μ : Fin r → ℤ) :
    ∑ u : Fin b → Fin r → Bool,
      (((s ^ 2) ^ soOddWeightDot r μ ((SoOddQMod.spinorPow r K s b).wt u) : Kˣ) : K) *
        p.toMatrix u u =
      soOddCharEvalUnit s μ (soOddSubmodChar (SoOddQMod.spinorPow r K s b) U) := by
  classical
  let M_b := SoOddQMod.spinorPow r K s b
  have hchar : soOddSubmodChar M_b U =
      ∑ ν ∈ Finset.univ.image M_b.wt,
        AddMonoidAlgebra.single ν (Module.finrank K (soOddWeightSubspace M_b U ν) : ℤ) := by
    ext ν
    rw [coeff_soOddSubmodChar, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
    simp only [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    by_cases hν : ν ∈ Finset.univ.image M_b.wt
    · rw [Finset.sum_eq_single ν]
      · simp
      · intro w _ hw; simp [hw]
      · intro h; exact (h hν).elim
    · rw [Finset.sum_eq_zero]
      · symm
        have hbot : soOddWeightSubspace M_b U ν = ⊥ := by
          rw [Submodule.eq_bot_iff]
          intro v hv
          ext x
          apply hv.2 x
          intro hwx
          exact hν (Finset.mem_image.mpr ⟨x, Finset.mem_univ x, hwx⟩)
        rw [hbot, finrank_bot, Nat.cast_zero]
      · intro w hw
        have hne : w ≠ ν := fun h ↦ hν (h ▸ hw)
        simp [hne]
  rw [hchar, map_sum]
  simp_rw [soOddCharEvalUnit_single]
  have hpart : ∑ u : Fin b → Fin r → Bool,
      (((s ^ 2) ^ soOddWeightDot r μ (M_b.wt u) : Kˣ) : K) * p.toMatrix u u =
      ∑ ν ∈ Finset.univ.image M_b.wt,
        (((s ^ 2) ^ soOddWeightDot r μ ν : Kˣ) : K) *
          ∑ u ∈ Finset.univ.filter (fun u ↦ M_b.wt u = ν), p.toMatrix u u := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := M_b.wt)
      (fun u _ ↦ Finset.mem_image_of_mem M_b.wt (Finset.mem_univ u))]
    refine Finset.sum_congr rfl fun ν _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u hu ↦ ?_
    rw [(Finset.mem_filter.mp hu).2]
  rw [hpart]
  refine Finset.sum_congr rfl fun ν _ ↦ ?_
  rw [mul_comm, Int.cast_natCast]
  congr 1
  let κ := {u : Fin b → Fin r → Bool // M_b.wt u = ν}
  let A : Matrix κ κ K := Matrix.of fun y x ↦ p.toMatrix y.1 x.1
  have hA2 : A * A = A := by
    ext y x
    have hmul := congrArg (fun M : Matrix _ _ K ↦ M y.1 x.1) (congrArg SoOddQHom.toMatrix hp2)
    simp only [SoOddQHom.comp_toMatrix, Matrix.mul_apply] at hmul
    simp only [Matrix.mul_apply, A, Matrix.of_apply]
    rw [← hmul]
    calc ∑ z : κ, p.toMatrix y.1 z.1 * p.toMatrix z.1 x.1
        = ∑ z ∈ Finset.univ.filter (fun z ↦ M_b.wt z = ν), p.toMatrix y.1 z * p.toMatrix z x.1 :=
          (Finset.sum_subtype (Finset.univ.filter fun z ↦ M_b.wt z = ν)
            (fun z ↦ by simp) (fun z ↦ p.toMatrix y.1 z * p.toMatrix z x.1)).symm
      _ = ∑ z, p.toMatrix y.1 z * p.toMatrix z x.1 := by
          refine Finset.sum_subset (Finset.filter_subset _ _) fun z _ hz ↦ ?_
          have hne : M_b.wt z ≠ M_b.wt x.1 := by
            rw [x.2]; simpa using hz
          have hp0 : p.toMatrix z x.1 = 0 := by_contra fun h ↦ hne (p.wt_eq z x.1 h)
          simp [hp0]
  have htr : ∑ u ∈ Finset.univ.filter (fun u ↦ M_b.wt u = ν), p.toMatrix u u = Matrix.trace A := by
    change _ = ∑ u : κ, p.toMatrix u.1 u.1
    exact Finset.sum_subtype (Finset.univ.filter fun u ↦ M_b.wt u = ν)
      (fun u ↦ by simp) (fun u ↦ p.toMatrix u u)
  rw [htr, trace_idempotent_eq_finrank A hA2]
  congr 1
  let emb : (κ → K) →ₗ[K] ((Fin b → Fin r → Bool) → K) :=
    { toFun := fun v u ↦ if h : M_b.wt u = ν then v ⟨u, h⟩ else 0
      map_add' := fun v₁ v₂ ↦ by ext u; by_cases h : M_b.wt u = ν <;> simp [h]
      map_smul' := fun c v ↦ by ext u; by_cases h : M_b.wt u = ν <;> simp [h] }
  have hemb_inj : Function.Injective emb := fun v₁ v₂ h ↦ by
    ext ⟨u, hu⟩
    have := congrFun h u
    simpa [emb, hu] using this
  have hrange : (LinearMap.range A.toLin').map emb = soOddWeightSubspace M_b U ν := by
    have hEq : ∀ v : κ → K, emb (A *ᵥ v) = p.toMatrix *ᵥ emb v := fun v ↦ by
      ext u
      by_cases hu : M_b.wt u = ν
      · simp only [emb, LinearMap.coe_mk, AddHom.coe_mk, hu, ↓reduceDIte, Matrix.mulVec,
          dotProduct, A, Matrix.of_apply]
        calc ∑ x : κ, p.toMatrix u x.1 * v x
            = ∑ x : κ, p.toMatrix u x.1 * (if h : M_b.wt x.1 = ν then v ⟨x.1, h⟩ else 0) :=
              Finset.sum_congr rfl fun x _ ↦ by simp [x.2]
          _ = ∑ x ∈ Finset.univ.filter (fun x ↦ M_b.wt x = ν),
                p.toMatrix u x * (if h : M_b.wt x = ν then v ⟨x, h⟩ else 0) :=
              (Finset.sum_subtype (Finset.univ.filter fun x ↦ M_b.wt x = ν)
                (fun x ↦ by simp)
                (fun x ↦ p.toMatrix u x * (if h : M_b.wt x = ν then v ⟨x, h⟩ else 0))).symm
          _ = ∑ x, p.toMatrix u x * (if h : M_b.wt x = ν then v ⟨x, h⟩ else 0) := by
              refine Finset.sum_subset (Finset.filter_subset _ _) fun x _ hx ↦ ?_
              have hne : M_b.wt x ≠ ν := by simpa using hx
              simp [hne]
      · simp only [emb, LinearMap.coe_mk, AddHom.coe_mk, hu, ↓reduceDIte, Matrix.mulVec,
          dotProduct]
        symm
        refine Finset.sum_eq_zero fun x _ ↦ ?_
        by_cases hx : M_b.wt x = ν
        · have hp0 : p.toMatrix u x = 0 := by_contra fun h ↦ hu (hx ▸ p.wt_eq u x h)
          simp [hp0]
        · simp [hx]
    ext z
    constructor
    · rintro ⟨_, ⟨v, rfl⟩, rfl⟩
      change emb (A *ᵥ v) ∈ _
      rw [hEq v]
      refine ⟨hp_mem _, fun u hu ↦ ?_⟩
      rw [← hEq v]; simp [emb, hu]
    · rintro ⟨hzU, hzWt⟩
      let v : κ → K := fun x ↦ z x.1
      have hv_emb : emb v = z := by
        ext u; by_cases hu : M_b.wt u = ν
        · simp [emb, v, hu]
        · simp [emb, hu, hzWt u hu]
      refine ⟨A *ᵥ v, ⟨v, rfl⟩, ?_⟩
      rw [hEq v, hv_emb, hp_id z hzU]
  rw [← hrange]
  exact LinearEquiv.finrank_eq
    (LinearEquiv.ofBijective
      ((emb.domRestrict (LinearMap.range A.toLin')).codRestrict
        ((LinearMap.range A.toLin').map emb) fun x ↦ ⟨x.1, x.2, rfl⟩)
      ⟨fun x y h ↦ Subtype.ext (hemb_inj (congrArg Subtype.val h)),
        fun ⟨_, ⟨x, hx, rfl⟩⟩ ↦ ⟨⟨x, hx⟩, rfl⟩⟩)

/-- Generic ribbon twist on a projector onto an irreducible submodule of highest weight `w`. -/
theorem generic_irred_twist_proj {r a : ℕ}
    {V : Submodule (RatFunc ℂ) ((Fin a → Fin r → Bool) → RatFunc ℂ)}
    (hV : IsSoOddIrredSubmod (SoOddQMod.spinorPow r (RatFunc ℂ) soOddRatFuncXUnit a) V)
    {w : Fin r → ℤ} {v : (Fin a → Fin r → Bool) → RatFunc ℂ}
    (hvV : v ∈ V) (hv0 : v ≠ 0)
    (hv : IsSoOddHW (SoOddQMod.spinorPow r (RatFunc ℂ) soOddRatFuncXUnit a) w v)
    (pV : SoOddQHom (SoOddQMod.spinorPow r (RatFunc ℂ) soOddRatFuncXUnit a)
      (SoOddQMod.spinorPow r (RatFunc ℂ) soOddRatFuncXUnit a))
    (hpV_mem : ∀ z, pV.toMatrix *ᵥ z ∈ V) :
    (spinorPowTwist r (RatFunc ℂ) soOddRatFuncXUnit a).comp pV =
      SoOddQHom.smul ((soOddRatFuncXUnit ^ soOddCasimir r w : (RatFunc ℂ)ˣ) : RatFunc ℂ) pV := by
  have hsc := irred_hom_scalar_of_apply_hw hV hvV hv0 hv
    (spinorPowTwist r (RatFunc ℂ) soOddRatFuncXUnit a) _
    (by ext y; exact spinorPowTwist_apply_hw hv y)
  ext y x
  have h1 := congrFun (hsc _ (hpV_mem (Pi.single x 1))) y
  rw [Matrix.mulVec_mulVec] at h1
  simpa [SoOddQHom.comp_toMatrix, SoOddQHom.smul_toMatrix, Matrix.mulVec_single] using h1

/-- Generic open Hopf operator `spinorPowOpenHopf pU a` acting on a projector `pV` onto an
irreducible submodule `V` of highest weight `w`. -/
theorem generic_irred_openHopf_proj {r a b : ℕ}
    {V : Submodule (RatFunc ℂ) ((Fin a → Fin r → Bool) → RatFunc ℂ)}
    (hV : IsSoOddIrredSubmod (SoOddQMod.spinorPow r (RatFunc ℂ) soOddRatFuncXUnit a) V)
    {w : Fin r → ℤ} {v : (Fin a → Fin r → Bool) → RatFunc ℂ}
    (hvV : v ∈ V) (hv0 : v ≠ 0)
    (hv : IsSoOddHW (SoOddQMod.spinorPow r (RatFunc ℂ) soOddRatFuncXUnit a) w v)
    (pV : SoOddQHom (SoOddQMod.spinorPow r (RatFunc ℂ) soOddRatFuncXUnit a)
      (SoOddQMod.spinorPow r (RatFunc ℂ) soOddRatFuncXUnit a))
    (hpV_mem : ∀ z, pV.toMatrix *ᵥ z ∈ V)
    {U : Submodule (RatFunc ℂ) ((Fin b → Fin r → Bool) → RatFunc ℂ)}
    (pU : SoOddQHom (SoOddQMod.spinorPow r (RatFunc ℂ) soOddRatFuncXUnit b)
      (SoOddQMod.spinorPow r (RatFunc ℂ) soOddRatFuncXUnit b))
    (hpU2 : pU.comp pU = pU) (hpU_mem : ∀ z, pU.toMatrix *ᵥ z ∈ U)
    (hpU_id : ∀ z ∈ U, pU.toMatrix *ᵥ z = z) :
    (spinorPowOpenHopf pU a).comp pV =
      SoOddQHom.smul
        (soOddCharEvalUnit soOddRatFuncXUnit (w + soOddTwoRho r)
          (soOddSubmodChar (SoOddQMod.spinorPow r (RatFunc ℂ) soOddRatFuncXUnit b) U)) pV := by
  have htr := soOddProj_weighted_trace pU hpU2 hpU_mem hpU_id (w + soOddTwoRho r)
  have hsc := irred_hom_scalar_of_apply_hw hV hvV hv0 hv (spinorPowOpenHopf pU a)
    (soOddCharEvalUnit soOddRatFuncXUnit (w + soOddTwoRho r)
      (soOddSubmodChar (SoOddQMod.spinorPow r (RatFunc ℂ) soOddRatFuncXUnit b) U))
    (by
      ext y
      rw [← htr]
      exact spinorPowOpenHopf_apply_hw pU hv y)
  ext y x
  have h1 := congrFun (hsc _ (hpV_mem (Pi.single x 1))) y
  rw [Matrix.mulVec_mulVec] at h1
  simpa [SoOddQHom.comp_toMatrix, SoOddQHom.smul_toMatrix, Matrix.mulVec_single] using h1

/-- Generic pivotal trace of an idempotent projector onto a submodule `V`. -/
theorem generic_pivotalTrace_proj {r a : ℕ}
    {V : Submodule (RatFunc ℂ) ((Fin a → Fin r → Bool) → RatFunc ℂ)}
    (pV : SoOddQHom (SoOddQMod.spinorPow r (RatFunc ℂ) soOddRatFuncXUnit a)
      (SoOddQMod.spinorPow r (RatFunc ℂ) soOddRatFuncXUnit a))
    (hpV2 : pV.comp pV = pV) (hpV_mem : ∀ z, pV.toMatrix *ᵥ z ∈ V)
    (hpV_id : ∀ z ∈ V, pV.toMatrix *ᵥ z = z) :
    Matrix.trace ((SoOddQMod.spinorPow r (RatFunc ℂ) soOddRatFuncXUnit a).kTwoRhoOp * pV.toMatrix) =
      soOddCharEvalUnit soOddRatFuncXUnit (soOddTwoRho r)
        (soOddSubmodChar (SoOddQMod.spinorPow r (RatFunc ℂ) soOddRatFuncXUnit a) V) := by
  rw [← soOddProj_weighted_trace pV hpV2 hpV_mem hpV_id (soOddTwoRho r)]
  simp only [Matrix.trace, Matrix.diag]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [Matrix.mul_apply, Finset.sum_eq_single u]
  · simp [SoOddQMod.kTwoRhoOp_apply]
  · intro x _ hx; simp [SoOddQMod.kTwoRhoOp_apply, Ne.symm hx]
  · intro h; exact (h (Finset.mem_univ _)).elim

/-- Generic Hopf link trace between two projectors `pV` (irreducible of highest weight `w`) and
`pU` (any submodule `U`). -/
theorem generic_irred_hopfLink {r a b : ℕ}
    {V : Submodule (RatFunc ℂ) ((Fin a → Fin r → Bool) → RatFunc ℂ)}
    (hV : IsSoOddIrredSubmod (SoOddQMod.spinorPow r (RatFunc ℂ) soOddRatFuncXUnit a) V)
    {w : Fin r → ℤ} {v : (Fin a → Fin r → Bool) → RatFunc ℂ}
    (hvV : v ∈ V) (hv0 : v ≠ 0)
    (hv : IsSoOddHW (SoOddQMod.spinorPow r (RatFunc ℂ) soOddRatFuncXUnit a) w v)
    (pV : SoOddQHom (SoOddQMod.spinorPow r (RatFunc ℂ) soOddRatFuncXUnit a)
      (SoOddQMod.spinorPow r (RatFunc ℂ) soOddRatFuncXUnit a))
    (hpV2 : pV.comp pV = pV) (hpV_mem : ∀ z, pV.toMatrix *ᵥ z ∈ V)
    (hpV_id : ∀ z ∈ V, pV.toMatrix *ᵥ z = z)
    {U : Submodule (RatFunc ℂ) ((Fin b → Fin r → Bool) → RatFunc ℂ)}
    (pU : SoOddQHom (SoOddQMod.spinorPow r (RatFunc ℂ) soOddRatFuncXUnit b)
      (SoOddQMod.spinorPow r (RatFunc ℂ) soOddRatFuncXUnit b))
    (hpU2 : pU.comp pU = pU) (hpU_mem : ∀ z, pU.toMatrix *ᵥ z ∈ U)
    (hpU_id : ∀ z ∈ U, pU.toMatrix *ᵥ z = z) :
    Matrix.trace
        (((SoOddQMod.spinorPow r (RatFunc ℂ) soOddRatFuncXUnit a).tensor
          (SoOddQMod.spinorPow r (RatFunc ℂ) soOddRatFuncXUnit b)).kTwoRhoOp *
          ((SoOddQHom.tensorHom pV pU).comp
            ((spinorPowBraid r (RatFunc ℂ) soOddRatFuncXUnit b a).comp
              (spinorPowBraid r (RatFunc ℂ) soOddRatFuncXUnit a b))).toMatrix) =
      soOddCharEvalUnit soOddRatFuncXUnit (soOddTwoRho r)
        (soOddSubmodChar (SoOddQMod.spinorPow r (RatFunc ℂ) soOddRatFuncXUnit a) V) *
      soOddCharEvalUnit soOddRatFuncXUnit (w + soOddTwoRho r)
        (soOddSubmodChar (SoOddQMod.spinorPow r (RatFunc ℂ) soOddRatFuncXUnit b) U) := by
  rw [spinorPow_hopfLink_eq_trace_openHopf pV pU]
  have htr_comm : Matrix.trace ((SoOddQMod.spinorPow r (RatFunc ℂ) soOddRatFuncXUnit a).kTwoRhoOp *
      (pV.comp (spinorPowOpenHopf pU a)).toMatrix) =
      Matrix.trace ((SoOddQMod.spinorPow r (RatFunc ℂ) soOddRatFuncXUnit a).kTwoRhoOp *
        ((spinorPowOpenHopf pU a).comp pV).toMatrix) := by
    simp only [SoOddQHom.comp_toMatrix]
    rw [← Matrix.mul_assoc, Matrix.trace_mul_comm]
    congr 1
    rw [← Matrix.mul_assoc, (spinorPowOpenHopf pU a).comm_kTwoRho, Matrix.mul_assoc]
  rw [htr_comm, generic_irred_openHopf_proj hV hvV hv0 hv pV hpV_mem pU hpU2 hpU_mem hpU_id,
    SoOddQHom.smul_toMatrix, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul,
    generic_pivotalTrace_proj pV hpV2 hpV_mem hpV_id, mul_comm]

end GenericPieriAndScalars

end CategoryTheory
