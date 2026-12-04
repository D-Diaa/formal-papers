module

public import PaperLib.Analysis.CStarModelTheory.ContinuousSyntax

import PaperLib.Analysis.CStarModelTheory.ContinuousEmbeddings
import PaperLib.Analysis.CStarModelTheory.ShelahConsistency
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset

/-!
# Continuous Keisler–Shelah Isomorphism Theorem and Semantic Axiomatizability

This module proves the continuous-logic Keisler–Shelah ultrapower isomorphism theorem for unital
$C^*$-algebras from standard Lean axioms together with its characterization of syntactically
axiomatizable classes via semantic closure:

1. **Continuous Keisler–Shelah isomorphism theorem (under standard Lean axioms)**:
   - `CStarAlgebra.exists_cstarUltrapower_starAlgEquiv_of_elementarilyEquivalent`: any two
     elementarily equivalent unital $C^*$-algebras in `Type u` admit unital $*$-isomorphic
     $C^*$-ultrapowers $A^\omega \simeq⋆ₐ[\mathbb{C}] B^\omega$ over some index type
     `I : Type u` and ultrafilter `ω : Ultrafilter I`.
   - `CStarAlgebra.cstarUltrapower_starAlgEquiv_iff_elementarilyEquivalent`: exact biconditional
     between elementary equivalence and existence of unital $*$-isomorphic ultrapowers.
2. **Semantic characterization of axiomatizability (under standard Lean axioms)**:
   - `CStarAlgebra.isAxiomatizableClass_of_isSemanticallyAxiomatizableClass`,
     `CStarAlgebra.isAxiomatizableClass_iff_isSemanticallyAxiomatizableClass`: a class of unital
     $C^*$-algebras in `Type u` is syntactically axiomatizable if and only if it is semantically
     axiomatizable.
3. **Explicit base cases and hypothesis-sharpness witness (under standard Lean axioms)**:
   - `CStarAlgebra.exists_cstarUltrapower_starAlgEquiv_self`,
     `CStarAlgebra.exists_cstarUltrapower_starAlgEquiv_of_starAlgEquiv`: ultrapower isomorphism for
     unital $*$-isomorphic algebras over `PUnit`.
   - `CStarAlgebra.not_exists_cstarUltrapower_starAlgEquiv_complex_cstarMatrix_two`: sharpness
     witness showing that dropping elementary equivalence fails for $\mathbb{C}$ and
     $M_2(\mathbb{C})$.

## Main declarations

- `CStarAlgebra.exists_cstarUltrapower_starAlgEquiv_of_elementarilyEquivalent`
- `CStarAlgebra.cstarUltrapower_starAlgEquiv_iff_elementarilyEquivalent`
- `CStarAlgebra.isAxiomatizableClass_of_isSemanticallyAxiomatizableClass`
- `CStarAlgebra.isAxiomatizableClass_iff_isSemanticallyAxiomatizableClass`
- `CStarAlgebra.exists_cstarUltrapower_starAlgEquiv_self`
- `CStarAlgebra.exists_cstarUltrapower_starAlgEquiv_of_starAlgEquiv`
- `CStarAlgebra.not_exists_cstarUltrapower_starAlgEquiv_complex_cstarMatrix_two`
-/

/-! ### Private Stage 1: Radial Extension of Unit-Ball Term Isometries -/

section UnitBallEquiv

namespace CStarAlgebra

universe u

private abbrev UnitBall (C : Type u) [CStarAlgebra C] : Type u :=
  { a : C // ‖a‖ ≤ 1 }

private lemma norm_one_le_one' (C : Type u) [CStarAlgebra C] : ‖(1 : C)‖ ≤ 1 := by
  obtain (_ | _) := subsingleton_or_nontrivial C
  · simp [Subsingleton.elim (1 : C) 0]
  · exact norm_one.le

private lemma norm_smul_unitBall_le {C : Type u} [CStarAlgebra C] {c : ℂ} (hc : ‖c‖ ≤ 1)
    (x : UnitBall C) : ‖c • x.1‖ ≤ 1 := by
  rw [norm_smul]
  exact (mul_le_of_le_one_right (norm_nonneg c) x.2).trans hc

private lemma norm_avg_unitBall_le {C : Type u} [CStarAlgebra C] (x y : UnitBall C) :
    ‖(2⁻¹ : ℂ) • (x.1 + y.1)‖ ≤ 1 := by
  rw [norm_smul, norm_inv, Complex.norm_ofNat]
  have hxy : ‖x.1 + y.1‖ ≤ 2 := (norm_add_le x.1 y.1).trans (by linarith [x.2, y.2])
  linarith

private lemma norm_mul_unitBall_le {C : Type u} [CStarAlgebra C] (x y : UnitBall C) :
    ‖x.1 * y.1‖ ≤ 1 :=
  (norm_mul_le x.1 y.1).trans ((mul_le_of_le_one_right (norm_nonneg x.1) y.2).trans x.2)

private lemma norm_star_unitBall_le {C : Type u} [CStarAlgebra C] (x : UnitBall C) :
    ‖star x.1‖ ≤ 1 := by
  simpa using x.2

private lemma norm_inv_scale_smul_le {C : Type u} [CStarAlgebra C] (a : C) {s : ℝ}
    (hs1 : 1 ≤ s) (hsa : ‖a‖ ≤ s) : ‖((s : ℂ)⁻¹) • a‖ ≤ 1 := by
  have hs0 : 0 ≤ s := zero_le_one.trans hs1
  rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hs0]
  exact inv_mul_le_one_of_le₀ hsa hs0

section TermPreservingMap

variable {C D : Type u} [CStarAlgebra C] [CStarAlgebra D]
variable (F : UnitBall C → UnitBall D)
variable (hF : ∀ {n : ℕ} (t : CStarTerm n) (ρ : Fin n → UnitBall C),
  ‖t.eval D (fun k ↦ (F (ρ k)).1)‖ = ‖t.eval C (fun k ↦ (ρ k).1)‖)

include hF in
private lemma map_unitBall_zero : (F ⟨0, by simp⟩).1 = 0 := by
  have h := hF (.var (0 : Fin 1)) (fun _ ↦ ⟨0, by simp⟩)
  simpa using h

include hF in
private lemma map_unitBall_one : (F ⟨1, norm_one_le_one' C⟩).1 = 1 := by
  have h := hF (.add (.var (0 : Fin 1)) (.neg .one)) (fun _ ↦ ⟨1, norm_one_le_one' C⟩)
  simp only [CStarTerm.eval_add, CStarTerm.eval_var, CStarTerm.eval_neg, CStarTerm.eval_one,
    add_neg_cancel, norm_zero, norm_eq_zero] at h
  exact eq_of_sub_eq_zero (by rwa [sub_eq_add_neg])

include hF in
private lemma map_unitBall_smul {c : ℂ} (hc : ‖c‖ ≤ 1) (x : UnitBall C) :
    (F ⟨c • x.1, norm_smul_unitBall_le hc x⟩).1 = c • (F x).1 := by
  let ρ : Fin 2 → UnitBall C := ![⟨c • x.1, norm_smul_unitBall_le hc x⟩, x]
  have h := hF (.add (.var 0) (.neg (.smul c (.var 1)))) ρ
  simp only [CStarTerm.eval_add, CStarTerm.eval_var, CStarTerm.eval_neg, CStarTerm.eval_smul,
    Matrix.cons_val_zero, Matrix.cons_val_one, ρ, add_neg_cancel, norm_zero,
    norm_eq_zero] at h
  exact eq_of_sub_eq_zero (by rwa [sub_eq_add_neg])

include hF in
private lemma map_unitBall_avg (x y : UnitBall C) :
    (F ⟨(2⁻¹ : ℂ) • (x.1 + y.1), norm_avg_unitBall_le x y⟩).1 =
      (2⁻¹ : ℂ) • ((F x).1 + (F y).1) := by
  let ρ : Fin 3 → UnitBall C := ![⟨(2⁻¹ : ℂ) • (x.1 + y.1), norm_avg_unitBall_le x y⟩, x, y]
  have h := hF (.add (.smul 2 (.var 0)) (.neg (.add (.var 1) (.var 2)))) ρ
  have hC : (2 : ℂ) • ((2⁻¹ : ℂ) • (x.1 + y.1)) + -(x.1 + y.1) = 0 := by
    rw [smul_smul]; norm_num
  simp only [CStarTerm.eval_add, CStarTerm.eval_smul, CStarTerm.eval_var, CStarTerm.eval_neg,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
    Matrix.head_cons, ρ, hC, norm_zero, norm_eq_zero] at h
  have h2 : (2 : ℂ) • (F ⟨(2⁻¹ : ℂ) • (x.1 + y.1), norm_avg_unitBall_le x y⟩).1 =
      (F x).1 + (F y).1 := eq_of_sub_eq_zero (by rwa [sub_eq_add_neg])
  calc
    (F ⟨(2⁻¹ : ℂ) • (x.1 + y.1), norm_avg_unitBall_le x y⟩).1
        = (2⁻¹ : ℂ) • ((2 : ℂ) • (F ⟨(2⁻¹ : ℂ) • (x.1 + y.1), norm_avg_unitBall_le x y⟩).1) := by
          rw [smul_smul]; norm_num
    _ = (2⁻¹ : ℂ) • ((F x).1 + (F y).1) := by rw [h2]

include hF in
private lemma map_unitBall_mul (x y : UnitBall C) :
    (F ⟨x.1 * y.1, norm_mul_unitBall_le x y⟩).1 = (F x).1 * (F y).1 := by
  let ρ : Fin 3 → UnitBall C := ![⟨x.1 * y.1, norm_mul_unitBall_le x y⟩, x, y]
  have h := hF (.add (.var 0) (.neg (.mul (.var 1) (.var 2)))) ρ
  simp only [CStarTerm.eval_add, CStarTerm.eval_var, CStarTerm.eval_neg, CStarTerm.eval_mul,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
    Matrix.head_cons, ρ, add_neg_cancel, norm_zero, norm_eq_zero] at h
  exact eq_of_sub_eq_zero (by rwa [sub_eq_add_neg])

include hF in
private lemma map_unitBall_star (x : UnitBall C) :
    (F ⟨star x.1, norm_star_unitBall_le x⟩).1 = star (F x).1 := by
  let ρ : Fin 2 → UnitBall C := ![⟨star x.1, norm_star_unitBall_le x⟩, x]
  have h := hF (.add (.var 0) (.neg (.star (.var 1)))) ρ
  simp only [CStarTerm.eval_add, CStarTerm.eval_var, CStarTerm.eval_neg, CStarTerm.eval_star,
    Matrix.cons_val_zero, Matrix.cons_val_one, ρ, add_neg_cancel, norm_zero, norm_eq_zero] at h
  exact eq_of_sub_eq_zero (by rwa [sub_eq_add_neg])

private noncomputable def radialExt (a : C) : D :=
  let r : ℝ := max ‖a‖ 1
  (r : ℂ) • (F ⟨((r : ℂ)⁻¹) • a,
    norm_inv_scale_smul_le a (le_max_right _ _) (le_max_left _ _)⟩).1

include hF in
private lemma radialExt_eq_of_le (a : C) {s : ℝ} (hs1 : 1 ≤ s) (hsa : ‖a‖ ≤ s) :
    radialExt F a = (s : ℂ) • (F ⟨((s : ℂ)⁻¹) • a, norm_inv_scale_smul_le a hs1 hsa⟩).1 := by
  let r : ℝ := max ‖a‖ 1
  have hr1 : 1 ≤ r := le_max_right _ _
  have hr0 : 0 < r := zero_lt_one.trans_le hr1
  have hs0 : 0 < s := zero_lt_one.trans_le hs1
  have hrs : r ≤ s := max_le hsa hs1
  have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr0.ne'
  have hsC : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs0.ne'
  let q : ℂ := ((r / s : ℝ) : ℂ)
  have hq : ‖q‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg (div_nonneg hr0.le hs0.le)]
    exact (div_le_one hs0).mpr hrs
  let x_r : UnitBall C := ⟨((r : ℂ)⁻¹) • a, norm_inv_scale_smul_le a hr1 (le_max_left _ _)⟩
  have hsub : (⟨((s : ℂ)⁻¹) • a, norm_inv_scale_smul_le a hs1 hsa⟩ : UnitBall C) =
      ⟨q • x_r.1, norm_smul_unitBall_le hq x_r⟩ := by
    ext
    simp only [x_r, q, Complex.ofReal_div, smul_smul]
    congr 1
    field_simp
  rw [hsub, map_unitBall_smul F hF hq x_r, smul_smul]
  dsimp only [radialExt, r, x_r, q]
  rw [Complex.ofReal_div, mul_div_cancel₀ _ hsC]

include hF in
private lemma radialExt_coe_unitBall (x : UnitBall C) : radialExt F x.1 = (F x).1 := by
  rw [radialExt_eq_of_le F hF x.1 le_rfl x.2]
  simp

include hF in
private noncomputable def starAlgHomOfUnitBall : C →⋆ₐ[ℂ] D where
  toFun := radialExt F
  map_one' := by
    have h := radialExt_coe_unitBall F hF ⟨1, norm_one_le_one' C⟩
    simpa [map_unitBall_one F hF] using h
  map_zero' := by
    have h := radialExt_coe_unitBall F hF ⟨0, by simp⟩
    simpa [map_unitBall_zero F hF] using h
  map_add' a b := by
    let s : ℝ := max (max ‖a‖ ‖b‖) 1
    have hs1 : 1 ≤ s := le_max_right _ _
    have hsa : ‖a‖ ≤ s := (le_max_left _ _).trans (le_max_left _ _)
    have hsb : ‖b‖ ≤ s := (le_max_right _ _).trans (le_max_left _ _)
    have hsab : ‖a + b‖ ≤ 2 * s := (norm_add_le a b).trans (by linarith)
    have h2s1 : 1 ≤ 2 * s := by linarith
    rw [radialExt_eq_of_le F hF a hs1 hsa, radialExt_eq_of_le F hF b hs1 hsb,
      radialExt_eq_of_le F hF (a + b) h2s1 hsab]
    let xa : UnitBall C := ⟨((s : ℂ)⁻¹) • a, norm_inv_scale_smul_le a hs1 hsa⟩
    let xb : UnitBall C := ⟨((s : ℂ)⁻¹) • b, norm_inv_scale_smul_le b hs1 hsb⟩
    have hEq : (⟨(((2 * s : ℝ) : ℂ)⁻¹) • (a + b), norm_inv_scale_smul_le (a + b) h2s1 hsab⟩ :
        UnitBall C) = ⟨(2⁻¹ : ℂ) • (xa.1 + xb.1), norm_avg_unitBall_le xa xb⟩ := by
      ext
      simp only [xa, xb, Complex.ofReal_mul, Complex.ofReal_ofNat, mul_inv_rev, ← smul_add,
        smul_smul, mul_comm (s : ℂ)⁻¹ (2 : ℂ)⁻¹]
    rw [hEq, map_unitBall_avg F hF xa xb, Complex.ofReal_mul, Complex.ofReal_ofNat, smul_smul]
    have hcancel : (2 : ℂ) * (s : ℂ) * (2 : ℂ)⁻¹ = (s : ℂ) := by ring
    rw [hcancel, smul_add]
  map_mul' a b := by
    let s : ℝ := max (max ‖a‖ ‖b‖) 1
    have hs1 : 1 ≤ s := le_max_right _ _
    have hs0 : 0 ≤ s := zero_le_one.trans hs1
    have hsa : ‖a‖ ≤ s := (le_max_left _ _).trans (le_max_left _ _)
    have hsb : ‖b‖ ≤ s := (le_max_right _ _).trans (le_max_left _ _)
    have hss1 : 1 ≤ s * s := by nlinarith
    have hsab : ‖a * b‖ ≤ s * s :=
      (norm_mul_le a b).trans (mul_le_mul hsa hsb (norm_nonneg b) hs0)
    rw [radialExt_eq_of_le F hF a hs1 hsa, radialExt_eq_of_le F hF b hs1 hsb,
      radialExt_eq_of_le F hF (a * b) hss1 hsab]
    let xa : UnitBall C := ⟨((s : ℂ)⁻¹) • a, norm_inv_scale_smul_le a hs1 hsa⟩
    let xb : UnitBall C := ⟨((s : ℂ)⁻¹) • b, norm_inv_scale_smul_le b hs1 hsb⟩
    have hEq : (⟨(((s * s : ℝ) : ℂ)⁻¹) • (a * b), norm_inv_scale_smul_le (a * b) hss1 hsab⟩ :
        UnitBall C) = ⟨xa.1 * xb.1, norm_mul_unitBall_le xa xb⟩ := by
      ext
      simp only [xa, xb, Complex.ofReal_mul, mul_inv_rev, smul_mul_smul_comm]
    rw [hEq, map_unitBall_mul F hF xa xb, Complex.ofReal_mul, smul_mul_smul_comm]
  commutes' c := by
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
    let s : ℝ := max ‖c‖ 1
    have hs1 : 1 ≤ s := le_max_right _ _
    have hs0 : 0 < s := zero_lt_one.trans_le hs1
    have hsC : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs0.ne'
    have hsc : ‖c • (1 : C)‖ ≤ s := by
      rw [norm_smul]
      exact (mul_le_of_le_one_right (norm_nonneg c) (norm_one_le_one' C)).trans (le_max_left _ _)
    rw [radialExt_eq_of_le F hF (c • (1 : C)) hs1 hsc]
    let q : ℂ := ((s : ℂ)⁻¹) * c
    have hq : ‖q‖ ≤ 1 := by
      rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hs0.le]
      exact inv_mul_le_one_of_le₀ (le_max_left _ _) hs0.le
    let x1 : UnitBall C := ⟨1, norm_one_le_one' C⟩
    have hEq : (⟨((s : ℂ)⁻¹) • (c • (1 : C)), norm_inv_scale_smul_le _ hs1 hsc⟩ : UnitBall C) =
        ⟨q • x1.1, norm_smul_unitBall_le hq x1⟩ := by
      ext; simp [q, x1, smul_smul]
    rw [hEq, map_unitBall_smul F hF hq x1, map_unitBall_one F hF, smul_smul]
    dsimp only [q]
    rw [mul_inv_cancel_left₀ hsC]
  map_star' a := by
    let s : ℝ := max ‖a‖ 1
    have hs1 : 1 ≤ s := le_max_right _ _
    have hsa : ‖a‖ ≤ s := le_max_left _ _
    have hstar : ‖star a‖ ≤ s := by simpa using hsa
    rw [radialExt_eq_of_le F hF a hs1 hsa, radialExt_eq_of_le F hF (star a) hs1 hstar]
    let xa : UnitBall C := ⟨((s : ℂ)⁻¹) • a, norm_inv_scale_smul_le a hs1 hsa⟩
    have hEq : (⟨((s : ℂ)⁻¹) • star a, norm_inv_scale_smul_le (star a) hs1 hstar⟩ : UnitBall C) =
        ⟨star xa.1, norm_star_unitBall_le xa⟩ := by
      ext
      simp [xa, star_smul, star_inv₀]
    rw [hEq, map_unitBall_star F hF xa, star_smul, Complex.star_def, Complex.conj_ofReal]

end TermPreservingMap

private lemma starAlgHomOfUnitBall_inv {C D : Type u} [CStarAlgebra C] [CStarAlgebra D]
    (F : UnitBall C ≃ UnitBall D)
    (hF : ∀ {n : ℕ} (t : CStarTerm n) (ρ : Fin n → UnitBall C),
      ‖t.eval D (fun k ↦ (F (ρ k)).1)‖ = ‖t.eval C (fun k ↦ (ρ k).1)‖)
    (hFs : ∀ {n : ℕ} (t : CStarTerm n) (ρ : Fin n → UnitBall D),
      ‖t.eval C (fun k ↦ (F.symm (ρ k)).1)‖ = ‖t.eval D (fun k ↦ (ρ k).1)‖)
    (a : C) :
    starAlgHomOfUnitBall F.symm hFs (starAlgHomOfUnitBall F hF a) = a := by
  let r : ℝ := max ‖a‖ 1
  have hr1 : 1 ≤ r := le_max_right _ _
  have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (zero_lt_one.trans_le hr1).ne'
  let x : UnitBall C := ⟨((r : ℂ)⁻¹) • a, norm_inv_scale_smul_le a hr1 (le_max_left _ _)⟩
  have ha : a = (r : ℂ) • x.1 := by simp [x, smul_smul, mul_inv_cancel₀ hrC]
  have hx : starAlgHomOfUnitBall F.symm hFs (starAlgHomOfUnitBall F hF x.1) = x.1 := by
    change radialExt F.symm (radialExt F x.1) = x.1
    rw [radialExt_coe_unitBall F hF x, radialExt_coe_unitBall F.symm hFs (F x), F.symm_apply_apply]
  conv_lhs => rw [ha]
  rw [map_smul, map_smul, hx, ← ha]

private noncomputable def starAlgEquivOfUnitBallEquiv {C D : Type u} [CStarAlgebra C]
    [CStarAlgebra D] (F : UnitBall C ≃ UnitBall D)
    (hF : ∀ {n : ℕ} (t : CStarTerm n) (ρ : Fin n → UnitBall C),
      ‖t.eval D (fun k ↦ (F (ρ k)).1)‖ = ‖t.eval C (fun k ↦ (ρ k).1)‖) :
    C ≃⋆ₐ[ℂ] D := by
  have hFs : ∀ {n : ℕ} (t : CStarTerm n) (ρ : Fin n → UnitBall D),
      ‖t.eval C (fun k ↦ (F.symm (ρ k)).1)‖ = ‖t.eval D (fun k ↦ (ρ k).1)‖ := fun t ρ ↦ by
    simpa only [Equiv.apply_symm_apply] using (hF t (fun k ↦ F.symm (ρ k))).symm
  exact StarAlgEquiv.ofBijective (starAlgHomOfUnitBall F hF)
    ⟨Function.LeftInverse.injective (starAlgHomOfUnitBall_inv F hF hFs),
     Function.RightInverse.surjective (starAlgHomOfUnitBall_inv F.symm hFs hF)⟩

end CStarAlgebra
end UnitBallEquiv

/-! ### Private Stage 2: Continuous Formula Renaming, Rational Grid Realizability, & Forth Step -/

section ForthStep
namespace CStarAlgebra
open Cardinal Filter Set
universe u

private def termRename {n m : ℕ} (σ : Fin n → Fin m) : CStarTerm n → CStarTerm m
  | .var k => .var (σ k) | .zero => .zero | .one => .one
  | .add t₁ t₂ => .add (termRename σ t₁) (termRename σ t₂)
  | .neg t => .neg (termRename σ t)
  | .mul t₁ t₂ => .mul (termRename σ t₁) (termRename σ t₂)
  | .star t => .star (termRename σ t)
  | .smul c t => .smul c (termRename σ t)

private lemma termRename_eval (C : Type u) [CStarAlgebra C] {n m : ℕ} (σ : Fin n → Fin m)
    (ρ : Fin m → C) (t : CStarTerm n) :
    (termRename σ t).eval C ρ = t.eval C (ρ ∘ σ) := by
  induction t <;> simp [termRename, *]

private def formulaRename : ∀ {n m : ℕ}, (Fin n → Fin m) → CStarFormula n → CStarFormula m
  | _, _, σ, .norm t => .norm (termRename σ t)
  | _, _, σ, .connective f hf φ => .connective f hf (fun i ↦ formulaRename σ (φ i))
  | _, _, σ, .sSup φ => .sSup (formulaRename (Fin.cons 0 (Fin.succ ∘ σ)) φ)
  | _, _, σ, .sInf φ => .sInf (formulaRename (Fin.cons 0 (Fin.succ ∘ σ)) φ)

private lemma formulaRename_eval (C : Type u) [CStarAlgebra C] {n m : ℕ} :
    ∀ (σ : Fin n → Fin m) (ρ : Fin m → C) (φ : CStarFormula n),
      (formulaRename σ φ).eval C ρ = φ.eval C (ρ ∘ σ) := by
  intro σ ρ φ
  induction φ generalizing m with
  | norm t => simp [formulaRename, termRename_eval]
  | connective f hf φ ih =>
    simp only [formulaRename, CStarFormula.eval_connective]; congr 1; ext i; exact ih i σ ρ
  | sSup φ ih =>
    simp only [formulaRename, CStarFormula.eval_sSup]; congr 1; ext v
    refine exists_congr fun a ↦ and_congr_right fun _ ↦ ?_
    dsimp only
    have hcons : (Fin.cons a ρ ∘ Fin.cons 0 (Fin.succ ∘ σ)) = Fin.cons a (ρ ∘ σ) := by
      ext k; exact Fin.cases rfl (fun _ ↦ rfl) k
    rw [ih (Fin.cons 0 (Fin.succ ∘ σ)) (Fin.cons a ρ), hcons]
  | sInf φ ih =>
    simp only [formulaRename, CStarFormula.eval_sInf]; congr 1; ext v
    refine exists_congr fun a ↦ and_congr_right fun _ ↦ ?_
    dsimp only
    have hcons : (Fin.cons a ρ ∘ Fin.cons 0 (Fin.succ ∘ σ)) = Fin.cons a (ρ ∘ σ) := by
      ext k; exact Fin.cases rfl (fun _ ↦ rfl) k
    rw [ih (Fin.cons 0 (Fin.succ ∘ σ)) (Fin.cons a ρ), hcons]

private def FormulaAgreeMod {I C₁ C₂ : Type u} [CStarAlgebra C₁] [CStarAlgebra C₂]
    {Idx : Type u} (x_fam : Idx → I → UnitBall C₁) (y_fam : Idx → I → UnitBall C₂)
    (D : Filter I) : Prop :=
  ∀ (n : ℕ) (φ : CStarFormula n) (ρ : Fin n → Idx) (m : ℕ),
    { i : I | |φ.eval C₁ (fun k ↦ (x_fam (ρ k) i).1) -
               φ.eval C₂ (fun k ↦ (y_fam (ρ k) i).1)| < (1 : ℝ) / (m + 1 : ℝ) } ∈ D

private structure StepCond (Idx : Type u) : Type u where
  k : ULift.{u} ℕ
  ψ : ULift.{u} (CStarFormula (k.down + 1))
  ρ : Fin k.down → Idx
  m : ULift.{u} ℕ

private def stepCondSet {I C₁ C₂ Idx : Type u} [CStarAlgebra C₁] [CStarAlgebra C₂]
    (x_fam : Idx → I → UnitBall C₁) (y_fam : Idx → I → UnitBall C₂)
    (x_new : I → UnitBall C₁) (y_new : I → UnitBall C₂) (c : StepCond Idx) : Set I :=
  { i : I | |c.ψ.down.eval C₁ (Fin.cons (x_new i).1 (fun v ↦ (x_fam (c.ρ v) i).1)) -
             c.ψ.down.eval C₂ (Fin.cons (y_new i).1 (fun v ↦ (y_fam (c.ρ v) i).1))| <
              (1 : ℝ) / (c.m.down + 1 : ℝ) }

private def realizableSet {I C₁ C₂ Idx : Type u} [CStarAlgebra C₁] [CStarAlgebra C₂]
    (x_fam : Idx → I → UnitBall C₁) (y_fam : Idx → I → UnitBall C₂)
    (x_new : I → UnitBall C₁) (s₁ : Finset (StepCond Idx)) : Set I :=
  { i : I | ∃ b : UnitBall C₂, ∀ c ∈ s₁,
      |c.ψ.down.eval C₁ (Fin.cons (x_new i).1 (fun v ↦ (x_fam (c.ρ v) i).1)) -
       c.ψ.down.eval C₂ (Fin.cons b.1 (fun v ↦ (y_fam (c.ρ v) i).1))| <
        (1 : ℝ) / (c.m.down + 1 : ℝ) }

private lemma exists_rat_grid_approx {M : ℝ} (_hM : 0 ≤ M) {δ : ℝ} (hδ : 0 < δ) :
    ∃ G : Finset ℚ, ∀ t : ℝ, |t| ≤ M → ∃ q ∈ G, |t - (q : ℝ)| < δ := by
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ
  obtain ⟨M_nat, hM_nat⟩ := exists_nat_ge M
  let B : ℤ := (M_nat : ℤ) * ((N : ℤ) + 1)
  let G : Finset ℚ := (Finset.Icc (-B) B).image fun z : ℤ ↦ (z : ℚ) / (N + 1 : ℚ)
  refine ⟨G, fun t ht ↦ ?_⟩
  have hN_pos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  let z : ℤ := ⌊t * ((N : ℝ) + 1)⌋
  have ht_bounds := abs_le.mp ht
  have hz_lo : -B ≤ z := by
    refine Int.le_floor.mpr ?_
    push_cast [B]
    have h1 : -(M_nat : ℝ) ≤ t := by linarith
    linarith [mul_le_mul_of_nonneg_right h1 hN_pos.le]
  have hz_hi : z ≤ B := by
    have hcast : (z : ℝ) ≤ (B : ℝ) := by
      refine (Int.floor_le _).trans ?_
      push_cast [B]
      have h1 : t ≤ (M_nat : ℝ) := ht_bounds.2.trans hM_nat
      exact mul_le_mul_of_nonneg_right h1 hN_pos.le
    exact Int.cast_le.mp hcast
  let q : ℚ := (z : ℚ) / (N + 1 : ℚ)
  have hqG : q ∈ G :=
    Finset.mem_image.mpr ⟨z, Finset.mem_Icc.mpr ⟨hz_lo, hz_hi⟩, rfl⟩
  refine ⟨q, hqG, ?_⟩
  have hqR : (q : ℝ) = (z : ℝ) / ((N : ℝ) + 1) := by push_cast [q]; rfl
  rw [hqR]
  have h0 : 0 ≤ t - (z : ℝ) / ((N : ℝ) + 1) := by
    rw [sub_nonneg, div_le_iff₀ hN_pos]
    exact Int.floor_le _
  have h1 : t - (z : ℝ) / ((N : ℝ) + 1) < (1 : ℝ) / ((N : ℝ) + 1) := by
    rw [lt_div_iff₀ hN_pos, sub_mul, div_mul_cancel₀ _ hN_pos.ne']
    linarith [Int.lt_floor_add_one (t * ((N : ℝ) + 1))]
  rw [abs_of_nonneg h0]
  exact h1.trans hN

private lemma realizableSet_mem {I C₁ C₂ Idx : Type u} [CStarAlgebra C₁] [CStarAlgebra C₂]
    {x_fam : Idx → I → UnitBall C₁} {y_fam : Idx → I → UnitBall C₂} {D : Filter I}
    (hAgree : FormulaAgreeMod x_fam y_fam D)
    (x_new : I → UnitBall C₁) (s₁ : Finset (StepCond Idx)) :
    realizableSet x_fam y_fam x_new s₁ ∈ D := by
  classical
  rcases s₁.eq_empty_or_nonempty with rfl | hs₁
  · have huniv : realizableSet x_fam y_fam x_new ∅ = Set.univ := by
      ext i
      simp only [realizableSet, mem_ofPred_eq, Set.mem_univ, iff_true]
      exact ⟨⟨0, by simp⟩, fun _ hc ↦ (Finset.notMem_empty _ hc).elim⟩
    rw [huniv]
    exact Filter.univ_mem
  · let r : ℕ := s₁.card
    have hr_pos : 0 < r := Finset.card_pos.mpr hs₁
    let eS : Fin r ≃ s₁ := s₁.equivFin.symm
    let PIdx := Σ j : Fin r, Fin (eS j).1.k.down
    let K : ℕ := Fintype.card PIdx
    let eP : PIdx ≃ Fin K := Fintype.equivFin PIdx
    let ρ_all : Fin K → Idx := fun u ↦ (eS (eP.symm u).1).1.ρ (eP.symm u).2
    let σ_of : ∀ j : Fin r, Fin ((eS j).1.k.down + 1) → Fin (K + 1) := fun j ↦
      Fin.cons 0 (fun v ↦ (eP ⟨j, v⟩).succ)
    let ψ_of : Fin r → CStarFormula (K + 1) := fun j ↦
      formulaRename (σ_of j) (eS j).1.ψ.down
    have hψ_eval_C₁ : ∀ (j : Fin r) (i : I) (a : C₁),
        (ψ_of j).eval C₁ (Fin.cons a (fun u ↦ (x_fam (ρ_all u) i).1)) =
          (eS j).1.ψ.down.eval C₁ (Fin.cons a (fun v ↦ (x_fam ((eS j).1.ρ v) i).1)) := by
      intro j i a
      rw [formulaRename_eval]
      congr 1
      ext w
      refine Fin.cases rfl (fun v ↦ ?_) w
      dsimp only [Function.comp_apply, σ_of, ρ_all]
      rw [Fin.cons_succ, Fin.cons_succ, Fin.cons_succ, eP.symm_apply_apply ⟨j, v⟩]
    have hψ_eval_C₂ : ∀ (j : Fin r) (i : I) (b : C₂),
        (ψ_of j).eval C₂ (Fin.cons b (fun u ↦ (y_fam (ρ_all u) i).1)) =
          (eS j).1.ψ.down.eval C₂ (Fin.cons b (fun v ↦ (y_fam ((eS j).1.ρ v) i).1)) := by
      intro j i b
      rw [formulaRename_eval]
      congr 1
      ext w
      refine Fin.cases rfl (fun v ↦ ?_) w
      dsimp only [Function.comp_apply, σ_of, ρ_all]
      rw [Fin.cons_succ, Fin.cons_succ, Fin.cons_succ, eP.symm_apply_apply ⟨j, v⟩]
    let ε : ℝ := s₁.inf' hs₁ (fun c ↦ (1 : ℝ) / (c.m.down + 1 : ℝ))
    have hε_pos : 0 < ε := (Finset.lt_inf'_iff hs₁).mpr fun c _ ↦ by positivity
    have huniv_ne : (Finset.univ : Finset (Fin r)).Nonempty :=
      Finset.univ_nonempty_iff.mpr ⟨⟨0, hr_pos⟩⟩
    let M : ℝ := Finset.univ.sup' huniv_ne (fun j ↦ (ψ_of j).evalBound)
    have hM_nonneg : 0 ≤ M :=
      ((ψ_of ⟨0, hr_pos⟩).evalBound_nonneg).trans
        (Finset.le_sup' (fun j ↦ (ψ_of j).evalBound) (Finset.mem_univ ⟨0, hr_pos⟩))
    have hδ_pos : 0 < ε / (4 * (r : ℝ)) := by positivity
    obtain ⟨G1, hG1⟩ := exists_rat_grid_approx hM_nonneg hδ_pos
    let Grid : Finset (Fin r → ℚ) := Fintype.piFinset (fun _ : Fin r ↦ G1)
    let θFormula : (Fin r → ℚ) → CStarFormula K := fun q ↦
      .sInf (.connective (fun v : Fin r → ℝ ↦ ∑ j : Fin r, |v j - (q j : ℝ)|)
        (by fun_prop) ψ_of)
    obtain ⟨m₀, hm₀⟩ := exists_nat_one_div_lt (by positivity : 0 < ε / 4)
    have h_mem_q : ∀ q ∈ Grid,
        { i : I | |(θFormula q).eval C₁ (fun u ↦ (x_fam (ρ_all u) i).1) -
                   (θFormula q).eval C₂ (fun u ↦ (y_fam (ρ_all u) i).1)| <
                    (1 : ℝ) / (m₀ + 1 : ℝ) } ∈ D :=
      fun q _ ↦ hAgree K (θFormula q) ρ_all m₀
    have h_inter : (⋂ q ∈ Grid,
        { i : I | |(θFormula q).eval C₁ (fun u ↦ (x_fam (ρ_all u) i).1) -
                   (θFormula q).eval C₂ (fun u ↦ (y_fam (ρ_all u) i).1)| <
                    (1 : ℝ) / (m₀ + 1 : ℝ) }) ∈ D :=
      (Filter.biInter_finset_mem Grid).mpr h_mem_q
    refine Filter.mem_of_superset h_inter fun i hi ↦ ?_
    have h_val_le : ∀ j : Fin r,
        |(ψ_of j).eval C₁ (Fin.cons (x_new i).1 (fun u ↦ (x_fam (ρ_all u) i).1))| ≤ M := fun j ↦
      ((ψ_of j).abs_eval_le_evalBound C₁
        (CStarFormula.norm_finCons_le (fun u ↦ (x_fam (ρ_all u) i).2) (x_new i).2)).trans
        (Finset.le_sup' (fun j' ↦ (ψ_of j').evalBound) (Finset.mem_univ j))
    choose q_i hq_mem hq_dist using fun j : Fin r ↦ hG1 _ (h_val_le j)
    have hq_Grid : q_i ∈ Grid := Fintype.mem_piFinset.mpr hq_mem
    have hi_q : |(θFormula q_i).eval C₁ (fun u ↦ (x_fam (ρ_all u) i).1) -
        (θFormula q_i).eval C₂ (fun u ↦ (y_fam (ρ_all u) i).1)| <
        (1 : ℝ) / (m₀ + 1 : ℝ) := Set.mem_iInter₂.mp hi q_i hq_Grid
    let bodyF : CStarFormula (K + 1) :=
      .connective (fun v : Fin r → ℝ ↦ ∑ j : Fin r, |v j - (q_i j : ℝ)|) (by fun_prop) ψ_of
    have hC₁_le : (θFormula q_i).eval C₁ (fun u ↦ (x_fam (ρ_all u) i).1) ≤ ε / 4 := by
      have h_mem_img : bodyF.eval C₁ (Fin.cons (x_new i).1 (fun u ↦ (x_fam (ρ_all u) i).1)) ∈
          (fun a : C₁ ↦ bodyF.eval C₁ (Fin.cons a (fun u ↦ (x_fam (ρ_all u) i).1))) ''
            { a : C₁ | ‖a‖ ≤ 1 } :=
        Set.mem_image_of_mem _ (x_new i).2
      have h_inf_le := csInf_le
        (bodyF.bddBelow_image_unitBall C₁ (fun u ↦ (x_fam (ρ_all u) i).2)) h_mem_img
      refine h_inf_le.trans ?_
      change (∑ j : Fin r, |(ψ_of j).eval C₁
        (Fin.cons (x_new i).1 (fun u ↦ (x_fam (ρ_all u) i).1)) - (q_i j : ℝ)|) ≤ ε / 4
      calc
        (∑ j : Fin r, |(ψ_of j).eval C₁
            (Fin.cons (x_new i).1 (fun u ↦ (x_fam (ρ_all u) i).1)) - (q_i j : ℝ)|)
            ≤ ∑ _ : Fin r, (ε / (4 * (r : ℝ))) :=
              Finset.sum_le_sum fun j _ ↦ (hq_dist j).le
        _ = (r : ℝ) * (ε / (4 * (r : ℝ))) := by simp
        _ = ε / 4 := by
              have hr_ne : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hr_pos.ne'
              field_simp
    have hC₂_lt : (θFormula q_i).eval C₂ (fun u ↦ (y_fam (ρ_all u) i).1) < ε / 2 := by
      have hdiff := (abs_lt.mp hi_q).1
      linarith
    obtain ⟨val_b, ⟨b, hb_norm, rfl⟩, hb_lt⟩ :=
      exists_lt_of_csInf_lt (CStarFormula.image_unitBall_nonempty C₂ _) hC₂_lt
    refine ⟨⟨b, hb_norm⟩, fun c hc ↦ ?_⟩
    let j : Fin r := eS.symm ⟨c, hc⟩
    have hj_c : (eS j).1 = c := congrArg Subtype.val (eS.apply_symm_apply ⟨c, hc⟩)
    have hsingle : |(ψ_of j).eval C₂ (Fin.cons b (fun u ↦ (y_fam (ρ_all u) i).1)) -
        (q_i j : ℝ)| < ε / 2 := by
      have hle_sum : |(ψ_of j).eval C₂ (Fin.cons b (fun u ↦ (y_fam (ρ_all u) i).1)) -
          (q_i j : ℝ)| ≤ ∑ j' : Fin r, |(ψ_of j').eval C₂
            (Fin.cons b (fun u ↦ (y_fam (ρ_all u) i).1)) - (q_i j' : ℝ)| :=
        Finset.single_le_sum
          (f := fun j' : Fin r ↦
            |(ψ_of j').eval C₂ (Fin.cons b (fun u ↦ (y_fam (ρ_all u) i).1)) - (q_i j' : ℝ)|)
          (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ j)
      exact hle_sum.trans_lt hb_lt
    have htri : |(ψ_of j).eval C₁ (Fin.cons (x_new i).1 (fun u ↦ (x_fam (ρ_all u) i).1)) -
        (ψ_of j).eval C₂ (Fin.cons b (fun u ↦ (y_fam (ρ_all u) i).1))| < ε := by
      have h1 := hq_dist j
      have h1' : ε / (4 * (r : ℝ)) ≤ ε / 4 := by
        have hr1 : (1 : ℝ) ≤ (r : ℝ) := Nat.one_le_cast.mpr hr_pos
        exact div_le_div_of_nonneg_left hε_pos.le (by positivity) (by linarith)
      have h_a := abs_sub_lt_iff.mp (h1.trans_le h1')
      have h_b := abs_sub_lt_iff.mp hsingle
      rw [abs_sub_lt_iff]
      constructor <;> linarith
    rw [hψ_eval_C₁ j i (x_new i).1, hψ_eval_C₂ j i b, hj_c] at htri
    exact htri.trans_le (Finset.inf'_le _ hc)

private lemma mk_finset_le_card {α : Type u} {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ)
    (hα : #α ≤ κ) : #(Finset α) ≤ κ := by
  rcases finite_or_infinite α with _ | _
  · cases nonempty_fintype α; exact (Cardinal.lt_aleph0_of_finite (Finset α)).le.trans hκ
  · exact (Cardinal.mk_finset_of_infinite α).le.trans hα

private lemma mk_stepCond_le {θ : Cardinal.{u}} (hθ : ℵ₀ ≤ θ)
    (hFml : #(ULift.{u} (Σ n : ℕ, CStarFormula n)) ≤ θ)
    {Idx : Type u} {κ : Cardinal.{u}} (hmu_le : shelahMu θ ≤ κ) (hIdx : #Idx ≤ κ) :
    #(StepCond Idx) ≤ κ := by
  have hκ_inf : ℵ₀ ≤ κ := (aleph0_lt_shelahMu hθ).le.trans hmu_le
  have hθ_le_κ : θ ≤ κ := theta_lt_shelahMu.le.trans hmu_le
  let eCond : StepCond Idx ≃
      Σ p : ULift.{u} (Σ n : ℕ, CStarFormula (n + 1)),
        (ULift.{u} (Fin p.down.1) → Idx) × ULift.{u} ℕ :=
    { toFun := fun c ↦ ⟨⟨⟨c.k.down, c.ψ.down⟩⟩, (fun v ↦ c.ρ v.down), c.m⟩
      invFun := fun q ↦ ⟨⟨q.1.down.1⟩, ⟨q.1.down.2⟩, (fun v ↦ q.2.1 ⟨v⟩), q.2.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hFml1 : #(ULift.{u} (Σ n : ℕ, CStarFormula (n + 1))) ≤ κ := by
    let emb : ULift.{u} (Σ n : ℕ, CStarFormula (n + 1)) →
        ULift.{u} (Σ n : ℕ, CStarFormula n) :=
      fun p ↦ ⟨⟨p.down.1 + 1, p.down.2⟩⟩
    have hinj : Function.Injective emb := fun p₁ p₂ hEq ↦ by
      rcases p₁ with ⟨⟨n₁, φ₁⟩⟩
      rcases p₂ with ⟨⟨n₂, φ₂⟩⟩
      dsimp only [emb] at hEq
      injection hEq with hsig
      have hn : n₁ = n₂ := Nat.succ.inj (congrArg Sigma.fst hsig)
      subst hn
      exact congrArg
        (fun ψ ↦ (ULift.up ⟨n₁, ψ⟩ : ULift.{u} (Σ n : ℕ, CStarFormula (n + 1))))
        (eq_of_heq (Sigma.mk.inj hsig).2)
    exact (Cardinal.mk_le_of_injective hinj).trans (hFml.trans hθ_le_κ)
  have hUN : #(ULift.{u} ℕ) ≤ κ := by simp [hκ_inf]
  rw [Cardinal.mk_congr eCond, Cardinal.mk_sigma]
  have hfib : ∀ p : ULift.{u} (Σ n : ℕ, CStarFormula (n + 1)),
      #((ULift.{u} (Fin p.down.1) → Idx) × ULift.{u} ℕ) ≤ κ := fun p ↦ by
    simp only [mk_prod, mk_arrow, Cardinal.lift_id, Cardinal.mk_uLift,
      mk_fintype (Fin p.down.1), Fintype.card_fin, Cardinal.lift_natCast]
    have hpow : #Idx ^ (p.down.1 : Cardinal.{u}) ≤ κ := by
      rcases Nat.eq_zero_or_pos p.down.1 with hn0 | hnpos
      · rw [hn0]; simp [one_le_aleph0.trans hκ_inf]
      · exact (power_le_power_right hIdx).trans_eq (power_nat_eq hκ_inf hnpos)
    exact (mul_le_mul' hpow hUN).trans_eq (mul_eq_self hκ_inf)
  calc
    (Cardinal.sum fun p ↦ #((ULift.{u} (Fin p.down.1) → Idx) × ULift.{u} ℕ))
        ≤ Cardinal.sum fun _ ↦ κ := Cardinal.sum_le_sum _ _ hfib
    _ = #(ULift.{u} (Σ n : ℕ, CStarFormula (n + 1))) * κ := sum_const' _ _
    _ ≤ κ * κ := mul_le_mul' hFml1 le_rfl
    _ = κ := mul_eq_self hκ_inf

private lemma formulaRename_step_eval {C : Type u} [CStarAlgebra C] {I Idx : Type u}
    (fam : Idx → I → UnitBall C) (z_new : I → UnitBall C) {n : ℕ} (φ : CStarFormula n)
    (ρ' : Fin n → Option Idx) (i : I) :
    let sOld : Finset (Fin n) := Finset.univ.filter fun r ↦ (ρ' r).isSome
    let eOld : Fin sOld.card ≃ sOld := sOld.equivFin.symm
    let ρ_old : Fin sOld.card → Idx := fun v ↦
      Option.get (ρ' (eOld v).1) (Finset.mem_filter.mp (eOld v).2).2
    let σ : Fin n → Fin (sOld.card + 1) := fun r ↦
      if hr : (ρ' r).isSome then
        (eOld.symm ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ r, hr⟩⟩).succ
      else 0
    (formulaRename σ φ).eval C (Fin.cons (z_new i).1 (fun v ↦ (fam (ρ_old v) i).1)) =
      φ.eval C (fun r ↦ (Option.elim (ρ' r) z_new fam i).1) := by
  intro sOld eOld ρ_old σ
  rw [formulaRename_eval]
  congr 1
  ext r
  dsimp only [Function.comp_apply, σ]
  by_cases hr : (ρ' r).isSome = true
  · rw [dite_eq_left hr]
    simp only [Fin.cons_succ, ρ_old, eOld.apply_symm_apply]
    conv_rhs => rw [← Option.some_get hr]
    rfl
  · rw [dite_eq_right hr]
    have hnone : ρ' r = none := Option.not_isSome_iff_eq_none.mp hr
    rw [hnone]
    rfl

/-- **Symmetric One-Step Back-and-Forth Realization**: given `(F, G, E)` `< shelahMu θ`-consistent
and `FormulaAgreeMod x_fam y_fam (Filter.generate E)`, any `x_new : ShelahIndex θ → UnitBall C₁`
admits a partner `y_new : ShelahIndex θ → UnitBall C₂` extending `FormulaAgreeMod` to `Option Idx`
while preserving `IsShelahConsistent` and bounded cardinalities. -/
private lemma exists_forth_step {θ : Cardinal.{u}} (hθ : ℵ₀ ≤ θ)
    (hFml : #(ULift.{u} (Σ n : ℕ, CStarFormula n)) ≤ θ)
    {C₁ C₂ : Type u} [CStarAlgebra C₁] [CStarAlgebra C₂]
    (hC₂_card : #C₂ ≤ θ)
    {Idx : Type u} {x_fam : Idx → ShelahIndex θ → UnitBall C₁}
    {y_fam : Idx → ShelahIndex θ → UnitBall C₂}
    {F : Set (ShelahTag θ)} {G : Set (ShelahIndex θ → ShelahSmall θ)}
    {E : Set (Set (ShelahIndex θ))} {κ : Cardinal.{u}}
    (hmu_le : shelahMu θ ≤ κ) (hκ_lt : κ < (2 : Cardinal.{u}) ^ shelahLam θ)
    (hIdx : #Idx ≤ κ) (hFc : #(↑(Fᶜ) : Type u) ≤ κ) (hG : #G ≤ κ) (hE : #E ≤ κ)
    (hcons : IsShelahConsistent hθ F G (Filter.generate E))
    (hAgree : FormulaAgreeMod x_fam y_fam (Filter.generate E))
    (x_new : ShelahIndex θ → UnitBall C₁) :
    ∃ (y_new : ShelahIndex θ → UnitBall C₂)
      (F' : Set (ShelahTag θ)) (G' : Set (ShelahIndex θ → ShelahSmall θ))
      (E' : Set (Set (ShelahIndex θ))),
      F' ⊆ F ∧ G ⊆ G' ∧ E ⊆ E' ∧
      #(↑(F'ᶜ) : Type u) ≤ κ ∧ #G' ≤ κ ∧ #E' ≤ κ ∧
      IsShelahConsistent hθ F' G' (Filter.generate E') ∧
      FormulaAgreeMod (fun o : Option Idx ↦ Option.elim o x_new x_fam)
        (fun o : Option Idx ↦ Option.elim o y_new y_fam) (Filter.generate E') := by
  classical
  have hκ_inf : ℵ₀ ≤ κ := (aleph0_lt_shelahMu hθ).le.trans hmu_le
  let I := ShelahIndex θ
  have hBallC₂_le : #(UnitBall C₂) ≤ #(ShelahSmall θ) := by
    rw [mk_shelahSmall]
    exact (mk_subtype_le _).trans hC₂_card
  obtain ⟨eC₂⟩ : Nonempty (UnitBall C₂ ↪ ShelahSmall θ) :=
    (Cardinal.le_def (UnitBall C₂) (ShelahSmall θ)).mp hBallC₂_le
  have hBallC₂_ne : Nonempty (UnitBall C₂) := ⟨⟨0, by simp⟩⟩
  let toM : UnitBall C₂ → ShelahTarget θ := fun b ↦ shelahEmbed (eC₂ b)
  have htoM_inj : Function.Injective toM := shelahEmbed.injective.comp eC₂.injective
  let πC₂ : ShelahTarget θ → UnitBall C₂ := Function.invFun toM
  have hπ_left : ∀ b : UnitBall C₂, πC₂ (shelahEmbed (eC₂ b)) = b :=
    Function.leftInverse_invFun htoM_inj
  have hP_mem : ∀ s₁ : Finset (StepCond Idx), realizableSet x_fam y_fam x_new s₁ ∈
      Filter.generate E := realizableSet_mem hAgree x_new
  let y_wit : Finset (StepCond Idx) → I → UnitBall C₂ := fun s₁ i ↦
    @dite _ (i ∈ realizableSet x_fam y_fam x_new s₁) (Classical.propDecidable _)
      (fun hi ↦ Classical.choose hi)
      (fun _ ↦ ⟨0, by simp⟩)
  let g_wit : Finset (StepCond Idx) → (I → ShelahSmall θ) := fun s₁ i ↦ eC₂ (y_wit s₁ i)
  let G_new : Set (I → ShelahSmall θ) := Set.range g_wit
  have hCond_le : #(StepCond Idx) ≤ κ := mk_stepCond_le hθ hFml hmu_le hIdx
  have hFinCond_le : #(Finset (StepCond Idx)) ≤ κ := mk_finset_le_card hκ_inf hCond_le
  have hG_new_le : #G_new ≤ κ := mk_range_le.trans hFinCond_le
  obtain ⟨F₁, hF₁_sub, hF₁_diff, hcons₁⟩ :=
    exists_isShelahConsistent_union hθ hmu_le hE hG hG_new_le hcons
  have hF₁c_le : #(↑(F₁ᶜ) : Type u) ≤ κ := by
    have hcov : F₁ᶜ ⊆ Fᶜ ∪ (F \ F₁) := fun A hA ↦
      if hAF : A ∈ F then Or.inr ⟨hAF, hA⟩ else Or.inl hAF
    calc
      #(↑(F₁ᶜ) : Type u) ≤ #(↑(Fᶜ ∪ (F \ F₁)) : Type u) := mk_le_mk_of_subset hcov
      _ ≤ #(↑(Fᶜ) : Type u) + #(↑(F \ F₁) : Type u) := mk_union_le _ _
      _ ≤ κ + κ := add_le_add hFc hF₁_diff
      _ = κ := add_eq_self hκ_inf
  have hF₁_ne : F₁.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have hc_univ : (F₁ᶜ : Set (ShelahTag θ)) = Set.univ := by simp [hemp]
    rw [hc_univ, mk_univ, mk_shelahTag] at hF₁c_le
    exact not_le_of_gt hκ_lt hF₁c_le
  obtain ⟨B_star, hB_star⟩ := hF₁_ne
  let y_new : I → UnitBall C₂ := fun i ↦ πC₂ (shelahEval hθ B_star i)
  let F' : Set (ShelahTag θ) := F₁ \ {B_star}
  let G' : Set (I → ShelahSmall θ) := G ∪ G_new
  let E_new : Set (Set I) := Set.range (stepCondSet x_fam y_fam x_new y_new)
  let E' : Set (Set I) := E ∪ E_new
  have hF'c_le : #(↑(F'ᶜ) : Type u) ≤ κ := by
    have hcov : F'ᶜ = F₁ᶜ ∪ {B_star} := by
      ext A
      by_cases hA : A ∈ F₁ <;> simp [F', hA]
    rw [hcov]
    calc
      #(↑(F₁ᶜ ∪ {B_star}) : Type u)
          ≤ #(↑(F₁ᶜ) : Type u) + #({B_star} : Set _) := mk_union_le _ _
      _ ≤ κ + 1 := add_le_add hF₁c_le (by simp)
      _ ≤ κ + κ := add_le_add le_rfl (one_le_aleph0.trans hκ_inf)
      _ = κ := add_eq_self hκ_inf
  have hG'_le : #G' ≤ κ :=
    (mk_union_le G G_new).trans ((add_le_add hG hG_new_le).trans_eq (add_eq_self hκ_inf))
  have hE'_le : #E' ≤ κ :=
    (mk_union_le E E_new).trans
      ((add_le_add hE (mk_range_le.trans hCond_le)).trans_eq (add_eq_self hκ_inf))
  refine ⟨y_new, F', G', E', Set.sdiff_subset.trans hF₁_sub, Set.subset_union_left,
    Set.subset_union_left, hF'c_le, hG'_le, hE'_le, ?_, ?_⟩
  · rw [Filter.generate_union]
    refine isShelahConsistent_sdiff_singleton hB_star (fun u hu ↦ ?_) hcons₁
    choose c_of hc_of using fun Z : u ↦ hu Z.2
    let s₁ : Finset (StepCond Idx) := Finset.univ.image c_of
    refine ⟨g_wit s₁, Or.inr ⟨s₁, rfl⟩, realizableSet x_fam y_fam x_new s₁, hP_mem s₁,
      fun p hpP hp_star Z hZu ↦ ?_⟩
    have hy_eq : y_new p = y_wit s₁ p := by
      change πC₂ (shelahEval hθ B_star p) = y_wit s₁ p
      rw [hp_star]
      exact hπ_left (y_wit s₁ p)
    have hd : y_wit s₁ p = Classical.choose hpP := dite_eq_left hpP
    let Zsub : u := ⟨Z, hZu⟩
    have hc_mem : c_of Zsub ∈ s₁ := Finset.mem_image_of_mem c_of (Finset.mem_univ Zsub)
    have hZ_eq : stepCondSet x_fam y_fam x_new y_new (c_of Zsub) = Z := hc_of Zsub
    rw [← hZ_eq]
    change |_ - _| < _
    rw [hy_eq, hd]
    exact Classical.choose_spec hpP (c_of Zsub) hc_mem
  · intro n φ ρ' m
    let sOld : Finset (Fin n) := Finset.univ.filter fun r ↦ (ρ' r).isSome
    let eOld : Fin sOld.card ≃ sOld := sOld.equivFin.symm
    let ρ_old : Fin sOld.card → Idx := fun v ↦
      Option.get (ρ' (eOld v).1) (Finset.mem_filter.mp (eOld v).2).2
    let σ : Fin n → Fin (sOld.card + 1) := fun r ↦
      if hr : (ρ' r).isSome then
        (eOld.symm ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ r, hr⟩⟩).succ
      else 0
    let c : StepCond Idx := ⟨⟨sOld.card⟩, ⟨formulaRename σ φ⟩, ρ_old, ⟨m⟩⟩
    have hc_mem : stepCondSet x_fam y_fam x_new y_new c ∈ Filter.generate E' :=
      Filter.mem_generate_of_mem (Or.inr ⟨c, rfl⟩)
    refine Filter.mem_of_superset hc_mem fun i hi ↦ ?_
    have hEq₁ := formulaRename_step_eval x_fam x_new φ ρ' i
    have hEq₂ := formulaRename_step_eval y_fam y_new φ ρ' i
    dsimp only at hEq₁ hEq₂
    change |_ - _| < _ at hi ⊢
    dsimp only [c] at hi
    rwa [hEq₁, hEq₂] at hi

end CStarAlgebra

end ForthStep

/-! ### Private Stage 3: Transfinite Back-and-Forth & Ultrapower `StarAlgEquiv` -/

section BackAndForth

namespace CStarAlgebra

open Cardinal Filter Set
open scoped Topology

universe u

private structure BFStage (θ : Cardinal.{u}) (A B : Type u) [CStarAlgebra A] [CStarAlgebra B]
    (α : Ordinal.{u}) : Type u where
  F : Set (ShelahTag θ)
  G : Set (ShelahIndex θ → ShelahSmall θ)
  E : Set (Set (ShelahIndex θ))
  xMap : α.ToType → ShelahIndex θ → UnitBall A
  yMap : α.ToType → ShelahIndex θ → UnitBall B

private lemma formulaAgreeMod_congr_equiv {I C₁ C₂ Idx₁ Idx₂ : Type u}
    [CStarAlgebra C₁] [CStarAlgebra C₂] (e : Idx₂ ≃ Idx₁)
    {x_fam : Idx₁ → I → UnitBall C₁} {y_fam : Idx₁ → I → UnitBall C₂} {D : Filter I}
    (h : FormulaAgreeMod x_fam y_fam D) :
    FormulaAgreeMod (x_fam ∘ e) (y_fam ∘ e) D :=
  fun n φ ρ m ↦ h n φ (e ∘ ρ) m

private lemma mk_arrow_unitBall_le {θ : Cardinal.{u}} (hθ : ℵ₀ ≤ θ) {C : Type u}
    [CStarAlgebra C] (hC : #C ≤ θ) :
    #(ShelahIndex θ → UnitBall C) ≤ (2 : Cardinal.{u}) ^ shelahLam θ := by
  have hLam_inf : ℵ₀ ≤ shelahLam θ := (aleph0_lt_shelahLam hθ).le
  simp only [mk_arrow, Cardinal.lift_id]
  calc
    #(UnitBall C) ^ #(ShelahIndex θ)
        ≤ shelahLam θ ^ shelahLam θ := by
          refine (power_le_power_right ((mk_subtype_le _).trans
            (hC.trans theta_lt_shelahLam.le))).trans ?_
          exact power_le_power_left (aleph0_pos.trans (aleph0_lt_shelahLam hθ)).ne'
            (mk_shelahIndex_le hθ)
    _ = ((2 : Cardinal.{u}) ^ θ) ^ shelahLam θ := by rw [← shelahLam_eq]
    _ = (2 : Cardinal.{u}) ^ (θ * shelahLam θ) := by rw [← power_mul]
    _ = (2 : Cardinal.{u}) ^ shelahLam θ := by
          have hmul : θ * shelahLam θ = shelahLam θ :=
            le_antisymm
              ((mul_le_mul' theta_lt_shelahLam.le le_rfl).trans_eq (mul_eq_self hLam_inf))
              ((one_mul _).symm.trans_le (mul_le_mul' (one_le_aleph0.trans hθ) le_rfl))
          rw [hmul]

private lemma mk_iUnion_le_of_forall_le {ι α : Type u} {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ)
    (hι : #ι ≤ κ) {S : ι → Set α} (hS : ∀ i, #(S i) ≤ κ) :
    #(⋃ i, S i) ≤ κ := by
  calc
    #(⋃ i, S i) ≤ Cardinal.sum fun i ↦ #(S i) := mk_iUnion_le_sum_mk
    _ ≤ Cardinal.sum fun _ : ι ↦ κ := Cardinal.sum_le_sum _ _ hS
    _ = #ι * κ := sum_const' _ _
    _ ≤ κ * κ := mul_le_mul' hι le_rfl
    _ = κ := mul_eq_self hκ

private lemma ord_lt_add_one (α : Ordinal.{u}) : α < α + 1 :=
  Order.lt_add_one_iff.mpr le_rfl

private lemma generate_le_generate {α : Type u} {s t : Set (Set α)} (h : s ⊆ t) :
    Filter.generate t ≤ Filter.generate s :=
  Filter.le_generate_iff.mpr fun _ hZ ↦ Filter.mem_generate_of_mem (h hZ)

private noncomputable def optEquivSucc (α : Ordinal.{u}) :
    (α + 1).ToType ≃ Option α.ToType where
  toFun b :=
    if hlt : (Ordinal.ToType.toOrd b).1 < α then
      some (Ordinal.ToType.mk ⟨(Ordinal.ToType.toOrd b).1, Set.mem_Iio.mpr hlt⟩)
    else none
  invFun
    | none => Ordinal.ToType.mk ⟨α, Set.mem_Iio.mpr (ord_lt_add_one α)⟩
    | some a => Ordinal.ToType.mk ⟨(Ordinal.ToType.toOrd a).1,
        Set.mem_Iio.mpr ((Set.mem_Iio.mp (Ordinal.ToType.toOrd a).2).trans (ord_lt_add_one α))⟩
  left_inv b := by
    dsimp only
    by_cases hlt : (Ordinal.ToType.toOrd b).1 < α
    · rw [dite_eq_left hlt]
      let pb : Set.Iio α := ⟨(Ordinal.ToType.toOrd b).1, Set.mem_Iio.mpr hlt⟩
      have hmk : (Ordinal.ToType.toOrd (Ordinal.ToType.mk pb)).1 = (Ordinal.ToType.toOrd b).1 :=
        congrArg (fun s : Set.Iio α ↦ s.1) ((Ordinal.ToType.mk (o := α)).symm_apply_apply pb)
      apply (Ordinal.ToType.mk (o := α + 1)).symm.injective
      rw [OrderIso.symm_apply_apply]
      exact Subtype.ext hmk
    · rw [dite_eq_right hlt]
      have hEq : α = (Ordinal.ToType.toOrd b).1 :=
        le_antisymm (not_lt.mp hlt) (Order.lt_add_one_iff.mp (Ordinal.ToType.toOrd b).2)
      apply (Ordinal.ToType.mk (o := α + 1)).symm.injective
      rw [OrderIso.symm_apply_apply]
      exact Subtype.ext hEq
  right_inv o := by
    rcases o with _ | a
    · dsimp only
      let p0 : Set.Iio (α + 1) := ⟨α, Set.mem_Iio.mpr (ord_lt_add_one α)⟩
      have hmk : (Ordinal.ToType.toOrd (Ordinal.ToType.mk p0)).1 = α :=
        congrArg (fun s : Set.Iio (α + 1) ↦ s.1)
          ((Ordinal.ToType.mk (o := α + 1)).symm_apply_apply p0)
      have hnlt : ¬ (Ordinal.ToType.toOrd (Ordinal.ToType.mk p0)).1 < α := by
        rw [hmk]; exact lt_irrefl α
      exact dite_eq_right hnlt
    · dsimp only
      let pa : Set.Iio (α + 1) := ⟨(Ordinal.ToType.toOrd a).1,
        Set.mem_Iio.mpr ((Set.mem_Iio.mp (Ordinal.ToType.toOrd a).2).trans (ord_lt_add_one α))⟩
      have hmk : (Ordinal.ToType.toOrd (Ordinal.ToType.mk pa)).1 = (Ordinal.ToType.toOrd a).1 :=
        congrArg (fun s : Set.Iio (α + 1) ↦ s.1)
          ((Ordinal.ToType.mk (o := α + 1)).symm_apply_apply pa)
      have hlt : (Ordinal.ToType.toOrd (Ordinal.ToType.mk pa)).1 < α := by
        rw [hmk]; exact Set.mem_Iio.mp (Ordinal.ToType.toOrd a).2
      rw [dite_eq_left hlt]
      congr 1
      apply (Ordinal.ToType.mk (o := α)).symm.injective
      rw [OrderIso.symm_apply_apply]
      exact Subtype.ext hmk

private lemma exists_task_step {θ : Cardinal.{u}} (hθ : ℵ₀ ≤ θ)
    (hFml : #(ULift.{u} (Σ n : ℕ, CStarFormula n)) ≤ θ)
    {A B : Type u} [CStarAlgebra A] [CStarAlgebra B] (hA_card : #A ≤ θ) (hB_card : #B ≤ θ)
    {Idx : Type u} {x_fam : Idx → ShelahIndex θ → UnitBall A}
    {y_fam : Idx → ShelahIndex θ → UnitBall B}
    {F : Set (ShelahTag θ)} {G : Set (ShelahIndex θ → ShelahSmall θ)}
    {E : Set (Set (ShelahIndex θ))} {κ : Cardinal.{u}}
    (hmu_le : shelahMu θ ≤ κ) (hκ_lt : κ < (2 : Cardinal.{u}) ^ shelahLam θ)
    (hIdx : #Idx ≤ κ) (hFc : #(↑(Fᶜ) : Type u) ≤ κ) (hG : #G ≤ κ) (hE : #E ≤ κ)
    (hcons : IsShelahConsistent hθ F G (Filter.generate E))
    (hAgree : FormulaAgreeMod x_fam y_fam (Filter.generate E))
    (t : (ShelahIndex θ → UnitBall A) ⊕ (ShelahIndex θ → UnitBall B)) :
    ∃ (x_new : ShelahIndex θ → UnitBall A) (y_new : ShelahIndex θ → UnitBall B)
      (F' : Set (ShelahTag θ)) (G' : Set (ShelahIndex θ → ShelahSmall θ))
      (E' : Set (Set (ShelahIndex θ))),
      (∀ x, t = Sum.inl x → x_new = x) ∧ (∀ y, t = Sum.inr y → y_new = y) ∧
      F' ⊆ F ∧ G ⊆ G' ∧ E ⊆ E' ∧
      #(↑(F'ᶜ) : Type u) ≤ κ ∧ #G' ≤ κ ∧ #E' ≤ κ ∧
      IsShelahConsistent hθ F' G' (Filter.generate E') ∧
      FormulaAgreeMod (fun o : Option Idx ↦ Option.elim o x_new x_fam)
        (fun o : Option Idx ↦ Option.elim o y_new y_fam) (Filter.generate E') := by
  rcases t with x_new | y_new
  · obtain ⟨y_new, F', G', E', hF', hG', hE', hFc', hGc', hEc', hcons', hAg'⟩ :=
      exists_forth_step hθ hFml hB_card hmu_le hκ_lt hIdx hFc hG hE hcons hAgree x_new
    exact ⟨x_new, y_new, F', G', E', fun _ h ↦ Sum.inl.inj h,
      fun _ h ↦ (by cases h), hF', hG', hE', hFc', hGc', hEc', hcons', hAg'⟩
  · have hSymm : FormulaAgreeMod y_fam x_fam (Filter.generate E) :=
      fun n φ ρ m ↦ by simpa only [abs_sub_comm] using hAgree n φ ρ m
    obtain ⟨x_new, F', G', E', hF', hG', hE', hFc', hGc', hEc', hcons', hAg'⟩ :=
      exists_forth_step hθ hFml hA_card hmu_le hκ_lt hIdx hFc hG hE hcons hSymm y_new
    have hAg_symm : FormulaAgreeMod (fun o : Option Idx ↦ Option.elim o x_new x_fam)
        (fun o : Option Idx ↦ Option.elim o y_new y_fam) (Filter.generate E') :=
      fun n φ ρ m ↦ by simpa only [abs_sub_comm] using hAg' n φ ρ m
    exact ⟨x_new, y_new, F', G', E', fun _ h ↦ (by cases h),
      fun _ h ↦ Sum.inr.inj h, hF', hG', hE', hFc', hGc', hEc', hcons', hAg_symm⟩

private noncomputable def unitBallUlt {I C : Type u} [CStarAlgebra C] (ω : Ultrafilter I)
    (z : I → UnitBall C) : UnitBall (CStarUltrapower ω C) :=
  let zLp : CStarLpProduct (fun _ : I ↦ C) :=
    CStarLpProduct.ofFun (fun i ↦ (z i).1) ⟨1, fun i ↦ (z i).2⟩
  ⟨CStarUltraproduct.mk ω zLp, by
    rw [CStarUltraproduct.norm_mk]
    exact (CStarAlgebra.ultralimitNorm_le_norm ω zLp).trans
      (CStarLpProduct.norm_le_of_forall_le zero_le_one fun i ↦ (z i).2)⟩

private lemma exists_ultrapower_starAlgEquiv_aux {A B : Type u} [CStarAlgebra A]
    [CStarAlgebra B] (hAB : ElementarilyEquivalent A B) :
    ∃ (I : Type u) (ω : Ultrafilter I),
      Nonempty (CStarUltrapower ω A ≃⋆ₐ[ℂ] CStarUltrapower ω B) := by
  classical
  let FmlType := ULift.{u} (Σ n : ℕ, CStarFormula n)
  let θ : Cardinal.{u} := max ℵ₀ (max #A (max #B #FmlType))
  have hθ : ℵ₀ ≤ θ := le_max_left _ _
  have hA_card : #A ≤ θ := (le_max_left #A _).trans (le_max_right ℵ₀ _)
  have hB_card : #B ≤ θ :=
    ((le_max_left #B _).trans (le_max_right #A _)).trans (le_max_right ℵ₀ _)
  have hFml_card : #FmlType ≤ θ :=
    ((le_max_right #B _).trans (le_max_right #A _)).trans (le_max_right ℵ₀ _)
  let I : Type u := ShelahIndex θ
  let Tasks : Type u := (I → UnitBall A) ⊕ (I → UnitBall B)
  have hLam_inf : ℵ₀ ≤ shelahLam θ := (aleph0_lt_shelahLam hθ).le
  have hTasks_le : #Tasks ≤ (2 : Cardinal.{u}) ^ shelahLam θ := by
    simp only [Tasks, mk_sum, Cardinal.lift_id]
    have h2Lam_inf : ℵ₀ ≤ (2 : Cardinal.{u}) ^ shelahLam θ :=
      hLam_inf.trans (Cardinal.cantor (shelahLam θ)).le
    exact (add_le_add (mk_arrow_unitBall_le hθ hA_card)
      (mk_arrow_unitBall_le hθ hB_card)).trans_eq (add_eq_self h2Lam_inf)
  let τ : Ordinal.{u} := (#Tasks).ord
  obtain ⟨taskEnum⟩ : Nonempty (τ.ToType ≃ Tasks) := Cardinal.eq.mp (Cardinal.mk_ord_toType #Tasks)
  let zeroA : I → UnitBall A := fun _ ↦ ⟨0, by simp⟩
  let zeroB : I → UnitBall B := fun _ ↦ ⟨0, by simp⟩
  let taskAt : Ordinal.{u} → Tasks := fun α ↦
    @dite _ (α < τ) (Classical.propDecidable _)
      (fun hα ↦ taskEnum (Ordinal.ToType.mk ⟨α, hα⟩))
      (fun _ ↦ Sum.inl zeroA)
  let κOf : Ordinal.{u} → Cardinal.{u} := fun α ↦ max (shelahMu θ) α.card
  have hκ_lt_of_lt : ∀ {α : Ordinal.{u}}, α < τ →
      κOf α < (2 : Cardinal.{u}) ^ shelahLam θ := fun {α} hα ↦
    max_lt (shelahMu_le_shelahLam.trans_lt (Cardinal.cantor (shelahLam θ)))
      ((Cardinal.lt_ord.mp hα).trans_le hTasks_le)
  let stepOK : ∀ α : Ordinal.{u}, BFStage θ A B α → Prop := fun α st ↦
    α < τ ∧ #(↑(st.Fᶜ) : Type u) ≤ κOf α ∧ #st.G ≤ κOf α ∧ #st.E ≤ κOf α ∧
      IsShelahConsistent hθ st.F st.G (Filter.generate st.E) ∧
      FormulaAgreeMod st.xMap st.yMap (Filter.generate st.E)
  let stepWitness := fun (α : Ordinal.{u}) (st : BFStage θ A B α) (hok : stepOK α st) ↦
    exists_task_step hθ hFml_card hA_card hB_card (le_max_left _ _) (hκ_lt_of_lt hok.1)
      ((Cardinal.mk_toType α).trans_le (le_max_right _ _)) hok.2.1 hok.2.2.1 hok.2.2.2.1
      hok.2.2.2.2.1 hok.2.2.2.2.2 (taskAt α)
  let stepBF : ∀ (α : Ordinal.{u}), BFStage θ A B α → BFStage θ A B (α + 1) := fun α st ↦
    @dite _ (stepOK α st) (Classical.propDecidable _)
      (fun hok ↦
        let hex := stepWitness α st hok
        let x_new := Classical.choose hex
        let r1 := Classical.choose_spec hex
        let y_new := Classical.choose r1
        let r2 := Classical.choose_spec r1
        let F' := Classical.choose r2
        let r3 := Classical.choose_spec r2
        let G' := Classical.choose r3
        let r4 := Classical.choose_spec r3
        let E' := Classical.choose r4
        ⟨F', G', E',
          fun b ↦ Option.elim (optEquivSucc α b) x_new st.xMap,
          fun b ↦ Option.elim (optEquivSucc α b) y_new st.yMap⟩)
      (fun _ ↦
        ⟨st.F, st.G, st.E,
          fun b ↦ Option.elim (optEquivSucc α b) zeroA st.xMap,
          fun b ↦ Option.elim (optEquivSucc α b) zeroB st.yMap⟩)
  let stage0 : BFStage θ A B 0 :=
    ⟨Set.univ, ∅, ∅,
      fun b ↦ False.elim (not_lt_of_ge zero_le (Set.mem_Iio.mp (Ordinal.ToType.toOrd b).2)),
      fun b ↦ False.elim (not_lt_of_ge zero_le (Set.mem_Iio.mp (Ordinal.ToType.toOrd b).2))⟩
  let limBF : ∀ (lam : Ordinal.{u}), Order.IsSuccLimit lam →
      (∀ β < lam, BFStage θ A B β) → BFStage θ A B lam := fun lam hlam f ↦
    ⟨⋂ b : lam.ToType, (f (Ordinal.ToType.toOrd b).1 (Ordinal.ToType.toOrd b).2).F,
     ⋃ b : lam.ToType, (f (Ordinal.ToType.toOrd b).1 (Ordinal.ToType.toOrd b).2).G,
     ⋃ b : lam.ToType, (f (Ordinal.ToType.toOrd b).1 (Ordinal.ToType.toOrd b).2).E,
     fun b ↦
       let o := (Ordinal.ToType.toOrd b).1
       (f (o + 1) (hlam.add_one_lt (Ordinal.ToType.toOrd b).2)).xMap
         (Ordinal.ToType.mk ⟨o, Set.mem_Iio.mpr (ord_lt_add_one o)⟩),
     fun b ↦
       let o := (Ordinal.ToType.toOrd b).1
       (f (o + 1) (hlam.add_one_lt (Ordinal.ToType.toOrd b).2)).yMap
         (Ordinal.ToType.mk ⟨o, Set.mem_Iio.mpr (ord_lt_add_one o)⟩)⟩
  let bfStage : ∀ α : Ordinal.{u}, BFStage θ A B α := fun α ↦
    Ordinal.limitRecOn α stage0 stepBF limBF
  have hbf_zero : bfStage 0 = stage0 := Ordinal.limitRecOn_zero _ _ _
  have hbf_succ : ∀ α, bfStage (α + 1) = stepBF α (bfStage α) :=
    fun α ↦ Ordinal.limitRecOn_add_one α _ _ _
  have hbf_lim : ∀ {lam} (hlam : Order.IsSuccLimit lam),
      bfStage lam = limBF lam hlam (fun β _ ↦ bfStage β) :=
    fun hlam ↦ Ordinal.limitRecOn_limit _ _ _ _ hlam
  have hstep_sub : ∀ α,
      (stepBF α (bfStage α)).F ⊆ (bfStage α).F ∧
      (bfStage α).G ⊆ (stepBF α (bfStage α)).G ∧
      (bfStage α).E ⊆ (stepBF α (bfStage α)).E ∧
      (∀ ξ (hξ : ξ < α),
        (stepBF α (bfStage α)).xMap
          (Ordinal.ToType.mk ⟨ξ, Set.mem_Iio.mpr (hξ.trans (ord_lt_add_one α))⟩) =
          (bfStage α).xMap (Ordinal.ToType.mk ⟨ξ, Set.mem_Iio.mpr hξ⟩) ∧
        (stepBF α (bfStage α)).yMap
          (Ordinal.ToType.mk ⟨ξ, Set.mem_Iio.mpr (hξ.trans (ord_lt_add_one α))⟩) =
          (bfStage α).yMap (Ordinal.ToType.mk ⟨ξ, Set.mem_Iio.mpr hξ⟩)) := fun α ↦ by
    have hopt_lt : ∀ ξ (hξ : ξ < α),
        optEquivSucc α (Ordinal.ToType.mk ⟨ξ, Set.mem_Iio.mpr (hξ.trans (ord_lt_add_one α))⟩) =
          some (Ordinal.ToType.mk ⟨ξ, Set.mem_Iio.mpr hξ⟩) := fun ξ hξ ↦ by
      have hsymm : (optEquivSucc α).symm (some (Ordinal.ToType.mk ⟨ξ, Set.mem_Iio.mpr hξ⟩)) =
          Ordinal.ToType.mk ⟨ξ, Set.mem_Iio.mpr (hξ.trans (ord_lt_add_one α))⟩ := by
        dsimp only [optEquivSucc, Equiv.coe_fn_symm_mk]
        apply (Ordinal.ToType.mk (o := α + 1)).symm.injective
        rw [OrderIso.symm_apply_apply, OrderIso.symm_apply_apply]
        apply Subtype.ext
        exact congrArg (fun s : Set.Iio α ↦ s.1)
          ((Ordinal.ToType.mk (o := α)).symm_apply_apply ⟨ξ, Set.mem_Iio.mpr hξ⟩)
      rw [← hsymm, Equiv.apply_symm_apply]
    by_cases hok : stepOK α (bfStage α)
    · have hd : stepBF α (bfStage α) = _ := dite_eq_left hok
      rw [hd]
      have hspec := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
        (Classical.choose_spec (Classical.choose_spec (stepWitness α (bfStage α) hok)))))
      refine ⟨hspec.2.2.1, hspec.2.2.2.1, hspec.2.2.2.2.1, fun ξ hξ ↦ ?_⟩
      dsimp only
      rw [hopt_lt ξ hξ]
      exact ⟨rfl, rfl⟩
    · have hd : stepBF α (bfStage α) = _ := dite_eq_right hok
      rw [hd]
      refine ⟨subset_rfl, subset_rfl, subset_rfl, fun ξ hξ ↦ ?_⟩
      dsimp only
      rw [hopt_lt ξ hξ]
      exact ⟨rfl, rfl⟩
  have hbf_mono : ∀ {α β : Ordinal.{u}} (hβα : β ≤ α),
      (bfStage α).F ⊆ (bfStage β).F ∧
      (bfStage β).G ⊆ (bfStage α).G ∧
      (bfStage β).E ⊆ (bfStage α).E ∧
      ∀ ξ (hξβ : ξ < β),
        (bfStage α).xMap (Ordinal.ToType.mk ⟨ξ, hξβ.trans_le hβα⟩) =
          (bfStage β).xMap (Ordinal.ToType.mk ⟨ξ, hξβ⟩) ∧
        (bfStage α).yMap (Ordinal.ToType.mk ⟨ξ, hξβ.trans_le hβα⟩) =
          (bfStage β).yMap (Ordinal.ToType.mk ⟨ξ, hξβ⟩) := by
    intro α
    induction α using Ordinal.limitRecOn with
    | zero =>
      intro β hβ
      obtain rfl : β = 0 := le_antisymm hβ zero_le
      exact ⟨subset_rfl, subset_rfl, subset_rfl, fun _ _ ↦ ⟨rfl, rfl⟩⟩
    | add_one α ih =>
      intro β hβ
      rcases lt_or_eq_of_le hβ with hlt | rfl
      · have hle : β ≤ α := Order.le_of_lt_succ hlt
        rw [hbf_succ]
        have hs := hstep_sub α
        have hi := ih hle
        refine ⟨hs.1.trans hi.1, hi.2.1.trans hs.2.1, hi.2.2.1.trans hs.2.2.1, fun ξ hξβ ↦ ?_⟩
        have hξα : ξ < α := hξβ.trans_le hle
        exact ⟨(hs.2.2.2 ξ hξα).1.trans (hi.2.2.2 ξ hξβ).1,
          (hs.2.2.2 ξ hξα).2.trans (hi.2.2.2 ξ hξβ).2⟩
      · exact ⟨subset_rfl, subset_rfl, subset_rfl, fun _ _ ↦ ⟨rfl, rfl⟩⟩
    | limit lam hlam ih =>
      intro β hβ
      rcases lt_or_eq_of_le hβ with hlt | rfl
      · rw [hbf_lim hlam]
        let bβ : lam.ToType := Ordinal.ToType.mk ⟨β, Set.mem_Iio.mpr hlt⟩
        have hbβ : (Ordinal.ToType.toOrd bβ).1 = β :=
          congrArg (fun s : Set.Iio lam ↦ s.1)
            ((Ordinal.ToType.mk (o := lam)).symm_apply_apply ⟨β, Set.mem_Iio.mpr hlt⟩)
        refine ⟨(Set.iInter_subset (fun b : lam.ToType ↦ (bfStage (Ordinal.ToType.toOrd b).1).F)
            bβ).trans_eq (by rw [hbβ]),
          hbβ ▸ Set.subset_iUnion (fun b : lam.ToType ↦ (bfStage (Ordinal.ToType.toOrd b).1).G) bβ,
          hbβ ▸ Set.subset_iUnion (fun b : lam.ToType ↦ (bfStage (Ordinal.ToType.toOrd b).1).E) bβ,
          fun ξ hξβ ↦ ?_⟩
        dsimp only [limBF]
        let pξ : Set.Iio lam := ⟨ξ, Set.mem_Iio.mpr (hξβ.trans hlt)⟩
        have hmk : (Ordinal.ToType.toOrd (Ordinal.ToType.mk pξ)).1 = ξ :=
          congrArg (fun s : Set.Iio lam ↦ s.1)
            ((Ordinal.ToType.mk (o := lam)).symm_apply_apply pξ)
        have hi_β := (ih β hlt (Order.add_one_le_of_lt hξβ)).2.2.2 ξ (ord_lt_add_one ξ)
        have h_cast : ∀ {C : Type u} [CStarAlgebra C]
            (m : ∀ γ, BFStage θ A B γ → γ.ToType → I → UnitBall C),
            (let o := (Ordinal.ToType.toOrd (Ordinal.ToType.mk pξ)).1
             m (o + 1) (bfStage (o + 1))
               (Ordinal.ToType.mk ⟨o, Set.mem_Iio.mpr (ord_lt_add_one o)⟩)) =
            m (ξ + 1) (bfStage (ξ + 1))
              (Ordinal.ToType.mk ⟨ξ, Set.mem_Iio.mpr (ord_lt_add_one ξ)⟩) := by
          intro C _ m
          dsimp only
          revert hmk
          generalize (Ordinal.ToType.toOrd (Ordinal.ToType.mk pξ)).1 = o₀
          intro ho₀; subst ho₀; rfl
        exact ⟨(h_cast fun _ s ↦ s.xMap).trans hi_β.1.symm,
          (h_cast fun _ s ↦ s.yMap).trans hi_β.2.symm⟩
      · exact ⟨subset_rfl, subset_rfl, subset_rfl, fun _ _ ↦ ⟨rfl, rfl⟩⟩
  have h0_eval : ∀ (fA : Fin 0 → A) (fB : Fin 0 → B) (φ : CStarFormula 0) (m : ℕ),
      |φ.eval A fA - φ.eval B fB| < (1 : ℝ) / (m + 1 : ℝ) := fun fA fB φ m ↦ by
    have hsent : CStarFormula.eval A Fin.elim0 φ = CStarFormula.eval B Fin.elim0 φ := hAB φ
    rw [congrArg (fun f ↦ φ.eval A f) (Subsingleton.elim fA Fin.elim0),
      congrArg (fun f ↦ φ.eval B f) (Subsingleton.elim fB Fin.elim0), hsent, sub_self, abs_zero]
    positivity
  have hbf_inv : ∀ α ≤ τ,
      #(↑((bfStage α).Fᶜ) : Type u) ≤ κOf α ∧
      #(bfStage α).G ≤ κOf α ∧
      #(bfStage α).E ≤ κOf α ∧
      IsShelahConsistent hθ (bfStage α).F (bfStage α).G (Filter.generate (bfStage α).E) ∧
      FormulaAgreeMod (bfStage α).xMap (bfStage α).yMap (Filter.generate (bfStage α).E) := by
    intro α
    induction α using Ordinal.limitRecOn with
    | zero =>
      intro _
      rw [hbf_zero]
      dsimp only [stage0]
      rw [Filter.generate_empty]
      refine ⟨by simp, by simp, by simp, isShelahConsistent_univ hθ, fun n φ ρ m ↦ ?_⟩
      cases n with
      | succ _ =>
        exact False.elim (not_lt_of_ge zero_le (Set.mem_Iio.mp (Ordinal.ToType.toOrd (ρ 0)).2))
      | zero => exact Filter.univ_mem' fun _ ↦ h0_eval _ _ φ m
    | add_one α ih =>
      intro hα1
      have hα_lt : α < τ := lt_of_lt_of_le (ord_lt_add_one α) hα1
      have hih := ih hα_lt.le
      have hok : stepOK α (bfStage α) :=
        ⟨hα_lt, hih.1, hih.2.1, hih.2.2.1, hih.2.2.2.1, hih.2.2.2.2⟩
      have hκ_mono : κOf α ≤ κOf (α + 1) :=
        max_le_max_left _ (Ordinal.card_le_card (ord_lt_add_one α).le)
      rw [hbf_succ]
      have hd : stepBF α (bfStage α) = _ := dite_eq_left hok
      rw [hd]
      have hspec := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
        (Classical.choose_spec (Classical.choose_spec (stepWitness α (bfStage α) hok)))))
      exact ⟨hspec.2.2.2.2.2.1.trans hκ_mono, hspec.2.2.2.2.2.2.1.trans hκ_mono,
        hspec.2.2.2.2.2.2.2.1.trans hκ_mono, hspec.2.2.2.2.2.2.2.2.1,
        formulaAgreeMod_congr_equiv (optEquivSucc α) hspec.2.2.2.2.2.2.2.2.2⟩
    | limit lam hlam ih =>
      intro hlam_le
      have hκ_inf : ℵ₀ ≤ κOf lam := (aleph0_lt_shelahMu hθ).le.trans (le_max_left _ _)
      have hlam_card : #(lam.ToType) ≤ κOf lam :=
        (Cardinal.mk_toType lam).trans_le (le_max_right _ _)
      have hne_lam : Nonempty lam.ToType := ⟨Ordinal.ToType.mk ⟨0, hlam.pos⟩⟩
      have hFc_lim : #(↑(((bfStage lam).F)ᶜ) : Type u) ≤ κOf lam := by
        rw [hbf_lim hlam]; dsimp only [limBF]; rw [Set.compl_iInter]
        exact mk_iUnion_le_of_forall_le hκ_inf hlam_card fun b ↦
          let hb := (Ordinal.ToType.toOrd b).2
          (ih _ hb (hb.le.trans hlam_le)).1.trans (max_le_max_left _ (Ordinal.card_le_card hb.le))
      have hG_lim : #(bfStage lam).G ≤ κOf lam := by
        rw [hbf_lim hlam]; dsimp only [limBF]
        exact mk_iUnion_le_of_forall_le hκ_inf hlam_card fun b ↦
          let hb := (Ordinal.ToType.toOrd b).2
          (ih _ hb (hb.le.trans hlam_le)).2.1.trans (max_le_max_left _ (Ordinal.card_le_card hb.le))
      have hE_lim : #(bfStage lam).E ≤ κOf lam := by
        rw [hbf_lim hlam]; dsimp only [limBF]
        exact mk_iUnion_le_of_forall_le hκ_inf hlam_card fun b ↦
          let hb := (Ordinal.ToType.toOrd b).2
          (ih _ hb (hb.le.trans hlam_le)).2.2.1.trans
            (max_le_max_left _ (Ordinal.card_le_card hb.le))
      have hgen_iUnion : Filter.generate (bfStage lam).E =
          ⨅ b : lam.ToType, Filter.generate (bfStage (Ordinal.ToType.toOrd b).1).E := by
        rw [hbf_lim hlam]; dsimp only [limBF]
        refine le_antisymm (le_iInf fun b ↦ generate_le_generate
          (Set.subset_iUnion (fun b' : lam.ToType ↦ (bfStage (Ordinal.ToType.toOrd b').1).E) b)) ?_
        rw [Filter.le_generate_iff]
        rintro Z hZ
        obtain ⟨b, hbZ⟩ := Set.mem_iUnion.mp hZ
        exact iInf_le (fun b' : lam.ToType ↦
          Filter.generate (bfStage (Ordinal.ToType.toOrd b').1).E) b
          (Filter.mem_generate_of_mem hbZ)
      have hcons_lim : IsShelahConsistent hθ (bfStage lam).F (bfStage lam).G
          (Filter.generate (bfStage lam).E) := by
        rw [hgen_iUnion, hbf_lim hlam]; dsimp only [limBF]
        refine isShelahConsistent_directed
          (F := fun b : lam.ToType ↦ (bfStage (Ordinal.ToType.toOrd b).1).F)
          (G := fun b : lam.ToType ↦ (bfStage (Ordinal.ToType.toOrd b).1).G)
          (D := fun b : lam.ToType ↦ Filter.generate (bfStage (Ordinal.ToType.toOrd b).1).E)
          ?_ fun b ↦ (ih _ (Ordinal.ToType.toOrd b).2
            ((Ordinal.ToType.toOrd b).2.le.trans hlam_le)).2.2.2.1
        intro b₁ b₂
        let o₁ := (Ordinal.ToType.toOrd b₁).1
        let o₂ := (Ordinal.ToType.toOrd b₂).1
        have ho₁ : o₁ < lam := (Ordinal.ToType.toOrd b₁).2
        have ho₂ : o₂ < lam := (Ordinal.ToType.toOrd b₂).2
        let bm : lam.ToType := Ordinal.ToType.mk ⟨max o₁ o₂, Set.mem_Iio.mpr (max_lt ho₁ ho₂)⟩
        have hbm : (Ordinal.ToType.toOrd bm).1 = max o₁ o₂ :=
          congrArg Subtype.val ((Ordinal.ToType.mk (o := lam)).symm_apply_apply _)
        have hm₁ := hbf_mono (hbm.symm ▸ le_max_left o₁ o₂ : o₁ ≤ (Ordinal.ToType.toOrd bm).1)
        have hm₂ := hbf_mono (hbm.symm ▸ le_max_right o₁ o₂ : o₂ ≤ (Ordinal.ToType.toOrd bm).1)
        exact ⟨bm, hm₁.1, hm₂.1, hm₁.2.1, hm₂.2.1, generate_le_generate hm₁.2.2.1,
          generate_le_generate hm₂.2.2.1⟩
      have hAgree_lim : FormulaAgreeMod (bfStage lam).xMap (bfStage lam).yMap
          (Filter.generate (bfStage lam).E) := by
        intro n φ ρ m
        cases n with
        | zero => exact Filter.univ_mem' fun _ ↦ h0_eval _ _ φ m
        | succ k =>
          have huniv : (Finset.univ : Finset (Fin (k + 1))).Nonempty := Finset.univ_nonempty
          let o_max : Ordinal.{u} :=
            Finset.univ.sup' huniv (fun r ↦ (Ordinal.ToType.toOrd (ρ r)).1)
          have ho_max_lt : o_max < lam :=
            (Finset.sup'_lt_iff huniv).mpr fun r _ ↦ Set.mem_Iio.mp (Ordinal.ToType.toOrd (ρ r)).2
          let β : Ordinal.{u} := o_max + 1
          have hβ_lt : β < lam := hlam.add_one_lt ho_max_lt
          let ρ_β : Fin (k + 1) → β.ToType := fun r ↦
            Ordinal.ToType.mk ⟨(Ordinal.ToType.toOrd (ρ r)).1,
              Set.mem_Iio.mpr ((Finset.le_sup' (fun r' ↦ (Ordinal.ToType.toOrd (ρ r')).1)
                (Finset.mem_univ r)).trans_lt (ord_lt_add_one o_max))⟩
          have hmem_lam := generate_le_generate (hbf_mono hβ_lt.le).2.2.1
            ((ih β hβ_lt (hβ_lt.le.trans hlam_le)).2.2.2.2 (k + 1) φ ρ_β m)
          refine Filter.mem_of_superset hmem_lam fun i hi ↦ ?_
          have hpair : ∀ r : Fin (k + 1),
              ((bfStage lam).xMap (ρ r) i).1 = ((bfStage β).xMap (ρ_β r) i).1 ∧
              ((bfStage lam).yMap (ρ r) i).1 = ((bfStage β).yMap (ρ_β r) i).1 := fun r ↦ by
            let ξ := (Ordinal.ToType.toOrd (ρ r)).1
            have hξβ : ξ < β :=
              (Finset.le_sup' (fun r' ↦ (Ordinal.ToType.toOrd (ρ r')).1)
                (Finset.mem_univ r)).trans_lt (ord_lt_add_one o_max)
            have hmk_r : Ordinal.ToType.mk ⟨ξ, Set.mem_Iio.mpr (hξβ.trans hβ_lt)⟩ = ρ r :=
              (Ordinal.ToType.mk (o := lam)).apply_symm_apply (ρ r)
            have hcoh := (hbf_mono hβ_lt.le).2.2.2 ξ hξβ
            rw [hmk_r] at hcoh
            exact ⟨congrArg (fun f ↦ (f i).1) hcoh.1, congrArg (fun f ↦ (f i).1) hcoh.2⟩
          have hx_eq : (fun r ↦ ((bfStage lam).xMap (ρ r) i).1) =
              fun r ↦ ((bfStage β).xMap (ρ_β r) i).1 := funext fun r ↦ (hpair r).1
          have hy_eq : (fun r ↦ ((bfStage lam).yMap (ρ r) i).1) =
              fun r ↦ ((bfStage β).yMap (ρ_β r) i).1 := funext fun r ↦ (hpair r).2
          simpa only [mem_ofPred_eq, hx_eq, hy_eq] using hi
      exact ⟨hFc_lim, hG_lim, hE_lim, hcons_lim, hAgree_lim⟩
  have hτ_inv := hbf_inv τ le_rfl
  let D_final : Filter I := Filter.generate (bfStage τ).E
  have hD_neBot : D_final.NeBot := hτ_inv.2.2.2.1.neBot
  let ω : Ultrafilter I := Ultrafilter.of D_final
  have hω_le : (ω : Filter I) ≤ D_final := Ultrafilter.of_le D_final
  let xPair : τ.ToType → I → UnitBall A := (bfStage τ).xMap
  let yPair : τ.ToType → I → UnitBall B := (bfStage τ).yMap
  have htask_match : ∀ idx : τ.ToType,
      (∀ x : I → UnitBall A, taskEnum idx = Sum.inl x → xPair idx = x) ∧
      (∀ y : I → UnitBall B, taskEnum idx = Sum.inr y → yPair idx = y) := fun idx ↦ by
    let α := (Ordinal.ToType.toOrd idx).1
    have hα_lt : α < τ := Set.mem_Iio.mp (Ordinal.ToType.toOrd idx).2
    have hmk_idx : Ordinal.ToType.mk ⟨α, Set.mem_Iio.mpr hα_lt⟩ = idx :=
      (Ordinal.ToType.mk (o := τ)).apply_symm_apply idx
    have hcoh := (hbf_mono (Order.add_one_le_of_lt hα_lt)).2.2.2 α (ord_lt_add_one α)
    rw [hmk_idx] at hcoh
    have hih := hbf_inv α hα_lt.le
    have hok : stepOK α (bfStage α) :=
      ⟨hα_lt, hih.1, hih.2.1, hih.2.2.1, hih.2.2.2.1, hih.2.2.2.2⟩
    have hopt_top : optEquivSucc α
        (Ordinal.ToType.mk ⟨α, Set.mem_Iio.mpr (ord_lt_add_one α)⟩) = none := by
      have hsymm : (optEquivSucc α).symm none =
          Ordinal.ToType.mk ⟨α, Set.mem_Iio.mpr (ord_lt_add_one α)⟩ := rfl
      rw [← hsymm, Equiv.apply_symm_apply]
    have htask_α : taskAt α = taskEnum idx := by
      dsimp only [taskAt]; rw [dite_eq_left hα_lt, hmk_idx]
    have hd : stepBF α (bfStage α) = _ := dite_eq_left hok
    have hspec := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
      (Classical.choose_spec (Classical.choose_spec (stepWitness α (bfStage α) hok)))))
    refine ⟨fun x hx ↦ ?_, fun y hy ↦ ?_⟩
    · change (bfStage τ).xMap idx = x
      rw [hcoh.1, hbf_succ α, hd]; dsimp only; rw [hopt_top]
      exact hspec.1 x (htask_α.trans hx)
    · change (bfStage τ).yMap idx = y
      rw [hcoh.2, hbf_succ α, hd]; dsimp only; rw [hopt_top]
      exact hspec.2.1 y (htask_α.trans hy)
  let toUltA : τ.ToType → UnitBall (CStarUltrapower ω A) := fun idx ↦ unitBallUlt ω (xPair idx)
  let toUltB : τ.ToType → UnitBall (CStarUltrapower ω B) := fun idx ↦ unitBallUlt ω (yPair idx)
  have heval_eq : ∀ {n : ℕ} (φ : CStarFormula n) (ρ : Fin n → τ.ToType),
      φ.eval (CStarUltrapower ω A) (fun k ↦ (toUltA (ρ k)).1) =
        φ.eval (CStarUltrapower ω B) (fun k ↦ (toUltB (ρ k)).1) := by
    intro n φ ρ
    let xLp : Fin n → CStarLpProduct (fun _ : I ↦ A) := fun k ↦
      CStarLpProduct.ofFun (fun i ↦ (xPair (ρ k) i).1) ⟨1, fun i ↦ (xPair (ρ k) i).2⟩
    let yLp : Fin n → CStarLpProduct (fun _ : I ↦ B) := fun k ↦
      CStarLpProduct.ofFun (fun i ↦ (yPair (ρ k) i).1) ⟨1, fun i ↦ (yPair (ρ k) i).2⟩
    have ht_sub := (φ.tendsto_eval_cstarUltraproduct ω (fun _ : I ↦ A) xLp
      (fun k i ↦ (xPair (ρ k) i).2)).sub (φ.tendsto_eval_cstarUltraproduct ω (fun _ : I ↦ B) yLp
      (fun k i ↦ (yPair (ρ k) i).2))
    have ht_zero : Tendsto (fun i : I ↦
        φ.eval A (fun k ↦ xLp k i) - φ.eval B (fun k ↦ yLp k i)) (ω : Filter I) (𝓝 0) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
      filter_upwards [hω_le (hτ_inv.2.2.2.2 n φ ρ m)] with i hi
      rw [Real.dist_eq, sub_zero]
      exact hi.trans hm
    exact sub_eq_zero.mp (tendsto_nhds_unique ht_sub ht_zero)
  have hnorm_term : ∀ {n : ℕ} (t : CStarTerm n) (ρ : Fin n → τ.ToType),
      ‖t.eval (CStarUltrapower ω B) (fun k ↦ (toUltB (ρ k)).1)‖ =
        ‖t.eval (CStarUltrapower ω A) (fun k ↦ (toUltA (ρ k)).1)‖ := fun t ρ ↦
    (heval_eq (.norm t) ρ).symm
  have hsurjA : Function.Surjective toUltA := fun q ↦ by
    obtain ⟨x₀, hx₀_mk, hx₀_norm⟩ := CStarUltraproduct.exists_rep_norm_le_one q.2
    let x : I → UnitBall A := fun i ↦ ⟨x₀ i, hx₀_norm i⟩
    let idx : τ.ToType := taskEnum.symm (Sum.inl x)
    have hx_eq : xPair idx = x := (htask_match idx).1 x (taskEnum.apply_symm_apply (Sum.inl x))
    refine ⟨idx, Subtype.ext ?_⟩
    have hLp : CStarLpProduct.ofFun (fun i ↦ (xPair idx i).1) ⟨1, fun i ↦ (xPair idx i).2⟩ = x₀ :=
      by ext i; change (xPair idx i).1 = x₀ i; rw [hx_eq]
    dsimp only [toUltA, unitBallUlt]; rw [hLp, hx₀_mk]
  have hsurjB : Function.Surjective toUltB := fun q ↦ by
    obtain ⟨y₀, hy₀_mk, hy₀_norm⟩ := CStarUltraproduct.exists_rep_norm_le_one q.2
    let y : I → UnitBall B := fun i ↦ ⟨y₀ i, hy₀_norm i⟩
    let idx : τ.ToType := taskEnum.symm (Sum.inr y)
    have hy_eq : yPair idx = y := (htask_match idx).2 y (taskEnum.apply_symm_apply (Sum.inr y))
    refine ⟨idx, Subtype.ext ?_⟩
    have hLp : CStarLpProduct.ofFun (fun i ↦ (yPair idx i).1) ⟨1, fun i ↦ (yPair idx i).2⟩ = y₀ :=
      by ext i; change (yPair idx i).1 = y₀ i; rw [hy_eq]
    dsimp only [toUltB, unitBallUlt]; rw [hLp, hy₀_mk]
  have heq_iff : ∀ idx₁ idx₂ : τ.ToType,
      toUltA idx₁ = toUltA idx₂ ↔ toUltB idx₁ = toUltB idx₂ := fun idx₁ idx₂ ↦ by
    have h := hnorm_term (.add (.var 0) (.neg (.var 1))) ![idx₁, idx₂]
    simp only [CStarTerm.eval_add, CStarTerm.eval_var, CStarTerm.eval_neg,
      Matrix.cons_val_zero, Matrix.cons_val_one, ← sub_eq_add_neg] at h
    rw [Subtype.ext_iff, Subtype.ext_iff, ← sub_eq_zero (a := (toUltA idx₁).1),
      ← norm_eq_zero, ← h, norm_eq_zero, sub_eq_zero]
  choose secA hsecA using hsurjA
  choose secB hsecB using hsurjB
  let F_ball : UnitBall (CStarUltrapower ω A) ≃ UnitBall (CStarUltrapower ω B) :=
    { toFun := fun q ↦ toUltB (secA q)
      invFun := fun q' ↦ toUltA (secB q')
      left_inv := fun q ↦ by
        have hB : toUltB (secB (toUltB (secA q))) = toUltB (secA q) := hsecB _
        exact ((heq_iff _ _).mpr hB).trans (hsecA q)
      right_inv := fun q' ↦ by
        have hA : toUltA (secA (toUltA (secB q'))) = toUltA (secB q') := hsecA _
        exact ((heq_iff _ _).mp hA).trans (hsecB q') }
  have hF_ball_term : ∀ {n : ℕ} (t : CStarTerm n) (ρ : Fin n → UnitBall (CStarUltrapower ω A)),
      ‖t.eval (CStarUltrapower ω B) (fun k ↦ (F_ball (ρ k)).1)‖ =
        ‖t.eval (CStarUltrapower ω A) (fun k ↦ (ρ k).1)‖ := by
    intro n t ρ
    have hρ : (fun k ↦ (ρ k).1) = fun k ↦ (toUltA (secA (ρ k))).1 := by
      ext k; exact congrArg Subtype.val (hsecA (ρ k)).symm
    rw [hρ]
    exact hnorm_term t (fun k ↦ secA (ρ k))
  exact ⟨I, ω, ⟨starAlgEquivOfUnitBallEquiv F_ball hF_ball_term⟩⟩

end CStarAlgebra

end BackAndForth

public section

namespace CStarAlgebra

universe u

/-! ### 1. Base cases and sharpness witness (under standard Lean axioms) -/

section StandardLeanAxioms

/-- Every unital $C^*$-algebra `A` admits unital $*$-isomorphic ultrapowers with itself over
`PUnit`. -/
theorem exists_cstarUltrapower_starAlgEquiv_self {A : Type u} [CStarAlgebra A] :
    ∃ (I : Type u) (ω : Ultrafilter I),
      Nonempty (CStarUltrapower ω A ≃⋆ₐ[ℂ] CStarUltrapower ω A) :=
  ⟨PUnit.{u + 1}, default, ⟨StarAlgEquiv.refl ℂ _⟩⟩

/-- Any two unital $*$-isomorphic unital $C^*$-algebras in `Type u` admit unital $*$-isomorphic
ultrapowers over a principal ultrafilter on `PUnit`. -/
theorem exists_cstarUltrapower_starAlgEquiv_of_starAlgEquiv
    {A B : Type u} [CStarAlgebra A] [CStarAlgebra B] (e : A ≃⋆ₐ[ℂ] B) :
    ∃ (I : Type u) (ω : Ultrafilter I),
      Nonempty (CStarUltrapower ω A ≃⋆ₐ[ℂ] CStarUltrapower ω B) := by
  let ω : Ultrafilter PUnit.{u + 1} := pure PUnit.unit
  let eA : CStarUltrapower ω A ≃⋆ₐ[ℂ] A := CStarUltraproduct.principalEquiv PUnit.unit
  let eB : CStarUltrapower ω B ≃⋆ₐ[ℂ] B := CStarUltraproduct.principalEquiv PUnit.unit
  exact ⟨PUnit.{u + 1}, ω, ⟨(eA.trans e).trans eB.symm⟩⟩

/-- Sharpness of the elementary-equivalence hypothesis in the continuous Keisler–Shelah theorem:
$\mathbb{C}$ and $M_2(\mathbb{C})$ do not admit unital $*$-isomorphic $C^*$-ultrapowers. -/
theorem not_exists_cstarUltrapower_starAlgEquiv_complex_cstarMatrix_two :
    ¬ ∃ (I : Type) (ω : Ultrafilter I),
      Nonempty
        (CStarUltrapower ω ℂ ≃⋆ₐ[ℂ] CStarUltrapower ω (CStarMatrix (Fin 2) (Fin 2) ℂ)) := by
  rintro ⟨_, _, ⟨e⟩⟩
  exact not_elementarilyEquivalent_complex_cstarMatrix_two
    (elementarilyEquivalent_of_cstarUltrapower_starAlgEquiv e)

end StandardLeanAxioms

/-! ### 2. Continuous Keisler–Shelah isomorphism theorem -/

section KeislerShelahTheorem

/-- **Continuous Keisler–Shelah Isomorphism Theorem** (Shelah 1971; Stern 1978; Ben
Yaacov–Berenstein–Henson–Usvyatsov 2008, Theorem 5.7): if two unital $C^*$-algebras `A` and `B` in
the same universe `Type u` are elementarily equivalent in the continuous first-order logic of unital
$C^*$-algebras, then there exist an index type `I : Type u` and an ultrafilter `ω` on `I` such that
the $C^*$-ultrapowers $A^\omega$ and $B^\omega$ are unitally $*$-isomorphic.

Under standard Lean axioms, Shelah's `< shelahMu θ`-consistent function family construction on an
index carrier of cardinality at most $2^\theta$ (where
$\theta = \max(\aleph_0, |A|, |B|, |\mathrm{Formulas}|)$) combined with transfinite back-and-forth
metric type realization produces a unital $*$-isomorphism between $A^\omega$ and $B^\omega$. -/
theorem exists_cstarUltrapower_starAlgEquiv_of_elementarilyEquivalent
    {A B : Type u} [CStarAlgebra A] [CStarAlgebra B] (hAB : ElementarilyEquivalent A B) :
    ∃ (I : Type u) (ω : Ultrafilter I),
      Nonempty (CStarUltrapower ω A ≃⋆ₐ[ℂ] CStarUltrapower ω B) :=
  exists_ultrapower_starAlgEquiv_aux hAB

end KeislerShelahTheorem

/-! ### 3. Ultrapower equivalence and semantic axiomatizability -/

section Corollaries

/-- Two unital $C^*$-algebras in `Type u` are elementarily equivalent if and only if they have
unitally $*$-isomorphic $C^*$-ultrapowers. -/
theorem cstarUltrapower_starAlgEquiv_iff_elementarilyEquivalent
    {A B : Type u} [CStarAlgebra A] [CStarAlgebra B] :
    ElementarilyEquivalent A B ↔
      ∃ (I : Type u) (ω : Ultrafilter I),
        Nonempty (CStarUltrapower ω A ≃⋆ₐ[ℂ] CStarUltrapower ω B) :=
  ⟨exists_cstarUltrapower_starAlgEquiv_of_elementarilyEquivalent, fun ⟨_, _, ⟨e⟩⟩ ↦
    elementarilyEquivalent_of_cstarUltrapower_starAlgEquiv e⟩

/-- **Semantic test for axiomatizability**: every semantically axiomatizable class of unital
$C^*$-algebras in `Type u` is syntactically axiomatizable. -/
theorem isAxiomatizableClass_of_isSemanticallyAxiomatizableClass
    {P : ∀ (A : Type u) [CStarAlgebra A], Prop}
    (hSem : IsSemanticallyAxiomatizableClass P) :
    IsAxiomatizableClass P := by
  let T : Set CStarSentence :=
    { σ : CStarSentence | ∀ (A : Type u) [CStarAlgebra A], P A → σ.eval A = 0 }
  refine ⟨T, fun B _ ↦ ⟨fun hPB σ hσ ↦ mem_cstarTheory_iff.mpr (hσ B hPB), fun hB ↦ ?_⟩⟩
  have hB' : ∀ σ : CStarSentence,
      (∀ (A : Type u) [CStarAlgebra A], P A → σ.eval A = 0) → σ.eval B = 0 :=
    fun σ hσ ↦ mem_cstarTheory_iff.mp (hB hσ)
  obtain ⟨I, ω, A, inst, hPA, hBE⟩ :=
    exists_ultraproduct_elementarilyEquivalent_of_forall_eval_eq_zero hB'
  let _ : ∀ i, CStarAlgebra (A i) := inst
  obtain ⟨J, μ, ⟨e⟩⟩ := exists_cstarUltrapower_starAlgEquiv_of_elementarilyEquivalent hBE
  have hC : P (CStarUltraproduct ω A) := hSem.cstarUltraproduct ω A hPA
  have hCμ : P (CStarUltrapower μ (CStarUltraproduct ω A)) :=
    hSem.cstarUltraproduct μ (fun _ : J ↦ CStarUltraproduct ω A) fun _ ↦ hC
  exact hSem.of_cstarUltrapower μ B (hSem.of_starAlgEquiv e.symm hCμ)

/-- A class of unital $C^*$-algebras in `Type u` is syntactically axiomatizable if and only if it is
semantically axiomatizable. -/
theorem isAxiomatizableClass_iff_isSemanticallyAxiomatizableClass
    {P : ∀ (A : Type u) [CStarAlgebra A], Prop} :
    IsAxiomatizableClass P ↔ IsSemanticallyAxiomatizableClass P :=
  ⟨IsAxiomatizableClass.isSemanticallyAxiomatizableClass,
    isAxiomatizableClass_of_isSemanticallyAxiomatizableClass⟩

end Corollaries

end CStarAlgebra
