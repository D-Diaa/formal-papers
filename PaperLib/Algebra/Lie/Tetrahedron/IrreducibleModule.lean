/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.Lie.Tetrahedron.Presentation

import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import TauCeti.Algebra.Lie.Sl2.RangeKer
import TauCeti.Algebra.Lie.Sl2.Weyl.Automorphism
import TauCeti.RingTheory.Nilpotent.Exp.Basic

/-!
# Finite-dimensional irreducible modules over the tetrahedron Lie algebra

This module formalizes Hartwig's structural theorem on finite-dimensional irreducible modules over
the tetrahedron Lie algebra `LieAlgebra.Tetrahedron K` (`boxtimes_K`) over any field `K` of
characteristic zero (Hartwig 2007, Theorem 3.8 and Definition 3.9):

1. **Diagonalizability and integral spectrum (`isInternal_eigenspace_gen`,
   `exists_int_of_hasEigenvalue_gen`)**: pulling back any finite-dimensional `Tetrahedron K`-
   module `V` along a face homomorphism `LieAlgebra.Tetrahedron.sl2Hom` shows that each
   defining generator `gen K r s hrs` acts diagonalizably with integer eigenvalues.
2. **Parity segregation (`sl2Hom_isSegregatedSl2`)**: using the Dolan–Grady relations to
   decompose every generator of `Tetrahedron K` into `(0, 2, -2)`-eigenvectors for
   `ad (gen K j h)`, the even-weight and odd-weight subspaces of any face `sl (Fin 2) K`-action
   are `Tetrahedron K`-Lie submodules of `V`. When `V` is irreducible, every `sl2Hom` pullback
   is segregated in the sense of `LieModule.IsSegregatedSl2`.
3. **Symmetric common integer-step spectrum and diameter (`existsUnique_diameter`, `diameter`)**:
   Weyl element conjugation `exp(e) exp(-f) exp(e)` gives spectrum symmetry `μ ↔ -μ`; together
   with primitive vectors, parity segregation, and face conjugation by `exp(e)` and `exp(-f)`,
   there is a unique natural number `d = diameter K V` (the **diameter** of `V`) such that for all
   distinct `r, s : Fin 4`, the eigenvalues of `gen K r s hrs` on `V` are precisely
   `{d - 2i | 0 ≤ i ≤ d}` (equivalently `{2i - d | 0 ≤ i ≤ d}`).
4. **Non-vacuity and sharpness witnesses over `ℚ`**: pulling back `TauCeti.Sl2Std ℚ d` along
   `LieAlgebra.Tetrahedron.evaluationHom` yields a finite-dimensional irreducible `Tetrahedron ℚ`-
   module of diameter `d` (instantiated at `d = 2`), while reducible products `Sl2Std ℚ 0 ×
   Sl2Std ℚ 2` (with eigenvalues `{0, 2, -2}` and no `±1`) and `Sl2Std ℚ 1 × Sl2Std ℚ 2` (with
   mixed parity weights) show that irreducibility is essential.

## Main declarations

* `LieModule.Tetrahedron.isInternal_eigenspace_gen`,
  `LieModule.Tetrahedron.iSup_eigenspace_gen_eq_top`,
  `LieModule.Tetrahedron.exists_int_of_hasEigenvalue_gen`,
  `LieModule.Tetrahedron.eigenspace_gen_eq_bot_of_forall_ne_intCast`.
* `LieModule.Tetrahedron.sl2Hom_isSegregatedSl2`.
* `LieModule.Tetrahedron.existsUnique_diameter`, `LieModule.Tetrahedron.diameter`,
  `LieModule.Tetrahedron.hasEigenvalue_gen_iff`,
  `LieModule.Tetrahedron.hasEigenvalue_gen_iff_two_mul_sub`,
  `LieModule.Tetrahedron.hasEigenvalue_gen`,
  `LieModule.Tetrahedron.hasEigenvalue_gen_two_mul_sub`,
  `LieModule.Tetrahedron.eigenspace_gen_ne_bot`,
  `LieModule.Tetrahedron.eigenspace_gen_eq_bot_of_not_mem`,
  `LieModule.Tetrahedron.diameter_unique`,
  `LieModule.Tetrahedron.iSup_eigenspace_gen_fin_eq_top`,
  `LieModule.Tetrahedron.iSup_eigenspace_gen_fin_two_mul_sub_eq_top`.
* `LieModule.Tetrahedron.isIrreducible_eval_sl2Std`, `LieModule.Tetrahedron.diameter_eval_sl2Std`,
  `LieModule.Tetrahedron.isIrreducible_evalTwo_sl2Std_two`,
  `LieModule.Tetrahedron.diameter_evalTwo_sl2Std_two`,
  `LieModule.Tetrahedron.not_isIrreducible_evalTwo_sl2Std_zero_prod_two`,
  `LieModule.Tetrahedron.hasEigenvalue_evalTwo_sl2Std_zero_prod_two_iff`,
  `LieModule.Tetrahedron.not_exists_diameter_evalTwo_sl2Std_one_prod_two`.

## References

* B. Hartwig, *The tetrahedron algebra and its finite-dimensional irreducible modules*, Linear
  Algebra Appl. (2007), Theorem 3.8 and Definition 3.9.
-/

public section

namespace LieModule.Tetrahedron

open LieAlgebra TauCeti

/-! ### Diagonalizability and integral weights of defining generators -/

section DiagonalizableWeights

private theorem exists_third_vertex (r s : Fin 4) : ∃ i : Fin 4, i ≠ s ∧ i ≠ r := by
  have h : ∀ a b : Fin 4, ∃ i : Fin 4, i ≠ b ∧ i ≠ a := by decide
  exact h r s

private theorem toEnd_slFinTwoBasis_two_eq_gen {K V : Type*} [Field K] [NeZero (2 : K)]
    [AddCommGroup V] [Module K V] [LieRingModule (LieAlgebra.Tetrahedron K) V]
    [LieModule K (LieAlgebra.Tetrahedron K) V] {s i r : Fin 4}
    (hsi : s ≠ i) (hir : i ≠ r) (hrs : r ≠ s) :
    let _ : LieRingModule (SpecialLinear.sl (Fin 2) K) V :=
      LieRingModule.compLieHom V (LieAlgebra.Tetrahedron.sl2Hom (K := K) s i r hsi hir hrs)
    let _ : LieModule K (SpecialLinear.sl (Fin 2) K) V :=
      LieModule.compLieHom V (LieAlgebra.Tetrahedron.sl2Hom (K := K) s i r hsi hir hrs)
    toEnd K (SpecialLinear.sl (Fin 2) K) V (slFinTwoBasis K 2) =
      toEnd K (LieAlgebra.Tetrahedron K) V (LieAlgebra.Tetrahedron.gen K r s hrs) := by
  intro _ _
  ext v
  rw [toEnd_apply_apply, LieRingModule.compLieHom_apply,
    SpecialLinear.slFinTwoBasis_two_eq_equit, LieAlgebra.Tetrahedron.sl2Hom_apply_z,
    toEnd_apply_apply]

variable {K V : Type*} [Field K] [CharZero K] [AddCommGroup V] [Module K V]
  [LieRingModule (LieAlgebra.Tetrahedron K) V] [LieModule K (LieAlgebra.Tetrahedron K) V]
  [FiniteDimensional K V]

/-- **Integral weight decomposition for every generator**: for any finite-dimensional
`LieAlgebra.Tetrahedron K`-module `V` over a field of characteristic zero, each generator
`gen K r s hrs` decomposes `V` as the internal direct sum of its integer eigenspaces. -/
theorem isInternal_eigenspace_gen {r s : Fin 4} (hrs : r ≠ s) :
    DirectSum.IsInternal (fun z : ℤ ↦
      (toEnd K (LieAlgebra.Tetrahedron K) V (LieAlgebra.Tetrahedron.gen K r s hrs)).eigenspace
        (z : K)) := by
  obtain ⟨i, his, hir⟩ := exists_third_vertex r s
  let φ := LieAlgebra.Tetrahedron.sl2Hom (K := K) s i r his.symm hir hrs
  let _ : LieRingModule (SpecialLinear.sl (Fin 2) K) V := LieRingModule.compLieHom V φ
  let _ : LieModule K (SpecialLinear.sl (Fin 2) K) V := LieModule.compLieHom V φ
  have hEq : toEnd K (SpecialLinear.sl (Fin 2) K) V (slFinTwoBasis K 2) =
      toEnd K (LieAlgebra.Tetrahedron K) V (LieAlgebra.Tetrahedron.gen K r s hrs) :=
    toEnd_slFinTwoBasis_two_eq_gen his.symm hir hrs
  simpa only [hEq] using
    (isInternal_eigenspace_toEnd_intCast_slFinTwo (K := K) (M := V))

/-- **Diagonalizability at integer weights**: the integer eigenspaces of `gen K r s hrs` span
any finite-dimensional `LieAlgebra.Tetrahedron K`-module `V` over a field of char zero. -/
theorem iSup_eigenspace_gen_eq_top {r s : Fin 4} (hrs : r ≠ s) :
    ⨆ z : ℤ,
      (toEnd K (LieAlgebra.Tetrahedron K) V (LieAlgebra.Tetrahedron.gen K r s hrs)).eigenspace
        (z : K) = ⊤ :=
  (isInternal_eigenspace_gen (K := K) (V := V) hrs).submodule_iSup_eq_top

/-- **Integer spectrum**: every eigenvalue of `gen K r s hrs` on a finite-dimensional
`LieAlgebra.Tetrahedron K`-module over a field of characteristic zero is an integer `(z : K)`. -/
theorem exists_int_of_hasEigenvalue_gen {r s : Fin 4} (hrs : r ≠ s) {μ : K}
    (hμ : (toEnd K (LieAlgebra.Tetrahedron K) V
      (LieAlgebra.Tetrahedron.gen K r s hrs)).HasEigenvalue μ) :
    ∃ z : ℤ, μ = (z : K) := by
  obtain ⟨i, his, hir⟩ := exists_third_vertex r s
  let φ := LieAlgebra.Tetrahedron.sl2Hom (K := K) s i r his.symm hir hrs
  let _ : LieRingModule (SpecialLinear.sl (Fin 2) K) V := LieRingModule.compLieHom V φ
  let _ : LieModule K (SpecialLinear.sl (Fin 2) K) V := LieModule.compLieHom V φ
  have hEq : toEnd K (SpecialLinear.sl (Fin 2) K) V (slFinTwoBasis K 2) =
      toEnd K (LieAlgebra.Tetrahedron K) V (LieAlgebra.Tetrahedron.gen K r s hrs) :=
    toEnd_slFinTwoBasis_two_eq_gen his.symm hir hrs
  rw [← hEq] at hμ
  exact exists_int_of_hasEigenvalue_slFinTwo hμ

/-- Every eigenspace of `gen K r s hrs` at a non-integer scalar is trivial. -/
theorem eigenspace_gen_eq_bot_of_forall_ne_intCast {r s : Fin 4} (hrs : r ≠ s) {μ : K}
    (hμ : ∀ z : ℤ, μ ≠ (z : K)) :
    (toEnd K (LieAlgebra.Tetrahedron K) V (LieAlgebra.Tetrahedron.gen K r s hrs)).eigenspace μ =
      ⊥ := by
  by_contra hbot
  obtain ⟨z, hz⟩ :=
    exists_int_of_hasEigenvalue_gen (K := K) (V := V) hrs (Module.End.hasEigenvalue_iff.2 hbot)
  exact hμ z hz

end DiagonalizableWeights

/-! ### Dolan–Grady weight decomposition and parity segregation -/

section ParitySegregation

private theorem exists_dg_decomp_of_dolanGrady {K L : Type*} [Field K] [CharZero K]
    [LieRing L] [LieAlgebra K L] {Z y : L}
    (hdg : ⁅Z, ⁅Z, ⁅Z, y⁆⁆⁆ = (4 : K) • ⁅Z, y⁆) :
    ∃ u₀ u₂ um₂ : L,
      y = u₀ + u₂ + um₂ ∧
      ⁅Z, u₀⁆ = 0 ∧
      ⁅Z, u₂⁆ = (2 : K) • u₂ ∧
      ⁅Z, um₂⁆ = -((2 : K) • um₂) := by
  refine ⟨y - (4 : K)⁻¹ • ⁅Z, ⁅Z, y⁆⁆,
    (8 : K)⁻¹ • (⁅Z, ⁅Z, y⁆⁆ + (2 : K) • ⁅Z, y⁆),
    (8 : K)⁻¹ • (⁅Z, ⁅Z, y⁆⁆ - (2 : K) • ⁅Z, y⁆), ?_, ?_, ?_, ?_⟩
  · symm
    calc (y - (4 : K)⁻¹ • ⁅Z, ⁅Z, y⁆⁆) +
          (8 : K)⁻¹ • (⁅Z, ⁅Z, y⁆⁆ + (2 : K) • ⁅Z, y⁆) +
          (8 : K)⁻¹ • (⁅Z, ⁅Z, y⁆⁆ - (2 : K) • ⁅Z, y⁆)
        = y + ((8 : K)⁻¹ + (8 : K)⁻¹ - (4 : K)⁻¹) • ⁅Z, ⁅Z, y⁆⁆ +
            ((8 : K)⁻¹ * 2 - (8 : K)⁻¹ * 2) • ⁅Z, y⁆ := by module
      _ = y := by
          have h1 : (8 : K)⁻¹ + (8 : K)⁻¹ - (4 : K)⁻¹ = 0 := by norm_num
          have h2 : (8 : K)⁻¹ * (2 : K) - (8 : K)⁻¹ * 2 = 0 := by norm_num
          rw [h1, h2, zero_smul, zero_smul, add_zero, add_zero]
  · rw [lie_sub, lie_smul, hdg, smul_smul, inv_mul_cancel₀ (by norm_num), one_smul, sub_self]
  · rw [lie_smul, lie_add, lie_smul, hdg]
    simp only [smul_add, smul_smul]
    have h4 : (8 : K)⁻¹ * (4 : K) = 2 * ((8 : K)⁻¹ * 2) := by norm_num
    have h2 : (8 : K)⁻¹ * (2 : K) = 2 * (8 : K)⁻¹ := by norm_num
    rw [h4, h2]
    module
  · rw [lie_smul, lie_sub, lie_smul, hdg]
    simp only [smul_sub, smul_smul]
    have h4 : (8 : K)⁻¹ * (4 : K) = 2 * ((8 : K)⁻¹ * 2) := by norm_num
    have h2 : (8 : K)⁻¹ * (2 : K) = 2 * (8 : K)⁻¹ := by norm_num
    rw [h4, h2]
    module

private theorem exists_dg_decomp_gen {K : Type*} [Field K] [CharZero K]
    {j h r s : Fin 4} (hjh : j ≠ h) (hrs : r ≠ s) :
    ∃ u₀ u₂ um₂ : LieAlgebra.Tetrahedron K,
      LieAlgebra.Tetrahedron.gen K r s hrs = u₀ + u₂ + um₂ ∧
      ⁅LieAlgebra.Tetrahedron.gen K j h hjh, u₀⁆ = 0 ∧
      ⁅LieAlgebra.Tetrahedron.gen K j h hjh, u₂⁆ = (2 : K) • u₂ ∧
      ⁅LieAlgebra.Tetrahedron.gen K j h hjh, um₂⁆ = -((2 : K) • um₂) := by
  let Z := LieAlgebra.Tetrahedron.gen K j h hjh
  by_cases hrj : r = j
  · subst hrj
    by_cases hsh : s = h
    · subst hsh
      refine ⟨Z, 0, 0, by simp [Z], lie_self Z, by simp, by simp⟩
    · have hsj : s ≠ r := hrs.symm
      refine ⟨Z, 0, -(LieAlgebra.Tetrahedron.gen K s r hsj + Z), ?_, lie_self Z, by simp, ?_⟩
      · rw [LieAlgebra.Tetrahedron.gen_swap hrs]
        module
      · have hbr : ⁅Z, LieAlgebra.Tetrahedron.gen K s r hsj⁆ =
            -(2 : K) • LieAlgebra.Tetrahedron.gen K s r hsj - (2 : K) • Z := by
          rw [← lie_skew, LieAlgebra.Tetrahedron.lie_gen_gen_smul hsj hjh hsh]
          module
        rw [lie_neg, lie_add, lie_self, add_zero, hbr]
        module
  · by_cases hrh : r = h
    · subst hrh
      by_cases hsj : s = j
      · subst hsj
        refine ⟨-Z, 0, 0, by simp [Z, LieAlgebra.Tetrahedron.gen_swap hjh],
          by rw [lie_neg, lie_self, neg_zero], by simp, by simp⟩
      · refine ⟨-Z, LieAlgebra.Tetrahedron.gen K r s hrs + Z, 0, ?_,
          by rw [lie_neg, lie_self, neg_zero], ?_, by simp⟩
        · simp [Z]
        · rw [lie_add, lie_self, add_zero,
            LieAlgebra.Tetrahedron.lie_gen_gen_smul hjh hrs (Ne.symm hsj)]
          module
    · by_cases hsj : s = j
      · subst hsj
        refine ⟨-Z, 0, LieAlgebra.Tetrahedron.gen K r s hrs + Z, ?_,
          by rw [lie_neg, lie_self, neg_zero], by simp, ?_⟩
        · simp [Z]
        · have hbr : ⁅Z, LieAlgebra.Tetrahedron.gen K r s hrs⁆ =
              -(2 : K) • LieAlgebra.Tetrahedron.gen K r s hrs - (2 : K) • Z := by
            rw [← lie_skew, LieAlgebra.Tetrahedron.lie_gen_gen_smul hrs hjh hrh]
            module
          rw [lie_add, lie_self, add_zero, hbr]
          module
      · by_cases hsh : s = h
        · subst hsh
          refine ⟨Z, -(LieAlgebra.Tetrahedron.gen K s r hrs.symm + Z), 0, ?_,
            lie_self Z, ?_, by simp⟩
          · rw [LieAlgebra.Tetrahedron.gen_swap hrs]
            module
          · rw [lie_neg, lie_add, lie_self, add_zero,
              LieAlgebra.Tetrahedron.lie_gen_gen_smul hjh hrs.symm (Ne.symm hrj)]
            module
        · exact exists_dg_decomp_of_dolanGrady
            (LieAlgebra.Tetrahedron.dolanGrady_gen_smul hjh (Ne.symm hrj) (Ne.symm hsj)
              (Ne.symm hrh) (Ne.symm hsh) hrs)

private theorem lie_mem_eigenspace_of_lie_eq_smul {K L V : Type*} [CommRing K] [LieRing L]
    [LieAlgebra K L] [AddCommGroup V] [Module K V] [LieRingModule L V] [LieModule K L V]
    {Z u : L} {c μ : K} {v : V} (hu : ⁅Z, u⁆ = c • u)
    (hv : v ∈ (toEnd K L V Z).eigenspace μ) :
    ⁅u, v⁆ ∈ (toEnd K L V Z).eigenspace (μ + c) := by
  rw [Module.End.mem_eigenspace_iff, toEnd_apply_apply] at hv ⊢
  rw [leibniz_lie Z u v, hu, hv, smul_lie, lie_smul, add_smul, add_comm]

private noncomputable def paritySubmodule {K V : Type*} [CommRing K] [AddCommGroup V] [Module K V]
    [LieRingModule (LieAlgebra.Tetrahedron K) V] [LieModule K (LieAlgebra.Tetrahedron K) V]
    {j h : Fin 4} (hjh : j ≠ h) (r : ℤ) : Submodule K V :=
  ⨆ k : ℤ,
    (toEnd K (LieAlgebra.Tetrahedron K) V (LieAlgebra.Tetrahedron.gen K j h hjh)).eigenspace
      ((2 * k + r : ℤ) : K)

private theorem lie_mem_paritySubmodule {K V : Type*} [Field K] [CharZero K] [AddCommGroup V]
    [Module K V] [LieRingModule (LieAlgebra.Tetrahedron K) V]
    [LieModule K (LieAlgebra.Tetrahedron K) V] {j h : Fin 4} (hjh : j ≠ h) (r : ℤ)
    (x : LieAlgebra.Tetrahedron K) {v : V} (hv : v ∈ paritySubmodule (K := K) hjh r) :
    ⁅x, v⁆ ∈ paritySubmodule (K := K) hjh r := by
  let S := paritySubmodule (K := K) (V := V) hjh r
  let Z := LieAlgebra.Tetrahedron.gen K j h hjh
  let Lstab : LieSubalgebra K (LieAlgebra.Tetrahedron K) :=
    { carrier := { y : LieAlgebra.Tetrahedron K | ∀ w ∈ S, ⁅y, w⁆ ∈ S }
      zero_mem' := fun w _ ↦ by rw [zero_lie]; exact S.zero_mem
      add_mem' := fun hx hy w hw ↦ by rw [add_lie]; exact S.add_mem (hx w hw) (hy w hw)
      smul_mem' := fun c _ hx w hw ↦ by rw [smul_lie]; exact S.smul_mem c (hx w hw)
      lie_mem' := fun hx hy w hw ↦ by
        rw [lie_lie]
        exact S.sub_mem (hx _ (hy w hw)) (hy _ (hx w hw)) }
  have hgen : ∀ (a b : Fin 4) (hab : a ≠ b),
      LieAlgebra.Tetrahedron.gen K a b hab ∈ Lstab := by
    intro a b hab
    obtain ⟨u₀, u₂, um₂, heq, hu₀, hu₂, hum₂⟩ := exists_dg_decomp_gen (K := K) hjh hab
    have hmem : ∀ {u : LieAlgebra.Tetrahedron K} {d : ℤ},
        ⁅Z, u⁆ = (d : K) • u → Even d → ∀ w ∈ S, ⁅u, w⁆ ∈ S := by
      intro u d hu ⟨m, hm⟩ w hw
      have hw' : w ∈ S.comap (toEnd K (LieAlgebra.Tetrahedron K) V u) := by
        refine (iSup_le fun k ↦ Submodule.map_le_iff_le_comap.mp ?_) hw
        rintro _ ⟨z, hz, rfl⟩
        refine Submodule.mem_iSup_of_mem (k + m) ?_
        have hlie := lie_mem_eigenspace_of_lie_eq_smul hu hz
        simpa only [toEnd_apply_apply,
          show ((2 * k + r : ℤ) : K) + (d : K) = ((2 * (k + m) + r : ℤ) : K) by
            have hd : (d : K) = ((2 * m : ℤ) : K) := by
              rw [hm]; push_cast; ring
            rw [hd]; push_cast; ring] using hlie
      exact hw'
    intro w hw
    rw [heq, add_lie, add_lie]
    refine S.add_mem (S.add_mem ?_ ?_) ?_
    · exact hmem (d := 0) (by simpa using hu₀) ⟨0, rfl⟩ w hw
    · exact hmem (d := 2) (by simpa using hu₂) ⟨1, rfl⟩ w hw
    · exact hmem (d := -2) (by simpa using hum₂) ⟨-1, by ring⟩ w hw
  have htop : Lstab = ⊤ := by
    refine eq_top_iff.2 ?_
    rw [← LieAlgebra.Tetrahedron.lieSpan_range_gen_eq_top K, LieSubalgebra.lieSpan_le]
    rintro _ ⟨p, rfl⟩
    exact hgen p.1.1 p.1.2 p.2
  have hx : x ∈ Lstab := htop ▸ trivial
  exact hx v hv

private theorem sl2EvenSubmodule_toSubmodule_eq_paritySubmodule {K V : Type*} [Field K]
    [NeZero (2 : K)] [AddCommGroup V] [Module K V]
    [LieRingModule (LieAlgebra.Tetrahedron K) V] [LieModule K (LieAlgebra.Tetrahedron K) V]
    {h i j : Fin 4} (hhi : h ≠ i) (hij : i ≠ j) (hjh : j ≠ h) :
    let _ : LieRingModule (SpecialLinear.sl (Fin 2) K) V :=
      LieRingModule.compLieHom V (LieAlgebra.Tetrahedron.sl2Hom (K := K) h i j hhi hij hjh)
    let _ : LieModule K (SpecialLinear.sl (Fin 2) K) V :=
      LieModule.compLieHom V (LieAlgebra.Tetrahedron.sl2Hom (K := K) h i j hhi hij hjh)
    (sl2EvenSubmodule K V).toSubmodule = paritySubmodule (K := K) hjh 0 := by
  intro _ _
  rw [sl2EvenSubmodule_toSubmodule]
  have hEq : toEnd K (SpecialLinear.sl (Fin 2) K) V (slFinTwoBasis K 2) =
      toEnd K (LieAlgebra.Tetrahedron K) V (LieAlgebra.Tetrahedron.gen K j h hjh) :=
    toEnd_slFinTwoBasis_two_eq_gen hhi hij hjh
  simp only [hEq, paritySubmodule, add_zero]

/-- **Parity segregation for face `sl₂`-pullbacks** (Hartwig 2007): pulling back a
finite-dimensional irreducible `LieAlgebra.Tetrahedron K`-module `V` (over a field `K` of
characteristic zero) along any face homomorphism `LieAlgebra.Tetrahedron.sl2Hom` yields a
segregated `SpecialLinear.sl (Fin 2) K`-module in the sense of `LieModule.IsSegregatedSl2`. -/
theorem sl2Hom_isSegregatedSl2 {K V : Type*} [Field K] [CharZero K] [AddCommGroup V] [Module K V]
    [LieRingModule (LieAlgebra.Tetrahedron K) V] [LieModule K (LieAlgebra.Tetrahedron K) V]
    [FiniteDimensional K V] [IsIrreducible K (LieAlgebra.Tetrahedron K) V]
    {h i j : Fin 4} (hhi : h ≠ i) (hij : i ≠ j) (hjh : j ≠ h) :
    let _ : LieRingModule (SpecialLinear.sl (Fin 2) K) V :=
      LieRingModule.compLieHom V (LieAlgebra.Tetrahedron.sl2Hom (K := K) h i j hhi hij hjh)
    let _ : LieModule K (SpecialLinear.sl (Fin 2) K) V :=
      LieModule.compLieHom V (LieAlgebra.Tetrahedron.sl2Hom (K := K) h i j hhi hij hjh)
    IsSegregatedSl2 K V := by
  intro _ _
  have hnontriv : Nontrivial V := nontrivial_of_isIrreducible K (LieAlgebra.Tetrahedron K) V
  refine (isSegregatedSl2_iff K V).mpr ⟨?_, hnontriv⟩
  let E : LieSubmodule K (LieAlgebra.Tetrahedron K) V :=
    { paritySubmodule (K := K) hjh 0 with
      lie_mem := fun {x _} hv ↦ lie_mem_paritySubmodule hjh 0 x hv }
  have heq : (sl2EvenSubmodule K V).toSubmodule = E.toSubmodule :=
    sl2EvenSubmodule_toSubmodule_eq_paritySubmodule hhi hij hjh
  rcases IsSimpleOrder.eq_bot_or_eq_top E with hbot | htop
  · right
    have heven_bot : sl2EvenSubmodule K V = ⊥ := by
      rw [← LieSubmodule.toSubmodule_eq_bot, heq, hbot, LieSubmodule.bot_toSubmodule]
    have hcompl := isCompl_sl2EvenSubmodule_sl2OddSubmodule (K := K) (V := V)
    have hsup := hcompl.sup_eq_top
    rwa [heven_bot, bot_sup_eq] at hsup
  · left
    rw [← LieSubmodule.toSubmodule_eq_top, heq, htop, LieSubmodule.top_toSubmodule]

end ParitySegregation

/-! ### Common symmetric integer-step spectrum and diameter (Theorem 3.8 & Definition 3.9) -/

section SpectrumAndDiameter

private theorem hasEigenvalue_conj_unit {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {T₁ T₂ : Module.End K V} (u : (Module.End K V)ˣ)
    (hconj : (u : Module.End K V) * T₁ * ((u⁻¹ : (Module.End K V)ˣ) : Module.End K V) = T₂)
    (μ : K) :
    T₂.HasEigenvalue μ ↔ T₁.HasEigenvalue μ := by
  have helper : ∀ {A B : Module.End K V} (g : (Module.End K V)ˣ),
      (g : Module.End K V) * A * ((g⁻¹ : (Module.End K V)ˣ) : Module.End K V) = B →
      A.HasEigenvalue μ → B.HasEigenvalue μ := by
    intro A B g hg hA
    obtain ⟨v, hv, hv0⟩ := hA.exists_hasEigenvector
    have hv' : B ((g : Module.End K V) v) = μ • ((g : Module.End K V) v) := by
      calc B ((g : Module.End K V) v)
          = ((g : Module.End K V) * A * ((g⁻¹ : (Module.End K V)ˣ) : Module.End K V))
              ((g : Module.End K V) v) := by rw [hg]
        _ = (g : Module.End K V) (A (((g⁻¹ : (Module.End K V)ˣ) : Module.End K V)
              ((g : Module.End K V) v))) := by
              simp only [mul_apply_eq_comp]
        _ = (g : Module.End K V) (A (((g⁻¹ * g : (Module.End K V)ˣ) : Module.End K V) v)) := by
              rw [Units.val_mul, mul_apply_eq_comp]
        _ = (g : Module.End K V) (A v) := by simp [one_apply_eq_self]
        _ = (g : Module.End K V) (μ • v) := by
              rw [show A v = μ • v from Module.End.mem_eigenspace_iff.mp hv]
        _ = μ • ((g : Module.End K V) v) := map_smul _ μ v
    have hne : (g : Module.End K V) v ≠ 0 := by
      intro h0
      apply hv0
      calc v = (((g⁻¹ * g : (Module.End K V)ˣ) : Module.End K V) v) := by
              simp [one_apply_eq_self]
        _ = ((g⁻¹ : (Module.End K V)ˣ) : Module.End K V) ((g : Module.End K V) v) := by
              rw [Units.val_mul, mul_apply_eq_comp]
        _ = 0 := by rw [h0, map_zero]
    exact Module.End.hasEigenvalue_of_hasEigenvector ⟨Module.End.mem_eigenspace_iff.mpr hv', hne⟩
  refine ⟨fun hT₂ ↦ helper u⁻¹ ?_ hT₂, fun hT₁ ↦ helper u hconj hT₁⟩
  calc ((u⁻¹ : (Module.End K V)ˣ) : Module.End K V) * T₂ *
        ((((u⁻¹)⁻¹ : (Module.End K V)ˣ) : Module.End K V))
      = ((u⁻¹ : (Module.End K V)ˣ) : Module.End K V) *
          ((u : Module.End K V) * T₁ * ((u⁻¹ : (Module.End K V)ˣ) : Module.End K V)) *
          (u : Module.End K V) := by rw [hconj, inv_inv]
    _ = (((u⁻¹ * u : (Module.End K V)ˣ) : Module.End K V)) * T₁ *
          (((u⁻¹ * u : (Module.End K V)ˣ) : Module.End K V)) := by
          simp only [Units.val_mul, mul_assoc]
    _ = T₁ := by simp

private theorem hasEigenvalue_neg_iff {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (T : Module.End K V) (μ : K) :
    (-T).HasEigenvalue μ ↔ T.HasEigenvalue (-μ) := by
  have heig : (-T).eigenspace μ = T.eigenspace (-μ) := by
    ext v
    simp only [Module.End.mem_eigenspace_iff, LinearMap.neg_apply, neg_smul, neg_eq_iff_eq_neg]
  simp only [Module.End.hasEigenvalue_iff, heig]

attribute [local instance 100] LieRing.ofAssociativeRing in
private theorem weyl_symm_and_face_conj {K V : Type*} [Field K] [CharZero K]
    [AddCommGroup V] [Module K V] [LieRingModule (LieAlgebra.Tetrahedron K) V]
    [LieModule K (LieAlgebra.Tetrahedron K) V] [FiniteDimensional K V]
    {h i j : Fin 4} (hhi : h ≠ i) (hij : i ≠ j) (hjh : j ≠ h) (μ : K) :
    ((toEnd K (LieAlgebra.Tetrahedron K) V
        (LieAlgebra.Tetrahedron.gen K j h hjh)).HasEigenvalue (-μ) ↔
      (toEnd K (LieAlgebra.Tetrahedron K) V
        (LieAlgebra.Tetrahedron.gen K j h hjh)).HasEigenvalue μ) ∧
    ((toEnd K (LieAlgebra.Tetrahedron K) V
        (LieAlgebra.Tetrahedron.gen K h i hhi)).HasEigenvalue (-μ) ↔
      (toEnd K (LieAlgebra.Tetrahedron K) V
        (LieAlgebra.Tetrahedron.gen K j h hjh)).HasEigenvalue μ) ∧
    ((toEnd K (LieAlgebra.Tetrahedron K) V
        (LieAlgebra.Tetrahedron.gen K i j hij)).HasEigenvalue (-μ) ↔
      (toEnd K (LieAlgebra.Tetrahedron K) V
        (LieAlgebra.Tetrahedron.gen K j h hjh)).HasEigenvalue μ) := by
  let φ := LieAlgebra.Tetrahedron.sl2Hom (K := K) h i j hhi hij hjh
  let _ : LieRingModule (SpecialLinear.sl (Fin 2) K) V := LieRingModule.compLieHom V φ
  let _ : LieModule K (SpecialLinear.sl (Fin 2) K) V := LieModule.compLieHom V φ
  let t := isSl2Triple_single (R := K) (zero_ne_one : (0 : Fin 2) ≠ 1)
  let ρ : SpecialLinear.sl (Fin 2) K →ₗ⁅K⁆ Module.End K V :=
    toEnd K (SpecialLinear.sl (Fin 2) K) V
  let _ : Algebra ℚ (Module.End K V) := Algebra.compHom (Module.End K V) (algebraMap ℚ K)
  let E : Module.End K V := ρ (slFinTwoBasis K 0)
  let F : Module.End K V := ρ (slFinTwoBasis K 1)
  let H : Module.End K V := ρ (slFinTwoBasis K 2)
  have hH_eq : H = toEnd K (LieAlgebra.Tetrahedron K) V
      (LieAlgebra.Tetrahedron.gen K j h hjh) :=
    toEnd_slFinTwoBasis_two_eq_gen hhi hij hjh
  have hX_eq : ρ (SpecialLinear.slFinTwoEquitX K) =
      toEnd K (LieAlgebra.Tetrahedron K) V (LieAlgebra.Tetrahedron.gen K h i hhi) := by
    ext v; simp [ρ, toEnd_apply_apply, LieRingModule.compLieHom_apply, φ]
  have hY_eq : ρ (SpecialLinear.slFinTwoEquitY K) =
      toEnd K (LieAlgebra.Tetrahedron K) V (LieAlgebra.Tetrahedron.gen K i j hij) := by
    ext v; simp [ρ, toEnd_apply_apply, LieRingModule.compLieHom_apply, φ]
  have hE : _root_.IsNilpotent E := by
    rw [show E = toEnd K (SpecialLinear.sl (Fin 2) K) V (SpecialLinear.single 0 1 zero_ne_one 1)
      by dsimp only [E, ρ]; simp [slFinTwoBasis_zero]]
    exact t.isNilpotent_toEnd_e
  have hF : _root_.IsNilpotent F := by
    rw [show F = toEnd K (SpecialLinear.sl (Fin 2) K) V (SpecialLinear.single 1 0 one_ne_zero 1)
      by dsimp only [F, ρ]; simp [slFinTwoBasis_one]]
    exact t.isNilpotent_toEnd_f
  have he_ad : ∀ y, ∃ k, ((LieAlgebra.ad K (SpecialLinear.sl (Fin 2) K)
      (SpecialLinear.single (0 : Fin 2) 1 zero_ne_one 1)) ^ k) y = 0 := by
    rw [LieAlgebra.ad_eq_toEnd]
    exact t.isNilpotent_toEnd_e.exists_pow_apply_eq_zero
  have hf_ad : ∀ y, ∃ k, ((LieAlgebra.ad K (SpecialLinear.sl (Fin 2) K)
      (SpecialLinear.single (1 : Fin 2) 0 one_ne_zero 1)) ^ k) y = 0 := by
    rw [LieAlgebra.ad_eq_toEnd]
    exact t.isNilpotent_toEnd_f.exists_pow_apply_eq_zero
  have hweyl_conj : ((weylUnit hE hF : (Module.End K V)ˣ) : Module.End K V) * H *
      (((weylUnit hE hF)⁻¹ : (Module.End K V)ˣ) : Module.End K V) = -H := by
    let _ : LieAlgebra ℚ (SpecialLinear.sl (Fin 2) K) :=
      TauCeti.ratLieAlgebra K (SpecialLinear.sl (Fin 2) K)
    have hmap := ρ.map_weylAut_eq_weylUnit_conj t he_ad hf_ad
      (by simpa [E, slFinTwoBasis_zero] using hE)
      (by simpa [F, slFinTwoBasis_one] using hF)
      (SpecialLinear.singleSubSingle (0 : Fin 2) 1 (1 : K))
    rw [TauCeti.weylAut_apply_h _ _ t, map_neg] at hmap
    simpa [E, F, H, slFinTwoBasis_zero, slFinTwoBasis_one, slFinTwoBasis_two] using hmap.symm
  have hEH : ⁅E, H⁆ = -(2 : K) • E := by
    rw [← LieHom.map_lie, slFinTwoBasis_zero, slFinTwoBasis_two, ← lie_skew, map_neg,
      t.lie_h_e_smul K, map_smul]
    dsimp only [E]
    rw [slFinTwoBasis_zero]
    module
  have hE_conj : ((nilpotentExpUnit hE : (Module.End K V)ˣ) : Module.End K V) * H *
      (((nilpotentExpUnit hE)⁻¹ : (Module.End K V)ˣ) : Module.End K V) =
      -ρ (SpecialLinear.slFinTwoEquitX K) := by
    rw [coe_nilpotentExpUnit, coe_inv_nilpotentExpUnit,
      ← expAd_apply_eq_exp_mul_exp_neg (K := K) hE,
      expAd_apply_of_lie_lie_eq_zero _ (by rw [hEH, lie_smul, lie_self, smul_zero]), hEH,
      SpecialLinear.slFinTwoEquitX_def, map_sub, map_smul]
    module
  have hFH : ⁅F, H⁆ = (2 : K) • F := by
    rw [← LieHom.map_lie, slFinTwoBasis_one, slFinTwoBasis_two, ← lie_skew, t.lie_h_f_nsmul,
      neg_neg, map_nsmul]
    dsimp only [F]
    rw [slFinTwoBasis_one]
    module
  have hF_conj : ((nilpotentExpUnit hF : (Module.End K V)ˣ) : Module.End K V) * H *
      (((nilpotentExpUnit hF)⁻¹ : (Module.End K V)ˣ) : Module.End K V) =
      -ρ (SpecialLinear.slFinTwoEquitY K) := by
    rw [coe_nilpotentExpUnit, coe_inv_nilpotentExpUnit,
      ← expAd_apply_eq_exp_mul_exp_neg (K := K) hF,
      expAd_apply_of_lie_lie_eq_zero _ (by rw [hFH, lie_smul, lie_self, smul_zero]),
      hFH, SpecialLinear.slFinTwoEquitY_def, map_sub, map_neg, map_smul]
    module
  refine ⟨?_, ?_, ?_⟩
  · rw [← hH_eq, ← hasEigenvalue_neg_iff H μ, hasEigenvalue_conj_unit (weylUnit hE hF) hweyl_conj]
  · rw [← hH_eq, ← hX_eq, ← hasEigenvalue_neg_iff (ρ (SpecialLinear.slFinTwoEquitX K)) μ,
      hasEigenvalue_conj_unit (nilpotentExpUnit hE) hE_conj]
  · rw [← hH_eq, ← hY_eq, ← hasEigenvalue_neg_iff (ρ (SpecialLinear.slFinTwoEquitY K)) μ,
      hasEigenvalue_conj_unit (nilpotentExpUnit hF) hF_conj]

private theorem hasEigenvalue_gen_face_eq {K V : Type*} [Field K] [CharZero K]
    [AddCommGroup V] [Module K V] [LieRingModule (LieAlgebra.Tetrahedron K) V]
    [LieModule K (LieAlgebra.Tetrahedron K) V] [FiniteDimensional K V]
    {h i j : Fin 4} (hhi : h ≠ i) (hij : i ≠ j) (hjh : j ≠ h) (μ : K) :
    ((toEnd K (LieAlgebra.Tetrahedron K) V
        (LieAlgebra.Tetrahedron.gen K h i hhi)).HasEigenvalue μ ↔
      (toEnd K (LieAlgebra.Tetrahedron K) V
        (LieAlgebra.Tetrahedron.gen K j h hjh)).HasEigenvalue μ) ∧
    ((toEnd K (LieAlgebra.Tetrahedron K) V
        (LieAlgebra.Tetrahedron.gen K i j hij)).HasEigenvalue μ ↔
      (toEnd K (LieAlgebra.Tetrahedron K) V
        (LieAlgebra.Tetrahedron.gen K j h hjh)).HasEigenvalue μ) ∧
    ((toEnd K (LieAlgebra.Tetrahedron K) V
        (LieAlgebra.Tetrahedron.gen K h j hjh.symm)).HasEigenvalue μ ↔
      (toEnd K (LieAlgebra.Tetrahedron K) V
        (LieAlgebra.Tetrahedron.gen K j h hjh)).HasEigenvalue μ) := by
  have h1 := weyl_symm_and_face_conj (K := K) (V := V) hhi hij hjh (-μ)
  have h2 := weyl_symm_and_face_conj (K := K) (V := V) hij hjh hhi (-μ)
  have h3 := weyl_symm_and_face_conj (K := K) (V := V) hjh hhi hij (-μ)
  have h4 := weyl_symm_and_face_conj (K := K) (V := V) hhi hij hjh μ
  simp only [neg_neg] at h1 h2 h3
  have hswap : toEnd K (LieAlgebra.Tetrahedron K) V
      (LieAlgebra.Tetrahedron.gen K h j hjh.symm) =
      -toEnd K (LieAlgebra.Tetrahedron K) V (LieAlgebra.Tetrahedron.gen K j h hjh) := by
    rw [LieAlgebra.Tetrahedron.gen_swap hjh, map_neg]
  refine ⟨h1.2.1.trans h4.1, h1.2.2.trans h4.1, ?_⟩
  rw [hswap, hasEigenvalue_neg_iff]
  exact h4.1

private theorem hasEigenvalue_gen_iff_zero_one {K V : Type*} [Field K] [CharZero K]
    [AddCommGroup V] [Module K V] [LieRingModule (LieAlgebra.Tetrahedron K) V]
    [LieModule K (LieAlgebra.Tetrahedron K) V] [FiniteDimensional K V]
    {r s : Fin 4} (hrs : r ≠ s) (μ : K) :
    (toEnd K (LieAlgebra.Tetrahedron K) V
      (LieAlgebra.Tetrahedron.gen K r s hrs)).HasEigenvalue μ ↔
    (toEnd K (LieAlgebra.Tetrahedron K) V
      (LieAlgebra.Tetrahedron.gen K 0 1 (by decide))).HasEigenvalue μ := by
  have bridge : ∀ {a b : Fin 4} (hab : a ≠ b),
      ((toEnd K (LieAlgebra.Tetrahedron K) V
          (LieAlgebra.Tetrahedron.gen K a b hab)).HasEigenvalue μ ↔
        (toEnd K (LieAlgebra.Tetrahedron K) V
          (LieAlgebra.Tetrahedron.gen K b a hab.symm)).HasEigenvalue μ) := by
    intro a b hab
    obtain ⟨c, hcb, hca⟩ := exists_third_vertex a b
    exact (hasEigenvalue_gen_face_eq (K := K) (V := V) hca.symm hcb hab.symm μ).2.2
  have h012 := hasEigenvalue_gen_face_eq (K := K) (V := V)
    (by decide : (0 : Fin 4) ≠ 1) (by decide : (1 : Fin 4) ≠ 2) (by decide : (2 : Fin 4) ≠ 0) μ
  have h013 := hasEigenvalue_gen_face_eq (K := K) (V := V)
    (by decide : (0 : Fin 4) ≠ 1) (by decide : (1 : Fin 4) ≠ 3) (by decide : (3 : Fin 4) ≠ 0) μ
  have h123 := hasEigenvalue_gen_face_eq (K := K) (V := V)
    (by decide : (1 : Fin 4) ≠ 2) (by decide : (2 : Fin 4) ≠ 3) (by decide : (3 : Fin 4) ≠ 1) μ
  have h20_01 : (toEnd K (LieAlgebra.Tetrahedron K) V
      (LieAlgebra.Tetrahedron.gen K 2 0 (by decide))).HasEigenvalue μ ↔
      (toEnd K (LieAlgebra.Tetrahedron K) V
        (LieAlgebra.Tetrahedron.gen K 0 1 (by decide))).HasEigenvalue μ :=
    h012.1.symm
  have h02_01 : (toEnd K (LieAlgebra.Tetrahedron K) V
      (LieAlgebra.Tetrahedron.gen K 0 2 (by decide))).HasEigenvalue μ ↔
      (toEnd K (LieAlgebra.Tetrahedron K) V
        (LieAlgebra.Tetrahedron.gen K 0 1 (by decide))).HasEigenvalue μ :=
    h012.2.2.trans h20_01
  have h12_01 : (toEnd K (LieAlgebra.Tetrahedron K) V
      (LieAlgebra.Tetrahedron.gen K 1 2 (by decide))).HasEigenvalue μ ↔
      (toEnd K (LieAlgebra.Tetrahedron K) V
        (LieAlgebra.Tetrahedron.gen K 0 1 (by decide))).HasEigenvalue μ :=
    h012.2.1.trans h20_01
  have h30_01 : (toEnd K (LieAlgebra.Tetrahedron K) V
      (LieAlgebra.Tetrahedron.gen K 3 0 (by decide))).HasEigenvalue μ ↔
      (toEnd K (LieAlgebra.Tetrahedron K) V
        (LieAlgebra.Tetrahedron.gen K 0 1 (by decide))).HasEigenvalue μ :=
    h013.1.symm
  have h03_01 : (toEnd K (LieAlgebra.Tetrahedron K) V
      (LieAlgebra.Tetrahedron.gen K 0 3 (by decide))).HasEigenvalue μ ↔
      (toEnd K (LieAlgebra.Tetrahedron K) V
        (LieAlgebra.Tetrahedron.gen K 0 1 (by decide))).HasEigenvalue μ :=
    h013.2.2.trans h30_01
  have h13_01 : (toEnd K (LieAlgebra.Tetrahedron K) V
      (LieAlgebra.Tetrahedron.gen K 1 3 (by decide))).HasEigenvalue μ ↔
      (toEnd K (LieAlgebra.Tetrahedron K) V
        (LieAlgebra.Tetrahedron.gen K 0 1 (by decide))).HasEigenvalue μ :=
    h013.2.1.trans h30_01
  have h23_01 : (toEnd K (LieAlgebra.Tetrahedron K) V
      (LieAlgebra.Tetrahedron.gen K 2 3 (by decide))).HasEigenvalue μ ↔
      (toEnd K (LieAlgebra.Tetrahedron K) V
        (LieAlgebra.Tetrahedron.gen K 0 1 (by decide))).HasEigenvalue μ :=
    h123.2.1.trans (h123.1.symm.trans h12_01)
  fin_cases r <;> fin_cases s
  · exact absurd rfl hrs
  · rfl
  · exact h02_01
  · exact h03_01
  · exact bridge (by decide)
  · exact absurd rfl hrs
  · exact h12_01
  · exact h13_01
  · exact h20_01
  · exact (bridge (by decide)).trans h12_01
  · exact absurd rfl hrs
  · exact h23_01
  · exact h30_01
  · exact (bridge (by decide)).trans h13_01
  · exact (bridge (by decide)).trans h23_01
  · exact absurd rfl hrs

private theorem exists_nat_spectrum_of_face {K V : Type*} [Field K] [CharZero K]
    [AddCommGroup V] [Module K V] [LieRingModule (LieAlgebra.Tetrahedron K) V]
    [LieModule K (LieAlgebra.Tetrahedron K) V] [FiniteDimensional K V]
    [IsIrreducible K (LieAlgebra.Tetrahedron K) V]
    {h i j : Fin 4} (hhi : h ≠ i) (hij : i ≠ j) (hjh : j ≠ h) :
    ∃ d : ℕ, ∀ μ : K,
      (toEnd K (LieAlgebra.Tetrahedron K) V
        (LieAlgebra.Tetrahedron.gen K j h hjh)).HasEigenvalue μ ↔
      ∃ idx : Fin (d + 1), μ = (d : K) - 2 * (idx : ℕ) := by
  let φ := LieAlgebra.Tetrahedron.sl2Hom (K := K) h i j hhi hij hjh
  let _ : LieRingModule (SpecialLinear.sl (Fin 2) K) V := LieRingModule.compLieHom V φ
  let _ : LieModule K (SpecialLinear.sl (Fin 2) K) V := LieModule.compLieHom V φ
  let t := isSl2Triple_single (R := K) (zero_ne_one : (0 : Fin 2) ≠ 1)
  let H := toEnd K (LieAlgebra.Tetrahedron K) V (LieAlgebra.Tetrahedron.gen K j h hjh)
  have hH_eq : toEnd K (SpecialLinear.sl (Fin 2) K) V (slFinTwoBasis K 2) = H :=
    toEnd_slFinTwoBasis_two_eq_gen hhi hij hjh
  have hfin : ({ z : ℤ | H.HasEigenvalue (z : K) }).Finite :=
    (Module.End.finite_hasEigenvalue H).preimage (Int.cast_injective.injOn)
  let S : Finset ℤ := hfin.toFinset
  have hSne : S.Nonempty := by
    have hnontriv : Nontrivial V := nontrivial_of_isIrreducible K (LieAlgebra.Tetrahedron K) V
    have htop : ⨆ z : ℤ, H.eigenspace (z : K) = ⊤ :=
      iSup_eigenspace_gen_eq_top (K := K) (V := V) hjh
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hall : ∀ z : ℤ, H.eigenspace (z : K) = ⊥ := fun z ↦ by
      by_contra hne
      have hz : z ∈ S := hfin.mem_toFinset.mpr (Module.End.hasEigenvalue_iff.mpr hne)
      rw [hemp] at hz
      exact Finset.notMem_empty z hz
    simp only [hall, iSup_bot] at htop
    exact bot_ne_top htop
  let zmax : ℤ := S.max' hSne
  have hzmax_mem : H.HasEigenvalue (zmax : K) := hfin.mem_toFinset.mp (S.max'_mem hSne)
  obtain ⟨m, hm, hm0⟩ := hzmax_mem.exists_hasEigenvector
  have hm_lie : ⁅slFinTwoBasis K 2, m⁆ = (zmax : K) • m := by
    rw [← toEnd_apply_apply K, hH_eq]
    simpa using Module.End.mem_eigenspace_iff.mp hm
  have hm_lie' : ⁅SpecialLinear.singleSubSingle (0 : Fin 2) 1 (1 : K), m⁆ = (zmax : K) • m := by
    simpa [slFinTwoBasis_two] using hm_lie
  obtain ⟨k, P⟩ := exists_hasPrimitiveVectorWith_pow_toEnd_e t hm_lie' hm0
  have hk_zero : k = 0 := by
    by_contra hk_ne
    have hP_eig : H.HasEigenvalue (((zmax + 2 * k : ℤ) : K)) := by
      refine Module.End.hasEigenvalue_of_hasEigenvector ⟨?_, P.ne_zero⟩
      rw [Module.End.mem_eigenspace_iff, ← hH_eq, toEnd_apply_apply, slFinTwoBasis_two]
      simp [P.lie_h]
    have hmem : zmax + 2 * k ∈ S := hfin.mem_toFinset.mpr hP_eig
    have hle := S.le_max' (zmax + 2 * k) hmem
    omega
  subst hk_zero
  simp only [Nat.cast_zero, mul_zero, add_zero, pow_zero, one_apply_eq_self] at P
  obtain ⟨d, hd⟩ := P.exists_nat
  have hzmax_cast : (zmax : K) = ((d : ℤ) : K) := by simpa using hd
  have hzmax_eq : zmax = d := Int.cast_injective hzmax_cast
  refine ⟨d, fun μ ↦ ⟨?_, ?_⟩⟩
  · intro hμ
    obtain ⟨z, rfl⟩ := exists_int_of_hasEigenvalue_gen (K := K) (V := V) hjh hμ
    have hz_le : z ≤ d := by
      rw [← hzmax_eq]
      exact S.le_max' z (hfin.mem_toFinset.mpr hμ)
    have hnegz_le : -z ≤ d := by
      rw [← hzmax_eq]
      have hneg := (weyl_symm_and_face_conj (K := K) (V := V) hhi hij hjh (z : K)).1.mpr hμ
      rw [← Int.cast_neg] at hneg
      exact S.le_max' (-z) (hfin.mem_toFinset.mpr hneg)
    have hseg : IsSegregatedSl2 K V := sl2Hom_isSegregatedSl2 (K := K) (V := V) hhi hij hjh
    have hpar_d : (d : ℤ) % 2 = z % 2 := by
      have hcompl := isCompl_sl2EvenSubmodule_sl2OddSubmodule (K := K) (V := V)
      obtain ⟨w, hw, hw0⟩ := hμ.exists_hasEigenvector
      have hd_eig : m ∈ (toEnd K (SpecialLinear.sl (Fin 2) K) V
          (slFinTwoBasis K 2)).eigenspace (d : K) := by
        rw [Module.End.mem_eigenspace_iff, toEnd_apply_apply, slFinTwoBasis_two, P.lie_h, hd]
      have hw_eig : w ∈ (toEnd K (SpecialLinear.sl (Fin 2) K) V
          (slFinTwoBasis K 2)).eigenspace (z : K) := by
        rwa [hH_eq]
      rcases (isSegregatedSl2_iff K V).mp hseg with ⟨heven_or_odd, _⟩
      rcases heven_or_odd with heven_top | hodd_top
      · have hd_even : d % 2 = 0 := by
          by_contra hd_odd
          have hm_odd : m ∈ sl2OddSubmodule K V := by
            refine mem_sl2OddSubmodule_of_mem_eigenspace (k := (d : ℤ) / 2) ?_
            convert hd_eig using 2
            push_cast [show 2 * ((d : ℤ) / 2) + 1 = (d : ℤ) by omega]
            rfl
          have hbot : m ∈ sl2EvenSubmodule K V ⊓ sl2OddSubmodule K V :=
            ⟨by rw [heven_top]; exact LieSubmodule.mem_top _, hm_odd⟩
          rw [hcompl.inf_eq_bot, LieSubmodule.mem_bot] at hbot
          exact P.ne_zero hbot
        have hz_even : z % 2 = 0 := by
          by_contra hz_odd
          have hw_odd : w ∈ sl2OddSubmodule K V := by
            refine mem_sl2OddSubmodule_of_mem_eigenspace (k := z / 2) ?_
            convert hw_eig using 2
            push_cast [show 2 * (z / 2) + 1 = z by omega]
            rfl
          have hbot : w ∈ sl2EvenSubmodule K V ⊓ sl2OddSubmodule K V :=
            ⟨by rw [heven_top]; exact LieSubmodule.mem_top _, hw_odd⟩
          rw [hcompl.inf_eq_bot, LieSubmodule.mem_bot] at hbot
          exact hw0 hbot
        omega
      · have hd_odd : d % 2 = 1 := by
          by_contra hd_even
          have hm_even : m ∈ sl2EvenSubmodule K V := by
            refine mem_sl2EvenSubmodule_of_mem_eigenspace (k := (d : ℤ) / 2) ?_
            convert hd_eig using 2
            push_cast [show 2 * ((d : ℤ) / 2) = (d : ℤ) by omega]
            rfl
          have hbot : m ∈ sl2EvenSubmodule K V ⊓ sl2OddSubmodule K V :=
            ⟨hm_even, by rw [hodd_top]; exact LieSubmodule.mem_top _⟩
          rw [hcompl.inf_eq_bot, LieSubmodule.mem_bot] at hbot
          exact P.ne_zero hbot
        have hz_odd : z % 2 = 1 := by
          by_contra hz_even
          have hw_even : w ∈ sl2EvenSubmodule K V := by
            refine mem_sl2EvenSubmodule_of_mem_eigenspace (k := z / 2) ?_
            convert hw_eig using 2
            push_cast [show 2 * (z / 2) = z by omega]
            rfl
          have hbot : w ∈ sl2EvenSubmodule K V ⊓ sl2OddSubmodule K V :=
            ⟨hw_even, by rw [hodd_top]; exact LieSubmodule.mem_top _⟩
          rw [hcompl.inf_eq_bot, LieSubmodule.mem_bot] at hbot
          exact hw0 hbot
        omega
    refine ⟨⟨((d : ℤ) - z).toNat / 2, by omega⟩, ?_⟩
    have hz_eq : (z : ℤ) = (d : ℤ) - 2 * (((((d : ℤ) - z).toNat / 2 : ℕ) : ℤ)) := by omega
    have hcast : (z : K) = (d : K) - 2 * ((((d : ℤ) - z).toNat / 2 : ℕ) : K) := by
      exact_mod_cast hz_eq
    exact hcast
  · rintro ⟨idx, rfl⟩
    have hne := P.pow_toEnd_f_ne_zero_of_eq_nat hd (i := (idx : ℕ)) (Nat.lt_succ_iff.mp idx.isLt)
    have hlie := P.lie_h_pow_toEnd_f (idx : ℕ)
    rw [hd] at hlie
    refine Module.End.hasEigenvalue_of_hasEigenvector ⟨?_, hne⟩
    rw [Module.End.mem_eigenspace_iff,
      show toEnd K (LieAlgebra.Tetrahedron K) V (LieAlgebra.Tetrahedron.gen K j h hjh) = H
        from rfl, ← hH_eq, toEnd_apply_apply, slFinTwoBasis_two]
    exact hlie

/-- **Hartwig's Theorem (Theorem 3.8)**: for every finite-dimensional irreducible
`LieAlgebra.Tetrahedron K`-module `V` over a field `K` of char zero, there exists a unique
natural number `d` such that for all distinct `r, s : Fin 4`, the eigenvalues of `gen K r s hrs`
on `V` are precisely `(d : K) - 2 * i` for `i : Fin (d + 1)`. -/
theorem existsUnique_diameter {K V : Type*} [Field K] [CharZero K] [AddCommGroup V] [Module K V]
    [LieRingModule (LieAlgebra.Tetrahedron K) V] [LieModule K (LieAlgebra.Tetrahedron K) V]
    [FiniteDimensional K V] [IsIrreducible K (LieAlgebra.Tetrahedron K) V] :
    ∃! d : ℕ, ∀ (r s : Fin 4) (hrs : r ≠ s) (μ : K),
      (toEnd K (LieAlgebra.Tetrahedron K) V
        (LieAlgebra.Tetrahedron.gen K r s hrs)).HasEigenvalue μ ↔
      ∃ i : Fin (d + 1), μ = (d : K) - 2 * (i : ℕ) := by
  obtain ⟨d, hd⟩ := exists_nat_spectrum_of_face (K := K) (V := V)
    (by decide : (1 : Fin 4) ≠ 2) (by decide : (2 : Fin 4) ≠ 0) (by decide : (0 : Fin 4) ≠ 1)
  refine ⟨d, fun r s hrs μ ↦ ?_, fun d' hd' ↦ ?_⟩
  · exact (hasEigenvalue_gen_iff_zero_one (K := K) (V := V) hrs μ).trans (hd μ)
  · have hle : ∀ {a b : ℕ},
        (∀ μ : K, (toEnd K (LieAlgebra.Tetrahedron K) V
          (LieAlgebra.Tetrahedron.gen K 0 1 (by decide))).HasEigenvalue μ ↔
          ∃ i : Fin (a + 1), μ = (a : K) - 2 * (i : ℕ)) →
        (∀ μ : K, (toEnd K (LieAlgebra.Tetrahedron K) V
          (LieAlgebra.Tetrahedron.gen K 0 1 (by decide))).HasEigenvalue μ ↔
          ∃ i : Fin (b + 1), μ = (b : K) - 2 * (i : ℕ)) →
        a ≤ b := by
      intro a b ha hb
      have ha_eig : (toEnd K (LieAlgebra.Tetrahedron K) V
          (LieAlgebra.Tetrahedron.gen K 0 1 (by decide))).HasEigenvalue (a : K) :=
        (ha (a : K)).mpr ⟨0, by simp⟩
      obtain ⟨j, hj⟩ := (hb (a : K)).mp ha_eig
      have hcast : ((a : ℤ) : K) = (((b : ℤ) - 2 * (j : ℤ) : ℤ) : K) := by
        push_cast; exact hj
      have hj_int := Int.cast_injective hcast
      omega
    exact le_antisymm (hle (hd' 0 1 (by decide)) hd) (hle hd (hd' 0 1 (by decide)))

/-- **The diameter of a finite-dimensional irreducible `LieAlgebra.Tetrahedron K`-module**
(Hartwig 2007, Definition 3.9): the unique `d : ℕ` such that every generator `gen K r s hrs` has
eigenvalues `{d - 2i | 0 ≤ i ≤ d}` on `V`. -/
noncomputable def diameter (K V : Type*) [Field K] [CharZero K] [AddCommGroup V] [Module K V]
    [LieRingModule (LieAlgebra.Tetrahedron K) V] [LieModule K (LieAlgebra.Tetrahedron K) V]
    [FiniteDimensional K V] [IsIrreducible K (LieAlgebra.Tetrahedron K) V] : ℕ :=
  Classical.choose (existsUnique_diameter (K := K) (V := V)).exists

section DiameterAPI

/-- Algebraic reindexing bridge between `d - 2 * i` and `2 * i.rev - d`. -/
theorem sub_two_mul_eq_two_mul_rev_sub {K : Type*} [CommRing K] (d : ℕ) (i : Fin (d + 1)) :
    (d : K) - 2 * (i : ℕ) = 2 * ((i.rev : ℕ) : K) - (d : K) := by
  have hi : (i.rev : ℕ) = d - (i : ℕ) := by rw [Fin.val_rev]; omega
  have hle : (i : ℕ) ≤ d := Nat.lt_succ_iff.mp i.isLt
  rw [hi, Nat.cast_sub hle]
  ring

/-- Algebraic reindexing bridge between `2 * i - d` and `d - 2 * i.rev`. -/
theorem two_mul_sub_eq_sub_two_mul_rev {K : Type*} [CommRing K] (d : ℕ) (i : Fin (d + 1)) :
    2 * ((i : ℕ) : K) - (d : K) = (d : K) - 2 * ((i.rev : ℕ) : K) := by
  have hi : (i.rev : ℕ) = d - (i : ℕ) := by rw [Fin.val_rev]; omega
  have hle : (i : ℕ) ≤ d := Nat.lt_succ_iff.mp i.isLt
  rw [hi, Nat.cast_sub hle]
  ring

/-- Equivalence between the descending spectrum parametrization `d - 2i` and the ascending
parametrization `2i - d` over `Fin (d + 1)`. -/
theorem exists_fin_sub_two_mul_iff_two_mul_sub {K : Type*} [CommRing K] (d : ℕ) (μ : K) :
    (∃ i : Fin (d + 1), μ = (d : K) - 2 * (i : ℕ)) ↔
      (∃ i : Fin (d + 1), μ = 2 * ((i : ℕ) : K) - (d : K)) := by
  refine ⟨fun ⟨i, hi⟩ ↦ ⟨i.rev, hi.trans (sub_two_mul_eq_two_mul_rev_sub d i)⟩,
    fun ⟨i, hi⟩ ↦ ⟨i.rev, hi.trans (two_mul_sub_eq_sub_two_mul_rev d i)⟩⟩

variable {K V : Type*} [Field K] [CharZero K] [AddCommGroup V] [Module K V]
  [LieRingModule (LieAlgebra.Tetrahedron K) V] [LieModule K (LieAlgebra.Tetrahedron K) V]
  [FiniteDimensional K V] [IsIrreducible K (LieAlgebra.Tetrahedron K) V]

/-- **Spectrum characterization in descending form**: `μ` is an eigenvalue of `gen K r s hrs`
on `V` if and only if `μ = (diameter K V : K) - 2 * (i : ℕ)` for `i : Fin (diameter K V + 1)`. -/
theorem hasEigenvalue_gen_iff {r s : Fin 4} (hrs : r ≠ s) (μ : K) :
    (toEnd K (LieAlgebra.Tetrahedron K) V
      (LieAlgebra.Tetrahedron.gen K r s hrs)).HasEigenvalue μ ↔
      ∃ i : Fin (diameter K V + 1), μ = (diameter K V : K) - 2 * (i : ℕ) :=
  Classical.choose_spec (existsUnique_diameter (K := K) (V := V)).exists r s hrs μ

/-- **Spectrum characterization in ascending form**: `μ` is an eigenvalue of `gen K r s hrs`
on `V` iff `μ = 2 * ((i : ℕ) : K) - (diameter K V : K)` for `i : Fin (diameter K V + 1)`. -/
theorem hasEigenvalue_gen_iff_two_mul_sub {r s : Fin 4} (hrs : r ≠ s) (μ : K) :
    (toEnd K (LieAlgebra.Tetrahedron K) V
      (LieAlgebra.Tetrahedron.gen K r s hrs)).HasEigenvalue μ ↔
      ∃ i : Fin (diameter K V + 1), μ = 2 * ((i : ℕ) : K) - (diameter K V : K) :=
  (hasEigenvalue_gen_iff (K := K) (V := V) hrs μ).trans
    (exists_fin_sub_two_mul_iff_two_mul_sub (diameter K V) μ)

/-- Every `(diameter K V : K) - 2 * (i : ℕ)` is an eigenvalue of `gen K r s hrs` on `V`. -/
theorem hasEigenvalue_gen {r s : Fin 4} (hrs : r ≠ s) (i : Fin (diameter K V + 1)) :
    (toEnd K (LieAlgebra.Tetrahedron K) V
      (LieAlgebra.Tetrahedron.gen K r s hrs)).HasEigenvalue
        ((diameter K V : K) - 2 * (i : ℕ)) :=
  (hasEigenvalue_gen_iff (K := K) (V := V) hrs _).mpr ⟨i, rfl⟩

/-- Every `2 * ((i : ℕ) : K) - (diameter K V : K)` is an eigenvalue of `gen K r s hrs` on `V`. -/
theorem hasEigenvalue_gen_two_mul_sub {r s : Fin 4} (hrs : r ≠ s) (i : Fin (diameter K V + 1)) :
    (toEnd K (LieAlgebra.Tetrahedron K) V
      (LieAlgebra.Tetrahedron.gen K r s hrs)).HasEigenvalue
        (2 * ((i : ℕ) : K) - (diameter K V : K)) :=
  (hasEigenvalue_gen_iff_two_mul_sub (K := K) (V := V) hrs _).mpr ⟨i, rfl⟩

/-- Every eigenspace of `gen K r s hrs` at `(diameter K V : K) - 2 * (i : ℕ)` is nontrivial. -/
theorem eigenspace_gen_ne_bot {r s : Fin 4} (hrs : r ≠ s) (i : Fin (diameter K V + 1)) :
    (toEnd K (LieAlgebra.Tetrahedron K) V (LieAlgebra.Tetrahedron.gen K r s hrs)).eigenspace
      ((diameter K V : K) - 2 * (i : ℕ)) ≠ ⊥ :=
  Module.End.hasEigenvalue_iff.mp (hasEigenvalue_gen (K := K) (V := V) hrs i)

/-- Every eigenspace of `gen K r s hrs` at `2 * ((i : ℕ) : K) - (diameter K V : K)` is
nontrivial. -/
theorem eigenspace_gen_ne_bot_two_mul_sub {r s : Fin 4} (hrs : r ≠ s)
    (i : Fin (diameter K V + 1)) :
    (toEnd K (LieAlgebra.Tetrahedron K) V (LieAlgebra.Tetrahedron.gen K r s hrs)).eigenspace
      (2 * ((i : ℕ) : K) - (diameter K V : K)) ≠ ⊥ :=
  Module.End.hasEigenvalue_iff.mp (hasEigenvalue_gen_two_mul_sub (K := K) (V := V) hrs i)

/-- Every eigenspace of `gen K r s hrs` outside `{d - 2i | 0 ≤ i ≤ d}` is trivial. -/
theorem eigenspace_gen_eq_bot_of_not_mem {r s : Fin 4} (hrs : r ≠ s) {μ : K}
    (hμ : ∀ i : Fin (diameter K V + 1), μ ≠ (diameter K V : K) - 2 * (i : ℕ)) :
    (toEnd K (LieAlgebra.Tetrahedron K) V (LieAlgebra.Tetrahedron.gen K r s hrs)).eigenspace μ =
      ⊥ := by
  by_contra hbot
  obtain ⟨i, hi⟩ := (hasEigenvalue_gen_iff (K := K) (V := V) hrs μ).mp
    (Module.End.hasEigenvalue_iff.mpr hbot)
  exact hμ i hi

/-- Every eigenspace of `gen K r s hrs` outside `{2i - d | 0 ≤ i ≤ d}` is trivial. -/
theorem eigenspace_gen_eq_bot_of_not_mem_two_mul_sub {r s : Fin 4} (hrs : r ≠ s) {μ : K}
    (hμ : ∀ i : Fin (diameter K V + 1), μ ≠ 2 * ((i : ℕ) : K) - (diameter K V : K)) :
    (toEnd K (LieAlgebra.Tetrahedron K) V (LieAlgebra.Tetrahedron.gen K r s hrs)).eigenspace μ =
      ⊥ := by
  by_contra hbot
  obtain ⟨i, hi⟩ := (hasEigenvalue_gen_iff_two_mul_sub (K := K) (V := V) hrs μ).mp
    (Module.End.hasEigenvalue_iff.mpr hbot)
  exact hμ i hi

/-- **Uniqueness of the diameter**: any `d : ℕ` realizing the symmetric integer-step spectrum of
all generators equals `diameter K V`. -/
theorem diameter_unique {d : ℕ}
    (hd : ∀ (r s : Fin 4) (hrs : r ≠ s) (μ : K),
      (toEnd K (LieAlgebra.Tetrahedron K) V
        (LieAlgebra.Tetrahedron.gen K r s hrs)).HasEigenvalue μ ↔
      ∃ i : Fin (d + 1), μ = (d : K) - 2 * (i : ℕ)) :
    d = diameter K V :=
  (existsUnique_diameter (K := K) (V := V)).unique hd
    (Classical.choose_spec (existsUnique_diameter (K := K) (V := V)).exists)

/-- Uniqueness of the diameter from the spectrum of a single generator `gen K r s hrs`. -/
theorem diameter_eq_of_hasEigenvalue_iff {r s : Fin 4} (hrs : r ≠ s) {d : ℕ}
    (hd : ∀ μ : K,
      (toEnd K (LieAlgebra.Tetrahedron K) V
        (LieAlgebra.Tetrahedron.gen K r s hrs)).HasEigenvalue μ ↔
      ∃ i : Fin (d + 1), μ = (d : K) - 2 * (i : ℕ)) :
    diameter K V = d := by
  have h1 : (toEnd K (LieAlgebra.Tetrahedron K) V
      (LieAlgebra.Tetrahedron.gen K r s hrs)).HasEigenvalue (d : K) :=
    (hd (d : K)).mpr ⟨0, by simp⟩
  have h2 : (toEnd K (LieAlgebra.Tetrahedron K) V
      (LieAlgebra.Tetrahedron.gen K r s hrs)).HasEigenvalue (diameter K V : K) := by
    simpa using hasEigenvalue_gen (K := K) (V := V) hrs 0
  obtain ⟨i, hi⟩ := (hasEigenvalue_gen_iff (K := K) (V := V) hrs (d : K)).mp h1
  obtain ⟨j, hj⟩ := (hd (diameter K V : K)).mp h2
  have hi_cast : ((d : ℤ) : K) = (((diameter K V : ℤ) - 2 * ((i : ℕ) : ℤ) : ℤ) : K) := by
    push_cast; exact hi
  have hj_cast : ((diameter K V : ℤ) : K) = (((d : ℤ) - 2 * ((j : ℕ) : ℤ) : ℤ) : K) := by
    push_cast; exact hj
  have hi' := Int.cast_injective hi_cast
  have hj' := Int.cast_injective hj_cast
  omega

/-- **Finite eigenspace spanning (descending weights)**: `V` is spanned by the
`((diameter K V : K) - 2 * i)`-eigenspaces of `gen K r s hrs` for `i : Fin (diameter K V + 1)`. -/
theorem iSup_eigenspace_gen_fin_eq_top {r s : Fin 4} (hrs : r ≠ s) :
    ⨆ i : Fin (diameter K V + 1),
      (toEnd K (LieAlgebra.Tetrahedron K) V (LieAlgebra.Tetrahedron.gen K r s hrs)).eigenspace
        ((diameter K V : K) - 2 * (i : ℕ)) = ⊤ := by
  rw [← iSup_eigenspace_gen_eq_top (K := K) (V := V) hrs]
  refine le_antisymm (iSup_le fun i ↦ ?_) (iSup_le fun z ↦ ?_)
  · refine le_iSup_of_le ((diameter K V : ℤ) - 2 * ((i : ℕ) : ℤ)) ?_
    rw [show (((diameter K V : ℤ) - 2 * ((i : ℕ) : ℤ) : ℤ) : K) =
        (diameter K V : K) - 2 * ((i : ℕ) : K) by push_cast; ring]
  · by_cases hbot : (toEnd K (LieAlgebra.Tetrahedron K) V
        (LieAlgebra.Tetrahedron.gen K r s hrs)).eigenspace (z : K) = ⊥
    · rw [hbot]; exact bot_le
    · obtain ⟨i, hi⟩ := (hasEigenvalue_gen_iff (K := K) (V := V) hrs (z : K)).mp
        (Module.End.hasEigenvalue_iff.mpr hbot)
      refine le_iSup_of_le i ?_
      rw [hi]

/-- **Finite eigenspace spanning (ascending weights)**: `V` is spanned by the
`(2 * ((i : ℕ) : K) - (diameter K V : K))`-eigenspaces of `gen K r s hrs`. -/
theorem iSup_eigenspace_gen_fin_two_mul_sub_eq_top {r s : Fin 4} (hrs : r ≠ s) :
    ⨆ i : Fin (diameter K V + 1),
      (toEnd K (LieAlgebra.Tetrahedron K) V (LieAlgebra.Tetrahedron.gen K r s hrs)).eigenspace
        (2 * ((i : ℕ) : K) - (diameter K V : K)) = ⊤ := by
  rw [← iSup_eigenspace_gen_fin_eq_top (K := K) (V := V) hrs]
  refine le_antisymm (iSup_le fun i ↦ ?_) (iSup_le fun i ↦ ?_)
  · refine le_iSup_of_le i.rev ?_
    rw [two_mul_sub_eq_sub_two_mul_rev]
  · refine le_iSup_of_le i.rev ?_
    rw [sub_two_mul_eq_two_mul_rev_sub]

/-- **Internal direct sum over `Fin (diameter K V + 1)`** (descending weights). -/
theorem isInternal_eigenspace_gen_fin {r s : Fin 4} (hrs : r ≠ s) :
    DirectSum.IsInternal (fun i : Fin (diameter K V + 1) ↦
      (toEnd K (LieAlgebra.Tetrahedron K) V (LieAlgebra.Tetrahedron.gen K r s hrs)).eigenspace
        ((diameter K V : K) - 2 * (i : ℕ))) := by
  refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top ?_
    (iSup_eigenspace_gen_fin_eq_top (K := K) (V := V) hrs)
  refine (toEnd K (LieAlgebra.Tetrahedron K) V
    (LieAlgebra.Tetrahedron.gen K r s hrs)).eigenspaces_iSupIndep.comp fun i j hij ↦ ?_
  have hij_cast : (((diameter K V : ℤ) - 2 * ((i : ℕ) : ℤ) : ℤ) : K) =
      (((diameter K V : ℤ) - 2 * ((j : ℕ) : ℤ) : ℤ) : K) := by
    push_cast; exact hij
  have hij' := Int.cast_injective hij_cast
  exact Fin.ext (by omega)

/-- **Internal direct sum over `Fin (diameter K V + 1)`** (ascending weights). -/
theorem isInternal_eigenspace_gen_fin_two_mul_sub {r s : Fin 4} (hrs : r ≠ s) :
    DirectSum.IsInternal (fun i : Fin (diameter K V + 1) ↦
      (toEnd K (LieAlgebra.Tetrahedron K) V (LieAlgebra.Tetrahedron.gen K r s hrs)).eigenspace
        (2 * ((i : ℕ) : K) - (diameter K V : K))) := by
  refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top ?_
    (iSup_eigenspace_gen_fin_two_mul_sub_eq_top (K := K) (V := V) hrs)
  refine (toEnd K (LieAlgebra.Tetrahedron K) V
    (LieAlgebra.Tetrahedron.gen K r s hrs)).eigenspaces_iSupIndep.comp fun i j hij ↦ ?_
  have hij_cast : ((2 * ((i : ℕ) : ℤ) - (diameter K V : ℤ) : ℤ) : K) =
      ((2 * ((j : ℕ) : ℤ) - (diameter K V : ℤ) : ℤ) : K) := by
    push_cast; exact hij
  have hij' := Int.cast_injective hij_cast
  exact Fin.ext (by omega)

end DiameterAPI

end SpectrumAndDiameter

/-! ### Positive and negative witnesses -/

section Witnesses

private theorem evaluationHom_surjective {K : Type*} [Field K] [NeZero (2 : K)]
    (a : K) (ha0 : a ≠ 0) (ha1 : a ≠ 1) :
    Function.Surjective (LieAlgebra.Tetrahedron.evaluationHom a ha0 ha1) := by
  intro y
  refine ⟨LieAlgebra.Tetrahedron.sl2Hom 1 3 2 (by decide) (by decide) (by decide) y, ?_⟩
  change ((LieAlgebra.Tetrahedron.evaluationHom a ha0 ha1).comp
    (LieAlgebra.Tetrahedron.sl2Hom 1 3 2 (by decide) (by decide) (by decide))) y = y
  rw [LieAlgebra.Tetrahedron.evaluationHom_comp_sl2Hom_one_three_two]
  rfl

/-- Pulling back any irreducible `L'`-module along a surjective Lie algebra homomorphism `L →ₗ⁅K⁆
L'` yields an irreducible `L`-module. -/
private theorem isIrreducible_compLieHom_of_surjective {K L L' M : Type*} [CommRing K]
    [LieRing L] [LieAlgebra K L] [LieRing L'] [LieAlgebra K L']
    [AddCommGroup M] [Module K M] [LieRingModule L' M] [LieModule K L' M]
    [IsIrreducible K L' M] (φ : L →ₗ⁅K⁆ L') (hφ : Function.Surjective φ) :
    let _ : LieRingModule L M := LieRingModule.compLieHom M φ
    let _ : LieModule K L M := LieModule.compLieHom M φ
    IsIrreducible K L M := by
  intro _ _
  have _ : Nontrivial M := nontrivial_of_isIrreducible K L' M
  refine IsIrreducible.mk fun N hN ↦ ?_
  let N' : LieSubmodule K L' M :=
    { N.toSubmodule with
      lie_mem := fun {y m} hm ↦ by
        obtain ⟨x, rfl⟩ := hφ y
        exact N.lie_mem (x := x) hm }
  have hN' : N' ≠ ⊥ := by
    intro hbot
    apply hN
    rw [← LieSubmodule.toSubmodule_eq_bot]
    exact congrArg LieSubmodule.toSubmodule hbot
  have htop : N' = ⊤ := (IsSimpleOrder.eq_bot_or_eq_top N').resolve_left hN'
  rw [← LieSubmodule.toSubmodule_eq_top]
  exact congrArg LieSubmodule.toSubmodule htop

/-- Pulling back the standard irreducible `sl (Fin 2) K`-module `TauCeti.Sl2Std K d` along
`LieAlgebra.Tetrahedron.evaluationHom a ha0 ha1` produces a finite-dimensional irreducible
`LieAlgebra.Tetrahedron K`-module. -/
theorem isIrreducible_eval_sl2Std {K : Type*} [Field K] [CharZero K]
    (a : K) (ha0 : a ≠ 0) (ha1 : a ≠ 1) (d : ℕ) :
    let _ : LieRingModule (LieAlgebra.Tetrahedron K) (Sl2Std K d) :=
      LieRingModule.compLieHom (Sl2Std K d) (LieAlgebra.Tetrahedron.evaluationHom a ha0 ha1)
    let _ : LieModule K (LieAlgebra.Tetrahedron K) (Sl2Std K d) :=
      LieModule.compLieHom (Sl2Std K d) (LieAlgebra.Tetrahedron.evaluationHom a ha0 ha1)
    IsIrreducible K (LieAlgebra.Tetrahedron K) (Sl2Std K d) :=
  isIrreducible_compLieHom_of_surjective _ (evaluationHom_surjective a ha0 ha1)

/-- The `evaluationHom`-pullback of `TauCeti.Sl2Std K d` has diameter `d`. -/
theorem diameter_eval_sl2Std {K : Type*} [Field K] [CharZero K]
    (a : K) (ha0 : a ≠ 0) (ha1 : a ≠ 1) (d : ℕ) :
    let _ : LieRingModule (LieAlgebra.Tetrahedron K) (Sl2Std K d) :=
      LieRingModule.compLieHom (Sl2Std K d) (LieAlgebra.Tetrahedron.evaluationHom a ha0 ha1)
    let _ : LieModule K (LieAlgebra.Tetrahedron K) (Sl2Std K d) :=
      LieModule.compLieHom (Sl2Std K d) (LieAlgebra.Tetrahedron.evaluationHom a ha0 ha1)
    let _ : IsIrreducible K (LieAlgebra.Tetrahedron K) (Sl2Std K d) :=
      isIrreducible_eval_sl2Std a ha0 ha1 d
    diameter K (Sl2Std K d) = d := by
  intro _ _ _
  refine diameter_eq_of_hasEigenvalue_iff (K := K) (V := Sl2Std K d)
    (by decide : (2 : Fin 4) ≠ 1) fun μ ↦ ?_
  have hdiag : toEnd K (LieAlgebra.Tetrahedron K) (Sl2Std K d)
      (LieAlgebra.Tetrahedron.gen K 2 1 (by decide)) = Sl2Std.diag K d := by
    ext v
    rw [toEnd_apply_apply, LieRingModule.compLieHom_apply,
      LieAlgebra.Tetrahedron.evaluationHom_gen_two_one,
      ← SpecialLinear.slFinTwoBasis_two_eq_equit, Sl2Std.lie_slFinTwoBasis_two]
  rw [hdiag]
  refine ⟨fun hμ ↦ ?_, fun ⟨i, hi⟩ ↦ ?_⟩
  · by_contra hnot
    push Not at hnot
    exact (Module.End.hasEigenvalue_iff.mp hμ) (Sl2Std.eigenspace_diag_eq_bot hnot)
  · rw [hi, Module.End.hasEigenvalue_iff, Sl2Std.eigenspace_diag]
    simp [(Sl2Std.basis K d).ne_zero i]

/-- **Positive witness**: over `ℚ`, pulling back `TauCeti.Sl2Std ℚ 2` along
`LieAlgebra.Tetrahedron.evaluationHom (2 : ℚ)` gives an irreducible `LieAlgebra.Tetrahedron ℚ`-
module. -/
theorem isIrreducible_evalTwo_sl2Std_two :
    let _ : LieRingModule (LieAlgebra.Tetrahedron ℚ) (Sl2Std ℚ 2) :=
      LieRingModule.compLieHom (Sl2Std ℚ 2)
        (LieAlgebra.Tetrahedron.evaluationHom (2 : ℚ) (by norm_num) (by norm_num))
    let _ : LieModule ℚ (LieAlgebra.Tetrahedron ℚ) (Sl2Std ℚ 2) :=
      LieModule.compLieHom (Sl2Std ℚ 2)
        (LieAlgebra.Tetrahedron.evaluationHom (2 : ℚ) (by norm_num) (by norm_num))
    IsIrreducible ℚ (LieAlgebra.Tetrahedron ℚ) (Sl2Std ℚ 2) :=
  isIrreducible_eval_sl2Std (2 : ℚ) (by norm_num) (by norm_num) 2

/-- **Positive witness (diameter)**: over `ℚ`, pulling back `TauCeti.Sl2Std ℚ 2` along
`LieAlgebra.Tetrahedron.evaluationHom (2 : ℚ)` gives an irreducible `LieAlgebra.Tetrahedron ℚ`-
module of `diameter = 2`. -/
theorem diameter_evalTwo_sl2Std_two :
    let _ : LieRingModule (LieAlgebra.Tetrahedron ℚ) (Sl2Std ℚ 2) :=
      LieRingModule.compLieHom (Sl2Std ℚ 2)
        (LieAlgebra.Tetrahedron.evaluationHom (2 : ℚ) (by norm_num) (by norm_num))
    let _ : LieModule ℚ (LieAlgebra.Tetrahedron ℚ) (Sl2Std ℚ 2) :=
      LieModule.compLieHom (Sl2Std ℚ 2)
        (LieAlgebra.Tetrahedron.evaluationHom (2 : ℚ) (by norm_num) (by norm_num))
    let _ : IsIrreducible ℚ (LieAlgebra.Tetrahedron ℚ) (Sl2Std ℚ 2) :=
      isIrreducible_evalTwo_sl2Std_two
    diameter ℚ (Sl2Std ℚ 2) = 2 :=
  diameter_eval_sl2Std (2 : ℚ) (by norm_num) (by norm_num) 2

/-- **Negative sharpness witness (reducibility)**: pulling back the 4-dimensional direct product
`Sl2Std ℚ 0 × Sl2Std ℚ 2` along `LieAlgebra.Tetrahedron.evaluationHom (2 : ℚ)` is not
irreducible (`Sl2Std ℚ 0 × {0}` is a proper nonzero Lie submodule). -/
theorem not_isIrreducible_evalTwo_sl2Std_zero_prod_two :
    let _ : LieRingModule (LieAlgebra.Tetrahedron ℚ) (Sl2Std ℚ 0 × Sl2Std ℚ 2) :=
      LieRingModule.compLieHom (Sl2Std ℚ 0 × Sl2Std ℚ 2)
        (LieAlgebra.Tetrahedron.evaluationHom (2 : ℚ) (by norm_num) (by norm_num))
    let _ : LieModule ℚ (LieAlgebra.Tetrahedron ℚ) (Sl2Std ℚ 0 × Sl2Std ℚ 2) :=
      LieModule.compLieHom (Sl2Std ℚ 0 × Sl2Std ℚ 2)
        (LieAlgebra.Tetrahedron.evaluationHom (2 : ℚ) (by norm_num) (by norm_num))
    ¬ IsIrreducible ℚ (LieAlgebra.Tetrahedron ℚ) (Sl2Std ℚ 0 × Sl2Std ℚ 2) := by
  intro _ _ hirr
  let N : LieSubmodule ℚ (LieAlgebra.Tetrahedron ℚ) (Sl2Std ℚ 0 × Sl2Std ℚ 2) :=
    { carrier := { p | p.2 = 0 }
      zero_mem' := rfl
      add_mem' := fun ha hb ↦ by
        rw [Set.mem_ofPred_eq] at ha hb ⊢
        rw [Prod.snd_add, ha, hb, add_zero]
      smul_mem' := fun c p hp ↦ by
        rw [Set.mem_ofPred_eq] at hp ⊢
        rw [Prod.smul_snd, hp, smul_zero]
      lie_mem := fun {x p} hp ↦ by
        rw [Set.mem_ofPred_eq] at hp ⊢
        rw [LieRingModule.compLieHom_apply, TauCeti.lie_prod_apply]
        change ⁅LieAlgebra.Tetrahedron.evaluationHom (2 : ℚ) _ _ x, p.2⁆ = 0
        rw [hp, lie_zero] }
  have hne_bot : N ≠ ⊥ := by
    intro hbot
    have hmem : (Sl2Std.basis ℚ 0 0, (0 : Sl2Std ℚ 2)) ∈ N := rfl
    rw [hbot, LieSubmodule.mem_bot] at hmem
    exact (Sl2Std.basis ℚ 0).ne_zero 0 (congrArg Prod.fst hmem)
  have htop : N = ⊤ := (IsSimpleOrder.eq_bot_or_eq_top N).resolve_left hne_bot
  have hmem : ((0 : Sl2Std ℚ 0), Sl2Std.basis ℚ 2 0) ∈ N := by
    rw [htop]; exact LieSubmodule.mem_top _
  exact (Sl2Std.basis ℚ 2).ne_zero 0 hmem

/-- **Negative sharpness witness (spectrum)**: on `Sl2Std ℚ 0 × Sl2Std ℚ 2` pulled back along
`evaluationHom (2 : ℚ)`, the generator `gen ℚ 2 1` has eigenvalues precisely `{0, 2, -2}` (in
particular excluding `1` and `-1`, unlike a 4-dimensional irreducible `sl₂`-module). -/
theorem hasEigenvalue_evalTwo_sl2Std_zero_prod_two_iff (μ : ℚ) :
    let _ : LieRingModule (LieAlgebra.Tetrahedron ℚ) (Sl2Std ℚ 0 × Sl2Std ℚ 2) :=
      LieRingModule.compLieHom (Sl2Std ℚ 0 × Sl2Std ℚ 2)
        (LieAlgebra.Tetrahedron.evaluationHom (2 : ℚ) (by norm_num) (by norm_num))
    let _ : LieModule ℚ (LieAlgebra.Tetrahedron ℚ) (Sl2Std ℚ 0 × Sl2Std ℚ 2) :=
      LieModule.compLieHom (Sl2Std ℚ 0 × Sl2Std ℚ 2)
        (LieAlgebra.Tetrahedron.evaluationHom (2 : ℚ) (by norm_num) (by norm_num))
    (toEnd ℚ (LieAlgebra.Tetrahedron ℚ) (Sl2Std ℚ 0 × Sl2Std ℚ 2)
      (LieAlgebra.Tetrahedron.gen ℚ 2 1 (by decide))).HasEigenvalue μ ↔
      (μ = 0 ∨ μ = 2 ∨ μ = -2) := by
  intro _ _
  have hact : ∀ p : Sl2Std ℚ 0 × Sl2Std ℚ 2,
      toEnd ℚ (LieAlgebra.Tetrahedron ℚ) (Sl2Std ℚ 0 × Sl2Std ℚ 2)
        (LieAlgebra.Tetrahedron.gen ℚ 2 1 (by decide)) p =
        (Sl2Std.diag ℚ 0 p.1, Sl2Std.diag ℚ 2 p.2) := by
    intro p
    rw [toEnd_apply_apply, LieRingModule.compLieHom_apply,
      LieAlgebra.Tetrahedron.evaluationHom_gen_two_one,
      ← SpecialLinear.slFinTwoBasis_two_eq_equit,
      TauCeti.lie_prod_apply, Sl2Std.lie_slFinTwoBasis_two, Sl2Std.lie_slFinTwoBasis_two]
  refine ⟨fun hμ ↦ ?_, fun hμ ↦ ?_⟩
  · obtain ⟨p, hp, hp0⟩ := hμ.exists_hasEigenvector
    rw [Module.End.mem_eigenspace_iff, hact p] at hp
    have hp1 : Sl2Std.diag ℚ 0 p.1 = μ • p.1 := congrArg Prod.fst hp
    have hp2 : Sl2Std.diag ℚ 2 p.2 = μ • p.2 := congrArg Prod.snd hp
    by_cases hp10 : p.1 = 0
    · have hp20 : p.2 ≠ 0 := fun h ↦ hp0 (Prod.ext hp10 h)
      have hbot : (Sl2Std.diag ℚ 2).eigenspace μ ≠ ⊥ :=
        Module.End.hasEigenvalue_iff.mp
          (Module.End.hasEigenvalue_of_hasEigenvector
            ⟨Module.End.mem_eigenspace_iff.mpr hp2, hp20⟩)
      by_contra hnot
      push Not at hnot
      refine hbot (Sl2Std.eigenspace_diag_eq_bot fun i ↦ ?_)
      fin_cases i <;> norm_num <;> tauto
    · have hbot : (Sl2Std.diag ℚ 0).eigenspace μ ≠ ⊥ :=
        Module.End.hasEigenvalue_iff.mp
          (Module.End.hasEigenvalue_of_hasEigenvector
            ⟨Module.End.mem_eigenspace_iff.mpr hp1, hp10⟩)
      by_contra hnot
      push Not at hnot
      refine hbot (Sl2Std.eigenspace_diag_eq_bot fun i ↦ ?_)
      fin_cases i
      norm_num
      exact hnot.1
  · rcases hμ with rfl | rfl | rfl
    · refine Module.End.hasEigenvalue_of_hasEigenvector
        (x := (Sl2Std.basis ℚ 0 0, (0 : Sl2Std ℚ 2)))
        ⟨?_, fun h0 ↦ (Sl2Std.basis ℚ 0).ne_zero 0 (congrArg Prod.fst h0)⟩
      rw [Module.End.mem_eigenspace_iff, hact]
      ext <;> simp [Sl2Std.diag_basis]
    · refine Module.End.hasEigenvalue_of_hasEigenvector
        (x := ((0 : Sl2Std ℚ 0), Sl2Std.basis ℚ 2 0))
        ⟨?_, fun h0 ↦ (Sl2Std.basis ℚ 2).ne_zero 0 (congrArg Prod.snd h0)⟩
      rw [Module.End.mem_eigenspace_iff, hact]
      ext <;> simp [Sl2Std.diag_basis]
    · refine Module.End.hasEigenvalue_of_hasEigenvector
        (x := ((0 : Sl2Std ℚ 0), Sl2Std.basis ℚ 2 2))
        ⟨?_, fun h0 ↦ (Sl2Std.basis ℚ 2).ne_zero 2 (congrArg Prod.snd h0)⟩
      rw [Module.End.mem_eigenspace_iff, hact]
      ext <;> simp [Sl2Std.diag_basis]; norm_num

/-- **Negative sharpness witness (diameter failure on mixed-parity product)**: on the reducible
direct product `Sl2Std ℚ 1 × Sl2Std ℚ 2` pulled back along `evaluationHom (2 : ℚ)`, no natural
number `d` satisfies Hartwig's symmetric integer-step spectrum conclusion, because `gen ℚ 2 1` has
both odd eigenvalue `1` and even eigenvalue `2`. -/
theorem not_exists_diameter_evalTwo_sl2Std_one_prod_two :
    let _ : LieRingModule (LieAlgebra.Tetrahedron ℚ) (Sl2Std ℚ 1 × Sl2Std ℚ 2) :=
      LieRingModule.compLieHom (Sl2Std ℚ 1 × Sl2Std ℚ 2)
        (LieAlgebra.Tetrahedron.evaluationHom (2 : ℚ) (by norm_num) (by norm_num))
    let _ : LieModule ℚ (LieAlgebra.Tetrahedron ℚ) (Sl2Std ℚ 1 × Sl2Std ℚ 2) :=
      LieModule.compLieHom (Sl2Std ℚ 1 × Sl2Std ℚ 2)
        (LieAlgebra.Tetrahedron.evaluationHom (2 : ℚ) (by norm_num) (by norm_num))
    ¬ ∃ d : ℕ, ∀ (r s : Fin 4) (hrs : r ≠ s) (μ : ℚ),
      (toEnd ℚ (LieAlgebra.Tetrahedron ℚ) (Sl2Std ℚ 1 × Sl2Std ℚ 2)
        (LieAlgebra.Tetrahedron.gen ℚ r s hrs)).HasEigenvalue μ ↔
      ∃ i : Fin (d + 1), μ = (d : ℚ) - 2 * (i : ℕ) := by
  intro _ _ ⟨d, hd⟩
  have hact : ∀ p : Sl2Std ℚ 1 × Sl2Std ℚ 2,
      toEnd ℚ (LieAlgebra.Tetrahedron ℚ) (Sl2Std ℚ 1 × Sl2Std ℚ 2)
        (LieAlgebra.Tetrahedron.gen ℚ 2 1 (by decide)) p =
        (Sl2Std.diag ℚ 1 p.1, Sl2Std.diag ℚ 2 p.2) := by
    intro p
    rw [toEnd_apply_apply, LieRingModule.compLieHom_apply,
      LieAlgebra.Tetrahedron.evaluationHom_gen_two_one,
      ← SpecialLinear.slFinTwoBasis_two_eq_equit,
      TauCeti.lie_prod_apply, Sl2Std.lie_slFinTwoBasis_two, Sl2Std.lie_slFinTwoBasis_two]
  have h1 : (toEnd ℚ (LieAlgebra.Tetrahedron ℚ) (Sl2Std ℚ 1 × Sl2Std ℚ 2)
      (LieAlgebra.Tetrahedron.gen ℚ 2 1 (by decide))).HasEigenvalue 1 := by
    refine Module.End.hasEigenvalue_of_hasEigenvector
      (x := (Sl2Std.basis ℚ 1 0, (0 : Sl2Std ℚ 2)))
      ⟨?_, fun h0 ↦ (Sl2Std.basis ℚ 1).ne_zero 0 (congrArg Prod.fst h0)⟩
    rw [Module.End.mem_eigenspace_iff, hact]
    ext <;> simp [Sl2Std.diag_basis]
  have h2 : (toEnd ℚ (LieAlgebra.Tetrahedron ℚ) (Sl2Std ℚ 1 × Sl2Std ℚ 2)
      (LieAlgebra.Tetrahedron.gen ℚ 2 1 (by decide))).HasEigenvalue 2 := by
    refine Module.End.hasEigenvalue_of_hasEigenvector
      (x := ((0 : Sl2Std ℚ 1), Sl2Std.basis ℚ 2 0))
      ⟨?_, fun h0 ↦ (Sl2Std.basis ℚ 2).ne_zero 0 (congrArg Prod.snd h0)⟩
    rw [Module.End.mem_eigenspace_iff, hact]
    ext <;> simp [Sl2Std.diag_basis]
  obtain ⟨i₁, hi₁⟩ := (hd 2 1 (by decide) 1).mp h1
  obtain ⟨i₂, hi₂⟩ := (hd 2 1 (by decide) 2).mp h2
  have hi₁_cast : ((1 : ℤ) : ℚ) = (((d : ℤ) - 2 * ((i₁ : ℕ) : ℤ) : ℤ) : ℚ) := by
    push_cast; exact hi₁
  have hi₂_cast : ((2 : ℤ) : ℚ) = (((d : ℤ) - 2 * ((i₂ : ℕ) : ℤ) : ℤ) : ℚ) := by
    push_cast; exact hi₂
  have h1' : (1 : ℤ) = (d : ℤ) - 2 * (i₁ : ℕ) := Int.cast_injective hi₁_cast
  have h2' : (2 : ℤ) = (d : ℤ) - 2 * (i₂ : ℕ) := Int.cast_injective hi₂_cast
  omega

end Witnesses

end LieModule.Tetrahedron
