/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.LinearAlgebra.Dimension.Finrank
public import TauCeti.QuantumGroups.UqSl2.LadderModule.Basic

import PaperLib.Algebra.QuantumGroup.UqSl2.RootOfUnity.SmallGroup
import TauCeti.LinearAlgebra.Eigenspace.DiagonalBasis

/-!
# Simplicity Dichotomy and Non-Semisimplicity of Ladder Modules at Roots of Unity

This module establishes the exact simplicity dichotomy (`LadderModule q m ε` is simple over
`UqSl2 q` iff `m < ℓ`) when `q ^ 2` is a primitive `ℓ`-th root of unity (`2 ≤ ℓ`), constructs the
explicit `(ℓ - 1)`-dimensional invariant middle submodule `middleSubmodule hq ε` of
`LadderModule q ℓ ε`, proves that `middleSubmodule hq ε` has complex dimension `ℓ - 1` and admits
no `UqSl2 q`-invariant complement for `2 ≤ ℓ` (establishing the failure of complete reducibility on
`LadderModule q ℓ ε`), and provides concrete parameter, simplicity, and non-semisimplicity
witnesses at `q = Complex.I` (`ℓ = 2`).

## Main definitions

* `PaperLib.UqSl2.LadderModule.middleSubmodule`: the explicit `(ℓ - 1)`-dimensional invariant
  middle submodule of `LadderModule q ℓ ε` when `q ^ 2` is a primitive `ℓ`-th root of unity.

## Main results

* `PaperLib.UqSl2.LadderModule.isSimpleModule_iff_lt_of_isPrimitiveRoot_sq`: `LadderModule q m ε`
  is simple over `UqSl2 q` iff `m < ℓ` (for `2 ≤ ℓ`).
* `PaperLib.UqSl2.LadderModule.mem_middleSubmodule_iff`,
  `PaperLib.UqSl2.LadderModule.basis_mem_middleSubmodule_iff`,
  `PaperLib.UqSl2.LadderModule.finrank_middleSubmodule`,
  `PaperLib.UqSl2.LadderModule.middleSubmodule_ne_bot`,
  `PaperLib.UqSl2.LadderModule.middleSubmodule_ne_top`: coordinate characterization, complex
  dimension `ℓ - 1`, non-vanishing, and properness of `middleSubmodule hq ε`.
* `PaperLib.UqSl2.LadderModule.not_isSimpleModule_self_of_isPrimitiveRoot_sq`,
  `PaperLib.UqSl2.LadderModule.not_isCompl_middleSubmodule`,
  `PaperLib.UqSl2.LadderModule.not_isSemisimpleModule_self_of_isPrimitiveRoot_sq`: non-simplicity,
  non-complementedness of `middleSubmodule`, and failure of complete reducibility on
  `LadderModule q ℓ ε`.
* `PaperLib.UqSl2.instFactINeZero`, `PaperLib.UqSl2.isPrimitiveRoot_I_sq`,
  `PaperLib.UqSl2.LadderModule.isSimpleModule_I_one`,
  `PaperLib.UqSl2.LadderModule.not_isSimpleModule_I_two`,
  `PaperLib.UqSl2.LadderModule.not_isSemisimpleModule_I_two`: concrete parameter and ladder
  witnesses at `q = Complex.I` (`ℓ = 2`).

## References

* [G. Lusztig, *Finite dimensional Hopf algebras arising from quantized universal enveloping
  algebras*][Lusztig1990], J. Amer. Math. Soc. 3 (1990), no. 1, 257–296, doi:10.2307/1990988.
* [C. De Concini and V. G. Kac, *Representations of quantum groups at roots of 1: reduction to the
  exceptional case*][DeConciniKac1992], Internat. J. Modern Phys. A 7 (1992), suppl. 1A, 141–149,
  doi:10.1142/S0217751X92003756.
* [C. Kassel, *Quantum Groups*][Kassel1995], Graduate Texts in Mathematics 155, Springer-Verlag,
  New York, 1995, Chapter VI (§VI.3), ISBN 0-387-94370-6, doi:10.1007/978-1-4612-0783-2.
* [V. Chari and A. Pressley, *A Guide to Quantum Groups*][ChariPressley1994], Cambridge University
  Press, 1994, Chapter 9.

## Tags

quantum group, Uq(sl2), root of unity, ladder module, simplicity dichotomy, non-semisimplicity
-/

public noncomputable section

namespace PaperLib.UqSl2

open Module TauCeti TauCeti.UqSl2 TauCeti.UqSl2.LadderModule

/-! ### 1. Simplicity dichotomy and non-semisimplicity of ladder modules at roots of unity -/

namespace LadderModule

section RootOfUnity

variable {q : ℂ} {ℓ : ℕ} [Fact (q ≠ 0)]

private def intervalSubmodule {m : ℕ} {ε : ℤˣ} (a b : ℕ)
    (he_low : a ≤ m → a ≠ 0 → quantumInteger q ((m : ℤ) - (a : ℤ) + 1) = 0)
    (hf_high : a ≤ b → b < m → quantumInteger q ((b : ℤ) + 1) = 0) :
    Submodule (UqSl2 q) (LadderModule q m ε) :=
  let S : Set (Fin (m + 1)) := {i | a ≤ (i : ℕ) ∧ (i : ℕ) ≤ b}
  let W₀ : Submodule ℂ (LadderModule q m ε) := Submodule.span ℂ (basis q m ε '' S)
  have hgen (u : UqSl2 q) (hu : ∀ i ∈ S, u • basis q m ε i ∈ W₀) : ∀ y ∈ W₀, u • y ∈ W₀ :=
    fun y hy ↦ Submodule.span_induction (fun _ ⟨i, hi, hEq⟩ ↦ hEq ▸ hu i hi) (by simp)
      (fun v₁ v₂ _ _ h₁ h₂ ↦ by rw [smul_add]; exact W₀.add_mem h₁ h₂)
      (fun c v _ hv ↦ by rw [smul_comm]; exact W₀.smul_mem c hv) hy
  { W₀ with
    smul_mem' := Submodule.smul_mem_of_uqSl2_generators W₀
      (hgen _ fun i ⟨hia, hib⟩ ↦ by
        have := i.isLt
        rw [e_smul_basis]
        by_cases hgt : a < (i : ℕ)
        · let i' : Fin (m + 1) := ⟨(i : ℕ) - 1, by omega⟩
          have hi'_val : (i' : ℕ) = (i : ℕ) - 1 := rfl
          have hvec : vec q m ε ((i : ℤ) - 1) = basis q m ε i' := by
            rw [← vec_coe i']; congr 1; omega
          rw [hvec]
          exact W₀.smul_mem _ (Submodule.subset_span
            ⟨i', ⟨by rw [hi'_val]; omega, by rw [hi'_val]; omega⟩, rfl⟩)
        · have heq : (i : ℕ) = a := by omega
          rcases eq_or_ne a 0 with rfl | ha0
          · have hi0 : (i : ℤ) = 0 := by omega
            rw [hi0, zero_sub, vec_eq_zero_of_neg (by omega), smul_zero]
            exact W₀.zero_mem
          · rw [heq, he_low (by omega) ha0, mul_zero, zero_smul]
            exact W₀.zero_mem)
      (hgen _ fun i ⟨hia, hib⟩ ↦ by
        have := i.isLt
        rw [f_smul_basis]
        by_cases hlt : (i : ℕ) < b
        · by_cases him : (i : ℕ) < m
          · let i' : Fin (m + 1) := ⟨(i : ℕ) + 1, by omega⟩
            have hi'_val : (i' : ℕ) = (i : ℕ) + 1 := rfl
            have hvec : vec q m ε ((i : ℤ) + 1) = basis q m ε i' := by
              rw [← vec_coe i']; congr 1
            rw [hvec]
            exact W₀.smul_mem _ (Submodule.subset_span
              ⟨i', ⟨by rw [hi'_val]; omega, by rw [hi'_val]; omega⟩, rfl⟩)
          · have heq_m : (i : ℕ) = m := by omega
            rw [heq_m, vec_eq_zero_of_lt (by omega), smul_zero]
            exact W₀.zero_mem
        · have heq : (i : ℕ) = b := by omega
          by_cases hbm : b < m
          · rw [heq, hf_high (hia.trans hib) hbm, zero_smul]; exact W₀.zero_mem
          · have heq_m : (i : ℕ) = m := by omega
            rw [heq_m, vec_eq_zero_of_lt (by omega), smul_zero]; exact W₀.zero_mem)
      (hgen _ fun i hi ↦ by
        rw [k_smul_basis]; exact W₀.smul_mem _ (Submodule.subset_span ⟨i, hi, rfl⟩))
      (hgen _ fun i hi ↦ by
        rw [kInv_smul_basis]; exact W₀.smul_mem _ (Submodule.subset_span ⟨i, hi, rfl⟩)) }

private lemma quantumInteger_ne_zero_of_pos_of_lt (hq : IsPrimitiveRoot (q ^ 2) ℓ)
    {r : ℕ} (hr0 : 1 ≤ r) (hrℓ : r < ℓ) : quantumInteger q r ≠ 0 := by
  rw [Ne, quantumInteger_eq_zero_iff_dvd (Fact.out : q ≠ 0) hq (r : ℤ), Int.natCast_dvd_natCast]
  exact fun hd ↦ by have hle := Nat.le_of_dvd hr0 hd; omega

private lemma injective_weight_of_lt (hq : IsPrimitiveRoot (q ^ 2) ℓ) {m : ℕ} (hm : m < ℓ)
    (ε : ℤˣ) :
    Function.Injective (fun i : Fin (m + 1) ↦ (ε : ℂ) * q ^ ((m : ℤ) - 2 * (i : ℤ))) := by
  have hq0 : q ≠ 0 := Fact.out
  have hε0 : ((ε : ℤ) : ℂ) ≠ 0 := Int.cast_ne_zero.mpr ε.ne_zero
  intro i j hij
  wlog hle : (i : ℕ) ≤ (j : ℕ) generalizing i j
  · exact (this hij.symm (by omega)).symm
  have hpow := mul_left_cancel₀ hε0 hij
  have hmul : q ^ ((m : ℤ) - 2 * (i : ℤ)) * q ^ (2 * (j : ℤ) - (m : ℤ)) = 1 := by
    rw [hpow, ← zpow_add₀ hq0]; ring_nf; exact zpow_zero q
  rw [← zpow_add₀ hq0,
    show (m : ℤ) - 2 * (i : ℤ) + (2 * (j : ℤ) - (m : ℤ)) = (2 * ((j : ℕ) - (i : ℕ)) : ℕ) by omega,
    zpow_natCast, pow_mul] at hmul
  have hdvd : ℓ ∣ (j : ℕ) - (i : ℕ) := hq.dvd_of_pow_eq_one _ hmul
  by_cases hdiff : (j : ℕ) - (i : ℕ) = 0
  · exact Fin.ext (by omega)
  · have hle_dvd := Nat.le_of_dvd (Nat.pos_of_ne_zero hdiff) hdvd; omega

/-- **Simplicity dichotomy for ladder modules at roots of unity.** When `q ^ 2` is a primitive
`ℓ`-th root of unity (`2 ≤ ℓ`), `LadderModule q m ε` is simple over `UqSl2 q` iff `m < ℓ`. -/
theorem isSimpleModule_iff_lt_of_isPrimitiveRoot_sq (hq : IsPrimitiveRoot (q ^ 2) ℓ)
    (hℓ : 2 ≤ ℓ) (m : ℕ) (ε : ℤˣ) :
    IsSimpleModule (UqSl2 q) (LadderModule q m ε) ↔ m < ℓ := by
  have hq0 : q ≠ 0 := Fact.out
  have hε0 : ((ε : ℤ) : ℂ) ≠ 0 := Int.cast_ne_zero.mpr ε.ne_zero
  refine ⟨fun hsimple ↦ ?_, fun hm ↦ ?_⟩
  · -- Step 1: For `m ≥ ℓ`, build the proper nonzero submodule `span {v_{m-ℓ+1}, …, v_m}`.
    by_contra! hge
    have hqℓ0 : quantumInteger q ℓ = 0 :=
      (quantumInteger_eq_zero_iff_dvd hq0 hq (ℓ : ℤ)).mpr dvd_rfl
    let W := intervalSubmodule (q := q) (m := m) (ε := ε) (m - ℓ + 1) m
      (fun _ _ ↦ by
        rw [show (m : ℤ) - ((m - ℓ + 1 : ℕ) : ℤ) + 1 = (ℓ : ℤ) by omega]; exact hqℓ0)
      (fun _ hbm ↦ absurd hbm (lt_irrefl m))
    rcases IsSimpleOrder.eq_bot_or_eq_top W with hbot | htop
    · let im : Fin (m + 1) := ⟨m, by omega⟩
      have him : (im : ℕ) = m := rfl
      have hm_mem : basis q m ε im ∈ W :=
        Submodule.subset_span ⟨im, ⟨by rw [him]; omega, by rw [him]⟩, rfl⟩
      rw [hbot, Submodule.mem_bot] at hm_mem
      exact (basis q m ε).ne_zero _ hm_mem
    · have h0_mem : basis q m ε 0 ∈ Submodule.span ℂ
          (basis q m ε '' {i : Fin (m + 1) | m - ℓ + 1 ≤ (i : ℕ) ∧ (i : ℕ) ≤ m}) := by
        change basis q m ε 0 ∈ W; rw [htop]; exact Submodule.mem_top
      rw [(basis q m ε).mem_span_image, Basis.repr_self,
        Finsupp.support_single _ one_ne_zero] at h0_mem
      simp at h0_mem
  · -- Step 2: For `m < ℓ`, distinct `K`-weights pull any nonzero submodule up to `v_0`.
    have : Nontrivial (LadderModule q m ε) := nontrivial_of_ne _ _ ((basis q m ε).ne_zero 0)
    refine { eq_bot_or_eq_top := fun N ↦ or_iff_not_imp_left.mpr fun hN ↦ ?_ }
    obtain ⟨x, hxN, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hN
    obtain ⟨j, hj⟩ := Finsupp.ne_iff.mp ((basis q m ε).repr.map_ne_zero_iff.mpr hx0)
    have hdiag : ∀ i : Fin (m + 1),
        Algebra.lsmul ℂ ℂ (LadderModule q m ε) (k q) (basis q m ε i) =
          ((ε : ℂ) * q ^ ((m : ℤ) - 2 * (i : ℤ))) • basis q m ε i := fun i ↦ k_smul_basis i
    have hvj : basis q m ε j ∈ N :=
      (basis q m ε).self_mem_of_repr_ne_zero (W := N.restrictScalars ℂ) hdiag
        (injective_weight_of_lt hq hm ε) (fun v hv ↦ N.smul_mem (k q) hv) hxN hj
    have hv0 : vec q m ε 0 ∈ N := by
      have hej : e q ^ (j : ℕ) • vec q m ε (j : ℤ) ∈ N := by rw [vec_coe]; exact N.smul_mem _ hvj
      rw [e_pow_smul_vec, sub_self] at hej
      have hprod : (∏ s ∈ Finset.range (j : ℕ),
          ((ε : ℂ) * quantumInteger q ((m : ℤ) - (j : ℤ) + (s : ℤ) + 1))) ≠ 0 := by
        refine Finset.prod_ne_zero_iff.mpr fun s hs ↦ mul_ne_zero hε0 ?_
        have hs_lt : s < (j : ℕ) := Finset.mem_range.mp hs
        have := j.isLt
        rw [show (m : ℤ) - (j : ℤ) + (s : ℤ) + 1 = ((m - (j : ℕ) + s + 1 : ℕ) : ℤ) by omega]
        exact quantumInteger_ne_zero_of_pos_of_lt hq (by omega) (by omega)
      exact ((N.restrictScalars ℂ).smul_mem_iff hprod).mp hej
    rw [Submodule.eq_top_iff']
    intro z
    rw [← (basis q m ε).sum_repr z]
    refine N.sum_mem fun i _ ↦ N.smul_of_tower_mem _ ?_
    have hfi : f q ^ (i : ℕ) • vec q m ε 0 ∈ N := N.smul_mem _ hv0
    rw [f_pow_smul_vec, zero_add,
      show (∏ s ∈ Finset.range (i : ℕ), quantumInteger q (0 + (s : ℤ) + 1)) =
        quantumFactorial q (i : ℕ) by simp [quantumFactorial_def]] at hfi
    have := i.isLt
    have hfac_ne : quantumFactorial q (i : ℕ) ≠ 0 :=
      (quantumFactorial_ne_zero_iff_lt hq (by omega)).mpr (by omega)
    rw [← vec_coe]
    exact ((N.restrictScalars ℂ).smul_mem_iff hfac_ne).mp hfi

/-- The explicit `(ℓ - 1)`-dimensional `UqSl2 q`-submodule `W = span_ℂ {v_1, …, v_{ℓ - 1}}` of
`LadderModule q ℓ ε` when `q ^ 2` is a primitive `ℓ`-th root of unity (nontrivial for `2 ≤ ℓ`,
and `⊥` for `ℓ ≤ 1`). -/
def middleSubmodule (hq : IsPrimitiveRoot (q ^ 2) ℓ) (ε : ℤˣ) :
    Submodule (UqSl2 q) (LadderModule q ℓ ε) :=
  have hqℓ0 : quantumInteger q ℓ = 0 :=
    (quantumInteger_eq_zero_iff_dvd (Fact.out : q ≠ 0) hq (ℓ : ℤ)).mpr dvd_rfl
  intervalSubmodule (ε := ε) 1 (ℓ - 1)
    (fun _ _ ↦ by simpa using hqℓ0)
    (fun hab _ ↦ by rw [show ((ℓ - 1 : ℕ) : ℤ) + 1 = (ℓ : ℤ) by omega]; exact hqℓ0)

/-- Characterization of membership in `middleSubmodule` by coordinates in the ladder basis. -/
theorem mem_middleSubmodule_iff (hq : IsPrimitiveRoot (q ^ 2) ℓ) (ε : ℤˣ)
    {x : LadderModule q ℓ ε} :
    x ∈ middleSubmodule hq ε ↔
      ∀ i ∈ ((basis q ℓ ε).repr x).support, 1 ≤ (i : ℕ) ∧ (i : ℕ) ≤ ℓ - 1 :=
  (basis q ℓ ε).mem_span_image

/-- A ladder basis vector `basis q ℓ ε i` lies in `middleSubmodule hq ε` iff
`1 ≤ (i : ℕ) ∧ (i : ℕ) ≤ ℓ - 1`. -/
theorem basis_mem_middleSubmodule_iff (hq : IsPrimitiveRoot (q ^ 2) ℓ) (ε : ℤˣ)
    (i : Fin (ℓ + 1)) :
    basis q ℓ ε i ∈ middleSubmodule hq ε ↔ 1 ≤ (i : ℕ) ∧ (i : ℕ) ≤ ℓ - 1 := by
  rw [mem_middleSubmodule_iff, Basis.repr_self, Finsupp.support_single _ one_ne_zero]; simp

/-- The middle submodule `middleSubmodule hq ε` has complex dimension `ℓ - 1`. -/
theorem finrank_middleSubmodule (hq : IsPrimitiveRoot (q ^ 2) ℓ) (ε : ℤˣ) :
    finrank ℂ (middleSubmodule hq ε) = ℓ - 1 := by
  let idx : Fin (ℓ - 1) ↪ Fin (ℓ + 1) :=
    ⟨fun k ↦ ⟨(k : ℕ) + 1, by omega⟩, fun a b h ↦ Fin.ext (by simpa using Fin.ext_iff.mp h)⟩
  have hidx (k : Fin (ℓ - 1)) : (idx k : ℕ) = (k : ℕ) + 1 := rfl
  let v : Fin (ℓ - 1) → middleSubmodule hq ε := fun k ↦
    ⟨basis q ℓ ε (idx k), (basis_mem_middleSubmodule_iff hq ε _).mpr
      ⟨by rw [hidx]; omega, by have := k.isLt; rw [hidx]; omega⟩⟩
  have hli : LinearIndependent ℂ v := by
    have hcomp : LinearIndependent ℂ (fun k : Fin (ℓ - 1) ↦ (v k : LadderModule q ℓ ε)) :=
      (basis q ℓ ε).linearIndependent.comp idx idx.injective
    exact LinearIndependent.of_comp ((middleSubmodule hq ε).restrictScalars ℂ).subtype hcomp
  have hspan : ⊤ ≤ Submodule.span ℂ (Set.range v) := by
    rintro ⟨x, hx⟩ -
    have hx' : (⟨x, hx⟩ : middleSubmodule hq ε) =
        ∑ k : Fin (ℓ - 1), ((basis q ℓ ε).repr x (idx k)) • v k := by
      apply Subtype.ext
      push_cast
      conv_lhs => rw [← (basis q ℓ ε).sum_repr x]
      symm
      refine Fintype.sum_of_injective idx idx.injective _ _ ?_ (fun _ ↦ rfl)
      intro i hi
      have hc : (basis q ℓ ε).repr x i = 0 := by
        by_contra hne
        have hi_mem := (mem_middleSubmodule_iff hq ε).mp hx i (Finsupp.mem_support_iff.mpr hne)
        let k₀ : Fin (ℓ - 1) := ⟨(i : ℕ) - 1, by omega⟩
        exact hi ⟨k₀, Fin.ext (by change (i : ℕ) - 1 + 1 = (i : ℕ); omega)⟩
      rw [hc, zero_smul]
    rw [hx']
    exact Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
  exact (Module.finrank_eq_card_basis (Basis.mk hli hspan)).trans (Fintype.card_fin _)

/-- For `2 ≤ ℓ`, `middleSubmodule hq ε` is nonzero because it contains `v_1`. -/
theorem middleSubmodule_ne_bot (hq : IsPrimitiveRoot (q ^ 2) ℓ) (hℓ : 2 ≤ ℓ) (ε : ℤˣ) :
    middleSubmodule hq ε ≠ ⊥ := fun hbot ↦ by
  let i₁ : Fin (ℓ + 1) := ⟨1, by omega⟩
  have hi₁ : (i₁ : ℕ) = 1 := rfl
  have h1 : basis q ℓ ε i₁ ∈ middleSubmodule hq ε := by
    rw [basis_mem_middleSubmodule_iff, hi₁]; exact ⟨le_rfl, by omega⟩
  rw [hbot, Submodule.mem_bot] at h1
  exact (basis q ℓ ε).ne_zero _ h1

/-- `middleSubmodule hq ε` is proper because it never contains the highest-weight vector `v_0`. -/
theorem middleSubmodule_ne_top (hq : IsPrimitiveRoot (q ^ 2) ℓ) (ε : ℤˣ) :
    middleSubmodule hq ε ≠ ⊤ := fun htop ↦ by
  have h0 : basis q ℓ ε 0 ∈ middleSubmodule hq ε := htop ▸ Submodule.mem_top
  rw [basis_mem_middleSubmodule_iff] at h0; simp at h0

/-- The critical `(ℓ + 1)`-dimensional ladder module `LadderModule q ℓ ε` is not simple when
`q ^ 2` is a primitive `ℓ`-th root of unity (`2 ≤ ℓ`). -/
theorem not_isSimpleModule_self_of_isPrimitiveRoot_sq (hq : IsPrimitiveRoot (q ^ 2) ℓ)
    (hℓ : 2 ≤ ℓ) (ε : ℤˣ) : ¬ IsSimpleModule (UqSl2 q) (LadderModule q ℓ ε) := by
  rw [isSimpleModule_iff_lt_of_isPrimitiveRoot_sq hq hℓ ℓ ε]; exact lt_irrefl ℓ

/-- When `q ^ 2` is a primitive `ℓ`-th root of unity with `2 ≤ ℓ`, the middle submodule
`middleSubmodule hq ε` of `LadderModule q ℓ ε` admits no `UqSl2 q`-invariant complement. -/
theorem not_isCompl_middleSubmodule (hq : IsPrimitiveRoot (q ^ 2) ℓ) (hℓ : 2 ≤ ℓ) (ε : ℤˣ)
    (C : Submodule (UqSl2 q) (LadderModule q ℓ ε)) : ¬ IsCompl (middleSubmodule hq ε) C := by
  intro hWC
  have hq0 : q ≠ 0 := Fact.out
  have hq_sub : q - q⁻¹ ≠ 0 := sub_inv_ne_zero_of_isPrimitiveRoot_sq hq hℓ
  have hε0 : ((ε : ℤ) : ℂ) ≠ 0 := Int.cast_ne_zero.mpr ε.ne_zero
  -- Step 1: Decompose `v_0 = w + c` and project onto `W ⊓ C = ⊥` via the `K`-eigenvalue `ε q^ℓ`.
  let W := middleSubmodule hq ε
  obtain ⟨w, hwW, c, hcC, hwc⟩ :=
    Submodule.mem_sup.mp (hWC.codisjoint.eq_top ▸ Submodule.mem_top : vec q ℓ ε 0 ∈ W ⊔ C)
  let μ : ℂ := (ε : ℂ) * q ^ (ℓ : ℤ)
  have hkwc : (k q • w - μ • w) + (k q • c - μ • c) = 0 := by
    calc
      (k q • w - μ • w) + (k q • c - μ • c) = k q • (w + c) - μ • (w + c) := by
        rw [smul_add, smul_add]; abel
      _ = k q • vec q ℓ ε 0 - μ • vec q ℓ ε 0 := by rw [hwc]
      _ = 0 := by rw [k_smul_vec]; simp [μ]
  have hkw_mem : k q • w - μ • w ∈ W ⊓ C := by
    refine ⟨W.sub_mem (W.smul_mem (k q) hwW) (W.smul_of_tower_mem μ hwW), ?_⟩
    rw [eq_neg_of_add_eq_zero_left hkwc]
    exact C.neg_mem (C.sub_mem (C.smul_mem (k q) hcC) (C.smul_of_tower_mem μ hcC))
  rw [hWC.disjoint.eq_bot, Submodule.mem_bot, sub_eq_zero] at hkw_mem
  -- Step 2: Distinct `K`-weights on `W` force `w = 0`, hence `v_0 = c ∈ C`.
  have hw0 : w = 0 := by
    refine (basis q ℓ ε).repr.injective (Finsupp.ext fun i ↦ ?_)
    rw [map_zero, Finsupp.coe_zero, Pi.zero_apply]
    by_contra hcoord
    have hi_bounds := (mem_middleSubmodule_iff hq ε).mp hwW i (Finsupp.mem_support_iff.mpr hcoord)
    have hdiag : ∀ j : Fin (ℓ + 1),
        Algebra.lsmul ℂ ℂ (LadderModule q ℓ ε) (k q) (basis q ℓ ε j) =
          ((ε : ℂ) * q ^ ((ℓ : ℤ) - 2 * (j : ℤ))) • basis q ℓ ε j := fun j ↦ k_smul_basis j
    have heig := (basis q ℓ ε).repr_apply_of_apply_basis hdiag w i
    change (basis q ℓ ε).repr (k q • w) i = _ at heig
    rw [hkw_mem, map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul] at heig
    have hpow_eq := mul_left_cancel₀ hε0 (mul_right_cancel₀ hcoord heig)
    have hq2i : (q ^ 2) ^ (i : ℕ) = 1 := by
      have h2 : q ^ (2 * (i : ℤ)) = 1 := by
        calc
          q ^ (2 * (i : ℤ)) = q ^ ((ℓ : ℤ) - ((ℓ : ℤ) - 2 * (i : ℤ))) := by ring_nf
          _ = q ^ (ℓ : ℤ) / q ^ ((ℓ : ℤ) - 2 * (i : ℤ)) := zpow_sub₀ hq0 _ _
          _ = 1 := by rw [← hpow_eq, div_self (zpow_ne_zero _ hq0)]
      rwa [zpow_mul, zpow_ofNat, zpow_natCast] at h2
    have hdvd := Nat.le_of_dvd hi_bounds.1 (hq.dvd_of_pow_eq_one (i : ℕ) hq2i)
    omega
  rw [hw0, zero_add] at hwc
  -- Step 3: Applying `F` yields `v_1 ∈ W ⊓ C = ⊥`, contradicting `v_1 ≠ 0`.
  have hv1C : vec q ℓ ε 1 ∈ C := by
    have hf0 := C.smul_mem (f q) (hwc ▸ hcC)
    rwa [f_smul_vec, zero_add, quantumInteger_one hq_sub, one_smul] at hf0
  let i₁ : Fin (ℓ + 1) := ⟨1, by omega⟩
  have hi₁ : (i₁ : ℕ) = 1 := rfl
  have hv1W : vec q ℓ ε 1 ∈ W := by
    have hcoe : vec q ℓ ε 1 = basis q ℓ ε i₁ := by rw [← vec_coe i₁]; rfl
    rw [hcoe, basis_mem_middleSubmodule_iff, hi₁]; exact ⟨le_rfl, by omega⟩
  have hv1_bot : vec q ℓ ε 1 ∈ W ⊓ C := ⟨hv1W, hv1C⟩
  rw [hWC.disjoint.eq_bot, Submodule.mem_bot, vec_eq_zero_iff] at hv1_bot
  omega

/-- **Failure of complete reducibility at roots of unity.** When `q ^ 2` is a primitive `ℓ`-th root
of unity with `2 ≤ ℓ`, `LadderModule q ℓ ε` is not semisimple over `UqSl2 q`. -/
theorem not_isSemisimpleModule_self_of_isPrimitiveRoot_sq (hq : IsPrimitiveRoot (q ^ 2) ℓ)
    (hℓ : 2 ≤ ℓ) (ε : ℤˣ) : ¬ IsSemisimpleModule (UqSl2 q) (LadderModule q ℓ ε) := by
  intro hss
  obtain ⟨C, hWC⟩ := exists_isCompl (middleSubmodule hq ε)
  exact not_isCompl_middleSubmodule hq hℓ ε C hWC

end RootOfUnity

end LadderModule

/-! ### 2. Concrete simplicity and non-semisimplicity witnesses at $q = i$, $\ell = 2$ -/

section Witnesses

/-- `Complex.I` is nonzero, providing the Hopf and module structures on `UqSl2 Complex.I`
(scoped to `PaperLib.UqSl2`). -/
scoped instance instFactINeZero : Fact (Complex.I ≠ 0) := ⟨Complex.I_ne_zero⟩

/-- `Complex.I ^ 2 = -1` is a primitive square root of unity (`ℓ = 2`). -/
theorem isPrimitiveRoot_I_sq : IsPrimitiveRoot (Complex.I ^ 2) 2 := by
  simpa using IsPrimitiveRoot.neg_one (R := ℂ) 0 (by norm_num)

namespace LadderModule

/-- Concrete positive simplicity witness at `q = i` (`ℓ = 2`): `LadderModule Complex.I 1 1` is
simple. -/
theorem isSimpleModule_I_one : IsSimpleModule (UqSl2 Complex.I) (LadderModule Complex.I 1 1) :=
  (isSimpleModule_iff_lt_of_isPrimitiveRoot_sq isPrimitiveRoot_I_sq le_rfl 1 1).mpr
    (by decide)

/-- Concrete negative simplicity witness at `q = i` (`ℓ = 2`): `LadderModule Complex.I 2 1` is not
simple. -/
theorem not_isSimpleModule_I_two :
    ¬ IsSimpleModule (UqSl2 Complex.I) (LadderModule Complex.I 2 1) :=
  not_isSimpleModule_self_of_isPrimitiveRoot_sq isPrimitiveRoot_I_sq le_rfl 1

/-- Concrete non-semisimplicity witness at `q = i` (`ℓ = 2`): `LadderModule Complex.I 2 1` is not
semisimple over `UqSl2 Complex.I`. -/
theorem not_isSemisimpleModule_I_two :
    ¬ IsSemisimpleModule (UqSl2 Complex.I) (LadderModule Complex.I 2 1) :=
  not_isSemisimpleModule_self_of_isPrimitiveRoot_sq isPrimitiveRoot_I_sq le_rfl 1

end LadderModule

end Witnesses

end PaperLib.UqSl2
