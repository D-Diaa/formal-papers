module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.GroupTheory.SpecificGroups.Alternating
public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import Mathlib.GroupTheory.SpecificGroups.KleinFour
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Projective
public import PaperLib.GroupTheory.SpecialLinearTwo.PolyhedralConjugacy

import Mathlib.Algebra.CharP.Basic
import Mathlib.GroupTheory.GroupAction.FixingSubgroup
import Mathlib.GroupTheory.Perm.Cycle.Concrete
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.RingTheory.Polynomial.Basic
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.Basic
import TauCeti.LinearAlgebra.Matrix.Trace.FinTwo
import TauCeti.Topology.Compactification.OnePoint.MultipleTransitivity
import TauCeti.Topology.Compactification.OnePoint.ProjectiveLine
import TauCeti.Topology.Compactification.OnePoint.Stabilizer

/-!
# Conjugacy and Normalizers of Cyclic, Dihedral, Tetrahedral, and Octahedral
  Subgroups of $\mathrm{PGL}_2(K)$

Over an algebraically closed field $K$, any two isomorphic finite cyclic, dihedral, tetrahedral
($A_4$), or octahedral ($S_4$) subgroups of $\mathrm{PGL}_2(K)$ whose order is not divisible by
$\mathrm{char}(K)$ are conjugate in $\mathrm{PGL}_2(K)$. In addition, when $\mathrm{char}(K) \ne 2$:

- every subgroup $G \le \mathrm{PGL}_2(K)$ isomorphic to $S_4$ is self-normalizing
  ($N_{\mathrm{PGL}_2(K)}(G) = G$);
- every subgroup $G \le \mathrm{PGL}_2(K)$ isomorphic to $A_4$ has normalizer isomorphic to $S_4$,
  and $N_{\mathrm{PGL}_2(K)}(G)$ is the unique subgroup of $\mathrm{PGL}_2(K)$ isomorphic to $S_4$
  containing $G$.

## Main declarations

- `Matrix.ProjGenLinGroup.exists_conj_of_isCyclic_card_eq`:
  conjugacy of finite coprime-order cyclic subgroups of equal cardinality in `PGL(2, K)`.
- `Matrix.ProjGenLinGroup.exists_conj_stdKleinFour_of_isKleinFour`,
  `Matrix.ProjGenLinGroup.exists_conj_of_mulEquiv_dihedralGroup`:
  conjugacy of Klein four-subgroups and coprime-order dihedral subgroups in `PGL(2, K)`.
- `Matrix.ProjGenLinGroup.exists_conj_of_mulEquiv_perm_four`,
  `Matrix.ProjGenLinGroup.normalizer_eq_self_of_mulEquiv_perm_four`:
  conjugacy and self-normalizer property of octahedral ($S_4$) subgroups of `PGL(2, K)`.
- `Matrix.ProjGenLinGroup.exists_conj_of_mulEquiv_alternating_four`,
  `Matrix.ProjGenLinGroup.normalizer_mulEquiv_perm_four_of_mulEquiv_alternating_four`,
  `Matrix.ProjGenLinGroup.eq_normalizer_of_le_of_mulEquiv_perm_four`:
  conjugacy, $S_4$ normalizer, and unique $S_4$ overgroup of tetrahedral ($A_4$) subgroups.
-/

public section

open scoped MatrixGroups
open Equiv OnePoint Polynomial

namespace Matrix.ProjGenLinGroup

/-! ### 1. Torus, Weyl reflection, and fixed-point normalization helpers -/

section Helpers

private def pglDiag {K : Type*} [Field K] : Kˣ →* PGL(2, K) where
  toFun ω := mk (TauCeti.diagGL ![ω, 1])
  map_one' := by
    have h1 : (![(1 : Kˣ), 1] : Fin 2 → Kˣ) = 1 := by ext i; fin_cases i <;> rfl
    rw [h1, map_one, map_one]
  map_mul' a b := by
    rw [← map_mul, ← map_mul]
    congr 2
    ext i; fin_cases i <;> simp

private def pglSwap (K : Type*) [Field K] : PGL(2, K) :=
  mk (TauCeti.permutationGL (k := K) (Equiv.swap (0 : Fin 2) 1))

private lemma mk_eq_mk_of_mul_scalar' {K : Type*} [Field K] {A B : GL (Fin 2) K} (u : Kˣ)
    (h : (A : Matrix (Fin 2) (Fin 2) K) * Matrix.diagonal (fun _ : Fin 2 ↦ (u : K)) =
      (B : Matrix (Fin 2) (Fin 2) K)) :
    mk A = mk B := by
  rw [mk_eq_mk_iff]
  refine ⟨u, Units.ext ?_⟩
  simpa [Units.val_mul, GeneralLinearGroup.coe_scalar, Matrix.scalar_apply] using h

private lemma pglDiag_injective {K : Type*} [Field K] :
    Function.Injective (pglDiag (K := K)) := by
  rw [injective_iff_map_eq_one]
  intro ω hω
  obtain ⟨u, hu⟩ := mk_eq_mk_iff.mp (hω.trans mk_one.symm)
  have h00 : (ω : K) * (u : K) = 1 := by
    have := congrArg (fun M : GL (Fin 2) K ↦ (M : Matrix (Fin 2) (Fin 2) K) 0 0) hu
    simpa [Units.val_mul, GeneralLinearGroup.coe_scalar, Matrix.scalar_apply,
      Matrix.mul_apply, Fin.sum_univ_two] using this
  have h11 : (1 : K) * (u : K) = 1 := by
    have := congrArg (fun M : GL (Fin 2) K ↦ (M : Matrix (Fin 2) (Fin 2) K) 1 1) hu
    simpa [Units.val_mul, GeneralLinearGroup.coe_scalar, Matrix.scalar_apply,
      Matrix.mul_apply, Fin.sum_univ_two] using this
  have hu1 : (u : K) = 1 := by linear_combination h11
  apply Units.ext
  rw [Units.val_one]
  rw [hu1, mul_one] at h00
  exact h00

private lemma pglDiag_apply {K : Type*} [Field K] (ω : Kˣ) :
    pglDiag ω = mk (TauCeti.diagGL ![ω, 1]) := rfl

private lemma pglSwap_mul_self {K : Type*} [Field K] : pglSwap K * pglSwap K = 1 := by
  rw [pglSwap, ← map_mul, ← map_mul, Equiv.swap_mul_self, map_one, map_one]

private lemma pglSwap_inv {K : Type*} [Field K] : (pglSwap K)⁻¹ = pglSwap K :=
  inv_eq_of_mul_eq_one_right pglSwap_mul_self

private lemma pglSwap_conj_pglDiag {K : Type*} [Field K] (ω : Kˣ) :
    pglSwap K * pglDiag ω * (pglSwap K)⁻¹ = pglDiag ω⁻¹ := by
  rw [mul_inv_eq_iff_eq_mul, pglSwap, pglDiag_apply, pglDiag_apply, ← map_mul, ← map_mul]
  apply mk_eq_mk_of_mul_scalar' ω⁻¹
  ext r c
  fin_cases r <;> fin_cases c <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply]

private lemma pglDiag_conj_antidiag {K : Type*} [Field K] (α b : Kˣ) :
    pglDiag α * (pglDiag b * pglSwap K) * (pglDiag α)⁻¹ = pglDiag (α ^ 2 * b) * pglSwap K := by
  rw [mul_inv_eq_iff_eq_mul, pglDiag_apply, pglDiag_apply, pglDiag_apply, pglSwap,
    ← map_mul, ← map_mul, ← map_mul, ← map_mul]
  apply mk_eq_mk_of_mul_scalar' α
  ext r c
  fin_cases r <;> fin_cases c <;>
    simp [sq, Matrix.mul_apply, Fin.sum_univ_two, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply,
      mul_assoc, mul_left_comm, mul_comm]

private lemma exists_sq_eq_unit_of_isAlgClosed {K : Type*} [Field K] [IsAlgClosed K] (b : Kˣ) :
    ∃ α : Kˣ, α ^ 2 = b := by
  let P : K[X] := X ^ 2 - C (b : K)
  have hdeg : P.degree ≠ 0 := by
    rw [Polynomial.degree_X_pow_sub_C two_pos (b : K)]; norm_num
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_root P hdeg
  have ha2 : a ^ 2 = (b : K) := sub_eq_zero.mp (by simpa [P] using ha)
  have ha0 : a ≠ 0 := fun h0 ↦ b.ne_zero (by rw [← ha2, h0, zero_pow two_ne_zero])
  exact ⟨Units.mk0 a ha0, Units.ext (by simpa [sq] using ha2)⟩

private lemma exists_fixed_onePoint {K : Type*} [Field K] [DecidableEq K] [IsAlgClosed K]
    (g : PGL(2, K)) : ∃ x : OnePoint K, g • x = x := by
  induction g using ProjGenLinGroup.induction_on with | mk M =>
  by_cases h10 : (M : Matrix (Fin 2) (Fin 2) K) 1 0 = 0
  · exact ⟨∞, by rw [OnePoint.pglMk_smul, OnePoint.smul_infty_eq_self_iff]; exact h10⟩
  · let Q : K[X] := C (M.1 1 1 - M.1 0 0) * X - C (M.1 0 1)
    let P : K[X] := C (M.1 1 0) * X ^ 2 + Q
    have hdeg : P.degree ≠ 0 := by
      have hlt : Q.degree < (C (M.1 1 0) * X ^ 2).degree := by
        rw [Polynomial.degree_C_mul_X_pow 2 h10]
        calc Q.degree
            ≤ max (C (M.1 1 1 - M.1 0 0) * X).degree (C (M.1 0 1)).degree :=
              Polynomial.degree_sub_le _ _
          _ ≤ 1 := max_le ((Polynomial.degree_mul_le _ _).trans
              (add_le_add Polynomial.degree_C_le Polynomial.degree_X_le))
              (Polynomial.degree_C_le.trans (by norm_num))
          _ < 2 := by norm_num
      rw [Polynomial.degree_add_eq_left_of_degree_lt hlt, Polynomial.degree_C_mul_X_pow 2 h10]
      norm_num
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_root P hdeg
    have hz_eq : M.1 1 0 * z ^ 2 + (M.1 1 1 - M.1 0 0) * z - M.1 0 1 = 0 := by
      rw [add_sub_assoc]; simpa [P, Q] using hz
    have hden : M.1 1 0 * z + M.1 1 1 ≠ 0 := fun h0 ↦ by
      have hnum : M.1 0 0 * z + M.1 0 1 = 0 := by linear_combination -hz_eq + z * h0
      have hmul : M.1 *ᵥ ![z, 1] = 0 := by
        ext i; fin_cases i
        · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using hnum
        · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using h0
      have hv0 : (![z, 1] : Fin 2 → K) = 0 := by
        calc (![z, 1] : Fin 2 → K) = (M⁻¹.1 * M.1) *ᵥ ![z, 1] := by simp
          _ = M⁻¹.1 *ᵥ (M.1 *ᵥ ![z, 1]) := (Matrix.mulVec_mulVec _ _ _).symm
          _ = 0 := by rw [hmul, Matrix.mulVec_zero]
      exact one_ne_zero (congrFun hv0 1)
    refine ⟨(z : OnePoint K), ?_⟩
    rw [OnePoint.pglMk_smul, OnePoint.smul_some_eq_ite,
      ite_eq_right_iff.mpr (fun h ↦ absurd h hden), OnePoint.coe_eq_coe, div_eq_iff hden]
    linear_combination -hz_eq

private lemma exists_two_ne_onePoint' {K : Type*} [Field K] (x₀ : OnePoint K) :
    ∃ y z : OnePoint K, x₀ ≠ y ∧ x₀ ≠ z ∧ y ≠ z := by
  induction x₀ using OnePoint.rec with
  | infty => exact ⟨(0 : K), (1 : K), OnePoint.infty_ne_coe _, OnePoint.infty_ne_coe _,
      fun h ↦ zero_ne_one (OnePoint.coe_eq_coe.mp h)⟩
  | coe a => exact ⟨((a + 1 : K) : OnePoint K), ∞,
      fun h ↦ one_ne_zero (add_eq_left.mp (OnePoint.coe_eq_coe.mp h).symm),
      OnePoint.coe_ne_infty _, OnePoint.coe_ne_infty _⟩

private lemma exists_third_ne_onePoint' {K : Type*} [Field K] {x₀ x₁ : OnePoint K}
    (h01 : x₀ ≠ x₁) : ∃ x₂ : OnePoint K, x₂ ≠ x₀ ∧ x₂ ≠ x₁ := by
  induction x₀ using OnePoint.rec with
  | infty =>
    induction x₁ using OnePoint.rec with
    | infty => exact absurd rfl h01
    | coe a => exact ⟨((a + 1 : K) : OnePoint K), OnePoint.coe_ne_infty _,
        fun h ↦ one_ne_zero (add_eq_left.mp (OnePoint.coe_eq_coe.mp h))⟩
  | coe a =>
    induction x₁ using OnePoint.rec with
    | infty => exact ⟨((a + 1 : K) : OnePoint K),
        fun h ↦ one_ne_zero (add_eq_left.mp (OnePoint.coe_eq_coe.mp h)), OnePoint.coe_ne_infty _⟩
    | coe _ => exact ⟨∞, OnePoint.infty_ne_coe _, OnePoint.infty_ne_coe _⟩

private lemma fixedBy_pair_of_coprime_order {K : Type*} [Field K] [DecidableEq K] [IsAlgClosed K]
    {g : PGL(2, K)} (hg1 : g ≠ 1) {m : ℕ} (hm0 : m ≠ 0) (hgm : g ^ m = 1)
    (hcop : ringChar K = 0 ∨ ¬ ringChar K ∣ m) :
    ∃ x₀ x₁ : OnePoint K, x₀ ≠ x₁ ∧ MulAction.fixedBy (OnePoint K) g = {x₀, x₁} := by
  obtain ⟨x₀, hx₀⟩ := exists_fixed_onePoint g
  obtain ⟨y, z, hxy, hxz, hyz⟩ := exists_two_ne_onePoint' x₀
  obtain ⟨c, -, -, hc⟩ := OnePoint.exists_pgl_smul_eq_zero_one_infty hyz hxy.symm hxz.symm
  let h : PGL(2, K) := c * g * c⁻¹
  have hh1 : h ≠ 1 := fun heq ↦ hg1 (by calc g = c⁻¹ * h * c := by dsimp [h]; group
    _ = 1 := by rw [heq]; group)
  have hhm : h ^ m = 1 := by
    have hpow : ∀ k : ℕ, h ^ k = c * g ^ k * c⁻¹ := fun k ↦ by
      induction k with
      | zero => simp
      | succ k ih => rw [pow_succ, ih, pow_succ]; dsimp [h]; group
    rw [hpow m, hgm, mul_one, mul_inv_cancel]
  have hh_inf : h • (∞ : OnePoint K) = ∞ := by
    have hc_inv : c⁻¹ • (∞ : OnePoint K) = x₀ := by
      calc c⁻¹ • (∞ : OnePoint K) = c⁻¹ • (c • x₀) := congrArg (c⁻¹ • ·) hc.symm
        _ = x₀ := inv_smul_smul c x₀
    dsimp [h]; rw [mul_smul, mul_smul, hc_inv, hx₀, hc]
  obtain ⟨M, hM_eq⟩ := mk_surjective h
  have h10 : M.1 1 0 = 0 := by
    rw [← OnePoint.smul_infty_eq_self_iff, ← OnePoint.pglMk_smul, hM_eq]; exact hh_inf
  have hdet : M.1 0 0 * M.1 1 1 ≠ 0 := by
    have hdet0 : M.1.det ≠ 0 := M.det.ne_zero
    rwa [Matrix.det_fin_two, h10, mul_zero, sub_zero] at hdet0
  have h00_ne : M.1 0 0 ≠ 0 := left_ne_zero_of_mul hdet
  have h11_ne : M.1 1 1 ≠ 0 := right_ne_zero_of_mul hdet
  have hdiag_ne : M.1 0 0 ≠ M.1 1 1 := fun hdiag ↦ by
    let u : K := (M.1 0 0)⁻¹ * M.1 0 1
    have hu_ne : u ≠ 0 := fun hu0 ↦ by
      have h01 : M.1 0 1 = 0 := by
        calc M.1 0 1 = M.1 0 0 * u := (mul_inv_cancel_left₀ h00_ne _).symm
          _ = 0 := by rw [hu0, mul_zero]
      have hM_sc : M = GeneralLinearGroup.scalar (Fin 2) (Units.mk0 (M.1 0 0) h00_ne) := by
        apply Units.ext; ext i j; fin_cases i <;> fin_cases j <;>
          simp [GeneralLinearGroup.coe_scalar, h01, h10, hdiag]
      exact hh1 (by rw [← hM_eq, hM_sc, mk_scalar])
    let U : GL (Fin 2) K :=
      { val := Matrix.of ![![1, u], ![0, 1]]
        inv := Matrix.of ![![1, -u], ![0, 1]]
        val_inv := by
          ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
        inv_val := by
          ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] }
    have hMU : mk M = mk U := by
      symm; rw [mk_eq_mk_iff]
      refine ⟨Units.mk0 (M.1 0 0) h00_ne, Units.ext ?_⟩
      ext i j; fin_cases i <;> fin_cases j
      · simp [GeneralLinearGroup.coe_scalar, U]
      · simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Units.val_mul,
          GeneralLinearGroup.coe_scalar, Units.val_mk0, Matrix.scalar_apply,
          Matrix.mul_diagonal, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          U, u, hdiag]
        rw [mul_comm ((M.1 1 1)⁻¹) _, mul_assoc, inv_mul_cancel₀ h11_ne, mul_one]
      · simp [GeneralLinearGroup.coe_scalar, U, h10]
      · simp [GeneralLinearGroup.coe_scalar, U, hdiag]
    have hUpow : ∀ k : ℕ, (U ^ k : GL (Fin 2) K).1 = Matrix.of ![![1, (k : K) * u], ![0, 1]] := by
      intro k; induction k with
      | zero => ext i j; fin_cases i <;> fin_cases j <;> simp
      | succ k ih =>
        rw [pow_succ, Units.val_mul, ih]
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [U, Matrix.mul_apply, Fin.sum_univ_two]
        ring
    have hUm : mk (U ^ m) = 1 := by rw [map_pow, ← hMU, hM_eq, hhm]
    rw [mk_eq_one, GeneralLinearGroup.center_eq_range_scalar] at hUm
    obtain ⟨d, hd⟩ := hUm
    have h01 : (m : K) * u = 0 := by
      have := congrArg (fun X : GL (Fin 2) K ↦ X.1 0 1) hd
      simpa [GeneralLinearGroup.coe_scalar, hUpow] using this.symm
    have hdvd : ringChar K ∣ m := (ringChar.spec K m).mp ((mul_eq_zero.mp h01).resolve_right hu_ne)
    exact hcop.elim (fun h0 ↦ hm0 (zero_dvd_iff.mp (h0 ▸ hdvd))) (fun hnd ↦ hnd hdvd)
  let z₁ : K := M.1 0 1 / (M.1 1 1 - M.1 0 0)
  have hz₁_den : M.1 1 0 * z₁ + M.1 1 1 ≠ 0 := by simpa [h10] using h11_ne
  have hh_z₁ : h • (z₁ : OnePoint K) = z₁ := by
    rw [← hM_eq, OnePoint.pglMk_smul, OnePoint.smul_some_eq_ite,
      ite_eq_right_iff.mpr (fun h' ↦ absurd h' hz₁_den), OnePoint.coe_eq_coe, div_eq_iff hz₁_den]
    have hne : M.1 1 1 - M.1 0 0 ≠ 0 := sub_ne_zero.mpr hdiag_ne.symm
    dsimp [z₁]; rw [h10, zero_mul, zero_add]; field_simp [hne]; ring
  let x₁ : OnePoint K := c⁻¹ • (z₁ : OnePoint K)
  have h01 : x₀ ≠ x₁ := fun heq ↦ by
    have := congrArg (c • ·) heq; rw [hc, smul_inv_smul] at this
    exact OnePoint.infty_ne_coe _ this
  have hx₁ : g • x₁ = x₁ := by
    have hg_eq : g = c⁻¹ * h * c := by dsimp [h]; group
    dsimp [x₁]; rw [hg_eq, mul_smul, mul_smul, smul_inv_smul, hh_z₁]
  refine ⟨x₀, x₁, h01, ?_⟩
  ext w; rw [MulAction.mem_fixedBy, Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨fun hw ↦ ?_, by rintro (rfl | rfl) <;> assumption⟩
  by_contra hnot; push Not at hnot
  have hbot := OnePoint.fixingSubgroup_pgl_eq_bot (K := K) h01 hnot.1.symm hnot.2.symm
  have hg_mem : g ∈ fixingSubgroup PGL(2, K) {x₀, x₁, w} := by
    simp [mem_fixingSubgroup_iff, hx₀, hx₁, hw]
  rw [hbot, Subgroup.mem_bot] at hg_mem; exact hg1 hg_mem

private lemma eq_pglDiag_of_fixes_zero_infty {K : Type*} [Field K] [DecidableEq K]
    {g : PGL(2, K)} (h0 : g • ((0 : K) : OnePoint K) = (0 : K))
    (hinf : g • (∞ : OnePoint K) = ∞) :
    ∃ ω : Kˣ, g = pglDiag ω := by
  obtain ⟨M, rfl⟩ := mk_surjective g
  rw [OnePoint.pglMk_smul, OnePoint.smul_infty_eq_self_iff] at hinf
  rw [OnePoint.pglMk_smul, OnePoint.smul_some_eq_ite, mul_zero, zero_add] at h0
  have h11 : M.1 1 1 ≠ 0 := fun h11_0 ↦ by simp [h11_0, OnePoint.infty_ne_coe] at h0
  simp only [h11, ↓reduceIte, OnePoint.coe_eq_coe, div_eq_zero_iff, or_false] at h0
  have h01 : M.1 0 1 = 0 := by simpa using h0
  have h00 : M.1 0 0 ≠ 0 := fun h00_0 ↦ M.det.ne_zero (by
    have hd : M.1.det = 0 := by rw [Matrix.det_fin_two, h00_0, h01]; simp
    exact hd)
  refine ⟨Units.mk0 (M.1 0 0 * (M.1 1 1)⁻¹) (mul_ne_zero h00 (inv_ne_zero h11)), ?_⟩
  symm
  rw [pglDiag_apply]
  apply mk_eq_mk_of_mul_scalar' (Units.mk0 (M.1 1 1) h11)
  ext r c; fin_cases r <;> fin_cases c <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, h01, hinf, h11]

private lemma eq_antidiag_of_swaps_zero_infty {K : Type*} [Field K] [DecidableEq K]
    {g : PGL(2, K)} (h0 : g • ((0 : K) : OnePoint K) = ∞)
    (hinf : g • (∞ : OnePoint K) = (0 : K)) :
    ∃ b : Kˣ, g = pglDiag b * pglSwap K := by
  obtain ⟨M, rfl⟩ := mk_surjective g
  rw [OnePoint.pglMk_smul, OnePoint.smul_some_eq_ite, mul_zero, zero_add] at h0
  have h11 : M.1 1 1 = 0 := by by_contra hne; simp [hne, OnePoint.coe_ne_infty] at h0
  rw [OnePoint.pglMk_smul, OnePoint.smul_infty_eq_ite] at hinf
  have h10 : M.1 1 0 ≠ 0 := fun h10_0 ↦ by simp [h10_0, OnePoint.infty_ne_coe] at hinf
  simp only [h10, ↓reduceIte, OnePoint.coe_eq_coe, div_eq_zero_iff, or_false] at hinf
  have h01 : M.1 0 1 ≠ 0 := fun h01_0 ↦ M.det.ne_zero (by
    have hd : M.1.det = 0 := by rw [Matrix.det_fin_two, hinf, h01_0]; simp
    exact hd)
  refine ⟨Units.mk0 (M.1 0 1 * (M.1 1 0)⁻¹) (mul_ne_zero h01 (inv_ne_zero h10)), ?_⟩
  symm
  rw [pglDiag_apply, pglSwap, ← map_mul]
  apply mk_eq_mk_of_mul_scalar' (Units.mk0 (M.1 1 0) h10)
  ext r c; fin_cases r <;> fin_cases c <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply,
      hinf, h11, h10]

private lemma conj_to_pglDiag_of_coprime_order {K : Type*} [Field K] [DecidableEq K] [IsAlgClosed K]
    {g : PGL(2, K)} (hg1 : g ≠ 1) {m : ℕ} (hm0 : m ≠ 0) (hgm : g ^ m = 1)
    (hcop : ringChar K = 0 ∨ ¬ ringChar K ∣ m) :
    ∃ (c : PGL(2, K)) (ω : Kˣ),
      c * g * c⁻¹ = pglDiag ω ∧ orderOf ω = orderOf g ∧
      MulAction.fixedBy (OnePoint K) (c * g * c⁻¹) = {((0 : K) : OnePoint K), ∞} := by
  obtain ⟨x₀, x₁, h01, hfix⟩ := fixedBy_pair_of_coprime_order hg1 hm0 hgm hcop
  obtain ⟨x₂, hx20, hx21⟩ := exists_third_ne_onePoint' h01
  obtain ⟨c, hc0, -, hc1⟩ := OnePoint.exists_pgl_smul_eq_zero_one_infty hx20.symm h01 hx21
  have hfix' : MulAction.fixedBy (OnePoint K) (c * g * c⁻¹) = {((0 : K) : OnePoint K), ∞} := by
    ext y; rw [MulAction.mem_fixedBy]
    have hiff : (c * g * c⁻¹) • y = y ↔ c⁻¹ • y ∈ MulAction.fixedBy (OnePoint K) g := by
      rw [MulAction.mem_fixedBy, mul_smul, mul_smul]
      exact ⟨fun h ↦ by simpa using congrArg (c⁻¹ • ·) h,
        fun h ↦ by rw [h, smul_inv_smul]⟩
    rw [hiff, hfix, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_insert_iff,
      Set.mem_singleton_iff, ← hc0, ← hc1]
    refine ⟨fun h ↦ h.elim (fun h' ↦ Or.inl (by simpa using congrArg (c • ·) h'))
        (fun h' ↦ Or.inr (by simpa using congrArg (c • ·) h')), ?_⟩
    rintro (rfl | rfl)
    · exact Or.inl (inv_smul_smul c x₀)
    · exact Or.inr (inv_smul_smul c x₁)
  have h0_fix : (c * g * c⁻¹) • ((0 : K) : OnePoint K) = (0 : K) := by
    change ((0 : K) : OnePoint K) ∈ MulAction.fixedBy (OnePoint K) (c * g * c⁻¹)
    rw [hfix']; simp
  have hinf_fix : (c * g * c⁻¹) • (∞ : OnePoint K) = ∞ := by
    change (∞ : OnePoint K) ∈ MulAction.fixedBy (OnePoint K) (c * g * c⁻¹)
    rw [hfix']; simp
  obtain ⟨ω, hω⟩ := eq_pglDiag_of_fixes_zero_infty h0_fix hinf_fix
  have hord : orderOf ω = orderOf g := by
    have hconj_ord : orderOf (c * g * c⁻¹) = orderOf g := (MulAut.conj c).orderOf_eq g
    rw [← orderOf_injective pglDiag pglDiag_injective ω, ← hω, hconj_ord]
  exact ⟨c, ω, hω, hord, hfix'⟩

private lemma natCard_map_conj {G : Type*} [Group G] (H : Subgroup G) (c : G) :
    Nat.card (H.map (MulAut.conj c).toMonoidHom) = Nat.card H :=
  (Nat.card_congr (Subgroup.equivMapOfInjective H _ (MulAut.conj c).injective).toEquiv).symm

private lemma map_conj_trans {G : Type*} [Group G] (H : Subgroup G) (a b : G) :
    (H.map (MulAut.conj a).toMonoidHom).map (MulAut.conj b).toMonoidHom =
      H.map (MulAut.conj (b * a)).toMonoidHom := by
  rw [Subgroup.map_map]
  congr 1
  ext x; simp [MulAut.conj_apply, mul_assoc]

private lemma map_conj_symm {G : Type*} [Group G] {H₁ H₂ : Subgroup G} {c : G}
    (h : H₁.map (MulAut.conj c).toMonoidHom = H₂) :
    H₂.map (MulAut.conj c⁻¹).toMonoidHom = H₁ := by
  rw [← h, map_conj_trans, inv_mul_cancel, map_one]
  exact Subgroup.map_id H₁

end Helpers

/-! ### 2. Cyclic and dihedral subgroup conjugacy -/

section CyclicAndDihedral

private def stdCyclic (K : Type*) [Field K] (m : ℕ) : Subgroup PGL(2, K) :=
  ((powMonoidHom m : Kˣ →* Kˣ).ker).map pglDiag

private lemma natCard_stdCyclic_le {K : Type*} [Field K] {m : ℕ} (hm : 1 ≤ m) :
    Finite (stdCyclic K m) ∧ Nat.card (stdCyclic K m) ≤ m := by
  classical
  let P : K[X] := X ^ m - C (1 : K)
  have hP0 : P ≠ 0 := Polynomial.X_pow_sub_C_ne_zero (by omega : 0 < m) (1 : K)
  let R : Finset K := P.roots.toFinset
  have hR_card : R.card ≤ m := by
    calc R.card ≤ P.roots.card := Multiset.toFinset_card_le _
      _ ≤ P.natDegree := Polynomial.card_roots' P
      _ = m := by dsimp [P]; exact Polynomial.natDegree_X_pow_sub_C (1 : K)
  let f : (powMonoidHom m : Kˣ →* Kˣ).ker → R := fun u ↦
    ⟨(u.1 : K), Multiset.mem_toFinset.mpr <|
      (Polynomial.mem_roots hP0).mpr <| by
        have hum : u.1 ^ m = 1 := u.2
        have hval : (u.1 : K) ^ m = 1 := by simpa using congrArg (Units.val : Kˣ → K) hum
        simp [P, hval]⟩
  have hf_inj : Function.Injective f := fun u₁ u₂ hu ↦
    Subtype.ext (Units.ext (congrArg Subtype.val hu))
  have hfin_ker : Finite (powMonoidHom m : Kˣ →* Kˣ).ker := Finite.of_injective f hf_inj
  have hcard_ker : Nat.card (powMonoidHom m : Kˣ →* Kˣ).ker ≤ m :=
    (Nat.card_le_card_of_injective f hf_inj).trans (by simpa using hR_card)
  let e := Subgroup.equivMapOfInjective (powMonoidHom m : Kˣ →* Kˣ).ker pglDiag pglDiag_injective
  exact ⟨Finite.of_equiv _ e.toEquiv, (Nat.card_congr e.toEquiv.symm).trans_le hcard_ker⟩

private lemma conj_to_stdCyclic {K : Type*} [Field K] [IsAlgClosed K]
    (G : Subgroup PGL(2, K)) [Finite G] [IsCyclic G]
    (hcop : ringChar K = 0 ∨ ¬ ringChar K ∣ Nat.card G) :
    ∃ c : PGL(2, K), G.map (MulAut.conj c).toMonoidHom = stdCyclic K (Nat.card G) := by
  classical
  set m := Nat.card G
  have hm_pos : 1 ≤ m := Nat.card_pos
  obtain ⟨hfin_std, hcard_std_le⟩ := natCard_stdCyclic_le (K := K) hm_pos
  by_cases hm1 : m = 1
  · refine ⟨1, ?_⟩
    have hG_bot : G = ⊥ := Subgroup.eq_bot_of_card_eq G hm1
    have hstd_bot : stdCyclic K m = ⊥ := by
      have hle1 : Nat.card (stdCyclic K m) ≤ 1 := hm1 ▸ hcard_std_le
      have hge1 : 1 ≤ Nat.card (stdCyclic K m) := Nat.card_pos
      exact Subgroup.eq_bot_of_card_eq _ (Nat.le_antisymm hle1 hge1)
    rw [hG_bot, hstd_bot, Subgroup.map_bot]
  · obtain ⟨g₀, hg₀_ord⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := G)
    have hg₀_coe_ord : orderOf (g₀ : PGL(2, K)) = m := by rw [Subgroup.orderOf_coe, hg₀_ord]
    have hg₀_ne1 : (g₀ : PGL(2, K)) ≠ 1 := fun h1 ↦ by
      rw [h1, orderOf_one] at hg₀_coe_ord; exact hm1 hg₀_coe_ord.symm
    have hg₀_pow : (g₀ : PGL(2, K)) ^ m = 1 := hg₀_coe_ord ▸ pow_orderOf_eq_one (g₀ : PGL(2, K))
    obtain ⟨c, ω, hω, hω_ord, -⟩ :=
      conj_to_pglDiag_of_coprime_order hg₀_ne1 (by omega) hg₀_pow hcop
    have hω_pow : ω ^ m = 1 := by
      rw [hg₀_coe_ord] at hω_ord; exact hω_ord ▸ pow_orderOf_eq_one ω
    have hg₀_gen : Subgroup.zpowers g₀ = ⊤ :=
      Subgroup.eq_of_le_of_card_ge le_top
        (by rw [Nat.card_zpowers, hg₀_ord, Subgroup.card_top])
    have hG_eq : G = Subgroup.zpowers (g₀ : PGL(2, K)) := by
      ext x
      constructor
      · intro hx
        have hmem : (⟨x, hx⟩ : G) ∈ Subgroup.zpowers g₀ := by rw [hg₀_gen]; trivial
        obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hmem
        exact Subgroup.mem_zpowers_iff.mpr ⟨k, by simpa using congrArg Subtype.val hk⟩
      · intro hx
        obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hx
        exact G.zpow_mem g₀.2 k
    have hle : G.map (MulAut.conj c).toMonoidHom ≤ stdCyclic K m := by
      rw [hG_eq]
      rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩
      have hpow : c * (g₀ : PGL(2, K)) ^ k * c⁻¹ = pglDiag (ω ^ k) := by
        rw [← MulAut.conj_apply, map_zpow, MulAut.conj_apply, hω, map_zpow]
      rw [MulEquiv.coe_toMonoidHom, MulAut.conj_apply, hpow, map_zpow]
      exact (stdCyclic K m).zpow_mem ⟨ω, hω_pow, rfl⟩ k
    have hcard_map : Nat.card (G.map (MulAut.conj c).toMonoidHom) = m :=
      natCard_map_conj G c
    exact ⟨c, Subgroup.eq_of_le_of_card_ge hle (by omega)⟩

/-- Over an algebraically closed field $K$, any two finite cyclic subgroups $G_1, G_2 \le
\mathrm{PGL}_2(K)$ of equal cardinality coprime to $\mathrm{char}(K)$ are conjugate in
$\mathrm{PGL}_2(K)$. -/
theorem exists_conj_of_isCyclic_card_eq {K : Type*} [Field K] [IsAlgClosed K]
    (G₁ G₂ : Subgroup PGL(2, K)) [Finite G₁] [IsCyclic G₁] [IsCyclic G₂]
    (hcard : Nat.card G₁ = Nat.card G₂)
    (hcop : ringChar K = 0 ∨ ¬ ringChar K ∣ Nat.card G₁) :
    ∃ c : PGL(2, K), G₂ = G₁.map (MulAut.conj c).toMonoidHom := by
  have : Finite G₂ := Nat.finite_of_card_ne_zero (hcard ▸ Nat.card_pos.ne')
  obtain ⟨c₁, hc₁⟩ := conj_to_stdCyclic G₁ hcop
  obtain ⟨c₂, hc₂⟩ := conj_to_stdCyclic G₂ (hcard ▸ hcop)
  rw [← hcard] at hc₂
  refine ⟨c₂⁻¹ * c₁, ?_⟩
  rw [← map_conj_trans, hc₁, ← hc₂]
  exact (map_conj_symm rfl).symm

/-- Over an algebraically closed field $K$ with $\mathrm{char}(K) \ne 2$, every Klein four-subgroup
of $\mathrm{PGL}_2(K)$ is conjugate to `stdKleinFour K`. -/
theorem exists_conj_stdKleinFour_of_isKleinFour {K : Type*} [Field K] [IsAlgClosed K]
    (h2 : (2 : K) ≠ 0) (V : Subgroup PGL(2, K)) (hV : IsKleinFour V) :
    ∃ c : PGL(2, K), V = (stdKleinFour K).map (MulAut.conj c).toMonoidHom := by
  classical
  have hfinV : Finite V := Nat.finite_of_card_ne_zero (by rw [hV.card_four]; decide)
  let _ : Fintype V := Fintype.ofFinite V
  have hex_v0 : ∃ v₀ : V, v₀ ≠ 1 := by
    by_contra hall
    push Not at hall
    have hle1 : (Finset.univ : Finset V).card ≤ ({1} : Finset V).card :=
      Finset.card_le_card fun x _ ↦ by simp [hall x]
    have hc4 : (Finset.univ : Finset V).card = 4 := by
      rw [Finset.card_univ, ← Nat.card_eq_fintype_card, hV.card_four]
    have hc1 : ({1} : Finset V).card = 1 := Finset.card_singleton 1
    omega
  obtain ⟨v₀, hv₀_ne1⟩ := hex_v0
  have hex_v1 : ∃ v₁ : V, v₁ ≠ 1 ∧ v₁ ≠ v₀ := by
    by_contra hall
    push Not at hall
    have hle2 : (Finset.univ : Finset V).card ≤ ({1, v₀} : Finset V).card :=
      Finset.card_le_card fun x _ ↦ by
        by_cases hx1 : x = 1
        · simp [hx1]
        · simp [hall x hx1]
    have hc4 : (Finset.univ : Finset V).card = 4 := by
      rw [Finset.card_univ, ← Nat.card_eq_fintype_card, hV.card_four]
    have hc2 : ({1, v₀} : Finset V).card ≤ 2 := Finset.card_insert_le _ _
    omega
  obtain ⟨v₁, hv₁_ne1, hv₁_ne_v₀⟩ := hex_v1
  have hsq : ∀ x : V, x ^ 2 = 1 := fun x ↦ by
    have he := hV.exponent_two
    have hp := Monoid.pow_exponent_eq_one x
    rwa [he] at hp
  have hcommV : ∀ x y : V, x * y = y * x := fun x y ↦ by
    have hx := inv_eq_of_mul_eq_one_right (by simpa [sq] using hsq x)
    have hy := inv_eq_of_mul_eq_one_right (by simpa [sq] using hsq y)
    have hyx : (y * x) * (y * x) = 1 := by simpa [sq] using hsq (y * x)
    calc x * y = y⁻¹ * ((y * x) * (y * x)) * x⁻¹ := by group
      _ = y⁻¹ * 1 * x⁻¹ := by rw [hyx]
      _ = y * x := by rw [mul_one, hy, hx]
  have hv₀_coe_ne1 : (v₀ : PGL(2, K)) ≠ 1 := fun h ↦ hv₀_ne1 (Subtype.ext h)
  have hv₁_coe_ne1 : (v₁ : PGL(2, K)) ≠ 1 := fun h ↦ hv₁_ne1 (Subtype.ext h)
  have hv₀_coe_sq : (v₀ : PGL(2, K)) ^ 2 = 1 := by simpa using congrArg Subtype.val (hsq v₀)
  have hv₁_coe_sq : (v₁ : PGL(2, K)) ^ 2 = 1 := by simpa using congrArg Subtype.val (hsq v₁)
  have hcop2 : ringChar K = 0 ∨ ¬ ringChar K ∣ 2 :=
    Or.inr (mt (ringChar.spec K 2).mpr (by exact_mod_cast h2))
  obtain ⟨c₁, ω₀, hω₀, hω₀_ord, hfix₀⟩ :=
    conj_to_pglDiag_of_coprime_order hv₀_coe_ne1 two_ne_zero hv₀_coe_sq hcop2
  have hω₀_eq : ω₀ = -1 := by
    have hord2 : orderOf (v₀ : PGL(2, K)) = 2 := orderOf_eq_prime hv₀_coe_sq hv₀_coe_ne1
    rw [hord2] at hω₀_ord
    have hsq1 : (ω₀ : K) ^ 2 = 1 := by
      have hp := hω₀_ord ▸ pow_orderOf_eq_one ω₀
      simpa using congrArg (Units.val : Kˣ → K) hp
    rcases sq_eq_one_iff.mp hsq1 with h1 | hm1
    · exfalso; have : ω₀ = 1 := Units.ext h1; rw [this, orderOf_one] at hω₀_ord; omega
    · exact Units.ext hm1
  rw [hω₀_eq] at hω₀
  let u₁ : PGL(2, K) := c₁ * (v₁ : PGL(2, K)) * c₁⁻¹
  have hu₁_comm : u₁ * pglDiag (-1) = pglDiag (-1) * u₁ := by
    rw [← hω₀]; dsimp [u₁]
    have hc : (v₁ : PGL(2, K)) * (v₀ : PGL(2, K)) = (v₀ : PGL(2, K)) * (v₁ : PGL(2, K)) :=
      congrArg Subtype.val (hcommV v₁ v₀)
    calc (c₁ * ↑v₁ * c₁⁻¹) * (c₁ * ↑v₀ * c₁⁻¹)
        = c₁ * (↑v₁ * ↑v₀) * c₁⁻¹ := by group
      _ = c₁ * (↑v₀ * ↑v₁) * c₁⁻¹ := by rw [hc]
      _ = (c₁ * ↑v₀ * c₁⁻¹) * (c₁ * ↑v₁ * c₁⁻¹) := by group
  have hu₁_ne1 : u₁ ≠ 1 := fun h1 ↦ hv₁_coe_ne1 (by
    calc (v₁ : PGL(2, K)) = c₁⁻¹ * u₁ * c₁ := by dsimp [u₁]; group
      _ = 1 := by rw [h1]; group)
  have hu₁_ne_s0 : u₁ ≠ pglDiag (-1) := fun hs ↦ hv₁_ne_v₀ <| Subtype.ext <| by
    rw [← hω₀] at hs
    calc (v₁ : PGL(2, K)) = c₁⁻¹ * u₁ * c₁ := by dsimp [u₁]; group
      _ = c₁⁻¹ * (c₁ * ↑v₀ * c₁⁻¹) * c₁ := by rw [hs]
      _ = ↑v₀ := by group
  have hu₁_sq : u₁ ^ 2 = 1 := by
    dsimp [u₁]
    calc (c₁ * ↑v₁ * c₁⁻¹) ^ 2 = (c₁ * ↑v₁ * c₁⁻¹) * (c₁ * ↑v₁ * c₁⁻¹) := sq _
      _ = c₁ * (↑v₁ * ↑v₁) * c₁⁻¹ := by group
      _ = 1 := by rw [← sq, hv₁_coe_sq]; group
  have hu₁_pres : ∀ x ∈ ({((0 : K) : OnePoint K), ∞} : Set (OnePoint K)),
      u₁ • x ∈ ({((0 : K) : OnePoint K), ∞} : Set (OnePoint K)) := by
    intro x hx
    rw [← hω₀] at hu₁_comm
    rw [← hfix₀] at hx ⊢
    rw [MulAction.mem_fixedBy, ← mul_smul, ← hu₁_comm, mul_smul, MulAction.mem_fixedBy.mp hx]
  have hu₁_swap : u₁ • ((0 : K) : OnePoint K) = ∞ ∧ u₁ • (∞ : OnePoint K) = (0 : K) := by
    have h0_mem := hu₁_pres ((0 : K) : OnePoint K) (by simp)
    have hinf_mem := hu₁_pres ∞ (by simp)
    rw [Set.mem_insert_iff, Set.mem_singleton_iff] at h0_mem hinf_mem
    cases h0_mem with
    | inl h00 =>
      cases hinf_mem with
      | inl hinf0 =>
        exfalso
        exact OnePoint.coe_ne_infty 0 ((MulAction.injective u₁) (h00.trans hinf0.symm))
      | inr hinfinf =>
        exfalso
        obtain ⟨ω₁, hω₁⟩ := eq_pglDiag_of_fixes_zero_infty h00 hinfinf
        have hω₁_sq : (ω₁ : K) ^ 2 = 1 := by
          have h1 : pglDiag (ω₁ ^ 2) = 1 := by rw [map_pow, ← hω₁, hu₁_sq]
          simpa using congrArg (Units.val : Kˣ → K)
            (pglDiag_injective (h1.trans pglDiag.map_one.symm))
        rcases sq_eq_one_iff.mp hω₁_sq with h1 | hm1
        · exact hu₁_ne1 (by rw [hω₁, show ω₁ = 1 from Units.ext h1, map_one])
        · exact hu₁_ne_s0 (by rw [hω₁, show ω₁ = -1 from Units.ext hm1])
    | inr h0inf =>
      cases hinf_mem with
      | inl hinf0 => exact ⟨h0inf, hinf0⟩
      | inr hinfinf =>
        exfalso
        exact OnePoint.coe_ne_infty 0 ((MulAction.injective u₁) (h0inf.trans hinfinf.symm))
  obtain ⟨b, hb⟩ := eq_antidiag_of_swaps_zero_infty hu₁_swap.1 hu₁_swap.2
  obtain ⟨α, hα⟩ := exists_sq_eq_unit_of_isAlgClosed b⁻¹
  let d : PGL(2, K) := pglDiag α * c₁
  have hd_v0 : d * (v₀ : PGL(2, K)) * d⁻¹ = pglDiag (-1) := by
    dsimp [d]
    calc (pglDiag α * c₁) * ↑v₀ * (pglDiag α * c₁)⁻¹
        = pglDiag α * (c₁ * ↑v₀ * c₁⁻¹) * (pglDiag α)⁻¹ := by group
      _ = pglDiag (α * (-1) * α⁻¹) := by rw [hω₀, ← map_inv, ← map_mul, ← map_mul]
      _ = pglDiag (-1) := by congr 1; rw [mul_right_comm, mul_inv_cancel, one_mul]
  have hd_v1 : d * (v₁ : PGL(2, K)) * d⁻¹ = pglSwap K := by
    dsimp [d]
    calc (pglDiag α * c₁) * ↑v₁ * (pglDiag α * c₁)⁻¹
        = pglDiag α * u₁ * (pglDiag α)⁻¹ := by dsimp [u₁]; group
      _ = pglDiag (α ^ 2 * b) * pglSwap K := by rw [hb, pglDiag_conj_antidiag]
      _ = pglSwap K := by rw [hα, inv_mul_cancel, map_one, one_mul]
  have hstd_le : stdKleinFour K ≤ V.map (MulAut.conj d).toMonoidHom := by
    rw [stdKleinFour_def, Subgroup.closure_le]
    rintro g (rfl | rfl)
    · exact ⟨v₀, v₀.2, hd_v0⟩
    · exact ⟨v₁, v₁.2, hd_v1⟩
  have hcard_eq : Nat.card (V.map (MulAut.conj d).toMonoidHom) = Nat.card (stdKleinFour K) := by
    rw [natCard_map_conj, hV.card_four, card_stdKleinFour h2]
  have : Finite (V.map (MulAut.conj d).toMonoidHom) :=
    Nat.finite_of_card_ne_zero (by rw [hcard_eq, card_stdKleinFour h2]; decide)
  have heq : V.map (MulAut.conj d).toMonoidHom = stdKleinFour K :=
    (Subgroup.eq_of_le_of_card_ge hstd_le (by omega)).symm
  exact ⟨d⁻¹, (map_conj_symm heq).symm⟩

private def stdDihedral (K : Type*) [Field K] (n : ℕ) : Subgroup PGL(2, K) :=
  Subgroup.closure ((stdCyclic K n : Set PGL(2, K)) ∪ {pglSwap K})

private lemma conj_to_stdDihedral_of_three_le {K : Type*} [Field K] [IsAlgClosed K]
    {n : ℕ} (hn : 3 ≤ n) (G : Subgroup PGL(2, K))
    (hcop : ringChar K = 0 ∨ ¬ ringChar K ∣ 2 * n)
    (e : DihedralGroup n ≃* G) :
    ∃ c : PGL(2, K), G.map (MulAut.conj c).toMonoidHom = stdDihedral K n := by
  classical
  have : NeZero n := ⟨by omega⟩
  have hcop_n : ringChar K = 0 ∨ ¬ ringChar K ∣ n :=
    hcop.elim Or.inl fun hnd ↦ Or.inr fun h ↦ hnd (h.trans (dvd_mul_left n 2))
  let rG : G := e (DihedralGroup.r 1)
  let sG : G := e (DihedralGroup.sr 0)
  have hr_ord : orderOf (rG : PGL(2, K)) = n := by
    rw [Subgroup.orderOf_coe, e.orderOf_eq, DihedralGroup.orderOf_r_one]
  have hs_sq : (sG : PGL(2, K)) ^ 2 = 1 := by
    have h1 : (DihedralGroup.sr (0 : ZMod n)) ^ 2 = 1 := by
      rw [sq, DihedralGroup.sr_mul_sr, sub_self, DihedralGroup.r_zero]
    simpa using congrArg (fun x : G ↦ (x : PGL(2, K))) (by rw [← map_pow, h1, map_one] : sG ^ 2 = 1)
  have hsr_conj :
      (sG : PGL(2, K)) * (rG : PGL(2, K)) * (sG : PGL(2, K))⁻¹ = (rG : PGL(2, K))⁻¹ := by
    have hd : DihedralGroup.sr (0 : ZMod n) * DihedralGroup.r 1 *
        (DihedralGroup.sr 0)⁻¹ = (DihedralGroup.r 1)⁻¹ := by
      have hinv : (DihedralGroup.sr (0 : ZMod n))⁻¹ = DihedralGroup.sr 0 :=
        inv_eq_of_mul_eq_one_right (by rw [DihedralGroup.sr_mul_sr, sub_self, DihedralGroup.r_zero])
      rw [hinv, DihedralGroup.sr_mul_r, DihedralGroup.sr_mul_sr, DihedralGroup.inv_r]
      congr 1; ring
    have hed := congrArg (fun x : G ↦ (x : PGL(2, K))) (congrArg e hd)
    simpa only [rG, sG, map_mul, map_inv, Subgroup.coe_mul, Subgroup.coe_inv] using hed
  let C : Subgroup PGL(2, K) := Subgroup.zpowers (rG : PGL(2, K))
  have hcard_C : Nat.card C = n := by rw [Nat.card_zpowers, hr_ord]
  have : Finite C := Nat.finite_of_card_ne_zero (by rw [hcard_C]; omega)
  obtain ⟨c₁, hc₁⟩ := conj_to_stdCyclic C (hcard_C ▸ hcop_n)
  rw [hcard_C] at hc₁
  let r' : PGL(2, K) := c₁ * (rG : PGL(2, K)) * c₁⁻¹
  let s' : PGL(2, K) := c₁ * (sG : PGL(2, K)) * c₁⁻¹
  have hr'_mem : r' ∈ stdCyclic K n := by
    rw [← hc₁]; exact ⟨rG, Subgroup.mem_zpowers _, rfl⟩
  obtain ⟨ω, -, hω⟩ := hr'_mem
  have hr'_ord : orderOf r' = n := by
    dsimp [r']; rw [← MulAut.conj_apply, (MulAut.conj c₁).orderOf_eq, hr_ord]
  have hr'_ne1 : r' ≠ 1 := fun h1 ↦ by rw [h1, orderOf_one] at hr'_ord; omega
  have hr'_sq_ne1 : r' ^ 2 ≠ 1 := fun h2 ↦ by
    have hdvd := orderOf_dvd_iff_pow_eq_one.mpr h2
    rw [hr'_ord] at hdvd
    have hle := Nat.le_of_dvd two_pos hdvd
    omega
  have hr'_pow : r' ^ n = 1 := hr'_ord ▸ pow_orderOf_eq_one r'
  obtain ⟨x₀, x₁, h01, hfix_r'⟩ := fixedBy_pair_of_coprime_order hr'_ne1 (by omega) hr'_pow hcop_n
  have h0_in : ((0 : K) : OnePoint K) ∈ MulAction.fixedBy (OnePoint K) r' := by
    rw [MulAction.mem_fixedBy, ← hω, pglDiag_apply, OnePoint.pglMk_smul, OnePoint.smul_some_eq_ite]
    simp
  have hinf_in : (∞ : OnePoint K) ∈ MulAction.fixedBy (OnePoint K) r' := by
    rw [MulAction.mem_fixedBy, ← hω, pglDiag_apply, OnePoint.pglMk_smul,
      OnePoint.smul_infty_eq_self_iff]
    simp
  have hfix_0_inf : MulAction.fixedBy (OnePoint K) r' = {((0 : K) : OnePoint K), ∞} := by
    rw [hfix_r'] at h0_in hinf_in ⊢
    ext y
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h0_in hinf_in ⊢
    rcases h0_in with h0x0 | h0x1 <;> rcases hinf_in with hix0 | hix1
    · exact False.elim (OnePoint.coe_ne_infty 0 (h0x0.trans hix0.symm))
    · rw [← h0x0, ← hix1]
    · rw [← hix0, ← h0x1]; exact Or.comm
    · exact False.elim (OnePoint.coe_ne_infty 0 (h0x1.trans hix1.symm))
  have hs'_conj : s' * r' * s'⁻¹ = r'⁻¹ := by
    dsimp [r', s']
    calc (c₁ * (sG : PGL(2, K)) * c₁⁻¹) * (c₁ * (rG : PGL(2, K)) * c₁⁻¹) *
            (c₁ * (sG : PGL(2, K)) * c₁⁻¹)⁻¹
        = c₁ * ((sG : PGL(2, K)) * (rG : PGL(2, K)) * (sG : PGL(2, K))⁻¹) * c₁⁻¹ := by group
      _ = c₁ * (rG : PGL(2, K))⁻¹ * c₁⁻¹ := by rw [hsr_conj]
      _ = (c₁ * (rG : PGL(2, K)) * c₁⁻¹)⁻¹ := by group
  have hs'_pres : ∀ x ∈ ({((0 : K) : OnePoint K), ∞} : Set (OnePoint K)),
      s' • x ∈ ({((0 : K) : OnePoint K), ∞} : Set (OnePoint K)) := by
    intro x hx
    rw [← hfix_0_inf, MulAction.mem_fixedBy] at hx ⊢
    have hinv_fix : r'⁻¹ • x = x := by
      calc r'⁻¹ • x = r'⁻¹ • (r' • x) := congrArg (r'⁻¹ • ·) hx.symm
        _ = x := inv_smul_smul r' x
    calc r' • (s' • x) = (r' * s') • x := (mul_smul r' s' x).symm
      _ = (s' * r'⁻¹) • x := by
          have : s' * r'⁻¹ = r' * s' := by
            have hs_sq' : s' * s' = 1 := by
              dsimp [s']
              calc (c₁ * (sG : PGL(2, K)) * c₁⁻¹) * (c₁ * (sG : PGL(2, K)) * c₁⁻¹)
                  = c₁ * ((sG : PGL(2, K)) ^ 2) * c₁⁻¹ := by rw [sq]; group
                _ = 1 := by rw [hs_sq]; group
            have hs_inv : s'⁻¹ = s' := inv_eq_of_mul_eq_one_right hs_sq'
            calc s' * r'⁻¹ = s' * (s' * r' * s'⁻¹) := by rw [hs'_conj]
              _ = (s' * s') * r' * s' := by rw [hs_inv]; group
              _ = r' * s' := by rw [hs_sq', one_mul]
          rw [this]
      _ = s' • (r'⁻¹ • x) := mul_smul s' r'⁻¹ x
      _ = s' • x := by rw [hinv_fix]
  have hs'_swap : s' • ((0 : K) : OnePoint K) = ∞ ∧ s' • (∞ : OnePoint K) = (0 : K) := by
    have h0_mem := hs'_pres ((0 : K) : OnePoint K) (by simp)
    have hinf_mem := hs'_pres ∞ (by simp)
    rw [Set.mem_insert_iff, Set.mem_singleton_iff] at h0_mem hinf_mem
    cases h0_mem with
    | inl h00 =>
      cases hinf_mem with
      | inl hinf0 =>
        exact False.elim (OnePoint.coe_ne_infty 0 ((MulAction.injective s') (h00.trans hinf0.symm)))
      | inr hinfinf =>
        exfalso
        obtain ⟨β, hβ⟩ := eq_pglDiag_of_fixes_zero_infty h00 hinfinf
        have hcomm : s' * r' = r' * s' := by
          rw [hβ, ← hω, ← map_mul, ← map_mul, mul_comm]
        have hcomm_conj : s' * r' * s'⁻¹ = r' := by rw [hcomm, mul_inv_cancel_right]
        rw [hs'_conj] at hcomm_conj
        exact hr'_sq_ne1 (by rw [sq]; exact mul_eq_one_iff_inv_eq.mpr hcomm_conj)
    | inr h0inf =>
      cases hinf_mem with
      | inl hinf0 => exact ⟨h0inf, hinf0⟩
      | inr hinfinf =>
        exact False.elim (OnePoint.coe_ne_infty 0
          ((MulAction.injective s') (h0inf.trans hinfinf.symm)))
  obtain ⟨b, hb⟩ := eq_antidiag_of_swaps_zero_infty hs'_swap.1 hs'_swap.2
  obtain ⟨α, hα⟩ := exists_sq_eq_unit_of_isAlgClosed b⁻¹
  let d : PGL(2, K) := pglDiag α * c₁
  have hd_s : d * (sG : PGL(2, K)) * d⁻¹ = pglSwap K := by
    dsimp [d]
    calc (pglDiag α * c₁) * ↑sG * (pglDiag α * c₁)⁻¹
        = pglDiag α * s' * (pglDiag α)⁻¹ := by dsimp [s']; group
      _ = pglDiag (α ^ 2 * b) * pglSwap K := by rw [hb, pglDiag_conj_antidiag]
      _ = pglSwap K := by rw [hα, inv_mul_cancel, map_one, one_mul]
  have hd_cyc : C.map (MulAut.conj d).toMonoidHom = stdCyclic K n := by
    change C.map (MulAut.conj (pglDiag α * c₁)).toMonoidHom = stdCyclic K n
    rw [← map_conj_trans, hc₁]
    ext g
    simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
    constructor
    · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
      refine ⟨u, hu, ?_⟩
      rw [← map_inv, ← map_mul, ← map_mul]
      congr 1; rw [mul_right_comm, mul_inv_cancel, one_mul]
    · rintro ⟨u, hu, rfl⟩
      refine ⟨pglDiag u, ⟨u, hu, rfl⟩, ?_⟩
      rw [← map_inv, ← map_mul, ← map_mul]
      congr 1; rw [mul_right_comm, mul_inv_cancel, one_mul]
  have hG_gen : G = Subgroup.closure ((C : Set PGL(2, K)) ∪ {(sG : PGL(2, K))}) := by
    apply le_antisymm
    · intro x hx
      obtain ⟨y, hy⟩ := e.surjective ⟨x, hx⟩
      have hval : (e y : PGL(2, K)) = x := congrArg Subtype.val hy
      rw [← hval]
      rcases y with i | i
      · have hri : DihedralGroup.r i = DihedralGroup.r 1 ^ i.val := by
          rw [DihedralGroup.r_one_pow, ZMod.natCast_zmod_val]
        rw [hri, map_pow, Subgroup.coe_pow]
        exact Subgroup.pow_mem _
          (Subgroup.subset_closure (Or.inl (Subgroup.mem_zpowers _))) i.val
      · have hsri : DihedralGroup.sr i = DihedralGroup.r (-i) * DihedralGroup.sr 0 := by
          rw [DihedralGroup.r_mul_sr, zero_sub, neg_neg]
        have hrneg : DihedralGroup.r (-i) = DihedralGroup.r 1 ^ (-i).val := by
          rw [DihedralGroup.r_one_pow, ZMod.natCast_zmod_val]
        rw [hsri, hrneg, map_mul, map_pow, Subgroup.coe_mul, Subgroup.coe_pow]
        exact Subgroup.mul_mem _
          (Subgroup.pow_mem _
            (Subgroup.subset_closure (Or.inl (Subgroup.mem_zpowers _))) (-i).val)
          (Subgroup.subset_closure (Or.inr rfl))
    · rw [Subgroup.closure_le]
      rintro x (hxC | rfl)
      · exact (Subgroup.zpowers_le.mpr rG.2) hxC
      · exact sG.2
  refine ⟨d, ?_⟩
  rw [hG_gen, MonoidHom.map_closure, Set.image_union, Set.image_singleton, stdDihedral]
  have himg : (MulAut.conj d).toMonoidHom '' (C : Set PGL(2, K)) =
      (stdCyclic K n : Set PGL(2, K)) := by
    rw [← hd_cyc]; rfl
  rw [himg, MulEquiv.coe_toMonoidHom, MulAut.conj_apply, hd_s]

/-- Over an algebraically closed field $K$, any two subgroups $G_1, G_2 \le \mathrm{PGL}_2(K)$
isomorphic to `DihedralGroup n` ($n \ge 2$) of order $2n$ coprime to $\mathrm{char}(K)$ are
conjugate in $\mathrm{PGL}_2(K)$. -/
theorem exists_conj_of_mulEquiv_dihedralGroup {K : Type*} [Field K] [IsAlgClosed K]
    {n : ℕ} (hn : 2 ≤ n) (G₁ G₂ : Subgroup PGL(2, K))
    (hcop : ringChar K = 0 ∨ ¬ ringChar K ∣ 2 * n)
    (h₁ : Nonempty (G₁ ≃* DihedralGroup n)) (h₂ : Nonempty (G₂ ≃* DihedralGroup n)) :
    ∃ c : PGL(2, K), G₂ = G₁.map (MulAut.conj c).toMonoidHom := by
  obtain ⟨e₁⟩ := h₁
  obtain ⟨e₂⟩ := h₂
  by_cases hn2 : n = 2
  · subst hn2
    have h2 : (2 : K) ≠ 0 := by
      intro h20
      have hp_dvd : ringChar K ∣ 2 := (ringChar.spec K 2).mp (by exact_mod_cast h20)
      rcases hcop with h0 | hnd
      · rw [h0, zero_dvd_iff] at hp_dvd; omega
      · exact hnd (hp_dvd.trans (dvd_mul_right 2 2))
    have hV_std := isKleinFour_stdKleinFour (K := K) h2
    obtain ⟨e_std⟩ := stdKleinFour_mulEquiv_dihedralGroup_two (K := K) h2
    have hV₁ : IsKleinFour G₁ := by
      have e := e₁.trans e_std.symm
      exact { card_four := (Nat.card_congr e.toEquiv).trans hV_std.card_four
              exponent_two := (Monoid.exponent_eq_of_mulEquiv e).trans hV_std.exponent_two }
    have hV₂ : IsKleinFour G₂ := by
      have e := e₂.trans e_std.symm
      exact { card_four := (Nat.card_congr e.toEquiv).trans hV_std.card_four
              exponent_two := (Monoid.exponent_eq_of_mulEquiv e).trans hV_std.exponent_two }
    obtain ⟨c₁, hc₁⟩ := exists_conj_stdKleinFour_of_isKleinFour h2 G₁ hV₁
    obtain ⟨c₂, hc₂⟩ := exists_conj_stdKleinFour_of_isKleinFour h2 G₂ hV₂
    refine ⟨c₂ * c₁⁻¹, ?_⟩
    rw [hc₂, hc₁, map_conj_trans]
    congr 2; group
  · obtain ⟨c₁, hc₁⟩ := conj_to_stdDihedral_of_three_le (by omega) G₁ hcop e₁.symm
    obtain ⟨c₂, hc₂⟩ := conj_to_stdDihedral_of_three_le (by omega) G₂ hcop e₂.symm
    refine ⟨c₂⁻¹ * c₁, ?_⟩
    rw [← map_conj_trans, hc₁, ← hc₂]
    exact (map_conj_symm rfl).symm

end CyclicAndDihedral

/-! ### 3. Octahedral ($S_4$) and tetrahedral ($A_4$) conjugacy and normalizers -/

section OctahedralAndTetrahedral

private def altFourKlein : Subgroup (alternatingGroup (Fin 4)) where
  carrier := {σ | σ ^ 2 = 1}
  one_mem' := by simp
  mul_mem' {a b} ha hb := by revert a b ha hb; decide
  inv_mem' {a} ha := by revert a ha; decide

private instance : DecidablePred (· ∈ altFourKlein) :=
  fun σ ↦ inferInstanceAs (Decidable (σ ^ 2 = 1))

private lemma isKleinFour_altFourKlein : IsKleinFour altFourKlein where
  card_four := by rw [Nat.card_eq_fintype_card]; decide
  exponent_two := by
    apply Nat.dvd_antisymm
    · exact Monoid.exponent_dvd_of_forall_pow_eq_one fun x ↦ Subtype.ext x.2
    · let x₀ : altFourKlein :=
        ⟨⟨Equiv.swap 0 1 * Equiv.swap 2 3, Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩,
          by decide⟩
      have hx₀_ord : orderOf x₀ = 2 := orderOf_eq_prime (Subtype.ext x₀.2) (by decide)
      have hdvd := Monoid.order_dvd_exponent x₀
      rwa [hx₀_ord] at hdvd

private def kleinOfAltFour {G : Type*} [Group G] (A : Subgroup G)
    (e : A ≃* alternatingGroup (Fin 4)) : Subgroup G :=
  (altFourKlein.comap e.toMonoidHom).map A.subtype

private lemma mem_kleinOfAltFour_iff {G : Type*} [Group G] (A : Subgroup G)
    (e : A ≃* alternatingGroup (Fin 4)) {g : G} :
    g ∈ kleinOfAltFour A e ↔ g ∈ A ∧ g ^ 2 = 1 := by
  simp only [kleinOfAltFour, Subgroup.mem_map, Subgroup.mem_comap, MulEquiv.coe_toMonoidHom,
    Subgroup.coe_subtype]
  constructor
  · rintro ⟨⟨x, hx⟩, hsq, rfl⟩
    refine ⟨hx, ?_⟩
    have hx2 : (⟨x, hx⟩ : A) ^ 2 = 1 := e.injective (by rw [map_pow, map_one]; exact hsq)
    simpa using congrArg Subtype.val hx2
  · rintro ⟨hg, hsq⟩
    refine ⟨⟨g, hg⟩, ?_, rfl⟩
    have hg2 : (⟨g, hg⟩ : A) ^ 2 = 1 := Subtype.ext (by simpa using hsq)
    change e ⟨g, hg⟩ ^ 2 = 1
    rw [← map_pow, hg2, map_one]

private lemma isKleinFour_kleinOfAltFour {G : Type*} [Group G] (A : Subgroup G)
    (e : A ≃* alternatingGroup (Fin 4)) : IsKleinFour (kleinOfAltFour A e) := by
  let eSub : altFourKlein.comap e.toMonoidHom ≃* altFourKlein :=
    { toFun := fun x ↦ ⟨e x.1, x.2⟩
      invFun := fun y ↦ ⟨e.symm y, by simp⟩
      left_inv := fun x ↦ Subtype.ext (e.symm_apply_apply x.1)
      right_inv := fun y ↦ Subtype.ext (e.apply_symm_apply y)
      map_mul' := fun x y ↦ Subtype.ext (map_mul e x.1 y.1) }
  let eTot : kleinOfAltFour A e ≃* altFourKlein :=
    (Subgroup.equivMapOfInjective _ _ A.subtype_injective).symm.trans eSub
  exact { card_four := (Nat.card_congr eTot.toEquiv).trans isKleinFour_altFourKlein.card_four
          exponent_two := (Monoid.exponent_eq_of_mulEquiv eTot).trans
            isKleinFour_altFourKlein.exponent_two }

private lemma normalizer_le_normalizer_kleinOfAltFour {G : Type*} [Group G] (A : Subgroup G)
    (e : A ≃* alternatingGroup (Fin 4)) :
    Subgroup.normalizer (A : Set G) ≤ Subgroup.normalizer (kleinOfAltFour A e : Set G) := by
  intro n hn
  rw [Subgroup.mem_normalizer_iff] at hn ⊢
  intro x
  simp only [mem_kleinOfAltFour_iff]
  constructor
  · rintro ⟨hxA, hx2⟩
    refine ⟨(hn x).mp hxA, ?_⟩
    calc (n * x * n⁻¹) ^ 2 = (n * x * n⁻¹) * (n * x * n⁻¹) := sq _
      _ = n * (x * x) * n⁻¹ := by group
      _ = 1 := by rw [← sq, hx2]; group
  · rintro ⟨hxA, hx2⟩
    refine ⟨(hn x).mpr hxA, ?_⟩
    calc x ^ 2 = x * x := sq x
      _ = n⁻¹ * ((n * x * n⁻¹) * (n * x * n⁻¹)) * n := by group
      _ = 1 := by rw [← sq, hx2]; group

private lemma unique_card_twelve_subgroup_of_mulEquiv_perm_four {G : Type*} [Group G]
    (N : Subgroup G) (e : N ≃* Equiv.Perm (Fin 4))
    (A₁ A₂ : Subgroup G) (h₁ : A₁ ≤ N) (h₂ : A₂ ≤ N)
    (hc₁ : Nat.card A₁ = 12) (hc₂ : Nat.card A₂ = 12) : A₁ = A₂ := by
  let B₁ : Subgroup (Equiv.Perm (Fin 4)) := (A₁.subgroupOf N).map e.toMonoidHom
  let B₂ : Subgroup (Equiv.Perm (Fin 4)) := (A₂.subgroupOf N).map e.toMonoidHom
  have hB₁_idx : B₁.index = 2 := by
    have hc : Nat.card B₁ = 12 := by
      rw [← Nat.card_congr (Subgroup.equivMapOfInjective (A₁.subgroupOf N)
          e.toMonoidHom e.injective).toEquiv,
        Nat.card_congr (Subgroup.subgroupOfEquivOfLe h₁).toEquiv, hc₁]
    have hm := B₁.card_mul_index
    rw [hc, Nat.card_perm, Nat.card_fin, show Nat.factorial 4 = 24 by decide] at hm
    omega
  have hB₂_idx : B₂.index = 2 := by
    have hc : Nat.card B₂ = 12 := by
      rw [← Nat.card_congr (Subgroup.equivMapOfInjective (A₂.subgroupOf N)
          e.toMonoidHom e.injective).toEquiv,
        Nat.card_congr (Subgroup.subgroupOfEquivOfLe h₂).toEquiv, hc₂]
    have hm := B₂.card_mul_index
    rw [hc, Nat.card_perm, Nat.card_fin, show Nat.factorial 4 = 24 by decide] at hm
    omega
  have hB_eq : B₁ = B₂ :=
    (Equiv.Perm.eq_alternatingGroup_of_index_eq_two hB₁_idx).trans
      (Equiv.Perm.eq_alternatingGroup_of_index_eq_two hB₂_idx).symm
  have hsub_eq : A₁.subgroupOf N = A₂.subgroupOf N :=
    Subgroup.map_injective e.injective hB_eq
  ext x
  constructor <;> intro hx
  · have hxN : x ∈ N := h₁ hx
    have : (⟨x, hxN⟩ : N) ∈ A₁.subgroupOf N := hx
    rwa [hsub_eq] at this
  · have hxN : x ∈ N := h₂ hx
    have : (⟨x, hxN⟩ : N) ∈ A₂.subgroupOf N := hx
    rwa [← hsub_eq] at this

private lemma conj_to_normalizer_stdKleinFour_of_perm_four {K : Type*} [Field K] [IsAlgClosed K]
    (h2 : (2 : K) ≠ 0) (H : Subgroup PGL(2, K)) (e : H ≃* Equiv.Perm (Fin 4)) :
    ∃ (V : Subgroup PGL(2, K)) (c : PGL(2, K)),
      V ≤ H ∧ IsKleinFour V ∧
      Subgroup.normalizer (H : Set PGL(2, K)) ≤ Subgroup.normalizer (V : Set PGL(2, K)) ∧
      V.map (MulAut.conj c).toMonoidHom = stdKleinFour K ∧
      H.map (MulAut.conj c).toMonoidHom = Subgroup.normalizer (stdKleinFour K : Set PGL(2, K)) := by
  let A_sub : Subgroup H := (alternatingGroup (Fin 4)).comap e.toMonoidHom
  let A : Subgroup PGL(2, K) := A_sub.map H.subtype
  have hA_le : A ≤ H := Subgroup.map_subtype_le A_sub
  let eA_sub : A_sub ≃* alternatingGroup (Fin 4) :=
    { toFun := fun x ↦ ⟨e x.1, x.2⟩
      invFun := fun y ↦ ⟨e.symm y, by simp [A_sub]⟩
      left_inv := fun x ↦ Subtype.ext (e.symm_apply_apply x.1)
      right_inv := fun y ↦ Subtype.ext (e.apply_symm_apply y)
      map_mul' := fun x y ↦ Subtype.ext (map_mul e x.1 y.1) }
  let eA : A ≃* alternatingGroup (Fin 4) :=
    (Subgroup.equivMapOfInjective _ _ H.subtype_injective).symm.trans eA_sub
  have hA_card : Nat.card A = 12 := by
    rw [Nat.card_congr eA.toEquiv, Nat.card_eq_fintype_card]; decide
  let V : Subgroup PGL(2, K) := kleinOfAltFour A eA
  have hV_le_A : V ≤ A := Subgroup.map_subtype_le _
  have hV_le_H : V ≤ H := hV_le_A.trans hA_le
  have hV_klein : IsKleinFour V := isKleinFour_kleinOfAltFour A eA
  have hNH_le_NA : Subgroup.normalizer (H : Set PGL(2, K)) ≤
      Subgroup.normalizer (A : Set PGL(2, K)) := by
    intro g hg
    have hmap_le : A.map (MulAut.conj g).toMonoidHom ≤ H := by
      rintro _ ⟨a, ha, rfl⟩
      exact (Subgroup.mem_normalizer_iff.mp hg a).mp (hA_le ha)
    have hmap_card : Nat.card (A.map (MulAut.conj g).toMonoidHom) = 12 := by
      rw [natCard_map_conj, hA_card]
    have hmap_eq : A.map (MulAut.conj g).toMonoidHom = A :=
      unique_card_twelve_subgroup_of_mulEquiv_perm_four H e _ A hmap_le hA_le hmap_card hA_card
    have hmap_inv_le : A.map (MulAut.conj g⁻¹).toMonoidHom ≤ H := by
      rintro _ ⟨a, ha, rfl⟩
      exact (Subgroup.mem_normalizer_iff.mp (Subgroup.inv_mem _ hg) a).mp (hA_le ha)
    have hmap_inv_card : Nat.card (A.map (MulAut.conj g⁻¹).toMonoidHom) = 12 := by
      rw [natCard_map_conj, hA_card]
    have hmap_inv_eq : A.map (MulAut.conj g⁻¹).toMonoidHom = A :=
      unique_card_twelve_subgroup_of_mulEquiv_perm_four H e _ A hmap_inv_le hA_le
        hmap_inv_card hA_card
    rw [Subgroup.mem_normalizer_iff]
    intro x
    refine ⟨fun hx ↦ hmap_eq ▸ ⟨x, hx, rfl⟩, fun hx ↦ ?_⟩
    have hx' : g⁻¹ * (g * x * g⁻¹) * (g⁻¹)⁻¹ ∈ A := hmap_inv_eq ▸ ⟨g * x * g⁻¹, hx, rfl⟩
    simpa [mul_assoc] using hx'
  have hNH_le_NV : Subgroup.normalizer (H : Set PGL(2, K)) ≤
      Subgroup.normalizer (V : Set PGL(2, K)) :=
    hNH_le_NA.trans (normalizer_le_normalizer_kleinOfAltFour A eA)
  have hH_le_NV : H ≤ Subgroup.normalizer (V : Set PGL(2, K)) :=
    Subgroup.le_normalizer.trans hNH_le_NV
  obtain ⟨c₀, hc₀⟩ := exists_conj_stdKleinFour_of_isKleinFour h2 V hV_klein
  let c : PGL(2, K) := c₀⁻¹
  have hc_V : V.map (MulAut.conj c).toMonoidHom = stdKleinFour K := map_conj_symm hc₀.symm
  have hc_H_le : H.map (MulAut.conj c).toMonoidHom ≤
      Subgroup.normalizer (stdKleinFour K : Set PGL(2, K)) := by
    rintro _ ⟨h, hh, rfl⟩
    have hnormV := Subgroup.mem_normalizer_iff.mp (hH_le_NV hh)
    rw [Subgroup.mem_normalizer_iff]
    intro x
    rw [← hc_V]
    simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
    constructor
    · rintro ⟨v, hv, rfl⟩
      refine ⟨h * v * h⁻¹, (hnormV v).mp hv, ?_⟩
      group
    · rintro ⟨v, hv, hv_eq⟩
      refine ⟨h⁻¹ * v * h, (hnormV (h⁻¹ * v * h)).mpr (by simpa [mul_assoc] using hv), ?_⟩
      calc c * (h⁻¹ * v * h) * c⁻¹
          = (c * h * c⁻¹)⁻¹ * (c * v * c⁻¹) * (c * h * c⁻¹) := by group
        _ = x := by rw [hv_eq]; group
  have hN_card : Nat.card (Subgroup.normalizer (stdKleinFour K : Set PGL(2, K))) = 24 :=
    card_normalizer_stdKleinFour h2
  have : Finite (Subgroup.normalizer (stdKleinFour K : Set PGL(2, K))) :=
    Nat.finite_of_card_ne_zero (by rw [hN_card]; decide)
  have hH_map_card : Nat.card (H.map (MulAut.conj c).toMonoidHom) = 24 := by
    rw [natCard_map_conj, Nat.card_congr e.toEquiv, Nat.card_perm, Nat.card_fin]
    decide
  exact ⟨V, c, hV_le_H, hV_klein, hNH_le_NV, hc_V,
    Subgroup.eq_of_le_of_card_ge hc_H_le (by omega)⟩

private lemma normalizer_map_conj_eq {G : Type*} [Group G] (H : Subgroup G) (c : G) :
    Subgroup.normalizer ((H.map (MulAut.conj c).toMonoidHom : Subgroup G) : Set G) =
      (Subgroup.normalizer (H : Set G)).map (MulAut.conj c).toMonoidHom := by
  ext x
  rw [Subgroup.mem_normalizer_iff, Subgroup.mem_map]
  constructor
  · intro hx
    refine ⟨c⁻¹ * x * c, Subgroup.mem_normalizer_iff.mpr fun h ↦ ?_,
      by simp [MulAut.conj_apply, mul_assoc]⟩
    have hx' := hx (c * h * c⁻¹)
    simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply] at hx'
    constructor
    · intro hh
      obtain ⟨w, hw, hw_eq⟩ := hx'.mp ⟨h, hh, rfl⟩
      have heq : c⁻¹ * x * c * h * (c⁻¹ * x * c)⁻¹ = w := by
        calc c⁻¹ * x * c * h * (c⁻¹ * x * c)⁻¹
            = c⁻¹ * (x * (c * h * c⁻¹) * x⁻¹) * c := by group
          _ = c⁻¹ * (c * w * c⁻¹) * c := by rw [← hw_eq]
          _ = w := by group
      rwa [heq]
    · intro hh
      obtain ⟨w, hw, hw_eq⟩ := hx'.mpr ⟨c⁻¹ * x * c * h * (c⁻¹ * x * c)⁻¹, hh, by group⟩
      have heq : h = w := by
        calc h = c⁻¹ * (c * h * c⁻¹) * c := by group
          _ = c⁻¹ * (c * w * c⁻¹) * c := by rw [← hw_eq]
          _ = w := by group
      rwa [heq]
  · rintro ⟨n, hn, rfl⟩
    have hn' := Subgroup.mem_normalizer_iff.mp hn
    intro y
    simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
    constructor
    · rintro ⟨h, hh, rfl⟩
      exact ⟨n * h * n⁻¹, (hn' h).mp hh, by group⟩
    · rintro ⟨h, hh, h_eq⟩
      refine ⟨n⁻¹ * h * n, (hn' (n⁻¹ * h * n)).mpr (by simpa [mul_assoc] using hh), ?_⟩
      calc c * (n⁻¹ * h * n) * c⁻¹
          = (c * n * c⁻¹)⁻¹ * (c * h * c⁻¹) * (c * n * c⁻¹) := by group
        _ = y := by rw [h_eq]; group

/-- Over an algebraically closed field $K$ with $\mathrm{char}(K) \ne 2$, any two subgroups
$G_1, G_2 \le \mathrm{PGL}_2(K)$ isomorphic to $S_4$ (`Equiv.Perm (Fin 4)`) are conjugate in
$\mathrm{PGL}_2(K)$. -/
theorem exists_conj_of_mulEquiv_perm_four {K : Type*} [Field K] [IsAlgClosed K]
    (h2 : (2 : K) ≠ 0) (G₁ G₂ : Subgroup PGL(2, K))
    (h₁ : Nonempty (G₁ ≃* Equiv.Perm (Fin 4)))
    (h₂ : Nonempty (G₂ ≃* Equiv.Perm (Fin 4))) :
    ∃ c : PGL(2, K), G₂ = G₁.map (MulAut.conj c).toMonoidHom := by
  obtain ⟨e₁⟩ := h₁
  obtain ⟨e₂⟩ := h₂
  obtain ⟨-, c₁, -, -, -, -, hc₁⟩ := conj_to_normalizer_stdKleinFour_of_perm_four h2 G₁ e₁
  obtain ⟨-, c₂, -, -, -, -, hc₂⟩ := conj_to_normalizer_stdKleinFour_of_perm_four h2 G₂ e₂
  refine ⟨c₂⁻¹ * c₁, ?_⟩
  rw [← map_conj_trans, hc₁, ← hc₂]
  exact (map_conj_symm rfl).symm

/-- Over an algebraically closed field $K$ with $\mathrm{char}(K) \ne 2$, every subgroup
$G \le \mathrm{PGL}_2(K)$ isomorphic to $S_4$ (`Equiv.Perm (Fin 4)`) is self-normalizing. -/
theorem normalizer_eq_self_of_mulEquiv_perm_four {K : Type*} [Field K] [IsAlgClosed K]
    (h2 : (2 : K) ≠ 0) (G : Subgroup PGL(2, K))
    (hG : Nonempty (G ≃* Equiv.Perm (Fin 4))) :
    Subgroup.normalizer (G : Set PGL(2, K)) = G := by
  obtain ⟨e⟩ := hG
  obtain ⟨V, c, -, -, hNG_le_NV, hcV, hcG⟩ := conj_to_normalizer_stdKleinFour_of_perm_four h2 G e
  apply le_antisymm _ Subgroup.le_normalizer
  intro g hg
  have hcg : c * g * c⁻¹ ∈ Subgroup.normalizer (stdKleinFour K : Set PGL(2, K)) := by
    rw [← hcV, normalizer_map_conj_eq]
    exact ⟨g, hNG_le_NV hg, rfl⟩
  rw [← hcG] at hcg
  obtain ⟨x, hx, hx_eq⟩ := hcg
  simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply] at hx_eq
  have hgx : g = x := by
    calc g = c⁻¹ * (c * g * c⁻¹) * c := by group
      _ = c⁻¹ * (c * x * c⁻¹) * c := by rw [← hx_eq]
      _ = x := by group
  exact hgx ▸ hx

private lemma conj_altFour_into_normalizer_stdKleinFour {K : Type*} [Field K] [IsAlgClosed K]
    (h2 : (2 : K) ≠ 0) (G : Subgroup PGL(2, K)) (e : G ≃* alternatingGroup (Fin 4)) :
    ∃ c : PGL(2, K),
      G.map (MulAut.conj c).toMonoidHom ≤
        Subgroup.normalizer (stdKleinFour K : Set PGL(2, K)) ∧
      Nat.card (G.map (MulAut.conj c).toMonoidHom) = 12 ∧
      (Subgroup.normalizer (G : Set PGL(2, K))).map (MulAut.conj c).toMonoidHom =
        Subgroup.normalizer (stdKleinFour K : Set PGL(2, K)) := by
  let V : Subgroup PGL(2, K) := kleinOfAltFour G e
  have hV_klein : IsKleinFour V := isKleinFour_kleinOfAltFour G e
  have hNG_le_NV : Subgroup.normalizer (G : Set PGL(2, K)) ≤
      Subgroup.normalizer (V : Set PGL(2, K)) :=
    normalizer_le_normalizer_kleinOfAltFour G e
  obtain ⟨c₀, hc₀⟩ := exists_conj_stdKleinFour_of_isKleinFour h2 V hV_klein
  let c : PGL(2, K) := c₀⁻¹
  have hcV : V.map (MulAut.conj c).toMonoidHom = stdKleinFour K := map_conj_symm hc₀.symm
  let N₀ : Subgroup PGL(2, K) := Subgroup.normalizer (stdKleinFour K : Set PGL(2, K))
  obtain ⟨eN₀⟩ := normalizer_stdKleinFour_mulEquiv_perm_four (K := K) h2
  have hNG_map_le : (Subgroup.normalizer (G : Set PGL(2, K))).map (MulAut.conj c).toMonoidHom ≤
      N₀ := by
    dsimp [N₀]; rw [← hcV, normalizer_map_conj_eq]
    exact Subgroup.map_mono hNG_le_NV
  have hG_map_le : G.map (MulAut.conj c).toMonoidHom ≤ N₀ :=
    (Subgroup.map_mono Subgroup.le_normalizer).trans hNG_map_le
  have hG_card : Nat.card G = 12 := by
    rw [Nat.card_congr e.toEquiv, Nat.card_eq_fintype_card]; decide
  have hG_map_card : Nat.card (G.map (MulAut.conj c).toMonoidHom) = 12 := by
    rw [natCard_map_conj, hG_card]
  have hN₀_le : N₀ ≤ Subgroup.normalizer ((G.map (MulAut.conj c).toMonoidHom : Subgroup PGL(2, K)) :
      Set PGL(2, K)) := by
    intro n hn
    have hconj_le : ∀ m ∈ N₀,
        (G.map (MulAut.conj c).toMonoidHom).map (MulAut.conj m).toMonoidHom ≤ N₀ := by
      rintro m hm _ ⟨y, hy, rfl⟩
      exact N₀.mul_mem (N₀.mul_mem hm (hG_map_le hy)) (N₀.inv_mem hm)
    have hconj_eq : ∀ m ∈ N₀,
        (G.map (MulAut.conj c).toMonoidHom).map (MulAut.conj m).toMonoidHom =
          G.map (MulAut.conj c).toMonoidHom := fun m hm ↦
      unique_card_twelve_subgroup_of_mulEquiv_perm_four N₀ eN₀ _ _
        (hconj_le m hm) hG_map_le
        (by rw [natCard_map_conj, hG_map_card])
        hG_map_card
    rw [Subgroup.mem_normalizer_iff]
    intro x
    refine ⟨fun hx ↦ hconj_eq n hn ▸ ⟨x, hx, rfl⟩, fun hx ↦ ?_⟩
    have hx' : n⁻¹ * (n * x * n⁻¹) * (n⁻¹)⁻¹ ∈ G.map (MulAut.conj c).toMonoidHom :=
      hconj_eq n⁻¹ (N₀.inv_mem hn) ▸ ⟨n * x * n⁻¹, hx, rfl⟩
    simpa [mul_assoc] using hx'
  rw [normalizer_map_conj_eq] at hN₀_le
  exact ⟨c, hG_map_le, hG_map_card, le_antisymm hNG_map_le hN₀_le⟩

/-- Over an algebraically closed field $K$ with $\mathrm{char}(K) \ne 2$, any two subgroups
$G_1, G_2 \le \mathrm{PGL}_2(K)$ isomorphic to $A_4$ (`alternatingGroup (Fin 4)`) are conjugate in
$\mathrm{PGL}_2(K)$. -/
theorem exists_conj_of_mulEquiv_alternating_four {K : Type*} [Field K] [IsAlgClosed K]
    (h2 : (2 : K) ≠ 0) (G₁ G₂ : Subgroup PGL(2, K))
    (h₁ : Nonempty (G₁ ≃* alternatingGroup (Fin 4)))
    (h₂ : Nonempty (G₂ ≃* alternatingGroup (Fin 4))) :
    ∃ c : PGL(2, K), G₂ = G₁.map (MulAut.conj c).toMonoidHom := by
  obtain ⟨e₁⟩ := h₁
  obtain ⟨e₂⟩ := h₂
  obtain ⟨c₁, hle₁, hc₁, -⟩ := conj_altFour_into_normalizer_stdKleinFour h2 G₁ e₁
  obtain ⟨c₂, hle₂, hc₂, -⟩ := conj_altFour_into_normalizer_stdKleinFour h2 G₂ e₂
  obtain ⟨eN₀⟩ := normalizer_stdKleinFour_mulEquiv_perm_four (K := K) h2
  have heq := unique_card_twelve_subgroup_of_mulEquiv_perm_four
    (Subgroup.normalizer (stdKleinFour K : Set PGL(2, K))) eN₀ _ _ hle₁ hle₂ hc₁ hc₂
  refine ⟨c₂⁻¹ * c₁, ?_⟩
  rw [← map_conj_trans, heq]
  exact (map_conj_symm rfl).symm

/-- Over an algebraically closed field $K$ with $\mathrm{char}(K) \ne 2$, the normalizer of any
subgroup $G \le \mathrm{PGL}_2(K)$ isomorphic to $A_4$ is isomorphic to $S_4$. -/
theorem normalizer_mulEquiv_perm_four_of_mulEquiv_alternating_four
    {K : Type*} [Field K] [IsAlgClosed K] (h2 : (2 : K) ≠ 0) (G : Subgroup PGL(2, K))
    (hG : Nonempty (G ≃* alternatingGroup (Fin 4))) :
    Nonempty (Subgroup.normalizer (G : Set PGL(2, K)) ≃* Equiv.Perm (Fin 4)) := by
  obtain ⟨e⟩ := hG
  obtain ⟨c, -, -, hN_eq⟩ := conj_altFour_into_normalizer_stdKleinFour h2 G e
  obtain ⟨eN₀⟩ := normalizer_stdKleinFour_mulEquiv_perm_four (K := K) h2
  exact ⟨(Subgroup.equivMapOfInjective (Subgroup.normalizer (G : Set PGL(2, K)))
    (MulAut.conj c).toMonoidHom (MulAut.conj c).injective).trans
    ((MulEquiv.subgroupCongr hN_eq).trans eN₀)⟩

/-- Over an algebraically closed field $K$ with $\mathrm{char}(K) \ne 2$, if $G \le H \le
\mathrm{PGL}_2(K)$ with $G \simeq A_4$ and $H \simeq S_4$, then $H = N_{\mathrm{PGL}_2(K)}(G)$
(so $N_{\mathrm{PGL}_2(K)}(G)$ is the unique $S_4$-subgroup containing $G$). -/
theorem eq_normalizer_of_le_of_mulEquiv_perm_four {K : Type*} [Field K] [IsAlgClosed K]
    (h2 : (2 : K) ≠ 0) {G H : Subgroup PGL(2, K)} (hle : G ≤ H)
    (hG : Nonempty (G ≃* alternatingGroup (Fin 4)))
    (hH : Nonempty (H ≃* Equiv.Perm (Fin 4))) :
    H = Subgroup.normalizer (G : Set PGL(2, K)) := by
  obtain ⟨eG⟩ := hG
  obtain ⟨eH⟩ := hH
  have hG_card : Nat.card G = 12 := by
    rw [Nat.card_congr eG.toEquiv, Nat.card_eq_fintype_card]; decide
  have hH_le_NG : H ≤ Subgroup.normalizer (G : Set PGL(2, K)) := by
    intro h hh
    have hconj_eq : ∀ m ∈ H, G.map (MulAut.conj m).toMonoidHom = G := fun m hm ↦ by
      have hm_le : G.map (MulAut.conj m).toMonoidHom ≤ H := by
        rintro _ ⟨g, hg, rfl⟩
        exact H.mul_mem (H.mul_mem hm (hle hg)) (H.inv_mem hm)
      exact unique_card_twelve_subgroup_of_mulEquiv_perm_four H eH _ G hm_le hle
        (by rw [natCard_map_conj, hG_card]) hG_card
    rw [Subgroup.mem_normalizer_iff]
    intro x
    refine ⟨fun hx ↦ hconj_eq h hh ▸ ⟨x, hx, rfl⟩, fun hx ↦ ?_⟩
    have hx' : h⁻¹ * (h * x * h⁻¹) * (h⁻¹)⁻¹ ∈ G :=
      hconj_eq h⁻¹ (H.inv_mem hh) ▸ ⟨h * x * h⁻¹, hx, rfl⟩
    simpa [mul_assoc] using hx'
  obtain ⟨eNG⟩ := normalizer_mulEquiv_perm_four_of_mulEquiv_alternating_four h2 G ⟨eG⟩
  have hNG_card : Nat.card (Subgroup.normalizer (G : Set PGL(2, K))) = 24 := by
    rw [Nat.card_congr eNG.toEquiv, Nat.card_perm, Nat.card_fin]; decide
  have hH_card : Nat.card H = 24 := by
    rw [Nat.card_congr eH.toEquiv, Nat.card_perm, Nat.card_fin]; decide
  have : Finite (Subgroup.normalizer (G : Set PGL(2, K))) :=
    Nat.finite_of_card_ne_zero (by rw [hNG_card]; decide)
  exact Subgroup.eq_of_le_of_card_ge hH_le_NG (by omega)

end OctahedralAndTetrahedral

end Matrix.ProjGenLinGroup



