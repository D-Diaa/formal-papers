module

public import PaperLib.NumberTheory.UnitarySiegelSeriesUnfolding.SiegelFactorization

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Polynomial.Eval.SMul
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Fintype.Card
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# General-Rank Unimodular Block Direct Sum and Dimension Reduction

This module establishes general-rank unimodular dimension reduction for the canonical
Shimura--Ikeda local Hermitian Siegel polynomial `UnitarySiegel.siegelPoly` over an unramified
quadratic étale algebra $E/F$ (both split and inert cases, all residue characteristics).

## Main Definitions and Results

* `UnitarySiegel.blockOneHerm`: Adjoining a `1 × 1` unimodular unit block `1` to an `n × n` matrix
  `B`, producing the `(n + 1) × (n + 1)` block-diagonal matrix `1 ⊕ B`.
* `UnitarySiegel.siegelPoly_blockOneHerm`: For every rank $n \ge 0$ and every nondegenerate
  integral Hermitian matrix $B$ (split or inert), $F_{1 \oplus B}(X) = F_B(\epsilon q X)$.
* `UnitarySiegel.siegelPoly_blockOneHerm_funcEq`: Unimodular dimension reduction preserves Ikeda's
  functional equation of degree $d$, multiplying the sign by $\epsilon^d$.

All theorems are proved under standard Lean axioms.
-/

public section

namespace UnitarySiegel

open scoped Matrix BigOperators

variable {O F O_E E : Type*}
  [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [Field F] [Algebra O F] [IsFractionRing O F]
  [CommRing O_E] [StarRing O_E] [Algebra O O_E]
  [CommRing E] [StarRing E] [Algebra O E] [Algebra F E] [Algebra O_E E]
  [IsScalarTower O O_E E] [IsScalarTower O F E]


section BlockOneReduction

/-- Adjoining a `1 × 1` unimodular unit block `1` to an `n × n` matrix `B`, producing the
`(n + 1) × (n + 1)` block-diagonal matrix `1 ⊕ B`. -/
@[expose] def blockOneHerm {R : Type*} [Zero R] [One R] {n : ℕ}
    (B : Matrix (Fin n) (Fin n) R) : Matrix (Fin (n + 1)) (Fin (n + 1)) R :=
  Matrix.of fun i j ↦
    Fin.cases (Fin.cases 1 (fun _ ↦ 0) j) (fun i' ↦ Fin.cases 0 (fun j' ↦ B i' j') j) i

@[simp] theorem blockOneHerm_zero_zero {R : Type*} [Zero R] [One R] {n : ℕ}
    (B : Matrix (Fin n) (Fin n) R) : blockOneHerm B 0 0 = 1 := rfl

@[simp] theorem blockOneHerm_zero_succ {R : Type*} [Zero R] [One R] {n : ℕ}
    (B : Matrix (Fin n) (Fin n) R) (j : Fin n) : blockOneHerm B 0 j.succ = 0 := rfl

@[simp] theorem blockOneHerm_succ_zero {R : Type*} [Zero R] [One R] {n : ℕ}
    (B : Matrix (Fin n) (Fin n) R) (i : Fin n) : blockOneHerm B i.succ 0 = 0 := rfl

@[simp] theorem blockOneHerm_succ_succ {R : Type*} [Zero R] [One R] {n : ℕ}
    (B : Matrix (Fin n) (Fin n) R) (i j : Fin n) : blockOneHerm B i.succ j.succ = B i j := rfl

/-- `blockOneHerm B` is Hermitian whenever `B` is Hermitian. -/
@[simp] theorem blockOneHerm_isHermitian {R : Type*} [CommRing R] [StarRing R] {n : ℕ}
    {B : Matrix (Fin n) (Fin n) R} (hB : B.IsHermitian) : (blockOneHerm B).IsHermitian :=
  Matrix.IsHermitian.ext fun i j ↦ Fin.cases (Fin.cases (by simp) (fun _ ↦ by simp) j)
    (fun i' ↦ Fin.cases (by simp) (fun j' ↦ by simpa using congrFun (congrFun hB.eq i') j') j) i

/-- Adjoining a unit block `1` preserves the determinant: `(blockOneHerm B).det = B.det`. -/
@[simp] theorem blockOneHerm_det {R : Type*} [CommRing R] {n : ℕ}
    (B : Matrix (Fin n) (Fin n) R) : (blockOneHerm B).det = B.det := by
  have hsub : (blockOneHerm B).submatrix Fin.succ (0 : Fin (n + 1)).succAbove = B := by
    ext i j; simp [Fin.succAbove_zero]
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ,
    Finset.sum_eq_zero (fun i _ ↦ by simp), add_zero, hsub]; simp

/-- The integral Hermitian determinant is invariant under `blockOneHerm`. -/
@[simp] theorem hermDetInt_blockOneHerm (U : UnramifiedQuadEtale O F O_E E) {n : ℕ}
    {B : Matrix (Fin n) (Fin n) O_E} (hB : B.IsHermitian) :
    hermDetInt U (blockOneHerm B) = hermDetInt U B :=
  U.algebraMap_O_OE_inj (by
    rw [algebraMap_hermDetInt U (blockOneHerm_isHermitian hB), blockOneHerm_det,
      algebraMap_hermDetInt U hB])

/-- The determinant valuation is invariant under `blockOneHerm`. -/
@[simp] theorem hermDetVal_blockOneHerm (U : UnramifiedQuadEtale O F O_E E) {n : ℕ}
    {B : Matrix (Fin n) (Fin n) O_E} (hB : B.IsHermitian) :
    hermDetVal U (blockOneHerm B) = hermDetVal U B := by
  rw [hermDetVal_def, hermDetVal_def, hermDetInt_blockOneHerm U hB]

private theorem isUnit_star_of_isUnit {R : Type*} [CommRing R] [StarRing R] {x : R}
    (hx : IsUnit x) : IsUnit (star x) := by
  rcases hx with ⟨u, rfl⟩
  exact ⟨⟨star (u : R), star ((u⁻¹ : Rˣ) : R),
    by rw [← star_mul, mul_comm, Units.mul_inv, star_one],
    by rw [← star_mul, mul_comm, Units.inv_mul, star_one]⟩, rfl⟩

private theorem exists_gl_col0_of_unit_entry {R : Type*} [CommRing R] {m : ℕ}
    (v : Fin (m + 1) → R) {i₀ : Fin (m + 1)} (hu : IsUnit (v i₀)) :
    ∃ P : GL (Fin (m + 1)) R, ∀ i, P.val i 0 = v i := by
  rcases hu with ⟨u, hu⟩; let σ : Equiv.Perm (Fin (m + 1)) := Equiv.swap 0 i₀
  let S : Matrix (Fin (m + 1)) (Fin (m + 1)) R := Matrix.of fun i j ↦ if i = σ j then 1 else 0
  have hS : S * S = 1 := Matrix.ext fun i j ↦ by
    simp only [S, Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single (σ i) (fun l _ hl ↦ by simp [show i ≠ σ l from
      fun h ↦ hl (by rw [h, Equiv.swap_apply_self])]) (fun h ↦ absurd (Finset.mem_univ _) h)]
    by_cases hij : i = j <;> simp [hij, σ]
  let v' : Fin (m + 1) → R := fun i ↦ v (σ i); have hv'0 : v' 0 = (u : R) := by simp [v', σ, hu]
  let A : Matrix (Fin (m + 1)) (Fin (m + 1)) R :=
    Matrix.of fun i j ↦ if j = 0 then v' i else if i = j then 1 else 0
  let B : Matrix (Fin (m + 1)) (Fin (m + 1)) R := Matrix.of fun i j ↦
    if j = 0 then (if i = 0 then ((u⁻¹ : Rˣ) : R) else -(((u⁻¹ : Rˣ) : R) * v' i))
    else if i = j then 1 else 0
  have hAB : A * B = 1 := Matrix.ext fun i j ↦ by
    simp only [A, B, Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply]
    by_cases hj : j = 0
    · subst hj; rw [Fin.sum_univ_succ]; by_cases hi : i = 0
      · subst hi; simp [hv'0, (Fin.succ_ne_zero _).symm]
      · obtain ⟨i', rfl⟩ := Fin.exists_succ_eq.mpr hi
        simp only [Fin.succ_ne_zero, ↓reduceIte, Fin.succ_inj]
        rw [Finset.sum_eq_single i' (fun b _ hb ↦ by simp [Ne.symm hb])
          (fun h ↦ absurd (Finset.mem_univ _) h)]; simp; ring
    · rw [Finset.sum_eq_single j (fun b _ hb ↦ by by_cases hb0 : b = 0 <;> simp_all [Ne.symm hj])
        (fun h ↦ absurd (Finset.mem_univ _) h)]; simp [hj]
  refine ⟨⟨S, S, hS, hS⟩ * ⟨A, B, hAB, mul_eq_one_comm.mp hAB⟩, fun i ↦ ?_⟩
  simp only [Units.val_mul, S, A, Matrix.mul_apply, Matrix.of_apply, ↓reduceIte]
  rw [Finset.sum_eq_single (σ i) (fun l _ hl ↦ by simp [show i ≠ σ l from
    fun h ↦ hl (by rw [h, Equiv.swap_apply_self])]) (fun h ↦ absurd (Finset.mem_univ _) h)]
  simp [σ, v']

private theorem exists_unitary_col0 (U : UnramifiedQuadEtale O F O_E E) {m : ℕ}
    (v₁ : Matrix (Fin (m + 1)) (Fin 1) O_E) (hv₁ : v₁ᴴ * v₁ = 1) :
    ∃ Q : Matrix (Fin (m + 1)) (Fin (m + 1)) O_E,
      Qᴴ * Q = 1 ∧ Q * Qᴴ = 1 ∧ ∀ i, Q i 0 = v₁ i 0 := by
  have hsum : ∑ i : Fin (m + 1), U.quadNormInt (v₁ i 0) = 1 := U.algebraMap_O_OE_inj (by
    rw [map_sum, map_one]; have h00 := congrFun (congrFun hv₁ 0) 0
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq] at h00
    rw [← h00]; exact Finset.sum_congr rfl fun i _ ↦ by
      rw [U.algebraMap_O_OE_quadNormInt, mul_comm])
  have hex_u : ∃ i₀ : Fin (m + 1), IsUnit (v₁ i₀ 0) := by
    by_contra hall; push Not at hall
    exact (IsLocalRing.maximalIdeal.isMaximal O).ne_top (Ideal.eq_top_of_isUnit_mem _
      (hsum ▸ Submodule.sum_mem _ fun i _ ↦ (IsLocalRing.mem_maximalIdeal _).2 fun hu ↦
        hall i (isUnit_of_mul_isUnit_left
          (U.algebraMap_O_OE_quadNormInt (v₁ i 0) ▸ hu.map (algebraMap O O_E)))) isUnit_one)
  obtain ⟨i₀, hu₀⟩ := hex_u; obtain ⟨P, hP0⟩ := exists_gl_col0_of_unit_entry (fun i ↦ v₁ i 0) hu₀
  let c : Fin m → O_E := fun j ↦ (v₁ᴴ * P.val) 0 j.succ
  let Uv : Matrix (Fin (m + 1)) (Fin (m + 1)) O_E := Matrix.of fun i j ↦
    (if i = j then 1 else 0) + Fin.cases (Fin.cases 0 (fun j' ↦ -c j') j) (fun _ ↦ 0) i
  let Ui : Matrix (Fin (m + 1)) (Fin (m + 1)) O_E := Matrix.of fun i j ↦
    (if i = j then 1 else 0) + Fin.cases (Fin.cases 0 (fun j' ↦ c j') j) (fun _ ↦ 0) i
  have hUvUi : Uv * Ui = 1 := Matrix.ext fun i j ↦ by
    refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j <;>
      simp [Uv, Ui, Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_succ,
        (Fin.succ_ne_zero _).symm]
  let P₁ : GL (Fin (m + 1)) O_E := P * ⟨Uv, Ui, hUvUi, mul_eq_one_comm.mp hUvUi⟩
  have hP₁0 : ∀ i, P₁.val i 0 = v₁ i 0 := fun i ↦ by
    simp [P₁, Uv, Matrix.mul_apply, Fin.sum_univ_succ, hP0]
  have hP₁_orth : ∀ j : Fin m, (v₁ᴴ * P₁.val) 0 j.succ = 0 := fun j ↦ by
    rw [show (v₁ᴴ * P₁.val) 0 j.succ = ((v₁ᴴ * P.val) * Uv) 0 j.succ by simp [P₁, Matrix.mul_assoc],
      Matrix.mul_apply, Fin.sum_univ_succ,
      show (v₁ᴴ * P.val) 0 0 = 1 by simpa [Matrix.mul_apply, hP0] using congrFun (congrFun hv₁ 0) 0,
      show ∑ i : Fin m, (v₁ᴴ * P.val) 0 i.succ * Uv i.succ j.succ = c j by
        rw [Finset.sum_eq_single j (fun b _ hb ↦ by simp [Uv, hb])
          (fun h ↦ absurd (Finset.mem_univ _) h)]; simp [Uv, c],
      show Uv 0 j.succ = -c j by simp [Uv, (Fin.succ_ne_zero j).symm], one_mul, neg_add_cancel]
  let H : Matrix (Fin m) (Fin m) O_E := Matrix.of fun i j ↦ (P₁.valᴴ * P₁.val) i.succ j.succ
  have hP₁_block : P₁.valᴴ * P₁.val = blockOneHerm H := Matrix.ext fun i j ↦ by
    refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j
    · simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, hP₁0] using congrFun (congrFun hv₁ 0) 0
    · simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, hP₁0] using hP₁_orth j'
    · have h := congrArg star (hP₁_orth i')
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, star_sum, star_mul, star_star,
        star_zero] at h
      simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, hP₁0, mul_comm] using h
    · rfl
  have hH_herm : H.IsHermitian := Matrix.IsHermitian.ext fun i j ↦ by
    simpa [H, Matrix.conjTranspose_apply] using
      congrFun (congrFun (Matrix.isHermitian_conjTranspose_mul_self P₁.val).eq i.succ) j.succ
  have hH_unit : IsUnit H.det := by
    rw [← blockOneHerm_det H, ← hP₁_block, Matrix.det_mul, Matrix.det_conjTranspose]
    exact (isUnit_star_of_isUnit (Matrix.isUnit_det_of_invertible P₁.val)).mul
      (Matrix.isUnit_det_of_invertible P₁.val)
  obtain ⟨g, d, hgd⟩ := jacobowitz_diag_integral U hH_herm
  have hd_unit : ∀ i : Fin m, IsUnit (d i) := fun i ↦ isUnit_of_dvd_unit
    (Finset.dvd_prod_of_mem d (Finset.mem_univ i)) (by
      rw [← isUnit_algebraMap_O_OE_iff U, map_prod, ← Matrix.det_diagonal, ← hgd, Matrix.det_mul,
        Matrix.det_mul, Matrix.det_conjTranspose]
      exact ((isUnit_star_of_isUnit (Matrix.isUnit_det_of_invertible g.val)).mul hH_unit).mul
        (Matrix.isUnit_det_of_invertible g.val))
  choose a ha using fun i : Fin m ↦ U.norm_surj_units (hd_unit i).unit⁻¹
  let G := g.val * Matrix.diagonal fun i ↦ (a i : O_E)
  have hGHG : Gᴴ * H * G = 1 := by
    rw [show Gᴴ * H * G = (Matrix.diagonal fun i ↦ (a i : O_E))ᴴ *
        Matrix.diagonal (fun i ↦ algebraMap O O_E (d i)) * Matrix.diagonal fun i ↦ (a i : O_E) by
      rw [← hgd]; simp [G, Matrix.conjTranspose_mul, Matrix.mul_assoc]]
    ext i j; simp only [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal,
      Matrix.diagonal_apply, Pi.star_apply, Matrix.one_apply]
    by_cases hij : i = j
    · subst hij; simp only [↓reduceIte]
      rw [show star (a i : O_E) * algebraMap O O_E (d i) * (a i : O_E) =
          (a i : O_E) * star (a i : O_E) * algebraMap O O_E (d i) by ring,
        ← U.algebraMap_O_OE_quadNormInt, ← map_mul,
        show U.quadNormInt (a i : O_E) * d i = 1 by
          rw [ha i]; exact (congrArg _ (hd_unit i).unit_spec.symm).trans (Units.inv_mul _), map_one]
    · simp [hij]
  let Q := P₁.val * blockOneHerm G
  have hQH_Q : Qᴴ * Q = 1 := by
    have hmul : ∀ A B : Matrix (Fin m) (Fin m) O_E,
        blockOneHerm A * blockOneHerm B = blockOneHerm (A * B) := fun A B ↦ Matrix.ext fun i j ↦ by
      refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_succ]
    rw [show Qᴴ * Q = (blockOneHerm G)ᴴ * (P₁.valᴴ * P₁.val) * blockOneHerm G by
      simp [Q, Matrix.conjTranspose_mul, Matrix.mul_assoc], hP₁_block,
      show (blockOneHerm G)ᴴ = blockOneHerm Gᴴ from Matrix.ext fun i j ↦ by
        refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j <;> simp,
      hmul, hmul, hGHG]
    ext i j; refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j <;>
      simp [Matrix.one_apply, (Fin.succ_ne_zero _).symm, Fin.succ_ne_zero]
  exact ⟨Q, hQH_Q, mul_eq_one_comm.mp hQH_Q,
    fun i ↦ by simp [Q, Matrix.mul_apply, Fin.sum_univ_succ, hP₁0]⟩

private theorem repCount_blockOneHerm (U : UnramifiedQuadEtale O F O_E E) {e m n : ℕ}
    (he : 1 ≤ e) (B : Matrix (Fin n) (Fin n) O_E) :
    repCount U e (m + 1) (blockOneHerm B) =
      repCount U e (m + 1) (1 : Matrix (Fin 1) (Fin 1) O_E) * repCount U e m B := by
  classical
  rw [repCount_def, repCount_def, repCount_def]
  let S_all := { X : Matrix (Fin (m + 1)) (Fin (n + 1)) (QuotOE U e) //
    Xᴴ * X = (blockOneHerm B).map (QuotOE.mk U e) }
  let S_1 := { v : Matrix (Fin (m + 1)) (Fin 1) (QuotOE U e) //
    vᴴ * v = (1 : Matrix (Fin 1) (Fin 1) O_E).map (QuotOE.mk U e) }
  let S_B := { Z : Matrix (Fin m) (Fin n) (QuotOE U e) // Zᴴ * Z = B.map (QuotOE.mk U e) }
  let _ : Fintype S_all := Fintype.ofFinite _; let _ : Fintype S_1 := Fintype.ofFinite _
  let proj : S_all → S_1 := fun ⟨X, hX⟩ ↦ ⟨Matrix.of fun i _ ↦ X i 0, Matrix.ext fun i j ↦ by
    fin_cases i; fin_cases j
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using congrFun (congrFun hX 0) 0⟩
  have hfiber : ∀ v : S_1, Nat.card { X : S_all // proj X = v } = Nat.card S_B := fun ⟨v, hv⟩ ↦ by
    choose v₀_ent hv₀_ent using fun i : Fin (m + 1) ↦ Ideal.Quotient.mk_surjective (v i 0)
    let v₀ : Matrix (Fin (m + 1)) (Fin 1) O_E := Matrix.of fun i _ ↦ v₀_ent i
    have hv₀_map : v₀.map (QuotOE.mk U e) = v :=
      Matrix.ext fun i j ↦ by fin_cases j; exact hv₀_ent i
    obtain ⟨a, ha⟩ := (U.star_eq_self_int_iff _).mp
      ((Matrix.isHermitian_conjTranspose_mul_self v₀).apply 0 0)
    have ha_mod : QuotOE.mk U e (algebraMap O O_E a) = 1 := by
      have h00 := congrFun (congrFun hv 0) 0; rw [← hv₀_map] at h00
      simpa [ha, Matrix.mul_apply, Matrix.conjTranspose_apply, map_sum, map_mul, QuotOE.mk_star]
        using h00
    have ha_unit : IsUnit a := by
      rcases dvd_trans (dvd_pow_self U.ϖ (by omega)) ((U.algebraMap_mem_span_pow_iff e (a - 1)).mp
        (by rw [map_sub, map_one]; exact Ideal.Quotient.eq.mp (by rw [map_one]; exact ha_mod)))
        with ⟨s, hs⟩
      by_contra hnu; rcases Ideal.mem_span_singleton.mp
        (U.hϖ.maximalIdeal_eq ▸ (IsLocalRing.mem_maximalIdeal _).2 hnu) with ⟨r, hr⟩
      exact U.hϖ.not_isUnit (isUnit_of_dvd_one ⟨r - s, by linear_combination hr - hs⟩)
    obtain ⟨c, hc⟩ := U.norm_surj_units ha_unit.unit⁻¹
    have hmul_a : U.quadNormInt (c : O_E) * a = 1 := by
      rw [hc]; exact (congrArg _ ha_unit.unit_spec.symm).trans (Units.inv_mul _)
    let v₁ : Matrix (Fin (m + 1)) (Fin 1) O_E := (c : O_E) • v₀
    have hv₁ : v₁ᴴ * v₁ = 1 := Matrix.ext fun i j ↦ by
      fin_cases i; fin_cases j; change (v₁ᴴ * v₁) 0 0 = 1
      simp only [v₁, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.smul_apply, smul_eq_mul]; rw [← ha,
        show (c : O_E) * (star (c : O_E) * algebraMap O O_E a) =
          (c : O_E) * star (c : O_E) * algebraMap O O_E a by ring,
        ← U.algebraMap_O_OE_quadNormInt, ← map_mul, hmul_a, map_one]
    obtain ⟨Q, hQHQ, hQQH, hQ0⟩ := exists_unitary_col0 U v₁ hv₁; let Qq := Q.map (QuotOE.mk U e)
    have hQq_mapH : (Qᴴ).map (QuotOE.mk U e) = Qqᴴ :=
      Matrix.ext fun i j ↦ by simp [Qq, Matrix.conjTranspose_apply, QuotOE.mk_star]
    have hQqHQq : Qqᴴ * Qq = 1 := by
      rw [← hQq_mapH, ← Matrix.map_mul, hQHQ, Matrix.map_one _ (map_zero _) (map_one _)]
    have hQqQqH : Qq * Qqᴴ = 1 := by
      rw [← hQq_mapH, ← Matrix.map_mul, hQQH, Matrix.map_one _ (map_zero _) (map_one _)]
    let cq : QuotOE U e := QuotOE.mk U e (c : O_E)
    have hcq_norm : cq * star cq = 1 := by
      have h := congrArg (QuotOE.mk U e) (congrArg (algebraMap O O_E) hmul_a)
      rwa [map_mul, map_one, U.algebraMap_O_OE_quadNormInt, map_mul, map_mul, map_one, ha_mod,
        mul_one, ← QuotOE.mk_star] at h
    have hQq0 : ∀ i, Qq i 0 = cq * v i 0 := fun i ↦ by
      simp only [Qq, Matrix.map_apply, hQ0, v₁, Matrix.smul_apply, smul_eq_mul, map_mul, cq]
      rw [← hv₀_map]; rfl
    have hU0 : ∀ X : S_all, proj X = ⟨v, hv⟩ →
        ∀ i, (Qqᴴ * X.1) i 0 = if i = 0 then star cq else 0 := fun ⟨X, _⟩ hproj i ↦ by
      have hX0 : ∀ l, X l 0 = star cq * Qq l 0 := fun l ↦ by
        have := congrFun (congrFun (congrArg Subtype.val hproj) l) 0
        dsimp only [proj, Matrix.of_apply] at this
        rw [this, hQq0 l, ← mul_assoc, mul_comm (star cq) cq, hcq_norm, one_mul]
      rw [show (Qqᴴ * X) i 0 = star cq * (Qqᴴ * Qq) i 0 by
          simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, hX0, Finset.mul_sum]
          exact Finset.sum_congr rfl fun l _ ↦ by ring, hQqHQq, Matrix.one_apply]
      split_ifs <;> simp
    have hU0j : ∀ X : S_all, proj X = ⟨v, hv⟩ → ∀ j : Fin n, (Qqᴴ * X.1) 0 j.succ = 0 :=
      fun ⟨X, hX⟩ hproj j ↦ by
        set M := Qqᴴ * X
        have h0j := congrFun (congrFun (show Mᴴ * M = (blockOneHerm B).map (QuotOE.mk U e) by
          simp only [M, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
            Matrix.mul_assoc, ← Matrix.mul_assoc Qq Qqᴴ X, hQqQqH, Matrix.one_mul, hX]) 0) j.succ
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_succ,
          show ∀ i, M i 0 = if i = 0 then star cq else 0 from hU0 ⟨X, hX⟩ hproj, ↓reduceIte,
          Fin.succ_ne_zero, star_star, star_zero, zero_mul, Finset.sum_const_zero, add_zero,
          Matrix.map_apply, blockOneHerm_zero_succ, map_zero] at h0j
        have := congrArg (star cq * ·) h0j
        rwa [← mul_assoc, mul_comm (star cq) cq, hcq_norm, one_mul, mul_zero] at this
    let liftW (Z : Matrix (Fin m) (Fin n) (QuotOE U e)) :
        Matrix (Fin (m + 1)) (Fin (n + 1)) (QuotOE U e) := Matrix.of fun i j ↦
      Fin.cases (Fin.cases (star cq) (fun _ ↦ 0) j) (fun i' ↦ Fin.cases 0 (fun j' ↦ Z i' j') j) i
    refine Nat.card_congr
      ⟨fun ⟨X, hproj⟩ ↦ ⟨Matrix.of fun i j ↦ (Qqᴴ * X.1) i.succ j.succ, Matrix.ext fun i j ↦ by
        set M := Qqᴴ * X.1
        simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_succ,
          show M 0 i.succ = 0 from hU0j X hproj i] using congrFun (congrFun (show Mᴴ * M =
          (blockOneHerm B).map (QuotOE.mk U e) by
            simp only [M, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
              Matrix.mul_assoc, ← Matrix.mul_assoc Qq Qqᴴ X.1, hQqQqH, Matrix.one_mul, X.2])
          i.succ) j.succ⟩,
       fun ⟨Z, hZ⟩ ↦
        have hWHW : (liftW Z)ᴴ * liftW Z = (blockOneHerm B).map (QuotOE.mk U e) :=
          Matrix.ext fun i j ↦ by
            refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j
            · simp [liftW, Matrix.mul_apply, Matrix.conjTranspose_apply,
                Fin.sum_univ_succ, hcq_norm]
            · simp [liftW, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_succ]
            · simp [liftW, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_succ]
            · simpa [liftW, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_succ] using
                congrFun (congrFun hZ i') j'
        ⟨⟨Qq * liftW Z, by rw [Matrix.conjTranspose_mul, Matrix.mul_assoc,
            ← Matrix.mul_assoc Qqᴴ Qq (liftW Z), hQqHQq, Matrix.one_mul, hWHW]⟩,
          Subtype.ext (Matrix.ext fun i j ↦ by
            fin_cases j; simp only [proj, liftW, Matrix.of_apply, Matrix.mul_apply,
              Fin.sum_univ_succ, Fin.cases_zero, Fin.cases_succ, mul_zero, Finset.sum_const_zero,
              add_zero, hQq0 i]; rw [mul_comm cq, mul_assoc, hcq_norm, mul_one]; rfl)⟩,
       fun ⟨⟨X, hX⟩, hproj⟩ ↦ Subtype.ext (Subtype.ext (by
        have hW : liftW (Matrix.of fun i j ↦ (Qqᴴ * X) i.succ j.succ) = Qqᴴ * X :=
          Matrix.ext fun i j ↦ by
            refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j
            · exact (hU0 ⟨X, hX⟩ hproj 0).symm
            · exact (hU0j ⟨X, hX⟩ hproj j').symm
            · simpa [liftW, Fin.succ_ne_zero] using (hU0 ⟨X, hX⟩ hproj i'.succ).symm
            · rfl
        change Qq * liftW (Matrix.of fun i j ↦ (Qqᴴ * X) i.succ j.succ) = X
        rw [hW, ← Matrix.mul_assoc, hQqQqH, Matrix.one_mul])),
       fun ⟨Z, _⟩ ↦ Subtype.ext (Matrix.ext fun i j ↦ by
        change (Qqᴴ * (Qq * liftW Z)) i.succ j.succ = Z i j
        rw [← Matrix.mul_assoc, hQqHQq, Matrix.one_mul]; rfl)⟩
  change Nat.card S_all = Nat.card S_1 * Nat.card S_B
  rw [Nat.card_congr (⟨fun X ↦ ⟨proj X, ⟨X, rfl⟩⟩, fun s ↦ s.2.1, fun _ ↦ rfl,
        fun ⟨_, ⟨_, h⟩⟩ ↦ by cases h; rfl⟩ : S_all ≃ Σ v : S_1, { X : S_all // proj X = v }),
      Nat.card_eq_fintype_card, Fintype.card_sigma,
      Finset.sum_congr rfl fun _ _ ↦ (Nat.card_eq_fintype_card).symm]
  simp only [hfiber, Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card]

private theorem repDensity_blockOneHerm (U : UnramifiedQuadEtale O F O_E E) {e m n : ℕ}
    (he : 1 ≤ e) (B : Matrix (Fin n) (Fin n) O_E) :
    repDensity U e (m + 1) (blockOneHerm B) =
      repDensity U e (m + 1) (1 : Matrix (Fin 1) (Fin 1) O_E) * repDensity U e m B := by
  have hq0 : (U.resCard : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt U.resCard_pos)
  rw [repDensity_def, repDensity_def, repDensity_def, repCount_blockOneHerm U he B, Nat.cast_mul]
  field_simp [hq0]
  linear_combination (repCount U e (m + 1) (1 : Matrix (Fin 1) (Fin 1) O_E) : ℂ) *
    (repCount U e m B : ℂ) * (by rw [← pow_add, ← pow_add, ← pow_add, ← pow_add]; congr 1; ring :
      (U.resCard : ℂ) ^ ((n + 1) ^ 2 * e) *
          ((U.resCard : ℂ) ^ (2 * 1 * (m + 1) * e) * (U.resCard : ℂ) ^ (2 * n * m * e)) =
        ((U.resCard : ℂ) ^ (1 ^ 2 * e) * (U.resCard : ℂ) ^ (n ^ 2 * e)) *
          (U.resCard : ℂ) ^ (2 * (n + 1) * (m + 1) * e))

private theorem eval_map_C_mul_X_int (a : ℤ) (z : ℂ) :
    ((Polynomial.C a * Polynomial.X).map (Int.castRingHom ℂ)).eval z = (a : ℂ) * z := by simp

/-- **General-`n` unimodular dimension reduction**: for every nondegenerate integral Hermitian
matrix `B` over an unramified quadratic étale algebra (both split and inert cases, all residue
characteristics), adjoining a unit block `1 ⊕ B` shifts the canonical local Hermitian Siegel
polynomial by `F_{1 ⊕ B}(X) = F_B(ε q X)`. -/
theorem siegelPoly_blockOneHerm (U : UnramifiedQuadEtale O F O_E E) {n : ℕ}
    {B : Matrix (Fin n) (Fin n) O_E} (hB : B.IsHermitian) (hdet : hermDetInt U B ≠ 0) :
    siegelPoly U (blockOneHerm B) =
      (siegelPoly U B).comp (Polynomial.C ((U.quadSign : ℤ) * (U.resCard : ℤ)) * Polynomial.X) := by
  set P := siegelPoly U (blockOneHerm B)
  set Q := (siegelPoly U B).comp (Polynomial.C ((U.quadSign : ℤ) * (U.resCard : ℤ)) * Polynomial.X)
  set e := 2 * hermDetVal U B + 1
  have hq0 : (U.resCard : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt U.resCard_pos)
  have hε2 : (U.quadSign : ℂ) ^ 2 = 1 := by rcases U.quadSign_eq with h | h <;> simp [h]
  have hεnorm : ‖(U.quadSign : ℂ)‖ = 1 := by rcases U.quadSign_eq with h | h <;> simp [h]
  have hq_ge : (2 : ℝ) ≤ (U.resCard : ℝ) := by exact_mod_cast U.two_le_resCard
  have heuler_rel : ∀ (r : ℕ) (z : ℂ),
      ((siegelEulerPoly U (r + 1)).map (Int.castRingHom ℂ)).eval z =
        ((siegelEulerPoly U 1).map (Int.castRingHom ℂ)).eval z *
          ((siegelEulerPoly U r).map (Int.castRingHom ℂ)).eval
            (((U.quadSign : ℂ) * (U.resCard : ℂ)) * z) := fun r z ↦ by
    induction r with
    | zero => simp [siegelEulerPoly_zero]
    | succ r ih =>
      rw [siegelEulerPoly_succ U (r + 1), Polynomial.map_mul, Polynomial.eval_mul, ih,
        siegelEulerPoly_succ U r, Polynomial.map_mul, Polynomial.eval_mul, mul_assoc]
      congr 2; simp [pow_succ]; ring
  have heval_eq : ∀ m : ℕ, n ≤ m →
      (P.map (Int.castRingHom ℂ)).eval (((U.quadSign : ℂ) * (U.resCard : ℂ)⁻¹) ^ (m + 1)) =
        (Q.map (Int.castRingHom ℂ)).eval (((U.quadSign : ℂ) * (U.resCard : ℂ)⁻¹) ^ (m + 1)) := by
    intro m hnm
    set T₁ : ℂ := ((U.quadSign : ℂ) * (U.resCard : ℂ)⁻¹) ^ (m + 1)
    set T₀ : ℂ := ((U.quadSign : ℂ) * (U.resCard : ℂ)⁻¹) ^ m
    have hT : ((U.quadSign : ℂ) * (U.resCard : ℂ)) * T₁ = T₀ := by
      dsimp only [T₁, T₀]; rw [pow_succ']
      calc _ = (U.quadSign : ℂ) ^ 2 * ((U.resCard : ℂ) * (U.resCard : ℂ)⁻¹) * T₀ := by ring
        _ = T₀ := by rw [hε2, mul_inv_cancel₀ hq0, one_mul, one_mul]
    have hdens := repDensity_blockOneHerm U (by omega : 1 ≤ e) B (m := m)
    rw [repDensity_eq_siegelPoly_eval U (by omega : n + 1 ≤ m + 1) (blockOneHerm_isHermitian hB)
          (by simpa [hermDetInt_blockOneHerm U hB] using hdet)
          (by rw [hermDetVal_blockOneHerm U hB]),
        repDensity_eq_siegelPoly_eval U (by omega : 1 ≤ m + 1) Matrix.isHermitian_one (by simp)
          (by simp; omega),
        repDensity_eq_siegelPoly_eval U hnm hB hdet le_rfl,
        siegelPoly_unimodular U Matrix.isHermitian_one (by simp), mul_one] at hdens
    simp only [Polynomial.map_mul, Polynomial.eval_mul] at hdens
    change ((siegelEulerPoly U (n + 1)).map (Int.castRingHom ℂ)).eval T₁ *
          (P.map (Int.castRingHom ℂ)).eval T₁ =
        ((siegelEulerPoly U 1).map (Int.castRingHom ℂ)).eval T₁ *
          (((siegelEulerPoly U n).map (Int.castRingHom ℂ)).eval T₀ *
            ((siegelPoly U B).map (Int.castRingHom ℂ)).eval T₀) at hdens
    rw [heuler_rel n T₁, hT, mul_assoc] at hdens
    have heul_ne : ∀ r ≤ n + 1, ((siegelEulerPoly U r).map (Int.castRingHom ℂ)).eval T₁ ≠ 0 := by
      intro r hr; induction r with
      | zero => simp [siegelEulerPoly_zero]
      | succ r ih =>
        rw [siegelEulerPoly_succ, Polynomial.map_mul, Polynomial.eval_mul]
        refine mul_ne_zero (ih (by omega)) fun h0 ↦ ?_
        have h1 : (((U.quadSign : ℂ) * (U.resCard : ℂ)) ^ r * T₁) = 1 := by
          simp only [Polynomial.map_sub, Polynomial.map_one, Polynomial.eval_sub,
            Polynomial.eval_one, eval_map_C_mul_X_int] at h0
          have h' := sub_eq_zero.mp h0; push_cast at h'; exact h'.symm
        have hnorm := congrArg (fun z : ℂ ↦ ‖z‖) h1
        simp only [T₁, norm_mul, norm_pow, norm_inv, hεnorm, Complex.norm_natCast, one_mul,
          norm_one, inv_pow] at hnorm
        have hlt : (U.resCard : ℝ) ^ r < (U.resCard : ℝ) ^ (m + 1) :=
          pow_lt_pow_right₀ (by linarith) (by omega)
        have heq : (U.resCard : ℝ) ^ r = (U.resCard : ℝ) ^ (m + 1) :=
          (div_eq_one_iff_eq (pow_ne_zero _ (by linarith))).mp
            (by simpa [div_eq_mul_inv] using hnorm)
        linarith
    have heul_split : ((siegelEulerPoly U 1).map (Int.castRingHom ℂ)).eval T₁ *
        ((siegelEulerPoly U n).map (Int.castRingHom ℂ)).eval T₀ ≠ 0 := by
      rw [← hT, ← heuler_rel n T₁]; exact heul_ne (n + 1) le_rfl
    have hPQ : (P.map (Int.castRingHom ℂ)).eval T₁ =
        ((siegelPoly U B).map (Int.castRingHom ℂ)).eval T₀ :=
      mul_left_cancel₀ heul_split (by rw [mul_assoc, hdens, ← mul_assoc])
    rw [hPQ]; simp only [Q, Polynomial.map_comp, Polynomial.eval_comp, eval_map_C_mul_X_int]
    push_cast; rw [hT]
  have hmap_eq : P.map (Int.castRingHom ℂ) = Q.map (Int.castRingHom ℂ) := by
    by_contra hne
    have hsub : P.map (Int.castRingHom ℂ) - Q.map (Int.castRingHom ℂ) ≠ 0 := sub_ne_zero.mpr hne
    let N := (P.map (Int.castRingHom ℂ) - Q.map (Int.castRingHom ℂ)).roots.card + 1
    let f : ℕ → ℂ := fun k ↦ ((U.quadSign : ℂ) * (U.resCard : ℂ)⁻¹) ^ (n + k + 1)
    have hf_inj : Function.Injective f := fun k₁ k₂ hk ↦ by
      have hnorm := congrArg (fun z : ℂ ↦ ‖z‖) hk
      simp only [f, norm_pow, norm_mul, norm_inv, hεnorm, Complex.norm_natCast, one_mul,
        inv_pow] at hnorm
      have := StrictMono.injective (pow_right_strictMono₀ (by linarith : (1 : ℝ) < U.resCard))
        (inv_injective hnorm); omega
    have hSsub : (Finset.range N).image f ⊆
        (P.map (Int.castRingHom ℂ) - Q.map (Int.castRingHom ℂ)).roots.toFinset := fun z hz ↦ by
      rcases Finset.mem_image.mp hz with ⟨k, _, rfl⟩
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hsub, Polynomial.IsRoot.def,
        Polynomial.eval_sub, heval_eq (n + k) (by omega), sub_self]
    have := le_trans (Finset.card_le_card hSsub) (Multiset.toFinset_card_le _)
    rw [Finset.card_image_of_injective _ hf_inj, Finset.card_range] at this; omega
  ext k; simpa using congrArg (fun R : Polynomial ℂ ↦ R.coeff k) hmap_eq

/-- **Unimodular dimension-reduction invariance of Ikeda's functional equation**: if
`siegelPoly U B` satisfies Ikeda's functional equation of rank `n`, degree `d`, and sign `γ`, then
`siegelPoly U (blockOneHerm B)` satisfies Ikeda's functional equation of rank `n + 1`, degree `d`,
and sign `γ * ε^d`. -/
theorem siegelPoly_blockOneHerm_funcEq (U : UnramifiedQuadEtale O F O_E E) {n d : ℕ} {γ : ℂ}
    {B : Matrix (Fin n) (Fin n) O_E} (hB : B.IsHermitian) (hdet : hermDetInt U B ≠ 0)
    (hfe : ∀ z : ℂ, z ≠ 0 →
      ((siegelPoly U B).map (Int.castRingHom ℂ)).eval ((U.resCard : ℂ) ^ (-(2 * n : ℤ)) * z⁻¹) =
        γ * ((U.resCard : ℂ) ^ n * z) ^ (-(d : ℤ)) *
          ((siegelPoly U B).map (Int.castRingHom ℂ)).eval z) :
    ∀ z : ℂ, z ≠ 0 →
      ((siegelPoly U (blockOneHerm B)).map (Int.castRingHom ℂ)).eval
          ((U.resCard : ℂ) ^ (-(2 * (n + 1 : ℕ) : ℤ)) * z⁻¹) =
        (γ * (U.quadSign : ℂ) ^ d) * ((U.resCard : ℂ) ^ (n + 1) * z) ^ (-(d : ℤ)) *
          ((siegelPoly U (blockOneHerm B)).map (Int.castRingHom ℂ)).eval z := by
  intro z hz
  have hq0 : (U.resCard : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt U.resCard_pos)
  have hε0 : (U.quadSign : ℂ) ≠ 0 := Int.cast_ne_zero.mpr U.quadSign_ne_zero
  have hεinv : (U.quadSign : ℂ)⁻¹ = (U.quadSign : ℂ) := by
    rcases U.quadSign_eq with h | h <;> simp [h]
  rw [siegelPoly_blockOneHerm U hB hdet, Polynomial.map_comp, Polynomial.eval_comp,
    Polynomial.eval_comp, eval_map_C_mul_X_int, eval_map_C_mul_X_int]; push_cast
  set w : ℂ := ((U.quadSign : ℂ) * (U.resCard : ℂ)) * z
  have hqpow : (U.resCard : ℂ) * (U.resCard : ℂ) ^ (-(2 * ((n : ℤ) + 1))) =
      (U.resCard : ℂ) ^ (-(2 * n : ℤ)) * (U.resCard : ℂ)⁻¹ := by
    rw [← zpow_one_add₀ hq0, ← zpow_sub_one₀ hq0]; congr 1; ring
  have harg : ((U.quadSign : ℂ) * (U.resCard : ℂ)) *
        ((U.resCard : ℂ) ^ (-(2 * ((n : ℤ) + 1))) * z⁻¹) =
      (U.resCard : ℂ) ^ (-(2 * n : ℤ)) * w⁻¹ := by
    simp only [w, mul_inv]
    calc _ = (U.quadSign : ℂ) *
          ((U.resCard : ℂ) * (U.resCard : ℂ) ^ (-(2 * ((n : ℤ) + 1)))) * z⁻¹ := by ring
      _ = _ := by rw [hqpow, hεinv]; ring
  rw [harg, hfe w (mul_ne_zero (mul_ne_zero hε0 hq0) hz),
    show (U.resCard : ℂ) ^ n * w = (U.quadSign : ℂ) * ((U.resCard : ℂ) ^ (n + 1) * z) by
      simp only [w, pow_succ]; ring,
    mul_zpow, show ((U.quadSign : ℂ)) ^ (-(d : ℤ)) = (U.quadSign : ℂ) ^ d by
      rw [zpow_neg, zpow_natCast, ← inv_pow, hεinv]]; ring

end BlockOneReduction

end UnitarySiegel
