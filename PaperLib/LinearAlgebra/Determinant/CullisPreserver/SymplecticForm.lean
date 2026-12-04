/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.LinearAlgebra.Determinant.CullisPreserver.Basic
public import PaperLib.LinearAlgebra.Determinant.Pfaffian
public import Mathlib.LinearAlgebra.Matrix.Rank

import PaperLib.LinearAlgebra.BilinearForm.SymplecticSplitting
import TauCeti.LinearAlgebra.BilinearForm.LagrangianBasis
import TauCeti.LinearAlgebra.BilinearForm.LinearIndependent

/-!
# Characteristic-Free Symplectic and Pfaffian Normal Form of Cullis' Determinant

This module develops the characteristic-free symplectic and Pfaffian normal form of
`Matrix.cullisDet` over arbitrary commutative rings and fields (including characteristic `2`).

In every commutative ring `R`, `Matrix.cullisDetAlt n k R` factors without division by `2` or `m!`
through `Matrix.cullisOneForm n R` and the characteristic-free divided exterior powers of
`Matrix.cullisTwoForm n R` associated to `Matrix.cullisTwoMatrix n R`. Over any field `F`,
`Matrix.cullisBilinForm n F` is nondegenerate for even `n`, and for odd `n` its kernel is spanned
by `Matrix.cullisKernelVec n F` while its restriction to `LinearMap.ker (Matrix.cullisOneForm n F)`
is nondegenerate. These yield symplectic frame completion lemmas, triviality of the additive
translation radical in even parity `Even (n + k)`, exact degree-`≤ 1` polynomial pencil
characterizations for `k ≥ 4` and `k = 3`, and Lagrangian extension for `k = 3`.

## Main declarations

* `Matrix.cullisOneForm`, `Matrix.cullisOneForm_def`, `Matrix.cullisOneForm_apply`,
  `Matrix.cullisOneForm_single`: canonical alternating-sign `1`-form on `Fin n → R`.
* `Matrix.cullisTwoMatrix`, `Matrix.cullisTwoMatrix_def`, `Matrix.cullisTwoMatrix_apply`,
  `Matrix.isAlternating_cullisTwoMatrix`: canonical `n × n` alternating Cullis matrix.
* `Matrix.cullisBilinForm`, `Matrix.cullisBilinForm_def`, `Matrix.isAlt_cullisBilinForm`,
  `Matrix.cullisBilinForm_apply`, `Matrix.cullisBilinForm_single_single`, `Matrix.cullisTwoForm`,
  `Matrix.cullisTwoForm_def`, `Matrix.cullisTwoForm_apply`: associated alternating bilinear form
  and `2`-form.
* `Matrix.cullisDetAlt_two_mul`, `Matrix.cullisDetAlt_two_mul_apply`,
  `Matrix.cullisDet_two_mul_eq_pfaffian`, `Matrix.cullisDetAlt_two_mul_add_one`,
  `Matrix.cullisDetAlt_two_mul_add_one_apply`: characteristic-free divided-power and Pfaffian
  factorizations of `Matrix.cullisDetAlt` and `Matrix.cullisDet`.
* `Matrix.cullisKernelVec`, `Matrix.cullisKernelVec_def`, `Matrix.cullisKernelVec_apply`,
  `Matrix.cullisOneForm_cullisKernelVec_of_odd`,
  `Matrix.cullisBilinForm_cullisKernelVec_left_of_odd`,
  `Matrix.cullisBilinForm_cullisKernelVec_right_of_odd`,
  `Matrix.nondegenerate_cullisBilinForm_of_even`,
  `Matrix.isCompl_span_cullisKernelVec_ker_cullisOneForm`, `Matrix.finrank_ker_cullisOneForm`,
  `Matrix.nondegenerate_cullisBilinForm_restrict_ker_of_odd`: odd-dimension kernel vector,
  complement splitting, and universal-characteristic nondegeneracy.
* `Matrix.exists_cullisDet_ne_zero_with_col`,
  `Matrix.eq_zero_of_forall_cullisDet_add_eq_of_even`,
  `Matrix.exists_cullisDet_ne_zero_with_two_cols`,
  `Matrix.exists_cullisDet_three_ne_zero_with_two_cols_iff`: symplectic frame completion and
  even-parity additive-radical triviality.
* `Matrix.natDegree_cullisDet_add_X_smul_le_one_iff_rank_le_one`,
  `Matrix.natDegree_cullisDet_three_add_X_smul_le_one_iff`,
  `Matrix.exists_lagrangian_containing_cols`: degree-`≤ 1` polynomial pencil characterizations for
  `k ≥ 4` and `k = 3`, and Lagrangian extension for `k = 3`.
-/

@[expose] public section

namespace Matrix

/-! ### 1. Canonical Cullis 1-form and alternating 2-form -/

section CanonicalForms

/-- The canonical alternating-sign `1`-form `v ↦ ∑ i, (-1)^i * v i` on `Fin n → R`. -/
def cullisOneForm (n : ℕ) (R : Type*) [CommRing R] : (Fin n → R) →ₗ[R] R where
  toFun v := ∑ i : Fin n, (-1 : R) ^ (i : ℕ) * v i
  map_add' u v := by simp [mul_add, Finset.sum_add_distrib]
  map_smul' c v := by simp [Finset.mul_sum, mul_left_comm]

/-- Definitional expansion of `Matrix.cullisOneForm`. -/
theorem cullisOneForm_def (n : ℕ) (R : Type*) [CommRing R] :
    cullisOneForm n R =
      { toFun := fun v ↦ ∑ i : Fin n, (-1 : R) ^ (i : ℕ) * v i
        map_add' := fun u v ↦ by simp [mul_add, Finset.sum_add_distrib]
        map_smul' := fun c v ↦ by simp [Finset.mul_sum, mul_left_comm] } := rfl

@[simp]
theorem cullisOneForm_apply (n : ℕ) (R : Type*) [CommRing R] (v : Fin n → R) :
    cullisOneForm n R v = ∑ i : Fin n, (-1 : R) ^ (i : ℕ) * v i := rfl

/-- Evaluation of `Matrix.cullisOneForm n R` on `Pi.single i a`. -/
theorem cullisOneForm_single (n : ℕ) (R : Type*) [CommRing R] (i : Fin n) (a : R) :
    cullisOneForm n R (Pi.single i a) = (-1 : R) ^ (i : ℕ) * a := by
  rw [cullisOneForm_apply, Finset.sum_eq_single i (fun j _ hj ↦ by simp [Pi.single_eq_of_ne hj])
    (fun h ↦ (h (Finset.mem_univ i)).elim)]; simp

/-- The canonical `n × n` alternating Cullis matrix with `(i, j)` entry `(-1)^(i + j)` for `i < j`,
`-(-1)^(i + j)` for `j < i`, and `0` on the diagonal. -/
def cullisTwoMatrix (n : ℕ) (R : Type*) [CommRing R] : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun (i j : Fin n) ↦
    if i < j then (-1 : R) ^ ((i : ℕ) + (j : ℕ))
    else if j < i then -(-1 : R) ^ ((i : ℕ) + (j : ℕ)) else 0

/-- Definitional expansion of `Matrix.cullisTwoMatrix`. -/
theorem cullisTwoMatrix_def (n : ℕ) (R : Type*) [CommRing R] :
    cullisTwoMatrix n R = Matrix.of fun (i j : Fin n) ↦
      if i < j then (-1 : R) ^ ((i : ℕ) + (j : ℕ))
      else if j < i then -(-1 : R) ^ ((i : ℕ) + (j : ℕ)) else 0 := rfl

@[simp]
theorem cullisTwoMatrix_apply (n : ℕ) (R : Type*) [CommRing R] (i j : Fin n) :
    cullisTwoMatrix n R i j =
      if i < j then (-1 : R) ^ ((i : ℕ) + (j : ℕ))
      else if j < i then -(-1 : R) ^ ((i : ℕ) + (j : ℕ)) else 0 := rfl

/-- `Matrix.cullisTwoMatrix n R` is alternating over every commutative ring `R`. -/
theorem isAlternating_cullisTwoMatrix (n : ℕ) (R : Type*) [CommRing R] :
    (cullisTwoMatrix n R).IsAlternating := by
  rw [isAlternating_iff]; refine ⟨?_, fun i ↦ by simp⟩
  ext i j; simp only [transpose_apply, Matrix.neg_apply, cullisTwoMatrix_apply]
  rcases lt_trichotomy i j with hij | rfl | hji
  · simp [hij, not_lt_of_gt hij, add_comm]
  · simp
  · simp [hji, not_lt_of_gt hji, add_comm]

/-- The canonical alternating bilinear form on `Fin n → R` via `Matrix.cullisTwoMatrix`. -/
def cullisBilinForm (n : ℕ) (R : Type*) [CommRing R] : LinearMap.BilinForm R (Fin n → R) :=
  Matrix.toBilin' (cullisTwoMatrix n R)

/-- Definitional expansion of `Matrix.cullisBilinForm`. -/
theorem cullisBilinForm_def (n : ℕ) (R : Type*) [CommRing R] :
    cullisBilinForm n R = Matrix.toBilin' (cullisTwoMatrix n R) := rfl

/-- `Matrix.cullisBilinForm n R` is alternating over every commutative ring `R`. -/
theorem isAlt_cullisBilinForm (n : ℕ) (R : Type*) [CommRing R] :
    (cullisBilinForm n R).IsAlt :=
  (isAlternating_cullisTwoMatrix n R).isAlt_toBilin'

/-- Explicit strictly upper-triangular evaluation formula for `Matrix.cullisBilinForm n R`. -/
theorem cullisBilinForm_apply (n : ℕ) (R : Type*) [CommRing R] (u v : Fin n → R) :
    cullisBilinForm n R u v =
      ∑ i : Fin n, ∑ j : Fin n,
        if i < j then (-1 : R) ^ ((i : ℕ) + (j : ℕ)) * (u i * v j - u j * v i) else 0 := by
  rw [cullisBilinForm_def, Matrix.toBilin'_apply]
  have hsplit : ∀ i j : Fin n, u i * cullisTwoMatrix n R i j * v j =
      (if i < j then (-1 : R) ^ ((i : ℕ) + (j : ℕ)) * (u i * v j) else 0) +
      (if j < i then -((-1 : R) ^ ((i : ℕ) + (j : ℕ)) * (u i * v j)) else 0) := fun i j ↦ by
    rw [cullisTwoMatrix_apply]; rcases lt_trichotomy i j with hij | rfl | hji
    · simp only [hij, not_lt_of_gt hij, ↓reduceIte, add_zero]; ring
    · simp
    · simp only [hji, not_lt_of_gt hji, ↓reduceIte, zero_add]; ring
  simp_rw [hsplit, Finset.sum_add_distrib]
  have hswap : (∑ i : Fin n, ∑ j : Fin n,
        if j < i then -((-1 : R) ^ ((i : ℕ) + (j : ℕ)) * (u i * v j)) else 0) =
      ∑ i : Fin n, ∑ j : Fin n,
        if i < j then -((-1 : R) ^ ((i : ℕ) + (j : ℕ)) * (u j * v i)) else 0 := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by rw [add_comm (j : ℕ)]
  rw [hswap, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hij : i < j
  · simp only [hij, ↓reduceIte]; ring
  · simp [hij]

/-- Evaluation of `Matrix.cullisBilinForm n R` on `Pi.single i a` and `Pi.single j b`. -/
theorem cullisBilinForm_single_single (n : ℕ) (R : Type*) [CommRing R] (i j : Fin n) (a b : R) :
    cullisBilinForm n R (Pi.single i a) (Pi.single j b) = a * b * cullisTwoMatrix n R i j := by
  rw [cullisBilinForm_def, Matrix.toBilin'_apply']
  simp only [dotProduct, mulVec, Pi.single_apply]
  rw [Finset.sum_eq_single i (fun r _ hr ↦ by simp [hr]) (fun h ↦ (h (Finset.mem_univ i)).elim)]
  simp only [↓reduceIte]
  rw [Finset.sum_eq_single j (fun c _ hc ↦ by simp [hc]) (fun h ↦ (h (Finset.mem_univ j)).elim)]
  simp only [↓reduceIte]; ring

/-- The canonical alternating `2`-form on `Fin n → R` associated to `Matrix.cullisTwoMatrix n R`. -/
def cullisTwoForm (n : ℕ) (R : Type*) [CommRing R] : (Fin n → R) [⋀^Fin 2]→ₗ[R] R :=
  (isAlternating_cullisTwoMatrix n R).toAlternatingMap

/-- Definitional expansion of `Matrix.cullisTwoForm`. -/
theorem cullisTwoForm_def (n : ℕ) (R : Type*) [CommRing R] :
    cullisTwoForm n R = (isAlternating_cullisTwoMatrix n R).toAlternatingMap := rfl

@[simp]
theorem cullisTwoForm_apply (n : ℕ) (R : Type*) [CommRing R] (v : Fin 2 → Fin n → R) :
    cullisTwoForm n R v = cullisBilinForm n R (v 0) (v 1) := by
  rw [cullisTwoForm_def, IsAlternating.toAlternatingMap_apply, cullisBilinForm_def,
    Matrix.toBilin'_apply']

end CanonicalForms

/-! ### 2. Characteristic-free divided-power and Pfaffian factorization -/

section PfaffianFactorization

private lemma sum_neg_one_pow_fin_of_odd {R : Type*} [CommRing R] {m : ℕ} (hm : Odd m) :
    ∑ i : Fin m, (-1 : R) ^ (i : ℕ) = 1 := by
  rw [Fin.sum_neg_one_pow, ite_eq_right (Nat.not_even_iff_odd.mpr hm)]

private lemma sum_neg_one_pow_fin_of_even {R : Type*} [CommRing R] {m : ℕ} (hm : Even m) :
    ∑ i : Fin m, (-1 : R) ^ (i : ℕ) = 0 := by
  rw [Fin.sum_neg_one_pow, ite_eq_left hm]

private lemma two_mul_sum_fin_val (k : ℕ) : 2 * ∑ j : Fin k, (j : ℕ) = k * (k - 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Fin.sum_univ_castSucc, mul_add]
    have hsum : 2 * ∑ x : Fin k, (x.castSucc : ℕ) = k * (k - 1) := by
      simpa [Fin.val_castSucc] using ih
    rw [hsum, Fin.val_last, Nat.add_sub_cancel]
    cases k with
    | zero => simp
    | succ k' => simp only [Nat.add_sub_cancel]; ring

private lemma orderEmb_eq_of_range_eq {n k : ℕ} {σ τ : Fin k ↪o Fin n}
    (h : Set.range σ = Set.range τ) : σ = τ := by
  apply Set.powersetCard.ofFinEmbEquiv.injective; apply Subtype.ext; ext x
  change x ∈ Set.powersetCard.ofFinEmbEquiv σ ↔ x ∈ Set.powersetCard.ofFinEmbEquiv τ
  rw [Set.powersetCard.mem_ofFinEmbEquiv_iff_mem_range,
    Set.powersetCard.mem_ofFinEmbEquiv_iff_mem_range, h]

private lemma cullisDetAlt_single_orderEmb {R : Type*} [CommRing R] {n k : ℕ}
    (σ : Fin k ↪o Fin n) :
    cullisDetAlt n k R (fun j ↦ Pi.single (σ j) 1) = (cullisSign σ : R) := by
  classical
  rw [cullisDetAlt_apply, cullisDet_eq_sum_orderEmb, Finset.sum_eq_single σ]
  · have h1 : (Matrix.of fun i j ↦ (Pi.single (σ j) (1 : R) : Fin n → R) i).submatrix σ id = 1 := by
      ext r c; simp [Matrix.one_apply, Pi.single_apply, σ.injective.eq_iff]
    rw [h1, det_one, mul_one]
  · intro τ _ hne
    have hex : ∃ r : Fin k, τ r ∉ Set.range σ := by
      by_contra hall; push Not at hall
      have hsub : Finset.univ.image τ ⊆ Finset.univ.image σ := fun x hx ↦ by
        rcases Finset.mem_image.mp hx with ⟨r, _, rfl⟩
        rcases hall r with ⟨c, hc⟩; exact Finset.mem_image.mpr ⟨c, Finset.mem_univ c, hc⟩
      have hcard : (Finset.univ.image τ).card = (Finset.univ.image σ).card := by
        rw [Finset.card_image_of_injective _ τ.injective,
          Finset.card_image_of_injective _ σ.injective]
      exact hne (orderEmb_eq_of_range_eq (by
        ext x; simpa using Finset.ext_iff.mp
          (Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard.symm)) x))
    rcases hex with ⟨r, hr⟩
    rw [det_eq_zero_of_row_eq_zero r fun c ↦ by
      simp only [submatrix_apply, id_eq, of_apply, Pi.single_apply]
      exact ite_eq_right fun heq ↦ hr ⟨c, heq.symm⟩, mul_zero]
  · intro h; exact (h (Finset.mem_univ σ)).elim

private lemma alternatingMap_eq_of_single_orderEmb {R : Type*} [CommRing R] {n k : ℕ}
    {f g : (Fin n → R) [⋀^Fin k]→ₗ[R] R}
    (h : ∀ σ : Fin k ↪o Fin n,
      f (fun j ↦ Pi.single (σ j) 1) = g (fun j ↦ Pi.single (σ j) 1)) : f = g := by
  classical
  refine Module.Basis.ext_alternating (Pi.basisFun R (Fin n)) fun idx hidx ↦ ?_
  let S : Finset (Fin n) := Finset.univ.image idx
  have hcard : S.card = k := by
    rw [Finset.card_image_of_injective _ hidx, Finset.card_univ, Fintype.card_fin]
  let σ : Fin k ↪o Fin n := S.orderEmbOfFin hcard
  have hmem : ∀ j : Fin k, idx j ∈ Set.range σ := fun j ↦ by
    rw [Finset.range_orderEmbOfFin]; exact Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩
  let toF : Fin k → Fin k := fun j ↦ (hmem j).choose
  have htoF : ∀ j : Fin k, σ (toF j) = idx j := fun j ↦ (hmem j).choose_spec
  have hinj : Function.Injective toF := fun j₁ j₂ heq ↦
    hidx ((htoF j₁).symm.trans ((congrArg σ heq).trans (htoF j₂)))
  let π : Equiv.Perm (Fin k) :=
    Equiv.ofBijective toF ⟨hinj, (Finite.injective_iff_bijective.mp hinj).2⟩
  have hidx_eq : (fun j ↦ Pi.basisFun R (Fin n) (idx j)) =
      (fun j ↦ Pi.single (σ j) (1 : R)) ∘ π := funext fun j ↦ by
    change Pi.basisFun R (Fin n) (idx j) = Pi.single (σ (toF j)) (1 : R)
    rw [htoF j, Pi.basisFun_apply]
  rw [hidx_eq, f.map_perm, g.map_perm, h σ]

private def upperOnesAlt (k : ℕ) (R : Type*) [Ring R] : Matrix (Fin k) (Fin k) R :=
  Matrix.of fun a b ↦ if a < b then 1 else if b < a then -1 else 0

private lemma isAlternating_upperOnesAlt (k : ℕ) (R : Type*) [Ring R] :
    (upperOnesAlt k R).IsAlternating := by
  rw [isAlternating_iff]; refine ⟨?_, fun i ↦ by simp [upperOnesAlt]⟩
  ext i j; simp only [transpose_apply, Matrix.neg_apply, upperOnesAlt, of_apply]
  rcases lt_trichotomy i j with hij | rfl | hji
  · simp [hij, not_lt_of_gt hij]
  · simp
  · simp [hji, not_lt_of_gt hji]

private lemma pfaffian_upperOnesAlt (m : ℕ) (R : Type*) [CommRing R] :
    (isAlternating_upperOnesAlt (2 * m) R).pfaffian = 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [IsAlternating.pfaffian_succ]
    have hterm : ∀ k : Fin (2 * m + 1),
        (-1 : R) ^ (k : ℕ) * upperOnesAlt (2 * (m + 1)) R 0 (Fin.cast (by omega) k.succ) *
          ((isAlternating_upperOnesAlt (2 * (m + 1)) R).submatrix
            (fun j : Fin (2 * m) ↦ Fin.cast (by omega) (k.succAbove j).succ)).pfaffian =
          (-1 : R) ^ (k : ℕ) := fun k ↦ by
      have hent : upperOnesAlt (2 * (m + 1)) R 0 (Fin.cast (by omega) k.succ) = 1 := by
        simp [upperOnesAlt]
      have hsub : ((isAlternating_upperOnesAlt (2 * (m + 1)) R).submatrix
          (fun j : Fin (2 * m) ↦ Fin.cast (by omega) (k.succAbove j).succ)).pfaffian = 1 := by
        refine (IsAlternating.pfaffian_eq_of_eq _ (isAlternating_upperOnesAlt (2 * m) R) rfl
          fun a b ↦ ?_).trans ih
        simp only [submatrix_apply, upperOnesAlt, of_apply]
        have hmono : StrictMono (fun j : Fin (2 * m) ↦
            (Fin.cast (show 2 * m + 2 = 2 * (m + 1) by omega) (k.succAbove j).succ)) :=
          fun x y hxy ↦ by
            rw [Fin.lt_def]; simp only [Fin.val_cast, Fin.val_succ]
            exact Nat.add_lt_add_right (Fin.lt_def.mp (Fin.strictMono_succAbove k hxy)) 1
        rcases lt_trichotomy a b with hab | rfl | hba
        · simp [hab]
        · simp
        · simp [hba, not_lt_of_gt hba]
      rw [hent, hsub, mul_one, mul_one]
    simp_rw [hterm]; exact sum_neg_one_pow_fin_of_odd ⟨m, rfl⟩

private lemma dividedPow_cullisTwoForm_single_orderEmb {R : Type*} [CommRing R] {n m : ℕ}
    (σ : Fin (2 * m) ↪o Fin n) :
    AlternatingMap.dividedPow (cullisTwoForm n R) m (fun j ↦ Pi.single (σ j) 1) =
      ∏ j : Fin (2 * m), (-1 : R) ^ (σ j : ℕ) := by
  let η : (Fin (2 * m) → R) →ₗ[R] (Fin n → R) :=
    Finsupp.linearCombination R (fun j : Fin (2 * m) ↦ (Pi.single (σ j) (1 : R) : Fin n → R)) ∘ₗ
      (Finsupp.linearEquivFunOnFinite R R (Fin (2 * m))).symm.toLinearMap
  have hη_single : ∀ j : Fin (2 * m), η (Pi.single j 1) = Pi.single (σ j) 1 := fun j ↦ by simp [η]
  have hpull : (cullisTwoForm n R).compLinearMap η =
      ((isAlternating_cullisTwoMatrix n R).submatrix σ).toAlternatingMap := by
    refine Module.Basis.ext_alternating (Pi.basisFun R (Fin (2 * m))) fun idx _ ↦ ?_
    change cullisTwoForm n R (fun i ↦ η (Pi.basisFun R (Fin (2 * m)) (idx i))) =
      ((isAlternating_cullisTwoMatrix n R).submatrix σ).toAlternatingMap
        (fun i ↦ Pi.basisFun R (Fin (2 * m)) (idx i))
    simp only [Pi.basisFun_apply, hη_single, cullisTwoForm_apply, cullisBilinForm_single_single,
      one_mul, IsAlternating.toAlternatingMap_apply]
    simp [submatrix_apply]
  have hdiv := congr($(AlternatingMap.dividedPow_compLinearMap (cullisTwoForm n R) η m)
    (fun j : Fin (2 * m) ↦ Pi.single j 1))
  rw [hpull, AlternatingMap.compLinearMap_apply] at hdiv
  have hpf : AlternatingMap.dividedPow (cullisTwoForm n R) m (fun j ↦ Pi.single (σ j) 1) =
      ((isAlternating_cullisTwoMatrix n R).submatrix σ).pfaffian := by
    rw [IsAlternating.pfaffian_def, ← hdiv]
    exact congrArg _ (funext fun j ↦ (hη_single j).symm)
  rw [hpf]
  let D : Matrix (Fin (2 * m)) (Fin (2 * m)) R :=
    Matrix.diagonal (fun a : Fin (2 * m) ↦ (-1 : R) ^ (σ a : ℕ))
  have hcongr_mat : (cullisTwoMatrix n R).submatrix σ σ = Dᵀ * upperOnesAlt (2 * m) R * D := by
    ext a b
    simp only [submatrix_apply, cullisTwoMatrix_apply, D, diagonal_transpose, diagonal_mul,
      mul_diagonal, upperOnesAlt, of_apply]
    rcases lt_trichotomy a b with hab | rfl | hba
    · simp only [hab, σ.lt_iff_lt.mpr hab, ↓reduceIte, mul_one, pow_add]
    · simp
    · simp only [hba, σ.lt_iff_lt.mpr hba, not_lt_of_gt hba, not_lt_of_gt (σ.lt_iff_lt.mpr hba),
        ↓reduceIte, mul_neg, mul_one, neg_mul, pow_add]
  have hpf_eq : ((isAlternating_cullisTwoMatrix n R).submatrix σ).pfaffian =
      ((isAlternating_upperOnesAlt (2 * m) R).congr D).pfaffian :=
    IsAlternating.pfaffian_eq_of_eq _ _ rfl fun a b ↦ congrFun (congrFun hcongr_mat a) b
  rw [hpf_eq, (isAlternating_upperOnesAlt (2 * m) R).pfaffian_congr D, pfaffian_upperOnesAlt,
    mul_one, det_diagonal]

/-- **Characteristic-free divided-power factorization of `Matrix.cullisDetAlt` in even degree.**
For all `n, m : ℕ` and every commutative ring `R`,
`cullisDetAlt n (2 * m) R = (-1)^(m * (2 * m - 1)) • γ_m(cullisTwoForm n R)`. -/
theorem cullisDetAlt_two_mul (n m : ℕ) (R : Type*) [CommRing R] :
    cullisDetAlt n (2 * m) R =
      (-1 : R) ^ (m * (2 * m - 1)) • AlternatingMap.dividedPow (cullisTwoForm n R) m := by
  refine alternatingMap_eq_of_single_orderEmb fun σ ↦ ?_
  have hsum : ∑ j : Fin (2 * m), (j : ℕ) = m * (2 * m - 1) := by
    have h := two_mul_sum_fin_val (2 * m)
    rw [show (2 * m) * (2 * m - 1) = 2 * (m * (2 * m - 1)) by ring] at h
    exact Nat.mul_left_cancel (by decide : 0 < 2) h
  rw [cullisDetAlt_single_orderEmb, smul_apply, smul_eq_mul,
    dividedPow_cullisTwoForm_single_orderEmb, cullisSign_eq_neg_one_pow_add, hsum, Int.cast_pow,
    Int.cast_neg, Int.cast_one, pow_add, Finset.prod_pow_eq_pow_sum, mul_comm]

/-- Pointwise evaluation of `Matrix.cullisDetAlt_two_mul`. -/
theorem cullisDetAlt_two_mul_apply (n m : ℕ) (R : Type*) [CommRing R]
    (v : Fin (2 * m) → Fin n → R) :
    cullisDetAlt n (2 * m) R v =
      (-1 : R) ^ (m * (2 * m - 1)) * AlternatingMap.dividedPow (cullisTwoForm n R) m v := by
  rw [cullisDetAlt_two_mul, smul_apply, smul_eq_mul]

/-- **Characteristic-free Pfaffian formula for even-column Cullis determinants.** For every
`X : Matrix (Fin n) (Fin (2 * m)) R` over any commutative ring `R`,
`cullisDet X = (-1)^(m * (2 * m - 1)) * Pf(Xᵀ * cullisTwoMatrix n R * X)`. -/
theorem cullisDet_two_mul_eq_pfaffian {n m : ℕ} {R : Type*} [CommRing R]
    (X : Matrix (Fin n) (Fin (2 * m)) R) :
    cullisDet X =
      (-1 : R) ^ (m * (2 * m - 1)) * ((isAlternating_cullisTwoMatrix n R).congr X).pfaffian := by
  rw [cullisDet_eq_cullisDetAlt, cullisDetAlt_two_mul_apply]; congr 1
  have hpull : ((isAlternating_cullisTwoMatrix n R).congr X).toAlternatingMap =
      (cullisTwoForm n R).compLinearMap X.mulVecLin := by
    ext v; simp only [IsAlternating.toAlternatingMap_apply, AlternatingMap.compLinearMap_apply,
      cullisTwoForm_apply, cullisBilinForm_def, Matrix.toBilin'_apply', mulVecLin_apply,
      ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
  have hdiv := congr($(AlternatingMap.dividedPow_compLinearMap (cullisTwoForm n R) X.mulVecLin m)
    (fun j : Fin (2 * m) ↦ Pi.single j 1))
  rw [← hpull, AlternatingMap.compLinearMap_apply] at hdiv
  rw [IsAlternating.pfaffian_def, ← hdiv]
  exact congrArg _ (funext fun j ↦ by ext i; simp [Matrix.mulVec_single, col_apply])

private lemma wedge_one_left_domDomCongr_apply {R M : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] :
    ∀ (l : ℕ) (α : M [⋀^Fin 1]→ₗ[R] R) (ψ : M [⋀^Fin l]→ₗ[R] R) (v : Fin (l + 1) → M),
      (AlternatingMap.wedge α ψ).domDomCongr (finCongr (Nat.add_comm 1 l)) v =
        ∑ r : Fin (l + 1), (-1 : R) ^ (r : ℕ) * α ![v r] * ψ (fun j : Fin l ↦ v (r.succAbove j))
  | 0, α, ψ, v => by
    rw [AlternatingMap.domDomCongr_apply, AlternatingMap.wedge_zero_deg_right_apply,
      Fin.sum_univ_one]
    simp only [Fin.val_zero, pow_zero, one_mul]
    congr 1
    · exact congrArg α (funext fun i ↦ by fin_cases i; rfl)
    · exact congrArg ψ (Subsingleton.elim _ _)
  | l + 1, α, ψ, v => by
    let e : Fin (1 + (l + 1)) ≃ Fin (l + 1 + 1) := finCongr (Nat.add_comm 1 (l + 1))
    let w : Fin (1 + (l + 1)) → M := v ∘ e
    have hlhs : (AlternatingMap.wedge α ψ).domDomCongr (finCongr (Nat.add_comm 1 (l + 1))) v =
        AlternatingMap.wedge α ψ w := rfl
    have hw : w = Matrix.vecCons (v 0)
        (fun i : Fin (1 + l) ↦ v (Fin.cast (Nat.add_comm 1 l) i).succ) := by
      ext i; cases i using Fin.cases with
      | zero => rfl
      | succ i => exact congrArg v (Fin.ext (by simp [e]))
    have h := congr($(AlternatingMap.curryLeft_wedge (k := 0) (l := l) α ψ (v 0))
      (fun i : Fin (1 + l) ↦ v (Fin.cast (Nat.add_comm 1 l) i).succ))
    simp only [AlternatingMap.curryLeft_apply_apply, ← hw, add_apply,
      AlternatingMap.domDomCongr_apply, AlternatingMap.wedge_zero_deg_left_apply, zero_add,
      pow_one, neg_one_smul, neg_apply] at h
    rw [hlhs, h, Fin.sum_univ_succ]; simp only [Fin.val_zero, pow_zero, one_mul, Fin.val_succ]
    congr 1
    · congr 1
      · exact congrArg α (funext fun i ↦ by fin_cases i; rfl)
      · exact congrArg ψ (funext fun j ↦ congrArg v (Fin.ext (by simp)))
    · have hih := wedge_one_left_domDomCongr_apply l α (ψ.curryLeft (v 0))
        (fun i : Fin (l + 1) ↦ v i.succ)
      have harg : AlternatingMap.wedge α (ψ.curryLeft (v 0))
          (fun i : Fin (1 + l) ↦ v (Fin.cast (Nat.add_comm 1 l) i).succ) =
          (AlternatingMap.wedge α (ψ.curryLeft (v 0))).domDomCongr (finCongr (Nat.add_comm 1 l))
            (fun i : Fin (l + 1) ↦ v i.succ) :=
        congrArg (AlternatingMap.wedge α (ψ.curryLeft (v 0)))
          (funext fun i ↦ congrArg v (Fin.ext (by simp)))
      rw [harg, hih, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      have hψ : (ψ.curryLeft (v 0)) (fun j : Fin l ↦ v (r.succAbove j).succ) =
          ψ (fun j : Fin (l + 1) ↦ v (r.succ.succAbove j)) := by
        rw [AlternatingMap.curryLeft_apply_apply]
        refine congrArg ψ (funext fun j ↦ ?_)
        cases j using Fin.cases with
        | zero => rfl
        | succ j => exact congrArg v (Fin.ext (by simp [Fin.succ_succAbove_succ]))
      rw [hψ, pow_succ]; ring

/-- **Characteristic-free divided-power factorization of `Matrix.cullisDetAlt` in odd degree.**
For all `n, m : ℕ` and every commutative ring `R`, `cullisDetAlt n (2 * m + 1) R` equals
`(-1)^(m * (2 * m + 1)) • (cullisOneForm n R ∧ γ_m(cullisTwoForm n R))` reindexed along
`1 + 2 * m = 2 * m + 1`. -/
theorem cullisDetAlt_two_mul_add_one (n m : ℕ) (R : Type*) [CommRing R] :
    cullisDetAlt n (2 * m + 1) R =
      (-1 : R) ^ (m * (2 * m + 1)) •
        (AlternatingMap.wedge
          (AlternatingMap.ofSubsingleton R (Fin n → R) R (0 : Fin 1) (cullisOneForm n R))
          (AlternatingMap.dividedPow (cullisTwoForm n R) m)).domDomCongr
            (finCongr (Nat.add_comm 1 (2 * m))) := by
  refine alternatingMap_eq_of_single_orderEmb fun σ ↦ ?_
  have hsum : ∑ j : Fin (2 * m + 1), (j : ℕ) = m * (2 * m + 1) := by
    have h := two_mul_sum_fin_val (2 * m + 1)
    rw [Nat.add_sub_cancel, show (2 * m + 1) * (2 * m) = 2 * (m * (2 * m + 1)) by ring] at h
    exact Nat.mul_left_cancel (by decide : 0 < 2) h
  rw [cullisDetAlt_single_orderEmb, smul_apply, smul_eq_mul, wedge_one_left_domDomCongr_apply]
  have hterm : ∀ r : Fin (2 * m + 1),
      (-1 : R) ^ (r : ℕ) *
        (AlternatingMap.ofSubsingleton R (Fin n → R) R (0 : Fin 1) (cullisOneForm n R))
          ![Pi.single (σ r) 1] *
        AlternatingMap.dividedPow (cullisTwoForm n R) m
          (fun j : Fin (2 * m) ↦ Pi.single (σ (r.succAbove j)) 1) =
        (-1 : R) ^ (r : ℕ) * ∏ j : Fin (2 * m + 1), (-1 : R) ^ (σ j : ℕ) := fun r ↦ by
    have h1 : (AlternatingMap.ofSubsingleton R (Fin n → R) R (0 : Fin 1) (cullisOneForm n R))
        ![Pi.single (σ r) 1] = (-1 : R) ^ (σ r : ℕ) := by
      change cullisOneForm n R ((![Pi.single (σ r) (1 : R)] : Fin 1 → Fin n → R) 0) = _
      simpa using cullisOneForm_single n R (σ r) 1
    have h2 : AlternatingMap.dividedPow (cullisTwoForm n R) m
        (fun j : Fin (2 * m) ↦ Pi.single (σ (r.succAbove j)) 1) =
        ∏ j : Fin (2 * m), (-1 : R) ^ (σ (r.succAbove j) : ℕ) :=
      dividedPow_cullisTwoForm_single_orderEmb ((Fin.succAboveOrderEmb r).trans σ)
    rw [h1, h2, mul_assoc, ← Fin.prod_univ_succAbove (fun j ↦ (-1 : R) ^ (σ j : ℕ)) r]
  simp_rw [hterm, ← Finset.sum_mul, sum_neg_one_pow_fin_of_odd ⟨m, rfl⟩, one_mul,
    cullisSign_eq_neg_one_pow_add, hsum, Int.cast_pow, Int.cast_neg, Int.cast_one, pow_add,
    Finset.prod_pow_eq_pow_sum, mul_comm]

/-- Explicit Laplace-style evaluation formula for `Matrix.cullisDetAlt n (2 * m + 1) R`. -/
theorem cullisDetAlt_two_mul_add_one_apply (n m : ℕ) (R : Type*) [CommRing R]
    (v : Fin (2 * m + 1) → Fin n → R) :
    cullisDetAlt n (2 * m + 1) R v =
      (-1 : R) ^ (m * (2 * m + 1)) *
        ∑ r : Fin (2 * m + 1), (-1 : R) ^ (r : ℕ) * cullisOneForm n R (v r) *
          AlternatingMap.dividedPow (cullisTwoForm n R) m (fun j ↦ v (r.succAbove j)) := by
  rw [cullisDetAlt_two_mul_add_one, smul_apply, smul_eq_mul, wedge_one_left_domDomCongr_apply]; rfl

end PfaffianFactorization

/-! ### 3. Kernel vector, complement splitting, and universal-characteristic nondegeneracy -/

section Nondegeneracy

/-- The all-ones vector `(1, …, 1) : Fin n → R`, which spans the kernel of
`Matrix.cullisBilinForm n R` when `n` is odd. -/
def cullisKernelVec (n : ℕ) (R : Type*) [CommRing R] : Fin n → R := fun _ ↦ 1

/-- Definitional expansion of `Matrix.cullisKernelVec`. -/
theorem cullisKernelVec_def (n : ℕ) (R : Type*) [CommRing R] :
    cullisKernelVec n R = fun _ ↦ 1 := rfl

@[simp]
theorem cullisKernelVec_apply (n : ℕ) (R : Type*) [CommRing R] (i : Fin n) :
    cullisKernelVec n R i = 1 := rfl

/-- When `n` is odd, `Matrix.cullisOneForm n R` evaluates to `1` on `Matrix.cullisKernelVec n R`. -/
theorem cullisOneForm_cullisKernelVec_of_odd {n : ℕ} {R : Type*} [CommRing R] (hn : Odd n) :
    cullisOneForm n R (cullisKernelVec n R) = 1 := by
  simp only [cullisOneForm_apply, cullisKernelVec_apply, mul_one]
  exact sum_neg_one_pow_fin_of_odd hn

private lemma cullisTwoMatrix_mulVec_cullisKernelVec_of_odd {n : ℕ} {R : Type*} [CommRing R]
    (hn : Odd n) : cullisTwoMatrix n R *ᵥ cullisKernelVec n R = 0 := by
  ext i; simp only [mulVec, dotProduct, cullisKernelVec_apply, mul_one, Pi.zero_apply]
  have hsum : ∑ j : Fin n, cullisTwoMatrix n R i j = (-1 : R) ^ (i : ℕ) *
      ((∑ j : Fin n, if i < j then (-1 : R) ^ (j : ℕ) else 0) -
       (∑ j : Fin n, if j < i then (-1 : R) ^ (j : ℕ) else 0)) := by
    rw [mul_sub, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [cullisTwoMatrix_apply]; rcases lt_trichotomy i j with hij | rfl | hji
    · simp only [hij, ↓reduceIte, not_lt_of_gt hij, mul_zero, sub_zero, pow_add]
    · simp
    · simp only [hji, not_lt_of_gt hji, ↓reduceIte, mul_zero, zero_sub, pow_add]
  have hlt : (∑ j : Fin n, if j < i then (-1 : R) ^ (j : ℕ) else 0) =
      if Even (i : ℕ) then 0 else 1 := by
    rw [← Fin.sum_neg_one_pow (R := R) (i : ℕ), ← Finset.sum_filter]
    refine Finset.sum_bij
      (fun (j : Fin n) hj ↦ (⟨j.1, Fin.lt_def.mp (Finset.mem_filter.mp hj).2⟩ : Fin i.1))
      (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
      (fun k _ ↦ ⟨⟨k.1, lt_trans k.2 i.isLt⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.lt_def.mpr k.2⟩, rfl⟩)
      (fun _ _ ↦ rfl)
  have htot : (∑ j : Fin n, if j < i then (-1 : R) ^ (j : ℕ) else 0) + (-1 : R) ^ (i : ℕ) +
      (∑ j : Fin n, if i < j then (-1 : R) ^ (j : ℕ) else 0) = 1 := by
    have h1 := sum_neg_one_pow_fin_of_odd (R := R) hn
    have hsplit : ∑ j : Fin n, (-1 : R) ^ (j : ℕ) = ∑ j : Fin n,
        ((if j < i then (-1 : R) ^ (j : ℕ) else 0) + (if j = i then (-1 : R) ^ (j : ℕ) else 0) +
         (if i < j then (-1 : R) ^ (j : ℕ) else 0)) := Finset.sum_congr rfl fun j _ ↦ by
      rcases lt_trichotomy j i with hji | rfl | hij <;> simp [*, ne_of_lt, ne_of_gt, not_lt_of_gt]
    rw [hsplit, Finset.sum_add_distrib, Finset.sum_add_distrib] at h1
    simpa [Finset.sum_eq_single i (fun j _ hj ↦ ite_eq_right hj)
      (fun h ↦ (h (Finset.mem_univ i)).elim)] using h1
  rw [hsum]; by_cases he : Even (i : ℕ)
  · rw [hlt, ite_eq_left he, he.neg_one_pow] at htot
    simp [hlt, ite_eq_left he, show (∑ j : Fin n, if i < j then (-1 : R) ^ (j : ℕ) else 0) = 0 by
      simpa using htot]
  · have ho : Odd (i : ℕ) := Nat.not_even_iff_odd.mp he
    rw [hlt, ite_eq_right he, ho.neg_one_pow] at htot
    simp [hlt, ite_eq_right he, show (∑ j : Fin n, if i < j then (-1 : R) ^ (j : ℕ) else 0) = 1 by
      simpa using htot]

/-- When `n` is odd, `Matrix.cullisKernelVec n R` is right-orthogonal to every vector under
`Matrix.cullisBilinForm n R`. -/
theorem cullisBilinForm_cullisKernelVec_right_of_odd {n : ℕ} {R : Type*} [CommRing R] (hn : Odd n)
    (v : Fin n → R) : cullisBilinForm n R v (cullisKernelVec n R) = 0 := by
  rw [cullisBilinForm_def, Matrix.toBilin'_apply', cullisTwoMatrix_mulVec_cullisKernelVec_of_odd hn,
    dotProduct_zero]

/-- When `n` is odd, `Matrix.cullisKernelVec n R` is left-orthogonal to every vector under
`Matrix.cullisBilinForm n R`. -/
theorem cullisBilinForm_cullisKernelVec_left_of_odd {n : ℕ} {R : Type*} [CommRing R] (hn : Odd n)
    (v : Fin n → R) : cullisBilinForm n R (cullisKernelVec n R) v = 0 := by
  rw [← (isAlt_cullisBilinForm n R).neg_eq, cullisBilinForm_cullisKernelVec_right_of_odd hn,
    neg_zero]

private lemma cullisTwoMatrix_mulVec_add_succ {n : ℕ} {R : Type*} [CommRing R] (u : Fin n → R)
    (i : ℕ) (hi : i + 1 < n) :
    (cullisTwoMatrix n R *ᵥ u) ⟨i, by omega⟩ + (cullisTwoMatrix n R *ᵥ u) ⟨i + 1, hi⟩ =
      u ⟨i, by omega⟩ - u ⟨i + 1, hi⟩ := by
  let i₀ : Fin n := ⟨i, by omega⟩; let i₁ : Fin n := ⟨i + 1, hi⟩
  have hlt01 : i₀ < i₁ := Fin.mk_lt_mk.mpr (Nat.lt_succ_self i)
  have hodd : (-1 : R) ^ (i + (i + 1)) = -1 := by
    rw [show i + (i + 1) = 2 * i + 1 by omega, pow_succ, pow_mul]; simp
  have hodd' : (-1 : R) ^ (i + 1 + i) = -1 := by
    rw [show i + 1 + i = 2 * i + 1 by omega, pow_succ, pow_mul]; simp
  change ∑ j : Fin n, cullisTwoMatrix n R i₀ j * u j +
      ∑ j : Fin n, cullisTwoMatrix n R i₁ j * u j = u i₀ - u i₁
  rw [← Finset.sum_add_distrib]
  have hent : ∀ j : Fin n, cullisTwoMatrix n R i₀ j * u j + cullisTwoMatrix n R i₁ j * u j =
      (if j = i₀ then u i₀ else 0) + (if j = i₁ then -u i₁ else 0) := fun j ↦ by
    rw [← add_mul]
    by_cases hj0 : j = i₀
    · subst hj0; simp only [cullisTwoMatrix_apply, lt_irrefl, ↓reduceIte, hlt01,
        not_lt_of_gt hlt01, zero_add, ne_of_lt hlt01, add_zero]
      change -(-1 : R) ^ (i + 1 + i) * u i₀ = u i₀; rw [hodd']; ring
    · by_cases hj1 : j = i₁
      · subst hj1; simp only [cullisTwoMatrix_apply, hlt01, lt_irrefl, ↓reduceIte, add_zero,
          ne_of_gt hlt01, zero_add]
        change (-1 : R) ^ (i + (i + 1)) * u i₁ = -u i₁; rw [hodd]; ring
      · simp only [hj0, hj1, ↓reduceIte, add_zero]
        have hzero : cullisTwoMatrix n R i₀ j + cullisTwoMatrix n R i₁ j = 0 := by
          have hjval_ne0 : (j : ℕ) ≠ i := fun h ↦ hj0 (Fin.ext h)
          have hjval_ne1 : (j : ℕ) ≠ i + 1 := fun h ↦ hj1 (Fin.ext h)
          rw [cullisTwoMatrix_apply, cullisTwoMatrix_apply]
          by_cases hjlt : (j : ℕ) < i
          · have h1 : j < i₀ := hjlt; have h2 : j < i₁ := by change (j : ℕ) < i + 1; omega
            simp only [not_lt_of_gt h1, h1, not_lt_of_gt h2, h2, ↓reduceIte]
            change -(-1 : R) ^ (i + (j : ℕ)) + -(-1 : R) ^ (i + 1 + (j : ℕ)) = 0
            rw [show i + 1 + (j : ℕ) = (i + (j : ℕ)) + 1 by omega, pow_succ]; ring
          · have h1 : i₀ < j := by change i < (j : ℕ); omega
            have h2 : i₁ < j := by change i + 1 < (j : ℕ); omega
            simp only [h1, h2, ↓reduceIte]
            change (-1 : R) ^ (i + (j : ℕ)) + (-1 : R) ^ (i + 1 + (j : ℕ)) = 0
            rw [show i + 1 + (j : ℕ) = (i + (j : ℕ)) + 1 by omega, pow_succ]; ring
        rw [hzero, zero_mul]
  simp_rw [hent, Finset.sum_add_distrib]; simp [sub_eq_add_neg]

private lemma const_of_cullisTwoMatrix_mulVec_eq_zero {n : ℕ} {R : Type*} [CommRing R]
    {u : Fin n → R} (hu : cullisTwoMatrix n R *ᵥ u = 0) (i j : Fin n) : u i = u j := by
  have hstep : ∀ (k : ℕ) (hk : k < n), u ⟨k, hk⟩ = u ⟨0, Nat.zero_lt_of_lt hk⟩ := fun k ↦ by
    induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro hk; have hadd := cullisTwoMatrix_mulVec_add_succ u k hk
      rw [hu, Pi.zero_apply, Pi.zero_apply, add_zero] at hadd
      exact (sub_eq_zero.mp hadd.symm).symm.trans (ih (by omega))
  exact (hstep i.val i.isLt).trans (hstep j.val j.isLt).symm

/-- **Nondegeneracy in even dimension over every field (including characteristic `2`).** -/
theorem nondegenerate_cullisBilinForm_of_even {n : ℕ} {F : Type*} [Field F] (hn : Even n) :
    (cullisBilinForm n F).Nondegenerate := by
  have hsep : (cullisBilinForm n F).SeparatingRight := fun u hu ↦ by
    have hmul : cullisTwoMatrix n F *ᵥ u = 0 := by
      ext i; simpa [cullisBilinForm_def, Matrix.toBilin'_apply'] using hu (Pi.single i 1)
    rcases Nat.eq_zero_or_pos n with rfl | hpos
    · ext i; exact i.elim0
    · let c : F := u ⟨0, hpos⟩
      have hconst : ∀ j : Fin n, u j = c := fun j ↦
        const_of_cullisTwoMatrix_mulVec_eq_zero hmul j ⟨0, hpos⟩
      have h0 : (cullisTwoMatrix n F *ᵥ u) ⟨0, hpos⟩ = -c := by
        simp only [mulVec, dotProduct, hconst]; rw [← Finset.sum_mul]
        have hrow : ∑ j : Fin n, cullisTwoMatrix n F ⟨0, hpos⟩ j = -1 := by
          have hterm : ∀ j : Fin n, cullisTwoMatrix n F ⟨0, hpos⟩ j =
              (-1 : F) ^ (j : ℕ) - if j = ⟨0, hpos⟩ then 1 else 0 := fun j ↦ by
            rw [cullisTwoMatrix_apply]; by_cases hj : j = ⟨0, hpos⟩
            · subst hj; simp
            · have h0j : (⟨0, hpos⟩ : Fin n) < j :=
                Fin.lt_def.mpr (Nat.pos_of_ne_zero fun h ↦ hj (Fin.ext h))
              simp [h0j, hj]
          simp_rw [hterm, Finset.sum_sub_distrib]; rw [sum_neg_one_pow_fin_of_even hn]; simp
        rw [hrow, neg_one_mul]
      rw [hmul, Pi.zero_apply] at h0
      ext j; rw [hconst j, neg_eq_zero.mp h0.symm]; rfl
  exact ⟨fun u hu ↦ hsep u fun v ↦ (isAlt_cullisBilinForm n F).isRefl.eq_zero (hu v), hsep⟩

/-- When `n` is odd, `span {cullisKernelVec n F}` and `ker (cullisOneForm n F)` are complementary
subspaces of `Fin n → F`. -/
theorem isCompl_span_cullisKernelVec_ker_cullisOneForm {n : ℕ} {F : Type*} [Field F] (hn : Odd n) :
    IsCompl (Submodule.span F {cullisKernelVec n F}) (LinearMap.ker (cullisOneForm n F)) := by
  rw [isCompl_iff, Submodule.disjoint_def, codisjoint_iff, eq_top_iff]
  refine ⟨fun x hx hxker ↦ ?_, fun v _ ↦ ?_⟩
  · rcases Submodule.mem_span_singleton.mp hx with ⟨c, rfl⟩
    have hc : cullisOneForm n F (c • cullisKernelVec n F) = 0 := LinearMap.mem_ker.mp hxker
    rw [map_smul, cullisOneForm_cullisKernelVec_of_odd hn, smul_eq_mul, mul_one] at hc; simp [hc]
  · let c : F := cullisOneForm n F v
    have h1 : c • cullisKernelVec n F ∈ Submodule.span F {cullisKernelVec n F} :=
      Submodule.smul_mem _ c (Submodule.subset_span (Set.mem_singleton _))
    have h2 : v - c • cullisKernelVec n F ∈ LinearMap.ker (cullisOneForm n F) := by
      rw [LinearMap.mem_ker, map_sub, map_smul, cullisOneForm_cullisKernelVec_of_odd hn,
        smul_eq_mul, mul_one, sub_self]
    simpa [add_sub_cancel] using Submodule.add_mem_sup h1 h2

/-- When `n` is odd, `LinearMap.ker (Matrix.cullisOneForm n F)` has dimension `n - 1`. -/
theorem finrank_ker_cullisOneForm {n : ℕ} {F : Type*} [Field F] (hn : Odd n) :
    Module.finrank F (LinearMap.ker (cullisOneForm n F)) = n - 1 := by
  have hsum := Submodule.finrank_add_eq_of_isCompl
    (isCompl_span_cullisKernelVec_ker_cullisOneForm (F := F) hn)
  have hne : cullisKernelVec n F ≠ 0 := fun h ↦ by
    have h1 := cullisOneForm_cullisKernelVec_of_odd (R := F) hn
    rw [h, map_zero] at h1; exact zero_ne_one h1
  rw [finrank_span_singleton hne, Module.finrank_fin_fun] at hsum; omega

/-- **Nondegeneracy on `ker (cullisOneForm n F)` in odd dimension over every field (including
characteristic `2`).** -/
theorem nondegenerate_cullisBilinForm_restrict_ker_of_odd {n : ℕ} {F : Type*} [Field F]
    (hn : Odd n) :
    ((cullisBilinForm n F).restrict (LinearMap.ker (cullisOneForm n F))).Nondegenerate := by
  have hcompl := isCompl_span_cullisKernelVec_ker_cullisOneForm (F := F) hn
  have hsep : ((cullisBilinForm n F).restrict
      (LinearMap.ker (cullisOneForm n F))).SeparatingRight := fun ⟨u, hu⟩ horth ↦ by
    have hall : ∀ v : Fin n → F, cullisBilinForm n F v u = 0 := fun v ↦ by
      rcases Submodule.mem_sup.mp (hcompl.sup_eq_top ▸ Submodule.mem_top : v ∈ _) with
        ⟨a, ha, b, hb, rfl⟩
      rcases Submodule.mem_span_singleton.mp ha with ⟨c, rfl⟩
      rw [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply,
        cullisBilinForm_cullisKernelVec_left_of_odd hn, smul_zero, zero_add]
      exact horth ⟨b, hb⟩
    have hmul : cullisTwoMatrix n F *ᵥ u = 0 := by
      ext i; simpa [cullisBilinForm_def, Matrix.toBilin'_apply'] using hall (Pi.single i 1)
    let c : F := u ⟨0, hn.pos⟩
    have hconst : u = c • cullisKernelVec n F := funext fun j ↦ by
      simpa [c] using const_of_cullisTwoMatrix_mulVec_eq_zero hmul j ⟨0, hn.pos⟩
    have hc0 : c = 0 := by
      have hker := LinearMap.mem_ker.mp hu
      rwa [hconst, map_smul, cullisOneForm_cullisKernelVec_of_odd hn, smul_eq_mul, mul_one] at hker
    exact Subtype.ext (by change u = 0; rw [hconst, hc0, zero_smul])
  have halt : ((cullisBilinForm n F).restrict (LinearMap.ker (cullisOneForm n F))).IsAlt :=
    fun x ↦ isAlt_cullisBilinForm n F x
  exact ⟨fun u hu ↦ hsep u fun v ↦ halt.isRefl.eq_zero (hu v), hsep⟩

end Nondegeneracy

/-! ### 4. Symplectic frame completion and even-parity additive radical -/

section FrameCompletion

private lemma exists_gram_det_ne_zero_extending {F V : Type*} [Field F] [AddCommGroup V]
    [Module F V] [FiniteDimensional F V] {B : LinearMap.BilinForm F V} (hB : B.IsAlt)
    (hnd : B.Nondegenerate) {r m : ℕ} (hrm : r ≤ m) (hdim : 2 * m ≤ Module.finrank F V)
    (u₀ : Fin (2 * r) → V) (hgram₀ : (Matrix.of fun a b ↦ B (u₀ a) (u₀ b)).det ≠ 0) :
    ∃ u : Fin (2 * m) → V, (∀ (a : ℕ) (ha : a < 2 * r), u ⟨a, by omega⟩ = u₀ ⟨a, ha⟩) ∧
      (Matrix.of fun a b ↦ B (u a) (u b)).det ≠ 0 := by
  have hli₀ : LinearIndependent F u₀ := B.linearIndependent_of_det_ne_zero hgram₀
  let S : Submodule F V := Submodule.span F (Set.range u₀)
  let bS : Module.Basis (Fin (2 * r)) F S := Module.Basis.span hli₀
  have hbS_coe : ∀ a : Fin (2 * r), (bS a : V) = u₀ a := fun a ↦ by
    change ((Module.Basis.span hli₀ a : S) : V) = u₀ a; rw [Module.Basis.span_apply]
  have hS_nd : (B.restrict S).Nondegenerate := by
    rw [LinearMap.BilinForm.nondegenerate_iff_det_ne_zero bS]
    rwa [show LinearMap.BilinForm.toMatrix bS (B.restrict S) =
      Matrix.of fun a b ↦ B (u₀ a) (u₀ b) by ext a b; simp [hbS_coe]]
  have hS_compl : IsCompl S (B.orthogonal S) :=
    (LinearMap.BilinForm.isSymplecticSubmodule_iff_isCompl_orthogonal hB.isRefl).mp
      (LinearMap.BilinForm.isSymplecticSubmodule_of_nondegenerate_restrict hS_nd)
  let T : Submodule F V := B.orthogonal S
  have hT_nd : (B.restrict T).Nondegenerate :=
    LinearMap.BilinForm.nondegenerate_restrict_orthogonal_of_isCompl hB.isRefl hnd hS_compl
  have hT_alt : (B.restrict T).IsAlt := fun x ↦ hB x
  obtain ⟨t, bT, hbT⟩ := hT_alt.exists_basis_toMatrix_eq_J hT_nd
  have hS_dim : Module.finrank F S = 2 * r := by
    rw [Module.finrank_eq_card_basis bS, Fintype.card_fin]
  have hT_dim : Module.finrank F T = 2 * t := by
    rw [Module.finrank_eq_card_basis bT, Fintype.card_sum, Fintype.card_fin]; omega
  have hsum_dim : Module.finrank F S + Module.finrank F T = Module.finrank F V :=
    Submodule.finrank_add_eq_of_isCompl hS_compl
  let q : ℕ := m - r; have hqt : q ≤ t := by omega
  let w : Fin (2 * q) → T := fun a ↦
    if ha : (a : ℕ) < q then bT (Sum.inl ⟨a, by omega⟩) else bT (Sum.inr ⟨(a : ℕ) - q, by omega⟩)
  let eJ : Fin q ⊕ Fin q ≃ Fin (2 * q) :=
    finSumFinEquiv.trans (finCongr (by omega : q + q = 2 * q))
  have hw_gram : (Matrix.of fun a b ↦ B (w a) (w b)) =
      Matrix.reindex eJ eJ (Matrix.J (Fin q) F) := by
    ext a b
    have htoMat : ∀ x y : Fin t ⊕ Fin t, B (bT x) (bT y) = Matrix.J (Fin t) F x y := fun x y ↦ by
      simpa [LinearMap.BilinForm.toMatrix_apply] using congrFun (congrFun hbT x) y
    obtain ⟨x, rfl⟩ := eJ.surjective a; obtain ⟨y, rfl⟩ := eJ.surjective b
    simp only [of_apply, reindex_apply, submatrix_apply, eJ.symm_apply_apply]
    rcases x with i | i <;> rcases y with j | j <;>
      simp [w, eJ, i.isLt, j.isLt, htoMat, Matrix.J, Matrix.fromBlocks, Matrix.one_apply,
        Fin.ext_iff]
  have hw_det : (Matrix.of fun a b ↦ B (w a) (w b)).det ≠ 0 := by
    rw [hw_gram, det_reindex_self]; exact (Matrix.isUnit_det_J (Fin q) F).ne_zero
  let eSum : Fin (2 * r) ⊕ Fin (2 * q) ≃ Fin (2 * m) :=
    finSumFinEquiv.trans (finCongr (by omega : 2 * r + 2 * q = 2 * m))
  let u : Fin (2 * m) → V := fun i ↦
    if hi : (i : ℕ) < 2 * r then u₀ ⟨i, hi⟩ else (w ⟨(i : ℕ) - 2 * r, by omega⟩ : V)
  refine ⟨u, fun a ha ↦ by simp [u, ha], ?_⟩
  have hu_gram : (Matrix.of fun a b ↦ B (u a) (u b)) = Matrix.reindex eSum eSum
      (Matrix.fromBlocks (Matrix.of fun a b ↦ B (u₀ a) (u₀ b)) 0 0
        (Matrix.of fun a b ↦ B (w a) (w b))) := by
    ext a b; obtain ⟨x, rfl⟩ := eSum.surjective a; obtain ⟨y, rfl⟩ := eSum.surjective b
    simp only [of_apply, reindex_apply, submatrix_apply, eSum.symm_apply_apply]
    rcases x with i | i <;> rcases y with j | j
    · simp [u, eSum, i.isLt, j.isLt]
    · simp only [u, eSum, Equiv.trans_apply, finCongr_apply, finSumFinEquiv_apply_left,
        finSumFinEquiv_apply_right, Fin.val_cast, Fin.val_castAdd, Fin.val_natAdd, i.isLt,
        show ¬ (2 * r + (j : ℕ) < 2 * r) by omega, ↓reduceDIte, fromBlocks_apply₁₂]
      exact LinearMap.BilinForm.mem_orthogonal_iff.mp (w _).2 _ (Submodule.subset_span ⟨_, rfl⟩)
    · simp only [u, eSum, Equiv.trans_apply, finCongr_apply, finSumFinEquiv_apply_left,
        finSumFinEquiv_apply_right, Fin.val_cast, Fin.val_castAdd, Fin.val_natAdd,
        show ¬ (2 * r + (i : ℕ) < 2 * r) by omega, j.isLt, ↓reduceDIte, fromBlocks_apply₂₁]
      exact hB.isRefl.eq_zero
        (LinearMap.BilinForm.mem_orthogonal_iff.mp (w _).2 _ (Submodule.subset_span ⟨_, rfl⟩))
    · simp only [u, eSum, Equiv.trans_apply, finCongr_apply, finSumFinEquiv_apply_right,
        Fin.val_cast, Fin.val_natAdd, show ¬ (2 * r + (i : ℕ) < 2 * r) by omega,
        show ¬ (2 * r + (j : ℕ) < 2 * r) by omega, ↓reduceDIte, fromBlocks_apply₂₂, of_apply]
      rw [show (⟨2 * r + (i : ℕ) - 2 * r, by omega⟩ : Fin (2 * q)) = i from
          Fin.ext (Nat.add_sub_cancel_left _ _),
        show (⟨2 * r + (j : ℕ) - 2 * r, by omega⟩ : Fin (2 * q)) = j from
          Fin.ext (Nat.add_sub_cancel_left _ _)]
  rw [hu_gram, det_reindex_self, det_fromBlocks_zero₂₁]; exact mul_ne_zero hgram₀ hw_det

private lemma det_gram_fin_two_ne_zero {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    {B : LinearMap.BilinForm F V} (hB : B.IsAlt) {v w : V} (hvw : B v w ≠ 0) :
    (Matrix.of fun a b : Fin (2 * 1) ↦ B (![v, w] a) (![v, w] b)).det ≠ 0 := by
  rw [det_fin_two]
  have h00 : B (![v, w] 0) (![v, w] 0) = 0 := hB.self_eq_zero v
  have h11 : B (![v, w] 1) (![v, w] 1) = 0 := hB.self_eq_zero w
  have h01 : B (![v, w] 0) (![v, w] 1) = B v w := rfl
  have h10 : B (![v, w] 1) (![v, w] 0) = -B v w := (hB.neg_eq v w).symm
  simp only [of_apply, h00, h11, h01, h10, mul_zero, zero_sub, mul_neg, neg_neg]
  exact mul_ne_zero hvw hvw

private lemma exists_gram_det_ne_zero_with_one {F V : Type*} [Field F] [AddCommGroup V]
    [Module F V] [FiniteDimensional F V] {B : LinearMap.BilinForm F V} (hB : B.IsAlt)
    (hnd : B.Nondegenerate) {m : ℕ} (hm : 1 ≤ m) (hdim : 2 * m ≤ Module.finrank F V)
    {v : V} (hv : v ≠ 0) :
    ∃ u : Fin (2 * m) → V, u ⟨0, by omega⟩ = v ∧
      (Matrix.of fun a b ↦ B (u a) (u b)).det ≠ 0 := by
  have hex : ∃ w : V, B v w ≠ 0 := by by_contra hall; push Not at hall; exact hv (hnd.1 v hall)
  rcases hex with ⟨w, hw⟩
  obtain ⟨u, hu₀, hdet⟩ := exists_gram_det_ne_zero_extending hB hnd hm hdim ![v, w]
    (det_gram_fin_two_ne_zero hB hw)
  exact ⟨u, by simpa using hu₀ 0 (by omega), hdet⟩

private lemma exists_gram_det_ne_zero_with_two {F V : Type*} [Field F] [AddCommGroup V]
    [Module F V] [FiniteDimensional F V] {B : LinearMap.BilinForm F V} (hB : B.IsAlt)
    (hnd : B.Nondegenerate) {m : ℕ} (hm : 2 ≤ m) (hdim : 2 * m ≤ Module.finrank F V)
    {v₁ v₂ : V} (hli : LinearIndependent F ![v₁, v₂]) :
    ∃ u : Fin (2 * m) → V, u ⟨0, by omega⟩ = v₁ ∧ u ⟨1, by omega⟩ = v₂ ∧
      (Matrix.of fun a b ↦ B (u a) (u b)).det ≠ 0 := by
  by_cases hpair : B v₁ v₂ ≠ 0
  · obtain ⟨u, hu₀, hdet⟩ := exists_gram_det_ne_zero_extending hB hnd (by omega : 1 ≤ m) hdim
      ![v₁, v₂] (det_gram_fin_two_ne_zero hB hpair)
    exact ⟨u, by simpa using hu₀ 0 (by omega), by simpa using hu₀ 1 (by omega), hdet⟩
  · push Not at hpair
    let R : Submodule F V := Submodule.span F (Set.range ![v₁, v₂])
    let eR : Module.Basis (Fin 2) F R := Module.Basis.span hli
    have heR_coe : ∀ i : Fin 2, (eR i : V) = ![v₁, v₂] i := fun i ↦ by
      change ((Module.Basis.span hli i : R) : V) = ![v₁, v₂] i; rw [Module.Basis.span_apply]
    have he : ∀ i j : Fin 2, B (eR i) (eR j) = 0 := fun i j ↦ by
      rw [heR_coe, heR_coe]; fin_cases i <;> fin_cases j
      · exact hB.self_eq_zero v₁
      · exact hpair
      · change B v₂ v₁ = 0; rw [← hB.neg_eq v₁ v₂, hpair, neg_zero]
      · exact hB.self_eq_zero v₂
    let f : Fin 2 → V := fun i ↦ (B.toDual hnd).symm (Subspace.dualLift R (eR.coord i))
    have hfe : ∀ i j : Fin 2, B (f i) (eR j) = if i = j then 1 else 0 := fun i j ↦ by
      by_cases hij : i = j <;> simp [f, hij]
    obtain ⟨f', hf'e, hf'f'⟩ := hB.exists_dual_isotropic_family (fun i ↦ (eR i : V)) f he hfe
    let u₀ : Fin (2 * 2) → V := ![v₁, v₂, f' 0, f' 1]
    have hgram₀_eq : (Matrix.of fun a b ↦ B (u₀ a) (u₀ b)) =
        Matrix.reindex (finSumFinEquiv : Fin 2 ⊕ Fin 2 ≃ Fin (2 * 2)) finSumFinEquiv
          (Matrix.J (Fin 2) F) := by
      ext a b; obtain ⟨x, rfl⟩ := (finSumFinEquiv : Fin 2 ⊕ Fin 2 ≃ Fin (2 * 2)).surjective a
      obtain ⟨y, rfl⟩ := (finSumFinEquiv : Fin 2 ⊕ Fin 2 ≃ Fin (2 * 2)).surjective b
      simp only [of_apply, reindex_apply, submatrix_apply, Equiv.symm_apply_apply]
      rcases x with i | i <;> rcases y with j | j
      · have hi : u₀ (finSumFinEquiv (Sum.inl i)) = (eR i : V) := by
          rw [heR_coe]; fin_cases i <;> rfl
        have hj : u₀ (finSumFinEquiv (Sum.inl j)) = (eR j : V) := by
          rw [heR_coe]; fin_cases j <;> rfl
        rw [hi, hj, he i j]; simp [Matrix.J, Matrix.fromBlocks]
      · have hi : u₀ (finSumFinEquiv (Sum.inl i)) = (eR i : V) := by
          rw [heR_coe]; fin_cases i <;> rfl
        have hj : u₀ (finSumFinEquiv (Sum.inr j)) = f' j := by fin_cases j <;> rfl
        rw [hi, hj, ← hB.neg_eq (f' j) (eR i), hf'e j i]
        simp [Matrix.J, Matrix.fromBlocks, Matrix.one_apply, eq_comm]
      · have hi : u₀ (finSumFinEquiv (Sum.inr i)) = f' i := by fin_cases i <;> rfl
        have hj : u₀ (finSumFinEquiv (Sum.inl j)) = (eR j : V) := by
          rw [heR_coe]; fin_cases j <;> rfl
        rw [hi, hj, hf'e i j]; simp [Matrix.J, Matrix.fromBlocks, Matrix.one_apply]
      · have hi : u₀ (finSumFinEquiv (Sum.inr i)) = f' i := by fin_cases i <;> rfl
        have hj : u₀ (finSumFinEquiv (Sum.inr j)) = f' j := by fin_cases j <;> rfl
        rw [hi, hj, hf'f' i j]; simp [Matrix.J, Matrix.fromBlocks]
    have hgram₀ : (Matrix.of fun a b ↦ B (u₀ a) (u₀ b)).det ≠ 0 := by
      rw [hgram₀_eq, det_reindex_self]; exact (Matrix.isUnit_det_J (Fin 2) F).ne_zero
    obtain ⟨u, hu₀, hdet⟩ := exists_gram_det_ne_zero_extending hB hnd hm hdim u₀ hgram₀
    exact ⟨u, by simpa [u₀] using hu₀ 0 (by omega), by simpa [u₀] using hu₀ 1 (by omega), hdet⟩

private lemma cullisDet_ne_zero_of_gram_det_ne_zero {n m : ℕ} {F : Type*} [Field F]
    {u : Fin (2 * m) → Fin n → F}
    (hdet : (Matrix.of fun a b ↦ cullisBilinForm n F (u a) (u b)).det ≠ 0) :
    cullisDet (Matrix.of fun i j ↦ u j i) ≠ 0 := by
  let A : Matrix (Fin n) (Fin (2 * m)) F := Matrix.of fun i j ↦ u j i
  have hgram : Aᵀ * cullisTwoMatrix n F * A =
      Matrix.of fun a b ↦ cullisBilinForm n F (u a) (u b) := by
    ext a b; rw [of_apply, cullisBilinForm_def, Matrix.toBilin'_apply']
    simp only [Matrix.mul_apply, transpose_apply, A, of_apply, dotProduct, mulVec, Finset.sum_mul,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have hpf_ne : ((isAlternating_cullisTwoMatrix n F).congr A).pfaffian ≠ 0 := fun h0 ↦ by
    have hsq := ((isAlternating_cullisTwoMatrix n F).congr A).pfaffian_sq_eq_det
    rw [h0, zero_pow (by decide : 2 ≠ 0), hgram] at hsq; exact hdet hsq.symm
  rw [cullisDet_two_mul_eq_pfaffian A]
  exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) hpf_ne

private lemma cullisDet_odd_ne_zero_of_ker_gram_det_ne_zero {n m : ℕ} {F : Type*} [Field F]
    {v₀ : Fin n → F} (hv₀ : cullisOneForm n F v₀ ≠ 0)
    {w : Fin (2 * m) → LinearMap.ker (cullisOneForm n F)}
    (hdet : (Matrix.of fun a b ↦
      ((cullisBilinForm n F).restrict (LinearMap.ker (cullisOneForm n F))) (w a) (w b)).det ≠ 0) :
    cullisDet (Matrix.of fun (i : Fin n) (j : Fin (2 * m + 1)) ↦
      Fin.cases (motive := fun _ ↦ Fin n → F) v₀ (fun a ↦ (w a : Fin n → F)) j i) ≠ 0 := by
  let v : Fin (2 * m + 1) → Fin n → F :=
    Fin.cases (motive := fun _ ↦ Fin n → F) v₀ (fun a ↦ (w a : Fin n → F))
  change cullisDet (Matrix.of fun (i : Fin n) (j : Fin (2 * m + 1)) ↦ v j i) ≠ 0
  rw [← cullisDetAlt_apply, cullisDetAlt_two_mul_add_one_apply]
  have hsum : ∑ r : Fin (2 * m + 1), (-1 : F) ^ (r : ℕ) * cullisOneForm n F (v r) *
      AlternatingMap.dividedPow (cullisTwoForm n F) m (fun j ↦ v (r.succAbove j)) =
      cullisOneForm n F v₀ *
        AlternatingMap.dividedPow (cullisTwoForm n F) m (fun j ↦ (w j : Fin n → F)) := by
    rw [Finset.sum_eq_single 0 (fun r _ hr ↦ ?_) (fun h ↦ (h (Finset.mem_univ 0)).elim)]
    · simp only [Fin.val_zero, pow_zero, one_mul, Fin.succAbove_zero]; rfl
    · obtain ⟨a, rfl⟩ := Fin.exists_succ_eq.mpr hr
      have hker : cullisOneForm n F (v a.succ) = 0 := LinearMap.mem_ker.mp (w a).2
      rw [hker, mul_zero, zero_mul]
  have hdiv_ne : AlternatingMap.dividedPow (cullisTwoForm n F) m
      (fun j ↦ (w j : Fin n → F)) ≠ 0 := by
    have hne := cullisDet_ne_zero_of_gram_det_ne_zero (u := fun j ↦ (w j : Fin n → F)) hdet
    rw [cullisDet_eq_cullisDetAlt, cullisDetAlt_two_mul_apply] at hne
    exact right_ne_zero_of_mul hne
  rw [hsum]
  exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) (mul_ne_zero hv₀ hdiv_ne)

private lemma cullisDet_submatrix_perm_ne_zero {n k : ℕ} {F : Type*} [Field F]
    {A : Matrix (Fin n) (Fin k) F} (hA : cullisDet A ≠ 0) (π : Equiv.Perm (Fin k)) :
    cullisDet (A.submatrix id π) ≠ 0 := by
  rw [cullisDet_submatrix_col_perm]
  rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h | h <;> simp [h, hA]

private lemma exists_perm_map_two {k : ℕ} {a b c d : Fin k} (hab : a ≠ b) (hcd : c ≠ d) :
    ∃ π : Equiv.Perm (Fin k), π a = c ∧ π b = d := by
  let σ₁ : Equiv.Perm (Fin k) := Equiv.swap a c; let b' : Fin k := σ₁ b
  have hb' : b' ≠ c := fun h ↦ hab (σ₁.injective (h.trans (Equiv.swap_apply_left a c).symm)).symm
  refine ⟨σ₁.trans (Equiv.swap b' d), ?_, by simp [b']⟩
  simp [σ₁, Equiv.swap_apply_of_ne_of_ne hb'.symm hcd]

/-- **Single-column symplectic frame completion.** Over any field `F`, when `Even (n + k)` and
`2 ≤ k ≤ n`, every nonzero vector `v : Fin n → F` can be placed in any prescribed column `j₀` of an
`n × k` matrix `A` with `Matrix.cullisDet A ≠ 0`. -/
theorem exists_cullisDet_ne_zero_with_col {n k : ℕ} {F : Type*} [Field F]
    (heven : Even (n + k)) (hk : 2 ≤ k) (hkn : k ≤ n) (j₀ : Fin k) {v : Fin n → F} (hv : v ≠ 0) :
    ∃ A : Matrix (Fin n) (Fin k) F, A.col j₀ = v ∧ cullisDet A ≠ 0 := by
  suffices h0 : ∃ A : Matrix (Fin n) (Fin k) F, A.col ⟨0, by omega⟩ = v ∧ cullisDet A ≠ 0 by
    rcases h0 with ⟨A, hcol, hdet⟩
    exact ⟨A.submatrix id (Equiv.swap ⟨0, by omega⟩ j₀),
      by ext i; simp [col_apply, ← hcol], cullisDet_submatrix_perm_ne_zero hdet _⟩
  rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have hn_even : Even n := by rcases heven with ⟨t, ht⟩; exact ⟨t - m, by omega⟩
    have hm : 1 ≤ m := by omega
    have hdim : 2 * m ≤ Module.finrank F (Fin n → F) := by rw [Module.finrank_fin_fun]; omega
    obtain ⟨u, hu0, hdet⟩ := exists_gram_det_ne_zero_with_one
      (isAlt_cullisBilinForm n F) (nondegenerate_cullisBilinForm_of_even hn_even) hm hdim hv
    let u' : Fin (m + m) → Fin n → F := u ∘ finCongr (by omega : m + m = 2 * m)
    refine ⟨Matrix.of fun i j ↦ u' j i, by ext i; simpa [u', col_apply] using congrFun hu0 i, ?_⟩
    have hcast : ∀ (a b : ℕ) (hab : a = b) (M : Matrix (Fin n) (Fin a) F),
        cullisDet (M.submatrix id (finCongr hab.symm)) = cullisDet M := by
      intro a b hab M; subst hab; rfl
    change cullisDet ((Matrix.of fun i j ↦ u j i).submatrix id
      (finCongr (by omega : m + m = 2 * m))) ≠ 0
    rw [hcast (2 * m) (m + m) (by omega)]; exact cullisDet_ne_zero_of_gram_det_ne_zero hdet
  · have hn_odd : Odd n := by rcases heven with ⟨t, ht⟩; exact ⟨t - m - 1, by omega⟩
    have hm : 1 ≤ m := by omega
    let K := LinearMap.ker (cullisOneForm n F)
    have hK_alt : ((cullisBilinForm n F).restrict K).IsAlt := fun x ↦ isAlt_cullisBilinForm n F x
    have hK_nd : ((cullisBilinForm n F).restrict K).Nondegenerate :=
      nondegenerate_cullisBilinForm_restrict_ker_of_odd hn_odd
    have hK_dim : 2 * m ≤ Module.finrank F K := by rw [finrank_ker_cullisOneForm hn_odd]; omega
    by_cases hα : cullisOneForm n F v ≠ 0
    · obtain ⟨w, _, hdet⟩ := exists_gram_det_ne_zero_extending hK_alt hK_nd
        (Nat.zero_le m) hK_dim Fin.elim0 (by simp)
      exact ⟨Matrix.of fun i j ↦
          Fin.cases (motive := fun _ ↦ Fin n → F) v (fun a ↦ (w a : Fin n → F)) j i,
        by ext i; rfl, cullisDet_odd_ne_zero_of_ker_gram_det_ne_zero hα hdet⟩
    · push Not at hα
      let vK : K := ⟨v, LinearMap.mem_ker.mpr hα⟩
      obtain ⟨w, hw0, hdet⟩ := exists_gram_det_ne_zero_with_one hK_alt hK_nd hm hK_dim
        (fun h : vK = 0 ↦ hv (congrArg Subtype.val h))
      let A₀ : Matrix (Fin n) (Fin (2 * m + 1)) F := Matrix.of fun i j ↦
        Fin.cases (motive := fun _ ↦ Fin n → F) (cullisKernelVec n F)
          (fun a ↦ (w a : Fin n → F)) j i
      have hA₀ : cullisDet A₀ ≠ 0 := cullisDet_odd_ne_zero_of_ker_gram_det_ne_zero
        (by rw [cullisOneForm_cullisKernelVec_of_odd hn_odd]; exact one_ne_zero) hdet
      let j₁ : Fin (2 * m + 1) := ⟨1, by omega⟩
      refine ⟨A₀.submatrix id (Equiv.swap ⟨0, by omega⟩ j₁), ?_,
        cullisDet_submatrix_perm_ne_zero hA₀ _⟩
      ext i
      have hcol1 : A₀.col j₁ = v := by
        ext r; change (w ⟨0, by omega⟩ : Fin n → F) r = v r; rw [hw0]
      simpa [col_apply] using congrFun hcol1 i

/-- **Triviality of the additive translation radical in even parity.** Over any field `F`
(including `ZMod 2`), when `Even (n + k)` and `2 ≤ k ≤ n`, the only matrix `W` satisfying
`cullisDet (A + W) = cullisDet A` for all `A` is `W = 0`. -/
theorem eq_zero_of_forall_cullisDet_add_eq_of_even {n k : ℕ} {F : Type*} [Field F]
    (heven : Even (n + k)) (hk : 2 ≤ k) (hkn : k ≤ n) {W : Matrix (Fin n) (Fin k) F}
    (hW : ∀ A : Matrix (Fin n) (Fin k) F, cullisDet (A + W) = cullisDet A) : W = 0 := by
  classical
  by_contra hne
  have hex : ∃ j₀ : Fin k, W.col j₀ ≠ 0 := by
    by_contra hall; push Not at hall; exact hne (Matrix.ext fun i j ↦ congrFun (hall j) i)
  rcases hex with ⟨j₀, hj₀⟩
  obtain ⟨A, hAcol, hAdet⟩ := exists_cullisDet_ne_zero_with_col heven hk hkn j₀ hj₀
  have hvanish : ∀ (m : ℕ) (t : Finset (Fin k)),
      t.card = m → j₀ ∉ t → cullisDet (mixCols W A t) = 0 := by
    intro m; induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro t hcard ht; let Mt : Matrix (Fin n) (Fin k) F := mixCols 0 A t
      have hsum0 : cullisDet (W + Mt) = 0 := by
        rw [add_comm, hW Mt, cullisDet_eq_zero_of_col_eq_zero Mt j₀ (by ext i; simp [Mt, ht])]
      have hexp : cullisDet (W + Mt) = ∑ s ∈ t.powerset, cullisDet (mixCols W A s) := by
        have heval := eval_cullisDet_add_X_smul W Mt 1
        rw [one_smul, cullisDet_add_X_smul_eq_sum] at heval; rw [← heval]
        change Polynomial.evalRingHom (1 : F) _ = _; rw [map_sum]
        simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_pow,
          Polynomial.eval_X, one_pow, one_mul, Polynomial.eval_C]
        have hpow : (∑ d ∈ Finset.range (k + 1), ∑ s ∈ Finset.powersetCard d Finset.univ,
              cullisDet (mixCols W Mt s)) =
            ∑ s ∈ (Finset.univ : Finset (Fin k)).powerset, cullisDet (mixCols W Mt s) := by
          rw [Finset.sum_powerset (f := fun s : Finset (Fin k) ↦ cullisDet (mixCols W Mt s))
            Finset.univ, Finset.card_univ, Fintype.card_fin]
        rw [hpow, ← Finset.sum_subset (Finset.powerset_mono.mpr (Finset.subset_univ t))]
        · refine Finset.sum_congr rfl fun s hs ↦ congrArg cullisDet <| Matrix.ext fun i j ↦ ?_
          by_cases hjs : j ∈ s
          · simp [Mt, hjs, Finset.mem_powerset.mp hs hjs]
          · simp [hjs]
        · intro s _ hsnot
          rcases Finset.not_subset.mp (mt Finset.mem_powerset.mpr hsnot) with ⟨j, hjs, hjt⟩
          exact cullisDet_eq_zero_of_col_eq_zero _ j (by ext i; simp [Mt, hjs, hjt])
      rw [hexp, ← Finset.insert_erase (Finset.mem_powerset_self t),
        Finset.sum_insert (Finset.notMem_erase t _)] at hsum0
      have hrest : ∑ s ∈ t.powerset.erase t, cullisDet (mixCols W A s) = 0 :=
        Finset.sum_eq_zero fun s hs ↦ by
          have hssub : s ⊂ t := Finset.ssubset_iff_subset_ne.mpr
            ⟨Finset.mem_powerset.mp (Finset.mem_of_mem_erase hs), Finset.ne_of_mem_erase hs⟩
          exact ih s.card (hcard ▸ Finset.card_lt_card hssub) s rfl (fun h ↦ ht (hssub.1 h))
      simpa [hrest] using hsum0
  have hmixA : mixCols W A (Finset.univ.erase j₀) = A := Matrix.ext fun i j ↦ by
    by_cases hj : j = j₀
    · subst hj; simp only [mixCols_apply, Finset.mem_erase, ne_eq, not_true_eq_false, false_and,
        ↓reduceIte]
      exact (congrFun hAcol i).symm
    · simp [hj]
  have h0 := hvanish _ (Finset.univ.erase j₀) rfl (Finset.notMem_erase j₀ _)
  rw [hmixA] at h0; exact hAdet h0

private lemma exists_cullisDet_odd_ne_zero_with_two_of_oneForm_ne_zero {n m : ℕ} {F : Type*}
    [Field F] (hn_odd : Odd n) (hm : 1 ≤ m) (hkn : 2 * m + 1 ≤ n)
    {j₁ j₂ : Fin (2 * m + 1)} (hj : j₁ ≠ j₂) {v₁ v₂ : Fin n → F}
    (hli : LinearIndependent F ![v₁, v₂]) (hα : cullisOneForm n F v₁ ≠ 0) :
    ∃ A : Matrix (Fin n) (Fin (2 * m + 1)) F,
      A.col j₁ = v₁ ∧ A.col j₂ = v₂ ∧ cullisDet A ≠ 0 := by
  let K := LinearMap.ker (cullisOneForm n F)
  have hK_alt : ((cullisBilinForm n F).restrict K).IsAlt := fun x ↦ isAlt_cullisBilinForm n F x
  have hK_nd : ((cullisBilinForm n F).restrict K).Nondegenerate :=
    nondegenerate_cullisBilinForm_restrict_ker_of_odd hn_odd
  have hK_dim : 2 * m ≤ Module.finrank F K := by rw [finrank_ker_cullisOneForm hn_odd]; omega
  let c : F := cullisOneForm n F v₂ * (cullisOneForm n F v₁)⁻¹
  let u₂ : Fin n → F := v₂ - c • v₁
  have hu₂_ker : cullisOneForm n F u₂ = 0 := by
    rw [map_sub, map_smul, smul_eq_mul, mul_assoc, inv_mul_cancel₀ hα, mul_one, sub_self]
  have hu₂_ne : u₂ ≠ 0 := fun h0 ↦ by
    have hrel : (-c) • (![v₁, v₂] 0) + (1 : F) • (![v₁, v₂] 1) = 0 := by
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, one_smul, neg_smul]
      rw [← sub_eq_neg_add]; exact h0
    exact one_ne_zero (Fintype.linearIndependent_iff.mp hli ![-c, 1]
      (by simpa [Fin.sum_univ_two] using hrel) 1)
  let u₂K : K := ⟨u₂, LinearMap.mem_ker.mpr hu₂_ker⟩
  obtain ⟨w, hw0, hdet⟩ := exists_gram_det_ne_zero_with_one hK_alt hK_nd hm hK_dim
    (fun h : u₂K = 0 ↦ hu₂_ne (congrArg Subtype.val h))
  let A₀ : Matrix (Fin n) (Fin (2 * m + 1)) F := Matrix.of fun i j ↦
    Fin.cases (motive := fun _ ↦ Fin n → F) v₁ (fun a ↦ (w a : Fin n → F)) j i
  have hA₀ : cullisDet A₀ ≠ 0 := cullisDet_odd_ne_zero_of_ker_gram_det_ne_zero hα hdet
  have h01 : (⟨0, by omega⟩ : Fin (2 * m + 1)) ≠ ⟨1, by omega⟩ := fun h ↦ by
    simpa using congrArg Fin.val h
  obtain ⟨π, hπ1, hπ2⟩ := exists_perm_map_two hj h01
  let A₁ : Matrix (Fin n) (Fin (2 * m + 1)) F := A₀.submatrix id π
  have hA₁_col1 : A₁.col j₁ = v₁ := by ext i; simp [A₁, A₀, col_apply, hπ1]
  have hA₁_col2 : A₁.col j₂ = u₂ := by
    ext i; simp only [A₁, submatrix_apply, id_eq, col_apply, hπ2, A₀, of_apply]
    change (w ⟨0, by omega⟩ : Fin n → F) i = u₂ i; rw [hw0]
  refine ⟨A₁.updateCol j₂ (A₁.col j₂ + c • A₁.col j₁), ?_, ?_, ?_⟩
  · ext i; change (A₁.updateCol j₂ _) i j₁ = v₁ i; rw [updateCol_ne hj]; exact congrFun hA₁_col1 i
  · ext i; change (A₁.updateCol j₂ _) i j₂ = v₂ i
    rw [updateCol_self, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hA₁_col1, hA₁_col2]; simp [u₂]
  · rw [cullisDet_updateCol_add_smul_col A₁ hj.symm c]; exact cullisDet_submatrix_perm_ne_zero hA₀ π

/-- **Two-column symplectic frame completion for `k ≥ 4`.** Over any field `F` (including
characteristic `2`), when `Even (n + k)` and `4 ≤ k ≤ n`, any linearly independent pair of vectors
`v₁, v₂ : Fin n → F` can be placed in any two distinct columns `j₁ ≠ j₂` of an `n × k` matrix `A`
with `Matrix.cullisDet A ≠ 0`. -/
theorem exists_cullisDet_ne_zero_with_two_cols {n k : ℕ} {F : Type*} [Field F]
    (heven : Even (n + k)) (hk : 4 ≤ k) (hkn : k ≤ n) {j₁ j₂ : Fin k} (hj : j₁ ≠ j₂)
    {v₁ v₂ : Fin n → F} (hli : LinearIndependent F ![v₁, v₂]) :
    ∃ A : Matrix (Fin n) (Fin k) F, A.col j₁ = v₁ ∧ A.col j₂ = v₂ ∧ cullisDet A ≠ 0 := by
  rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have hn_even : Even n := by rcases heven with ⟨t, ht⟩; exact ⟨t - m, by omega⟩
    have hm : 2 ≤ m := by omega
    have hdim : 2 * m ≤ Module.finrank F (Fin n → F) := by rw [Module.finrank_fin_fun]; omega
    obtain ⟨u, hu0, hu1, hdet⟩ := exists_gram_det_ne_zero_with_two
      (isAlt_cullisBilinForm n F) (nondegenerate_cullisBilinForm_of_even hn_even) hm hdim hli
    let e : Fin (m + m) ≃ Fin (2 * m) := finCongr (by omega : m + m = 2 * m)
    let A₀ : Matrix (Fin n) (Fin (m + m)) F := Matrix.of fun i j ↦ u (e j) i
    have hA₀_det : cullisDet A₀ ≠ 0 := by
      have hcast : ∀ (a b : ℕ) (hab : a = b) (M : Matrix (Fin n) (Fin a) F),
          cullisDet (M.submatrix id (finCongr hab.symm)) = cullisDet M := by
        intro a b hab M; subst hab; rfl
      change cullisDet ((Matrix.of fun i j ↦ u j i).submatrix id
        (finCongr (by omega : m + m = 2 * m))) ≠ 0
      rw [hcast (2 * m) (m + m) (by omega)]; exact cullisDet_ne_zero_of_gram_det_ne_zero hdet
    have h01 : (⟨0, by omega⟩ : Fin (m + m)) ≠ ⟨1, by omega⟩ := fun h ↦ by
      simpa using congrArg Fin.val h
    obtain ⟨π, hπ1, hπ2⟩ := exists_perm_map_two hj h01
    refine ⟨A₀.submatrix id π, ?_, ?_, cullisDet_submatrix_perm_ne_zero hA₀_det π⟩
    · ext i; simpa [A₀, e, col_apply, hπ1] using congrFun hu0 i
    · ext i; simpa [A₀, e, col_apply, hπ2] using congrFun hu1 i
  · have hn_odd : Odd n := by rcases heven with ⟨t, ht⟩; exact ⟨t - m - 1, by omega⟩
    have hm : 2 ≤ m := by omega
    by_cases hα1 : cullisOneForm n F v₁ ≠ 0
    · exact exists_cullisDet_odd_ne_zero_with_two_of_oneForm_ne_zero
        hn_odd (by omega) hkn hj hli hα1
    · by_cases hα2 : cullisOneForm n F v₂ ≠ 0
      · have hli_swap : LinearIndependent F ![v₂, v₁] := by
          have hs : ![v₂, v₁] = ![v₁, v₂] ∘ Equiv.swap (0 : Fin 2) 1 := by
            ext i; fin_cases i <;> rfl
          rw [hs]; exact hli.comp _ (Equiv.swap (0 : Fin 2) 1).injective
        obtain ⟨A, hc2, hc1, hdet⟩ :=
          exists_cullisDet_odd_ne_zero_with_two_of_oneForm_ne_zero hn_odd (by omega) hkn hj.symm
            hli_swap hα2
        exact ⟨A, hc1, hc2, hdet⟩
      · push Not at hα1 hα2
        let K := LinearMap.ker (cullisOneForm n F)
        have hK_alt : ((cullisBilinForm n F).restrict K).IsAlt :=
          fun x ↦ isAlt_cullisBilinForm n F x
        have hK_nd : ((cullisBilinForm n F).restrict K).Nondegenerate :=
          nondegenerate_cullisBilinForm_restrict_ker_of_odd hn_odd
        have hK_dim : 2 * m ≤ Module.finrank F K := by rw [finrank_ker_cullisOneForm hn_odd]; omega
        let v₁K : K := ⟨v₁, LinearMap.mem_ker.mpr hα1⟩
        let v₂K : K := ⟨v₂, LinearMap.mem_ker.mpr hα2⟩
        have hliK : LinearIndependent F ![v₁K, v₂K] :=
          LinearIndependent.of_comp K.subtype (by convert hli using 1; ext i; fin_cases i <;> rfl)
        obtain ⟨w, hw0, hw1, hdet⟩ := exists_gram_det_ne_zero_with_two hK_alt hK_nd hm hK_dim hliK
        let A₀ : Matrix (Fin n) (Fin (2 * m + 1)) F := Matrix.of fun i j ↦
          Fin.cases (motive := fun _ ↦ Fin n → F) (cullisKernelVec n F)
            (fun a ↦ (w a : Fin n → F)) j i
        have hA₀_det : cullisDet A₀ ≠ 0 := cullisDet_odd_ne_zero_of_ker_gram_det_ne_zero
          (by rw [cullisOneForm_cullisKernelVec_of_odd hn_odd]; exact one_ne_zero) hdet
        have h12 : (⟨1, by omega⟩ : Fin (2 * m + 1)) ≠ ⟨2, by omega⟩ := fun h ↦ by
          simpa using congrArg Fin.val h
        obtain ⟨π, hπ1, hπ2⟩ := exists_perm_map_two hj h12
        refine ⟨A₀.submatrix id π, ?_, ?_, cullisDet_submatrix_perm_ne_zero hA₀_det π⟩
        · ext i; simp only [submatrix_apply, id_eq, col_apply, hπ1, A₀, of_apply]
          change (w ⟨0, by omega⟩ : Fin n → F) i = v₁ i; rw [hw0]
        · ext i; simp only [submatrix_apply, id_eq, col_apply, hπ2, A₀, of_apply]
          change (w ⟨1, by omega⟩ : Fin n → F) i = v₂ i; rw [hw1]

private lemma cullisDetAlt_three_apply {n : ℕ} {R : Type*} [CommRing R] (v : Fin 3 → Fin n → R) :
    cullisDetAlt n 3 R v =
      -(cullisOneForm n R (v 0) * cullisBilinForm n R (v 1) (v 2) -
        cullisOneForm n R (v 1) * cullisBilinForm n R (v 0) (v 2) +
        cullisOneForm n R (v 2) * cullisBilinForm n R (v 0) (v 1)) := by
  rw [cullisDetAlt_two_mul_add_one_apply n 1 R v, Fin.sum_univ_three]
  simp only [AlternatingMap.dividedPow_one, Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero,
    pow_one, one_mul, Fin.succAbove]
  have h1 : (-1 : R) ^ (1 * (2 * 1 + 1)) = -1 := by norm_num
  have h2 : (-1 : R) ^ 2 = 1 := by norm_num
  have hs0 : (fun j : Fin 2 ↦ v (if j.castSucc < 0 then j.castSucc else j.succ)) =
      ![v 1, v 2] := by ext j; fin_cases j <;> rfl
  have hs1 : (fun j : Fin 2 ↦ v (if j.castSucc < 1 then j.castSucc else j.succ)) =
      ![v 0, v 2] := by ext j; fin_cases j <;> rfl
  have hs2 : (fun j : Fin 2 ↦ v (if j.castSucc < 2 then j.castSucc else j.succ)) =
      ![v 0, v 1] := by ext j; fin_cases j <;> rfl
  rw [h1, h2, hs0, hs1, hs2, cullisTwoForm_apply, cullisTwoForm_apply, cullisTwoForm_apply]
  change -1 * (cullisOneForm n R (v 0) * cullisBilinForm n R (v 1) (v 2) +
    -1 * cullisOneForm n R (v 1) * cullisBilinForm n R (v 0) (v 2) +
    1 * cullisOneForm n R (v 2) * cullisBilinForm n R (v 0) (v 1)) = _
  ring

private lemma cullisDet_three_eq_zero_of_two_cols_iso {n : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin n) (Fin 3) R) {j₁ j₂ : Fin 3} (hj : j₁ ≠ j₂)
    (h1 : cullisOneForm n R (A.col j₁) = 0) (h2 : cullisOneForm n R (A.col j₂) = 0)
    (h12 : cullisBilinForm n R (A.col j₁) (A.col j₂) = 0) : cullisDet A = 0 := by
  obtain ⟨π, hπ0, hπ1⟩ := exists_perm_map_two (by decide : (0 : Fin 3) ≠ 1) hj
  have hperm := cullisDet_submatrix_col_perm A π
  have hsub0 : cullisDet (A.submatrix id π) = 0 := by
    rw [cullisDet_eq_cullisDetAlt, cullisDetAlt_three_apply]
    have hc0 : (A.submatrix id π).col 0 = A.col j₁ := by ext i; simp [col_apply, hπ0]
    have hc1 : (A.submatrix id π).col 1 = A.col j₂ := by ext i; simp [col_apply, hπ1]
    rw [hc0, hc1, h1, h2, h12]; ring
  rw [hsub0] at hperm
  rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h | h <;> simpa [h] using hperm.symm

/-- **Two-column completion characterization for `k = 3`.** Over any field `F` (including
characteristic `2`), when `n ≥ 3` is odd, a linearly independent pair `v₁, v₂ : Fin n → F` can be
completed at prescribed columns `j₁ ≠ j₂` to an `n × 3` matrix with nonzero `Matrix.cullisDet` if
and only if `v₁, v₂` do not simultaneously lie in `ker (cullisOneForm n F)` with
`cullisBilinForm n F v₁ v₂ = 0`. -/
theorem exists_cullisDet_three_ne_zero_with_two_cols_iff {n : ℕ} {F : Type*} [Field F]
    (hodd : Odd n) (hn : 3 ≤ n) {j₁ j₂ : Fin 3} (hj : j₁ ≠ j₂)
    {v₁ v₂ : Fin n → F} (hli : LinearIndependent F ![v₁, v₂]) :
    (∃ A : Matrix (Fin n) (Fin 3) F, A.col j₁ = v₁ ∧ A.col j₂ = v₂ ∧ cullisDet A ≠ 0) ↔
      ¬ (cullisOneForm n F v₁ = 0 ∧ cullisOneForm n F v₂ = 0 ∧ cullisBilinForm n F v₁ v₂ = 0) := by
  constructor
  · rintro ⟨A, h1, h2, hdet⟩ ⟨hα1, hα2, hB12⟩
    exact hdet (cullisDet_three_eq_zero_of_two_cols_iso A hj (h1.symm ▸ hα1) (h2.symm ▸ hα2)
      (by rwa [h1, h2]))
  · intro hnot
    by_cases hα1 : cullisOneForm n F v₁ ≠ 0
    · exact exists_cullisDet_odd_ne_zero_with_two_of_oneForm_ne_zero hodd (le_refl 1) hn hj hli hα1
    · by_cases hα2 : cullisOneForm n F v₂ ≠ 0
      · have hli_swap : LinearIndependent F ![v₂, v₁] := by
          have hs : ![v₂, v₁] = ![v₁, v₂] ∘ Equiv.swap (0 : Fin 2) 1 := by
            ext i; fin_cases i <;> rfl
          rw [hs]; exact hli.comp _ (Equiv.swap (0 : Fin 2) 1).injective
        obtain ⟨A, hc2, hc1, hdet⟩ := exists_cullisDet_odd_ne_zero_with_two_of_oneForm_ne_zero
          hodd (le_refl 1) hn hj.symm hli_swap hα2
        exact ⟨A, hc1, hc2, hdet⟩
      · push Not at hα1 hα2
        have hB12 : cullisBilinForm n F v₁ v₂ ≠ 0 := fun h0 ↦ hnot ⟨hα1, hα2, h0⟩
        let A₀ : Matrix (Fin n) (Fin 3) F := Matrix.of fun i j ↦ ![v₁, v₂, cullisKernelVec n F] j i
        have hA₀_det : cullisDet A₀ ≠ 0 := by
          rw [cullisDet_eq_cullisDetAlt, cullisDetAlt_three_apply]
          have hc0 : A₀.col 0 = v₁ := rfl; have hc1 : A₀.col 1 = v₂ := rfl
          have hc2 : A₀.col 2 = cullisKernelVec n F := rfl
          rw [hc0, hc1, hc2, hα1, hα2, cullisOneForm_cullisKernelVec_of_odd hodd]; simpa using hB12
        obtain ⟨π, hπ1, hπ2⟩ := exists_perm_map_two hj (by decide : (0 : Fin 3) ≠ 1)
        refine ⟨A₀.submatrix id π, ?_, ?_, cullisDet_submatrix_perm_ne_zero hA₀_det π⟩
        · ext i; simp [A₀, col_apply, hπ1]
        · ext i; simp [A₀, col_apply, hπ2]

end FrameCompletion

/-! ### 5. Degree-`≤ 1` polynomial pencil characterizations and Lagrangian extension -/

section PencilCharacterization

private lemma exists_smul_of_not_linearIndependent_two {F V : Type*} [Field F] [AddCommGroup V]
    [Module F V] {u v : V} (hu : u ≠ 0) (hdep : ¬ LinearIndependent F ![u, v]) :
    ∃ r : F, v = r • u := by
  rw [Fintype.linearIndependent_iff] at hdep; push Not at hdep
  rcases hdep with ⟨g, hg, i, hi⟩; rw [Fin.sum_univ_two] at hg
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hg
  have hg1 : g 1 ≠ 0 := fun h1 ↦ by
    have hg0 : g 0 = 0 := by
      rw [h1, zero_smul, add_zero] at hg; exact (smul_eq_zero.mp hg).resolve_right hu
    fin_cases i
    · exact hi hg0
    · exact hi h1
  refine ⟨-(g 1)⁻¹ * g 0, ?_⟩
  have h2 := congrArg ((g 1)⁻¹ • ·) (eq_neg_of_add_eq_zero_right hg)
  simp only [smul_smul, inv_mul_cancel₀ hg1, one_smul, ← neg_smul] at h2; simpa [neg_mul] using h2

private lemma rank_le_one_iff_forall_not_linearIndependent_two {n k : ℕ} {F : Type*} [Field F]
    (X : Matrix (Fin n) (Fin k) F) :
    X.rank ≤ 1 ↔ ∀ j₁ j₂ : Fin k, j₁ ≠ j₂ → ¬ LinearIndependent F ![X.col j₁, X.col j₂] := by
  have hrange : LinearMap.range X.mulVecLin = Submodule.span F (Set.range X.col) := by
    rw [Matrix.range_mulVecLin]
  constructor
  · intro hrank j₁ j₂ _ hli
    have hle : Submodule.span F (Set.range ![X.col j₁, X.col j₂]) ≤
        LinearMap.range X.mulVecLin := by
      rw [hrange]; refine Submodule.span_mono ?_
      rintro _ ⟨i, rfl⟩; fin_cases i
      · exact ⟨j₁, rfl⟩
      · exact ⟨j₂, rfl⟩
    have hfin := Submodule.finrank_mono hle
    rw [finrank_span_eq_card hli, Fintype.card_fin] at hfin
    change X.rank ≤ 1 at hrank; rw [Matrix.rank] at hrank; omega
  · intro hall; rw [Matrix.rank, hrange]
    by_cases hzero : ∀ j : Fin k, X.col j = 0
    · have hbot : Submodule.span F (Set.range X.col) = ⊥ :=
        Submodule.span_eq_bot.mpr fun _ ⟨j, hj⟩ ↦ hj ▸ hzero j
      rw [hbot, finrank_bot]; omega
    · push Not at hzero; rcases hzero with ⟨j₀, hj₀⟩
      have hsub : Submodule.span F (Set.range X.col) ≤ Submodule.span F {X.col j₀} := by
        refine Submodule.span_le.mpr ?_; rintro _ ⟨j, rfl⟩
        by_cases hj : j = j₀
        · subst hj; exact Submodule.subset_span (Set.mem_singleton _)
        · rcases exists_smul_of_not_linearIndependent_two hj₀ (hall j₀ j (Ne.symm hj)) with
            ⟨r, hr⟩
          rw [hr]; exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
      exact (Submodule.finrank_mono hsub).trans (finrank_span_singleton hj₀).le

private lemma natDegree_cullisDet_add_X_smul_le_one_of_rank_le_one {n k : ℕ} {F : Type*} [Field F]
    {X : Matrix (Fin n) (Fin k) F} (hX : X.rank ≤ 1) (A : Matrix (Fin n) (Fin k) F) :
    (cullisDet (A.map Polynomial.C +
      (Polynomial.X : Polynomial F) • X.map Polynomial.C)).natDegree ≤ 1 := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro d hd; rw [coeff_cullisDet_add_X_smul]
  refine Finset.sum_eq_zero fun s hs ↦ ?_
  rcases Finset.one_lt_card.mp ((Finset.mem_powersetCard.mp hs).2 ▸ hd) with
    ⟨j₁, hj₁, j₂, hj₂, hne⟩
  refine cullisDet_eq_zero_of_not_linearIndependent_col _ fun hli ↦ ?_
  let f : Fin 2 → Fin k := ![j₁, j₂]
  have hfinj : Function.Injective f := fun a b hab ↦ by
    fin_cases a <;> fin_cases b <;> simp [f, hne, hne.symm] at hab ⊢
  have hcomp : ![X.col j₁, X.col j₂] = (mixCols A X s).col ∘ f := by
    ext a i; fin_cases a <;> simp [f, col_apply, hj₁, hj₂]
  exact (rank_le_one_iff_forall_not_linearIndependent_two X).mp hX j₁ j₂ hne
    (hcomp ▸ hli.comp f hfinj)

private lemma cullisDet_eq_zero_of_forall_natDegree_le_one {n k : ℕ} {F : Type*} [Field F]
    {X : Matrix (Fin n) (Fin k) F}
    (hdeg : ∀ A : Matrix (Fin n) (Fin k) F,
      (cullisDet (A.map Polynomial.C +
        (Polynomial.X : Polynomial F) • X.map Polynomial.C)).natDegree ≤ 1)
    {j₁ j₂ : Fin k} (hj : j₁ ≠ j₂) {B : Matrix (Fin n) (Fin k) F}
    (h1 : B.col j₁ = X.col j₁) (h2 : B.col j₂ = X.col j₂) : cullisDet B = 0 := by
  classical
  let A₀ : Matrix (Fin n) (Fin k) F := (B.updateCol j₁ 0).updateCol j₂ 0
  have hcoeff : (cullisDet (A₀.map Polynomial.C +
      (Polynomial.X : Polynomial F) • X.map Polynomial.C)).coeff 2 = 0 :=
    Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (hdeg A₀) (by decide : 1 < 2))
  let s₀ : Finset (Fin k) := {j₁, j₂}
  have hs₀_mem : s₀ ∈ Finset.powersetCard 2 (Finset.univ : Finset (Fin k)) :=
    Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, Finset.card_pair hj⟩
  rw [coeff_cullisDet_add_X_smul, Finset.sum_eq_single s₀] at hcoeff
  · have hmix : mixCols A₀ X s₀ = B := Matrix.ext fun i j ↦ by
      by_cases hj2 : j = j₂
      · subst hj2; simp only [s₀, mixCols_apply, Finset.mem_insert, Finset.mem_singleton, or_true,
          ↓reduceIte]
        exact (congrFun h2 i).symm
      · by_cases hj1 : j = j₁
        · subst hj1; simp only [s₀, mixCols_apply, Finset.mem_insert, true_or, ↓reduceIte]
          exact (congrFun h1 i).symm
        · simp [s₀, A₀, hj1, hj2]
    rwa [hmix] at hcoeff
  · intro s hs hne
    have hnot : ¬ (j₁ ∈ s ∧ j₂ ∈ s) := fun ⟨hm1, hm2⟩ ↦ hne (Finset.eq_of_subset_of_card_le
      (fun x hx ↦ by
        simp only [s₀, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption)
      (by rw [(Finset.mem_powersetCard.mp hs).2, Finset.card_pair hj])).symm
    by_cases hm2 : j₂ ∈ s
    · exact cullisDet_eq_zero_of_col_eq_zero _ j₁
        (by ext i; simp [A₀, show j₁ ∉ s from fun hm1 ↦ hnot ⟨hm1, hm2⟩, hj])
    · exact cullisDet_eq_zero_of_col_eq_zero _ j₂ (by ext i; simp [A₀, hm2])
  · intro h; exact (h hs₀_mem).elim

/-- **Degree-`≤ 1` polynomial pencil characterization for `k ≥ 4`.** Over any field `F` (including
characteristic `2`), when `Even (n + k)` and `4 ≤ k ≤ n`, `cullisDet (A + X · t)` has degree at
most `1` in `t` for every `A` if and only if `X.rank ≤ 1`. -/
theorem natDegree_cullisDet_add_X_smul_le_one_iff_rank_le_one {n k : ℕ} {F : Type*} [Field F]
    (heven : Even (n + k)) (hk : 4 ≤ k) (hkn : k ≤ n) (X : Matrix (Fin n) (Fin k) F) :
    (∀ A : Matrix (Fin n) (Fin k) F,
      (cullisDet (A.map Polynomial.C +
        (Polynomial.X : Polynomial F) • X.map Polynomial.C)).natDegree ≤ 1) ↔ X.rank ≤ 1 := by
  refine ⟨fun hdeg ↦ ?_, fun hX ↦ natDegree_cullisDet_add_X_smul_le_one_of_rank_le_one hX⟩
  rw [rank_le_one_iff_forall_not_linearIndependent_two]
  intro j₁ j₂ hj hli
  obtain ⟨B, h1, h2, hdet⟩ := exists_cullisDet_ne_zero_with_two_cols heven hk hkn hj hli
  exact hdet (cullisDet_eq_zero_of_forall_natDegree_le_one hdeg hj h1 h2)

/-- **Degree-`≤ 1` polynomial pencil characterization for `k = 3`.** Over any field `F` (including
characteristic `2`), when `n ≥ 3` is odd, `cullisDet (A + X · t)` has degree at most `1` in `t`
for every `A` if and only if either `X.rank ≤ 1` or the columns of `X` span an isotropic subspace
of `ker (cullisOneForm n F)`. -/
theorem natDegree_cullisDet_three_add_X_smul_le_one_iff {n : ℕ} {F : Type*} [Field F]
    (hodd : Odd n) (hn : 3 ≤ n) (X : Matrix (Fin n) (Fin 3) F) :
    (∀ A : Matrix (Fin n) (Fin 3) F,
      (cullisDet (A.map Polynomial.C +
        (Polynomial.X : Polynomial F) • X.map Polynomial.C)).natDegree ≤ 1) ↔
      X.rank ≤ 1 ∨
        ((∀ j : Fin 3, cullisOneForm n F (X.col j) = 0) ∧
          ∀ j₁ j₂ : Fin 3, cullisBilinForm n F (X.col j₁) (X.col j₂) = 0) := by
  constructor
  · intro hdeg
    by_cases hrank : X.rank ≤ 1
    · exact Or.inl hrank
    · right
      have hpair_iso : ∀ {a b : Fin 3}, a ≠ b → LinearIndependent F ![X.col a, X.col b] →
          cullisOneForm n F (X.col a) = 0 ∧ cullisOneForm n F (X.col b) = 0 ∧
            cullisBilinForm n F (X.col a) (X.col b) = 0 := fun {a b} hab hli ↦ by
        by_contra hnot
        obtain ⟨B, h1, h2, hdet⟩ :=
          (exists_cullisDet_three_ne_zero_with_two_cols_iff hodd hn hab hli).mpr hnot
        exact hdet (cullisDet_eq_zero_of_forall_natDegree_le_one hdeg hab h1 h2)
      rw [rank_le_one_iff_forall_not_linearIndependent_two] at hrank; push Not at hrank
      rcases hrank with ⟨a, b, hab, hli_ab⟩
      obtain ⟨hαa, -, -⟩ := hpair_iso hab hli_ab
      have ha_ne : X.col a ≠ 0 := hli_ab.ne_zero (0 : Fin 2)
      refine ⟨fun j ↦ ?_, fun j₁ j₂ ↦ ?_⟩
      · by_cases hja : j = a
        · exact hja ▸ hαa
        · by_cases hli_aj : LinearIndependent F ![X.col a, X.col j]
          · exact (hpair_iso (Ne.symm hja) hli_aj).2.1
          · rcases exists_smul_of_not_linearIndependent_two ha_ne hli_aj with ⟨r, hr⟩
            rw [hr, map_smul, hαa, smul_zero]
      · by_cases heq : j₁ = j₂
        · subst heq; exact isAlt_cullisBilinForm n F (X.col j₁)
        · by_cases hli : LinearIndependent F ![X.col j₁, X.col j₂]
          · exact (hpair_iso heq hli).2.2
          · by_cases h10 : X.col j₁ = 0
            · rw [h10, map_zero, LinearMap.zero_apply]
            · rcases exists_smul_of_not_linearIndependent_two h10 hli with ⟨r, hr⟩
              rw [hr, map_smul, isAlt_cullisBilinForm n F (X.col j₁), smul_zero]
  · rintro (hrank | ⟨hker, hiso⟩) A
    · exact natDegree_cullisDet_add_X_smul_le_one_of_rank_le_one hrank A
    · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
      intro d hd; rw [coeff_cullisDet_add_X_smul]
      refine Finset.sum_eq_zero fun s hs ↦ ?_
      rcases Finset.one_lt_card.mp ((Finset.mem_powersetCard.mp hs).2 ▸ hd) with
        ⟨j₁, hj₁, j₂, hj₂, hne⟩
      have hc1 : (mixCols A X s).col j₁ = X.col j₁ := by ext i; simp [col_apply, hj₁]
      have hc2 : (mixCols A X s).col j₂ = X.col j₂ := by ext i; simp [col_apply, hj₂]
      exact cullisDet_three_eq_zero_of_two_cols_iso (mixCols A X s) hne
        (hc1.symm ▸ hker j₁) (hc2.symm ▸ hker j₂) (by rw [hc1, hc2, hiso j₁ j₂])

/-- **Lagrangian extension for `k = 3`.** Over any field `F` (including characteristic `2`), when
`n` is odd and the columns of `X : Matrix (Fin n) (Fin 3) F` lie in `ker (cullisOneForm n F)` and
are pairwise `cullisBilinForm`-orthogonal, they are contained in a Lagrangian subspace `I` of
`ker (cullisOneForm n F)` of dimension `(n - 1) / 2`. -/
theorem exists_lagrangian_containing_cols {n : ℕ} {F : Type*} [Field F] (hodd : Odd n)
    (X : Matrix (Fin n) (Fin 3) F)
    (hker : ∀ j : Fin 3, cullisOneForm n F (X.col j) = 0)
    (hiso : ∀ j₁ j₂ : Fin 3, cullisBilinForm n F (X.col j₁) (X.col j₂) = 0) :
    ∃ I : Submodule F (Fin n → F),
      I ≤ LinearMap.ker (cullisOneForm n F) ∧
      (∀ u ∈ I, ∀ v ∈ I, cullisBilinForm n F u v = 0) ∧
      Module.finrank F I = (n - 1) / 2 ∧
      ∀ j : Fin 3, X.col j ∈ I := by
  let K : Submodule F (Fin n → F) := LinearMap.ker (cullisOneForm n F)
  let BK : LinearMap.BilinForm F K := (cullisBilinForm n F).restrict K
  have hK_alt : BK.IsAlt := fun x ↦ isAlt_cullisBilinForm n F x
  have hK_nd : BK.Nondegenerate := nondegenerate_cullisBilinForm_restrict_ker_of_odd hodd
  let R₀ : Submodule F K :=
    Submodule.span F (Set.range fun j : Fin 3 ↦ (⟨X.col j, LinearMap.mem_ker.mpr (hker j)⟩ : K))
  have hR₀_iso : PaperLib.LinearMap.BilinForm.IsIsotropic BK R₀ := by
    rw [PaperLib.LinearMap.BilinForm.isIsotropic_span_iff]
    rintro _ ⟨j₁, rfl⟩ _ ⟨j₂, rfl⟩; exact hiso j₁ j₂
  obtain ⟨R', _, _, hRR'_disj, hRR'_fin, _, _, hRR'_compl, _⟩ :=
    hK_alt.exists_isIsotropic_compl_of_isIsotropic hK_nd hR₀_iso
  let T : Submodule F K := BK.orthogonal (R₀ ⊔ R')
  have hT_nd : (BK.restrict T).Nondegenerate :=
    LinearMap.BilinForm.nondegenerate_restrict_orthogonal_of_isCompl hK_alt.isRefl hK_nd hRR'_compl
  have hT_alt : (BK.restrict T).IsAlt := fun x ↦ hK_alt x
  obtain ⟨t, bT, hbT⟩ := hT_alt.exists_basis_toMatrix_eq_J hT_nd
  let LT : Submodule F T := Submodule.span F (Set.range fun i : Fin t ↦ bT (Sum.inl i))
  have hLT_iso : PaperLib.LinearMap.BilinForm.IsIsotropic (BK.restrict T) LT := by
    rw [PaperLib.LinearMap.BilinForm.isIsotropic_span_iff]
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
    simpa [LinearMap.BilinForm.toMatrix_apply, Matrix.J, Matrix.fromBlocks] using
      congrFun (congrFun hbT (Sum.inl i)) (Sum.inl j)
  have hLT_fin : Module.finrank F LT = t := by
    have hli : LinearIndependent F (fun i : Fin t ↦ bT (Sum.inl i)) :=
      bT.linearIndependent.comp Sum.inl Sum.inl_injective
    exact (finrank_span_eq_card hli).trans (Fintype.card_fin t)
  let L : Submodule F K := LT.map T.subtype
  have hL_le_T : L ≤ T := Submodule.map_subtype_le T LT
  have hL_fin : Module.finrank F L = t := (Submodule.finrank_map_subtype_eq T LT).trans hLT_fin
  let I₀ : Submodule F K := R₀ ⊔ L
  have hR₀L_disj : Disjoint R₀ L :=
    (hRR'_compl.disjoint.mono_left le_sup_left).mono_right hL_le_T
  have hI₀_iso : PaperLib.LinearMap.BilinForm.IsIsotropic BK I₀ := by
    rw [PaperLib.LinearMap.BilinForm.isIsotropic_iff_forall]; intro u hu v hv
    rcases Submodule.mem_sup.mp hu with ⟨r₁, hr₁, l₁, hl₁, rfl⟩
    rcases Submodule.mem_sup.mp hv with ⟨r₂, hr₂, l₂, hl₂, rfl⟩
    have h11 : BK r₁ r₂ = 0 :=
      PaperLib.LinearMap.BilinForm.isIsotropic_iff_forall.mp hR₀_iso r₁ hr₁ r₂ hr₂
    have h12 : BK r₁ l₂ = 0 :=
      LinearMap.BilinForm.mem_orthogonal_iff.mp (hL_le_T hl₂) r₁ (Submodule.mem_sup_left hr₁)
    have h21 : BK l₁ r₂ = 0 := hK_alt.isRefl.eq_zero
      (LinearMap.BilinForm.mem_orthogonal_iff.mp (hL_le_T hl₁) r₂ (Submodule.mem_sup_left hr₂))
    have h22 : BK l₁ l₂ = 0 := by
      rcases Submodule.mem_map.mp hl₁ with ⟨x₁, hx₁, rfl⟩
      rcases Submodule.mem_map.mp hl₂ with ⟨x₂, hx₂, rfl⟩
      exact PaperLib.LinearMap.BilinForm.isIsotropic_iff_forall.mp hLT_iso x₁ hx₁ x₂ hx₂
    simp [h11, h12, h21, h22]
  have hI₀_fin : Module.finrank F I₀ = (n - 1) / 2 := by
    have hsum1 : Module.finrank F (R₀ ⊔ R' : Submodule F K) + Module.finrank F T =
        Module.finrank F K := Submodule.finrank_add_eq_of_isCompl hRR'_compl
    have hsum2 : Module.finrank F (R₀ ⊔ R' : Submodule F K) =
        Module.finrank F R₀ + Module.finrank F R' := by
      have h := Submodule.finrank_sup_add_finrank_inf_eq R₀ R'
      rwa [hRR'_disj.eq_bot, finrank_bot, add_zero] at h
    have hsum3 : Module.finrank F I₀ = Module.finrank F R₀ + Module.finrank F L := by
      have h := Submodule.finrank_sup_add_finrank_inf_eq R₀ L
      rwa [hR₀L_disj.eq_bot, finrank_bot, add_zero] at h
    have hT_fin : Module.finrank F T = 2 * t := by
      rw [Module.finrank_eq_card_basis bT, Fintype.card_sum, Fintype.card_fin]; omega
    have hK_fin : Module.finrank F K = n - 1 := finrank_ker_cullisOneForm hodd
    omega
  refine ⟨I₀.map K.subtype, Submodule.map_subtype_le K I₀, ?_, ?_, ?_⟩
  · rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩
    exact PaperLib.LinearMap.BilinForm.isIsotropic_iff_forall.mp hI₀_iso u hu v hv
  · rw [Submodule.finrank_map_subtype_eq, hI₀_fin]
  · intro j
    have hjK : (⟨X.col j, LinearMap.mem_ker.mpr (hker j)⟩ : K) ∈ I₀ :=
      Submodule.mem_sup_left (Submodule.subset_span ⟨j, rfl⟩)
    exact Submodule.mem_map_of_mem hjK

end PencilCharacterization

end Matrix
