module

public import PaperLib.NumberTheory.LocalField.SymmetricHaar
public import Mathlib.Algebra.Group.Subgroup.Even

import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.Matrix.Transvection

/-!
# Non-Dyadic Local Jordan Splitting and Invariant Uniqueness

Over a non-dyadic nonarchimedean local field $F$ ($2 \in \mathcal{O}_F^\times$) with valuation
ring $\mathcal{O}_F$, maximal ideal $\mathfrak{m}_F$, uniformizer $\varpi \in F^\times$, and
finite residue field $\kappa_F$, this module establishes the local Jordan splitting of
nondegenerate symmetric matrices $X \in S_n(F)$ and the uniqueness of Jordan invariants under
$\mathrm{GL}_n(\mathcal{O}_F)$-congruence:

1. **Non-dyadic local Jordan splitting**: every $X \in S_n(F)$ admits
   $U \in \mathrm{GL}_n(\mathcal{O}_F)$, units
   $\alpha_1, \dots, \alpha_n \in \mathcal{O}_F^\times$,
   and integers $\nu_1 \le \cdots \le \nu_n$ (with $\nu_i \ge 0$ when
   $X \in \mathrm{Sym}_n(\mathcal{O}_F)$) such that
   $U^{\mathrm{T}} X U = \mathrm{diag}(\alpha_1 \varpi^{\nu_1}, \dots, \alpha_n \varpi^{\nu_n})$.
2. **Uniqueness of Jordan invariants and $\mathbb{Q}_3$ sharpness**: for every $m \in \mathbb{Z}$,
   both the scale multiplicity $\#\{i \mid \nu_i = m\}$ and the unit square class
   $\prod_{\nu_i = m} \alpha_i \in \mathcal{O}_F^\times / (\mathcal{O}_F^\times)^2$ are uniquely
   determined by $\mathrm{GL}_n(\mathcal{O}_F)$-congruence, whereas neither raw unit products nor
   individual diagonal square classes are unique over $\mathbb{Q}_3$.

All results are proved under standard Lean axioms.

## Main declarations

* `IsNonarchimedeanLocalField.exists_jordan_splitting`,
  `IsNonarchimedeanLocalField.exists_integral_jordan_splitting`,
  `IsNonarchimedeanLocalField.exists_jordan_splitting_eq_congr`: non-dyadic local Jordan splitting
  in direct, integral, and inverse congruence forms.
* `IsNonarchimedeanLocalField.jordan_splitting_multiplicity_and_squareClass_unique`,
  `IsNonarchimedeanLocalField.jordan_splitting_exponents_eq`,
  `IsNonarchimedeanLocalField.jordan_splitting_quotientSquare_eq`: uniqueness of Jordan scale
  multiplicities, ordered exponent tuples, and unit square-class products.
* `IsNonarchimedeanLocalField.jordan_splitting_sharpness_raw_unit_padicThree`,
  `IsNonarchimedeanLocalField.jordan_splitting_sharpness_individual_squareClass_padicThree`:
  explicit sharpness counterexamples over $\mathbb{Q}_3$.

* O. T. O'Meara, *Introduction to Quadratic Forms*, Springer, 1963, §§91C–92:1; J. W. S. Cassels,
  *Rational Quadratic Forms*, Academic Press, 1978, Chapter 8;:
  - `\label{thm:lf_sj_non_dyadic_jordan_splitting}`:
    `IsNonarchimedeanLocalField.exists_jordan_splitting`,
    `IsNonarchimedeanLocalField.exists_integral_jordan_splitting`,
    `IsNonarchimedeanLocalField.exists_jordan_splitting_eq_congr`,
    `IsNonarchimedeanLocalField.jordan_splitting_multiplicity_and_squareClass_unique`,
    `IsNonarchimedeanLocalField.jordan_splitting_exponents_eq`,
    `IsNonarchimedeanLocalField.jordan_splitting_quotientSquare_eq`,
    `IsNonarchimedeanLocalField.jordan_splitting_sharpness_raw_unit_padicThree`,
    `IsNonarchimedeanLocalField.jordan_splitting_sharpness_individual_squareClass_padicThree`.
-/

public section

open Set Topology ValuativeRel
open scoped Matrix WithZero

namespace IsNonarchimedeanLocalField

section JordanSplitting

variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

private theorem mapMatrix_mul_eq {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) {n : ℕ}
    (A B : Matrix (Fin n) (Fin n) R) : (A * B).map f = A.map f * B.map f := by
  rw [← RingHom.mapMatrix_apply, map_mul]; rfl

private theorem valInt_mul_zpow {ϖ : Fˣ} (hϖ : TauCeti.normalizedValuation F ϖ = .ofAdd 1)
    (a : 𝒪[F]ˣ) (ν : ℤ) :
    TauCeti.normalizedValuation F
      (Units.mk0 (((a : 𝒪[F]) : F) * (ϖ : F) ^ ν) (mul_ne_zero (by
        intro h0; have : (a : 𝒪[F]) = 0 := Subtype.ext h0; exact a.ne_zero this)
        (zpow_ne_zero ν ϖ.ne_zero))) = .ofAdd ν := by
  have ha0 : ((a : 𝒪[F]) : F) ≠ 0 := fun h0 ↦ a.ne_zero (Subtype.ext h0)
  have h1 : TauCeti.normalizedValuation F (Units.mk0 ((a : 𝒪[F]) : F) ha0) = 1 := by
    have h := TauCeti.isUnit_iff_normalizedValuationWithZero_eq_one.mp a.isUnit
    change TauCeti.normalizedValuationWithZero F
      ((Units.mk0 ((a : 𝒪[F]) : F) ha0 : Fˣ) : F) = 1 at h
    rw [TauCeti.normalizedValuationWithZero_coe] at h
    exact WithZero.coe_inj.mp h
  have hmul : Units.mk0 (((a : 𝒪[F]) : F) * (ϖ : F) ^ ν)
      (mul_ne_zero ha0 (zpow_ne_zero ν ϖ.ne_zero)) =
      Units.mk0 ((a : 𝒪[F]) : F) ha0 * ϖ ^ ν := by ext; simp
  rw [hmul, map_mul, h1, one_mul, TauCeti.normalizedValuation_zpow_of_eq_ofAdd_one hϖ]

private theorem mem_integer_mul_zpow_iff {ϖ : Fˣ}
    (hϖ : TauCeti.normalizedValuation F ϖ = .ofAdd 1) (a : 𝒪[F]ˣ) (ν : ℤ) :
    ((a : 𝒪[F]) : F) * (ϖ : F) ^ ν ∈ 𝒪[F] ↔ 0 ≤ ν := by
  have hne : ((a : 𝒪[F]) : F) * (ϖ : F) ^ ν ≠ 0 :=
    mul_ne_zero (fun h0 ↦ a.ne_zero (Subtype.ext h0)) (zpow_ne_zero ν ϖ.ne_zero)
  let u : Fˣ := Units.mk0 _ hne
  change (u : F) ∈ 𝒪[F] ↔ 0 ≤ ν
  rw [TauCeti.mem_integer_iff_toAdd_normalizedValuation_nonneg u, valInt_mul_zpow hϖ a ν,
    toAdd_ofAdd]

private theorem exists_unit_entry_congr (h2u : IsUnit (2 : 𝒪[F])) {n : ℕ}
    {Y : Matrix (Fin (n + 1)) (Fin (n + 1)) 𝒪[F]} (hYsymm : Y.IsSymm)
    (hprim : ∃ i j : Fin (n + 1), IsUnit (Y i j)) :
    ∃ V : GL (Fin (n + 1)) 𝒪[F], IsUnit ((V.valᵀ * Y * V.val) 0 0) := by
  by_cases hdiag : ∃ r : Fin (n + 1), IsUnit (Y r r)
  · rcases hdiag with ⟨r, hr⟩
    let σ : Equiv.Perm (Fin (n + 1)) := Equiv.swap 0 r
    let P : Matrix (Fin (n + 1)) (Fin (n + 1)) 𝒪[F] := σ.permMatrix 𝒪[F]
    have hPdet : IsUnit P.det := by
      rw [Matrix.det_permutation]; exact (Equiv.Perm.sign σ).isUnit.map (Int.castRingHom 𝒪[F])
    let V : GL (Fin (n + 1)) 𝒪[F] := Matrix.GeneralLinearGroup.mk'' P hPdet
    refine ⟨V, ?_⟩
    have h00 : (V.valᵀ * Y * V.val) 0 0 = Y r r := by
      have hP0 : ∀ a, P a 0 = if a = r then 1 else 0 := fun a ↦ by
        simp [P, Equiv.Perm.permMatrix, σ, Equiv.swap_apply_eq_iff]
      change (Pᵀ * Y * P) 0 0 = Y r r
      simp [Matrix.mul_apply, hP0]
    rwa [h00]
  · push Not at hdiag
    rcases hprim with ⟨r, s, hrs⟩
    have hne : r ≠ s := by rintro rfl; exact hdiag r hrs
    let E : Matrix (Fin (n + 1)) (Fin (n + 1)) 𝒪[F] := Matrix.transvection s r 1
    have hEdet : IsUnit E.det := by
      rw [Matrix.det_transvection_of_ne s r hne.symm]; exact isUnit_one
    let Y₁ : Matrix (Fin (n + 1)) (Fin (n + 1)) 𝒪[F] := Eᵀ * Y * E
    have hY₁rr : Y₁ r r = Y r r + 2 * Y r s + Y s s := by
      have hEij : ∀ a b, E a b = (if a = b then 1 else 0) + (if s = a ∧ r = b then 1 else 0) :=
        fun a b ↦ by simp [E, Matrix.transvection, Matrix.one_apply, Matrix.single_apply]
      have hcol : ∀ a, E a r = (if a = r then 1 else 0) + (if a = s then 1 else 0) := fun a ↦ by
        rw [hEij a r]; by_cases has : s = a <;> simp [has, eq_comm]
      have hrow : ∀ a, (Y * E) a r = Y a r + Y a s := fun a ↦ by
        simp only [Matrix.mul_apply, hcol, mul_add, Finset.sum_add_distrib, mul_ite, mul_one,
          mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      have htot : Y₁ r r = (Y * E) r r + (Y * E) s r := by
        simp only [Y₁, Matrix.mul_apply, Matrix.transpose_apply, hcol, add_mul,
          Finset.sum_add_distrib, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
          ↓reduceIte]
      rw [htot, hrow r, hrow s, hYsymm.apply s r]; ring
    have hunit_rr : IsUnit (Y₁ r r) := by
      rw [← IsLocalRing.notMem_maximalIdeal, hY₁rr]
      have hrr : Y r r ∈ 𝓂[F] := by
        by_contra h; exact hdiag r (IsLocalRing.notMem_maximalIdeal.mp h)
      have hss : Y s s ∈ 𝓂[F] := by
        by_contra h; exact hdiag s (IsLocalRing.notMem_maximalIdeal.mp h)
      intro hmem
      have h2rs : 2 * Y r s ∈ 𝓂[F] := by
        have hdecomp : 2 * Y r s = (Y r r + 2 * Y r s + Y s s) - Y r r - Y s s := by ring
        rw [hdecomp]; exact Ideal.sub_mem _ (Ideal.sub_mem _ hmem hrr) hss
      exact (IsLocalRing.notMem_maximalIdeal.mpr (h2u.mul hrs)) h2rs
    let σ : Equiv.Perm (Fin (n + 1)) := Equiv.swap 0 r
    let P : Matrix (Fin (n + 1)) (Fin (n + 1)) 𝒪[F] := σ.permMatrix 𝒪[F]
    have hPdet : IsUnit P.det := by
      rw [Matrix.det_permutation]; exact (Equiv.Perm.sign σ).isUnit.map (Int.castRingHom 𝒪[F])
    let V : GL (Fin (n + 1)) 𝒪[F] :=
      Matrix.GeneralLinearGroup.mk'' E hEdet * Matrix.GeneralLinearGroup.mk'' P hPdet
    refine ⟨V, ?_⟩
    have h00 : (V.valᵀ * Y * V.val) 0 0 = Y₁ r r := by
      have hmul : V.valᵀ * Y * V.val = Pᵀ * Y₁ * P := by
        change (E * P)ᵀ * Y * (E * P) = Pᵀ * (Eᵀ * Y * E) * P
        rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
      have hP0 : ∀ a, P a 0 = if a = r then 1 else 0 := fun a ↦ by
        simp [P, Equiv.Perm.permMatrix, σ, Equiv.swap_apply_eq_iff]
      rw [hmul]
      simp [Matrix.mul_apply, hP0]
    rwa [h00]

variable (F) in
/-- **Non-dyadic local Jordan splitting.** Assume $2 \in \mathcal{O}_F^\times$ and let $\varpi \in
F^\times$ be a uniformizer. Every nondegenerate symmetric matrix $X \in S_n(F)$ admits
$U \in \mathrm{GL}_n(\mathcal{O}_F)$, units $\alpha : \mathrm{Fin}\,n \to \mathcal{O}_F^\times$,
and a nondecreasing exponent tuple $\nu : \mathrm{Fin}\,n \to \mathbb{Z}$ such that
$U^{\mathrm{T}} X U = \mathrm{diag}(\alpha_1 \varpi^{\nu_1}, \dots, \alpha_n \varpi^{\nu_n})$. -/
theorem exists_jordan_splitting (h2u : IsUnit (2 : 𝒪[F])) {ϖ : Fˣ}
    (hϖ : TauCeti.normalizedValuation F ϖ = .ofAdd 1) {n : ℕ}
    {X : symSubmodule F n} (hX : X ∈ nondegSymSet F n) :
    ∃ (U : GL (Fin n) 𝒪[F]) (α : Fin n → 𝒪[F]ˣ) (ν : Fin n → ℤ),
      Monotone ν ∧
      (U.val.map (algebraMap 𝒪[F] F))ᵀ * (X : Matrix (Fin n) (Fin n) F) *
        (U.val.map (algebraMap 𝒪[F] F)) =
      Matrix.diagonal fun i ↦ ((α i : 𝒪[F]) : F) * (ϖ : F) ^ (ν i) := by
  induction n with
  | zero => exact ⟨1, Fin.elim0, Fin.elim0, fun i ↦ Fin.elim0 i, by ext i; exact Fin.elim0 i⟩
  | succ n ih =>
    classical
    let Xm : Matrix (Fin (n + 1)) (Fin (n + 1)) F := X
    have hXne0 : ∃ p : Fin (n + 1) × Fin (n + 1), Xm p.1 p.2 ≠ 0 := by
      by_contra hall; push Not at hall
      have h0 : Xm = 0 := by ext i j; exact hall (i, j)
      exact (mem_nondegSymSet_iff.mp hX)
        (by change Xm.det = 0; rw [h0, Matrix.det_zero])
    let S : Finset (Fin (n + 1) × Fin (n + 1)) := Finset.univ.filter fun p ↦ Xm p.1 p.2 ≠ 0
    have hSne : S.Nonempty := by
      rcases hXne0 with ⟨p, hp⟩
      exact ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩⟩
    let vfun : Fin (n + 1) × Fin (n + 1) → ℤ := fun p ↦
      if h : Xm p.1 p.2 = 0 then 0 else (TauCeti.normalizedValuation F (Units.mk0 _ h)).toAdd
    obtain ⟨p₀, hp₀, hp₀min⟩ := S.exists_min_image vfun hSne
    let ν₀ : ℤ := vfun p₀
    have hp₀ne : Xm p₀.1 p₀.2 ≠ 0 := (Finset.mem_filter.mp hp₀).2
    have hν₀eq : (TauCeti.normalizedValuation F (Units.mk0 (Xm p₀.1 p₀.2) hp₀ne)).toAdd = ν₀ := by
      simp [ν₀, vfun, hp₀ne]
    have hscaled_mem : ∀ i j, (ϖ : F) ^ (-ν₀) * Xm i j ∈ 𝒪[F] := fun i j ↦ by
      by_cases hij : Xm i j = 0
      · simp [hij]
      · have hle : ν₀ ≤ (TauCeti.normalizedValuation F (Units.mk0 (Xm i j) hij)).toAdd := by
          have := hp₀min (i, j) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩)
          simpa [ν₀, vfun, hij] using this
        let u : Fˣ := ϖ ^ (-ν₀) * Units.mk0 (Xm i j) hij
        have hu : (u : F) = (ϖ : F) ^ (-ν₀) * Xm i j := by simp [u]
        rw [← hu, TauCeti.mem_integer_iff_toAdd_normalizedValuation_nonneg u, map_mul,
          TauCeti.normalizedValuation_zpow_of_eq_ofAdd_one hϖ, toAdd_mul, toAdd_ofAdd]
        omega
    let Y₀ : Matrix (Fin (n + 1)) (Fin (n + 1)) 𝒪[F] :=
      Matrix.of fun i j ↦ ⟨(ϖ : F) ^ (-ν₀) * Xm i j, hscaled_mem i j⟩
    have hY₀map : Y₀.map (algebraMap 𝒪[F] F) = ((ϖ : F) ^ (-ν₀)) • Xm := by ext i j; rfl
    have hY₀symm : Y₀.IsSymm := by
      ext i j : 2; dsimp [Y₀, Xm]; rw [(isSymm_coe X).apply i j]
    have hprim : ∃ i j, IsUnit (Y₀ i j) := by
      refine ⟨p₀.1, p₀.2, TauCeti.isUnit_iff_normalizedValuationWithZero_eq_one.mpr ?_⟩
      let u : Fˣ := ϖ ^ (-ν₀) * Units.mk0 (Xm p₀.1 p₀.2) hp₀ne
      have hu : (u : F) = (Y₀ p₀.1 p₀.2 : F) := by simp [u, Y₀]
      rw [← hu, TauCeti.normalizedValuationWithZero_coe u, map_mul,
        TauCeti.normalizedValuation_zpow_of_eq_ofAdd_one hϖ,
        ← ofAdd_toAdd (TauCeti.normalizedValuation F _), hν₀eq, ← ofAdd_add, neg_add_cancel]
      rfl
    obtain ⟨V, hV00⟩ := exists_unit_entry_congr h2u hY₀symm hprim
    let Y₁ : Matrix (Fin (n + 1)) (Fin (n + 1)) 𝒪[F] := V.valᵀ * Y₀ * V.val
    have hY₁symm : Y₁.IsSymm := by
      rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
        hY₀symm.eq, ← Matrix.mul_assoc]
    let α₀ : 𝒪[F]ˣ := hV00.unit
    have hα₀ : (α₀ : 𝒪[F]) = Y₁ 0 0 := hV00.unit_spec
    let cvec : Fin n → 𝒪[F] := fun j ↦ -(α₀⁻¹ : 𝒪[F]ˣ).val * Y₁ 0 j.succ
    let W₀ : Matrix (Fin (n + 1)) (Fin (n + 1)) 𝒪[F] :=
      Matrix.of fun i j ↦ if hij : i = j then 1 else if hi0 : i = 0 then
        cvec (j.pred (by rintro rfl; exact hij hi0)) else 0
    have hW₀_00 : W₀ 0 0 = 1 := by simp [W₀]
    have hW₀_0s : ∀ j : Fin n, W₀ 0 j.succ = cvec j := fun j ↦ by
      simp [W₀, (Fin.succ_ne_zero j).symm]
    have hW₀_s : ∀ (i : Fin n) (j : Fin (n + 1)), W₀ i.succ j = if i.succ = j then 1 else 0 :=
      fun i j ↦ by simp [W₀, Fin.succ_ne_zero i]
    have hW₀det : IsUnit W₀.det := by
      have hUT : W₀.BlockTriangular id := fun i j hij ↦ by
        rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i', rfl⟩
        · exact absurd hij (not_lt_of_ge (Fin.zero_le j))
        · rw [hW₀_s]; exact ite_eq_right_iff.mpr fun h ↦ absurd h (ne_of_gt hij)
      rw [Matrix.det_of_isUpperTriangular hUT]
      have h1 : ∏ i : Fin (n + 1), W₀ i i = 1 := Finset.prod_eq_one fun i _ ↦ by simp [W₀]
      rw [h1]; exact isUnit_one
    let W : GL (Fin (n + 1)) 𝒪[F] := Matrix.GeneralLinearGroup.mk'' W₀ hW₀det
    let Y₂ : Matrix (Fin (n + 1)) (Fin (n + 1)) 𝒪[F] := W.valᵀ * Y₁ * W.val
    have hY₂symm : Y₂.IsSymm := by
      rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
        hY₁symm.eq, ← Matrix.mul_assoc]
    have hcol0 : ∀ a, W₀ a 0 = if a = 0 then 1 else 0 := fun a ↦ by
      rcases Fin.eq_zero_or_eq_succ a with rfl | ⟨a', rfl⟩
      · simp [hW₀_00]
      · exact hW₀_s a' 0
    have hY₂_00 : Y₂ 0 0 = (α₀ : 𝒪[F]) := by
      change (W₀ᵀ * Y₁ * W₀) 0 0 = (α₀ : 𝒪[F])
      simp [Matrix.mul_apply, hcol0, hα₀]
    have hY₂_0s : ∀ j : Fin n, Y₂ 0 j.succ = 0 := fun j ↦ by
      have hcolj : ∀ a, W₀ a j.succ = if a = 0 then cvec j else if a = j.succ then 1 else 0 :=
        fun a ↦ by
          rcases Fin.eq_zero_or_eq_succ a with rfl | ⟨a', rfl⟩
          · simp [hW₀_0s]
          · simp [hW₀_s, Fin.succ_ne_zero]
      change (W₀ᵀ * Y₁ * W₀) 0 j.succ = 0
      simp only [Matrix.mul_apply, Matrix.transpose_apply, hcol0, ite_mul, one_mul, zero_mul,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, hcolj]
      rw [Fin.sum_univ_succ]; simp [cvec, ← hα₀, ← mul_assoc]
    have hY₂_s0 : ∀ i : Fin n, Y₂ i.succ 0 = 0 := fun i ↦ by rw [← hY₂symm.apply, hY₂_0s]
    let Y' : Matrix (Fin n) (Fin n) 𝒪[F] := Y₂.submatrix Fin.succ Fin.succ
    have hY'symm : Y'.IsSymm := hY₂symm.submatrix Fin.succ
    let X'm : Matrix (Fin n) (Fin n) F := ((ϖ : F) ^ ν₀) • Y'.map (algebraMap 𝒪[F] F)
    let X' : symSubmodule F n := mkSym X'm (by
      rw [Matrix.IsSymm, Matrix.transpose_smul, ← Matrix.transpose_map, hY'symm.eq])
    have hY₂det : Y₂.det = (α₀ : 𝒪[F]) * Y'.det := by
      rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; simp [hY₂_00, hY₂_0s, Y']
    have hY₂map : Y₂.map (algebraMap 𝒪[F] F) =
        ((V * W).val.map (algebraMap 𝒪[F] F))ᵀ * (((ϖ : F) ^ (-ν₀)) • Xm) *
          ((V * W).val.map (algebraMap 𝒪[F] F)) := by
      have heq : Y₂ = (V * W).valᵀ * Y₀ * (V * W).val := by
        change W.valᵀ * (V.valᵀ * Y₀ * V.val) * W.val = (V.val * W.val)ᵀ * Y₀ * (V.val * W.val)
        rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
      rw [heq, mapMatrix_mul_eq, mapMatrix_mul_eq, hY₀map]; rfl
    have hX'nd : X' ∈ nondegSymSet F n := by
      rw [mem_nondegSymSet_iff]
      have hdetY₂ : (Y₂.map (algebraMap 𝒪[F] F)).det ≠ 0 := by
        rw [hY₂map, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, Matrix.det_smul]
        have hVWdet : ((V * W).val.map (algebraMap 𝒪[F] F)).det ≠ 0 := by
          rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]
          exact fun h0 ↦ (V * W).det.ne_zero (Subtype.ext h0)
        exact mul_ne_zero (mul_ne_zero hVWdet (mul_ne_zero
          (pow_ne_zero _ (zpow_ne_zero _ ϖ.ne_zero)) (mem_nondegSymSet_iff.mp hX))) hVWdet
      have hdetY₂' : (Y₂.map (algebraMap 𝒪[F] F)).det =
          ((α₀ : 𝒪[F]) : F) * (Y'.map (algebraMap 𝒪[F] F)).det := by
        have h := congrArg (algebraMap 𝒪[F] F) hY₂det
        rw [map_mul, RingHom.map_det, RingHom.map_det, RingHom.mapMatrix_apply,
          RingHom.mapMatrix_apply] at h
        exact h
      have hY'det0 : (Y'.map (algebraMap 𝒪[F] F)).det ≠ 0 := fun h0 ↦
        hdetY₂ (by rw [hdetY₂', h0, mul_zero])
      rw [coe_mkSym]
      change (((ϖ : F) ^ ν₀) • Y'.map (algebraMap 𝒪[F] F)).det ≠ 0
      rw [Matrix.det_smul]
      exact mul_ne_zero (pow_ne_zero _ (zpow_ne_zero _ ϖ.ne_zero)) hY'det0
    obtain ⟨U', α', ν', hν'mono, hU'eq⟩ := ih hX'nd
    rw [coe_mkSym] at hU'eq
    have hν₀_le : ∀ i : Fin n, ν₀ ≤ ν' i := fun i ↦ by
      have hint : ((U'.val.map (algebraMap 𝒪[F] F))ᵀ * Y'.map (algebraMap 𝒪[F] F) *
          (U'.val.map (algebraMap 𝒪[F] F))) i i ∈ 𝒪[F] := by
        have hprod : (U'.valᵀ * Y' * U'.val).map (algebraMap 𝒪[F] F) =
            (U'.val.map (algebraMap 𝒪[F] F))ᵀ * Y'.map (algebraMap 𝒪[F] F) *
              (U'.val.map (algebraMap 𝒪[F] F)) := by
          rw [mapMatrix_mul_eq, mapMatrix_mul_eq]; rfl
        rw [← hprod, Matrix.map_apply]; exact ((U'.valᵀ * Y' * U'.val) i i).2
      have hscale : (U'.val.map (algebraMap 𝒪[F] F))ᵀ * Y'.map (algebraMap 𝒪[F] F) *
          (U'.val.map (algebraMap 𝒪[F] F)) =
          ((ϖ : F) ^ (-ν₀)) • Matrix.diagonal fun j ↦ ((α' j : 𝒪[F]) : F) * (ϖ : F) ^ (ν' j) := by
        rw [← hU'eq]
        change _ = ((ϖ : F) ^ (-ν₀)) • ((U'.val.map (algebraMap 𝒪[F] F))ᵀ *
          (((ϖ : F) ^ ν₀) • Y'.map (algebraMap 𝒪[F] F)) * (U'.val.map (algebraMap 𝒪[F] F)))
        simp [smul_smul, inv_mul_cancel₀ (zpow_ne_zero _ ϖ.ne_zero)]
      rw [hscale, Matrix.smul_apply, Matrix.diagonal_apply_eq, smul_eq_mul] at hint
      have hrew : (ϖ : F) ^ (-ν₀) * (((α' i : 𝒪[F]) : F) * (ϖ : F) ^ (ν' i)) =
          ((α' i : 𝒪[F]) : F) * (ϖ : F) ^ (ν' i - ν₀) := by
        rw [sub_eq_add_neg, zpow_add₀ ϖ.ne_zero]; ring
      rw [hrew, mem_integer_mul_zpow_iff hϖ] at hint; omega
    let Ublk : Matrix (Fin (n + 1)) (Fin (n + 1)) 𝒪[F] :=
      Matrix.of fun i j ↦ Fin.cases (Fin.cases 1 (fun _ ↦ 0) j)
        (fun i' ↦ Fin.cases 0 (fun j' ↦ U'.val i' j') j) i
    have hUblk_det : IsUnit Ublk.det := by
      rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ]
      have hsub : Ublk.submatrix Fin.succ Fin.succ = U'.val := by ext i j; simp [Ublk]
      have hzero : ∀ j : Fin n, Ublk 0 j.succ = 0 := fun j ↦ by simp [Ublk]
      simp [Ublk, hsub, hzero]
    let U : GL (Fin (n + 1)) 𝒪[F] := V * W * Matrix.GeneralLinearGroup.mk'' Ublk hUblk_det
    refine ⟨U, Fin.cons α₀ α', Fin.cons ν₀ ν', ?_, ?_⟩
    · intro a b hab
      rcases Fin.eq_zero_or_eq_succ a with rfl | ⟨a', rfl⟩
      · rcases Fin.eq_zero_or_eq_succ b with rfl | ⟨b', rfl⟩
        · exact le_rfl
        · simpa using hν₀_le b'
      · rcases Fin.eq_zero_or_eq_succ b with rfl | ⟨b', rfl⟩
        · exact absurd hab (not_le_of_gt (Fin.succ_pos a'))
        · exact hν'mono (Fin.succ_le_succ_iff.mp hab)
    · have hUblkY₂ : Ublkᵀ * Y₂ * Ublk =
          Matrix.of fun i j ↦ Fin.cases (Fin.cases (α₀ : 𝒪[F]) (fun _ ↦ 0) j)
            (fun i' ↦ Fin.cases 0 (fun j' ↦ (U'.valᵀ * Y' * U'.val) i' j') j) i := by
        ext i j
        rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i', rfl⟩ <;>
          rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
        · simp [Matrix.mul_apply, Fin.sum_univ_succ, Ublk, Function.swap, hY₂_00, hY₂_0s]
        · simp [Matrix.mul_apply, Fin.sum_univ_succ, Ublk, Function.swap, hY₂_0s]
        · simp [Matrix.mul_apply, Fin.sum_univ_succ, Ublk, Function.swap, hY₂_s0]
        · simp [Matrix.mul_apply, Fin.sum_univ_succ, Ublk, Function.swap, Y']
      have hU_eq : (U.val.map (algebraMap 𝒪[F] F))ᵀ * Xm * (U.val.map (algebraMap 𝒪[F] F)) =
          ((ϖ : F) ^ ν₀) • ((Ublkᵀ * Y₂ * Ublk).map (algebraMap 𝒪[F] F)) := by
        have hVW : (V * W).val.map (algebraMap 𝒪[F] F) * Ublk.map (algebraMap 𝒪[F] F) =
            U.val.map (algebraMap 𝒪[F] F) := (mapMatrix_mul_eq _ _ _).symm
        rw [← hVW, Matrix.transpose_mul, mapMatrix_mul_eq, mapMatrix_mul_eq]
        change _ = ((ϖ : F) ^ ν₀) •
          ((Ublk.map (algebraMap 𝒪[F] F))ᵀ * Y₂.map (algebraMap 𝒪[F] F) *
            Ublk.map (algebraMap 𝒪[F] F))
        rw [hY₂map]
        simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul, zpow_neg,
          mul_inv_cancel₀ (zpow_ne_zero _ ϖ.ne_zero), one_smul, Matrix.mul_assoc]
      rw [hU_eq, hUblkY₂]; ext i j
      rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i', rfl⟩ <;>
        rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
      · simp only [Matrix.smul_apply, Matrix.map_apply, Matrix.of_apply, Fin.cases_zero,
          smul_eq_mul, Matrix.diagonal_apply_eq, Fin.cons_zero]
        exact mul_comm _ _
      · simp [(Fin.succ_ne_zero _).symm]
      · simp [Fin.succ_ne_zero]
      · have hij := congrFun (congrFun hU'eq i') j'
        have hmap' : (algebraMap 𝒪[F] F) ((U'.valᵀ * Y' * U'.val) i' j') =
            ((U'.val.map (algebraMap 𝒪[F] F))ᵀ * Y'.map (algebraMap 𝒪[F] F) *
              (U'.val.map (algebraMap 𝒪[F] F))) i' j' := by
          change ((U'.valᵀ * Y' * U'.val).map (algebraMap 𝒪[F] F)) i' j' = _
          rw [mapMatrix_mul_eq, mapMatrix_mul_eq]; rfl
        have hsmul' : (ϖ : F) ^ ν₀ *
            ((U'.val.map (algebraMap 𝒪[F] F))ᵀ * Y'.map (algebraMap 𝒪[F] F) *
              (U'.val.map (algebraMap 𝒪[F] F))) i' j' =
            ((U'.val.map (algebraMap 𝒪[F] F))ᵀ * X'm *
              (U'.val.map (algebraMap 𝒪[F] F))) i' j' := by
          simp [X'm]
        simp only [Matrix.smul_apply, Matrix.map_apply, Matrix.of_apply, Fin.cases_succ,
          smul_eq_mul]
        rw [hmap', hsmul', hij]
        by_cases heq : i' = j' <;> simp [heq]

variable (F) in
/-- **Integral non-dyadic local Jordan splitting.** If $X \in \mathrm{Sym}_n(\mathcal{O}_F) \cap
S_n(F)$, every Jordan exponent satisfies $\nu_i \ge 0$. -/
theorem exists_integral_jordan_splitting (h2u : IsUnit (2 : 𝒪[F])) {ϖ : Fˣ}
    (hϖ : TauCeti.normalizedValuation F ϖ = .ofAdd 1) {n : ℕ}
    {X : symSubmodule F n} (hXint : X ∈ symLattice F n 0) (hX : X ∈ nondegSymSet F n) :
    ∃ (U : GL (Fin n) 𝒪[F]) (α : Fin n → 𝒪[F]ˣ) (ν : Fin n → ℤ),
      Monotone ν ∧ (∀ i, 0 ≤ ν i) ∧
      (U.val.map (algebraMap 𝒪[F] F))ᵀ * (X : Matrix (Fin n) (Fin n) F) *
        (U.val.map (algebraMap 𝒪[F] F)) =
      Matrix.diagonal fun i ↦ ((α i : 𝒪[F]) : F) * (ϖ : F) ^ (ν i) := by
  obtain ⟨U, α, ν, hmono, heq⟩ := exists_jordan_splitting F h2u hϖ hX
  refine ⟨U, α, ν, hmono, fun i ↦ ?_, heq⟩
  have hmem : ((U.val.map (algebraMap 𝒪[F] F))ᵀ * (X : Matrix (Fin n) (Fin n) F) *
      (U.val.map (algebraMap 𝒪[F] F))) i i ∈ 𝒪[F] := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.map_apply]
    exact Subring.sum_mem _ fun k _ ↦ Subring.mul_mem _
      (Subring.sum_mem _ fun l _ ↦ Subring.mul_mem _ (U.val l i).2
        ((symLattice_zero F n ▸ hXint) l k)) (U.val k i).2
  rw [heq, Matrix.diagonal_apply_eq, mem_integer_mul_zpow_iff hϖ] at hmem
  exact hmem

variable (F) in
/-- **Inverse congruence form of non-dyadic local Jordan splitting.** Every $X \in S_n(F)$ equals
$W^{\mathrm{T}} \mathrm{diag}(\alpha_i \varpi^{\nu_i}) W$ for some $W \in
\mathrm{GL}_n(\mathcal{O}_F)$. -/
theorem exists_jordan_splitting_eq_congr (h2u : IsUnit (2 : 𝒪[F])) {ϖ : Fˣ}
    (hϖ : TauCeti.normalizedValuation F ϖ = .ofAdd 1) {n : ℕ}
    {X : symSubmodule F n} (hX : X ∈ nondegSymSet F n) :
    ∃ (W : GL (Fin n) 𝒪[F]) (α : Fin n → 𝒪[F]ˣ) (ν : Fin n → ℤ),
      Monotone ν ∧
      X = symCongrTranspose (W.val.map (algebraMap 𝒪[F] F))
        (symDiagonal fun i ↦ ((α i : 𝒪[F]) : F) * (ϖ : F) ^ (ν i)) := by
  obtain ⟨U, α, ν, hmono, heq⟩ := exists_jordan_splitting F h2u hϖ hX
  refine ⟨U⁻¹, α, ν, hmono, ?_⟩
  ext i j; simp only [coe_symCongrTranspose, coe_symDiagonal, ← heq]
  have hL : (U⁻¹.val.map (algebraMap 𝒪[F] F))ᵀ * (U.val.map (algebraMap 𝒪[F] F))ᵀ = 1 := by
    rw [← Matrix.transpose_mul, ← mapMatrix_mul_eq]; simp
  have hR : U.val.map (algebraMap 𝒪[F] F) * U⁻¹.val.map (algebraMap 𝒪[F] F) = 1 := by
    rw [← mapMatrix_mul_eq]; simp
  have htot : (U⁻¹.val.map (algebraMap 𝒪[F] F))ᵀ *
      ((U.val.map (algebraMap 𝒪[F] F))ᵀ * (X : Matrix (Fin n) (Fin n) F) *
        U.val.map (algebraMap 𝒪[F] F)) * U⁻¹.val.map (algebraMap 𝒪[F] F) = X := by
    calc _ = ((U⁻¹.val.map (algebraMap 𝒪[F] F))ᵀ * (U.val.map (algebraMap 𝒪[F] F))ᵀ) *
            (X : Matrix (Fin n) (Fin n) F) *
            (U.val.map (algebraMap 𝒪[F] F) * U⁻¹.val.map (algebraMap 𝒪[F] F)) := by
          simp only [Matrix.mul_assoc]
      _ = X := by rw [hL, hR, Matrix.one_mul, Matrix.mul_one]
  exact (congrFun (congrFun htot i) j).symm

private theorem unit_isSquare_of_residue_eq_one (h2u : IsUnit (2 : 𝒪[F])) {u : 𝒪[F]ˣ}
    (hu : IsLocalRing.residue 𝒪[F] (u : 𝒪[F]) = 1) : IsSquare u := by
  let Z₀ : Matrix (Fin 1) (Fin 1) 𝒪[F] := Matrix.of fun _ _ ↦ (u : 𝒪[F]) - 1
  have hZ₀ : ∀ i j, Z₀ i j ∈ 𝓂[F] ^ 1 := fun _ _ ↦ by
    simp only [Z₀, Matrix.of_apply, pow_one, ← IsLocalRing.residue_eq_zero_iff, map_sub, hu,
      map_one, sub_self]
  obtain ⟨R, _, hRsq, _, _⟩ := exists_integral_matrix_sq_eq_one_add F h2u le_rfl hZ₀
  have hr : R.val 0 0 * R.val 0 0 = (u : 𝒪[F]) := by
    have h := congrFun (congrFun hRsq 0) 0
    simpa [sq, Matrix.mul_apply, Z₀] using h
  have hru : IsUnit (R.val 0 0) := by
    have hdet : R.val.det = R.val 0 0 := Matrix.det_fin_one R.val
    rw [← hdet]; exact R.det.isUnit
  exact ⟨hru.unit, Units.ext (by simpa [hru.unit_spec] using hr.symm)⟩

private theorem block22_schur_identity {R : Type*} [CommRing R] {r m : ℕ}
    (π₀ : R) (A₀ Ainv V11inv : Matrix (Fin r) (Fin r) R)
    (V12 : Matrix (Fin r) (Fin m) R) (V21 : Matrix (Fin m) (Fin r) R)
    (B₀ B₀' V22 : Matrix (Fin m) (Fin m) R)
    (hB₀ : B₀.IsSymm) (hAinv_symm : Ainvᵀ = Ainv) (hAinvA : Ainv * A₀ * Ainv = Ainv)
    (hV12 : V12 = π₀ • (-(Ainv * V11invᵀ * V21ᵀ * B₀ * V22)))
    (h22 : V12ᵀ * A₀ * V12 + V22ᵀ * (π₀ • B₀) * V22 = π₀ • B₀') :
    π₀ • (V22ᵀ * ((1 + π₀ • (B₀ * (V21 * V11inv * Ainv * V11invᵀ * V21ᵀ))) * B₀) * V22) =
      π₀ • B₀' := by
  let N : Matrix (Fin m) (Fin r) R := V21 * V11inv
  let L : Matrix (Fin r) (Fin m) R := Nᵀ * B₀ * V22
  let M : Matrix (Fin m) (Fin m) R := N * Ainv * Nᵀ
  have hC : -(Ainv * V11invᵀ * V21ᵀ * B₀ * V22) = -(Ainv * L) := by
    dsimp only [L, N]; simp only [Matrix.transpose_mul, Matrix.mul_assoc]
  have hM : V21 * V11inv * Ainv * V11invᵀ * V21ᵀ = M := by
    dsimp only [M, N]; simp only [Matrix.transpose_mul, Matrix.mul_assoc]
  have hLT : Lᵀ = V22ᵀ * B₀ * N := by
    dsimp only [L]
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hB₀.eq,
      Matrix.mul_assoc]
  have hct : (-(Ainv * L))ᵀ * A₀ * (-(Ainv * L)) = V22ᵀ * B₀ * M * B₀ * V22 := by
    rw [Matrix.transpose_neg, Matrix.transpose_mul, hAinv_symm, Matrix.neg_mul, Matrix.neg_mul,
      Matrix.mul_neg, neg_neg]
    have h1 : Lᵀ * Ainv * A₀ * (Ainv * L) = Lᵀ * (Ainv * A₀ * Ainv) * L := by
      simp only [Matrix.mul_assoc]
    rw [h1, hAinvA, hLT]
    dsimp only [L, M]; simp only [Matrix.mul_assoc]
  rw [hM, ← h22, hV12, hC, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.mul_smul, Matrix.smul_mul, hct, Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, smul_add, add_comm]
  simp only [Matrix.smul_mul, Matrix.mul_assoc]

private theorem jordan_unique_aux (h2u : IsUnit (2 : 𝒪[F])) {ϖ : Fˣ}
    (hϖ : TauCeti.normalizedValuation F ϖ = .ofAdd 1) :
    ∀ (n : ℕ) (U : GL (Fin n) 𝒪[F]) (α α' : Fin n → 𝒪[F]ˣ) (ν ν' : Fin n → ℤ),
      (U.val.map (algebraMap 𝒪[F] F))ᵀ *
        (Matrix.diagonal fun i ↦ ((α i : 𝒪[F]) : F) * (ϖ : F) ^ (ν i)) *
        (U.val.map (algebraMap 𝒪[F] F)) =
      Matrix.diagonal (fun i ↦ ((α' i : 𝒪[F]) : F) * (ϖ : F) ^ (ν' i)) →
      ∀ m : ℤ,
        (Finset.univ.filter fun i ↦ ν i = m).card = (Finset.univ.filter fun i ↦ ν' i = m).card ∧
        IsSquare ((∏ i ∈ Finset.univ.filter fun i ↦ ν i = m, α i) *
          (∏ i ∈ Finset.univ.filter fun i ↦ ν' i = m, α' i)⁻¹) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    classical
    intro U α α' ν ν' hcongr
    rcases n.eq_zero_or_pos with rfl | hn
    · intro m; simp
    have hne : (Finset.univ : Finset (Fin n)).Nonempty :=
      ⟨⟨0, hn⟩, Finset.mem_univ _⟩
    obtain ⟨i₀, _, hi₀min⟩ := Finset.univ.exists_min_image ν hne
    obtain ⟨j₀, _, hj₀min⟩ := Finset.univ.exists_min_image ν' hne
    let m₀ : ℤ := ν i₀
    let m₀' : ℤ := ν' j₀
    have hm₀_eq : m₀ = m₀' := by
      apply le_antisymm
      · have hint : ((U.val.map (algebraMap 𝒪[F] F))ᵀ *
            (((ϖ : F) ^ (-m₀)) • Matrix.diagonal fun i ↦ ((α i : 𝒪[F]) : F) * (ϖ : F) ^ (ν i)) *
            (U.val.map (algebraMap 𝒪[F] F))) j₀ j₀ ∈ 𝒪[F] := by
          simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.map_apply,
            Matrix.smul_apply,
            Matrix.diagonal_apply, smul_eq_mul]
          refine Subring.sum_mem _ fun k _ ↦ Subring.mul_mem _
            (Subring.sum_mem _ fun l _ ↦ Subring.mul_mem _ (U.val l j₀).2 ?_) (U.val k j₀).2
          split_ifs
          · have hrew : (ϖ : F) ^ (-m₀) * (((α l : 𝒪[F]) : F) * (ϖ : F) ^ (ν l)) =
                ((α l : 𝒪[F]) : F) * (ϖ : F) ^ (ν l - m₀) := by
              rw [sub_eq_add_neg, zpow_add₀ ϖ.ne_zero]; ring
            rw [hrew, mem_integer_mul_zpow_iff hϖ]; have := hi₀min l (Finset.mem_univ l); omega
          · simp
        rw [Matrix.mul_smul, Matrix.smul_mul, hcongr, Matrix.smul_apply, Matrix.diagonal_apply_eq,
          smul_eq_mul] at hint
        have hrew : (ϖ : F) ^ (-m₀) * (((α' j₀ : 𝒪[F]) : F) * (ϖ : F) ^ (ν' j₀)) =
            ((α' j₀ : 𝒪[F]) : F) * (ϖ : F) ^ (m₀' - m₀) := by
          rw [sub_eq_add_neg, zpow_add₀ ϖ.ne_zero]; ring
        rw [hrew, mem_integer_mul_zpow_iff hϖ] at hint; omega
      · have hinv : (U⁻¹.val.map (algebraMap 𝒪[F] F))ᵀ *
            (Matrix.diagonal fun i ↦ ((α' i : 𝒪[F]) : F) * (ϖ : F) ^ (ν' i)) *
            (U⁻¹.val.map (algebraMap 𝒪[F] F)) =
            Matrix.diagonal fun i ↦ ((α i : 𝒪[F]) : F) * (ϖ : F) ^ (ν i) := by
          rw [← hcongr]
          have hL : (U⁻¹.val.map (algebraMap 𝒪[F] F))ᵀ *
              (U.val.map (algebraMap 𝒪[F] F))ᵀ = 1 := by
            rw [← Matrix.transpose_mul, ← mapMatrix_mul_eq]; simp
          have hR : U.val.map (algebraMap 𝒪[F] F) * U⁻¹.val.map (algebraMap 𝒪[F] F) = 1 := by
            rw [← mapMatrix_mul_eq]; simp
          calc (U⁻¹.val.map (algebraMap 𝒪[F] F))ᵀ *
                ((U.val.map (algebraMap 𝒪[F] F))ᵀ *
                  (Matrix.diagonal fun i ↦ ((α i : 𝒪[F]) : F) * (ϖ : F) ^ (ν i)) *
                  (U.val.map (algebraMap 𝒪[F] F))) *
                (U⁻¹.val.map (algebraMap 𝒪[F] F))
              = ((U⁻¹.val.map (algebraMap 𝒪[F] F))ᵀ * (U.val.map (algebraMap 𝒪[F] F))ᵀ) *
                (Matrix.diagonal fun i ↦ ((α i : 𝒪[F]) : F) * (ϖ : F) ^ (ν i)) *
                (U.val.map (algebraMap 𝒪[F] F) * U⁻¹.val.map (algebraMap 𝒪[F] F)) := by
                simp only [Matrix.mul_assoc]
            _ = Matrix.diagonal fun i ↦ ((α i : 𝒪[F]) : F) * (ϖ : F) ^ (ν i) := by
                rw [hL, hR, Matrix.one_mul, Matrix.mul_one]
        have hint : ((U⁻¹.val.map (algebraMap 𝒪[F] F))ᵀ *
            (((ϖ : F) ^ (-m₀')) •
              Matrix.diagonal fun i ↦ ((α' i : 𝒪[F]) : F) * (ϖ : F) ^ (ν' i)) *
            (U⁻¹.val.map (algebraMap 𝒪[F] F))) i₀ i₀ ∈ 𝒪[F] := by
          simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.map_apply,
            Matrix.smul_apply,
            Matrix.diagonal_apply, smul_eq_mul]
          refine Subring.sum_mem _ fun k _ ↦ Subring.mul_mem _
            (Subring.sum_mem _ fun l _ ↦ Subring.mul_mem _ (U⁻¹.val l i₀).2 ?_) (U⁻¹.val k i₀).2
          split_ifs
          · have hrew : (ϖ : F) ^ (-m₀') * (((α' l : 𝒪[F]) : F) * (ϖ : F) ^ (ν' l)) =
                ((α' l : 𝒪[F]) : F) * (ϖ : F) ^ (ν' l - m₀') := by
              rw [sub_eq_add_neg, zpow_add₀ ϖ.ne_zero]; ring
            rw [hrew, mem_integer_mul_zpow_iff hϖ]; have := hj₀min l (Finset.mem_univ l); omega
          · simp
        rw [Matrix.mul_smul, Matrix.smul_mul, hinv, Matrix.smul_apply, Matrix.diagonal_apply_eq,
          smul_eq_mul] at hint
        have hrew : (ϖ : F) ^ (-m₀') * (((α i₀ : 𝒪[F]) : F) * (ϖ : F) ^ (ν i₀)) =
            ((α i₀ : 𝒪[F]) : F) * (ϖ : F) ^ (m₀ - m₀') := by
          rw [sub_eq_add_neg, zpow_add₀ ϖ.ne_zero]; ring
        rw [hrew, mem_integer_mul_zpow_iff hϖ] at hint; omega
    let σ : Equiv.Perm (Fin n) := Tuple.sort ν
    let τ : Equiv.Perm (Fin n) := Tuple.sort ν'
    let μ : Fin n → ℤ := fun i ↦ ν (σ i) - m₀
    let μ' : Fin n → ℤ := fun i ↦ ν' (τ i) - m₀
    let β : Fin n → 𝒪[F]ˣ := fun i ↦ α (σ i)
    let β' : Fin n → 𝒪[F]ˣ := fun i ↦ α' (τ i)
    have hμmono : Monotone μ := fun a b hab ↦ sub_le_sub_right (Tuple.monotone_sort ν hab) m₀
    have hμ'mono : Monotone μ' := fun a b hab ↦ sub_le_sub_right (Tuple.monotone_sort ν' hab) m₀
    have hμnonneg : ∀ i, 0 ≤ μ i := fun i ↦ by
      dsimp [μ, m₀]; have := hi₀min (σ i) (Finset.mem_univ _); omega
    have hμ'nonneg : ∀ i, 0 ≤ μ' i := fun i ↦ by
      dsimp [μ']; rw [hm₀_eq]; dsimp [m₀']; have := hj₀min (τ i) (Finset.mem_univ _); omega
    let Pσ : GL (Fin n) 𝒪[F] := Matrix.GeneralLinearGroup.mk'' ((σ⁻¹).permMatrix 𝒪[F]) (by
      rw [Matrix.det_permutation]; exact (Equiv.Perm.sign σ⁻¹).isUnit.map (Int.castRingHom 𝒪[F]))
    let Pτ : GL (Fin n) 𝒪[F] := Matrix.GeneralLinearGroup.mk'' ((τ⁻¹).permMatrix 𝒪[F]) (by
      rw [Matrix.det_permutation]; exact (Equiv.Perm.sign τ⁻¹).isUnit.map (Int.castRingHom 𝒪[F]))
    let V : GL (Fin n) 𝒪[F] := Pσ⁻¹ * U * Pτ
    have hperm_diag : ∀ (π : Equiv.Perm (Fin n)) (d : Fin n → F),
        ((π⁻¹).permMatrix F)ᵀ * Matrix.diagonal d * (π⁻¹).permMatrix F =
          Matrix.diagonal (d ∘ π) := by
      intro π d; ext i j
      rw [Matrix.transpose_permMatrix, inv_inv]
      by_cases hij : i = j <;> simp [Matrix.mul_apply, Matrix.diagonal_apply,
        Equiv.symm_apply_eq, hij]
    have hVcongr : (V.val.map (algebraMap 𝒪[F] F))ᵀ *
        (Matrix.diagonal fun i ↦ ((β i : 𝒪[F]) : F) * (ϖ : F) ^ (μ i)) *
        (V.val.map (algebraMap 𝒪[F] F)) =
        Matrix.diagonal fun i ↦ ((β' i : 𝒪[F]) : F) * (ϖ : F) ^ (μ' i) := by
      let Qσ := (σ⁻¹).permMatrix F
      let Qτ := (τ⁻¹).permMatrix F
      have hVmap : V.val.map (algebraMap 𝒪[F] F) =
          Qσᵀ * (U.val.map (algebraMap 𝒪[F] F)) * Qτ := by
        have hPσinv : Pσ⁻¹.val.map (algebraMap 𝒪[F] F) = Qσᵀ := by
          have h2 : Pσ.val.map (algebraMap 𝒪[F] F) * Pσ⁻¹.val.map (algebraMap 𝒪[F] F) = 1 := by
            rw [← mapMatrix_mul_eq]; simp
          have hPσm : Pσ.val.map (algebraMap 𝒪[F] F) = Qσ := by
            ext a b; simp [Pσ, Qσ, Equiv.Perm.permMatrix]
          calc Pσ⁻¹.val.map (algebraMap 𝒪[F] F)
              = Qσᵀ * (Qσ * Pσ⁻¹.val.map (algebraMap 𝒪[F] F)) := by
                dsimp [Qσ]
                rw [← Matrix.mul_assoc, Matrix.transpose_permMatrix, ← Matrix.permMatrix_mul,
                  mul_inv_cancel, Matrix.permMatrix_one, Matrix.one_mul]
            _ = Qσᵀ := by rw [← hPσm, h2, Matrix.mul_one]
        have hPτm : Pτ.val.map (algebraMap 𝒪[F] F) = Qτ := by
          ext a b; simp [Pτ, Qτ, Equiv.Perm.permMatrix]
        change (Pσ⁻¹.val * U.val * Pτ.val).map (algebraMap 𝒪[F] F) = _
        rw [mapMatrix_mul_eq, mapMatrix_mul_eq, hPσinv, hPτm]
      have hscale : Matrix.diagonal (fun i ↦ ((β i : 𝒪[F]) : F) * (ϖ : F) ^ (μ i)) =
          ((ϖ : F) ^ (-m₀)) • (Qσᵀ *
            (Matrix.diagonal fun i ↦ ((α i : 𝒪[F]) : F) * (ϖ : F) ^ (ν i)) * Qσ) := by
        dsimp [Qσ]; rw [hperm_diag]; ext i j
        simp only [Matrix.smul_apply, Matrix.diagonal_apply, smul_eq_mul, Function.comp_apply]
        split_ifs
        · simp only [β, μ, sub_eq_add_neg, zpow_add₀ ϖ.ne_zero]; ring
        · simp
      have hscale' : Matrix.diagonal (fun i ↦ ((β' i : 𝒪[F]) : F) * (ϖ : F) ^ (μ' i)) =
          ((ϖ : F) ^ (-m₀)) • (Qτᵀ *
            (Matrix.diagonal fun i ↦ ((α' i : 𝒪[F]) : F) * (ϖ : F) ^ (ν' i)) * Qτ) := by
        dsimp [Qτ]; rw [hperm_diag]; ext i j
        simp only [Matrix.smul_apply, Matrix.diagonal_apply, smul_eq_mul, Function.comp_apply]
        split_ifs
        · simp only [β', μ', sub_eq_add_neg, zpow_add₀ ϖ.ne_zero]; ring
        · simp
      rw [hVmap, hscale, hscale', Matrix.transpose_mul, Matrix.transpose_mul,
        Matrix.transpose_transpose, Matrix.mul_smul, Matrix.smul_mul, ← hcongr]
      have hQσ : ∀ M : Matrix (Fin n) (Fin n) F, Qσ * (Qσᵀ * M) = M := fun M ↦ by
        rw [← Matrix.mul_assoc]
        have h1 : Qσ * Qσᵀ = 1 := by
          dsimp [Qσ]
          rw [Matrix.transpose_permMatrix, ← Matrix.permMatrix_mul, inv_mul_cancel,
            Matrix.permMatrix_one]
        rw [h1, Matrix.one_mul]
      congr 1; simp only [Matrix.mul_assoc, hQσ]
    obtain ⟨π₀, hπ₀irr, hπ₀val⟩ := (TauCeti.isUniformizer_iff_exists_irreducible F ϖ).mp
      ((TauCeti.isUniformizer_def ϖ).mpr hϖ)
    have hπ₀alg : (algebraMap 𝒪[F] F) π₀ = (ϖ : F) := hπ₀val
    have hπ₀mem : π₀ ∈ 𝓂[F] := by
      rw [hπ₀irr.maximalIdeal_eq]; exact Ideal.subset_span (Set.mem_singleton π₀)
    let D₀ : Matrix (Fin n) (Fin n) 𝒪[F] :=
      Matrix.diagonal fun i ↦ (β i : 𝒪[F]) * π₀ ^ (μ i).toNat
    let D₀' : Matrix (Fin n) (Fin n) 𝒪[F] :=
      Matrix.diagonal fun i ↦ (β' i : 𝒪[F]) * π₀ ^ (μ' i).toNat
    have hD₀eq : V.valᵀ * D₀ * V.val = D₀' := by
      have hDmap : D₀.map (algebraMap 𝒪[F] F) =
          Matrix.diagonal fun k ↦ ((β k : 𝒪[F]) : F) * (ϖ : F) ^ (μ k) := by
        ext a b; simp only [D₀, Matrix.map_apply, Matrix.diagonal_apply]
        split_ifs
        · rw [map_mul, map_pow, hπ₀alg, ← zpow_natCast, Int.toNat_of_nonneg (hμnonneg a)]; rfl
        · simp
      have hD'map : D₀'.map (algebraMap 𝒪[F] F) =
          Matrix.diagonal fun k ↦ ((β' k : 𝒪[F]) : F) * (ϖ : F) ^ (μ' k) := by
        ext a b; simp only [D₀', Matrix.map_apply, Matrix.diagonal_apply]
        split_ifs
        · rw [map_mul, map_pow, hπ₀alg, ← zpow_natCast, Int.toNat_of_nonneg (hμ'nonneg a)]; rfl
        · simp
      have hM : (V.valᵀ * D₀ * V.val).map (algebraMap 𝒪[F] F) =
          D₀'.map (algebraMap 𝒪[F] F) := by
        rw [mapMatrix_mul_eq, mapMatrix_mul_eq, Matrix.transpose_map, hDmap, hD'map]
        exact hVcongr
      ext i j : 1; apply Subtype.val_injective
      exact congrFun (congrFun hM i) j
    let r : ℕ := (Finset.univ.filter fun i ↦ μ i = 0).card
    let r' : ℕ := (Finset.univ.filter fun i ↦ μ' i = 0).card
    have hzero_prefix : ∀ (f : Fin n → ℤ), Monotone f → (∀ i, 0 ≤ f i) →
        ∀ i : Fin n, f i = 0 ↔ i.val < (Finset.univ.filter fun j ↦ f j = 0).card := by
      intro f hfmono hfnn
      let k := (Finset.univ.filter fun j ↦ f j = 0).card
      have hmem : ∀ a b : Fin n, f b = 0 → a ≤ b → f a = 0 := fun a b hb hab ↦
        le_antisymm (hb ▸ hfmono hab) (hfnn a)
      have hS : Finset.univ.filter (fun i ↦ f i = 0) =
          Finset.univ.filter (fun i : Fin n ↦ i.val < k) := by
        by_contra hneS
        have hcardeq : (Finset.univ.filter fun i : Fin n ↦ i.val < k).card = k := by
          have hkle : k ≤ n := by
            simpa [k] using Finset.card_le_univ (Finset.univ.filter fun i ↦ f i = 0)
          trans (Finset.range k).card
          · refine Finset.card_bij (fun i _ ↦ i.val)
              (fun i hi ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hi).2)
              (fun _ _ _ _ h ↦ Fin.ext h)
              (fun m hm ↦ ⟨⟨m, lt_of_lt_of_le (Finset.mem_range.mp hm) hkle⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hm⟩, rfl⟩)
          · exact Finset.card_range k
        have hnot_sub : ¬ (Finset.univ.filter (fun i ↦ f i = 0) ⊆
            Finset.univ.filter (fun i : Fin n ↦ i.val < k)) :=
          fun hsub ↦ hneS (Finset.eq_of_subset_of_card_le hsub (by simp [k, hcardeq]))
        obtain ⟨b, hb1, hb2⟩ := Finset.not_subset.mp hnot_sub
        have hbk : k ≤ b.val := by simpa using hb2
        have hsub2 : Finset.univ.filter (fun i : Fin n ↦ i.val < k) ⊂
            Finset.univ.filter (fun i ↦ f i = 0) :=
          Finset.ssubset_iff_subset_ne.mpr ⟨fun a ha ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            hmem a b (Finset.mem_filter.mp hb1).2
              (le_of_lt (Fin.lt_def.mpr (lt_of_lt_of_le (Finset.mem_filter.mp ha).2 hbk)))⟩,
            Ne.symm hneS⟩
        have := Finset.card_lt_card hsub2; omega
      intro i; have := Finset.ext_iff.mp hS i; simpa [k] using this
    have hμ0_iff : ∀ i : Fin n, μ i = 0 ↔ i.val < r := hzero_prefix μ hμmono hμnonneg
    have hμ'0_iff : ∀ i : Fin n, μ' i = 0 ↔ i.val < r' := hzero_prefix μ' hμ'mono hμ'nonneg
    have hr_pos : 0 < r := Finset.card_pos.mpr ⟨σ.symm i₀, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, by simp [μ, m₀]⟩⟩
    have hr_le : r ≤ n := by simpa using Finset.card_le_univ (Finset.univ.filter fun i ↦ μ i = 0)
    have hr'_le : r' ≤ n := by
      simpa using Finset.card_le_univ (Finset.univ.filter fun i ↦ μ' i = 0)
    have hrr' : r = r' := by
      let _ : Fintype 𝓀[F] := Fintype.ofFinite 𝓀[F]
      let res := IsLocalRing.residue 𝒪[F]
      let Mbar := D₀.map res
      let Mbar' := D₀'.map res
      let Vbar := V.val.map res
      have hres_eq : Vbarᵀ * Mbar * Vbar = Mbar' := by
        have h := congrArg (RingHom.mapMatrix res) hD₀eq
        simpa [RingHom.mapMatrix_apply, mapMatrix_mul_eq, Matrix.transpose_map, Vbar, Mbar,
          Mbar'] using h
      have hVbar_unit : IsUnit Vbar := by
        rw [Matrix.isUnit_iff_isUnit_det]
        have hdet : Vbar.det = res V.val.det := by
          rw [RingHom.map_det]; rfl
        rw [hdet]; exact V.det.isUnit.map res
      have hker : ∀ v : Fin n → 𝓀[F], Mbar' *ᵥ v = 0 ↔ Mbar *ᵥ (Vbar *ᵥ v) = 0 := fun v ↦ by
        rw [← hres_eq, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
        constructor
        · intro h
          have hVT : IsUnit Vbarᵀ := by
            rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_transpose]
            exact (Matrix.isUnit_iff_isUnit_det _).mp hVbar_unit
          let _ : Invertible Vbarᵀ := hVT.invertible
          have h2 := congrArg (⅟Vbarᵀ *ᵥ ·) h
          simpa [Matrix.mulVec_mulVec] using h2
        · intro h; rw [h, Matrix.mulVec_zero]
      let eKer : {v : Fin n → 𝓀[F] // Mbar' *ᵥ v = 0} ≃ {w : Fin n → 𝓀[F] // Mbar *ᵥ w = 0} :=
        let _ : Invertible Vbar := hVbar_unit.invertible
        { toFun := fun v ↦ ⟨Vbar *ᵥ v.1, (hker v.1).mp v.2⟩
          invFun := fun w ↦
            ⟨⅟Vbar *ᵥ w.1, (hker _).mpr (by simpa [Matrix.mulVec_mulVec] using w.2)⟩
          left_inv := fun v ↦ Subtype.ext (by simp [Matrix.mulVec_mulVec])
          right_inv := fun w ↦ Subtype.ext (by simp [Matrix.mulVec_mulVec]) }
      have hcard_ker : ∀ (μf : Fin n → ℤ) (βf : Fin n → 𝒪[F]ˣ) (k : ℕ),
          (∀ i, 0 ≤ μf i) → (∀ i : Fin n, μf i = 0 ↔ i.val < k) → k ≤ n →
          Fintype.card {v : Fin n → 𝓀[F] //
            ((Matrix.diagonal fun i ↦ (βf i : 𝒪[F]) * π₀ ^ (μf i).toNat).map res) *ᵥ v = 0} =
          Fintype.card 𝓀[F] ^ (n - k) := by
        intro μf βf k hnn hiff hk
        have hdiag_res : (Matrix.diagonal fun i ↦ (βf i : 𝒪[F]) * π₀ ^ (μf i).toNat).map res =
            Matrix.diagonal fun i ↦ if i.val < k then res (βf i : 𝒪[F]) else 0 := by
          ext a b; simp only [Matrix.map_apply, Matrix.diagonal_apply]
          split_ifs with h1 h2
          · subst h1; have h0 := (hiff a).mpr h2; simp [h0]
          · subst h1
            have hpos : 0 < (μf a).toNat := by
              have hne0 : μf a ≠ 0 := fun h0 ↦ h2 ((hiff a).mp h0)
              have := hnn a; omega
            rw [map_mul, map_pow, (IsLocalRing.residue_eq_zero_iff π₀).mpr hπ₀mem,
              zero_pow hpos.ne', mul_zero]
          · simp
        rw [hdiag_res]
        let e : {v : Fin n → 𝓀[F] // (Matrix.diagonal fun i ↦
            if i.val < k then res (βf i : 𝒪[F]) else 0) *ᵥ v = 0} ≃ (Fin (n - k) → 𝓀[F]) :=
          { toFun := fun v j ↦ v.1 ⟨k + j.val, by omega⟩
            invFun := fun u ↦ ⟨fun i ↦ if h : i.val < k then 0 else u ⟨i.val - k, by omega⟩, by
              ext i; simp only [Matrix.mulVec_diagonal, Pi.zero_apply]
              split_ifs <;> simp⟩
            left_inv := fun v ↦ Subtype.ext (funext fun i ↦ by
              by_cases hi : i.val < k
              · simp only [hi, ↓reduceDIte]
                have hvi := congrFun v.2 i
                simp only [Matrix.mulVec_diagonal, hi, ↓reduceIte, Pi.zero_apply] at hvi
                exact ((mul_eq_zero.mp hvi).resolve_left ((βf i).isUnit.map res).ne_zero).symm
              · simp only [hi, ↓reduceDIte]
                exact congrArg v.1 (Fin.ext (by dsimp; omega)))
            right_inv := fun u ↦ funext fun j ↦ by
              have hnot : ¬ k + j.val < k := by omega
              simp [hnot] }
        rw [Fintype.card_congr e, Fintype.card_fun, Fintype.card_fin]
      have hpoweq : Fintype.card 𝓀[F] ^ (n - r') = Fintype.card 𝓀[F] ^ (n - r) := by
        rw [← hcard_ker μ' β' r' hμ'nonneg hμ'0_iff hr'_le,
          ← hcard_ker μ β r hμnonneg hμ0_iff hr_le]
        exact Fintype.card_congr eKer
      have hqgt1 : 1 < Fintype.card 𝓀[F] := Fintype.one_lt_card
      have hsubeq : n - r' = n - r := Nat.pow_right_injective hqgt1 hpoweq
      omega
    rw [← hrr'] at hμ'0_iff
    let eSplit : Fin r ⊕ Fin (n - r) ≃ Fin n :=
      finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hr_le))
    let Vb := V.val.submatrix eSplit eSplit
    let V11 : Matrix (Fin r) (Fin r) 𝒪[F] := Vb.toBlocks₁₁
    let V12 : Matrix (Fin r) (Fin (n - r)) 𝒪[F] := Vb.toBlocks₁₂
    let V21 : Matrix (Fin (n - r)) (Fin r) 𝒪[F] := Vb.toBlocks₂₁
    let V22 : Matrix (Fin (n - r)) (Fin (n - r)) 𝒪[F] := Vb.toBlocks₂₂
    let A₀ : Matrix (Fin r) (Fin r) 𝒪[F] := Matrix.diagonal fun i ↦ (β (eSplit (.inl i)) : 𝒪[F])
    let A₀' : Matrix (Fin r) (Fin r) 𝒪[F] := Matrix.diagonal fun i ↦ (β' (eSplit (.inl i)) : 𝒪[F])
    let B₀ : Matrix (Fin (n - r)) (Fin (n - r)) 𝒪[F] := Matrix.diagonal fun i ↦
      (β (eSplit (.inr i)) : 𝒪[F]) * π₀ ^ ((μ (eSplit (.inr i))).toNat - 1)
    let B₀' : Matrix (Fin (n - r)) (Fin (n - r)) 𝒪[F] := Matrix.diagonal fun i ↦
      (β' (eSplit (.inr i)) : 𝒪[F]) * π₀ ^ ((μ' (eSplit (.inr i))).toNat - 1)
    have hDblk : D₀.submatrix eSplit eSplit = Matrix.fromBlocks A₀ 0 0 (π₀ • B₀) := by
      ext i j; rcases i with i | i <;> rcases j with j | j
      · simp only [D₀, A₀, Matrix.submatrix_apply, Matrix.fromBlocks_apply₁₁,
          Matrix.diagonal_apply, Equiv.apply_eq_iff_eq, Sum.inl.injEq]
        split_ifs with h1
        · subst h1
          have h0 : μ (eSplit (.inl i)) = 0 := (hμ0_iff _).mpr (by simp [eSplit, finSumFinEquiv])
          simp [h0]
        · rfl
      · simp [D₀, eSplit.injective.ne Sum.inl_ne_inr]
      · simp [D₀, eSplit.injective.ne Sum.inr_ne_inl]
      · simp only [D₀, B₀, Matrix.submatrix_apply, Matrix.fromBlocks_apply₂₂, Matrix.smul_apply,
          Matrix.diagonal_apply, smul_eq_mul, Equiv.apply_eq_iff_eq, Sum.inr.injEq]
        split_ifs with h1
        · subst h1
          have hpos : 1 ≤ (μ (eSplit (.inr i))).toNat := by
            have hne0 : μ (eSplit (.inr i)) ≠ 0 := fun h0 ↦ by
              have hlt := (hμ0_iff _).mp h0; simp [eSplit, finSumFinEquiv] at hlt
            have := hμnonneg (eSplit (.inr i)); omega
          rw [mul_left_comm, ← pow_succ', Nat.sub_add_cancel hpos]
        · simp
    have hD'blk : D₀'.submatrix eSplit eSplit = Matrix.fromBlocks A₀' 0 0 (π₀ • B₀') := by
      ext i j; rcases i with i | i <;> rcases j with j | j
      · simp only [D₀', A₀', Matrix.submatrix_apply, Matrix.fromBlocks_apply₁₁,
          Matrix.diagonal_apply, Equiv.apply_eq_iff_eq, Sum.inl.injEq]
        split_ifs with h1
        · subst h1
          have h0 : μ' (eSplit (.inl i)) = 0 :=
            (hμ'0_iff _).mpr (by simp [eSplit, finSumFinEquiv])
          simp [h0]
        · rfl
      · simp [D₀', eSplit.injective.ne Sum.inl_ne_inr]
      · simp [D₀', eSplit.injective.ne Sum.inr_ne_inl]
      · simp only [D₀', B₀', Matrix.submatrix_apply, Matrix.fromBlocks_apply₂₂, Matrix.smul_apply,
          Matrix.diagonal_apply, smul_eq_mul, Equiv.apply_eq_iff_eq, Sum.inr.injEq]
        split_ifs with h1
        · subst h1
          have hpos : 1 ≤ (μ' (eSplit (.inr i))).toNat := by
            have hne0 : μ' (eSplit (.inr i)) ≠ 0 := fun h0 ↦ by
              have hlt := (hμ'0_iff _).mp h0; simp [eSplit, finSumFinEquiv] at hlt
            have := hμ'nonneg (eSplit (.inr i)); omega
          rw [mul_left_comm, ← pow_succ', Nat.sub_add_cancel hpos]
        · simp
    have hblk_eq : Vbᵀ * Matrix.fromBlocks A₀ 0 0 (π₀ • B₀) * Vb =
        Matrix.fromBlocks A₀' 0 0 (π₀ • B₀') := by
      rw [← hDblk, ← hD'blk, ← hD₀eq]
      dsimp only [Vb]
      rw [Matrix.transpose_submatrix, Matrix.submatrix_mul_equiv _ _ _ eSplit _,
        Matrix.submatrix_mul_equiv _ _ _ eSplit _]
    have hVb : Vb = Matrix.fromBlocks V11 V12 V21 V22 := (Matrix.fromBlocks_toBlocks Vb).symm
    rw [hVb, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply,
      Matrix.fromBlocks_multiply] at hblk_eq
    have h11 : V11ᵀ * A₀ * V11 + V21ᵀ * (π₀ • B₀) * V21 = A₀' := by
      have := congrArg Matrix.toBlocks₁₁ hblk_eq
      simpa [Matrix.mul_assoc] using this
    have h12 : V11ᵀ * A₀ * V12 + V21ᵀ * (π₀ • B₀) * V22 = 0 := by
      have := congrArg Matrix.toBlocks₁₂ hblk_eq
      simpa [Matrix.mul_assoc] using this
    have h22 : V12ᵀ * A₀ * V12 + V22ᵀ * (π₀ • B₀) * V22 = π₀ • B₀' := by
      have := congrArg Matrix.toBlocks₂₂ hblk_eq
      simpa [Matrix.mul_assoc] using this
    have hA₀unit : IsUnit A₀ := by
      rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_diagonal]
      exact Finset.prod_induction _ IsUnit (fun _ _ ↦ IsUnit.mul) isUnit_one
        fun i _ ↦ (β _).isUnit
    have hA₀'unit : IsUnit A₀' := by
      rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_diagonal]
      exact Finset.prod_induction _ IsUnit (fun _ _ ↦ IsUnit.mul) isUnit_one
        fun i _ ↦ (β' _).isUnit
    have hres11_lem : (V11.map (IsLocalRing.residue 𝒪[F]))ᵀ *
        (A₀.map (IsLocalRing.residue 𝒪[F])) * (V11.map (IsLocalRing.residue 𝒪[F])) =
        A₀'.map (IsLocalRing.residue 𝒪[F]) := by
      let res := IsLocalRing.residue 𝒪[F]
      have hπ0 : res π₀ = 0 := (IsLocalRing.residue_eq_zero_iff π₀).mpr hπ₀mem
      have h0term : (V21ᵀ * (π₀ • B₀) * V21).map res = 0 := by
        ext a b; simp [Matrix.mul_apply, hπ0]
      have h := congrArg (RingHom.mapMatrix res) h11
      rw [map_add, RingHom.mapMatrix_apply, RingHom.mapMatrix_apply, RingHom.mapMatrix_apply,
        h0term, add_zero, mapMatrix_mul_eq, mapMatrix_mul_eq, Matrix.transpose_map] at h
      exact h
    have hV11unit : IsUnit V11 := by
      rw [Matrix.isUnit_iff_isUnit_det, ← IsLocalRing.notMem_maximalIdeal]; intro hdet
      let res := IsLocalRing.residue 𝒪[F]
      have hdeteq := congrArg Matrix.det hres11_lem
      rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose] at hdeteq
      have h0 : (V11.map res).det = 0 := by
        rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]
        exact (IsLocalRing.residue_eq_zero_iff _).mpr hdet
      rw [h0, zero_mul, mul_zero] at hdeteq
      have hne0 : (A₀'.map res).det ≠ 0 := by
        rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]
        exact ((Matrix.isUnit_iff_isUnit_det _).mp hA₀'unit |>.map res).ne_zero
      exact hne0 hdeteq.symm
    have hsq0 : IsSquare ((∏ i : Fin r, β (eSplit (.inl i))) *
        (∏ i : Fin r, β' (eSplit (.inl i)))⁻¹) := by
      let res := IsLocalRing.residue 𝒪[F]
      have hdeteq := congrArg Matrix.det hres11_lem
      rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, ← RingHom.mapMatrix_apply,
        ← RingHom.map_det, ← RingHom.mapMatrix_apply, ← RingHom.map_det,
        ← RingHom.mapMatrix_apply, ← RingHom.map_det] at hdeteq
      dsimp only [A₀, A₀'] at hdeteq
      rw [Matrix.det_diagonal, Matrix.det_diagonal] at hdeteq
      let u1 : 𝒪[F]ˣ := ∏ i : Fin r, β (eSplit (.inl i))
      let u2 : 𝒪[F]ˣ := ∏ i : Fin r, β' (eSplit (.inl i))
      let v11 : 𝒪[F]ˣ := ((Matrix.isUnit_iff_isUnit_det _).mp hV11unit).unit
      have hv11_val : (v11 : 𝒪[F]) = V11.det :=
        ((Matrix.isUnit_iff_isUnit_det _).mp hV11unit).unit_spec
      have hres_u : res ((u1 * u2⁻¹ * v11 ^ 2 : 𝒪[F]ˣ) : 𝒪[F]) = 1 := by
        simp only [Units.val_mul, Units.val_pow_eq_pow_val, map_mul, map_pow, hv11_val]
        have hu1 : (u1 : 𝒪[F]) = ∏ i : Fin r, (β (eSplit (.inl i)) : 𝒪[F]) :=
          map_prod (Units.coeHom 𝒪[F]) _ _
        have hu2 : (u2 : 𝒪[F]) = ∏ i : Fin r, (β' (eSplit (.inl i)) : 𝒪[F]) :=
          map_prod (Units.coeHom 𝒪[F]) _ _
        have hdeteq' : res (v11 : 𝒪[F]) ^ 2 * res (u1 : 𝒪[F]) = res (u2 : 𝒪[F]) := by
          rw [hv11_val, hu1, hu2]; linear_combination hdeteq
        have hu2inv : res (u2 : 𝒪[F]) * res ((u2⁻¹ : 𝒪[F]ˣ) : 𝒪[F]) = 1 := by
          rw [← map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, map_one]
        calc res (u1 : 𝒪[F]) * res ((u2⁻¹ : 𝒪[F]ˣ) : 𝒪[F]) * res (v11 : 𝒪[F]) ^ 2
            = (res (v11 : 𝒪[F]) ^ 2 * res (u1 : 𝒪[F])) * res ((u2⁻¹ : 𝒪[F]ˣ) : 𝒪[F]) := by ring
          _ = res (u2 : 𝒪[F]) * res ((u2⁻¹ : 𝒪[F]ˣ) : 𝒪[F]) := by rw [hdeteq']
          _ = 1 := hu2inv
      obtain ⟨w, hw⟩ := unit_isSquare_of_residue_eq_one h2u hres_u
      refine ⟨w * v11⁻¹, ?_⟩
      calc u1 * u2⁻¹ = (u1 * u2⁻¹ * v11 ^ 2) * (v11⁻¹ * v11⁻¹) := by group
        _ = (w * w) * (v11⁻¹ * v11⁻¹) := by rw [hw]
        _ = (w * v11⁻¹) * (w * v11⁻¹) := mul_mul_mul_comm w w v11⁻¹ v11⁻¹
    obtain ⟨gA₀, hgA₀⟩ : ∃ g : GL (Fin r) 𝒪[F], g.val = A₀ :=
      ⟨hA₀unit.unit, hA₀unit.unit_spec⟩
    obtain ⟨gV11, hgV11⟩ : ∃ g : GL (Fin r) 𝒪[F], g.val = V11 :=
      ⟨hV11unit.unit, hV11unit.unit_spec⟩
    let C : Matrix (Fin r) (Fin (n - r)) 𝒪[F] := -(gA₀⁻¹.val * gV11⁻¹.valᵀ * V21ᵀ * B₀ * V22)
    have hV12 : V12 = π₀ • C := by
      have hmul := congrArg (gA₀⁻¹.val * gV11⁻¹.valᵀ * ·) h12
      have hL : gA₀⁻¹.val * gV11⁻¹.valᵀ * (V11ᵀ * A₀ * V12) = V12 := by
        rw [← hgA₀, ← hgV11]
        have h1 : gV11⁻¹.valᵀ * gV11.valᵀ = 1 := by rw [← Matrix.transpose_mul]; simp
        have h2 : gA₀⁻¹.val * gA₀.val = 1 := by simp
        calc gA₀⁻¹.val * gV11⁻¹.valᵀ * (gV11.valᵀ * gA₀.val * V12)
            = gA₀⁻¹.val * ((gV11⁻¹.valᵀ * gV11.valᵀ) * gA₀.val * V12) := by
              simp only [Matrix.mul_assoc]
          _ = (gA₀⁻¹.val * gA₀.val) * V12 := by rw [h1, Matrix.one_mul, Matrix.mul_assoc]
          _ = V12 := by rw [h2, Matrix.one_mul]
      rw [Matrix.mul_add, hL, Matrix.mul_zero, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul]
        at hmul
      have hneg := eq_neg_of_add_eq_zero_left hmul
      simpa [C, Matrix.mul_assoc, smul_neg] using hneg
    have hV22unit : IsUnit V22 := by
      rw [Matrix.isUnit_iff_isUnit_det, ← IsLocalRing.notMem_maximalIdeal]; intro hdet
      let res := IsLocalRing.residue 𝒪[F]
      have hVbdet : IsUnit Vb.det := by
        rw [Matrix.det_submatrix_equiv_self]; exact V.det.isUnit
      have hπ0 : res π₀ = 0 := (IsLocalRing.residue_eq_zero_iff π₀).mpr hπ₀mem
      have hV12res : V12.map res = 0 := by
        rw [hV12]; ext a b; simp [hπ0]
      have hresdet : res Vb.det = (V11.map res).det * (V22.map res).det := by
        rw [RingHom.map_det, RingHom.mapMatrix_apply, hVb]
        have hmapblk : (Matrix.fromBlocks V11 V12 V21 V22).map res =
            Matrix.fromBlocks (V11.map res) (V12.map res) (V21.map res) (V22.map res) := by
          ext i j; rcases i with i | i <;> rcases j with j | j <;> rfl
        rw [hmapblk, hV12res, Matrix.det_fromBlocks_zero₁₂]
      have h0 : (V22.map res).det = 0 := by
        rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]
        exact (IsLocalRing.residue_eq_zero_iff _).mpr hdet
      rw [h0, mul_zero] at hresdet
      exact (hVbdet.map res).ne_zero hresdet
    let M : Matrix (Fin (n - r)) (Fin (n - r)) 𝒪[F] :=
      V21 * gV11⁻¹.val * gA₀⁻¹.val * gV11⁻¹.valᵀ * V21ᵀ
    have hMsymm : M.IsSymm := by
      have hgA₀inv_symm : gA₀⁻¹.val.IsSymm := by
        have hA₀symm : gA₀.val.IsSymm := by rw [hgA₀]; exact Matrix.isSymm_diagonal _
        rw [Matrix.IsSymm]
        calc gA₀⁻¹.valᵀ = gA₀⁻¹.valᵀ * (gA₀.valᵀ * gA₀⁻¹.val) := by
              rw [hA₀symm.eq, Units.mul_inv, Matrix.mul_one]
          _ = (gA₀⁻¹.valᵀ * gA₀.valᵀ) * gA₀⁻¹.val := by rw [Matrix.mul_assoc]
          _ = gA₀⁻¹.val := by rw [← Matrix.transpose_mul, Units.mul_inv, Matrix.transpose_one,
              Matrix.one_mul]
      rw [Matrix.IsSymm]; dsimp only [M]
      simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hgA₀inv_symm.eq,
        Matrix.mul_assoc]
    have hB₀symm : B₀.IsSymm := Matrix.isSymm_diagonal _
    have h22_cancel : V22ᵀ * ((1 + π₀ • (B₀ * M)) * B₀) * V22 = B₀' := by
      have hπ₀ne : π₀ ≠ 0 := hπ₀irr.ne_zero
      have hAinvA : gA₀⁻¹.val * A₀ * gA₀⁻¹.val = gA₀⁻¹.val := by
        rw [← hgA₀, Units.inv_mul, Matrix.one_mul]
      have hgA₀inv_symm : gA₀⁻¹.valᵀ = gA₀⁻¹.val := by
        have hA₀symm : gA₀.val.IsSymm := by rw [hgA₀]; exact Matrix.isSymm_diagonal _
        calc gA₀⁻¹.valᵀ = (gA₀⁻¹.valᵀ * gA₀.valᵀ) * gA₀⁻¹.val := by
              rw [Matrix.mul_assoc, hA₀symm.eq, Units.mul_inv, Matrix.mul_one]
          _ = gA₀⁻¹.val := by rw [← Matrix.transpose_mul, Units.mul_inv, Matrix.transpose_one,
              Matrix.one_mul]
      have h22' : π₀ • (V22ᵀ * ((1 + π₀ • (B₀ * M)) * B₀) * V22) = π₀ • B₀' :=
        block22_schur_identity π₀ A₀ gA₀⁻¹.val gV11⁻¹.val V12 V21 B₀ B₀' V22
          hB₀symm hgA₀inv_symm hAinvA hV12 h22
      ext a b : 1
      have hab := congrFun (congrFun h22' a) b
      simp only [Matrix.smul_apply, smul_eq_mul] at hab
      exact mul_left_cancel₀ hπ₀ne hab
    let Z₀ : Matrix (Fin (n - r)) (Fin (n - r)) 𝒪[F] := π₀ • (B₀ * M)
    have hZ₀ : ∀ a b, Z₀ a b ∈ 𝓂[F] ^ 1 := fun a b ↦ by
      rw [pow_one]; exact Ideal.mul_mem_right _ _ hπ₀mem
    obtain ⟨R, _, hRsq, _, hRS⟩ := exists_integral_matrix_sq_eq_one_add F h2u le_rfl hZ₀
    have hZB : Z₀ * B₀ = B₀ * Z₀ᵀ := by
      simp only [Z₀, Matrix.transpose_smul, Matrix.transpose_mul, hMsymm.eq, hB₀symm.eq,
        Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc]
    have hRB : R.val * B₀ = B₀ * R.valᵀ := hRS B₀ hZB
    have hfact : (1 + Z₀) * B₀ = R.val * B₀ * R.valᵀ :=
      calc (1 + Z₀) * B₀ = R.val * (R.val * B₀) := by rw [← hRsq, sq, Matrix.mul_assoc]
        _ = R.val * (B₀ * R.valᵀ) := congrArg (R.val * ·) hRB
        _ = R.val * B₀ * R.valᵀ := (Matrix.mul_assoc _ _ _).symm
    obtain ⟨gV22, hV22v⟩ : ∃ g : GL (Fin (n - r)) 𝒪[F], g.val = V22 :=
      ⟨hV22unit.unit, hV22unit.unit_spec⟩
    let gRT : GL (Fin (n - r)) 𝒪[F] := Matrix.GeneralLinearGroup.mk'' R.valᵀ
      (by rw [Matrix.det_transpose]; exact R.det.isUnit)
    let W₂ : GL (Fin (n - r)) 𝒪[F] := gRT * gV22
    have hW₂eq : (W₂.val.map (algebraMap 𝒪[F] F))ᵀ *
        (Matrix.diagonal fun i : Fin (n - r) ↦
          ((β (eSplit (.inr i)) : 𝒪[F]) : F) * (ϖ : F) ^ (μ (eSplit (.inr i)) - 1)) *
        (W₂.val.map (algebraMap 𝒪[F] F)) =
        Matrix.diagonal fun i : Fin (n - r) ↦
          ((β' (eSplit (.inr i)) : 𝒪[F]) : F) * (ϖ : F) ^ (μ' (eSplit (.inr i)) - 1) := by
      have hB₀eq : W₂.valᵀ * B₀ * W₂.val = B₀' := by
        change (R.valᵀ * gV22.val)ᵀ * B₀ * (R.valᵀ * gV22.val) = B₀'
        rw [hV22v, Matrix.transpose_mul, Matrix.transpose_transpose]
        calc V22ᵀ * R.val * B₀ * (R.valᵀ * V22)
            = V22ᵀ * (R.val * B₀ * R.valᵀ) * V22 := by simp only [Matrix.mul_assoc]
          _ = V22ᵀ * ((1 + Z₀) * B₀) * V22 := by rw [hfact]
          _ = B₀' := h22_cancel
      have hBmap : B₀.map (algebraMap 𝒪[F] F) = Matrix.diagonal fun i : Fin (n - r) ↦
          ((β (eSplit (.inr i)) : 𝒪[F]) : F) * (ϖ : F) ^ (μ (eSplit (.inr i)) - 1) := by
        ext a b; simp only [B₀, Matrix.map_apply, Matrix.diagonal_apply]
        split_ifs
        · have hpos : 1 ≤ μ (eSplit (.inr a)) := by
            have hne0 : μ (eSplit (.inr a)) ≠ 0 := fun h0 ↦ by
              have hlt := (hμ0_iff _).mp h0; simp [eSplit, finSumFinEquiv] at hlt
            have := hμnonneg (eSplit (.inr a)); omega
          have hnat : (((μ (eSplit (.inr a))).toNat - 1 : ℕ) : ℤ) =
              μ (eSplit (.inr a)) - 1 := by omega
          rw [map_mul, map_pow, hπ₀alg, ← zpow_natCast, hnat]; rfl
        · simp
      have hB'map : B₀'.map (algebraMap 𝒪[F] F) = Matrix.diagonal fun i : Fin (n - r) ↦
          ((β' (eSplit (.inr i)) : 𝒪[F]) : F) * (ϖ : F) ^ (μ' (eSplit (.inr i)) - 1) := by
        ext a b; simp only [B₀', Matrix.map_apply, Matrix.diagonal_apply]
        split_ifs
        · have hpos : 1 ≤ μ' (eSplit (.inr a)) := by
            have hne0 : μ' (eSplit (.inr a)) ≠ 0 := fun h0 ↦ by
              have hlt := (hμ'0_iff _).mp h0; simp [eSplit, finSumFinEquiv] at hlt
            have := hμ'nonneg (eSplit (.inr a)); omega
          have hnat : (((μ' (eSplit (.inr a))).toNat - 1 : ℕ) : ℤ) =
              μ' (eSplit (.inr a)) - 1 := by omega
          rw [map_mul, map_pow, hπ₀alg, ← zpow_natCast, hnat]; rfl
        · simp
      rw [← hBmap, ← hB'map, ← hB₀eq, mapMatrix_mul_eq, mapMatrix_mul_eq]; rfl
    have hIH := ih (n - r) (by omega) W₂ (fun i ↦ β (eSplit (.inr i)))
      (fun i ↦ β' (eSplit (.inr i))) (fun i ↦ μ (eSplit (.inr i)) - 1)
      (fun i ↦ μ' (eSplit (.inr i)) - 1) hW₂eq
    intro m
    have hcard_perm : ∀ (f : Fin n → ℤ) (e : Equiv.Perm (Fin n)),
        (Finset.univ.filter fun i ↦ f i = m).card =
          (Finset.univ.filter fun i ↦ f (e i) = m).card := fun f e ↦
      Finset.card_bij (fun i _ ↦ e.symm i)
        (fun i hi ↦ Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, by simpa using (Finset.mem_filter.mp hi).2⟩)
        (fun _ _ _ _ h ↦ e.symm.injective h)
        (fun j hj ↦ ⟨e j, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩, by simp⟩)
    have hprod_perm : ∀ (f : Fin n → ℤ) (g : Fin n → 𝒪[F]ˣ) (e : Equiv.Perm (Fin n)),
        (∏ i ∈ Finset.univ.filter fun i ↦ f i = m, g i) =
          ∏ i ∈ Finset.univ.filter fun i ↦ f (e i) = m, g (e i) := fun f g e ↦
      Finset.prod_bij (fun i _ ↦ e.symm i)
        (fun i hi ↦ Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, by simpa using (Finset.mem_filter.mp hi).2⟩)
        (fun _ _ _ _ h ↦ e.symm.injective h)
        (fun j hj ↦ ⟨e j, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩, by simp⟩)
        (fun i _ ↦ by simp)
    rw [hcard_perm ν σ, hcard_perm ν' τ, hprod_perm ν α σ, hprod_perm ν' α' τ]
    have heq_f : ∀ i, ν (σ i) = m ↔ μ i = m - m₀ := fun i ↦ by simp [μ]
    have heq_f' : ∀ i, ν' (τ i) = m ↔ μ' i = m - m₀ := fun i ↦ by simp [μ']
    simp_rw [heq_f, heq_f']
    by_cases hm : m = m₀
    · subst hm; rw [sub_self]
      have hc1 : (Finset.univ.filter fun i ↦ μ i = 0).card = r := rfl
      have hc2 : (Finset.univ.filter fun i ↦ μ' i = 0).card = r := hrr'.symm
      refine ⟨hc1.trans hc2.symm, ?_⟩
      have hp1 : (∏ i ∈ Finset.univ.filter fun i ↦ μ i = 0, β i) =
          ∏ i : Fin r, β (eSplit (.inl i)) :=
        Finset.prod_bij (fun i hi ↦ ⟨i.val, (hμ0_iff i).mp (Finset.mem_filter.mp hi).2⟩)
          (fun _ _ ↦ Finset.mem_univ _)
          (fun _ _ _ _ h ↦ Fin.ext (congrArg (Fin.val (n := r)) h))
          (fun j _ ↦ ⟨eSplit (.inl j), Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            (hμ0_iff _).mpr (by simp [eSplit, finSumFinEquiv])⟩,
            by ext; simp [eSplit, finSumFinEquiv]⟩)
          (fun i _ ↦ congrArg β (Fin.ext (by simp [eSplit, finSumFinEquiv])))
      have hp2 : (∏ i ∈ Finset.univ.filter fun i ↦ μ' i = 0, β' i) =
          ∏ i : Fin r, β' (eSplit (.inl i)) :=
        Finset.prod_bij (fun i hi ↦ ⟨i.val, (hμ'0_iff i).mp (Finset.mem_filter.mp hi).2⟩)
          (fun _ _ ↦ Finset.mem_univ _)
          (fun _ _ _ _ h ↦ Fin.ext (congrArg (Fin.val (n := r)) h))
          (fun j _ ↦ ⟨eSplit (.inl j), Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            (hμ'0_iff _).mpr (by simp [eSplit, finSumFinEquiv])⟩,
            by ext; simp [eSplit, finSumFinEquiv]⟩)
          (fun i _ ↦ congrArg β' (Fin.ext (by simp [eSplit, finSumFinEquiv])))
      rw [hp1, hp2]; exact hsq0
    · obtain ⟨hcIH, hsqIH⟩ := hIH (m - m₀ - 1)
      have hinr_bij : ∀ (f : Fin n → ℤ) (g : Fin n → 𝒪[F]ˣ),
          (∀ i : Fin n, f i = 0 ↔ i.val < r) →
          (Finset.univ.filter fun i ↦ f i = m - m₀).card =
            (Finset.univ.filter fun j : Fin (n - r) ↦
              f (eSplit (.inr j)) - 1 = m - m₀ - 1).card ∧
          (∏ i ∈ Finset.univ.filter fun i ↦ f i = m - m₀, g i) =
            ∏ j ∈ Finset.univ.filter fun j : Fin (n - r) ↦
              f (eSplit (.inr j)) - 1 = m - m₀ - 1, g (eSplit (.inr j)) := by
        intro f g hf0
        have hge : ∀ i ∈ Finset.univ.filter (fun i ↦ f i = m - m₀), r ≤ i.val := fun i hi ↦
          not_lt.mp fun hlt ↦ hm (by
            have h0 := (hf0 i).mpr hlt; have := (Finset.mem_filter.mp hi).2; omega)
        have heq_inr : ∀ (i : Fin n) (hi : r ≤ i.val),
            eSplit (.inr ⟨i.val - r, by omega⟩) = i := fun i hi ↦ by
          ext; simp [eSplit, finSumFinEquiv]; omega
        refine ⟨Finset.card_bij (fun i hi ↦ ⟨i.val - r, by have := hge i hi; omega⟩)
          (fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            rw [heq_inr i (hge i hi), (Finset.mem_filter.mp hi).2]⟩)
          (fun a ha b hb h ↦ by
            have := hge a ha; have := hge b hb
            have hv := congrArg (Fin.val (n := n - r)) h; dsimp at hv; ext; omega)
          (fun j hj ↦ ⟨eSplit (.inr j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            have := (Finset.mem_filter.mp hj).2; omega⟩,
            by ext; simp [eSplit, finSumFinEquiv]⟩),
          Finset.prod_bij (fun i hi ↦ ⟨i.val - r, by have := hge i hi; omega⟩)
            (fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
              rw [heq_inr i (hge i hi), (Finset.mem_filter.mp hi).2]⟩)
            (fun a ha b hb h ↦ by
              have := hge a ha; have := hge b hb
              have hv := congrArg (Fin.val (n := n - r)) h; dsimp at hv; ext; omega)
            (fun j hj ↦ ⟨eSplit (.inr j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
              have := (Finset.mem_filter.mp hj).2; omega⟩,
              by ext; simp [eSplit, finSumFinEquiv]⟩)
            (fun i hi ↦ by rw [heq_inr i (hge i hi)])⟩
      obtain ⟨hc1, hp1⟩ := hinr_bij μ β hμ0_iff
      obtain ⟨hc2, hp2⟩ := hinr_bij μ' β' hμ'0_iff
      exact ⟨hc1.trans (hcIH.trans hc2.symm), by rw [hp1, hp2]; exact hsqIH⟩

variable (F) in
/-- **Uniqueness of non-dyadic Jordan scale multiplicities and unit square-class products.** -/
theorem jordan_splitting_multiplicity_and_squareClass_unique (h2u : IsUnit (2 : 𝒪[F])) {ϖ : Fˣ}
    (hϖ : TauCeti.normalizedValuation F ϖ = .ofAdd 1) {n : ℕ} (U : GL (Fin n) 𝒪[F])
    (α α' : Fin n → 𝒪[F]ˣ) (ν ν' : Fin n → ℤ)
    (hcongr : (U.val.map (algebraMap 𝒪[F] F))ᵀ *
      (Matrix.diagonal fun i ↦ ((α i : 𝒪[F]) : F) * (ϖ : F) ^ (ν i)) *
      (U.val.map (algebraMap 𝒪[F] F)) =
      Matrix.diagonal fun i ↦ ((α' i : 𝒪[F]) : F) * (ϖ : F) ^ (ν' i)) (m : ℤ) :
    (Finset.univ.filter fun i ↦ ν i = m).card = (Finset.univ.filter fun i ↦ ν' i = m).card ∧
    IsSquare ((∏ i ∈ Finset.univ.filter fun i ↦ ν i = m, α i) *
      (∏ i ∈ Finset.univ.filter fun i ↦ ν' i = m, α' i)⁻¹) :=
  jordan_unique_aux h2u hϖ n U α α' ν ν' hcongr m

variable (F) in
/-- Ordered non-dyadic Jordan exponent tuples are uniquely determined by
$\mathrm{GL}_n(\mathcal{O}_F)$-congruence. -/
theorem jordan_splitting_exponents_eq (h2u : IsUnit (2 : 𝒪[F])) {ϖ : Fˣ}
    (hϖ : TauCeti.normalizedValuation F ϖ = .ofAdd 1) {n : ℕ} (U : GL (Fin n) 𝒪[F])
    (α α' : Fin n → 𝒪[F]ˣ) (ν ν' : Fin n → ℤ) (hν : Monotone ν) (hν' : Monotone ν')
    (hcongr : (U.val.map (algebraMap 𝒪[F] F))ᵀ *
      (Matrix.diagonal fun i ↦ ((α i : 𝒪[F]) : F) * (ϖ : F) ^ (ν i)) *
      (U.val.map (algebraMap 𝒪[F] F)) =
      Matrix.diagonal fun i ↦ ((α' i : 𝒪[F]) : F) * (ϖ : F) ^ (ν' i)) : ν = ν' := by
  have hcard : ∀ m : ℤ,
      (Finset.univ.filter fun i ↦ ν i = m).card = (Finset.univ.filter fun i ↦ ν' i = m).card :=
    fun m ↦ (jordan_splitting_multiplicity_and_squareClass_unique F h2u hϖ U α α' ν ν' hcongr m).1
  have hlt : ∀ m : ℤ,
      (Finset.univ.filter fun i ↦ ν i < m).card = (Finset.univ.filter fun i ↦ ν' i < m).card := by
    intro m
    let S : Finset ℤ := (Finset.univ.image ν ∪ Finset.univ.image ν').filter (· < m)
    have h1 : (Finset.univ.filter fun i ↦ ν i < m).card =
        ∑ k ∈ S, (Finset.univ.filter fun i ↦ ν i = k).card := by
      rw [← Finset.card_biUnion (fun a _ b _ hab ↦ Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦
        hab (h1.symm.trans h2))]
      congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
        S, Finset.mem_union, Finset.mem_image]
      exact ⟨fun hi ↦ ⟨ν i, ⟨Or.inl ⟨i, rfl⟩, hi⟩, rfl⟩, fun ⟨_, ⟨_, hkm⟩, rfl⟩ ↦ hkm⟩
    have h2 : (Finset.univ.filter fun i ↦ ν' i < m).card =
        ∑ k ∈ S, (Finset.univ.filter fun i ↦ ν' i = k).card := by
      rw [← Finset.card_biUnion (fun a _ b _ hab ↦ Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦
        hab (h1.symm.trans h2))]
      congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
        S, Finset.mem_union, Finset.mem_image]
      exact ⟨fun hi ↦ ⟨ν' i, ⟨Or.inr ⟨i, rfl⟩, hi⟩, rfl⟩, fun ⟨_, ⟨_, hkm⟩, rfl⟩ ↦ hkm⟩
    rw [h1, h2]; exact Finset.sum_congr rfl fun k _ ↦ hcard k
  ext i; by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · have h1 : i.val + 1 ≤ (Finset.univ.filter fun j ↦ ν j < ν' i).card := by
      have hsub : Finset.univ.filter (fun j : Fin n ↦ j ≤ i) ⊆
          Finset.univ.filter (fun j ↦ ν j < ν' i) :=
        fun j hj ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          lt_of_le_of_lt (hν (Finset.mem_filter.mp hj).2) h⟩
      calc i.val + 1 = (Finset.univ.filter fun j : Fin n ↦ j ≤ i).card := by
            trans (Finset.range (i.val + 1)).card
            · exact (Finset.card_range _).symm
            · exact Finset.card_bij (fun k hk ↦ ⟨k, by have := Finset.mem_range.mp hk; omega⟩)
                (fun k hk ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                  Fin.le_def.mpr (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))⟩)
                (fun _ _ _ _ h' ↦ congrArg Fin.val h')
                (fun j hj ↦ ⟨j.val, Finset.mem_range.mpr
                  (Nat.lt_succ_of_le (Fin.le_def.mp (Finset.mem_filter.mp hj).2)), rfl⟩)
        _ ≤ _ := Finset.card_le_card hsub
    have h2 : (Finset.univ.filter fun j ↦ ν' j < ν' i).card ≤ i.val := by
      have hsub : Finset.univ.filter (fun j ↦ ν' j < ν' i) ⊆
          Finset.univ.filter (fun j : Fin n ↦ j < i) :=
        fun j hj ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          not_le.mp fun hij ↦ not_lt_of_ge (hν' hij) (Finset.mem_filter.mp hj).2⟩
      calc _ ≤ (Finset.univ.filter fun j : Fin n ↦ j < i).card := Finset.card_le_card hsub
        _ = i.val := by
          trans (Finset.range i.val).card
          · exact Finset.card_bij (fun j _ ↦ j.val)
              (fun j hj ↦ Finset.mem_range.mpr (Fin.lt_def.mp (Finset.mem_filter.mp hj).2))
              (fun _ _ _ _ h' ↦ Fin.ext h')
              (fun k hk ↦ ⟨⟨k, lt_trans (Finset.mem_range.mp hk) i.2⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hk⟩, rfl⟩)
          · exact Finset.card_range _
    rw [hlt (ν' i)] at h1; omega
  · have h1 : i.val + 1 ≤ (Finset.univ.filter fun j ↦ ν' j < ν i).card := by
      have hsub : Finset.univ.filter (fun j : Fin n ↦ j ≤ i) ⊆
          Finset.univ.filter (fun j ↦ ν' j < ν i) :=
        fun j hj ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          lt_of_le_of_lt (hν' (Finset.mem_filter.mp hj).2) h⟩
      calc i.val + 1 = (Finset.univ.filter fun j : Fin n ↦ j ≤ i).card := by
            trans (Finset.range (i.val + 1)).card
            · exact (Finset.card_range _).symm
            · exact Finset.card_bij (fun k hk ↦ ⟨k, by have := Finset.mem_range.mp hk; omega⟩)
                (fun k hk ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                  Fin.le_def.mpr (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))⟩)
                (fun _ _ _ _ h' ↦ congrArg Fin.val h')
                (fun j hj ↦ ⟨j.val, Finset.mem_range.mpr
                  (Nat.lt_succ_of_le (Fin.le_def.mp (Finset.mem_filter.mp hj).2)), rfl⟩)
        _ ≤ _ := Finset.card_le_card hsub
    have h2 : (Finset.univ.filter fun j ↦ ν j < ν i).card ≤ i.val := by
      have hsub : Finset.univ.filter (fun j : Fin n ↦ ν j < ν i) ⊆
          Finset.univ.filter (fun j : Fin n ↦ j < i) :=
        fun j hj ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          not_le.mp fun hij ↦ not_lt_of_ge (hν hij) (Finset.mem_filter.mp hj).2⟩
      calc _ ≤ (Finset.univ.filter fun j : Fin n ↦ j < i).card := Finset.card_le_card hsub
        _ = i.val := by
          trans (Finset.range i.val).card
          · exact Finset.card_bij (fun j _ ↦ j.val)
              (fun j hj ↦ Finset.mem_range.mpr (Fin.lt_def.mp (Finset.mem_filter.mp hj).2))
              (fun _ _ _ _ h' ↦ Fin.ext h')
              (fun k hk ↦ ⟨⟨k, lt_trans (Finset.mem_range.mp hk) i.2⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hk⟩, rfl⟩)
          · exact Finset.card_range _
    rw [← hlt (ν i)] at h1; omega

variable (F) in
/-- Quotient-group formulation of Jordan unit square-class uniqueness in
$\mathcal{O}_F^\times / (\mathcal{O}_F^\times)^2$. -/
theorem jordan_splitting_quotientSquare_eq (h2u : IsUnit (2 : 𝒪[F])) {ϖ : Fˣ}
    (hϖ : TauCeti.normalizedValuation F ϖ = .ofAdd 1) {n : ℕ} (U : GL (Fin n) 𝒪[F])
    (α α' : Fin n → 𝒪[F]ˣ) (ν ν' : Fin n → ℤ)
    (hcongr : (U.val.map (algebraMap 𝒪[F] F))ᵀ *
      (Matrix.diagonal fun i ↦ ((α i : 𝒪[F]) : F) * (ϖ : F) ^ (ν i)) *
      (U.val.map (algebraMap 𝒪[F] F)) =
      Matrix.diagonal fun i ↦ ((α' i : 𝒪[F]) : F) * (ϖ : F) ^ (ν' i)) (m : ℤ) :
    ((∏ i ∈ Finset.univ.filter fun i ↦ ν i = m, α i : 𝒪[F]ˣ) :
        𝒪[F]ˣ ⧸ Subgroup.square 𝒪[F]ˣ) =
      (∏ i ∈ Finset.univ.filter fun i ↦ ν' i = m, α' i : 𝒪[F]ˣ) := by
  rw [QuotientGroup.eq_iff_div_mem, div_eq_mul_inv, Subgroup.mem_square]
  exact (jordan_splitting_multiplicity_and_squareClass_unique F h2u hϖ U α α' ν ν' hcongr m).2

/-- Sharpness witness over $\mathbb{Q}_3$ ($n = 1$): raw unit products are not unique, since
$(2)^{\mathrm{T}}(1)(2) = (4)$ with $2, 4 \in \mathcal{O}_{\mathbb{Q}_3}^\times$ and
$4 \neq 1$. -/
theorem jordan_splitting_sharpness_raw_unit_padicThree :
    ∃ (U : GL (Fin 1) 𝒪[ℚ_[3]]) (u : 𝒪[ℚ_[3]]ˣ),
      (U.val.map (algebraMap 𝒪[ℚ_[3]] ℚ_[3]))ᵀ *
        (Matrix.diagonal fun _ : Fin 1 ↦ (1 : ℚ_[3])) *
        (U.val.map (algebraMap 𝒪[ℚ_[3]] ℚ_[3])) =
        (Matrix.diagonal fun _ : Fin 1 ↦ ((u : 𝒪[ℚ_[3]]) : ℚ_[3])) ∧
      u ≠ 1 := by
  have h2u : IsUnit (2 : 𝒪[ℚ_[3]]) := Padic.isUnit_two_integerRing (p := 3) (by decide)
  let u2 : 𝒪[ℚ_[3]]ˣ := h2u.unit
  have hu2 : ((u2 : 𝒪[ℚ_[3]]) : ℚ_[3]) = 2 := congrArg Subtype.val h2u.unit_spec
  let U : GL (Fin 1) 𝒪[ℚ_[3]] :=
    Matrix.GeneralLinearGroup.mk'' (Matrix.diagonal fun _ ↦ (2 : 𝒪[ℚ_[3]]))
      (by simpa [Matrix.det_diagonal] using h2u)
  refine ⟨U, u2 * u2, ?_, ?_⟩
  · ext i j; rw [Fin.eq_zero i, Fin.eq_zero j]
    simp only [U, Matrix.GeneralLinearGroup.val_mk'', Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.map_apply, Matrix.diagonal_apply, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton, ↓reduceIte, Units.val_mul, Subring.coe_mul, hu2, map_ofNat]
    ring
  · intro h
    have hv := congrArg (fun x : 𝒪[ℚ_[3]]ˣ ↦ ((x : 𝒪[ℚ_[3]]) : ℚ_[3])) h
    simp only [Units.val_mul, Subring.coe_mul, hu2, Units.val_one, OneMemClass.coe_one] at hv
    norm_num at hv

/-- Sharpness witness over $\mathbb{Q}_3$ ($n = 2$): individual diagonal square classes are not
unique, since $\begin{psmallmatrix} 1 & 1 \\ 1 & -1 \end{psmallmatrix}^{\mathrm{T}}
\mathrm{diag}(1, 1) \begin{psmallmatrix} 1 & 1 \\ 1 & -1 \end{psmallmatrix} = \mathrm{diag}(2, 2)$
while $2 \notin (\mathcal{O}_{\mathbb{Q}_3}^\times)^2$. -/
theorem jordan_splitting_sharpness_individual_squareClass_padicThree :
    ∃ (U : GL (Fin 2) 𝒪[ℚ_[3]]) (u : 𝒪[ℚ_[3]]ˣ),
      (U.val.map (algebraMap 𝒪[ℚ_[3]] ℚ_[3]))ᵀ *
        (Matrix.diagonal fun _ : Fin 2 ↦ (1 : ℚ_[3])) *
        (U.val.map (algebraMap 𝒪[ℚ_[3]] ℚ_[3])) =
        (Matrix.diagonal fun _ : Fin 2 ↦ ((u : 𝒪[ℚ_[3]]) : ℚ_[3])) ∧
      ¬ IsSquare ((1 : 𝒪[ℚ_[3]]ˣ) * u⁻¹) := by
  have h2u : IsUnit (2 : 𝒪[ℚ_[3]]) := Padic.isUnit_two_integerRing (p := 3) (by decide)
  let M : Matrix (Fin 2) (Fin 2) 𝒪[ℚ_[3]] :=
    Matrix.of fun i j ↦ if i = 1 ∧ j = 1 then -1 else 1
  have hMdet : IsUnit M.det := by
    have hdet : M.det = -(2 : 𝒪[ℚ_[3]]) := by simp [M, Matrix.det_fin_two]; ring
    rw [hdet]; exact h2u.neg
  let U : GL (Fin 2) 𝒪[ℚ_[3]] := Matrix.GeneralLinearGroup.mk'' M hMdet
  have hu2 : ((h2u.unit : 𝒪[ℚ_[3]]) : ℚ_[3]) = 2 := congrArg Subtype.val h2u.unit_spec
  refine ⟨U, h2u.unit, ?_, ?_⟩
  · ext i j
    rw [hu2]
    fin_cases i <;> fin_cases j <;>
      simp [U, M, Matrix.mul_apply, Fin.sum_univ_two, one_add_one_eq_two]
  · rintro ⟨w, hw⟩
    have hsq2 : IsSquare (2 : ℚ_[3]) := by
      refine ⟨((w⁻¹ : 𝒪[ℚ_[3]]ˣ) : ℚ_[3]), ?_⟩
      have hv := congrArg (fun x : 𝒪[ℚ_[3]]ˣ ↦ ((x : 𝒪[ℚ_[3]]) : ℚ_[3]))
        (show h2u.unit = w⁻¹ * w⁻¹ by
          calc h2u.unit = ((1 : 𝒪[ℚ_[3]]ˣ) * h2u.unit⁻¹)⁻¹ := by group
            _ = (w * w)⁻¹ := by rw [hw]
            _ = w⁻¹ * w⁻¹ := by group)
      simpa [hu2] using hv
    have hnot : ¬ IsSquare ((2 : ℤ) : ℚ_[3]) :=
      Padic.not_isSquare_intCast_of_not_isSquare_zmod (p := 3) (k := 1) (by decide)
    exact hnot (by simpa using hsq2)

end JordanSplitting

end IsNonarchimedeanLocalField
