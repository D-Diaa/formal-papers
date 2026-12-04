module

public import PaperLib.KnotTheory.SeifertMatrix.ArfInvariant
public import PaperLib.LowDimTopology.FourManifold.IntersectionFormRokhlin.UnimodularFormParity
public import PaperLib.LowDimTopology.Seifert.StarPlumbingSeifertInterop.StarPlumbingSeifert
public import TauCeti.KnotTheory.SeifertMatrix.Polynomial.Conway

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Ring.Int.Parity
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Int.ModEq
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Cartan.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.LinearAlgebra.IntegralLattice.Gram
import TauCeti.LinearAlgebra.IntegralLattice.Scaling

/-!
# Casson Surgery Invariant Modulo 2, Quadratic-Form Arf Invariant, and Rokhlin Invariant

This module develops the Casson–Rokhlin modulo-2 surgery congruence and its 4-manifold lattice
interpretation under standard Lean axioms:

1. **Robertello's congruence and Casson–Rokhlin modulo-2 surgery theorem**:
   Using `Matrix.conwayPolynomial` and `TauCeti.KnotTheory.seifertArfInvariant`, we prove
   `conwayCoeff_modTwo_eq_seifertArfInvariant` (`c₂(V) mod 2 = seifertArfInvariant V`) for every
   integral knot Seifert matrix `V` with `det (V - Vᵀ) = 1`, define the Casson surgery sum
   `cassonSurgeryInvariant` (`∑ nᵢ c₂(Vᵢ)`) and the Rokhlin surgery invariant `rokhlinSurgeryMu`
   (`∑ nᵢ Arf(Vᵢ) mod 2`), and prove `cassonInvariant_modTwo_eq_rokhlinMu`.
2. **Rokhlin lattice invariant `σ(W)/8 mod 2` and star-plumbing witnesses**:
   We define `rokhlinLatticeMu L = (signedSignature L / 8 : ZMod 2)` on even unimodular 4-manifold
   intersection lattices (`-E₈`, `-E₈^k`, `K3`), prove isometry between the negative-definite
   `(2, 3, 5)` star plumbing `TauCeti.hjStarPlumbing 2 ![2, 3, 5] ![1, 2, 4]` and `-E₈`, and match
   trefoil `(-1/k)`-surgery and figure-eight `(+1)`-surgery with `rokhlinLatticeMu`.

## References

- S. Akbulut and J. D. McCarthy (1990), *Casson's Invariant for Oriented Homology 3-Spheres*,
  Princeton University Press.
- R. A. Robertello (1965), *An invariant of knot cobordism*, Comm. Pure Appl. Math. 18, 543–555.
- N. Saveliev (1999), *Lectures on the Topology of 3-Manifolds*, Ch. 11–16, de Gruyter.
-/

public section

namespace PaperLib.LowDimTopology.Casson

open scoped Matrix

/-! ## Section 2: Casson Invariant Modulo 2, Quadratic-Form Arf Invariant, and Rokhlin `μ` -/

private lemma even_card_of_det_sub_transpose_eq_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    (V : Matrix ι ι ℤ) (hdet : (V - Vᵀ).det = 1) : Even (Fintype.card ι) := by
  have htrans : (V - Vᵀ)ᵀ = -(V - Vᵀ) := by simp [Matrix.transpose_sub]
  have hdet_eq : (V - Vᵀ).det = (-1 : ℤ) ^ Fintype.card ι * (V - Vᵀ).det := by
    calc
      (V - Vᵀ).det = (V - Vᵀ)ᵀ.det := (Matrix.det_transpose _).symm
      _ = (-(V - Vᵀ)).det := by rw [htrans]
      _ = (-1 : ℤ) ^ Fintype.card ι * (V - Vᵀ).det := by rw [Matrix.det_neg]
  rw [hdet, mul_one] at hdet_eq
  rcases Nat.even_or_odd (Fintype.card ι) with hev | hodd
  · exact hev
  · rw [Odd.neg_one_pow hodd] at hdet_eq; norm_num at hdet_eq

-- Upstream `PaperLib.KnotTheory.SeifertMatrix.ConwayCoeff` fails to build under Lean `v4.36.0`
-- (`ConwayCoeff.lean:126-127`), so we prove this mod-16 identity locally via `TauCeti`.
private lemma eval₂_neg_one_alexander_modEq_sixteen {ι : Type*} [Fintype ι] [DecidableEq ι]
    (V : Matrix ι ι ℤ) (hdet : (V - Vᵀ).det = 1) :
    LaurentPolynomial.eval₂ (RingHom.id ℤ) (-1 : ℤˣ) (TauCeti.KnotTheory.alexander V) ≡
      1 - 4 * V.conwayPolynomial.coeff 2 [ZMOD 16] := by
  have heven := even_card_of_det_sub_transpose_eq_one V hdet
  obtain ⟨q, hq⟩ := Matrix.exists_conwayPolynomial_eq_comp_X_sq V heven
  have hq0 : q.coeff 0 = 1 := by
    have hev1 := Matrix.eval₂_conwayPolynomial_eq_alexander V heven (RingHom.id ℤ) (1 : ℤˣ)
    simp only [inv_one, Units.val_one, sub_self, one_pow,
      TauCeti.KnotTheory.eval₂_one_alexander, hdet] at hev1
    rw [hq, Polynomial.eval₂_comp, Polynomial.eval₂_X_pow] at hev1
    simpa [Polynomial.eval₂_zero, Polynomial.eval_zero] using hev1
  have hq1 : q.coeff 1 = V.conwayPolynomial.coeff 2 := by
    rw [hq]
    have hcomp : (q.comp (Polynomial.X ^ 2)).coeff 2 = q.coeff 1 := by
      rw [Polynomial.comp_eq_sum_left, Polynomial.coeff_sum, Polynomial.sum_def]
      simp only [Polynomial.coeff_C_mul, ← pow_mul, Polynomial.coeff_X_pow]
      rw [Finset.sum_eq_single 1]
      · simp
      · intro k _ hk; simp [show 2 ≠ 2 * k by omega]
      · intro hnot
        have hzero : q.coeff 1 = 0 := Polynomial.notMem_support_iff.mp hnot
        simp [hzero]
    exact hcomp.symm
  let iUnit : GaussianIntˣ :=
    ⟨⟨0, 1⟩, ⟨0, -1⟩, by ext <;> decide, by ext <;> decide⟩
  have hi_sq : iUnit ^ 2 = (-1 : GaussianIntˣ) := by
    ext : 1; change (⟨0, 1⟩ : GaussianInt) ^ 2 = -1; ext <;> decide
  have hi_diff : ((iUnit⁻¹ : GaussianIntˣ).val - iUnit.val) ^ 2 = ((-4 : ℤ) : GaussianInt) := by
    change ((⟨0, -1⟩ : GaussianInt) - ⟨0, 1⟩) ^ 2 = ((-4 : ℤ) : GaussianInt)
    ext <;> decide
  have hev_i := Matrix.eval₂_conwayPolynomial_eq_alexander V heven
    (Int.castRingHom GaussianInt) iUnit
  rw [hq, Polynomial.eval₂_comp, Polynomial.eval₂_X_pow, hi_diff, hi_sq] at hev_i
  have hlhs : Polynomial.eval₂ (Int.castRingHom GaussianInt) ((-4 : ℤ) : GaussianInt) q =
      ((q.eval (-4) : ℤ) : GaussianInt) :=
    Polynomial.eval₂_at_intCast (Int.castRingHom GaussianInt) (-4)
  have hrhs : LaurentPolynomial.eval₂ (Int.castRingHom GaussianInt) (-1 : GaussianIntˣ)
      (TauCeti.KnotTheory.alexander V) =
      ((LaurentPolynomial.eval₂ (RingHom.id ℤ) (-1 : ℤˣ)
        (TauCeti.KnotTheory.alexander V) : ℤ) : GaussianInt) := by
    induction TauCeti.KnotTheory.alexander V using LaurentPolynomial.induction_on' with
    | add p₁ p₂ hp₁ hp₂ => simp only [map_add, hp₁, hp₂, Int.cast_add]
    | C_mul_T n a =>
      rw [LaurentPolynomial.eval₂_C_mul_T, LaurentPolynomial.eval₂_C_mul_T]
      simp only [eq_intCast, Int.cast_mul]
      congr 1
      rcases Int.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · have h2k : k + k = 2 * k := by ring
        rw [h2k]
        have hz₁ : ((-1 : GaussianIntˣ) ^ (2 * k)).val = 1 := by
          rw [zpow_mul]; have h1 : (-1 : GaussianIntˣ) ^ (2 : ℤ) = 1 := by decide
          rw [h1, one_zpow, Units.val_one]
        have hz₂ : ((-1 : ℤˣ) ^ (2 * k)).val = 1 := by
          rw [zpow_mul]; have h1 : (-1 : ℤˣ) ^ (2 : ℤ) = 1 := by decide
          rw [h1, one_zpow, Units.val_one]
        rw [hz₁, hz₂, Int.cast_one]
      · have hz₁ : ((-1 : GaussianIntˣ) ^ (2 * k + 1)).val = -1 := by
          rw [zpow_add, zpow_mul]; have h1 : (-1 : GaussianIntˣ) ^ (2 : ℤ) = 1 := by decide
          rw [h1, one_zpow, one_mul, zpow_one]; rfl
        have hz₂ : ((-1 : ℤˣ) ^ (2 * k + 1)).val = -1 := by
          rw [zpow_add, zpow_mul]; have h1 : (-1 : ℤˣ) ^ (2 : ℤ) = 1 := by decide
          rw [h1, one_zpow, one_mul, zpow_one]; rfl
        rw [hz₁, hz₂, Int.cast_neg, Int.cast_one]
  rw [hlhs, hrhs] at hev_i
  have heq : q.eval (-4) =
      LaurentPolynomial.eval₂ (RingHom.id ℤ) (-1 : ℤˣ) (TauCeti.KnotTheory.alexander V) := by
    exact_mod_cast congrArg Zsqrtd.re hev_i
  rw [← heq]
  have hdvd : (16 : ℤ) ∣ q.eval (-4) - (1 - 4 * V.conwayPolynomial.coeff 2) := by
    rw [Polynomial.eval_eq_sum, Polynomial.sum_def]
    have hsplit : (∑ k ∈ q.support, q.coeff k * (-4 : ℤ) ^ k) -
        (1 - 4 * V.conwayPolynomial.coeff 2) =
        ∑ k ∈ q.support \ {0, 1}, q.coeff k * (-4 : ℤ) ^ k := by
      have h01 : ∑ k ∈ ({0, 1} : Finset ℕ), q.coeff k * (-4 : ℤ) ^ k =
          1 - 4 * V.conwayPolynomial.coeff 2 := by
        simp [hq0, hq1]; ring
      have hsub := Finset.sum_sdiff (s₁ := q.support ∩ {0, 1}) (s₂ := q.support)
        (f := fun k ↦ q.coeff k * (-4 : ℤ) ^ k) Finset.inter_subset_left
      rw [Finset.sdiff_inter_self_left] at hsub
      have hinter : ∑ k ∈ q.support ∩ {0, 1}, q.coeff k * (-4 : ℤ) ^ k =
          ∑ k ∈ ({0, 1} : Finset ℕ), q.coeff k * (-4 : ℤ) ^ k := by
        refine Finset.sum_subset Finset.inter_subset_right ?_
        intro x hx hnot
        have hx0 : x ∉ q.support := fun h ↦ hnot (Finset.mem_inter.mpr ⟨h, hx⟩)
        rw [Polynomial.notMem_support_iff.mp hx0, zero_mul]
      linarith
    rw [hsplit]
    refine Finset.dvd_sum fun k hk ↦ ?_
    have hk2 : 2 ≤ k := by
      simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      omega
    have hpow : (-4 : ℤ) ^ k = 16 * (-4 : ℤ) ^ (k - 2) := by
      have : k = 2 + (k - 2) := by omega
      conv_lhs => rw [this, pow_add]
      norm_num
    rw [hpow]
    exact ⟨q.coeff k * (-4 : ℤ) ^ (k - 2), by ring⟩
  exact Int.modEq_iff_dvd.mpr (by simpa [neg_sub] using dvd_neg.mpr hdvd)

private lemma zmod8_unit_sq_eq_one (u : ZMod 8) (hu : IsUnit u) : u ^ 2 = 1 := by
  revert u hu; decide

private lemma zmod8_not_isUnit_cast_zmod2 (x : ZMod 8) (hx : ¬ IsUnit x) :
    ZMod.castHom (by decide : 2 ∣ 8) (ZMod 2) x = 0 := by
  revert x hx; decide

private lemma seifertArfInvariant_congr_of_odd_det {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P V : Matrix ι ι ℤ) (hP : ((P.det : ℤ) : ZMod 2) ≠ 0) :
    TauCeti.KnotTheory.seifertArfInvariant (P * V * Pᵀ) =
      TauCeti.KnotTheory.seifertArfInvariant V := by
  have hG : TauCeti.KnotTheory.seifertArfGaussSum (P * V * Pᵀ) =
      TauCeti.KnotTheory.seifertArfGaussSum V := by
    let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    rw [TauCeti.KnotTheory.seifertArfGaussSum_def, TauCeti.KnotTheory.seifertArfGaussSum_def]
    let A : Matrix ι ι (ZMod 2) := Pᵀ.map (Int.castRingHom (ZMod 2))
    have hAdet : IsUnit A.det := by
      refine isUnit_iff_ne_zero.mpr ?_
      have hdet : A.det = (P.det : ZMod 2) := by
        dsimp only [A]
        rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, Matrix.det_transpose, Int.coe_castRingHom]
      rw [hdet]
      exact hP
    let B : Matrix ι ι (ZMod 2) := A⁻¹
    have hBA : B * A = 1 := Matrix.nonsing_inv_mul A hAdet
    have hAB : A * B = 1 := Matrix.mul_nonsing_inv A hAdet
    let e : (ι → ZMod 2) ≃ (ι → ZMod 2) :=
      { toFun := A.mulVec, invFun := B.mulVec
        left_inv := fun x ↦ by rw [Matrix.mulVec_mulVec, hBA, Matrix.one_mulVec]
        right_inv := fun x ↦ by rw [Matrix.mulVec_mulVec, hAB, Matrix.one_mulVec] }
    simp_rw [TauCeti.KnotTheory.seifertModTwoQuad_congr]
    exact e.sum_comp (fun x ↦ (-1 : ℤ) ^ (TauCeti.KnotTheory.seifertModTwoQuad V x).val)
  rw [TauCeti.KnotTheory.seifertArfInvariant_def, TauCeti.KnotTheory.seifertArfInvariant_def, hG]

private lemma exists_isUnit_row0_of_isUnit_det {n : ℕ}
    {A : Matrix (Fin (n + 2)) (Fin (n + 2)) (ZMod 8)} (hunit : IsUnit A.det) :
    ∃ j₀ : Fin (n + 2), IsUnit (A 0 j₀) := by
  by_contra hall
  push Not at hall
  let π : ZMod 8 →+* ZMod 2 := ZMod.castHom (by decide : 2 ∣ 8) (ZMod 2)
  have hrow : ∀ j : Fin (n + 2), (π.mapMatrix A) 0 j = 0 := fun j ↦
    zmod8_not_isUnit_cast_zmod2 (A 0 j) (hall j)
  have hdet0 : (π.mapMatrix A).det = 0 := Matrix.det_eq_zero_of_row_eq_zero 0 hrow
  have hmap : π A.det = 0 := by simpa [RingHom.map_det] using hdet0
  exact (hunit.map π).ne_zero hmap

private lemma zmod8_skew_split_step {g : ℕ}
    (W : Matrix (Fin (2 * (g + 1))) (Fin (2 * (g + 1))) ℤ)
    (hunit : IsUnit ((W - Wᵀ).map (Int.castRingHom (ZMod 8))).det) :
    ∃ W' : Matrix (Fin 2 ⊕ Fin (2 * g)) (Fin 2 ⊕ Fin (2 * g)) ℤ,
      TauCeti.KnotTheory.seifertArfInvariant W' = TauCeti.KnotTheory.seifertArfInvariant W ∧
      (((W' + W'ᵀ).det : ℤ) : ZMod 8) = (((W + Wᵀ).det : ℤ) : ZMod 8) ∧
      (W'.toBlocks₁₁ - W'.toBlocks₁₁ᵀ).map (Int.castRingHom (ZMod 8)) =
        Matrix.of ![![0, -1], ![1, 0]] ∧
      (W'.toBlocks₂₁ - W'.toBlocks₁₂ᵀ).map (Int.castRingHom (ZMod 8)) = 0 ∧
      IsUnit ((W'.toBlocks₂₂ - W'.toBlocks₂₂ᵀ).map (Int.castRingHom (ZMod 8))).det := by
  let N : ℕ := 2 * (g + 1)
  let W8 : Matrix (Fin N) (Fin N) (ZMod 8) := W.map (Int.castRingHom (ZMod 8))
  let A8 : Matrix (Fin N) (Fin N) (ZMod 8) := (W - Wᵀ).map (Int.castRingHom (ZMod 8))
  have hA8_eq : A8 = W8 - W8ᵀ := by ext i j; simp [A8, W8]
  have hA8_symm : A8ᵀ = -A8 := by
    ext i j; simp [A8, Matrix.map_apply]
  have hA8_diag : ∀ i, A8 i i = 0 := fun i ↦ by simp [A8]
  obtain ⟨j₀, hj₀⟩ := exists_isUnit_row0_of_isUnit_det (n := 2 * g) hunit
  have hj₀_ne : j₀ ≠ 0 := by
    intro h0; subst h0; change IsUnit (A8 0 0) at hj₀
    rw [hA8_diag 0] at hj₀; exact absurd hj₀ (by decide)
  have h01_ne : (0 : Fin N) ≠ 1 := by
    intro h
    have hv := congrArg Fin.val h
    simp only [Fin.val_zero, Fin.val_one'] at hv
    rw [Nat.mod_eq_of_lt (by omega : 1 < N)] at hv
    omega
  let σ : Equiv.Perm (Fin N) := Equiv.swap 1 j₀
  have hσ0 : σ 0 = 0 :=
    Equiv.swap_apply_of_ne_of_ne h01_ne (by simpa [ne_comm] using hj₀_ne)
  have hσ1 : σ 1 = j₀ := Equiv.swap_apply_left 1 j₀
  let P_perm : Matrix (Fin N) (Fin N) (ZMod 8) :=
    Matrix.of fun i j ↦ if j = σ i then 1 else 0
  have hP_perm_mul : P_perm * P_permᵀ = 1 := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, P_perm, Matrix.of_apply,
      Matrix.one_apply]
    rw [Finset.sum_eq_single (σ i)]
    · by_cases hij : i = j
      · subst hij; simp
      · simp [hij]
    · intro k _ hk; simp [hk]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hP_perm_det : IsUnit P_perm.det := by
    have hdet : P_perm.det * P_perm.det = 1 := by
      have h := congrArg Matrix.det hP_perm_mul
      simpa [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] using h
    exact Units.isUnit ⟨P_perm.det, P_perm.det, hdet, hdet⟩
  have hP_perm_conj : ∀ M : Matrix (Fin N) (Fin N) (ZMod 8),
      P_perm * M * P_permᵀ = M.submatrix σ σ := fun M ↦ by
    ext i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, P_perm, Matrix.of_apply,
      Matrix.submatrix_apply]
    rw [Finset.sum_eq_single (σ j)]
    · simp only [↓reduceIte, mul_one]
      rw [Finset.sum_eq_single (σ i)]
      · simp
      · intro k _ hk; simp [hk]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro l _ hl; simp [hl]
    · intro h; exact absurd (Finset.mem_univ _) h
  let c : ZMod 8 := -((hj₀.unit⁻¹ : (ZMod 8)ˣ) : ZMod 8)
  have hc_unit : IsUnit c := hj₀.unit⁻¹.isUnit.neg
  let d : Fin N → ZMod 8 := fun i ↦ if i = 1 then c else 1
  let D : Matrix (Fin N) (Fin N) (ZMod 8) := Matrix.diagonal d
  have hD_det : IsUnit D.det := by
    rw [Matrix.det_diagonal, Finset.prod_eq_single 1]
    · simpa [d] using hc_unit
    · intro b _ hb; simp [d, hb]
    · intro h; exact absurd (Finset.mem_univ 1) h
  let P₁ : Matrix (Fin N) (Fin N) (ZMod 8) := D * P_perm
  have hP₁_det : IsUnit P₁.det := by rw [Matrix.det_mul]; exact hD_det.mul hP_perm_det
  let A₁ : Matrix (Fin N) (Fin N) (ZMod 8) := P₁ * A8 * P₁ᵀ
  let W₁8 : Matrix (Fin N) (Fin N) (ZMod 8) := P₁ * W8 * P₁ᵀ
  have hA₁_eq : A₁ = W₁8 - W₁8ᵀ := by
    simp only [A₁, W₁8, hA8_eq, Matrix.mul_sub, Matrix.sub_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, Matrix.mul_assoc]
  have hA₁_symm : A₁ᵀ = -A₁ := by
    calc A₁ᵀ = P₁ * A8ᵀ * P₁ᵀ := by simp [A₁, Matrix.transpose_mul, Matrix.mul_assoc]
      _ = -A₁ := by rw [hA8_symm]; simp [A₁]
  have hA₁_diag : ∀ i, A₁ i i = 0 := fun i ↦ by simp [hA₁_eq]
  have hA₁_01 : A₁ 0 1 = -1 := by
    have hmul : A₁ = D * (P_perm * A8 * P_permᵀ) * D := by
      simp only [A₁, P₁, D, Matrix.transpose_mul, Matrix.diagonal_transpose, Matrix.mul_assoc]
    rw [hmul, hP_perm_conj]
    simp only [D, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.submatrix_apply,
      d, hσ0, hσ1, h01_ne, ↓reduceIte, one_mul]
    calc A8 0 j₀ * c = -(A8 0 j₀ * ((hj₀.unit⁻¹ : (ZMod 8)ˣ) : ZMod 8)) := by
          simp only [c, mul_neg]
      _ = -1 := by
          have h1 : A8 0 j₀ = (hj₀.unit : ZMod 8) := hj₀.unit_spec.symm
          rw [h1, ← Units.val_mul, mul_inv_cancel, Units.val_one]
  have hA₁_10 : A₁ 1 0 = 1 := by
    have ht := congrFun (congrFun hA₁_symm 0) 1
    simp only [Matrix.transpose_apply, Matrix.neg_apply, hA₁_01, neg_neg] at ht
    exact ht
  let e : Fin 2 ⊕ Fin (2 * g) ≃ Fin N := finSumFinEquiv.trans (finCongr (by omega))
  let A₁_blk : Matrix (Fin 2 ⊕ Fin (2 * g)) (Fin 2 ⊕ Fin (2 * g)) (ZMod 8) := A₁.submatrix e e
  have hA₁_blk_symm : A₁_blkᵀ = -A₁_blk := by
    ext i j; simpa [A₁_blk] using congrFun (congrFun hA₁_symm (e i)) (e j)
  let J₂ : Matrix (Fin 2) (Fin 2) (ZMod 8) := Matrix.of ![![0, -1], ![1, 0]]
  have hJ₂_sq : J₂ * J₂ = -1 := by
    ext i j; fin_cases i <;> fin_cases j <;> decide
  have hJ₂_tr : J₂ᵀ = -J₂ := by
    ext i j; fin_cases i <;> fin_cases j <;> decide
  have hJ₂_det : J₂.det = 1 := by rw [Matrix.det_fin_two]; decide
  have he0 : e (Sum.inl 0) = 0 := Fin.ext rfl
  have he1 : e (Sum.inl 1) = 1 := Fin.ext rfl
  have hA₁_11 : A₁_blk.toBlocks₁₁ = J₂ := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.toBlocks₁₁, A₁_blk, J₂, he0, he1, hA₁_diag, hA₁_01, hA₁_10]
  have hA₁_21 : A₁_blk.toBlocks₂₁ = -A₁_blk.toBlocks₁₂ᵀ := by
    ext x j
    have h := congrFun (congrFun hA₁_blk_symm (Sum.inl j)) (Sum.inr x)
    simp only [Matrix.transpose_apply, Matrix.neg_apply] at h
    exact h
  let B8 := A₁_blk.toBlocks₁₂
  let U8 := A₁_blk.toBlocks₂₂
  have hA₁_blk_fb : A₁_blk = Matrix.fromBlocks J₂ B8 (-B8ᵀ) U8 := by
    have hfb := A₁_blk.fromBlocks_toBlocks.symm
    rwa [hA₁_11, hA₁_21] at hfb
  let E_blk : Matrix (Fin 2 ⊕ Fin (2 * g)) (Fin 2 ⊕ Fin (2 * g)) (ZMod 8) :=
    Matrix.fromBlocks 1 0 (-B8ᵀ * J₂) 1
  have hE_det : E_blk.det = 1 := by simp [E_blk]
  have hE_mul : E_blk * A₁_blk * E_blkᵀ =
      Matrix.fromBlocks J₂ 0 0 (U8 - B8ᵀ * J₂ * B8) := by
    rw [hA₁_blk_fb]
    simp only [E_blk, Matrix.fromBlocks_transpose, Matrix.transpose_one, Matrix.transpose_zero,
      Matrix.transpose_mul, Matrix.transpose_neg, Matrix.transpose_transpose, hJ₂_tr]
    simp only [Matrix.fromBlocks_multiply, Matrix.one_mul, Matrix.mul_one, Matrix.zero_mul,
      Matrix.mul_zero, add_zero, neg_zero, Matrix.neg_mul, Matrix.mul_neg, neg_neg]
    have h12 : J₂ * (J₂ * B8) + B8 = 0 := by
      rw [← Matrix.mul_assoc, hJ₂_sq, Matrix.neg_mul, Matrix.one_mul, neg_add_cancel]
    have h21 : -(B8ᵀ * J₂ * J₂) + -B8ᵀ = 0 := by
      rw [Matrix.mul_assoc, hJ₂_sq, Matrix.mul_neg, Matrix.mul_one, neg_neg, add_neg_cancel]
    rw [h12, h21, Matrix.zero_mul, zero_add]
    congr 1
    abel
  let P₂ : Matrix (Fin N) (Fin N) (ZMod 8) := E_blk.submatrix e.symm e.symm
  have hP₂_det : P₂.det = 1 := by simp [P₂, hE_det]
  let P8 : Matrix (Fin N) (Fin N) (ZMod 8) := P₂ * P₁
  have hP8_det : IsUnit P8.det := by
    rw [Matrix.det_mul, hP₂_det, one_mul]; exact hP₁_det
  let P_int : Matrix (Fin N) (Fin N) ℤ := P8.map fun z : ZMod 8 ↦ (z.val : ℤ)
  have hP_int_map : P_int.map (Int.castRingHom (ZMod 8)) = P8 := by
    ext i j; simp [P_int]
  have hP_int_det8 : ((P_int.det : ℤ) : ZMod 8) = P8.det := by
    change (Int.castRingHom (ZMod 8)) P_int.det = P8.det
    rw [RingHom.map_det, RingHom.mapMatrix_apply, hP_int_map]
  have hP_int_det2 : ((P_int.det : ℤ) : ZMod 2) ≠ 0 := by
    let π : ZMod 8 →+* ZMod 2 := ZMod.castHom (by decide : 2 ∣ 8) (ZMod 2)
    have hπ : π ((P_int.det : ℤ) : ZMod 8) = (P_int.det : ZMod 2) := by
      simp [π, map_intCast]
    rw [← hπ, hP_int_det8]
    exact (hP8_det.map π).ne_zero
  let W' : Matrix (Fin 2 ⊕ Fin (2 * g)) (Fin 2 ⊕ Fin (2 * g)) ℤ :=
    (P_int * W * P_intᵀ).submatrix e e
  have hW'_arf : TauCeti.KnotTheory.seifertArfInvariant W' =
      TauCeti.KnotTheory.seifertArfInvariant W := by
    rw [TauCeti.KnotTheory.seifertArfInvariant_submatrix_equiv,
      seifertArfInvariant_congr_of_odd_det P_int W hP_int_det2]
  have hW'_sym_det : (((W' + W'ᵀ).det : ℤ) : ZMod 8) = (((W + Wᵀ).det : ℤ) : ZMod 8) := by
    have hsum : W' + W'ᵀ = (P_int * (W + Wᵀ) * P_intᵀ).submatrix e e := by
      ext i j; simp [W', Matrix.mul_add, Matrix.add_mul, Matrix.transpose_mul, Matrix.mul_assoc]
    rw [hsum, Matrix.det_submatrix_equiv_self, Matrix.det_mul, Matrix.det_mul,
      Matrix.det_transpose]
    simp only [Int.cast_mul, hP_int_det8]
    rw [mul_comm P8.det _, mul_assoc, ← sq, zmod8_unit_sq_eq_one P8.det hP8_det, mul_one]
  have hdiff : W' - W'ᵀ = (P_int * (W - Wᵀ) * P_intᵀ).submatrix e e := by
    ext i j; simp [W', Matrix.mul_sub, Matrix.sub_mul, Matrix.transpose_mul, Matrix.mul_assoc]
  have hW'_diff : ((W' - W'ᵀ).map (Int.castRingHom (ZMod 8))) =
      Matrix.fromBlocks J₂ 0 0 (U8 - B8ᵀ * J₂ * B8) := by
    rw [hdiff, ← Matrix.submatrix_map, Matrix.map_mul, Matrix.map_mul, Matrix.transpose_map,
      hP_int_map]
    have hP8A : P8 * (W - Wᵀ).map (Int.castRingHom (ZMod 8)) * P8ᵀ = P₂ * A₁ * P₂ᵀ := by
      change (P₂ * P₁) * A8 * (P₂ * P₁)ᵀ = P₂ * (P₁ * A8 * P₁ᵀ) * P₂ᵀ
      simp only [Matrix.transpose_mul, Matrix.mul_assoc]
    have hA₁_sub : A₁ = A₁_blk.submatrix e.symm e.symm := by
      ext i j; simp [A₁_blk]
    have hP₂A₁ : P₂ * A₁ * P₂ᵀ = (E_blk * A₁_blk * E_blkᵀ).submatrix e.symm e.symm := by
      calc P₂ * A₁ * P₂ᵀ
          = (E_blk.submatrix e.symm e.symm) * (A₁_blk.submatrix e.symm e.symm) *
              (E_blkᵀ.submatrix e.symm e.symm) := by rw [hA₁_sub]; rfl
        _ = (E_blk * A₁_blk * E_blkᵀ).submatrix e.symm e.symm := by
              rw [Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv]
    rw [hP8A, hP₂A₁]
    have hsub_id : ∀ M : Matrix (Fin 2 ⊕ Fin (2 * g)) (Fin 2 ⊕ Fin (2 * g)) (ZMod 8),
        (M.submatrix e.symm e.symm).submatrix e e = M := fun M ↦ by
      ext i j; simp
    rw [hsub_id]
    exact hE_mul
  have h11 : (W'.toBlocks₁₁ - W'.toBlocks₁₁ᵀ).map (Int.castRingHom (ZMod 8)) = J₂ := by
    ext i j
    have h := congrFun (congrFun hW'_diff (Sum.inl i)) (Sum.inl j)
    simpa [Matrix.toBlocks₁₁] using h
  have h21 : (W'.toBlocks₂₁ - W'.toBlocks₁₂ᵀ).map (Int.castRingHom (ZMod 8)) = 0 := by
    ext i j
    have h := congrFun (congrFun hW'_diff (Sum.inr i)) (Sum.inl j)
    simpa [Matrix.toBlocks₂₁, Matrix.toBlocks₁₂] using h
  have h22 : (W'.toBlocks₂₂ - W'.toBlocks₂₂ᵀ).map (Int.castRingHom (ZMod 8)) =
      U8 - B8ᵀ * J₂ * B8 := by
    ext i j
    have h := congrFun (congrFun hW'_diff (Sum.inr i)) (Sum.inr j)
    simpa [Matrix.toBlocks₂₂] using h
  have hU_unit : IsUnit ((W'.toBlocks₂₂ - W'.toBlocks₂₂ᵀ).map (Int.castRingHom (ZMod 8))).det := by
    rw [h22]
    have hdet_eq : (Matrix.fromBlocks J₂ 0 0 (U8 - B8ᵀ * J₂ * B8)).det =
        (U8 - B8ᵀ * J₂ * B8).det := by
      rw [Matrix.det_fromBlocks_zero₂₁, hJ₂_det, one_mul]
    rw [← hdet_eq, ← hW'_diff]
    have hdiff_det : ((W' - W'ᵀ).map (Int.castRingHom (ZMod 8))).det = A8.det := by
      rw [hdiff, ← Matrix.submatrix_map, Matrix.det_submatrix_equiv_self, Matrix.map_mul,
        Matrix.map_mul, Matrix.transpose_map, hP_int_map, Matrix.det_mul, Matrix.det_mul,
        Matrix.det_transpose]
      change P8.det * A8.det * P8.det = A8.det
      rw [mul_comm P8.det A8.det, mul_assoc, ← sq, zmod8_unit_sq_eq_one P8.det hP8_det, mul_one]
    rw [hdiff_det]
    exact hunit
  exact ⟨W', hW'_arf, hW'_sym_det, h11, h21, hU_unit⟩

private lemma prod_add_four_zmod8 {α : Type*} [DecidableEq α] (s : Finset α)
    (f g : α → ZMod 8) :
    ∏ x ∈ s, (f x + 4 * g x) =
      (∏ x ∈ s, f x) + 4 * ∑ i ∈ s, g i * ∏ x ∈ s.erase i, f x := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
      have h16 : (16 : ZMod 8) = 0 := by decide
      rw [Finset.prod_cons, Finset.prod_cons, Finset.sum_cons, Finset.erase_cons, ih]
      have herase : ∑ x ∈ s, g x * ∏ y ∈ (Finset.cons a s ha).erase x, f y =
          f a * ∑ x ∈ s, g x * ∏ y ∈ s.erase x, f y := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x hx ↦ ?_
        have hxa : x ≠ a := fun h ↦ ha (h ▸ hx)
        have heq : (Finset.cons a s ha).erase x = insert a (s.erase x) := by
          ext y; simp only [Finset.mem_erase, Finset.mem_cons, Finset.mem_insert]
          exact ⟨fun ⟨hyx, hya⟩ ↦ hya.elim Or.inl fun hys ↦ Or.inr ⟨hyx, hys⟩,
            fun h ↦ h.elim (fun hya ↦ ⟨hya ▸ hxa.symm, Or.inl hya⟩)
              fun ⟨hyx, hys⟩ ↦ ⟨hyx, Or.inr hys⟩⟩
        rw [heq, Finset.prod_insert (fun h ↦ ha (Finset.mem_of_mem_erase h))]; ring
      rw [herase]
      calc (f a + 4 * g a) * ((∏ x ∈ s, f x) + 4 * ∑ i ∈ s, g i * ∏ x ∈ s.erase i, f x)
          = f a * (∏ x ∈ s, f x) +
              4 * (g a * (∏ x ∈ s, f x) + f a * ∑ x ∈ s, g x * ∏ y ∈ s.erase x, f y) +
              16 * (g a * ∑ i ∈ s, g i * ∏ x ∈ s.erase i, f x) := by ring
        _ = _ := by rw [h16]; ring

private lemma det_add_four_mul_symm_zmod8 {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M L : Matrix ι ι (ZMod 8)} (hM : Mᵀ = M) (hL : Lᵀ = L)
    (hdiag : ∀ i, (4 : ZMod 8) * L i i = 0) :
    (M + (4 : ZMod 8) • L).det = M.det := by
  have heps : ∀ σ : Equiv.Perm ι, (Equiv.Perm.sign σ : ZMod 8) * 4 = 4 := fun σ ↦ by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> rw [h] <;> decide
  have hterm : ∀ σ : Equiv.Perm ι,
      Equiv.Perm.sign σ • (∏ i : ι, (M + (4 : ZMod 8) • L) (σ i) i) =
        Equiv.Perm.sign σ • (∏ i : ι, M (σ i) i) +
          ∑ i : ι, (4 : ZMod 8) * L (σ i) i * ∏ j ∈ Finset.univ.erase i, M (σ j) j := fun σ ↦ by
    have hpr : (∏ i : ι, (M + (4 : ZMod 8) • L) (σ i) i) =
        ∏ i : ι, (M (σ i) i + 4 * L (σ i) i) := rfl
    rw [hpr, Units.smul_def, Units.smul_def, zsmul_eq_mul, zsmul_eq_mul,
      prod_add_four_zmod8, mul_add, ← mul_assoc, heps, Finset.mul_sum]
    exact congrArg _ (Finset.sum_congr rfl fun i _ ↦ by ring)
  have hsum : (M + (4 : ZMod 8) • L).det = M.det +
      ∑ p : Equiv.Perm ι × ι,
        (4 : ZMod 8) * L (p.1 p.2) p.2 * ∏ j ∈ Finset.univ.erase p.2, M (p.1 j) j := by
    rw [Matrix.det_apply, Matrix.det_apply, Fintype.sum_prod_type, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun σ _ ↦ hterm σ
  suffices hzero : ∑ p : Equiv.Perm ι × ι,
      (4 : ZMod 8) * L (p.1 p.2) p.2 * ∏ j ∈ Finset.univ.erase p.2, M (p.1 j) j = 0 by
    rw [hsum, hzero, add_zero]
  refine Finset.sum_ninvolution (fun p : Equiv.Perm ι × ι ↦ (p.1⁻¹, p.1 p.2)) ?_ ?_ ?_ ?_
  · rintro ⟨σ, i⟩
    have hLsym : L (σ⁻¹ (σ i)) (σ i) = L (σ i) i := by
      simpa [Matrix.transpose_apply] using congrFun (congrFun hL (σ i)) i
    have hprod : ∏ j ∈ Finset.univ.erase (σ i), M (σ⁻¹ j) j =
        ∏ k ∈ Finset.univ.erase i, M (σ k) k := by
      refine Finset.prod_bij (fun j _ ↦ σ⁻¹ j) ?_ ?_ ?_ ?_
      · intro j hj
        simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hj ⊢
        exact fun h ↦ hj (by simpa using congrArg σ h)
      · intro a _ b _ h; exact σ⁻¹.injective h
      · intro k hk
        simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hk
        exact ⟨σ k, Finset.mem_erase.mpr ⟨σ.injective.ne hk, Finset.mem_univ _⟩, by simp⟩
      · intro j _; simpa [Matrix.transpose_apply] using congrFun (congrFun hM j) (σ⁻¹ j)
    simp only; rw [hLsym, hprod]
    have h8 : (8 : ZMod 8) = 0 := by decide
    calc (4 : ZMod 8) * L (σ i) i * (∏ k ∈ Finset.univ.erase i, M (σ k) k) +
          4 * L (σ i) i * ∏ k ∈ Finset.univ.erase i, M (σ k) k
        = 8 * (L (σ i) i * ∏ k ∈ Finset.univ.erase i, M (σ k) k) := by ring
      _ = 0 := by rw [h8, zero_mul]
  · rintro ⟨σ, i⟩ hne heq; exact hne (by simp only; rw [(Prod.mk.inj heq).2, hdiag, zero_mul])
  · intro _; exact Finset.mem_univ _
  · rintro ⟨σ, i⟩; ext <;> simp

private def symS8 (a b d : ZMod 8) : Matrix (Fin 2) (Fin 2) (ZMod 8) :=
  Matrix.of ![![2 * a, 2 * b - 1], ![2 * b - 1, 2 * d]]

private def invSymS8 (a b d : ZMod 8) : Matrix (Fin 2) (Fin 2) (ZMod 8) :=
  (4 * a * d - 1) • Matrix.of ![![2 * d, 1 - 2 * b], ![1 - 2 * b, 2 * a]]

private def swapFin2Z8 : Matrix (Fin 2) (Fin 2) (ZMod 8) := Matrix.of ![![0, 1], ![1, 0]]

private lemma odd_zmod8_sq (b : ZMod 8) : (2 * b - 1) ^ 2 = 1 := by revert b; decide

private lemma det_symS8 (a b d : ZMod 8) : (symS8 a b d).det = 4 * a * d - 1 := by
  rw [Matrix.det_fin_two]
  simp only [symS8, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue]
  calc 2 * a * (2 * d) - (2 * b - 1) * (2 * b - 1) = 4 * a * d - (2 * b - 1) ^ 2 := by ring
    _ = 4 * a * d - 1 := by rw [odd_zmod8_sq]

private lemma invSymS8_mul (a b d : ZMod 8) : invSymS8 a b d * symS8 a b d = 1 := by
  have hsq : (4 * a * d - 1) ^ 2 = 1 := by revert a d; decide
  have h2b := odd_zmod8_sq b
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [invSymS8, symS8, Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.mul_apply,
      Fin.sum_univ_two, Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, smul_eq_mul, Matrix.one_apply_eq, Matrix.one_apply_ne, ne_eq,
      Fin.zero_eq_one_iff, Nat.succ_ne_self, not_false_eq_true, one_ne_zero]
  · linear_combination (4 * a * d - 1) * (-h2b) + hsq
  · ring
  · ring
  · linear_combination (4 * a * d - 1) * (-h2b) + hsq

private lemma four_smul_invSymS8 (a b d : ZMod 8) :
    (4 : ZMod 8) • invSymS8 a b d = (4 : ZMod 8) • swapFin2Z8 := by
  have h8 : (8 : ZMod 8) = 0 := by decide
  have h16 : (16 : ZMod 8) = 0 := by decide
  have hm4 : (-4 : ZMod 8) = 4 := by decide
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [invSymS8, swapFin2Z8, Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.smul_apply,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul, mul_zero, mul_one]
  · linear_combination ((4 * a * d - 1) * d) * h8
  · linear_combination hm4 + b * h8 + (a * d * (1 - 2 * b)) * h16
  · linear_combination hm4 + b * h8 + (a * d * (1 - 2 * b)) * h16
  · linear_combination ((4 * a * d - 1) * a) * h8

private lemma det_add_transpose_block_zmod8_mod {n : ℕ}
    {A : Matrix (Fin 2) (Fin 2) ℤ} {B : Matrix (Fin 2) (Fin n) ℤ}
    {C : Matrix (Fin n) (Fin 2) ℤ} {U : Matrix (Fin n) (Fin n) ℤ}
    (hA : (A - Aᵀ).map (Int.castRingHom (ZMod 8)) = Matrix.of ![![0, -1], ![1, 0]])
    (hCB : (C - Bᵀ).map (Int.castRingHom (ZMod 8)) = 0) :
    (((Matrix.fromBlocks A B C U + (Matrix.fromBlocks A B C U)ᵀ).det : ℤ) : ZMod 8) =
      (4 * (A 0 0 : ZMod 8) * (A 1 1 : ZMod 8) - 1) * (((U + Uᵀ).det : ℤ) : ZMod 8) := by
  have ha01 : (A 0 1 : ZMod 8) - (A 1 0 : ZMod 8) = -1 := by
    simpa using congrFun (congrFun hA 0) 1
  have h01 : (A 0 1 : ZMod 8) + (A 1 0 : ZMod 8) = 2 * (A 1 0 : ZMod 8) - 1 := by
    linear_combination ha01
  have h10 : (A 1 0 : ZMod 8) + (A 0 1 : ZMod 8) = 2 * (A 1 0 : ZMod 8) - 1 := by
    linear_combination ha01
  have hA8 : ((A + Aᵀ).map (Int.castRingHom (ZMod 8))) = symS8 (A 0 0) (A 1 0) (A 1 1) := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp only [symS8, Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.map_apply, Matrix.add_apply,
        Matrix.transpose_apply, Int.coe_castRingHom, Int.cast_add, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one]
    · ring
    · exact h01
    · exact h10
    · ring
  have hC8 : ∀ i j, (C i j : ZMod 8) = (B j i : ZMod 8) := fun i j ↦ by
    have h := congrFun (congrFun hCB i) j
    simp only [Matrix.map_apply, Matrix.sub_apply, Matrix.transpose_apply,
      Int.coe_castRingHom, Int.cast_sub, Matrix.zero_apply, sub_eq_zero] at h
    exact h
  let B8 : Matrix (Fin 2) (Fin n) (ZMod 8) := B.map (Int.castRingHom (ZMod 8))
  let U8 : Matrix (Fin n) (Fin n) (ZMod 8) := (U + Uᵀ).map (Int.castRingHom (ZMod 8))
  let T : Matrix (Fin 2) (Fin 2) (ZMod 8) := invSymS8 (A 0 0) (A 1 0) (A 1 1)
  let S : Matrix (Fin 2) (Fin 2) (ZMod 8) := symS8 (A 0 0) (A 1 0) (A 1 1)
  let L' : Matrix (Fin n) (Fin n) (ZMod 8) := B8ᵀ * swapFin2Z8 * B8
  have hmap : ((Matrix.fromBlocks A B C U + (Matrix.fromBlocks A B C U)ᵀ).map
      (Int.castRingHom (ZMod 8))) =
      Matrix.fromBlocks S ((2 : ZMod 8) • B8) ((2 : ZMod 8) • B8ᵀ) U8 := by
    have hfb : Matrix.fromBlocks A B C U + (Matrix.fromBlocks A B C U)ᵀ =
        Matrix.fromBlocks (A + Aᵀ) (B + Cᵀ) (C + Bᵀ) (U + Uᵀ) := by
      simp [Matrix.fromBlocks_transpose, Matrix.fromBlocks_add]
    rw [hfb]; ext (i | i) (j | j)
    · exact congrFun (congrFun hA8 i) j
    · simp [B8, hC8 j i, two_mul]
    · simp [B8, hC8 i j, two_mul]
    · rfl
  let Q : Matrix (Fin 2 ⊕ Fin n) (Fin 2 ⊕ Fin n) (ZMod 8) :=
    Matrix.fromBlocks 1 0 ((6 : ZMod 8) • (B8ᵀ * T)) 1
  have hQdet : Q.det = 1 := by simp [Q]
  have hQmul : Q * Matrix.fromBlocks S ((2 : ZMod 8) • B8) ((2 : ZMod 8) • B8ᵀ) U8 =
      Matrix.fromBlocks S ((2 : ZMod 8) • B8) 0 (U8 + (4 : ZMod 8) • L') := by
    simp only [Q, Matrix.fromBlocks_multiply, Matrix.one_mul, Matrix.zero_mul, add_zero]
    have h62 : (6 : ZMod 8) + 2 = 0 := by decide
    have hbl : (6 : ZMod 8) • (B8ᵀ * T) * S + (2 : ZMod 8) • B8ᵀ = 0 := by
      rw [Matrix.smul_mul, Matrix.mul_assoc, invSymS8_mul, Matrix.mul_one, ← add_smul, h62,
        zero_smul]
    have hbr : (6 : ZMod 8) • (B8ᵀ * T) * ((2 : ZMod 8) • B8) + U8 = U8 + (4 : ZMod 8) • L' := by
      have h12 : (12 : ZMod 8) = 4 := by decide
      have hprod : (6 : ZMod 8) • (B8ᵀ * T) * ((2 : ZMod 8) • B8) =
          B8ᵀ * ((4 : ZMod 8) • T) * B8 := by
        ext i j; simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul]
        calc 2 * (6 * (B8ᵀ * T * B8) i j) = (12 : ZMod 8) * (B8ᵀ * T * B8) i j := by ring
          _ = 4 * (B8ᵀ * T * B8) i j := by rw [h12]
      rw [hprod, four_smul_invSymS8, Matrix.mul_smul, Matrix.smul_mul, add_comm]
    rw [hbl, hbr]
  have hU8symm : U8ᵀ = U8 := by ext i j; simp [U8, add_comm]
  have hL'symm : L'ᵀ = L' := by
    have hJ : swapFin2Z8ᵀ = swapFin2Z8 := by ext i j; fin_cases i <;> fin_cases j <;> rfl
    calc L'ᵀ = B8ᵀ * (swapFin2Z8ᵀ * B8) := by simp [L', Matrix.transpose_mul, Matrix.mul_assoc]
      _ = L' := by rw [hJ, ← Matrix.mul_assoc]
  have hL'diag : ∀ i, (4 : ZMod 8) * L' i i = 0 := fun i ↦ by
    have h8 : (8 : ZMod 8) = 0 := by decide
    have hentry : L' i i = B8 1 i * B8 0 i + B8 0 i * B8 1 i := by
      simp [L', swapFin2Z8, Matrix.mul_apply, Fin.sum_univ_two]
    rw [hentry]
    calc (4 : ZMod 8) * (B8 1 i * B8 0 i + B8 0 i * B8 1 i) = 8 * (B8 0 i * B8 1 i) := by ring
      _ = 0 := by rw [h8, zero_mul]
  have hdetQ := congrArg Matrix.det hQmul
  rw [Matrix.det_mul, hQdet, one_mul, Matrix.det_fromBlocks_zero₂₁,
    det_add_four_mul_symm_zmod8 hU8symm hL'symm hL'diag, det_symS8] at hdetQ
  have hcast {K : Type} [Fintype K] [DecidableEq K] (M : Matrix K K ℤ) :
      ((M.det : ℤ) : ZMod 8) = (M.map (Int.castRingHom (ZMod 8))).det := by
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, Int.coe_castRingHom]
  rw [hcast (Matrix.fromBlocks A B C U + (Matrix.fromBlocks A B C U)ᵀ), hmap, hdetQ,
    hcast (U + Uᵀ)]

private lemma seifertArfInvariant_plane_of_sub_transpose_zmod8 {A : Matrix (Fin 2) (Fin 2) ℤ}
    (hA : (A - Aᵀ).map (Int.castRingHom (ZMod 8)) = Matrix.of ![![0, -1], ![1, 0]]) :
    TauCeti.KnotTheory.seifertArfInvariant A = (A 0 0 : ZMod 2) * (A 1 1 : ZMod 2) := by
  let π : ZMod 8 →+* ZMod 2 := ZMod.castHom (by decide : 2 ∣ 8) (ZMod 2)
  have h01 : (A 0 1 : ZMod 2) + (A 1 0 : ZMod 2) = 1 := by
    have h := congrArg π (congrFun (congrFun hA 0) 1)
    have hsub : ∀ u v : ZMod 2, u - v = u + v := by decide
    have hπ1 : π (-1) = 1 := by decide
    simpa [π, hsub, hπ1, map_intCast] using h
  have hc2 : ∀ c : ZMod 2, c * c = c := by decide
  have hquad : ∀ x : Fin 2 → ZMod 2,
      TauCeti.KnotTheory.seifertModTwoQuad A x =
        x 0 * (A 0 0 : ZMod 2) + x 1 * (A 1 1 : ZMod 2) + x 0 * x 1 := fun x ↦ by
    simp only [TauCeti.KnotTheory.seifertModTwoQuad_def, Fin.sum_univ_two, Fin.isValue]
    calc x 0 * (A 0 0 : ZMod 2) * x 0 + x 0 * (A 0 1 : ZMod 2) * x 1 +
          (x 1 * (A 1 0 : ZMod 2) * x 0 + x 1 * (A 1 1 : ZMod 2) * x 1)
        = (x 0 * x 0) * (A 0 0 : ZMod 2) + (x 1 * x 1) * (A 1 1 : ZMod 2) +
            x 0 * x 1 * ((A 0 1 : ZMod 2) + (A 1 0 : ZMod 2)) := by ring
      _ = x 0 * (A 0 0 : ZMod 2) + x 1 * (A 1 1 : ZMod 2) + x 0 * x 1 := by
            rw [hc2, hc2, h01, mul_one]
  have hgauss : TauCeti.KnotTheory.seifertArfGaussSum A =
      (-1 : ℤ) ^ ((A 0 0 : ZMod 2) * (A 1 1 : ZMod 2)).val * 2 := by
    rw [TauCeti.KnotTheory.seifertArfGaussSum_def]
    simp_rw [hquad]
    have heq := (finTwoArrowEquiv (ZMod 2)).sum_comp fun p : ZMod 2 × ZMod 2 ↦
      (-1 : ℤ) ^ (p.1 * (A 0 0 : ZMod 2) + p.2 * (A 1 1 : ZMod 2) + p.1 * p.2).val
    change (∑ x : Fin 2 → ZMod 2,
      (-1 : ℤ) ^ (x 0 * (A 0 0 : ZMod 2) + x 1 * (A 1 1 : ZMod 2) + x 0 * x 1).val) = _ at heq
    rw [heq, TauCeti.KnotTheory.sum_plane_arf_gauss, mul_comm]
  exact TauCeti.KnotTheory.seifertArfInvariant_eq_of_gaussSum_eq (by decide) hgauss

private lemma neg_one_pow_val_add_zmod2 (x y : ZMod 2) :
    (-1 : ℤ) ^ (x + y).val = (-1 : ℤ) ^ x.val * (-1 : ℤ) ^ y.val := by
  revert x y; decide

private lemma seifertArfInvariant_fromBlocks_mod8 {n : ℕ}
    {A : Matrix (Fin 2) (Fin 2) ℤ} {B : Matrix (Fin 2) (Fin n) ℤ}
    {C : Matrix (Fin n) (Fin 2) ℤ} {U : Matrix (Fin n) (Fin n) ℤ}
    (hA : (A - Aᵀ).map (Int.castRingHom (ZMod 8)) = Matrix.of ![![0, -1], ![1, 0]])
    (hCB : (C - Bᵀ).map (Int.castRingHom (ZMod 8)) = 0)
    (hU : IsUnit ((U - Uᵀ).map (Int.castRingHom (ZMod 8))).det) :
    TauCeti.KnotTheory.seifertArfInvariant (Matrix.fromBlocks A B C U) =
      TauCeti.KnotTheory.seifertArfInvariant A + TauCeti.KnotTheory.seifertArfInvariant U := by
  let π : ZMod 8 →+* ZMod 2 := ZMod.castHom (by decide : 2 ∣ 8) (ZMod 2)
  have hCB2 : ∀ (i : Fin n) (j : Fin 2), (C i j : ZMod 2) = (B j i : ZMod 2) := fun i j ↦ by
    have h := congrArg π (congrFun (congrFun hCB i) j)
    simpa [π, sub_eq_zero, map_intCast] using h
  have hquad : ∀ (u : Fin 2 → ZMod 2) (v : Fin n → ZMod 2),
      TauCeti.KnotTheory.seifertModTwoQuad (Matrix.fromBlocks A B C U) (Sum.elim u v) =
        TauCeti.KnotTheory.seifertModTwoQuad A u +
          TauCeti.KnotTheory.seifertModTwoQuad U v := fun u v ↦ by
    have h2 : ∀ z : ZMod 2, z + z = 0 := by decide
    simp only [TauCeti.KnotTheory.seifertModTwoQuad_def, Fintype.sum_sum_type, Sum.elim_inl,
      Sum.elim_inr, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
      Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Finset.sum_add_distrib]
    have hcross : (∑ i : Fin 2, ∑ j : Fin n, u i * (B i j : ZMod 2) * v j) +
        (∑ j : Fin n, ∑ i : Fin 2, v j * (C j i : ZMod 2) * u i) = 0 := by
      rw [Finset.sum_comm (f := fun j i ↦ v j * (C j i : ZMod 2) * u i), ← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [hCB2 j i]
      have hm : v j * (B i j : ZMod 2) * u i = u i * (B i j : ZMod 2) * v j := by ring
      rw [hm, h2]
    calc (∑ a₁, ∑ a₁_1, u a₁ * (A a₁ a₁_1 : ZMod 2) * u a₁_1 +
          ∑ a₂, ∑ a₁, v a₂ * (C a₂ a₁ : ZMod 2) * u a₁) +
        (∑ a₁, ∑ a₂, u a₁ * (B a₁ a₂ : ZMod 2) * v a₂ +
          ∑ a₂, ∑ a₂_1, v a₂ * (U a₂ a₂_1 : ZMod 2) * v a₂_1)
        = (∑ a₁, ∑ a₁_1, u a₁ * (A a₁ a₁_1 : ZMod 2) * u a₁_1 +
            ∑ a₂, ∑ a₂_1, v a₂ * (U a₂ a₂_1 : ZMod 2) * v a₂_1) +
          ((∑ i, ∑ j, u i * (B i j : ZMod 2) * v j) +
            ∑ j, ∑ i, v j * (C j i : ZMod 2) * u i) := by ring
      _ = _ := by rw [hcross, add_zero]
  have hgauss : TauCeti.KnotTheory.seifertArfGaussSum (Matrix.fromBlocks A B C U) =
      TauCeti.KnotTheory.seifertArfGaussSum A *
        TauCeti.KnotTheory.seifertArfGaussSum U := by
    classical
    simp only [TauCeti.KnotTheory.seifertArfGaussSum_def]
    let e : ((Fin 2 → ZMod 2) × (Fin n → ZMod 2)) ≃ (Fin 2 ⊕ Fin n → ZMod 2) :=
      (Equiv.sumArrowEquivProdArrow (Fin 2) (Fin n) (ZMod 2)).symm
    have hreindex : (∑ z : Fin 2 ⊕ Fin n → ZMod 2,
        (-1 : ℤ) ^ (TauCeti.KnotTheory.seifertModTwoQuad
          (Matrix.fromBlocks A B C U) z).val) =
        ∑ p : (Fin 2 → ZMod 2) × (Fin n → ZMod 2),
          (-1 : ℤ) ^ (TauCeti.KnotTheory.seifertModTwoQuad
            (Matrix.fromBlocks A B C U) (e p)).val :=
      Fintype.sum_equiv e.symm _ _ fun z ↦ by rw [e.apply_symm_apply]
    rw [hreindex, Fintype.sum_prod_type]
    have hterm : ∀ (u : Fin 2 → ZMod 2) (v : Fin n → ZMod 2),
        (-1 : ℤ) ^ (TauCeti.KnotTheory.seifertModTwoQuad
            (Matrix.fromBlocks A B C U) (e (u, v))).val =
          (-1 : ℤ) ^ (TauCeti.KnotTheory.seifertModTwoQuad A u).val *
            (-1 : ℤ) ^ (TauCeti.KnotTheory.seifertModTwoQuad U v).val := fun u v ↦ by
      change (-1 : ℤ) ^ (TauCeti.KnotTheory.seifertModTwoQuad
        (Matrix.fromBlocks A B C U) (Sum.elim u v)).val = _
      rw [hquad, neg_one_pow_val_add_zmod2]
    simp_rw [hterm, ← Finset.mul_sum, ← Finset.sum_mul]
  have hAodd : (((A - Aᵀ).det : ℤ) : ZMod 2) ≠ 0 := by
    have hdet : ((A - Aᵀ).det : ZMod 8) = 1 := by
      change (Int.castRingHom (ZMod 8)) (A - Aᵀ).det = 1
      rw [RingHom.map_det, RingHom.mapMatrix_apply, hA, Matrix.det_fin_two]
      decide
    have h := congrArg π hdet
    simp only [π, map_intCast, map_one] at h
    rw [h]; decide
  have hUodd : (((U - Uᵀ).det : ℤ) : ZMod 2) ≠ 0 := by
    have hdet8 : ((U - Uᵀ).det : ZMod 8) = ((U - Uᵀ).map (Int.castRingHom (ZMod 8))).det := by
      rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]; rfl
    have hπ : π ((U - Uᵀ).det : ZMod 8) = ((U - Uᵀ).det : ZMod 2) := by simp [π, map_intCast]
    rw [← hπ, hdet8]
    exact (hU.map π).ne_zero
  obtain ⟨gA, -, hcA, -⟩ := TauCeti.KnotTheory.exists_symplecticBasis_seifertModTwoBilin hAodd
  obtain ⟨gU, -, hcU, -⟩ := TauCeti.KnotTheory.exists_symplecticBasis_seifertModTwoBilin hUodd
  have hGA := TauCeti.KnotTheory.seifertArfGaussSum_eq hAodd
  have hGU := TauCeti.KnotTheory.seifertArfGaussSum_eq hUodd
  rw [(by omega : Fintype.card (Fin 2) / 2 = gA)] at hGA
  rw [(by omega : Fintype.card (Fin n) / 2 = gU)] at hGU
  have hprod : TauCeti.KnotTheory.seifertArfGaussSum (Matrix.fromBlocks A B C U) =
      (-1 : ℤ) ^ (TauCeti.KnotTheory.seifertArfInvariant A +
        TauCeti.KnotTheory.seifertArfInvariant U).val * (2 : ℤ) ^ (gA + gU) := by
    rw [hgauss, hGA, hGU, neg_one_pow_val_add_zmod2, pow_add]; ring
  exact TauCeti.KnotTheory.seifertArfInvariant_eq_of_gaussSum_eq (by positivity) hprod

private lemma four_mul_int_eq_four_mul_zmod2_val (x : ℤ) :
    (4 : ZMod 8) * (x : ZMod 8) = 4 * ((x : ZMod 2).val : ZMod 8) := by
  have h2 : (2 : ZMod 2) = 0 := by decide
  have h8 : (8 : ZMod 8) = 0 := by decide
  rcases Int.even_or_odd x with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have hm2 : ((m + m : ℤ) : ZMod 2) = 0 := by
      push_cast; linear_combination (m : ZMod 2) * h2
    rw [hm2, ZMod.val_zero, Nat.cast_zero, mul_zero]; push_cast
    linear_combination (m : ZMod 8) * h8
  · have hm2 : ((2 * m + 1 : ℤ) : ZMod 2) = 1 := by push_cast; rw [h2, zero_mul, zero_add]
    rw [hm2, ZMod.val_one, Nat.cast_one, mul_one]; push_cast
    linear_combination (m : ZMod 8) * h8

private lemma one_add_four_val_mul (x y : ZMod 2) :
    (1 + 4 * (x.val : ZMod 8)) * (1 + 4 * (y.val : ZMod 8)) =
      1 + 4 * ((x + y).val : ZMod 8) := by revert x y; decide

private lemma det_add_transpose_zmod8_of_isUnit_sub :
    ∀ g : ℕ, ∀ V : Matrix (Fin (2 * g)) (Fin (2 * g)) ℤ,
      IsUnit ((V - Vᵀ).map (Int.castRingHom (ZMod 8))).det →
      (((-1 : ℤ) ^ g * (V + Vᵀ).det : ℤ) : ZMod 8) =
        1 + 4 * ((TauCeti.KnotTheory.seifertArfInvariant V).val : ZMod 8)
  | 0, V, _ => by simp
  | g + 1, V, hunit => by
      obtain ⟨W', hW'_arf, hW'_det, h11, h21, hU_unit⟩ := zmod8_skew_split_step V hunit
      let A := W'.toBlocks₁₁
      let B := W'.toBlocks₁₂
      let C := W'.toBlocks₂₁
      let U := W'.toBlocks₂₂
      have hW'_fb : W' = Matrix.fromBlocks A B C U := W'.fromBlocks_toBlocks.symm
      have harfW : TauCeti.KnotTheory.seifertArfInvariant W' =
          TauCeti.KnotTheory.seifertArfInvariant A + TauCeti.KnotTheory.seifertArfInvariant U := by
        rw [hW'_fb]; exact seifertArfInvariant_fromBlocks_mod8 h11 h21 hU_unit
      have harfA : TauCeti.KnotTheory.seifertArfInvariant A = (A 0 0 : ZMod 2) * (A 1 1 : ZMod 2) :=
        seifertArfInvariant_plane_of_sub_transpose_zmod8 h11
      have h4A : 1 - (4 : ZMod 8) * (A 0 0 : ZMod 8) * (A 1 1 : ZMod 8) =
          1 + 4 * ((TauCeti.KnotTheory.seifertArfInvariant A).val : ZMod 8) := by
        have h8 : (-4 : ZMod 8) = 4 := by decide
        have hcast : ((A 0 0 * A 1 1 : ℤ) : ZMod 2) = TauCeti.KnotTheory.seifertArfInvariant A := by
          rw [harfA, Int.cast_mul]
        calc 1 - (4 : ZMod 8) * (A 0 0 : ZMod 8) * (A 1 1 : ZMod 8)
            = 1 + (-4 : ZMod 8) * ((A 0 0 * A 1 1 : ℤ) : ZMod 8) := by push_cast; ring
          _ = 1 + 4 * (((A 0 0 * A 1 1 : ℤ) : ZMod 2).val : ZMod 8) := by
                rw [h8, four_mul_int_eq_four_mul_zmod2_val]
          _ = 1 + 4 * ((TauCeti.KnotTheory.seifertArfInvariant A).val : ZMod 8) := by rw [hcast]
      have hrec := det_add_transpose_zmod8_of_isUnit_sub g U hU_unit
      have hblk := det_add_transpose_block_zmod8_mod (U := U) h11 h21
      rw [← hW'_fb, hW'_det] at hblk
      calc (((-1 : ℤ) ^ (g + 1) * (V + Vᵀ).det : ℤ) : ZMod 8)
          = -((-1 : ZMod 8) ^ g * (((V + Vᵀ).det : ℤ) : ZMod 8)) := by push_cast; ring
        _ = (1 - 4 * (A 0 0 : ZMod 8) * (A 1 1 : ZMod 8)) *
              (((-1 : ℤ) ^ g * (U + Uᵀ).det : ℤ) : ZMod 8) := by rw [hblk]; push_cast; ring
        _ = (1 + 4 * ((TauCeti.KnotTheory.seifertArfInvariant A).val : ZMod 8)) *
              (1 + 4 * ((TauCeti.KnotTheory.seifertArfInvariant U).val : ZMod 8)) := by
            rw [h4A, hrec]
        _ = 1 + 4 * ((TauCeti.KnotTheory.seifertArfInvariant W').val : ZMod 8) := by
            rw [harfW, one_add_four_val_mul]
        _ = 1 + 4 * ((TauCeti.KnotTheory.seifertArfInvariant V).val : ZMod 8) := by rw [hW'_arf]

private lemma eval₂_neg_one_alexander_eq_det_even {ι : Type*} [Fintype ι] [DecidableEq ι]
    {g : ℕ} (V : Matrix ι ι ℤ) (hcard : Fintype.card ι = 2 * g) :
    LaurentPolynomial.eval₂ (RingHom.id ℤ) (-1 : ℤˣ) (TauCeti.KnotTheory.alexander V) =
      (-1 : ℤ) ^ g * (V + Vᵀ).det := by
  rw [TauCeti.KnotTheory.eval₂_alexander, hcard, Nat.mul_div_cancel_left _ (by decide)]
  have hm1_inv : ((-1 : ℤˣ) ^ (-(g : ℤ))).val = (-1 : ℤ) ^ g := by
    have hinv : (-1 : ℤˣ)⁻¹ = -1 := by decide
    rw [zpow_neg, zpow_natCast, ← inv_pow, hinv, Units.val_pow_eq_pow_val, Units.val_neg,
      Units.val_one]
  have hmat : ((-1 : ℤ) • V.map (RingHom.id ℤ) - (V.map (RingHom.id ℤ))ᵀ) = -(V + Vᵀ) := by
    ext i j; simp; ring
  rw [hm1_inv, Units.val_neg, Units.val_one, hmat, Matrix.det_neg, hcard, pow_mul, neg_one_sq,
    one_pow, one_mul]

private lemma seifertArfInvariant_eq_coeff_two_conwayPolynomial
    {ι : Type*} [Fintype ι] [DecidableEq ι] {V : Matrix ι ι ℤ} (hV : (V - Vᵀ).det = 1) :
    TauCeti.KnotTheory.seifertArfInvariant V = (V.conwayPolynomial.coeff 2 : ZMod 2) := by
  obtain ⟨g, hg⟩ := even_card_of_det_sub_transpose_eq_one V hV
  have hcard : Fintype.card ι = 2 * g := by omega
  let e' : Fin (2 * g) ≃ ι := (finCongr hcard.symm).trans (Fintype.equivFin ι).symm
  let V' : Matrix (Fin (2 * g)) (Fin (2 * g)) ℤ := V.submatrix e' e'
  have hV'_det : (V' - V'ᵀ).det = 1 := by
    have hsub : V' - V'ᵀ = (V - Vᵀ).submatrix e' e' := rfl
    rw [hsub, Matrix.det_submatrix_equiv_self, hV]
  have hV'_unit : IsUnit ((V' - V'ᵀ).map (Int.castRingHom (ZMod 8))).det := by
    have hdet : ((V' - V'ᵀ).map (Int.castRingHom (ZMod 8))).det = 1 := by
      rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, hV'_det, map_one]
    rw [hdet]; exact isUnit_one
  have harf_eq : TauCeti.KnotTheory.seifertArfInvariant V' =
      TauCeti.KnotTheory.seifertArfInvariant V :=
    TauCeti.KnotTheory.seifertArfInvariant_submatrix_equiv e' V
  have hdet_eq : (V' + V'ᵀ).det = (V + Vᵀ).det := by
    have hsub : V' + V'ᵀ = (V + Vᵀ).submatrix e' e' := rfl
    rw [hsub, Matrix.det_submatrix_equiv_self]
  have hz8_arf := det_add_transpose_zmod8_of_isUnit_sub g V' hV'_unit
  rw [harf_eq, hdet_eq, ← eval₂_neg_one_alexander_eq_det_even V hcard] at hz8_arf
  have hmod16 := eval₂_neg_one_alexander_modEq_sixteen V hV
  have hmod8 : LaurentPolynomial.eval₂ (RingHom.id ℤ) (-1 : ℤˣ)
      (TauCeti.KnotTheory.alexander V) ≡ 1 - 4 * V.conwayPolynomial.coeff 2 [ZMOD 8] :=
    hmod16.of_dvd (by decide)
  have hz8_cw : (LaurentPolynomial.eval₂ (RingHom.id ℤ) (-1 : ℤˣ)
      (TauCeti.KnotTheory.alexander V) : ZMod 8) =
      1 + 4 * ((V.conwayPolynomial.coeff 2 : ZMod 2).val : ZMod 8) := by
    have hz := (ZMod.intCast_eq_intCast_iff _ _ 8).mpr hmod8
    push_cast at hz
    have hm4 : (-4 : ZMod 8) = 4 := by decide
    calc (LaurentPolynomial.eval₂ (RingHom.id ℤ) (-1 : ℤˣ)
          (TauCeti.KnotTheory.alexander V) : ZMod 8)
        = 1 - 4 * (V.conwayPolynomial.coeff 2 : ZMod 8) := hz
      _ = 1 + (-4 : ZMod 8) * (V.conwayPolynomial.coeff 2 : ZMod 8) := by ring
      _ = 1 + 4 * ((V.conwayPolynomial.coeff 2 : ZMod 2).val : ZMod 8) := by
          rw [hm4, four_mul_int_eq_four_mul_zmod2_val]
  have heq8 : (1 : ZMod 8) + 4 * ((TauCeti.KnotTheory.seifertArfInvariant V).val : ZMod 8) =
      1 + 4 * ((V.conwayPolynomial.coeff 2 : ZMod 2).val : ZMod 8) :=
    hz8_arf.symm.trans hz8_cw
  have hinj : ∀ a b : ZMod 2,
      (1 : ZMod 8) + 4 * (a.val : ZMod 8) = 1 + 4 * (b.val : ZMod 8) → a = b := by decide
  exact hinj _ _ heq8

/-- A single integral `(1/n)`-Dehn surgery step on a knot represented by an integral Seifert matrix
`V` satisfying the knot normalization `det (V - Vᵀ) = 1`. -/
structure CassonSurgeryStep where
  /-- Surgery multiplicity `n : ℤ` corresponding to `(1/n)`-Dehn surgery. -/
  slope : ℤ
  /-- Integral Seifert matrix of the surgery knot. -/
  seifertMatrix : TauCeti.KnotTheory.IntegralSquareMatrix
  /-- Knot Seifert matrix normalization `det (V - Vᵀ) = 1`. -/
  det_sub_transpose : (seifertMatrix.2 - seifertMatrix.2ᵀ).det = 1

/-- The Casson invariant of a finite `(1/n)`-surgery presentation computed by summing
`n * c₂(V)` over all surgery steps using `Matrix.conwayPolynomial`. -/
noncomputable def cassonSurgeryInvariant (seq : List CassonSurgeryStep) : ℤ :=
  (seq.map fun s ↦ s.slope * s.seifertMatrix.2.conwayPolynomial.coeff 2).sum

/-- Definitional formula for `cassonSurgeryInvariant`. -/
theorem cassonSurgeryInvariant_def (seq : List CassonSurgeryStep) :
    cassonSurgeryInvariant seq =
      (seq.map fun s ↦ s.slope * s.seifertMatrix.2.conwayPolynomial.coeff 2).sum := by rfl

/-- `cassonSurgeryInvariant` vanishes on the empty surgery sequence (the 3-sphere `S³`). -/
@[simp]
theorem cassonSurgeryInvariant_nil : cassonSurgeryInvariant [] = 0 := by rfl

/-- Additivity of `cassonSurgeryInvariant` under prepending a surgery step. -/
@[simp]
theorem cassonSurgeryInvariant_cons (s : CassonSurgeryStep) (seq : List CassonSurgeryStep) :
    cassonSurgeryInvariant (s :: seq) =
      s.slope * s.seifertMatrix.2.conwayPolynomial.coeff 2 + cassonSurgeryInvariant seq := by rfl

/-- Additivity of `cassonSurgeryInvariant` under concatenation of surgery sequences. -/
theorem cassonSurgeryInvariant_append (seq₁ seq₂ : List CassonSurgeryStep) :
    cassonSurgeryInvariant (seq₁ ++ seq₂) =
      cassonSurgeryInvariant seq₁ + cassonSurgeryInvariant seq₂ := by
  simp [cassonSurgeryInvariant_def]

/-- The Rokhlin `μ`-invariant of an integral `(1/n)`-surgery sequence defined via the quadratic-form
Seifert Arf invariant `TauCeti.KnotTheory.seifertArfInvariant`. -/
noncomputable def rokhlinSurgeryMu (seq : List CassonSurgeryStep) : ZMod 2 :=
  (seq.map fun s ↦
    (s.slope : ZMod 2) * TauCeti.KnotTheory.seifertArfInvariant s.seifertMatrix.2).sum

/-- Definitional formula for `rokhlinSurgeryMu`. -/
theorem rokhlinSurgeryMu_def (seq : List CassonSurgeryStep) :
    rokhlinSurgeryMu seq =
      (seq.map fun s ↦
        (s.slope : ZMod 2) * TauCeti.KnotTheory.seifertArfInvariant s.seifertMatrix.2).sum := by
  rfl

/-- `rokhlinSurgeryMu` vanishes on the empty surgery sequence. -/
@[simp]
theorem rokhlinSurgeryMu_nil : rokhlinSurgeryMu [] = 0 := by rfl

/-- Additivity of `rokhlinSurgeryMu` under prepending a surgery step. -/
@[simp]
theorem rokhlinSurgeryMu_cons (s : CassonSurgeryStep) (seq : List CassonSurgeryStep) :
    rokhlinSurgeryMu (s :: seq) =
      (s.slope : ZMod 2) * TauCeti.KnotTheory.seifertArfInvariant s.seifertMatrix.2 +
        rokhlinSurgeryMu seq := by
  rfl

/-- Additivity of `rokhlinSurgeryMu` under concatenation of surgery sequences. -/
theorem rokhlinSurgeryMu_append (seq₁ seq₂ : List CassonSurgeryStep) :
    rokhlinSurgeryMu (seq₁ ++ seq₂) = rokhlinSurgeryMu seq₁ + rokhlinSurgeryMu seq₂ := by
  simp [rokhlinSurgeryMu_def]

/-- Robertello's congruence: for any integral knot Seifert matrix `V` (`det (V - Vᵀ) = 1`), the
modulo-`2` reduction of `c₂(V)` equals the quadratic-form Arf invariant `seifertArfInvariant V`. -/
theorem conwayCoeff_modTwo_eq_seifertArfInvariant
    (V : TauCeti.KnotTheory.IntegralSquareMatrix) (hdet : (V.2 - V.2ᵀ).det = 1) :
    ((V.2.conwayPolynomial.coeff 2 : ℤ) : ZMod 2) =
      TauCeti.KnotTheory.seifertArfInvariant V.2 :=
  (seifertArfInvariant_eq_coeff_two_conwayPolynomial hdet).symm

/-- Casson's modulo-2 reduction theorem: for every finite integral `(1/n)`-surgery sequence on
knots, the Casson surgery invariant reduced modulo `2` equals the Rokhlin `μ`-invariant computed
from the quadratic-form Arf invariant `TauCeti.KnotTheory.seifertArfInvariant`. -/
theorem cassonInvariant_modTwo_eq_rokhlinMu (seq : List CassonSurgeryStep) :
    (cassonSurgeryInvariant seq : ZMod 2) = rokhlinSurgeryMu seq := by
  induction seq with
  | nil => simp
  | cons s tl ih =>
    simp only [cassonSurgeryInvariant_cons, rokhlinSurgeryMu_cons, Int.cast_add, Int.cast_mul, ih]
    rw [conwayCoeff_modTwo_eq_seifertArfInvariant s.seifertMatrix s.det_sub_transpose]

/-! ## Section 3: Rokhlin Lattice Invariant `σ(W)/8 mod 2` and Plumbing Witnesses -/

/-- Rokhlin's `μ`-invariant `(σ(L) / 8) mod 2` associated to an even unimodular spin 4-manifold
intersection lattice `L : TauCeti.IntegralLattice V`. -/
noncomputable def rokhlinLatticeMu {V : Type*} [AddCommGroup V] [Module ℚ V]
    (L : TauCeti.IntegralLattice V) : ZMod 2 :=
  ((LowDimTopology.DehnWuHandle.signedSignature L / 8 : ℤ) : ZMod 2)

/-- Definitional formula for `rokhlinLatticeMu`. -/
theorem rokhlinLatticeMu_def {V : Type*} [AddCommGroup V] [Module ℚ V]
    (L : TauCeti.IntegralLattice V) :
    rokhlinLatticeMu L =
      ((LowDimTopology.DehnWuHandle.signedSignature L / 8 : ℤ) : ZMod 2) := by
  rfl

/-- Orientation reversal preserves `rokhlinLatticeMu` on even unimodular integral lattices. -/
theorem rokhlinLatticeMu_neg {V : Type*} [AddCommGroup V] [Module ℚ V]
    {L : TauCeti.IntegralLattice V} (hU : L.IsUnimodular) (hE : L.IsEven) :
    rokhlinLatticeMu (-L) = rokhlinLatticeMu L := by
  obtain ⟨q, hq⟩ := LowDimTopology.DehnWuHandle.evenUnimodularForm_signature_dvd_eight hU hE
  rw [rokhlinLatticeMu_def, rokhlinLatticeMu_def, LowDimTopology.DehnWuHandle.signedSignature_neg,
    hq]
  have hdiv1 : (-(8 * q) : ℤ) / 8 = -q := by omega
  have hdiv2 : (8 * q : ℤ) / 8 = q := by omega
  rw [hdiv1, hdiv2, Int.cast_neg, CharTwo.neg_eq]

/-- Additivity of `rokhlinLatticeMu` under orthogonal direct sums of even unimodular lattices. -/
theorem rokhlinLatticeMu_orthogonalSum {V W : Type*} [AddCommGroup V] [Module ℚ V]
    [AddCommGroup W] [Module ℚ W]
    {L : TauCeti.IntegralLattice V} {M : TauCeti.IntegralLattice W}
    (hLU : L.IsUnimodular) (hLE : L.IsEven) (hMU : M.IsUnimodular) (hME : M.IsEven) :
    rokhlinLatticeMu (L.orthogonalSum M) = rokhlinLatticeMu L + rokhlinLatticeMu M := by
  obtain ⟨a, ha⟩ := LowDimTopology.DehnWuHandle.evenUnimodularForm_signature_dvd_eight hLU hLE
  obtain ⟨b, hb⟩ := LowDimTopology.DehnWuHandle.evenUnimodularForm_signature_dvd_eight hMU hME
  rw [rokhlinLatticeMu_def, rokhlinLatticeMu_def, rokhlinLatticeMu_def,
    LowDimTopology.DehnWuHandle.signedSignature_orthogonalSum, ha, hb]
  have hsum : (8 * a + 8 * b : ℤ) / 8 = a + b := by omega
  have ha' : (8 * a : ℤ) / 8 = a := by omega
  have hb' : (8 * b : ℤ) / 8 = b := by omega
  rw [hsum, ha', hb', Int.cast_add]

/-- The negative-definite `E₈` intersection lattice satisfies `rokhlinLatticeMu (-E₈) = 1`. -/
@[simp]
theorem rokhlinLatticeMu_neg_e8Lattice :
    rokhlinLatticeMu (-LowDimTopology.DehnWuHandle.e8Lattice) = 1 := by
  rw [rokhlinLatticeMu_def, LowDimTopology.DehnWuHandle.signedSignature_neg,
    LowDimTopology.DehnWuHandle.signedSignature_e8Lattice]
  decide

/-- The `k`-fold negative-definite `E₈^k` lattice satisfies `rokhlinLatticeMu (-E₈^k) = k mod 2`. -/
@[simp]
theorem rokhlinLatticeMu_neg_e8PowLattice (k : ℕ) :
    rokhlinLatticeMu (-(TauCeti.IntegralLattice.e8PowLattice k)) = (k : ZMod 2) := by
  rw [rokhlinLatticeMu_def, LowDimTopology.DehnWuHandle.signedSignature_neg,
    LowDimTopology.DehnWuHandle.signedSignature_of_isPosDef
      (TauCeti.IntegralLattice.isPosDef_e8PowLattice k),
    TauCeti.IntegralLattice.finrank_e8PowLattice]
  have hdiv : -(8 * (k : ℤ)) / 8 = -(k : ℤ) := by omega
  push_cast
  rw [hdiv, Int.cast_neg, CharTwo.neg_eq, Int.cast_natCast]

/-- The smooth `K3` intersection lattice `2(-E₈) ⊕ 3H` satisfies `rokhlinLatticeMu (K3) = 0`. -/
@[simp]
theorem rokhlinLatticeMu_k3Lattice :
    rokhlinLatticeMu LowDimTopology.DehnWuHandle.evenUnimodularK3Lattice = 0 := by
  rw [rokhlinLatticeMu_def, LowDimTopology.DehnWuHandle.signedSignature_evenUnimodularK3Lattice]
  decide

/-- The integral intersection lattice of the negative-definite `(2, 3, 5)` Hirzebruch–Jung star
plumbing `TauCeti.hjStarPlumbing 2 ![2, 3, 5] ![1, 2, 4]`. -/
noncomputable def brieskorn235PlumbingLattice :
    TauCeti.IntegralLattice
      (TauCeti.StarVertex
        (fun i : Fin 3 ↦ (TauCeti.hjExpand (![2, 3, 5] i) (![1, 2, 4] i)).length) → ℚ) :=
  TauCeti.IntegralLattice.ofGramMatrix
    (Pi.basisFun ℚ _)
    (TauCeti.hjStarPlumbing 2 ![2, 3, 5] ![1, 2, 4]).intersectionMatrix
    (TauCeti.PlumbingGraph.intersectionMatrix_isSymm _)

/-- Definitional formula for `brieskorn235PlumbingLattice`. -/
theorem brieskorn235PlumbingLattice_def :
    brieskorn235PlumbingLattice =
      TauCeti.IntegralLattice.ofGramMatrix
        (Pi.basisFun ℚ _)
        (TauCeti.hjStarPlumbing 2 ![2, 3, 5] ![1, 2, 4]).intersectionMatrix
        (TauCeti.PlumbingGraph.intersectionMatrix_isSymm _) := by
  rfl

private noncomputable def negE8LatticeCarrierEquivFun :
    ↥(-LowDimTopology.DehnWuHandle.e8Lattice) ≃ₗ[ℤ] (Fin 8 → ℤ) where
  toFun x i := ((x : Fin (8 * 1) → ℚ) ((TauCeti.IntegralLattice.e8PowIndexEquiv 1).symm (0, i))).num
  invFun v :=
    ⟨fun j ↦ (v (TauCeti.IntegralLattice.e8PowIndexEquiv 1 j).2 : ℚ), by
      rw [TauCeti.IntegralLattice.neg_carrier, LowDimTopology.DehnWuHandle.e8Lattice_def,
        TauCeti.IntegralLattice.mem_e8PowLattice_carrier_iff]
      intro j
      exact ⟨v _, rfl⟩⟩
  map_add' x y := by
    ext i
    have hx := (TauCeti.IntegralLattice.mem_e8PowLattice_carrier_iff 1 (x : Fin (8 * 1) → ℚ)).mp
      (by simpa only [TauCeti.IntegralLattice.neg_carrier,
        LowDimTopology.DehnWuHandle.e8Lattice_def] using x.2)
      ((TauCeti.IntegralLattice.e8PowIndexEquiv 1).symm (0, i))
    have hy := (TauCeti.IntegralLattice.mem_e8PowLattice_carrier_iff 1 (y : Fin (8 * 1) → ℚ)).mp
      (by simpa only [TauCeti.IntegralLattice.neg_carrier,
        LowDimTopology.DehnWuHandle.e8Lattice_def] using y.2)
      ((TauCeti.IntegralLattice.e8PowIndexEquiv 1).symm (0, i))
    rcases hx with ⟨a, ha⟩
    rcases hy with ⟨b, hb⟩
    change (((x : Fin (8 * 1) → ℚ) _ + (y : Fin (8 * 1) → ℚ) _).num) = _
    simp only [Pi.add_apply]
    rw [← ha, ← hb, ← Int.cast_add, Rat.num_intCast, Rat.num_intCast, Rat.num_intCast]
  map_smul' c x := by
    ext i
    have hx := (TauCeti.IntegralLattice.mem_e8PowLattice_carrier_iff 1 (x : Fin (8 * 1) → ℚ)).mp
      (by simpa only [TauCeti.IntegralLattice.neg_carrier,
        LowDimTopology.DehnWuHandle.e8Lattice_def] using x.2)
      ((TauCeti.IntegralLattice.e8PowIndexEquiv 1).symm (0, i))
    rcases hx with ⟨a, ha⟩
    change ((c • (x : Fin (8 * 1) → ℚ)) _).num = c * _
    simp only [Pi.smul_apply, zsmul_eq_mul, ← ha, ← Int.cast_mul, Rat.num_intCast]
  left_inv x := by
    ext j
    have hx := (TauCeti.IntegralLattice.mem_e8PowLattice_carrier_iff 1 (x : Fin (8 * 1) → ℚ)).mp
      (by simpa only [TauCeti.IntegralLattice.neg_carrier,
        LowDimTopology.DehnWuHandle.e8Lattice_def] using x.2) j
    rcases hx with ⟨a, ha⟩
    have hj0 : (TauCeti.IntegralLattice.e8PowIndexEquiv 1 j).1 = 0 := Fin.fin_one_eq_zero _
    have hidx : (TauCeti.IntegralLattice.e8PowIndexEquiv 1).symm
        (0, (TauCeti.IntegralLattice.e8PowIndexEquiv 1 j).2) = j := by
      rw [← hj0, Prod.mk.eta, Equiv.symm_apply_apply]
    change (((x : Fin (8 * 1) → ℚ) _).num : ℚ) = (x : Fin (8 * 1) → ℚ) j
    rw [hidx, ← ha, Rat.num_intCast]
  right_inv v := by
    ext i
    simp [Equiv.apply_symm_apply, Rat.num_intCast]

private lemma hjExpand_len_235_0 :
    (TauCeti.hjExpand (![2, 3, 5] 0) (![1, 2, 4] 0)).length = 1 := by
  have h : TauCeti.hjExpand 2 1 = [2] := by simp
  simp [h]

private lemma hjExpand_len_235_1 :
    (TauCeti.hjExpand (![2, 3, 5] 1) (![1, 2, 4] 1)).length = 2 := by
  have h : TauCeti.hjExpand 3 2 = [2, 2] := by
    simpa using TauCeti.hjExpand_pred (p := 3) (by decide)
  simp [h]

private lemma hjExpand_len_235_2 :
    (TauCeti.hjExpand (![2, 3, 5] 2) (![1, 2, 4] 2)).length = 4 := by
  have h : TauCeti.hjExpand 5 4 = [2, 2, 2, 2] := by
    simpa using TauCeti.hjExpand_pred (p := 5) (by decide)
  simp [h]

private def star235EquivFin8 :
    TauCeti.StarVertex
      (fun i : Fin 3 ↦ (TauCeti.hjExpand (![2, 3, 5] i) (![1, 2, 4] i)).length) ≃ Fin 8 where
  toFun
    | none => 3
    | some ⟨0, _⟩ => 1
    | some ⟨1, j⟩ => if j.1 = 0 then 2 else 0
    | some ⟨2, j⟩ => ⟨j.1 + 4, by
        have hj : j.1 < 4 := Nat.lt_of_lt_of_eq j.2 hjExpand_len_235_2
        omega⟩
  invFun
    | ⟨0, _⟩ => some ⟨1, ⟨1, by dsimp only; rw [hjExpand_len_235_1]; decide⟩⟩
    | ⟨1, _⟩ => some ⟨0, ⟨0, by dsimp only; rw [hjExpand_len_235_0]; decide⟩⟩
    | ⟨2, _⟩ => some ⟨1, ⟨0, by dsimp only; rw [hjExpand_len_235_1]; decide⟩⟩
    | ⟨3, _⟩ => none
    | ⟨4, _⟩ => some ⟨2, ⟨0, by dsimp only; rw [hjExpand_len_235_2]; decide⟩⟩
    | ⟨5, _⟩ => some ⟨2, ⟨1, by dsimp only; rw [hjExpand_len_235_2]; decide⟩⟩
    | ⟨6, _⟩ => some ⟨2, ⟨2, by dsimp only; rw [hjExpand_len_235_2]; decide⟩⟩
    | ⟨7, _⟩ => some ⟨2, ⟨3, by dsimp only; rw [hjExpand_len_235_2]; decide⟩⟩
  left_inv v := by
    rcases v with _ | ⟨i, ⟨k, hk⟩⟩
    · rfl
    · fin_cases i
      · have hk' : k < 1 := Nat.lt_of_lt_of_eq hk hjExpand_len_235_0
        rcases k with _ | k
        · rfl
        · omega
      · have hk' : k < 2 := Nat.lt_of_lt_of_eq hk hjExpand_len_235_1
        rcases k with _ | _ | k
        · rfl
        · rfl
        · omega
      · have hk' : k < 4 := Nat.lt_of_lt_of_eq hk hjExpand_len_235_2
        rcases k with _ | _ | _ | _ | k <;> first | rfl | omega
  right_inv i := by fin_cases i <;> rfl

private lemma brieskorn235Plumbing_weight_eq_neg_two
    (v : TauCeti.StarVertex
      (fun i : Fin 3 ↦ (TauCeti.hjExpand (![2, 3, 5] i) (![1, 2, 4] i)).length)) :
    (TauCeti.hjStarPlumbing 2 ![2, 3, 5] ![1, 2, 4]).weight v = -2 := by
  have h2 : TauCeti.hjExpand 2 1 = [2] := by simp
  have h3 : TauCeti.hjExpand 3 2 = [2, 2] := by
    simpa using TauCeti.hjExpand_pred (p := 3) (by decide)
  have h5 : TauCeti.hjExpand 5 4 = [2, 2, 2, 2] := by
    simpa using TauCeti.hjExpand_pred (p := 5) (by decide)
  rcases v with _ | ⟨i, ⟨k, hk⟩⟩
  · simp [TauCeti.hjStarPlumbing_def]
  · simp only [TauCeti.hjStarPlumbing_def, TauCeti.starPlumbing_weight_some]
    fin_cases i
    · have hk0 : k = 0 := by
        have hk' : k < 1 := Nat.lt_of_lt_of_eq hk hjExpand_len_235_0
        omega
      subst hk0; simp [h2]
    · have hk' : k < 2 := Nat.lt_of_lt_of_eq hk hjExpand_len_235_1
      rcases k with _ | _ | k
      · simp [h3]
      · simp [h3]
      · omega
    · have hk' : k < 4 := Nat.lt_of_lt_of_eq hk hjExpand_len_235_2
      rcases k with _ | _ | _ | _ | k
      · simp [h5]
      · simp [h5]
      · simp [h5]
      · simp [h5]
      · omega

private noncomputable def brieskorn235PlumbingIsometryNegE8 :
    TauCeti.IntegralLattice.Isometry brieskorn235PlumbingLattice
      (-LowDimTopology.DehnWuHandle.e8Lattice) := by
  let bL := TauCeti.IntegralLattice.ofGramMatrix.basis
    (Pi.basisFun ℚ _)
    (TauCeti.hjStarPlumbing 2 ![2, 3, 5] ![1, 2, 4]).intersectionMatrix
    (TauCeti.PlumbingGraph.intersectionMatrix_isSymm _)
  let bR8 : Module.Basis (Fin 8) ℤ ↥(-LowDimTopology.DehnWuHandle.e8Lattice) :=
    (Pi.basisFun ℤ (Fin 8)).map negE8LatticeCarrierEquivFun.symm
  let bR := bR8.reindex star235EquivFin8.symm
  have hbR8_coe : ∀ i : Fin 8, (bR8 i : Fin (8 * 1) → ℚ) =
      Pi.single ((TauCeti.IntegralLattice.e8PowIndexEquiv 1).symm (0, i)) 1 := fun i ↦ by
    ext j
    simp only [bR8, Module.Basis.map_apply, Pi.basisFun_apply, negE8LatticeCarrierEquivFun]
    change (((Pi.single i (1 : ℤ) : Fin 8 → ℤ)
      (TauCeti.IntegralLattice.e8PowIndexEquiv 1 j).2 : ℤ) : ℚ) = _
    by_cases hj : j = (TauCeti.IntegralLattice.e8PowIndexEquiv 1).symm (0, i)
    · subst hj
      simp [Equiv.apply_symm_apply]
    · have hj2 : (TauCeti.IntegralLattice.e8PowIndexEquiv 1 j).2 ≠ i := fun heq ↦ by
        apply hj
        have hj1 : (TauCeti.IntegralLattice.e8PowIndexEquiv 1 j).1 = 0 := Fin.fin_one_eq_zero _
        exact (TauCeti.IntegralLattice.e8PowIndexEquiv 1).eq_symm_apply.mpr (Prod.ext hj1 heq)
      simp [hj, hj2]
  have hbR8_gram : (-LowDimTopology.DehnWuHandle.e8Lattice).gramMatrix bR8 =
      -CartanMatrix.E 8 := by
    ext i j
    apply Int.cast_injective (α := ℚ)
    rw [TauCeti.IntegralLattice.intCast_gramMatrix_apply, TauCeti.IntegralLattice.neg_form,
      LinearMap.BilinForm.neg_apply, hbR8_coe i, hbR8_coe j,
      LowDimTopology.DehnWuHandle.e8Lattice_def,
      TauCeti.IntegralLattice.form_e8PowLattice_basisFun 1 0 0 i j]
    simp
  have hgram : brieskorn235PlumbingLattice.gramMatrix bL =
      (-LowDimTopology.DehnWuHandle.e8Lattice).gramMatrix bR := by
    have hL : brieskorn235PlumbingLattice.gramMatrix bL =
        (TauCeti.hjStarPlumbing 2 ![2, 3, 5] ![1, 2, 4]).intersectionMatrix :=
      TauCeti.IntegralLattice.gramMatrix_ofGramMatrix _ _ _
    have hR : (-LowDimTopology.DehnWuHandle.e8Lattice).gramMatrix bR =
        (-CartanMatrix.E 8).submatrix star235EquivFin8 star235EquivFin8 := by
      simp only [bR, TauCeti.IntegralLattice.gramMatrix_reindex, Equiv.symm_symm, hbR8_gram]
    rw [hL, hR]
    ext u v
    obtain ⟨i, rfl⟩ := star235EquivFin8.symm.surjective u
    obtain ⟨j, rfl⟩ := star235EquivFin8.symm.surjective v
    simp only [Matrix.submatrix_apply, Equiv.apply_symm_apply]
    have hM : (TauCeti.hjStarPlumbing 2 ![2, 3, 5] ![1, 2, 4]).intersectionMatrix
        (star235EquivFin8.symm i) (star235EquivFin8.symm j) =
        (if i = j then (-2 : ℤ) else 0) +
          (if (TauCeti.hjStarPlumbing 2 ![2, 3, 5] ![1, 2, 4]).toSimpleGraph.Adj
            (star235EquivFin8.symm i) (star235EquivFin8.symm j) then 1 else 0) := by
      simp only [TauCeti.PlumbingGraph.intersectionMatrix_apply,
        brieskorn235Plumbing_weight_eq_neg_two, Equiv.apply_eq_iff_eq]
    rw [hM, TauCeti.hjStarPlumbing_def]
    fin_cases i <;> fin_cases j <;>
      dsimp only [star235EquivFin8, Equiv.coe_fn_symm_mk] <;>
      simp only [TauCeti.starPlumbing_adj_none_none, TauCeti.starPlumbing_adj_none_some,
        TauCeti.starPlumbing_adj_some_none, TauCeti.starPlumbing_adj_some_some] <;>
      simp [CartanMatrix.E]
  exact TauCeti.IntegralLattice.Isometry.ofGramMatrixEq bL bR hgram

/-- Witness: the negative-definite `(2, 3, 5)` star plumbing `TauCeti.hjStarPlumbing 2 ![2, 3, 5]
![1, 2, 4]` gives an even unimodular lattice isometric to `-E₈` with `signedSignature = -8` and
`rokhlinLatticeMu = 1`, matching `-1`-surgery on the trefoil. -/
theorem rokhlin_brieskorn235_starPlumbing_e8 :
    (TauCeti.hjStarPlumbing 2 ![2, 3, 5] ![1, 2, 4]).IsNegativeDefinite ∧
      brieskorn235PlumbingLattice.IsEven ∧
      brieskorn235PlumbingLattice.IsUnimodular ∧
      LowDimTopology.DehnWuHandle.signedSignature brieskorn235PlumbingLattice = -8 ∧
      rokhlinLatticeMu brieskorn235PlumbingLattice =
        rokhlinLatticeMu (-LowDimTopology.DehnWuHandle.e8Lattice) ∧
      rokhlinSurgeryMu [⟨-1, ⟨2, TauCeti.KnotTheory.trefoilSeifertMatrix⟩, by
        have h : TauCeti.KnotTheory.trefoilSeifertMatrix -
            TauCeti.KnotTheory.trefoilSeifertMatrixᵀ = !![0, 1; -1, 0] := by
          ext i j; fin_cases i <;> fin_cases j <;>
            simp [TauCeti.KnotTheory.trefoilSeifertMatrix_apply]
        rw [h]; simp [Matrix.det_fin_two]⟩] =
        rokhlinLatticeMu brieskorn235PlumbingLattice := by
  have he8 : (TauCeti.hjStarPlumbing 2 ![2, 3, 5] ![1, 2, 4]).IsNegativeDefinite := by
    have hinv : PaperLib.LowDimTopology.Seifert.IsNormalizedSeifertInvariants
        ![2, 3, 5] ![1, 2, 4] :=
      PaperLib.LowDimTopology.Seifert.isNormalizedSeifertInvariants_iff.mpr fun i ↦ by
        fin_cases i <;> decide
    refine (PaperLib.LowDimTopology.Seifert.hjStarPlumbing_isNegativeDefinite_iff hinv).mpr ?_
    rw [PaperLib.LowDimTopology.Seifert.seifertPlumbingEulerNumber_def, Fin.sum_univ_three]
    norm_num
  have hiso := brieskorn235PlumbingIsometryNegE8
  have heven : brieskorn235PlumbingLattice.IsEven :=
    hiso.isEven_iff.mpr
      ((TauCeti.IntegralLattice.isEven_neg_iff _).mpr LowDimTopology.DehnWuHandle.isEven_e8Lattice)
  have hunim : brieskorn235PlumbingLattice.IsUnimodular :=
    hiso.isUnimodular_iff.mpr
      ((LowDimTopology.DehnWuHandle.evenUnimodular_isUnimodular_neg_iff _).mpr
        LowDimTopology.DehnWuHandle.isUnimodular_e8Lattice)
  have hsig : LowDimTopology.DehnWuHandle.signedSignature brieskorn235PlumbingLattice = -8 := by
    rw [LowDimTopology.DehnWuHandle.signedSignature_eq_of_isometry hiso,
      LowDimTopology.DehnWuHandle.signedSignature_neg,
      LowDimTopology.DehnWuHandle.signedSignature_e8Lattice]
  have hmu : rokhlinLatticeMu brieskorn235PlumbingLattice =
      rokhlinLatticeMu (-LowDimTopology.DehnWuHandle.e8Lattice) := by
    rw [rokhlinLatticeMu_def, hsig, rokhlinLatticeMu_neg_e8Lattice]; decide
  refine ⟨he8, heven, hunim, hsig, hmu, ?_⟩
  rw [hmu, rokhlinLatticeMu_neg_e8Lattice, rokhlinSurgeryMu_cons, rokhlinSurgeryMu_nil]
  have harf : TauCeti.KnotTheory.seifertArfInvariant TauCeti.KnotTheory.trefoilSeifertMatrix =
    1 := by
    have hdet : (TauCeti.KnotTheory.trefoilSeifertMatrix -
        TauCeti.KnotTheory.trefoilSeifertMatrixᵀ).det = 1 := by
      have h : TauCeti.KnotTheory.trefoilSeifertMatrix -
          TauCeti.KnotTheory.trefoilSeifertMatrixᵀ = !![0, 1; -1, 0] := by
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [TauCeti.KnotTheory.trefoilSeifertMatrix_apply]
      rw [h]; simp [Matrix.det_fin_two]
    rw [seifertArfInvariant_eq_coeff_two_conwayPolynomial hdet,
      TauCeti.KnotTheory.conwayPolynomial_trefoilSeifertMatrix]
    simp [Polynomial.coeff_one]
  rw [harf]
  decide

/-! ## Section 4: Trefoil, Figure-Eight, and Unknot Surgery Witnesses -/

/-- Integral `(1/n)`-surgery step on the trefoil knot. -/
def cassonTrefoilStep (n : ℤ) : CassonSurgeryStep where
  slope := n
  seifertMatrix := ⟨2, TauCeti.KnotTheory.trefoilSeifertMatrix⟩
  det_sub_transpose := by
    have h : TauCeti.KnotTheory.trefoilSeifertMatrix -
        TauCeti.KnotTheory.trefoilSeifertMatrixᵀ = !![0, 1; -1, 0] := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [TauCeti.KnotTheory.trefoilSeifertMatrix_apply]
    rw [h]; simp [Matrix.det_fin_two]

/-- Integral `(1/n)`-surgery step on the figure-eight knot. -/
def cassonFigureEightStep (n : ℤ) : CassonSurgeryStep where
  slope := n
  seifertMatrix := ⟨2, TauCeti.KnotTheory.figureEightSeifertMatrix⟩
  det_sub_transpose := by
    have h : TauCeti.KnotTheory.figureEightSeifertMatrix -
        TauCeti.KnotTheory.figureEightSeifertMatrixᵀ = !![0, 1; -1, 0] := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [TauCeti.KnotTheory.figureEightSeifertMatrix_apply]
    rw [h]; simp [Matrix.det_fin_two]

private lemma cassonSurgeryInvariant_trefoil (n : ℤ) :
    cassonSurgeryInvariant [cassonTrefoilStep n] = n := by
  rw [cassonSurgeryInvariant_cons, cassonSurgeryInvariant_nil, add_zero]
  change n * TauCeti.KnotTheory.trefoilSeifertMatrix.conwayPolynomial.coeff 2 = n
  rw [TauCeti.KnotTheory.conwayPolynomial_trefoilSeifertMatrix]
  simp [Polynomial.coeff_one]

private lemma cassonSurgeryInvariant_figureEight (n : ℤ) :
    cassonSurgeryInvariant [cassonFigureEightStep n] = -n := by
  rw [cassonSurgeryInvariant_cons, cassonSurgeryInvariant_nil, add_zero]
  change n * TauCeti.KnotTheory.figureEightSeifertMatrix.conwayPolynomial.coeff 2 = -n
  rw [TauCeti.KnotTheory.conwayPolynomial_figureEightSeifertMatrix]
  simp [Polynomial.coeff_one]

/-- Rokhlin bridge: `(-1/k)`-surgery on the trefoil has surgery Rokhlin invariant `rokhlinSurgeryMu`
equal to the 4-manifold lattice invariant `rokhlinLatticeMu (-E₈^k)`. -/
theorem rokhlinSurgeryMu_trefoil_eq_rokhlinLatticeMu_neg_e8Pow (k : ℕ) :
    rokhlinSurgeryMu [cassonTrefoilStep (-(k : ℤ))] =
      rokhlinLatticeMu (-(TauCeti.IntegralLattice.e8PowLattice k)) := by
  rw [← cassonInvariant_modTwo_eq_rokhlinMu, cassonSurgeryInvariant_trefoil,
    rokhlinLatticeMu_neg_e8PowLattice, Int.cast_neg, Int.cast_natCast, CharTwo.neg_eq]

/-- Witness: `(-1)`-surgery on the trefoil yields `λ = -1` and `μ = 1`, matching `-E₈` and
`hjStarPlumbing 2 ![2, 3, 5] ![1, 2, 4]`. -/
theorem casson_rokhlin_trefoil_poincare :
    cassonSurgeryInvariant [cassonTrefoilStep (-1)] = -1 ∧
      rokhlinSurgeryMu [cassonTrefoilStep (-1)] = 1 ∧
      rokhlinSurgeryMu [cassonTrefoilStep (-1)] =
        rokhlinLatticeMu (-LowDimTopology.DehnWuHandle.e8Lattice) ∧
      rokhlinSurgeryMu [cassonTrefoilStep (-1)] = rokhlinLatticeMu brieskorn235PlumbingLattice := by
  have hlam : cassonSurgeryInvariant [cassonTrefoilStep (-1)] = -1 :=
    cassonSurgeryInvariant_trefoil (-1)
  have hmu : rokhlinSurgeryMu [cassonTrefoilStep (-1)] = 1 := by
    rw [← cassonInvariant_modTwo_eq_rokhlinMu, hlam]; decide
  refine ⟨hlam, hmu, ?_, ?_⟩
  · rw [hmu, rokhlinLatticeMu_neg_e8Lattice]
  · rw [hmu, rokhlin_brieskorn235_starPlumbing_e8.2.2.2.2.1,
      rokhlinLatticeMu_neg_e8Lattice]

/-- Witness: `(-1/k)`-surgery on the trefoil yields `λ = -k` and `μ = k mod 2`, matching
`-E₈^k` and `Σ(2, 3, 6k - 1)`. -/
theorem casson_rokhlin_trefoil_family (k : ℕ) :
    cassonSurgeryInvariant [cassonTrefoilStep (-(k : ℤ))] = -(k : ℤ) ∧
      rokhlinSurgeryMu [cassonTrefoilStep (-(k : ℤ))] = (k : ZMod 2) := by
  have hlam : cassonSurgeryInvariant [cassonTrefoilStep (-(k : ℤ))] = -(k : ℤ) :=
    cassonSurgeryInvariant_trefoil (-(k : ℤ))
  refine ⟨hlam, ?_⟩
  rw [← cassonInvariant_modTwo_eq_rokhlinMu, hlam]
  simp [CharTwo.neg_eq]

/-- Witness: `(+1)`-surgery on the figure-eight knot yields `λ = -1` and `μ = 1`, and the
unknot (`0 × 0` Seifert matrix) has `seifertArfInvariant = 0`. -/
theorem casson_rokhlin_figureEight_and_unknot :
    cassonSurgeryInvariant [cassonFigureEightStep 1] = -1 ∧
      rokhlinSurgeryMu [cassonFigureEightStep 1] = 1 ∧
      TauCeti.KnotTheory.seifertArfInvariant (0 : Matrix (Fin 0) (Fin 0) ℤ) = 0 := by
  have hlam1 : cassonSurgeryInvariant [cassonFigureEightStep 1] = -1 :=
    cassonSurgeryInvariant_figureEight 1
  refine ⟨hlam1, ?_, TauCeti.KnotTheory.seifertArfInvariant_of_isEmpty _⟩
  rw [← cassonInvariant_modTwo_eq_rokhlinMu, hlam1]; decide

end PaperLib.LowDimTopology.Casson
