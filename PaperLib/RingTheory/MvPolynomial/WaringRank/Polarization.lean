module

public import PaperLib.LinearAlgebra.Permanent.Glynn
public import PaperLib.LinearAlgebra.PiTensorProduct.SegreCone
public import PaperLib.RingTheory.MvPolynomial.WaringRank.Basic

/-!
# Fischer Polarization of Products of Linear Forms and Tensor-to-Waring Rank Bounds

This module establishes the explicit Waring decomposition of a product of `d` homogeneous linear
forms into $2^{d - 1}$ `d`-th powers via Fischer's polarization identity over fields of
characteristic zero, constructs the canonical multilinear-polynomial map
`PaperLib.PiTensorProduct.toMvPolynomial` from a finite coordinate tensor product into
`MvPolynomial (Σ i, κ i) R`, and derives the general upper bound
`waringRank d (toMvPolynomial K κ T) ≤ 2 ^ (d - 1) * tensorRank K (fun i ↦ κ i → K) T`.

## Main declarations

* `PaperLib.MvPolynomial.prod_linearForms_eq_glynn_sum`,
  `PaperLib.MvPolynomial.hasWaringRankAtMost_prod_linearForms`,
  `PaperLib.MvPolynomial.waringRank_prod_linearForms_le`,
  `PaperLib.MvPolynomial.waringRank_prod_X_le`: explicit Glynn-indexed Waring decomposition and
  $2^{d - 1}$ Waring rank bound for products of `d` homogeneous linear forms and the squarefree
  monomial `∏ i : Fin d, X i`.
* `PaperLib.PiTensorProduct.slotLinearForm`, `PaperLib.PiTensorProduct.toMvPolynomial`,
  `PaperLib.PiTensorProduct.toMvPolynomial_def`, `PaperLib.PiTensorProduct.toMvPolynomial_tprod`,
  `PaperLib.PiTensorProduct.isHomogeneous_toMvPolynomial`: canonical `R`-linear map sending pure
  coordinate tensors to products of slotwise linear forms and its homogeneity of degree
  `Fintype.card ι`.
* `PaperLib.PiTensorProduct.hasWaringRankAtMost_toMvPolynomial_of_hasTensorRankAtMost`,
  `PaperLib.PiTensorProduct.waringRank_toMvPolynomial_le`,
  `PaperLib.PiTensorProduct.waringRank_rename_toMvPolynomial_le`: tensor-rank-to-Waring-rank
  upper bounds with factor $2^{d - 1}$ in characteristic zero, together with variable-renaming
  specialization.
* `PaperLib.MvPolynomial.waringRank_prod_X_fin_three_le_four`,
  `PaperLib.MvPolynomial.X_zero_mul_X_one_mul_X_two_ne_zero`: non-vacuity witnesses on
  `MvPolynomial (Fin 3) ℚ`.

## References

* I. Fischer, *Sums of Like Powers of Multivariate Linear Forms*, Math. Mag. (1994),
  `doi:10.1080/0025570x.1994.11996185`.
* D. G. Glynn, *The permanent of a square matrix*, European J. Combin. (2010),
  `doi:10.1016/j.ejc.2010.01.010`.
* A. Iarrobino and V. Kanev, *Power Sums, Gorenstein Algebras, and Determinantal Loci*,
  Springer-Verlag, Berlin, 1999, `doi:10.1007/bfb0093426`.
* J. M. Landsberg, *Tensors: Geometry and Applications*, American Mathematical Society,
  Providence, RI, 2012, `doi:10.1090/gsm/128`.
-/

public section

open scoped TensorProduct

namespace PaperLib.MvPolynomial

open _root_.MvPolynomial

/-! ### 1. Fischer Polarization and Waring Rank of Products of Linear Forms -/

section ProdLinearForms

variable {σ K : Type*} [Field K] [CharZero K]

/-- Over a field `K` of characteristic zero and `1 ≤ d`, any product of `d` polynomials in
`MvPolynomial σ K` decomposes via Fischer's polarization identity into a `Matrix.glynnIndexSet d`
linear combination of `d`-th powers of signed sums. -/
theorem prod_linearForms_eq_glynn_sum {d : ℕ} (hd : 1 ≤ d) (l : Fin d → MvPolynomial σ K) :
    ∏ i : Fin d, l i =
      ∑ δ ∈ Matrix.glynnIndexSet d,
        C (((2 ^ (d - 1) * d.factorial : K))⁻¹ * ∏ k : Fin d, ((δ k : ℤ) : K)) *
          (∑ j : Fin d, C ((δ j : ℤ) : K) * l j) ^ d := by
  have hden : ((2 ^ (d - 1) * d.factorial : K)) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ two_ne_zero) (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d))
  have hfischer := Matrix.sum_glynnIndexSet_pow_eq (R := MvPolynomial σ K) hd l
  have hcast_prod : ∀ δ : Fin d → ℤˣ,
      (∏ k : Fin d, ((δ k : ℤ) : MvPolynomial σ K)) =
        C (∏ k : Fin d, ((δ k : ℤ) : K)) := fun δ ↦ by
    rw [map_prod]
    exact Finset.prod_congr rfl fun k _ ↦
      (map_intCast (C : K →+* MvPolynomial σ K) (δ k : ℤ)).symm
  have hcast_term : ∀ (δ : Fin d → ℤˣ) (j : Fin d),
      ((δ j : ℤ) : MvPolynomial σ K) * l j = C ((δ j : ℤ) : K) * l j := fun δ j ↦ by
    rw [← map_intCast (C : K →+* MvPolynomial σ K)]
  have hcast_den : ((2 ^ (d - 1) * d.factorial : MvPolynomial σ K)) =
      C (2 ^ (d - 1) * d.factorial : K) := by
    simp [map_mul, map_pow, map_ofNat, map_natCast]
  simp_rw [hcast_prod, hcast_term, hcast_den] at hfischer
  calc
    ∏ i : Fin d, l i
        = C ((2 ^ (d - 1) * d.factorial : K))⁻¹ *
            (C (2 ^ (d - 1) * d.factorial : K) * ∏ i : Fin d, l i) := by
          rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hden, map_one, one_mul]
    _ = C ((2 ^ (d - 1) * d.factorial : K))⁻¹ *
          ∑ δ ∈ Matrix.glynnIndexSet d,
            C (∏ k : Fin d, ((δ k : ℤ) : K)) *
              (∑ j : Fin d, C ((δ j : ℤ) : K) * l j) ^ d := by
          rw [← hfischer]
    _ = ∑ δ ∈ Matrix.glynnIndexSet d,
          C (((2 ^ (d - 1) * d.factorial : K))⁻¹ * ∏ k : Fin d, ((δ k : ℤ) : K)) *
            (∑ j : Fin d, C ((δ j : ℤ) : K) * l j) ^ d := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun δ _ ↦ ?_
          rw [← mul_assoc, ← map_mul]

/-- Over a field `K` of characteristic zero and `1 ≤ d`, the product of `d` homogeneous linear forms
in `MvPolynomial σ K` has degree-`d` Waring rank at most `2 ^ (d - 1)`. -/
theorem hasWaringRankAtMost_prod_linearForms {d : ℕ} (hd : 1 ≤ d)
    {l : Fin d → MvPolynomial σ K} (hl : ∀ i, (l i).IsHomogeneous 1) :
    HasWaringRankAtMost d (2 ^ (d - 1)) (∏ i : Fin d, l i) := by
  classical
  have hcard : Fintype.card (Matrix.glynnIndexSet d) = 2 ^ (d - 1) := by
    rw [Fintype.card_coe, Matrix.card_glynnIndexSet]
  let e : Fin (2 ^ (d - 1)) ≃ Matrix.glynnIndexSet d := (Fintype.equivFinOfCardEq hcard).symm
  refine ⟨fun a ↦ ((2 ^ (d - 1) * d.factorial : K))⁻¹ * ∏ k : Fin d, (((e a).1 k : ℤ) : K),
    fun a ↦ ∑ j : Fin d, C (((e a).1 j : ℤ) : K) * l j, ?_, ?_⟩
  · intro a
    exact IsHomogeneous.sum _ _ _ fun j _ ↦ (hl j).C_mul _
  · rw [prod_linearForms_eq_glynn_sum hd l, ← Finset.sum_coe_sort (Matrix.glynnIndexSet d)]
    exact Equiv.sum_comp e fun δ ↦
      C (((2 ^ (d - 1) * d.factorial : K))⁻¹ * ∏ k : Fin d, ((δ.1 k : ℤ) : K)) *
        (∑ j : Fin d, C ((δ.1 j : ℤ) : K) * l j) ^ d

/-- Over a field `K` of characteristic zero and `1 ≤ d`, the degree-`d` Waring rank of a product of
`d` homogeneous linear forms is at most `2 ^ (d - 1)`. -/
theorem waringRank_prod_linearForms_le {d : ℕ} (hd : 1 ≤ d)
    {l : Fin d → MvPolynomial σ K} (hl : ∀ i, (l i).IsHomogeneous 1) :
    waringRank d (∏ i : Fin d, l i) ≤ 2 ^ (d - 1) :=
  waringRank_le_of_hasWaringRankAtMost (hasWaringRankAtMost_prod_linearForms hd hl)

/-- Over a field `K` of characteristic zero and `1 ≤ d`, the squarefree monomial
`∏ i : Fin d, X i` in `MvPolynomial (Fin d) K` has degree-`d` Waring rank at most `2 ^ (d - 1)`. -/
theorem waringRank_prod_X_le {d : ℕ} (hd : 1 ≤ d) :
    waringRank d (∏ i : Fin d, (X i : MvPolynomial (Fin d) K)) ≤ 2 ^ (d - 1) :=
  waringRank_prod_linearForms_le hd fun i ↦ isHomogeneous_X K i

end ProdLinearForms

end PaperLib.MvPolynomial

namespace PaperLib.PiTensorProduct

open _root_.PiTensorProduct

/-! ### 2. Tensor-to-Multilinear-Polynomial Map `toMvPolynomial` -/

section SlotLinearForm

variable {R : Type*} [CommSemiring R] {ι : Type*} {κ : ι → Type*}

variable (R κ) in
/-- Slotwise `R`-linear map sending a coordinate vector `w : κ i → R` in slot `i` to the
homogeneous linear form `∑ᶠ j : κ i, C (w j) * X ⟨i, j⟩` in `MvPolynomial (Σ i, κ i) R`. -/
@[expose]
noncomputable def slotLinearForm (i : ι) [Finite (κ i)] :
    (κ i → R) →ₗ[R] MvPolynomial (Σ i, κ i) R where
  toFun w := ∑ᶠ j : κ i, _root_.MvPolynomial.C (w j) * _root_.MvPolynomial.X ⟨i, j⟩
  map_add' w₁ w₂ := by
    cases nonempty_fintype (κ i)
    simp_rw [finsum_eq_sum_of_fintype, Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]
  map_smul' c w := by
    cases nonempty_fintype (κ i)
    simp only [finsum_eq_sum_of_fintype, Pi.smul_apply, smul_eq_mul, map_mul, RingHom.id_apply,
      Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [_root_.MvPolynomial.smul_eq_C_mul, mul_assoc]

@[simp, grind =]
theorem slotLinearForm_apply (i : ι) [Fintype (κ i)] (w : κ i → R) :
    slotLinearForm R κ i w =
      ∑ j : κ i, _root_.MvPolynomial.C (w j) * _root_.MvPolynomial.X ⟨i, j⟩ :=
  finsum_eq_sum_of_fintype _

private lemma isHomogeneous_sum_C_mul_X_aux {α σ : Type*} (s : Finset α) (w : α → R) (g : α → σ) :
    (∑ j ∈ s, _root_.MvPolynomial.C (w j) * _root_.MvPolynomial.X (g j)).IsHomogeneous 1 :=
  _root_.MvPolynomial.IsHomogeneous.sum s _ 1 fun j _ ↦
    _root_.MvPolynomial.isHomogeneous_C_mul_X (w j) (g j)

/-- For every slot `i : ι` and coordinate vector `w : κ i → R`, `slotLinearForm R κ i w` is
homogeneous of degree `1`. -/
theorem isHomogeneous_slotLinearForm (i : ι) [Finite (κ i)] (w : κ i → R) :
    (slotLinearForm R κ i w).IsHomogeneous 1 := by
  intro d hd
  cases nonempty_fintype (κ i)
  exact isHomogeneous_sum_C_mul_X_aux (σ := Σ i, κ i) Finset.univ w (Sigma.mk i)
    (by rwa [← slotLinearForm_apply i w])

end SlotLinearForm

section ToMvPolynomial

variable (R : Type*) [CommSemiring R]
variable {ι : Type*} [Fintype ι] (κ : ι → Type*) [∀ i, Finite (κ i)]

/-- Canonical `R`-linear map sending a tensor in `⨂[R] i, (κ i → R)` to its set-multilinear
polynomial in `MvPolynomial (Σ i, κ i) R`, characterized on pure tensors `⨂ₜ[R] i, v i` by
`∏ i, ∑ j, C (v i j) * X ⟨i, j⟩`. -/
@[expose]
noncomputable def toMvPolynomial :
    (⨂[R] i, (κ i → R)) →ₗ[R] MvPolynomial (Σ i, κ i) R :=
  _root_.PiTensorProduct.lift
    ((MultilinearMap.mkPiAlgebra R ι (MvPolynomial (Σ i, κ i) R)).compLinearMap
      (fun i ↦ slotLinearForm R κ i))

/-- Definitional characterization of `PaperLib.PiTensorProduct.toMvPolynomial` via
`PiTensorProduct.lift`. -/
theorem toMvPolynomial_def :
    toMvPolynomial R κ =
      _root_.PiTensorProduct.lift
        ((MultilinearMap.mkPiAlgebra R ι (MvPolynomial (Σ i, κ i) R)).compLinearMap
          (fun i ↦ slotLinearForm R κ i)) :=
  rfl

variable {R κ}

/-- `PaperLib.PiTensorProduct.toMvPolynomial` sends a pure tensor `⨂ₜ[R] i, v i` to the product of
`slotLinearForm R κ i (v i)`. -/
theorem toMvPolynomial_tprod_eq_prod_slotLinearForm (v : ∀ i, κ i → R) :
    toMvPolynomial R κ (⨂ₜ[R] i, v i) = ∏ i : ι, slotLinearForm R κ i (v i) := by
  simp [toMvPolynomial]

/-- `PaperLib.PiTensorProduct.toMvPolynomial` sends a pure tensor `⨂ₜ[R] i, v i` to the product of
the corresponding slotwise linear forms `∏ i, ∑ j, C (v i j) * X ⟨i, j⟩`. -/
@[simp, grind =]
theorem toMvPolynomial_tprod {κ : ι → Type*} [∀ i, Fintype (κ i)] (v : ∀ i, κ i → R) :
    toMvPolynomial R κ (⨂ₜ[R] i, v i) =
      ∏ i : ι, ∑ j : κ i, _root_.MvPolynomial.C (v i j) * _root_.MvPolynomial.X ⟨i, j⟩ := by
  simp [toMvPolynomial]

/-- For every tensor `T : ⨂[R] i, (κ i → R)`, its multilinear polynomial `toMvPolynomial R κ T` is
homogeneous of degree `Fintype.card ι`. -/
theorem isHomogeneous_toMvPolynomial (T : ⨂[R] i, (κ i → R)) :
    (toMvPolynomial R κ T).IsHomogeneous (Fintype.card ι) := by
  refine _root_.PiTensorProduct.induction_on' T (fun c v ↦ ?_) (fun x y hx hy ↦ ?_)
  · rw [_root_.PiTensorProduct.tprodCoeff_eq_smul_tprod, map_smul,
      toMvPolynomial_tprod_eq_prod_slotLinearForm, _root_.MvPolynomial.smul_eq_C_mul]
    refine _root_.MvPolynomial.IsHomogeneous.C_mul ?_ c
    have hcard : (∑ _i : ι, 1) = Fintype.card ι := by
      rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one]
    rw [← hcard]
    exact _root_.MvPolynomial.IsHomogeneous.prod Finset.univ _ (fun _ ↦ 1) fun i _ ↦
      isHomogeneous_slotLinearForm i (v i)
  · rw [map_add]
    exact hx.add hy

end ToMvPolynomial

/-! ### 3. Tensor-Rank-to-Waring-Rank Bridge in Characteristic Zero -/

section RankBridge

variable {K : Type*} [Field K] [CharZero K]
variable {d : ℕ} {κ : Fin d → Type*} [∀ i, Finite (κ i)]

/-- Over a field `K` of characteristic zero and `1 ≤ d`, if `T : ⨂[K] i : Fin d, (κ i → K)` has
tensor rank at most `r`, then `toMvPolynomial K κ T` has degree-`d` Waring rank at most
`2 ^ (d - 1) * r`. -/
theorem hasWaringRankAtMost_toMvPolynomial_of_hasTensorRankAtMost (hd : 1 ≤ d) {r : ℕ}
    {T : ⨂[K] i : Fin d, (κ i → K)}
    (hT : HasTensorRankAtMost K (fun i ↦ κ i → K) r T) :
    PaperLib.MvPolynomial.HasWaringRankAtMost d (2 ^ (d - 1) * r) (toMvPolynomial K κ T) := by
  rcases hT with ⟨f, rfl⟩
  rw [map_sum]
  have hmul : (∑ _a : Fin r, 2 ^ (d - 1)) = 2 ^ (d - 1) * r := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]
  rw [← hmul]
  refine PaperLib.MvPolynomial.HasWaringRankAtMost.sum (d := d)
    (s := (Finset.univ : Finset (Fin r)))
    (f := fun a : Fin r ↦ toMvPolynomial K κ (⨂ₜ[K] i : Fin d, f a i))
    (r := fun _ : Fin r ↦ 2 ^ (d - 1)) fun a _ ↦ ?_
  rw [toMvPolynomial_tprod_eq_prod_slotLinearForm]
  exact PaperLib.MvPolynomial.hasWaringRankAtMost_prod_linearForms hd fun i ↦
    isHomogeneous_slotLinearForm i (f a i)

/-- Over a field `K` of characteristic zero and `1 ≤ d`, the degree-`d` Waring rank of
`toMvPolynomial K κ T` is at most `2 ^ (d - 1)` times the tensor rank of `T`. -/
theorem waringRank_toMvPolynomial_le (hd : 1 ≤ d) (T : ⨂[K] i : Fin d, (κ i → K)) :
    PaperLib.MvPolynomial.waringRank d (toMvPolynomial K κ T) ≤
      2 ^ (d - 1) * tensorRank K (fun i ↦ κ i → K) T := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have hT : HasTensorRankAtMost K (fun i ↦ κ i → K) (tensorRank K (fun i ↦ κ i → K) T) T :=
    tensorRank_le_iff.mp le_rfl
  exact PaperLib.MvPolynomial.waringRank_le_of_hasWaringRankAtMost
    (hasWaringRankAtMost_toMvPolynomial_of_hasTensorRankAtMost hd hT)

/-- Over a field `K` of characteristic zero and `1 ≤ d`, renaming variables along any map
`e : (Σ i : Fin d, κ i) → τ` preserves the upper bound
`waringRank d (rename e (toMvPolynomial K κ T)) ≤ 2 ^ (d - 1) * tensorRank K (fun i ↦ κ i → K) T`.
-/
theorem waringRank_rename_toMvPolynomial_le {τ : Type*} (hd : 1 ≤ d)
    (e : (Σ i : Fin d, κ i) → τ) (T : ⨂[K] i : Fin d, (κ i → K)) :
    PaperLib.MvPolynomial.waringRank d
        (_root_.MvPolynomial.rename e (toMvPolynomial K κ T)) ≤
      2 ^ (d - 1) * tensorRank K (fun i ↦ κ i → K) T := by
  have hhom : (toMvPolynomial K κ T).IsHomogeneous d := by
    simpa using isHomogeneous_toMvPolynomial T
  exact (PaperLib.MvPolynomial.waringRank_rename_le e hhom).trans
    (waringRank_toMvPolynomial_le hd T)

end RankBridge

end PaperLib.PiTensorProduct

namespace PaperLib.MvPolynomial

open _root_.MvPolynomial

/-! ### 4. Non-Vacuity Witnesses on `MvPolynomial (Fin 3) ℚ` -/

section Witnesses

/-- In `ℚ[X₀, X₁, X₂]`, the cubic monomial `X 0 * X 1 * X 2` is nonzero. -/
theorem X_zero_mul_X_one_mul_X_two_ne_zero :
    (X (0 : Fin 3) * X 1 * X 2 : MvPolynomial (Fin 3) ℚ) ≠ 0 := by
  intro h
  have hev := congrArg (eval fun _ : Fin 3 ↦ (1 : ℚ)) h
  simp at hev

/-- In `ℚ[X₀, X₁, X₂]`, the cubic monomial `X 0 * X 1 * X 2` has degree-`3` Waring rank at most
`4`. -/
theorem waringRank_prod_X_fin_three_le_four :
    waringRank 3 (X (0 : Fin 3) * X 1 * X 2 : MvPolynomial (Fin 3) ℚ) ≤ 4 := by
  have hprod : (∏ i : Fin 3, (X i : MvPolynomial (Fin 3) ℚ)) = X 0 * X 1 * X 2 := by
    rw [Fin.prod_univ_three]
  simpa [hprod] using waringRank_prod_X_le (K := ℚ) (d := 3) (by decide : 1 ≤ 3)

end Witnesses

end PaperLib.MvPolynomial
