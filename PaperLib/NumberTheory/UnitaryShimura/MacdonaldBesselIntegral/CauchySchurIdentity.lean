module

public import PaperLib.NumberTheory.UnitaryShimura.MacdonaldBesselIntegral.SchurAlternantCore
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Topology.Algebra.InfiniteSum.Ring

import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Data.Finset.Sort
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Multilinear.Basic
import Mathlib.Order.Hom.Set
import Mathlib.Topology.Instances.Matrix

/-!
# Unramified Cauchy–Schur Identity and Mirabolic Adjoint Normalization

Building on `SchurAlternantCore`, this module proves the classical Cauchy–Binet and Cauchy
determinant identities and derives the arbitrary-rank Cauchy–Littlewood and mirabolic adjoint
Schur-function identities governing unramified local Rankin–Selberg and Bessel integrals:

1. **Classical Cauchy–Binet theorem and Cauchy's determinant identity**:
   General `m × N` Cauchy–Binet minor expansion over arbitrary commutative rings and exact
   evaluation of `det ((1 - x_i y_j)⁻¹)` for all non-resonant parameter pairs.
2. **Polydisc norm-summability and the `(n + 1) × n` Cauchy–Littlewood identity**:
   Unconditional convergence and Euler product factorization of
   `∑_μ z^{|μ|} s_{padZero μ}(α) s_μ(β)` on the open polydisc `∀ i j, ‖z * α i * β j‖ < 1` for
   arbitrary Satake tuples (including colliding parameters).
3. **Arbitrary-rank mirabolic adjoint normalization (Kondo–Jacquet–Shalika)**:
   Exact factorization of `∑_μ t^{|μ|} s_{padZero μ}(α) s_{padZero μ}(α⁻¹)` into `(1 - t^{n+1})`
   times the `GL_{n+1} × GL_{n+1}` adjoint Euler factor via `mirabolicDecompEquiv`.
4. **Concrete low-rank evaluations and polydisc boundary sharpness**:
   Explicit closed evaluations for `n = 1` (`m = 2`) and `n = 2` (`m = 3`), together with divergence
   at `α = (1, 1)`, `β = (1)`, `z = 1` establishing sharpness of the strict polydisc bound.

## Main declarations

- `UnitaryShimura.MacdonaldBesselIntegral.CauchySchur.det_mul_transpose_eq_sum_strictMono`
- `UnitaryShimura.MacdonaldBesselIntegral.CauchySchur.cauchyMat`
- `UnitaryShimura.MacdonaldBesselIntegral.CauchySchur.det_cauchyMat`
- `UnitaryShimura.MacdonaldBesselIntegral.CauchySchur.summable_norm_schurPoly_mul`
- `UnitaryShimura.MacdonaldBesselIntegral.CauchySchur.tsum_schurPoly_mul`
- `UnitaryShimura.MacdonaldBesselIntegral.CauchySchur.summable_cauchyLittlewood_rankinSelberg`
- `UnitaryShimura.MacdonaldBesselIntegral.CauchySchur.tsum_cauchyLittlewood_rankinSelberg`
- `UnitaryShimura.MacdonaldBesselIntegral.CauchySchur.summable_mirabolicAdjoint`
- `UnitaryShimura.MacdonaldBesselIntegral.CauchySchur.tsum_mirabolicAdjoint`
- `UnitaryShimura.MacdonaldBesselIntegral.CauchySchur.not_summable_cauchyLittlewood_at_unit`

## References

- I. G. Macdonald, *Symmetric Functions and Hall Polynomials*, 2nd ed., Ch. I, §4.
- H. Jacquet, I. I. Piatetski-Shapiro, and J. Shalika, *Rankin–Selberg Convolutions*, 1983.
- A. Ichino and T. Ikeda, *On the central critical values of triple product L-functions*, 2010, §2.
- R. N. Harris, *The refined Gross–Prasad conjecture for unitary groups*, 2014, §3.
-/

@[expose] public section
noncomputable section

open Filter Finset Matrix
open scoped BigOperators Topology

namespace UnitaryShimura.MacdonaldBesselIntegral.CauchySchur

open scoped DominantWeight

/-! ### 1. Finite Cauchy–Binet Theorem and Cauchy's Determinant Identity -/

/-- **Classical Cauchy–Binet Theorem**: for any commutative ring `R` and `m × N` matrices `A` and
`B`, `det (A * Bᵀ)` equals the sum over strictly increasing column selections
`k : Fin m → Fin N` of the product of the corresponding `m × m` minors. -/
theorem det_mul_transpose_eq_sum_strictMono {R : Type*} [CommRing R] {m N : ℕ}
    (A B : Matrix (Fin m) (Fin N) R) :
    (A * Bᵀ).det =
      ∑ k : { f : Fin m → Fin N // StrictMono f },
        (A.submatrix id k.1).det * (B.submatrix id k.1).det := by
  have htr : (A * Bᵀ).det = (B * Aᵀ).det := by
    rw [← Matrix.det_transpose, Matrix.transpose_mul, Matrix.transpose_transpose]
  rw [htr]
  have hml : (B * Aᵀ).det = Matrix.detRowAlternating.toMultilinearMap
      (fun i : Fin m ↦ ∑ d : Fin N, fun j : Fin m ↦ B i d * A j d) := by
    change (B * Aᵀ).det =
      (Matrix.of fun i j : Fin m ↦ (∑ d : Fin N, fun l : Fin m ↦ B i d * A l d) j).det
    congr 1
    ext i j
    simp [Matrix.mul_apply, Finset.sum_apply]
  rw [hml, MultilinearMap.map_sum]
  have hterm : ∀ r : Fin m → Fin N,
      Matrix.detRowAlternating.toMultilinearMap (fun i j : Fin m ↦ B i (r i) * A j (r i)) =
        (∏ i : Fin m, B i (r i)) * (A.submatrix id r).det := by
    intro r
    have hrow : Matrix.detRowAlternating.toMultilinearMap
        (fun i j : Fin m ↦ B i (r i) * A j (r i)) =
        (Matrix.of fun i j : Fin m ↦ B i (r i) * ((A.submatrix id r)ᵀ i j)).det := rfl
    rw [hrow, Matrix.det_mul_column, Matrix.det_transpose]
  simp_rw [hterm]
  let injSet : Finset (Fin m → Fin N) := Finset.univ.filter Function.Injective
  have hfilter : (∑ r : Fin m → Fin N, (∏ i : Fin m, B i (r i)) * (A.submatrix id r).det) =
      ∑ r ∈ injSet, (∏ i : Fin m, B i (r i)) * (A.submatrix id r).det := by
    rw [← Finset.sum_subset (Finset.subset_univ injSet)]
    intro r _ hnot
    have hni : ¬ Function.Injective r := by
      simpa [injSet] using hnot
    unfold Function.Injective at hni
    have hex : ∃ j₁ j₂ : Fin m, r j₁ = r j₂ ∧ j₁ ≠ j₂ := by
      by_contra hall
      apply hni
      intro j₁ j₂ heq
      by_contra hne
      exact hall ⟨j₁, j₂, heq, hne⟩
    rcases hex with ⟨j₁, j₂, hr_eq, hj_ne⟩
    have hdet0 : (A.submatrix id r).det = 0 :=
      Matrix.det_zero_of_column_eq hj_ne fun _ ↦ by simp [hr_eq]
    rw [hdet0, mul_zero]
  rw [hfilter]
  have hprod_sum :
      (∑ k : { f : Fin m → Fin N // StrictMono f },
        (A.submatrix id k.1).det * (B.submatrix id k.1).det) =
      ∑ p ∈ (Finset.univ : Finset ({ f : Fin m → Fin N // StrictMono f } × Equiv.Perm (Fin m))),
        (∏ i : Fin m, B i ((p.1.1 ∘ p.2) i)) * (A.submatrix id (p.1.1 ∘ p.2)).det := by
    rw [← Finset.univ_product_univ, Finset.sum_product]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← Matrix.det_transpose (B.submatrix id k.1),
      Matrix.det_apply' (B.submatrix id k.1)ᵀ, Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    have hperm : A.submatrix id (k.1 ∘ σ) = (A.submatrix id k.1).submatrix id σ := rfl
    rw [hperm, Matrix.det_permute']
    simp only [Matrix.transpose_apply, Matrix.submatrix_apply, id_eq, Function.comp_apply]
    ring
  rw [hprod_sum]
  symm
  refine Finset.sum_bij (M := R)
    (fun (p : { f : Fin m → Fin N // StrictMono f } × Equiv.Perm (Fin m)) _ ↦ p.1.1 ∘ p.2)
    ?_ ?_ ?_ ?_
  · exact fun p _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, p.1.2.injective.comp p.2.injective⟩
  · intro p₁ _ p₂ _ heq
    have hrange_perm : ∀ (f : Fin m → Fin N) (σ : Equiv.Perm (Fin m)),
        Set.range (f ∘ σ) = Set.range f := by
      intro f σ
      ext d
      simp only [Set.mem_range, Function.comp_apply]
      exact ⟨fun ⟨i, hi⟩ ↦ ⟨σ i, hi⟩, fun ⟨i, hi⟩ ↦ ⟨σ.symm i, by simp [hi]⟩⟩
    have hrange : Set.range p₁.1.1 = Set.range p₂.1.1 := by
      rw [← hrange_perm p₁.1.1 p₁.2, heq, hrange_perm p₂.1.1 p₂.2]
    have hk_eq : p₁.1 = p₂.1 := Subtype.ext (p₁.1.2.eq_of_range_eq p₂.1.2 hrange)
    rcases p₁ with ⟨k₁, σ₁⟩
    rcases p₂ with ⟨k₂, σ₂⟩
    dsimp at hk_eq heq
    subst hk_eq
    congr 1
    exact Equiv.ext fun i ↦ k₁.2.injective (congrFun heq i)
  · intro r hr
    have hinj : Function.Injective r := (Finset.mem_filter.mp hr).2
    let img : Finset (Fin N) := Finset.univ.image r
    have hcard : img.card = m := by
      rw [Finset.card_image_of_injective _ hinj, Finset.card_fin]
    let e : Fin m ↪o Fin N := img.orderEmbOfFin hcard
    let isoImg : Fin m ≃ img := (img.orderIsoOfFin hcard).toEquiv
    let rToImg : Fin m → img := fun i ↦ ⟨r i, Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩⟩
    have hr_bij : Function.Bijective rToImg := by
      rw [Fintype.bijective_iff_injective_and_card]
      refine ⟨fun _ _ h ↦ hinj (congrArg Subtype.val h), ?_⟩
      rw [Fintype.card_fin, Fintype.card_coe, hcard]
    let σ : Equiv.Perm (Fin m) := (Equiv.ofBijective rToImg hr_bij).trans isoImg.symm
    refine ⟨(⟨e, e.strictMono⟩, σ), Finset.mem_univ _, ?_⟩
    funext i
    change e (isoImg.symm (rToImg i)) = r i
    have hcoe : e (isoImg.symm (rToImg i)) =
        ((isoImg (isoImg.symm (rToImg i)) : img) : Fin N) := by
      simpa [e, isoImg] using
        (Finset.coe_orderIsoOfFin_apply img hcard (isoImg.symm (rToImg i))).symm
    rw [hcoe, Equiv.apply_symm_apply]
  · exact fun _ _ ↦ rfl

/-- Cauchy matrix `((1 - x i * y j)⁻¹)` attached to two tuples `x y : Fin m → ℂ`. -/
def cauchyMat {m : ℕ} (x y : Fin m → ℂ) : Matrix (Fin m) (Fin m) ℂ :=
  Matrix.of fun i j ↦ (1 - x i * y j)⁻¹

@[simp]
theorem cauchyMat_apply {m : ℕ} (x y : Fin m → ℂ) (i j : Fin m) :
    cauchyMat x y i j = (1 - x i * y j)⁻¹ :=
  rfl

theorem det_cauchyMat_fin_zero (x y : Fin 0 → ℂ) : (cauchyMat x y).det = 1 := by
  simp

theorem det_cauchyMat_fin_one (x y : Fin 1 → ℂ) :
    (cauchyMat x y).det = (1 - x 0 * y 0)⁻¹ := by
  rw [Matrix.det_fin_one, cauchyMat_apply]

theorem cauchyMat_zero_right {m : ℕ} (x : Fin m → ℂ) (i j : Fin m) :
    cauchyMat x (fun _ ↦ 0) i j = 1 := by
  simp

/-- **Cauchy's Determinant Identity**: for every `m` and all tuples `x y : Fin m → ℂ` with
`1 - x i * y j ≠ 0`, `det ((1 - x i * y j)⁻¹)` equals the product of the two Vandermonde
determinants divided by `∏ i, ∏ j, (1 - x i * y j)`. -/
theorem det_cauchyMat {m : ℕ} (x y : Fin m → ℂ) (hxy : ∀ i j : Fin m, 1 - x i * y j ≠ 0) :
    (cauchyMat x y).det =
      vandermondeDet x * vandermondeDet y * ∏ i : Fin m, ∏ j : Fin m, (1 - x i * y j)⁻¹ := by
  induction m with
  | zero =>
    simp
  | succ n ih =>
    let c : Fin (n + 1) → ℂ := Fin.cases 0 (fun i ↦ (1 - x 0 * y 0) * (1 - x i.succ * y 0)⁻¹)
    have hc0 : c 0 = 0 := rfl
    have hB_ex : ∃ B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ,
        (∀ j : Fin (n + 1), B 0 j = cauchyMat x y 0 j) ∧
        (∀ (i : Fin n) (j : Fin (n + 1)),
          B i.succ j = cauchyMat x y i.succ j - c i.succ * cauchyMat x y 0 j) :=
      ⟨Matrix.of fun i j ↦ Fin.cases (cauchyMat x y 0 j)
        (fun i' ↦ cauchyMat x y i'.succ j - c i'.succ * cauchyMat x y 0 j) i,
        fun _ ↦ rfl, fun _ _ ↦ rfl⟩
    rcases hB_ex with ⟨B, hB_zero, hB_succ⟩
    have hdetB : (cauchyMat x y).det = B.det := by
      refine Matrix.det_eq_of_forall_row_eq_smul_add_const c 0 hc0 fun i j ↦ ?_
      refine Fin.cases ?_ (fun _ ↦ ?_) i
      · rw [hB_zero, hc0, zero_mul, add_zero]
      · rw [hB_succ, hB_zero, sub_add_cancel]
    have hentry : ∀ (i : Fin n) (j : Fin (n + 1)),
        B i.succ j =
          ((x i.succ - x 0) * (1 - x i.succ * y 0)⁻¹) *
            ((y j - y 0) * (1 - x 0 * y j)⁻¹) * (1 - x i.succ * y j)⁻¹ := by
      intro i j
      rw [hB_succ, cauchyMat_apply, cauchyMat_apply]
      change (1 - x i.succ * y j)⁻¹ -
          ((1 - x 0 * y 0) * (1 - x i.succ * y 0)⁻¹) * (1 - x 0 * y j)⁻¹ = _
      set d1 : ℂ := 1 - x i.succ * y j
      set d2 : ℂ := 1 - x i.succ * y 0
      set d3 : ℂ := 1 - x 0 * y j
      have h1 : d1 ≠ 0 := hxy i.succ j
      have h2 : d2 ≠ 0 := hxy i.succ 0
      have h3 : d3 ≠ 0 := hxy 0 j
      refine mul_right_cancel₀ (mul_ne_zero (mul_ne_zero h1 h2) h3) ?_
      have hlhs : (d1⁻¹ - (1 - x 0 * y 0) * d2⁻¹ * d3⁻¹) * (d1 * d2 * d3) =
          (d1⁻¹ * d1) * (d2 * d3) - (1 - x 0 * y 0) * (d2⁻¹ * d2) * (d3⁻¹ * d3) * d1 := by ring
      have hrhs : (((x i.succ - x 0) * d2⁻¹) * ((y j - y 0) * d3⁻¹) * d1⁻¹) * (d1 * d2 * d3) =
          (x i.succ - x 0) * (y j - y 0) * (d1⁻¹ * d1) * (d2⁻¹ * d2) * (d3⁻¹ * d3) := by ring
      rw [hlhs, hrhs, inv_mul_cancel₀ h1, inv_mul_cancel₀ h2, inv_mul_cancel₀ h3]
      simp only [d1, d2, d3]
      ring
    rw [hdetB, Matrix.det_succ_column B 0, Finset.sum_eq_single (0 : Fin (n + 1))]
    · have hsign : ((-1 : ℂ) ^ (((0 : Fin (n + 1)) : ℕ) + ((0 : Fin (n + 1)) : ℕ))) = 1 := by
        simp
      have hsub_eq : B.submatrix (Fin.succAbove (0 : Fin (n + 1)))
          (Fin.succAbove (0 : Fin (n + 1))) = B.submatrix Fin.succ Fin.succ := by
        rw [Fin.succAbove_zero]
      rw [hsign, one_mul, hB_zero 0, cauchyMat_apply, hsub_eq]
      let u : Fin n → ℂ := fun i ↦ (x i.succ - x 0) * (1 - x i.succ * y 0)⁻¹
      let v : Fin n → ℂ := fun j ↦ (y j.succ - y 0) * (1 - x 0 * y j.succ)⁻¹
      have hsub_mat : B.submatrix Fin.succ Fin.succ =
          Matrix.of fun i j : Fin n ↦ u i *
            (Matrix.of fun i' j' : Fin n ↦
              v j' * cauchyMat (x ∘ Fin.succ) (y ∘ Fin.succ) i' j') i j := by
        ext i j
        rw [Matrix.submatrix_apply, hentry i j.succ]
        simp only [Matrix.of_apply, cauchyMat_apply, Function.comp_apply, u, v]
        ring
      rw [hsub_mat, Matrix.det_mul_column, Matrix.det_mul_row,
        ih (x ∘ Fin.succ) (y ∘ Fin.succ) (fun i j ↦ hxy i.succ j.succ)]
      have hu_prod : (∏ i : Fin n, u i) =
          (∏ i : Fin n, (x i.succ - x 0)) * ∏ i : Fin n, (1 - x i.succ * y 0)⁻¹ :=
        Finset.prod_mul_distrib
      have hv_prod : (∏ j : Fin n, v j) =
          (∏ j : Fin n, (y j.succ - y 0)) * ∏ j : Fin n, (1 - x 0 * y j.succ)⁻¹ :=
        Finset.prod_mul_distrib
      have hden_split :
          (∏ i : Fin (n + 1), ∏ j : Fin (n + 1), (1 - x i * y j)⁻¹) =
            (1 - x 0 * y 0)⁻¹ * (∏ j : Fin n, (1 - x 0 * y j.succ)⁻¹) *
              (∏ i : Fin n, (1 - x i.succ * y 0)⁻¹) *
              ∏ i : Fin n, ∏ j : Fin n, (1 - x i.succ * y j.succ)⁻¹ := by
        rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
        have htail : (∏ i : Fin n, ∏ j : Fin (n + 1), (1 - x i.succ * y j)⁻¹) =
            (∏ i : Fin n, (1 - x i.succ * y 0)⁻¹) *
              ∏ i : Fin n, ∏ j : Fin n, (1 - x i.succ * y j.succ)⁻¹ := by
          rw [← Finset.prod_mul_distrib]
          exact Finset.prod_congr rfl fun i _ ↦ Fin.prod_univ_succ _
        rw [htail]
        ring
      rw [hu_prod, hv_prod, vandermondeDet_succ x, vandermondeDet_succ y, hden_split]
      dsimp only [Function.comp_apply]
      ring
    · intro i _ hi0
      obtain ⟨i', rfl⟩ := Fin.eq_succ_of_ne_zero hi0
      have hBi0 : B i'.succ 0 = 0 := by
        rw [hentry i' 0]
        ring
      rw [hBi0, mul_zero, zero_mul]
    · exact fun h0 ↦ absurd (Finset.mem_univ 0) h0

/-! ### 2. Polydisc Norm-Summability and the `(n + 1) × n` Cauchy–Littlewood Identity -/

private lemma sum_add_one_le_prod_add_one {m : ℕ} (f : Fin m → ℕ) :
    (∑ i : Fin m, f i) + 1 ≤ ∏ i : Fin m, (f i + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc, Fin.prod_univ_castSucc]
    have hstep : (∑ i : Fin m, f i.castSucc) + 1 ≤ ∏ i : Fin m, (f i.castSucc + 1) :=
      ih (f ∘ Fin.castSucc)
    have hmul : ((∑ i : Fin m, f i.castSucc) + 1) * (f (Fin.last m) + 1) ≤
        (∏ i : Fin m, (f i.castSucc + 1)) * (f (Fin.last m) + 1) :=
      Nat.mul_le_mul_right _ hstep
    have hexp : ((∑ i : Fin m, f i.castSucc) + 1) * (f (Fin.last m) + 1) =
        (∑ i : Fin m, f i.castSucc) * f (Fin.last m) +
          ((∑ i : Fin m, f i.castSucc) + f (Fin.last m) + 1) := by ring
    omega

private lemma summable_one_dim_pow_mul_geom (K : ℕ) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    Summable (fun n : ℕ ↦ ((n + 1 : ℝ) ^ K) * ρ ^ n) := by
  by_cases h0 : ρ = 0
  · subst h0
    refine summable_of_ne_finset_zero (s := {0}) fun n hn ↦ ?_
    have hne : n ≠ 0 := by
      simpa using hn
    rw [zero_pow hne, mul_zero]
  · have hρ_pos : 0 < ρ := lt_of_le_of_ne hρ0 (Ne.symm h0)
    have hnorm : ‖ρ‖ < 1 := by
      rw [Real.norm_of_nonneg hρ0]
      exact hρ1
    have hbase : Summable (fun m : ℕ ↦ (m : ℝ) ^ K * ρ ^ m) :=
      summable_pow_mul_geometric_of_norm_lt_one K hnorm
    have hshift := (summable_nat_add_iff 1).mpr hbase
    have heq : (fun n : ℕ ↦ ((n + 1 : ℝ) ^ K) * ρ ^ n) =
        fun n : ℕ ↦ ρ⁻¹ * ((fun m : ℕ ↦ (m : ℝ) ^ K * ρ ^ m) (n + 1)) := by
      funext n
      dsimp
      push_cast
      rw [pow_succ]
      field_simp [hρ_pos.ne']
    rw [heq]
    exact hshift.mul_left ρ⁻¹

private lemma summable_prod_pow_mul_geom (m K : ℕ) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    Summable (fun f : Fin m → ℕ ↦ ∏ i : Fin m, (((f i + 1 : ℝ) ^ K) * ρ ^ (f i))) := by
  induction m with
  | zero => exact (hasSum_fintype _).summable
  | succ m ih =>
    let e : (ℕ × (Fin m → ℕ)) ≃ (Fin (m + 1) → ℕ) :=
      { toFun := fun p ↦ Fin.cons p.1 p.2
        invFun := fun f ↦ (f 0, Fin.tail f)
        left_inv := fun p ↦ by simp
        right_inv := fun f ↦ Fin.cons_self_tail f }
    rw [← Equiv.summable_iff e]
    have heq : ((fun f : Fin (m + 1) → ℕ ↦
          ∏ i : Fin (m + 1), (((f i + 1 : ℝ) ^ K) * ρ ^ (f i))) ∘ e) =
        fun p : ℕ × (Fin m → ℕ) ↦
          (((p.1 + 1 : ℝ) ^ K) * ρ ^ p.1) *
            ∏ i : Fin m, (((p.2 i + 1 : ℝ) ^ K) * ρ ^ (p.2 i)) := by
      funext p
      simp [e, Fin.prod_univ_succ]
    rw [heq]
    exact Summable.mul_of_nonneg (summable_one_dim_pow_mul_geom K hρ0 hρ1) ih
      (fun _ ↦ by positivity) (fun _ ↦ Finset.prod_nonneg fun _ _ ↦ by positivity)

theorem summable_weight_pow_mul_geom (m K : ℕ) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    Summable (fun μ : DominantWeight m ↦ ((μ.weight + 1 : ℝ) ^ K) * ρ ^ μ.weight) := by
  have hdom : Summable (fun μ : DominantWeight m ↦
      ∏ i : Fin m, (((μ i + 1 : ℝ) ^ K) * ρ ^ (μ i))) :=
    (summable_prod_pow_mul_geom m K hρ0 hρ1).comp_injective (DominantWeight.toFun_injective m)
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun μ ↦ ?_) hdom
  have h1 : (μ.weight + 1 : ℝ) ≤ ∏ i : Fin m, ((μ i : ℝ) + 1) := by
    exact_mod_cast sum_add_one_le_prod_add_one μ.toFun
  have hpow : (μ.weight + 1 : ℝ) ^ K ≤ (∏ i : Fin m, ((μ i : ℝ) + 1)) ^ K :=
    pow_le_pow_left₀ (by positivity) h1 K
  have hrw_pow : ∏ i : Fin m, ((μ i : ℝ) + 1) ^ K = (∏ i : Fin m, ((μ i : ℝ) + 1)) ^ K :=
    Finset.prod_pow Finset.univ K (fun i : Fin m ↦ (μ i : ℝ) + 1)
  have hrw_rho : ∏ i : Fin m, ρ ^ (μ i) = ρ ^ μ.weight :=
    Finset.prod_pow_eq_pow_sum Finset.univ (fun i : Fin m ↦ μ i) ρ
  rw [Finset.prod_mul_distrib, hrw_pow, hrw_rho]
  exact mul_le_mul_of_nonneg_right hpow (pow_nonneg hρ0 _)

private lemma exists_polydisc_margin {m : ℕ} (x y : Fin m → ℂ)
    (hxy : ∀ i j : Fin m, ‖x i * y j‖ < 1) :
    ∃ A B η ρ : ℝ,
      0 ≤ A ∧ 0 ≤ B ∧ 0 < η ∧ 0 ≤ ρ ∧ ρ < 1 ∧
      (∀ i : Fin m, ‖x i‖ ≤ A) ∧ (∀ j : Fin m, ‖y j‖ ≤ B) ∧
      (A + η) * (B + η) ≤ ρ := by
  rcases m with _ | k
  · refine ⟨0, 0, 1 / 2, 1 / 2, le_refl 0, le_refl 0, by norm_num, by norm_num, by norm_num,
      fun i ↦ i.elim0, fun j ↦ j.elim0, by norm_num⟩
  · have hne : (Finset.univ : Finset (Fin (k + 1))).Nonempty := Finset.univ_nonempty
    let A := Finset.univ.sup' hne fun i ↦ ‖x i‖
    let B := Finset.univ.sup' hne fun j ↦ ‖y j‖
    have hA0 : 0 ≤ A := le_trans (norm_nonneg (x 0)) (Finset.le_sup' (fun i ↦ ‖x i‖) (mem_univ 0))
    have hB0 : 0 ≤ B := le_trans (norm_nonneg (y 0)) (Finset.le_sup' (fun j ↦ ‖y j‖) (mem_univ 0))
    obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' hne (fun i ↦ ‖x i‖)
    obtain ⟨j₀, _, hj₀⟩ := Finset.exists_mem_eq_sup' hne (fun j ↦ ‖y j‖)
    have hAB_lt : A * B < 1 := by
      have h := hxy i₀ j₀
      rw [norm_mul, ← hi₀, ← hj₀] at h
      exact h
    let ρ := (A * B + 1) / 2
    have hρ_def : ρ = (A * B + 1) / 2 := rfl
    have hρ_gt : A * B < ρ := by linarith
    have hρ1 : ρ < 1 := by linarith
    have hρ0 : 0 ≤ ρ := by nlinarith
    let η := min 1 ((ρ - A * B) / (2 * (A + B + 1)))
    have hη_pos : 0 < η := lt_min zero_lt_one (div_pos (by linarith) (by linarith))
    have hη1 : η ≤ 1 := min_le_left _ _
    have hη2 : η * (2 * (A + B + 1)) ≤ ρ - A * B :=
      (le_div_iff₀ (by linarith)).mp (min_le_right 1 ((ρ - A * B) / (2 * (A + B + 1))))
    refine ⟨A, B, η, ρ, hA0, hB0, hη_pos, hρ0, hρ1,
      fun i ↦ Finset.le_sup' (fun l ↦ ‖x l‖) (mem_univ i),
      fun j ↦ Finset.le_sup' (fun l ↦ ‖y l‖) (mem_univ j), ?_⟩
    nlinarith

/-- Absolute (norm) summability of the square Schur series `∑_μ ‖s_μ(x) s_μ(y)‖` on the open
polydisc `∀ i j, ‖x i * y j‖ < 1`. -/
theorem summable_norm_schurPoly_mul {m : ℕ} (x y : Fin m → ℂ)
    (hxy : ∀ i j : Fin m, ‖x i * y j‖ < 1) :
    Summable (fun μ : DominantWeight m ↦ ‖schurPoly μ x * schurPoly μ y‖) := by
  obtain ⟨A, B, η, ρ, hA0, hB0, hη_pos, hρ0, hρ1, hxA, hyB, hABρ⟩ :=
    exists_polydisc_margin x y hxy
  have hAB_le : A * B ≤ ρ := by nlinarith
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun μ ↦ ?_)
    (summable_weight_pow_mul_geom m (2 * (m * m)) hρ0 hρ1)
  rw [norm_mul]
  have h1 := norm_schurPoly_le μ x hA0 hxA
  have h2 := norm_schurPoly_le μ y hB0 hyB
  calc
    ‖schurPoly μ x‖ * ‖schurPoly μ y‖
      ≤ (((μ.weight + 1 : ℝ) ^ (m * m)) * A ^ μ.weight) *
          (((μ.weight + 1 : ℝ) ^ (m * m)) * B ^ μ.weight) :=
        mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
    _ = ((μ.weight + 1 : ℝ) ^ (2 * (m * m))) * (A * B) ^ μ.weight := by
        rw [mul_pow, two_mul, pow_add]
        ring
    _ ≤ ((μ.weight + 1 : ℝ) ^ (2 * (m * m))) * ρ ^ μ.weight :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg hA0 hB0) hAB_le _) (by positivity)

private def truncDom (m N : ℕ) : Finset (DominantWeight m) :=
  (Finset.univ : Finset { f : Fin m → Fin N // StrictMono f }).map
    ⟨fun k ↦ (ascExpEquiv m).symm ⟨fun j ↦ (k.1 j).val, fun _ _ h ↦ k.2 h⟩,
      fun _ _ h ↦ Subtype.ext (funext fun j ↦
        Fin.ext (congrFun (congrArg Subtype.val ((ascExpEquiv m).symm.injective h)) j))⟩

private lemma tendsto_truncDom_atTop (m : ℕ) : Tendsto (truncDom m) atTop atTop := by
  rw [Filter.tendsto_atTop]
  intro s
  let bound : DominantWeight m → ℕ := fun μ ↦ Finset.univ.sup μ.ascExp + 1
  refine Filter.eventually_atTop.mpr ⟨s.sup bound, fun N hN μ hμs ↦ Finset.mem_map.mpr ?_⟩
  have hμ_lt : ∀ j : Fin m, μ.ascExp j < N := fun j ↦
    lt_of_lt_of_le (Nat.lt_succ_of_le (Finset.le_sup (f := μ.ascExp) (Finset.mem_univ j)))
      (le_trans (Finset.le_sup (f := bound) hμs) hN)
  refine ⟨⟨fun j ↦ ⟨μ.ascExp j, hμ_lt j⟩, fun _ _ hij ↦ Fin.lt_def.mpr (μ.strictMono_ascExp hij)⟩,
    Finset.mem_univ _, ?_⟩
  exact (ascExpEquiv m).symm_apply_apply μ

private lemma tendsto_prod_finset {α ι : Type*} {l : Filter α} (s : Finset ι)
    {f : ι → α → ℂ} {g : ι → ℂ} (hf : ∀ i ∈ s, Tendsto (f i) l (nhds (g i))) :
    Tendsto (fun a ↦ ∏ i ∈ s, f i a) l (nhds (∏ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using (tendsto_const_nhds : Tendsto (fun _ : α ↦ (1 : ℂ)) l (nhds 1))
  | insert j s hj ih =>
    have heq : (fun a ↦ ∏ i ∈ insert j s, f i a) = fun a ↦ f j a * ∏ i ∈ s, f i a :=
      funext fun _ ↦ Finset.prod_insert hj
    rw [heq, Finset.prod_insert hj]
    exact (hf j (Finset.mem_insert_self j s)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma tsum_schurPoly_mul_of_injective {m : ℕ} {x y : Fin m → ℂ}
    (hx : Function.Injective x) (hy : Function.Injective y)
    (hxy : ∀ i j : Fin m, ‖x i * y j‖ < 1) :
    (∑' μ : DominantWeight m, schurPoly μ x * schurPoly μ y) =
      ∏ i : Fin m, ∏ j : Fin m, (1 - x i * y j)⁻¹ := by
  have hsum : Summable (fun μ : DominantWeight m ↦ schurPoly μ x * schurPoly μ y) :=
    (summable_norm_schurPoly_mul x y hxy).of_norm
  let M : ℕ → Matrix (Fin m) (Fin m) ℂ :=
    fun N ↦ Matrix.of fun i j ↦ ∑ d : Fin N, (x i * y j) ^ d.val
  have hM_det : ∀ N : ℕ, (M N).det =
      (∑ μ ∈ truncDom m N, schurPoly μ x * schurPoly μ y) *
        (vandermondeDet x * vandermondeDet y) := by
    intro N
    let A : Matrix (Fin m) (Fin N) ℂ := Matrix.of fun i d ↦ (x i) ^ d.val
    let B : Matrix (Fin m) (Fin N) ℂ := Matrix.of fun j d ↦ (y j) ^ d.val
    have hMN : M N = A * Bᵀ := by
      ext i j
      simp [M, A, B, Matrix.mul_apply, mul_pow]
    rw [hMN, det_mul_transpose_eq_sum_strictMono A B, truncDom, Finset.sum_map, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    let μ := (ascExpEquiv m).symm ⟨fun j ↦ (k.1 j).val, fun _ _ h ↦ k.2 h⟩
    have hμ_exp : μ.ascExp = fun j ↦ (k.1 j).val := by
      change (ascExpEquiv m μ).1 = _
      rw [Equiv.apply_symm_apply]
    have hA_sub : A.submatrix id k.1 = alternantMat μ.ascExp x := by
      ext i j
      simp [A, alternantMat_apply, hμ_exp]
    have hB_sub : B.submatrix id k.1 = alternantMat μ.ascExp y := by
      ext i j
      simp [B, alternantMat_apply, hμ_exp]
    rw [hA_sub, hB_sub, det_alternantMat_ascExp μ x, det_alternantMat_ascExp μ y]
    change schurPoly μ x * vandermondeDet x * (schurPoly μ y * vandermondeDet y) =
      schurPoly μ x * schurPoly μ y * (vandermondeDet x * vandermondeDet y)
    ring
  have htend_M : Tendsto M atTop (nhds (cauchyMat x y)) := by
    change Tendsto (fun N (i j : Fin m) ↦ M N i j) atTop (nhds fun i j : Fin m ↦ cauchyMat x y i j)
    refine tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ ?_
    have heq : (fun N : ℕ ↦ M N i j) = fun N : ℕ ↦ ∑ d ∈ Finset.range N, (x i * y j) ^ d :=
      funext fun N ↦ Fin.sum_univ_eq_sum_range (fun d ↦ (x i * y j) ^ d) N
    rw [heq, cauchyMat_apply]
    exact (hasSum_geometric_of_norm_lt_one (hxy i j)).tendsto_sum_nat
  have htend_det : Tendsto (fun N : ℕ ↦ (M N).det) atTop (nhds (cauchyMat x y).det) :=
    (continuous_id.matrix_det.tendsto (cauchyMat x y)).comp htend_M
  have htend_rhs : Tendsto
      (fun N : ℕ ↦ (∑ μ ∈ truncDom m N, schurPoly μ x * schurPoly μ y) *
        (vandermondeDet x * vandermondeDet y))
      atTop (nhds ((∑' μ : DominantWeight m, schurPoly μ x * schurPoly μ y) *
        (vandermondeDet x * vandermondeDet y))) :=
    (hsum.hasSum.comp (tendsto_truncDom_atTop m)).mul_const _
  rw [funext hM_det] at htend_det
  have heq_lim := tendsto_nhds_unique htend_rhs htend_det
  have hne_one : ∀ i j : Fin m, 1 - x i * y j ≠ 0 := by
    intro i j h0
    have hn := hxy i j
    rw [(sub_eq_zero.mp h0).symm, norm_one] at hn
    exact lt_irrefl 1 hn
  rw [det_cauchyMat x y hne_one] at heq_lim
  have hvxy : vandermondeDet x * vandermondeDet y ≠ 0 :=
    mul_ne_zero (vandermondeDet_ne_zero_iff.mpr hx) (vandermondeDet_ne_zero_iff.mpr hy)
  refine mul_right_cancel₀ hvxy ?_
  calc
    (∑' μ : DominantWeight m, schurPoly μ x * schurPoly μ y) *
        (vandermondeDet x * vandermondeDet y)
      = vandermondeDet x * vandermondeDet y *
          ∏ i : Fin m, ∏ j : Fin m, (1 - x i * y j)⁻¹ := heq_lim
    _ = (∏ i : Fin m, ∏ j : Fin m, (1 - x i * y j)⁻¹) *
          (vandermondeDet x * vandermondeDet y) := by ring

/-- **Square `m × m` Cauchy–Littlewood Identity**: valid unconditionally for all parameter tuples
`x y : Fin m → ℂ` (including colliding coordinates) satisfying `∀ i j, ‖x i * y j‖ < 1`. -/
theorem tsum_schurPoly_mul {m : ℕ} (x y : Fin m → ℂ)
    (hxy : ∀ i j : Fin m, ‖x i * y j‖ < 1) :
    (∑' μ : DominantWeight m, schurPoly μ x * schurPoly μ y) =
      ∏ i : Fin m, ∏ j : Fin m, (1 - x i * y j)⁻¹ := by
  obtain ⟨A, B, η, ρ, hA0, hB0, hη_pos, hρ0, hρ1, hxA, hyB, hABρ⟩ :=
    exists_polydisc_margin x y hxy
  obtain ⟨xSeq, hx_inj, hx_dist, hx_tend⟩ := exists_injective_perturb_seq x hη_pos
  obtain ⟨ySeq, hy_inj, hy_dist, hy_tend⟩ := exists_injective_perturb_seq y hη_pos
  have hx_bound : ∀ (r : ℕ) (i : Fin m), ‖xSeq r i‖ ≤ A + η := by
    intro r i
    have h1 := norm_add_le (x i) (xSeq r i - x i)
    rw [add_sub_cancel] at h1
    exact le_trans h1 (add_le_add (hxA i) (hx_dist r i))
  have hy_bound : ∀ (r : ℕ) (j : Fin m), ‖ySeq r j‖ ≤ B + η := by
    intro r j
    have h1 := norm_add_le (y j) (ySeq r j - y j)
    rw [add_sub_cancel] at h1
    exact le_trans h1 (add_le_add (hyB j) (hy_dist r j))
  have hxy_seq_lt : ∀ (r : ℕ) (i j : Fin m), ‖xSeq r i * ySeq r j‖ < 1 := by
    intro r i j
    rw [norm_mul]
    have hle : ‖xSeq r i‖ * ‖ySeq r j‖ ≤ (A + η) * (B + η) :=
      mul_le_mul (hx_bound r i) (hy_bound r j) (norm_nonneg _) (by linarith)
    exact lt_of_le_of_lt (le_trans hle hABρ) hρ1
  let bound : DominantWeight m → ℝ :=
    fun μ ↦ ((μ.weight + 1 : ℝ) ^ (2 * (m * m))) * ρ ^ μ.weight
  have hterm_tend : ∀ μ : DominantWeight m,
      Tendsto (fun r : ℕ ↦ schurPoly μ (xSeq r) * schurPoly μ (ySeq r))
        atTop (nhds (schurPoly μ x * schurPoly μ y)) :=
    fun μ ↦ (((continuous_schurPoly μ).tendsto x).comp hx_tend).mul
      (((continuous_schurPoly μ).tendsto y).comp hy_tend)
  have hdom : ∀ᶠ r : ℕ in atTop, ∀ μ : DominantWeight m,
      ‖schurPoly μ (xSeq r) * schurPoly μ (ySeq r)‖ ≤ bound μ := by
    refine Filter.Eventually.of_forall fun r μ ↦ ?_
    rw [norm_mul]
    have h1 := norm_schurPoly_le μ (xSeq r) (by linarith) (hx_bound r)
    have h2 := norm_schurPoly_le μ (ySeq r) (by linarith) (hy_bound r)
    calc
      ‖schurPoly μ (xSeq r)‖ * ‖schurPoly μ (ySeq r)‖
        ≤ (((μ.weight + 1 : ℝ) ^ (m * m)) * (A + η) ^ μ.weight) *
            (((μ.weight + 1 : ℝ) ^ (m * m)) * (B + η) ^ μ.weight) :=
          mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
      _ = ((μ.weight + 1 : ℝ) ^ (2 * (m * m))) * ((A + η) * (B + η)) ^ μ.weight := by
          rw [mul_pow, two_mul, pow_add]
          ring
      _ ≤ bound μ :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hABρ _) (by positivity)
  have htend_lhs : Tendsto
      (fun r : ℕ ↦ ∑' μ : DominantWeight m, schurPoly μ (xSeq r) * schurPoly μ (ySeq r))
      atTop (nhds (∑' μ : DominantWeight m, schurPoly μ x * schurPoly μ y)) :=
    tendsto_tsum_of_dominated_convergence
      (summable_weight_pow_mul_geom m (2 * (m * m)) hρ0 hρ1) hterm_tend hdom
  have heq_seq : (fun r : ℕ ↦
        ∑' μ : DominantWeight m, schurPoly μ (xSeq r) * schurPoly μ (ySeq r)) =
      fun r : ℕ ↦ ∏ i : Fin m, ∏ j : Fin m, (1 - xSeq r i * ySeq r j)⁻¹ :=
    funext fun r ↦ tsum_schurPoly_mul_of_injective (hx_inj r) (hy_inj r) (hxy_seq_lt r)
  rw [heq_seq] at htend_lhs
  have htend_rhs : Tendsto
      (fun r : ℕ ↦ ∏ i : Fin m, ∏ j : Fin m, (1 - xSeq r i * ySeq r j)⁻¹)
      atTop (nhds (∏ i : Fin m, ∏ j : Fin m, (1 - x i * y j)⁻¹)) := by
    refine tendsto_prod_finset Finset.univ fun i _ ↦
      tendsto_prod_finset Finset.univ fun j _ ↦ ?_
    have hne : 1 - x i * y j ≠ 0 := by
      intro h0
      have hn := hxy i j
      rw [(sub_eq_zero.mp h0).symm, norm_one] at hn
      exact lt_irrefl 1 hn
    exact (tendsto_const_nhds.sub
      ((tendsto_pi_nhds.mp hx_tend i).mul (tendsto_pi_nhds.mp hy_tend j))).inv₀ hne
  exact tendsto_nhds_unique htend_lhs htend_rhs

/-- **Headline Identity A (Summability)**: for every `n : ℕ`, all Satake tuples
`α : Fin (n + 1) → ℂ`, `β : Fin n → ℂ`, and `z : ℂ` satisfying `∀ i j, ‖z * α i * β j‖ < 1`,
the `(n + 1) × n` Rankin–Selberg Cauchy–Littlewood series is summable. -/
theorem summable_cauchyLittlewood_rankinSelberg {n : ℕ} (α : Fin (n + 1) → ℂ)
    (β : Fin n → ℂ) (z : ℂ) (hz : ∀ (i : Fin (n + 1)) (j : Fin n), ‖z * α i * β j‖ < 1) :
    Summable (fun μ : DominantWeight n ↦
      z ^ μ.weight * schurPoly μ.padZero α * schurPoly μ β) := by
  let y : Fin (n + 1) → ℂ := Fin.snoc (z • β) 0
  have hxy : ∀ i j : Fin (n + 1), ‖α i * y j‖ < 1 := by
    intro i j
    refine Fin.lastCases (by simp [y]) (fun j' ↦ ?_) j
    simp only [y, Fin.snoc_castSucc, Pi.smul_apply, smul_eq_mul]
    have hmul : α i * (z * β j') = z * α i * β j' := by ring
    rw [hmul]
    exact hz i j'
  have hsq := ((summable_norm_schurPoly_mul α y hxy).of_norm).comp_injective
    (DominantWeight.padZero_injective n)
  have heq : ((fun ν : DominantWeight (n + 1) ↦ schurPoly ν α * schurPoly ν y) ∘
        DominantWeight.padZero) =
      fun μ : DominantWeight n ↦ z ^ μ.weight * schurPoly μ.padZero α * schurPoly μ β := by
    funext μ
    simp only [Function.comp_apply, y, schurPoly_padZero_snoc_zero, schurPoly_smul]
    ring
  rwa [heq] at hsq

/-- **Headline Identity A — Arbitrary-Rank `(n + 1) × n` Cauchy–Littlewood Rankin–Selberg
Identity**: for all `n : ℕ`, all `α : Fin (n + 1) → ℂ`, `β : Fin n → ℂ`, and `z : ℂ` with
`∀ i j, ‖z * α i * β j‖ < 1`,
`∑' μ : DominantWeight n, z ^ μ.weight * s_{padZero μ}(α) * s_μ(β)`
equals `∏ i : Fin (n + 1), ∏ j : Fin n, (1 - z * α i * β j)⁻¹`. -/
theorem tsum_cauchyLittlewood_rankinSelberg {n : ℕ} (α : Fin (n + 1) → ℂ)
    (β : Fin n → ℂ) (z : ℂ) (hz : ∀ (i : Fin (n + 1)) (j : Fin n), ‖z * α i * β j‖ < 1) :
    (∑' μ : DominantWeight n, z ^ μ.weight * schurPoly μ.padZero α * schurPoly μ β) =
      ∏ i : Fin (n + 1), ∏ j : Fin n, (1 - z * α i * β j)⁻¹ := by
  let y : Fin (n + 1) → ℂ := Fin.snoc (z • β) 0
  have hxy : ∀ i j : Fin (n + 1), ‖α i * y j‖ < 1 := by
    intro i j
    refine Fin.lastCases (by simp [y]) (fun j' ↦ ?_) j
    simp only [y, Fin.snoc_castSucc, Pi.smul_apply, smul_eq_mul]
    have hmul : α i * (z * β j') = z * α i * β j' := by ring
    rw [hmul]
    exact hz i j'
  have hsq_eq := tsum_schurPoly_mul α y hxy
  have hsq_sum : Summable (fun ν : DominantWeight (n + 1) ↦ schurPoly ν α * schurPoly ν y) :=
    (summable_norm_schurPoly_mul α y hxy).of_norm
  rw [← Equiv.tsum_eq (mirabolicDecompEquiv n)] at hsq_eq
  rw [← Equiv.summable_iff (mirabolicDecompEquiv n)] at hsq_sum
  change Summable (fun p : DominantWeight n × ℕ ↦
    schurPoly (mirabolicDecompEquiv n p) α * schurPoly (mirabolicDecompEquiv n p) y) at hsq_sum
  let f : DominantWeight n → ℂ := fun μ ↦ z ^ μ.weight * schurPoly μ.padZero α * schurPoly μ β
  let g : ℕ → ℂ := fun c ↦ if c = 0 then 1 else 0
  have hdecomp : (fun p : DominantWeight n × ℕ ↦
        schurPoly (mirabolicDecompEquiv n p) α * schurPoly (mirabolicDecompEquiv n p) y) =
      fun p : DominantWeight n × ℕ ↦ f p.1 * g p.2 := by
    funext ⟨μ, c⟩
    rcases c with _ | c
    · simp only [mirabolicDecompEquiv_apply, DominantWeight.shift_zero, y,
        schurPoly_padZero_snoc_zero, schurPoly_smul, f, g, ↓reduceIte, mul_one]
      ring
    · have hpos : 0 < (μ.padZero.shift (c + 1)) (Fin.last n) := by simp
      rw [mirabolicDecompEquiv_apply, schurPoly_snoc_zero_of_last_pos _ _ hpos]
      simp [g]
  rw [hdecomp] at hsq_eq hsq_sum
  have hg_has : HasSum g 1 := hasSum_ite_eq 0 (1 : ℂ)
  have hprod_tsum : (∑' μ : DominantWeight n, f μ) * (∑' c : ℕ, g c) =
      ∑' p : DominantWeight n × ℕ, f p.1 * g p.2 :=
    (summable_cauchyLittlewood_rankinSelberg α β z hz).tsum_mul_tsum hg_has.summable hsq_sum
  rw [hg_has.tsum_eq, mul_one] at hprod_tsum
  change (∑' μ : DominantWeight n, f μ) = _
  rw [hprod_tsum, hsq_eq]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [Fin.prod_univ_castSucc]
  simp only [y, Fin.snoc_last, mul_zero, sub_zero, inv_one, mul_one, Fin.snoc_castSucc,
    Pi.smul_apply, smul_eq_mul]
  exact Finset.prod_congr rfl fun _ _ ↦ by ring

/-! ### 3. Mirabolic Adjoint Normalization Identity (Kondo–Jacquet–Shalika) -/

/-- **Headline Identity B (Summability)**: for every `n : ℕ`, unit Satake tuple
`α : Fin (n + 1) → ℂˣ`, and `t : ℂ` satisfying `∀ i i', ‖t * (α i : ℂ) * ((α i')⁻¹ : ℂ)‖ < 1`,
the mirabolic adjoint Schur series is summable. -/
theorem summable_mirabolicAdjoint {n : ℕ} (α : Fin (n + 1) → ℂˣ) (t : ℂ)
    (hα : ∀ i i' : Fin (n + 1), ‖t * (α i : ℂ) * ((α i')⁻¹ : ℂ)‖ < 1) :
    Summable (fun μ : DominantWeight n ↦
      t ^ μ.weight * schurPoly μ.padZero (fun i ↦ (α i : ℂ)) *
        schurPoly μ.padZero (fun i ↦ ((α i)⁻¹ : ℂ))) := by
  let x : Fin (n + 1) → ℂ := t • fun i ↦ (α i : ℂ)
  let y : Fin (n + 1) → ℂ := fun i ↦ ((α i)⁻¹ : ℂ)
  have hxy : ∀ i i' : Fin (n + 1), ‖x i * y i'‖ < 1 := fun i i' ↦ by
    simpa [x, y, mul_assoc] using hα i i'
  have hsq := ((summable_norm_schurPoly_mul x y hxy).of_norm).comp_injective
    (DominantWeight.padZero_injective n)
  have heq : ((fun ν : DominantWeight (n + 1) ↦ schurPoly ν x * schurPoly ν y) ∘
        DominantWeight.padZero) =
      fun μ : DominantWeight n ↦
        t ^ μ.weight * schurPoly μ.padZero (fun i ↦ (α i : ℂ)) *
          schurPoly μ.padZero (fun i ↦ ((α i)⁻¹ : ℂ)) := by
    funext μ
    simp only [Function.comp_apply, x, y, schurPoly_smul, DominantWeight.weight_padZero]
  rwa [heq] at hsq

/-- **Headline Identity B — Arbitrary-Rank Mirabolic Adjoint Normalization Identity**:
for every `n : ℕ` (so `m = n + 1 ≥ 1`), every unit Satake tuple `α : Fin (n + 1) → ℂˣ`, and
every `t : ℂ` with `‖t‖ < 1` and `∀ i i', ‖t * (α i : ℂ) * ((α i')⁻¹ : ℂ)‖ < 1`,
`∑' μ : DominantWeight n, t ^ μ.weight * s_{padZero μ}(α) * s_{padZero μ}(α⁻¹)`
equals `(1 - t ^ (n + 1)) * ∏ i, ∏ i', (1 - t * α i * (α i')⁻¹)⁻¹`. -/
theorem tsum_mirabolicAdjoint {n : ℕ} (α : Fin (n + 1) → ℂˣ) (t : ℂ) (ht : ‖t‖ < 1)
    (hα : ∀ i i' : Fin (n + 1), ‖t * (α i : ℂ) * ((α i')⁻¹ : ℂ)‖ < 1) :
    (∑' μ : DominantWeight n,
        t ^ μ.weight * schurPoly μ.padZero (fun i ↦ (α i : ℂ)) *
          schurPoly μ.padZero (fun i ↦ ((α i)⁻¹ : ℂ))) =
      (1 - t ^ (n + 1)) *
        ∏ i : Fin (n + 1), ∏ i' : Fin (n + 1),
          (1 - t * (α i : ℂ) * ((α i')⁻¹ : ℂ))⁻¹ := by
  let aPos : Fin (n + 1) → ℂ := fun i ↦ (α i : ℂ)
  let aInv : Fin (n + 1) → ℂ := fun i ↦ ((α i)⁻¹ : ℂ)
  let x : Fin (n + 1) → ℂ := t • aPos
  have hxy : ∀ i i' : Fin (n + 1), ‖x i * aInv i'‖ < 1 := fun i i' ↦ by
    simpa [x, aPos, aInv, mul_assoc] using hα i i'
  have hsq_eq := tsum_schurPoly_mul x aInv hxy
  have hsq_sum : Summable (fun ν : DominantWeight (n + 1) ↦ schurPoly ν x * schurPoly ν aInv) :=
    (summable_norm_schurPoly_mul x aInv hxy).of_norm
  rw [← Equiv.tsum_eq (mirabolicDecompEquiv n)] at hsq_eq
  rw [← Equiv.summable_iff (mirabolicDecompEquiv n)] at hsq_sum
  change Summable (fun p : DominantWeight n × ℕ ↦
    schurPoly (mirabolicDecompEquiv n p) x * schurPoly (mirabolicDecompEquiv n p) aInv) at hsq_sum
  let f : DominantWeight n → ℂ :=
    fun μ ↦ t ^ μ.weight * schurPoly μ.padZero aPos * schurPoly μ.padZero aInv
  let g : ℕ → ℂ := fun c ↦ (t ^ (n + 1)) ^ c
  have hprod_unit : (∏ i : Fin (n + 1), aPos i) * (∏ i : Fin (n + 1), aInv i) = 1 := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun i _ ↦ by simp [aPos, aInv]
  have hdecomp : (fun p : DominantWeight n × ℕ ↦
        schurPoly (mirabolicDecompEquiv n p) x * schurPoly (mirabolicDecompEquiv n p) aInv) =
      fun p : DominantWeight n × ℕ ↦ f p.1 * g p.2 := by
    funext ⟨μ, c⟩
    rw [mirabolicDecompEquiv_apply, schurPoly_smul, schurPoly_shift, schurPoly_shift,
      DominantWeight.weight_shift, DominantWeight.weight_padZero]
    calc
      t ^ (μ.weight + (n + 1) * c) *
          ((∏ i : Fin (n + 1), aPos i) ^ c * schurPoly μ.padZero aPos) *
          ((∏ i : Fin (n + 1), aInv i) ^ c * schurPoly μ.padZero aInv)
        = (t ^ μ.weight * schurPoly μ.padZero aPos * schurPoly μ.padZero aInv) *
            (t ^ ((n + 1) * c)) *
            (((∏ i : Fin (n + 1), aPos i) * (∏ i : Fin (n + 1), aInv i)) ^ c) := by
            rw [pow_add, mul_pow]
            ring
      _ = f μ * g c := by
          rw [hprod_unit, one_pow, mul_one, pow_mul]
  rw [hdecomp] at hsq_eq hsq_sum
  have htn_norm : ‖t ^ (n + 1)‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg t) ht (Nat.succ_ne_zero n)
  have hg_has : HasSum g (1 - t ^ (n + 1))⁻¹ := hasSum_geometric_of_norm_lt_one htn_norm
  have hprod_tsum : (∑' μ : DominantWeight n, f μ) * (∑' c : ℕ, g c) =
      ∑' p : DominantWeight n × ℕ, f p.1 * g p.2 :=
    (summable_mirabolicAdjoint α t hα).tsum_mul_tsum hg_has.summable hsq_sum
  rw [hg_has.tsum_eq] at hprod_tsum
  have hne_tn : 1 - t ^ (n + 1) ≠ 0 := by
    intro h0
    rw [(sub_eq_zero.mp h0).symm, norm_one] at htn_norm
    exact lt_irrefl 1 htn_norm
  have hprod_eq : (∏ i : Fin (n + 1), ∏ i' : Fin (n + 1), (1 - x i * aInv i')⁻¹) =
      ∏ i : Fin (n + 1), ∏ i' : Fin (n + 1), (1 - t * (α i : ℂ) * ((α i')⁻¹ : ℂ))⁻¹ :=
    Finset.prod_congr rfl fun _ _ ↦ Finset.prod_congr rfl fun _ _ ↦ by
      simp [x, aPos, aInv, mul_assoc]
  rw [← hprod_tsum, hprod_eq] at hsq_eq
  calc
    (∑' μ : DominantWeight n, f μ)
      = ((∑' μ : DominantWeight n, f μ) * (1 - t ^ (n + 1))⁻¹) * (1 - t ^ (n + 1)) := by
          rw [mul_assoc, inv_mul_cancel₀ hne_tn, mul_one]
    _ = (1 - t ^ (n + 1)) * ∏ i : Fin (n + 1), ∏ i' : Fin (n + 1),
          (1 - t * (α i : ℂ) * ((α i')⁻¹ : ℂ))⁻¹ := by
          rw [hsq_eq, mul_comm]

/-- Nonzero-parameter formulation of the mirabolic adjoint normalization identity on
`Fin (n + 1) → ℂ`. -/
theorem tsum_mirabolicAdjoint_of_ne_zero {n : ℕ} (α : Fin (n + 1) → ℂ)
    (hα0 : ∀ i : Fin (n + 1), α i ≠ 0) (t : ℂ) (ht : ‖t‖ < 1)
    (hα : ∀ i i' : Fin (n + 1), ‖t * α i * (α i')⁻¹‖ < 1) :
    (∑' μ : DominantWeight n,
        t ^ μ.weight * schurPoly μ.padZero α * schurPoly μ.padZero (fun i ↦ (α i)⁻¹)) =
      (1 - t ^ (n + 1)) *
        ∏ i : Fin (n + 1), ∏ i' : Fin (n + 1), (1 - t * α i * (α i')⁻¹)⁻¹ :=
  tsum_mirabolicAdjoint (fun i ↦ Units.mk0 (α i) (hα0 i)) t ht hα

/-! ### 4. Concrete Low-Rank Evaluations (`n = 1, 2`) and Polydisc Sharpness Counterexample -/

/-- Concrete `2 × 2` Cauchy determinant witness at `x = (1/2, 1/3)` and `y = (1/2, 1/4)`. -/
theorem det_cauchyMat_witness_fin_two :
    (cauchyMat (Fin.cons (1 / 2 : ℂ) (fun _ : Fin 1 ↦ (1 / 3 : ℂ)))
        (Fin.cons (1 / 2 : ℂ) (fun _ : Fin 1 ↦ (1 / 4 : ℂ)))).det = (32 / 385 : ℂ) := by
  let x : Fin 2 → ℂ := Fin.cons (1 / 2 : ℂ) (fun _ : Fin 1 ↦ (1 / 3 : ℂ))
  let y : Fin 2 → ℂ := Fin.cons (1 / 2 : ℂ) (fun _ : Fin 1 ↦ (1 / 4 : ℂ))
  have hxy : ∀ i j : Fin 2, 1 - x i * y j ≠ 0 := by
    intro i j
    fin_cases i
    · fin_cases j
      · change 1 - (1 / 2 : ℂ) * (1 / 2 : ℂ) ≠ 0
        norm_num
      · change 1 - (1 / 2 : ℂ) * (1 / 4 : ℂ) ≠ 0
        norm_num
    · fin_cases j
      · change 1 - (1 / 3 : ℂ) * (1 / 2 : ℂ) ≠ 0
        norm_num
      · change 1 - (1 / 3 : ℂ) * (1 / 4 : ℂ) ≠ 0
        norm_num
  rw [det_cauchyMat x y hxy, vandermondeDet_fin_two, vandermondeDet_fin_two,
    Fin.prod_univ_two, Fin.prod_univ_two, Fin.prod_univ_two]
  change ((1 / 3 : ℂ) - 1 / 2) * ((1 / 4 : ℂ) - 1 / 2) *
      (((1 - (1 / 2 : ℂ) * (1 / 2 : ℂ))⁻¹ * (1 - (1 / 2 : ℂ) * (1 / 4 : ℂ))⁻¹) *
        ((1 - (1 / 3 : ℂ) * (1 / 2 : ℂ))⁻¹ * (1 - (1 / 3 : ℂ) * (1 / 4 : ℂ))⁻¹)) = (32 / 385 : ℂ)
  norm_num

/-- Concrete `n = 1` (`m = 2`) witness for Headline Identity A at `α = (1/2, 1/3)`,
`β = (1/2)`, `z = 1`, evaluating the infinite Schur sum to `8 / 5`. -/
theorem tsum_cauchyLittlewood_witness_fin_one :
    (∑' μ : DominantWeight 1,
        schurPoly μ.padZero (Fin.cons (1 / 2 : ℂ) (fun _ ↦ (1 / 3 : ℂ))) *
          schurPoly μ (fun _ : Fin 1 ↦ (1 / 2 : ℂ))) = (8 / 5 : ℂ) := by
  let α : Fin 2 → ℂ := Fin.cons (1 / 2 : ℂ) (fun _ ↦ (1 / 3 : ℂ))
  let β : Fin 1 → ℂ := fun _ ↦ (1 / 2 : ℂ)
  have hz : ∀ (i : Fin 2) (j : Fin 1), ‖(1 : ℂ) * α i * β j‖ < 1 := by
    intro i j
    rw [Fin.eq_zero j]
    fin_cases i
    · change ‖(1 : ℂ) * (1 / 2 : ℂ) * (1 / 2 : ℂ)‖ < 1
      norm_num
    · change ‖(1 : ℂ) * (1 / 3 : ℂ) * (1 / 2 : ℂ)‖ < 1
      norm_num
  have hid := tsum_cauchyLittlewood_rankinSelberg α β 1 hz
  simp only [one_pow, one_mul] at hid
  rw [hid, Fin.prod_univ_two, Fin.prod_univ_one, Fin.prod_univ_one]
  change (1 - (1 / 2 : ℂ) * (1 / 2 : ℂ))⁻¹ * (1 - (1 / 3 : ℂ) * (1 / 2 : ℂ))⁻¹ = (8 / 5 : ℂ)
  norm_num

/-- Concrete `n = 2` (`m = 3`) witness for Headline Identity A at `α = (1/2, 1/2, 1/2)`,
`β = (1/2, 1/2)`, `z = 1`, evaluating the infinite rank-`2` Schur sum to `(4 / 3) ^ 6`. -/
theorem tsum_cauchyLittlewood_witness_fin_two :
    (∑' μ : DominantWeight 2,
        schurPoly μ.padZero (fun _ : Fin 3 ↦ (1 / 2 : ℂ)) *
          schurPoly μ (fun _ : Fin 2 ↦ (1 / 2 : ℂ))) = (4096 / 729 : ℂ) := by
  have hz : ∀ (_i : Fin 3) (_j : Fin 2), ‖(1 : ℂ) * (1 / 2 : ℂ) * (1 / 2 : ℂ)‖ < 1 :=
    fun _ _ ↦ by norm_num
  have hid :=
    tsum_cauchyLittlewood_rankinSelberg (fun _ : Fin 3 ↦ (1 / 2 : ℂ))
      (fun _ : Fin 2 ↦ (1 / 2 : ℂ)) 1 hz
  simp only [one_pow, one_mul] at hid
  rw [hid, Fin.prod_univ_three, Fin.prod_univ_two]
  norm_num

/-- Concrete `n = 2` (`m = 3`) witness for Headline Identity B (mirabolic adjoint normalization)
at colliding Satake parameters `α = (1, 1, 1)` and `t = 1 / 2`, evaluating to `448`. -/
theorem tsum_mirabolicAdjoint_witness_fin_two :
    (∑' μ : DominantWeight 2,
        (1 / 2 : ℂ) ^ μ.weight *
          schurPoly μ.padZero (fun _ : Fin 3 ↦ (1 : ℂ)) *
          schurPoly μ.padZero (fun _ : Fin 3 ↦ (1 : ℂ))) = (448 : ℂ) := by
  have ht : ‖(1 / 2 : ℂ)‖ < 1 := by norm_num
  have hα : ∀ _i _i' : Fin 3, ‖(1 / 2 : ℂ) * (1 : ℂ) * (1 : ℂ)⁻¹‖ < 1 :=
    fun _ _ ↦ by norm_num
  have hid :=
    tsum_mirabolicAdjoint_of_ne_zero (fun _ : Fin 3 ↦ (1 : ℂ)) (fun _ ↦ one_ne_zero)
      (1 / 2 : ℂ) ht hα
  simp only [inv_one] at hid
  rw [hid, Fin.prod_univ_three]
  norm_num

/-- **Polydisc Sharpness Counterexample**: on the unit polydisc boundary `n = 1`,
`α = (1, 1)`, `β = (1)`, `z = 1` (where `‖z * α i * β j‖ = 1` for every `(i, j)`), the
`(n + 1) × n` Cauchy–Littlewood series `∑_μ z^{|μ|} s_{padZero μ}(α) s_μ(β)` diverges in `ℂ`. -/
theorem not_summable_cauchyLittlewood_at_unit :
    ¬ Summable (fun μ : DominantWeight 1 ↦
        (1 : ℂ) ^ μ.weight *
          schurPoly μ.padZero (fun _ : Fin 2 ↦ (1 : ℂ)) *
          schurPoly μ (fun _ : Fin 1 ↦ (1 : ℂ))) := by
  intro hsum
  have hnat : Summable (fun k : ℕ ↦ (k + 1 : ℂ)) := by
    have hcomp := (Equiv.summable_iff finOneDomEquiv).mpr hsum
    have heq : ((fun μ : DominantWeight 1 ↦
          (1 : ℂ) ^ μ.weight *
            schurPoly μ.padZero (fun _ : Fin 2 ↦ (1 : ℂ)) *
            schurPoly μ (fun _ : Fin 1 ↦ (1 : ℂ))) ∘ finOneDomEquiv) =
        fun k : ℕ ↦ (k + 1 : ℂ) := by
      funext k
      simp [finOneDomEquiv_apply, schurPoly_padZero_ones_fin_two, schurPoly_fin_one]
    rwa [heq] at hcomp
  have htend0 : Tendsto (fun k : ℕ ↦ ‖(k + 1 : ℂ)‖) atTop (nhds 0) := by
    simpa using hnat.tendsto_atTop_zero.norm
  have hge1 : ∀ k : ℕ, (1 : ℝ) ≤ ‖(k + 1 : ℂ)‖ := by
    intro k
    have hcast : (k + 1 : ℂ) = (((k + 1 : ℕ) : ℝ) : ℂ) := by
      push_cast
      rfl
    rw [hcast, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    exact_mod_cast Nat.succ_pos k
  have hle0 : (1 : ℝ) ≤ 0 := ge_of_tendsto htend0 (Filter.Eventually.of_forall hge1)
  linarith

end UnitaryShimura.MacdonaldBesselIntegral.CauchySchur
