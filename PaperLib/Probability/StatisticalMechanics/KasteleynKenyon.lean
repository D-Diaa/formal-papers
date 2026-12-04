module

public import Mathlib.Analysis.Complex.Norm
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

import Mathlib.Analysis.Complex.Basic
import TauCeti.LinearAlgebra.Matrix.Determinant.ComplementaryMinor

/-!
# Bipartite Dimer Models, Kasteleyn Matrices, and Kenyon's Local Statistics

This module formalizes finite weighted bipartite dimer models, Kasteleyn matrices with a uniform
unimodular global phase, the triangle-inequality criterion characterizing Kasteleyn matrices from
their determinant, and Kenyon's local statistics formula expressing multi-edge probabilities as
determinants of a kernel built from `K` and `K⁻¹`.

## Main declarations

- `PaperLib.Dimer.dimerMatchingWeight`, `PaperLib.Dimer.dimerPartitionFn`,
  `PaperLib.Dimer.dimerEventWeight`, `PaperLib.Dimer.dimerProb`: matching
  weights, partition function, edge-event weights, and dimer probabilities for finite weighted
  bipartite dimer models on `ι × ι`, with `_def`, `@[simp, grind =]`, nonnegativity, and
  probability-bound APIs.
- `PaperLib.Dimer.IsKasteleynMatrix`: Kasteleyn matrix predicate with global unimodular
  phase `c : ℂ`, together with `PaperLib.Dimer.isKasteleynMatrix_def`,
  `PaperLib.Dimer.isKasteleynMatrix_iff`,
  `PaperLib.Dimer.IsKasteleynMatrix.det_eq_mul_partitionFn`, and
  `PaperLib.Dimer.IsKasteleynMatrix.isUnit_det`.
- `PaperLib.Dimer.isKasteleynMatrix_of_det_eq_mul_partitionFn`: triangle-inequality
  criterion showing that `‖c‖ = 1`, entrywise `‖K i j‖ = w i j`, and
  `K.det = c * dimerPartitionFn w` force `K` to be a Kasteleyn matrix for `w` with phase `c`.
- `PaperLib.Dimer.kenyonKernel`,
  `PaperLib.Dimer.det_kenyonKernel_eq_prod_mul_det_submatrix`,
  `PaperLib.Dimer.kenyon_local_statistics`: Kenyon's local statistics theorem equating
  the probability of an injective edge family `e : Fin m → ι × ι` to `(kenyonKernel K e).det`,
  proved via Jacobi's complementary-minor identity
  (`Matrix.det_submatrix_comp_inr_eq_sign_mul_det_mul_det_submatrix_comp_inl_nonsing_inv`).
- `PaperLib.Dimer.aztecOneKasteleynMatrix`,
  `PaperLib.Dimer.isKasteleynMatrix_aztecOneKasteleynMatrix`,
  `PaperLib.Dimer.aztecOne_single_edge_prob`,
  `PaperLib.Dimer.aztecOne_matching_prob`,
  `PaperLib.Dimer.aztecOne_incompatible_edges_prob`: concrete `Fin 2` witness for the
  unweighted size-1 Aztec diamond Kasteleyn matrix `[[I, 1], [1, I]]`.
-/

public section

noncomputable section

namespace PaperLib.Dimer

/-! ### Weighted Bipartite Dimer Models -/

section MatchingWeight

variable {ι : Type*} [Fintype ι]

/-- The matching weight `∏ i, w i (σ i)` of a perfect matching `σ : Equiv.Perm ι` in a finite
weighted bipartite dimer model with edge-weight function `w : ι → ι → ℝ`. -/
def dimerMatchingWeight (w : ι → ι → ℝ) (σ : Equiv.Perm ι) : ℝ :=
  ∏ i : ι, w i (σ i)

theorem dimerMatchingWeight_def (w : ι → ι → ℝ) (σ : Equiv.Perm ι) :
    dimerMatchingWeight w σ = ∏ i : ι, w i (σ i) := by rfl

@[simp, grind =]
theorem dimerMatchingWeight_one (w : ι → ι → ℝ) :
    dimerMatchingWeight w 1 = ∏ i : ι, w i i := by rfl

@[simp, grind =]
theorem dimerMatchingWeight_const_one (σ : Equiv.Perm ι) :
    dimerMatchingWeight (fun _ _ ↦ (1 : ℝ)) σ = 1 := by simp [dimerMatchingWeight_def]

/-- Nonnegativity of `dimerMatchingWeight` under nonnegative edge weights. -/
theorem dimerMatchingWeight_nonneg {w : ι → ι → ℝ} (hw : ∀ i j, 0 ≤ w i j) (σ : Equiv.Perm ι) :
    0 ≤ dimerMatchingWeight w σ := Finset.prod_nonneg fun i _ ↦ hw i (σ i)

end MatchingWeight

section SplitHelpers

private def permRestrictInrFun {α β : Type*} (ρ : Equiv.Perm (α ⊕ β))
    (hρ : ∀ a, ρ (Sum.inl a) = Sum.inl a) (b : β) : β :=
  match h : ρ (Sum.inr b) with
  | Sum.inr b' => b'
  | Sum.inl a => nomatch ρ.injective (h.trans (hρ a).symm)

private theorem inr_permRestrictInrFun {α β : Type*} (ρ : Equiv.Perm (α ⊕ β))
    (hρ : ∀ a, ρ (Sum.inl a) = Sum.inl a) (b : β) :
    Sum.inr (permRestrictInrFun ρ hρ b) = ρ (Sum.inr b) := by
  unfold permRestrictInrFun; split
  · rename_i b' h; exact h.symm
  · rename_i a h; exact nomatch ρ.injective (h.trans (hρ a).symm)

private def permRestrictInr {α β : Type*} (ρ : Equiv.Perm (α ⊕ β))
    (hρ : ∀ a, ρ (Sum.inl a) = Sum.inl a) : Equiv.Perm β where
  toFun := permRestrictInrFun ρ hρ
  invFun := permRestrictInrFun ρ.symm fun a ↦ ρ.symm_apply_eq.mpr (hρ a).symm
  left_inv b := Sum.inr.inj <| by
    rw [inr_permRestrictInrFun, inr_permRestrictInrFun, Equiv.symm_apply_apply]
  right_inv b := Sum.inr.inj <| by
    rw [inr_permRestrictInrFun, inr_permRestrictInrFun, Equiv.apply_symm_apply]

private def splitEquivOfInjective {ι : Type*} [DecidableEq ι] {m : ℕ}
    (f : Fin m → ι) (hf : Function.Injective f) :
    Fin m ⊕ {i : ι // i ∉ Finset.univ.image f} ≃ ι :=
  let S : Finset ι := Finset.univ.image f
  let eS : Fin m ≃ {i : ι // i ∈ S} :=
    Equiv.ofBijective (fun r ↦ ⟨f r, Finset.mem_image_of_mem f (Finset.mem_univ r)⟩)
      ⟨fun _ _ h ↦ hf (Subtype.ext_iff.mp h), fun ⟨_, hi⟩ ↦ by
        rcases Finset.mem_image.mp hi with ⟨r, _, rfl⟩; exact ⟨r, rfl⟩⟩
  (Equiv.sumCongr eS (Equiv.refl _)).trans (Equiv.Set.sumCompl (S : Set ι))

end SplitHelpers

section PartitionAndProb

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The dimer partition function `∑ σ : Equiv.Perm ι, dimerMatchingWeight w σ` of a finite
weighted bipartite dimer model with edge weights `w : ι → ι → ℝ`. -/
def dimerPartitionFn (w : ι → ι → ℝ) : ℝ :=
  ∑ σ : Equiv.Perm ι, dimerMatchingWeight w σ

theorem dimerPartitionFn_def (w : ι → ι → ℝ) :
    dimerPartitionFn w = ∑ σ : Equiv.Perm ι, dimerMatchingWeight w σ := by rfl

@[simp, grind =]
theorem dimerPartitionFn_const_one :
    dimerPartitionFn (fun _ _ : ι ↦ (1 : ℝ)) = (Nat.factorial (Fintype.card ι) : ℝ) := by
  simp [dimerPartitionFn_def, Fintype.card_perm]

/-- Nonnegativity of `dimerPartitionFn` under nonnegative edge weights. -/
theorem dimerPartitionFn_nonneg {w : ι → ι → ℝ} (hw : ∀ i j, 0 ≤ w i j) :
    0 ≤ dimerPartitionFn w :=
  Finset.sum_nonneg fun σ _ ↦ dimerMatchingWeight_nonneg hw σ

/-- Total weight of all perfect matchings `σ : Equiv.Perm ι` containing every edge `(b, u) ∈ E`. -/
def dimerEventWeight (w : ι → ι → ℝ) (E : Finset (ι × ι)) : ℝ :=
  ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm ι ↦ ∀ e ∈ E, σ e.1 = e.2), dimerMatchingWeight w σ

theorem dimerEventWeight_def (w : ι → ι → ℝ) (E : Finset (ι × ι)) :
    dimerEventWeight w E =
      ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm ι ↦ ∀ e ∈ E, σ e.1 = e.2),
        dimerMatchingWeight w σ := by rfl

@[simp, grind =]
theorem dimerEventWeight_empty (w : ι → ι → ℝ) : dimerEventWeight w ∅ = dimerPartitionFn w := by
  simp [dimerEventWeight_def, dimerPartitionFn_def]

/-- Nonnegativity of `dimerEventWeight` under nonnegative edge weights. -/
theorem dimerEventWeight_nonneg {w : ι → ι → ℝ} (hw : ∀ i j, 0 ≤ w i j) (E : Finset (ι × ι)) :
    0 ≤ dimerEventWeight w E :=
  Finset.sum_nonneg fun σ _ ↦ dimerMatchingWeight_nonneg hw σ

/-- Under nonnegative edge weights, `dimerEventWeight w E ≤ dimerPartitionFn w`. -/
theorem dimerEventWeight_le_partitionFn {w : ι → ι → ℝ} (hw : ∀ i j, 0 ≤ w i j)
    (E : Finset (ι × ι)) : dimerEventWeight w E ≤ dimerPartitionFn w :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun σ _ _ ↦
    dimerMatchingWeight_nonneg hw σ

/-- Two distinct edges in `E` sharing a left endpoint `b` force `dimerEventWeight w E = 0`. -/
theorem dimerEventWeight_eq_zero_of_same_fst {w : ι → ι → ℝ} {E : Finset (ι × ι)}
    {b u₁ u₂ : ι} (h1 : (b, u₁) ∈ E) (h2 : (b, u₂) ∈ E) (hne : u₁ ≠ u₂) :
    dimerEventWeight w E = 0 := by
  rw [dimerEventWeight_def]
  refine Finset.sum_eq_zero fun σ hσ ↦ ?_
  exact absurd (((Finset.mem_filter.mp hσ).2 (b, u₁) h1).symm.trans
    ((Finset.mem_filter.mp hσ).2 (b, u₂) h2)) hne

/-- Two distinct edges in `E` sharing a right endpoint `u` force `dimerEventWeight w E = 0`. -/
theorem dimerEventWeight_eq_zero_of_same_snd {w : ι → ι → ℝ} {E : Finset (ι × ι)}
    {b₁ b₂ u : ι} (h1 : (b₁, u) ∈ E) (h2 : (b₂, u) ∈ E) (hne : b₁ ≠ b₂) :
    dimerEventWeight w E = 0 := by
  rw [dimerEventWeight_def]
  refine Finset.sum_eq_zero fun σ hσ ↦ ?_
  exact absurd (σ.injective (((Finset.mem_filter.mp hσ).2 (b₁, u) h1).trans
    ((Finset.mem_filter.mp hσ).2 (b₂, u) h2).symm)) hne

/-- The dimer probability `dimerEventWeight w E / dimerPartitionFn w` that a random perfect
matching contains all edges in `E` (meaningful when `0 < dimerPartitionFn w`). -/
def dimerProb (w : ι → ι → ℝ) (E : Finset (ι × ι)) : ℝ :=
  dimerEventWeight w E / dimerPartitionFn w

theorem dimerProb_def (w : ι → ι → ℝ) (E : Finset (ι × ι)) :
    dimerProb w E = dimerEventWeight w E / dimerPartitionFn w := by rfl

/-- When `0 < dimerPartitionFn w`, the empty edge set occurs with probability `1`. -/
theorem dimerProb_empty {w : ι → ι → ℝ} (hZ : 0 < dimerPartitionFn w) : dimerProb w ∅ = 1 := by
  rw [dimerProb_def, dimerEventWeight_empty, div_self hZ.ne']

/-- Nonnegativity of `dimerProb` under nonnegative edge weights. -/
theorem dimerProb_nonneg {w : ι → ι → ℝ} (hw : ∀ i j, 0 ≤ w i j) (E : Finset (ι × ι)) :
    0 ≤ dimerProb w E :=
  div_nonneg (dimerEventWeight_nonneg hw E) (dimerPartitionFn_nonneg hw)

/-- Under nonnegative edge weights and `0 < dimerPartitionFn w`, `dimerProb w E ≤ 1`. -/
theorem dimerProb_le_one {w : ι → ι → ℝ} (hw : ∀ i j, 0 ≤ w i j) (hZ : 0 < dimerPartitionFn w)
    (E : Finset (ι × ι)) : dimerProb w E ≤ 1 := by
  rw [dimerProb_def, div_le_one hZ]; exact dimerEventWeight_le_partitionFn hw E

/-! ### Kasteleyn Matrices and the Triangle-Inequality Criterion -/

/-- A complex matrix `K : Matrix ι ι ℂ` is a Kasteleyn matrix for `w : ι → ι → ℝ` with global
unimodular phase `c : ℂ` if `‖c‖ = 1`, `‖K i j‖ = w i j` for all `i, j`, and every permutation
`σ : Equiv.Perm ι` satisfies
`((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i, K i (σ i) = c * dimerMatchingWeight w σ`. -/
def IsKasteleynMatrix (w : ι → ι → ℝ) (K : Matrix ι ι ℂ) (c : ℂ) : Prop :=
  ‖c‖ = 1 ∧ (∀ i j, ‖K i j‖ = w i j) ∧
    ∀ σ : Equiv.Perm ι,
      ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i : ι, K i (σ i) = c * (dimerMatchingWeight w σ : ℂ)

theorem isKasteleynMatrix_def (w : ι → ι → ℝ) (K : Matrix ι ι ℂ) (c : ℂ) :
    IsKasteleynMatrix w K c =
      (‖c‖ = 1 ∧ (∀ i j, ‖K i j‖ = w i j) ∧
        ∀ σ : Equiv.Perm ι,
          ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i : ι, K i (σ i) =
            c * (dimerMatchingWeight w σ : ℂ)) := by rfl

@[grind =]
theorem isKasteleynMatrix_iff (w : ι → ι → ℝ) (K : Matrix ι ι ℂ) (c : ℂ) :
    IsKasteleynMatrix w K c ↔
      ‖c‖ = 1 ∧ (∀ i j, ‖K i j‖ = w i j) ∧
        ∀ σ : Equiv.Perm ι,
          ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i : ι, K i (σ i) =
            c * (dimerMatchingWeight w σ : ℂ) := Iff.rfl

private theorem det_eq_sum_perm_apply (K : Matrix ι ι ℂ) :
    K.det = ∑ σ : Equiv.Perm ι, ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i : ι, K i (σ i) := by
  rw [← Matrix.det_transpose, Matrix.det_apply']; rfl

private theorem norm_intCast_sign (σ : Equiv.Perm ι) : ‖((Equiv.Perm.sign σ : ℤ) : ℂ)‖ = 1 := by
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]

private theorem mul_sign_self_eq_one (σ : Equiv.Perm ι) :
    ((Equiv.Perm.sign σ : ℤ) : ℂ) * ((Equiv.Perm.sign σ : ℤ) : ℂ) = 1 := by
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]

/-- A Kasteleyn matrix automatically witnesses nonnegativity of the edge-weight function `w`. -/
theorem IsKasteleynMatrix.weight_nonneg {w : ι → ι → ℝ} {K : Matrix ι ι ℂ} {c : ℂ}
    (hK : IsKasteleynMatrix w K c) (i j : ι) : 0 ≤ w i j :=
  hK.2.1 i j ▸ norm_nonneg (K i j)

/-- The determinant of a Kasteleyn matrix equals its global phase times the partition function. -/
theorem IsKasteleynMatrix.det_eq_mul_partitionFn {w : ι → ι → ℝ} {K : Matrix ι ι ℂ} {c : ℂ}
    (hK : IsKasteleynMatrix w K c) : K.det = c * (dimerPartitionFn w : ℂ) := by
  rw [det_eq_sum_perm_apply]
  simp_rw [hK.2.2, ← Finset.mul_sum, dimerPartitionFn_def, Complex.ofReal_sum]

/-- When `0 < dimerPartitionFn w`, every Kasteleyn matrix has invertible determinant. -/
theorem IsKasteleynMatrix.isUnit_det {w : ι → ι → ℝ} {K : Matrix ι ι ℂ} {c : ℂ}
    (hK : IsKasteleynMatrix w K c) (hZ : 0 < dimerPartitionFn w) : IsUnit K.det := by
  rw [hK.det_eq_mul_partitionFn]
  have hc0 : c ≠ 0 := fun h0 ↦ by have h1 := hK.1; simp [h0] at h1
  exact IsUnit.mk0 _ (mul_ne_zero hc0 (Complex.ofReal_ne_zero.mpr hZ.ne'))

/-- Triangle-inequality criterion for a uniform Kasteleyn phase: if `‖K i j‖ = w i j` entrywise,
`‖c‖ = 1`, and `K.det = c * dimerPartitionFn w`, then `K` is a Kasteleyn matrix for `w` with
global phase `c`. -/
theorem isKasteleynMatrix_of_det_eq_mul_partitionFn {w : ι → ι → ℝ} {K : Matrix ι ι ℂ} {c : ℂ}
    (hnorm : ∀ i j, ‖K i j‖ = w i j) (hc : ‖c‖ = 1)
    (hdet : K.det = c * (dimerPartitionFn w : ℂ)) : IsKasteleynMatrix w K c := by
  refine ⟨hc, hnorm, fun σ ↦ ?_⟩
  have hc0 : c ≠ 0 := fun h0 ↦ by simp [h0] at hc
  let z : Equiv.Perm ι → ℂ := fun τ ↦ c⁻¹ * (((Equiv.Perm.sign τ : ℤ) : ℂ) * ∏ i : ι, K i (τ i))
  have hznorm : ∀ τ : Equiv.Perm ι, ‖z τ‖ = dimerMatchingWeight w τ := fun τ ↦ by
    simp only [z, norm_mul, norm_inv, hc, inv_one, one_mul, norm_intCast_sign, norm_prod, hnorm,
      dimerMatchingWeight_def]
  have hnonneg : ∀ τ ∈ (Finset.univ : Finset (Equiv.Perm ι)),
      0 ≤ dimerMatchingWeight w τ - (z τ).re := fun τ _ ↦
    sub_nonneg.mpr (hznorm τ ▸ Complex.re_le_norm (z τ))
  have hsum_z : ∑ τ : Equiv.Perm ι, z τ = (dimerPartitionFn w : ℂ) := by
    simp only [z, ← Finset.mul_sum, ← det_eq_sum_perm_apply, hdet, inv_mul_cancel_left₀ hc0]
  have hsum_zero : ∑ τ : Equiv.Perm ι, (dimerMatchingWeight w τ - (z τ).re) = 0 := by
    rw [Finset.sum_sub_distrib, ← dimerPartitionFn_def, ← Complex.re_sum, hsum_z,
      Complex.ofReal_re, sub_self]
  have hre : (z σ).re = dimerMatchingWeight w σ := by
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hsum_zero σ (Finset.mem_univ σ)
    linarith
  have him : (z σ).im = 0 := by
    have hsq : (z σ).re ^ 2 + (z σ).im ^ 2 = ‖z σ‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; ring
    rw [hznorm σ, hre] at hsq; nlinarith
  have hz_eq : z σ = (dimerMatchingWeight w σ : ℂ) := Complex.ext (by simp [hre]) (by simp [him])
  calc
    ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i : ι, K i (σ i)
      = c * z σ := by simp only [z, mul_inv_cancel_left₀ hc0]
    _ = c * (dimerMatchingWeight w σ : ℂ) := by rw [hz_eq]

/-! ### Kenyon's Local Statistics Formula -/

/-- Kenyon's local statistics kernel matrix `L r s = K (e r).1 (e r).2 * K⁻¹ (e s).2 (e r).1`
for a finite edge family `e : Fin m → ι × ι` and complex matrix `K : Matrix ι ι ℂ`. -/
def kenyonKernel {m : ℕ} (K : Matrix ι ι ℂ) (e : Fin m → ι × ι) : Matrix (Fin m) (Fin m) ℂ :=
  Matrix.of fun r s ↦ K (e r).1 (e r).2 * K⁻¹ (e s).2 (e r).1

theorem kenyonKernel_def {m : ℕ} (K : Matrix ι ι ℂ) (e : Fin m → ι × ι) :
    kenyonKernel K e = Matrix.of fun r s ↦ K (e r).1 (e r).2 * K⁻¹ (e s).2 (e r).1 := by rfl

@[simp, grind =]
theorem kenyonKernel_apply {m : ℕ} (K : Matrix ι ι ℂ) (e : Fin m → ι × ι) (r s : Fin m) :
    kenyonKernel K e r s = K (e r).1 (e r).2 * K⁻¹ (e s).2 (e r).1 := by rfl

/-- Determinant factorization of `kenyonKernel K e` into the product of the selected Kasteleyn
edge entries times the corresponding minor of `K⁻¹`. -/
theorem det_kenyonKernel_eq_prod_mul_det_submatrix {m : ℕ} (K : Matrix ι ι ℂ) (e : Fin m → ι × ι) :
    (kenyonKernel K e).det = (∏ r : Fin m, K (e r).1 (e r).2) *
      (K⁻¹.submatrix (fun s ↦ (e s).2) (fun r ↦ (e r).1)).det := by
  have hfac : kenyonKernel K e = Matrix.diagonal (fun r : Fin m ↦ K (e r).1 (e r).2) *
      (K⁻¹.submatrix (fun s ↦ (e s).2) (fun r ↦ (e r).1)).transpose := by
    ext r s; simp [Matrix.diagonal_mul]
  rw [hfac, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_transpose]

private theorem kenyon_local_statistics_of_injective {w : ι → ι → ℝ} {K : Matrix ι ι ℂ} {c : ℂ}
    {m : ℕ} (hZ : 0 < dimerPartitionFn w) (hK : IsKasteleynMatrix w K c)
    {e : Fin m → ι × ι} (hb : Function.Injective fun r ↦ (e r).1)
    (hu : Function.Injective fun r ↦ (e r).2) :
    (dimerProb w (Finset.univ.image e) : ℂ) = (kenyonKernel K e).det := by
  set b : Fin m → ι := fun r ↦ (e r).1
  set u : Fin m → ι := fun r ↦ (e r).2
  let P := {i : ι // i ∉ Finset.univ.image b}
  let Q := {j : ι // j ∉ Finset.univ.image u}
  let eqvB : Fin m ⊕ P ≃ ι := splitEquivOfInjective b hb
  let eqvQ : Fin m ⊕ Q ≃ ι := splitEquivOfInjective u hu
  have hcardPQ : Fintype.card P = Fintype.card Q := by
    have h1 : Fintype.card (Fin m) + Fintype.card P = Fintype.card ι :=
      by rw [← Fintype.card_sum, Fintype.card_congr eqvB]
    have h2 : Fintype.card (Fin m) + Fintype.card Q = Fintype.card ι :=
      by rw [← Fintype.card_sum, Fintype.card_congr eqvQ]
    omega
  let σ₀ : Equiv.Perm ι := eqvB.symm.trans
    ((Equiv.sumCongr (Equiv.refl (Fin m)) (Fintype.equivOfCardEq hcardPQ)).trans eqvQ)
  have hσ₀_inl : ∀ r : Fin m, σ₀ (eqvB (Sum.inl r)) = u r := fun r ↦ by
    change eqvQ (Equiv.sumCongr (Equiv.refl (Fin m)) (Fintype.equivOfCardEq hcardPQ)
      (eqvB.symm (eqvB (Sum.inl r)))) = u r
    simp only [Equiv.symm_apply_apply, Equiv.sumCongr_apply, Sum.map_inl, Equiv.refl_apply]; rfl
  have hjac : (K.submatrix (⇑eqvB ∘ Sum.inr) (⇑σ₀ ∘ ⇑eqvB ∘ Sum.inr)).det =
      ((Equiv.Perm.sign σ₀ : ℤ) : ℂ) * K.det * (K⁻¹.submatrix u b).det := by
    have h := Matrix.det_submatrix_comp_inr_eq_sign_mul_det_mul_det_submatrix_comp_inl_nonsing_inv
      K (hK.isUnit_det hZ) eqvB σ₀ 1
    have hsub : K⁻¹.submatrix (⇑σ₀ ∘ ⇑eqvB ∘ Sum.inl) (⇑(1 : Equiv.Perm ι) ∘ ⇑eqvB ∘ Sum.inl) =
        K⁻¹.submatrix u b := by
      ext r s; change K⁻¹ (σ₀ (eqvB (Sum.inl r))) (eqvB (Sum.inl s)) = K⁻¹ (u r) (b s)
      rw [hσ₀_inl r]; rfl
    rw [hsub, map_one, Units.val_one, Int.cast_one, mul_one] at h; exact h
  let extend : Equiv.Perm P → Equiv.Perm ι := fun π ↦
    σ₀ * eqvB.permCongr (Equiv.sumCongr (1 : Equiv.Perm (Fin m)) π)
  have hextend_inl : ∀ (π : Equiv.Perm P) (r : Fin m), extend π (b r) = u r := fun π r ↦ by
    change σ₀ (eqvB (Equiv.sumCongr (1 : Equiv.Perm (Fin m)) π (eqvB.symm (b r)))) = u r
    rw [show eqvB.symm (b r) = Sum.inl r from eqvB.symm_apply_eq.mpr rfl]
    simpa using hσ₀_inl r
  have hminor_expand :
      ((Equiv.Perm.sign σ₀ : ℤ) : ℂ) * (∏ r : Fin m, K (b r) (u r)) *
          (K.submatrix (⇑eqvB ∘ Sum.inr) (⇑σ₀ ∘ ⇑eqvB ∘ Sum.inr)).det =
        c * ∑ π : Equiv.Perm P, (dimerMatchingWeight w (extend π) : ℂ) := by
    rw [det_eq_sum_perm_apply, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun π _ ↦ ?_
    have hprod : ∏ i : ι, K i (extend π i) = (∏ r : Fin m, K (b r) (u r)) *
        ∏ p : P, K (eqvB (Sum.inr p)) (σ₀ (eqvB (Sum.inr (π p)))) := by
      rw [← Equiv.prod_comp eqvB, Fintype.prod_sum_type]; congr 1
      · exact Finset.prod_congr rfl fun r _ ↦ by
          rw [show eqvB (Sum.inl r) = b r from rfl, hextend_inl]
      · exact Finset.prod_congr rfl fun p _ ↦ by
          simp [extend, Equiv.Perm.mul_apply, Equiv.permCongr_apply]
    have hterm :
        ((Equiv.Perm.sign σ₀ : ℤ) : ℂ) * (∏ r : Fin m, K (b r) (u r)) *
            (((Equiv.Perm.sign π : ℤ) : ℂ) *
              ∏ p : P, K (eqvB (Sum.inr p)) (σ₀ (eqvB (Sum.inr (π p))))) =
          ((Equiv.Perm.sign (extend π) : ℤ) : ℂ) * ∏ i : ι, K i (extend π i) := by
      rw [show ((Equiv.Perm.sign (extend π) : ℤ) : ℂ) =
        ((Equiv.Perm.sign σ₀ : ℤ) : ℂ) * ((Equiv.Perm.sign π : ℤ) : ℂ) by simp [extend], hprod]
      ring
    simpa [Matrix.submatrix_apply, Function.comp_def] using hterm.trans (hK.2.2 (extend π))
  have hbij : ∑ π : Equiv.Perm P, (dimerMatchingWeight w (extend π) : ℂ) =
      (dimerEventWeight w (Finset.univ.image e) : ℂ) := by
    rw [dimerEventWeight_def, Complex.ofReal_sum]
    refine Finset.sum_bij (fun π _ ↦ extend π) ?_ ?_ ?_ fun _ _ ↦ rfl
    · intro π _
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun x hx ↦ ?_⟩
      rcases Finset.mem_image.mp hx with ⟨r, _, rfl⟩; exact hextend_inl π r
    · intro π₁ _ π₂ _ hEq
      have h2 := eqvB.permCongr.injective (mul_left_cancel hEq)
      exact Equiv.ext fun p ↦ by simpa using Equiv.congr_fun h2 (Sum.inr p)
    · intro σ hσ
      have hmem := (Finset.mem_filter.mp hσ).2
      let ρ : Equiv.Perm (Fin m ⊕ P) := eqvB.symm.permCongr (σ₀⁻¹ * σ)
      have hρ : ∀ r : Fin m, ρ (Sum.inl r) = Sum.inl r := fun r ↦ by
        have hσr : σ (b r) = u r := hmem (e r) (Finset.mem_image_of_mem e (Finset.mem_univ r))
        simp only [ρ, Equiv.permCongr_apply, Equiv.symm_symm, Equiv.Perm.mul_apply]
        rw [show eqvB (Sum.inl r) = b r from rfl, hσr, ← hσ₀_inl r]
        change eqvB.symm (σ₀.symm (σ₀ (eqvB (Sum.inl r)))) = Sum.inl r; simp
      refine ⟨permRestrictInr ρ hρ, Finset.mem_univ _, ?_⟩
      have hρ_eq : Equiv.sumCongr (1 : Equiv.Perm (Fin m)) (permRestrictInr ρ hρ) = ρ := by
        ext x; cases x with
        | inl r => simp [hρ]
        | inr p => exact inr_permRestrictInrFun ρ hρ p
      simp only [extend, hρ_eq]; ext x
      simp [ρ, Equiv.Perm.mul_apply, Equiv.permCongr_apply]
  have hmain : c * (dimerPartitionFn w : ℂ) * (kenyonKernel K e).det =
      c * (dimerEventWeight w (Finset.univ.image e) : ℂ) := by
    rw [← hK.det_eq_mul_partitionFn, det_kenyonKernel_eq_prod_mul_det_submatrix]
    have hsign := mul_sign_self_eq_one σ₀
    calc
      K.det * ((∏ r : Fin m, K (b r) (u r)) * (K⁻¹.submatrix u b).det)
        = ((Equiv.Perm.sign σ₀ : ℤ) : ℂ) * (∏ r : Fin m, K (b r) (u r)) *
            (((Equiv.Perm.sign σ₀ : ℤ) : ℂ) * K.det * (K⁻¹.submatrix u b).det) := by
          linear_combination -(∏ r : Fin m, K (b r) (u r)) * K.det *
            (K⁻¹.submatrix u b).det * hsign
      _ = ((Equiv.Perm.sign σ₀ : ℤ) : ℂ) * (∏ r : Fin m, K (b r) (u r)) *
            (K.submatrix (⇑eqvB ∘ Sum.inr) (⇑σ₀ ∘ ⇑eqvB ∘ Sum.inr)).det := by rw [hjac]
      _ = c * (dimerEventWeight w (Finset.univ.image e) : ℂ) := by rw [hminor_expand, hbij]
  have hc0 : c ≠ 0 := fun h0 ↦ by have h1 := hK.1; simp [h0] at h1
  have hstep : (dimerPartitionFn w : ℂ) * (kenyonKernel K e).det =
      (dimerEventWeight w (Finset.univ.image e) : ℂ) :=
    mul_left_cancel₀ hc0 (by rw [← mul_assoc, hmain])
  rw [dimerProb_def, Complex.ofReal_div]
  exact (div_eq_iff (Complex.ofReal_ne_zero.mpr hZ.ne')).mpr (by rw [mul_comm, hstep])

/-- **Kenyon's local statistics formula.** Let `K : Matrix ι ι ℂ` be a Kasteleyn matrix for
`w : ι → ι → ℝ` with global unimodular phase `c` and `0 < dimerPartitionFn w`. Then for every
injective finite edge family `e : Fin m → ι × ι`, the dimer probability of `Finset.univ.image e`
equals `(kenyonKernel K e).det`. -/
theorem kenyon_local_statistics {w : ι → ι → ℝ} {K : Matrix ι ι ℂ} {c : ℂ} {m : ℕ}
    (hZ : 0 < dimerPartitionFn w) (hK : IsKasteleynMatrix w K c)
    {e : Fin m → ι × ι} (he : Function.Injective e) :
    (dimerProb w (Finset.univ.image e) : ℂ) = (kenyonKernel K e).det := by
  by_cases hb : Function.Injective fun r ↦ (e r).1
  · by_cases hu : Function.Injective fun r ↦ (e r).2
    · exact kenyon_local_statistics_of_injective hZ hK hb hu
    · simp only [Function.Injective, not_forall] at hu
      rcases hu with ⟨s₁, s₂, huEq, hsne⟩
      have hbne : (e s₁).1 ≠ (e s₂).1 := fun hbEq ↦ hsne (he (Prod.ext hbEq huEq))
      rw [dimerProb_def, dimerEventWeight_eq_zero_of_same_snd
          (Finset.mem_image_of_mem e (Finset.mem_univ s₁)) (by simp [huEq]) hbne,
        zero_div, Complex.ofReal_zero, det_kenyonKernel_eq_prod_mul_det_submatrix,
        Matrix.det_zero_of_row_eq hsne (funext fun r ↦ by simp [huEq]), mul_zero]
  · simp only [Function.Injective, not_forall] at hb
    rcases hb with ⟨r₁, r₂, hbEq, hrne⟩
    have hune : (e r₁).2 ≠ (e r₂).2 := fun huEq ↦ hrne (he (Prod.ext hbEq huEq))
    rw [dimerProb_def, dimerEventWeight_eq_zero_of_same_fst
        (Finset.mem_image_of_mem e (Finset.mem_univ r₁)) (by simp [hbEq]) hune,
      zero_div, Complex.ofReal_zero, det_kenyonKernel_eq_prod_mul_det_submatrix,
      Matrix.det_zero_of_column_eq hrne fun s ↦ by simp [hbEq], mul_zero]

end PartitionAndProb

/-! ### Concrete Size-1 Aztec Diamond Witness (`Fin 2`) -/

section AztecOneWitness

/-- Kasteleyn matrix `[[I, 1], [1, I]]` of the unweighted size-1 Aztec diamond (`a = 1, b = 1`)
on `Fin 2`. -/
def aztecOneKasteleynMatrix : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦ if i = j then Complex.I else 1

theorem aztecOneKasteleynMatrix_def :
    aztecOneKasteleynMatrix = Matrix.of fun i j ↦ if i = j then Complex.I else 1 := by rfl

@[simp, grind =]
theorem aztecOneKasteleynMatrix_apply (i j : Fin 2) :
    aztecOneKasteleynMatrix i j = if i = j then Complex.I else 1 := by rfl

/-- `aztecOneKasteleynMatrix` is a Kasteleyn matrix for the constant-one weight function on
`Fin 2` with global phase `-1`. -/
theorem isKasteleynMatrix_aztecOneKasteleynMatrix :
    IsKasteleynMatrix (fun _ _ : Fin 2 ↦ (1 : ℝ)) aztecOneKasteleynMatrix (-1) := by
  refine isKasteleynMatrix_of_det_eq_mul_partitionFn ?_ (by simp) ?_
  · intro i j; fin_cases i <;> fin_cases j <;> simp
  · rw [Matrix.det_fin_two, dimerPartitionFn_const_one]; simp; ring

private theorem aztecOne_partitionFn_pos : 0 < dimerPartitionFn (fun _ _ : Fin 2 ↦ (1 : ℝ)) := by
  rw [dimerPartitionFn_const_one]; norm_num

private theorem aztecOneKasteleynMatrix_inv_eq :
    aztecOneKasteleynMatrix⁻¹ =
      Matrix.of fun i j : Fin 2 ↦ if i = j then -Complex.I / 2 else (1 : ℂ) / 2 := by
  refine Matrix.inv_eq_right_inv ?_
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring_nf <;> simp only [Complex.I_sq] <;> norm_num

/-- Single-edge local statistics on the size-1 Aztec diamond: edge `(0, 0)` occurs with
probability `1 / 2`, matching Kenyon's kernel determinant. -/
theorem aztecOne_single_edge_prob :
    (dimerProb (fun _ _ : Fin 2 ↦ (1 : ℝ)) {(0, 0)} : ℂ) =
        (kenyonKernel aztecOneKasteleynMatrix (fun _ : Fin 1 ↦ (0, 0))).det ∧
      dimerProb (fun _ _ : Fin 2 ↦ (1 : ℝ)) {(0, 0)} = 1 / 2 := by
  have hken := kenyon_local_statistics aztecOne_partitionFn_pos
    isKasteleynMatrix_aztecOneKasteleynMatrix
    (e := fun _ : Fin 1 ↦ ((0 : Fin 2), (0 : Fin 2))) (fun a b _ ↦ Subsingleton.elim a b)
  rw [show Finset.univ.image (fun _ : Fin 1 ↦ ((0 : Fin 2), (0 : Fin 2))) = {(0, 0)} by
    ext x; simp] at hken
  have hdet :
      (kenyonKernel aztecOneKasteleynMatrix (fun _ : Fin 1 ↦ (0, 0))).det = (1 / 2 : ℂ) := by
    rw [Matrix.det_fin_one, kenyonKernel_apply, aztecOneKasteleynMatrix_apply,
      aztecOneKasteleynMatrix_inv_eq]
    simp only [↓reduceIte, Matrix.of_apply]; ring_nf; simp only [Complex.I_sq]; norm_num
  exact ⟨hken, Complex.ofReal_injective (by simpa using hken.trans hdet)⟩

/-- Two-edge compatible matching statistics on the size-1 Aztec diamond: `{(0, 0), (1, 1)}` occurs
with probability `1 / 2`, computed via Kenyon's 2×2 kernel determinant. -/
theorem aztecOne_matching_prob :
    (dimerProb (fun _ _ : Fin 2 ↦ (1 : ℝ)) (Finset.univ.image fun i : Fin 2 ↦ (i, i)) : ℂ) =
        (kenyonKernel aztecOneKasteleynMatrix (fun i : Fin 2 ↦ (i, i))).det ∧
      dimerProb (fun _ _ : Fin 2 ↦ (1 : ℝ))
        (Finset.univ.image fun i : Fin 2 ↦ (i, i)) = 1 / 2 := by
  have hken := kenyon_local_statistics aztecOne_partitionFn_pos
    isKasteleynMatrix_aztecOneKasteleynMatrix
    (e := fun i : Fin 2 ↦ (i, i)) (fun _ _ h ↦ (Prod.mk.inj h).1)
  have hdet :
      (kenyonKernel aztecOneKasteleynMatrix (fun i : Fin 2 ↦ (i, i))).det = (1 / 2 : ℂ) := by
    rw [Matrix.det_fin_two]
    simp only [kenyonKernel_apply, aztecOneKasteleynMatrix_apply, aztecOneKasteleynMatrix_inv_eq,
      Matrix.of_apply, ↓reduceIte, Fin.isValue, show (0 : Fin 2) ≠ 1 by decide,
      show (1 : Fin 2) ≠ 0 by decide]
    ring_nf; simp only [Complex.I_sq]; norm_num
  exact ⟨hken, Complex.ofReal_injective (by simpa using hken.trans hdet)⟩

/-- Two-edge incompatible event statistics on the size-1 Aztec diamond: two edges sharing vertex
`0` have probability `0`, matching the vanishing determinant of Kenyon's kernel. -/
theorem aztecOne_incompatible_edges_prob :
    (dimerProb (fun _ _ : Fin 2 ↦ (1 : ℝ)) (Finset.univ.image fun i : Fin 2 ↦ (0, i)) : ℂ) =
        (kenyonKernel aztecOneKasteleynMatrix (fun i : Fin 2 ↦ (0, i))).det ∧
      dimerProb (fun _ _ : Fin 2 ↦ (1 : ℝ)) (Finset.univ.image fun i : Fin 2 ↦ (0, i)) = 0 := by
  refine ⟨kenyon_local_statistics aztecOne_partitionFn_pos isKasteleynMatrix_aztecOneKasteleynMatrix
    (e := fun i : Fin 2 ↦ ((0 : Fin 2), i)) (fun _ _ h ↦ (Prod.mk.inj h).2), ?_⟩
  rw [dimerProb_def, dimerEventWeight_eq_zero_of_same_fst (b := 0) (u₁ := 0) (u₂ := 1)
    (Finset.mem_image_of_mem _ (Finset.mem_univ 0))
    (Finset.mem_image_of_mem _ (Finset.mem_univ 1)) (by decide), zero_div]

end AztecOneWitness

end PaperLib.Dimer
