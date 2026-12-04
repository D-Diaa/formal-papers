module

public import PaperLib.Analysis.Matrix.HermitianInverse

/-!
# Slice Hyperdeterminant of Matrices and Zheng's Spectral Bounds

For a $k$-tuple of $k \times k$ matrices $B : \mathrm{Fin}\, k \to M_k(R)$ over a commutative ring
$R$, this module defines the **slice hyperdeterminant**
$$
  \mathrm{sliceHyperdet}(B)
  = \sum_{\sigma \in S_k} \sum_{\tau \in S_k} \mathrm{sgn}(\sigma)
    \prod_{j=0}^{k-1} B_{\tau(j),\, j,\, \sigma(j)}
  = \sum_{\tau \in S_k} \det\bigl(B_{\tau(j), j, l}\bigr)_{j, l},
$$
establishes its small-dimension specializations ($k = 0, 1, 2$), constant-slice and diagonal
reductions, slice-permutation invariance, left and right matrix-multiplication multiplicativity,
unitary congruence invariance, real-valuedness on Hermitian tuples, and diagonal-layer Laplace
expansion along `Matrix.minorHypermatrix`.

Over $\mathbb{C}$, for positive-semidefinite Hermitian tuples $B_0, \dots, B_{k-1} \ge 0$
($k \ge 1$), unitary diagonalization of $B_0$, Laplace expansion, and Cauchy eigenvalue interlacing
yield Zheng's two-sided spectral bounds
$$
  k! \prod_{l=0}^{k-1} \lambda_{\min}(B_l)
  \le \mathrm{Re}\,\mathrm{sliceHyperdet}(B)
  \le k! \prod_{l=0}^{k-1} \lambda_{\max}(B_l),
$$
together with strict positivity for positive-definite tuples ($k \ge 0$), an exact $2 \times 2$
Hermitian positivity parameterization, and explicit `Fin 2`/`Fin 3` equality, strict-gap,
singular-PSD positivity, and indefinite counterexample witnesses.

## Main declarations

- `Matrix.sliceHyperdet`, `Matrix.sliceHyperdet_def`, `Matrix.sliceHyperdet_eq_sum_det`,
  `Matrix.sliceHyperdet_zero`, `Matrix.sliceHyperdet_one`, `Matrix.sliceHyperdet_two`,
  `Matrix.sliceHyperdet_const`, `Matrix.sliceHyperdet_map`, `Matrix.sliceHyperdet_transpose`,
  `Matrix.sliceHyperdet_conjTranspose`, `Matrix.sliceHyperdet_diagonal`,
  `Matrix.sliceHyperdet_smul`, `Matrix.sliceHyperdet_smul_const`.
- `Matrix.sliceHyperdet_reindex`, `Matrix.sliceHyperdet_submatrix_equiv`,
  `Matrix.sliceHyperdet_mul_left`, `Matrix.sliceHyperdet_mul_right`,
  `Matrix.sliceHyperdet_mul_conjTranspose`, `Matrix.sliceHyperdet_conjTranspose_mul`,
  `Matrix.sliceHyperdet_unitary_conj`, `Matrix.sliceHyperdet_unitary_conjTranspose_mul`,
  `Matrix.sliceHyperdet_im_eq_zero`.
- `Matrix.minorHypermatrix`, `Matrix.minorHypermatrix_def`, `Matrix.minorHypermatrix_apply`,
  `Matrix.sliceHyperdet_diagonal_zero`, `Matrix.sliceHyperdet_diagonal_zero_eq_minorHypermatrix`.
- `Matrix.IsHermitian.minEigenvalue_conjTranspose_mul_mul_of_unitary`,
  `Matrix.IsHermitian.maxEigenvalue_conjTranspose_mul_mul_of_unitary`,
  `Matrix.Interlaces.minEigenvalue_le`, `Matrix.Interlaces.maxEigenvalue_le`,
  `Matrix.factorial_mul_prod_minEigenvalue_le_sliceHyperdet_re`,
  `Matrix.sliceHyperdet_re_le_factorial_mul_prod_maxEigenvalue`,
  `Matrix.sliceHyperdet_re_nonneg_of_posSemidef`, `Matrix.sliceHyperdet_re_pos_of_posDef`.
- `Matrix.sliceHyperdet_fin_two_posDef_param`, `Matrix.posSemidef_fin_two_param`,
  `Matrix.posDef_fin_two_param`, `Matrix.sliceHyperdet_equality_witness_fin_three`,
  `Matrix.sliceHyperdet_strict_zheng_witness_fin_two`,
  `Matrix.sliceHyperdet_singular_psd_pos_witness_fin_two`,
  `Matrix.sliceHyperdet_indefinite_negative_witness_fin_two`,
  `Matrix.sliceHyperdet_indefinite_violates_zheng_witness_fin_two`.
-/

public section

open scoped ComplexOrder Matrix

namespace Matrix

/-! ### Definition and Basic Algebraic Properties -/

section Definition

variable {k : ℕ} {R : Type*} [CommRing R]

/-- The **slice hyperdeterminant** of a `k`-tuple of `k × k` matrices `B` over a commutative
ring `R`:
$$\mathrm{sliceHyperdet}(B) = \sum_{\sigma \in S_k} \sum_{\tau \in S_k}
  \mathrm{sgn}(\sigma) \prod_{j=0}^{k-1} B_{\tau(j),\, j,\, \sigma(j)}.$$ -/
def sliceHyperdet (B : Fin k → Matrix (Fin k) (Fin k) R) : R :=
  ∑ σ : Equiv.Perm (Fin k), ∑ τ : Equiv.Perm (Fin k),
    (Equiv.Perm.sign σ : ℤ) • ∏ j : Fin k, B (τ j) j (σ j)

/-- Definitional expansion of `Matrix.sliceHyperdet`. -/
theorem sliceHyperdet_def (B : Fin k → Matrix (Fin k) (Fin k) R) :
    sliceHyperdet B = ∑ σ : Equiv.Perm (Fin k), ∑ τ : Equiv.Perm (Fin k),
      (Equiv.Perm.sign σ : ℤ) • ∏ j : Fin k, B (τ j) j (σ j) := by
  rfl

/-- `sliceHyperdet B` equals the sum over slice permutations `τ` of the determinants of the
row-mixed matrices `(j, l) ↦ B (τ j) j l`. -/
theorem sliceHyperdet_eq_sum_det (B : Fin k → Matrix (Fin k) (Fin k) R) :
    sliceHyperdet B =
      ∑ τ : Equiv.Perm (Fin k), (Matrix.of fun j l ↦ B (τ j) j l).det := by
  rw [sliceHyperdet_def, Finset.sum_comm]
  refine Finset.sum_congr rfl fun τ _ ↦ ?_
  rw [← det_transpose, det_apply]
  simp only [transpose_apply, of_apply, zsmul_eq_mul, Units.smul_def]

/-- For `k = 0`, the slice hyperdeterminant of the empty tuple of `0 × 0` matrices is `1`. -/
@[simp, grind =]
theorem sliceHyperdet_zero (B : Fin 0 → Matrix (Fin 0) (Fin 0) R) :
    sliceHyperdet B = 1 := by
  simp [sliceHyperdet_def]

/-- For `k = 1`, the slice hyperdeterminant of a `1`-tuple of `1 × 1` matrices equals its single
scalar entry `B 0 0 0`. -/
@[simp, grind =]
theorem sliceHyperdet_one (B : Fin 1 → Matrix (Fin 1) (Fin 1) R) :
    sliceHyperdet B = B 0 0 0 := by
  simp [sliceHyperdet_def]

/-- Explicit expansion of `Matrix.sliceHyperdet` for `k = 2`. -/
theorem sliceHyperdet_two (B : Fin 2 → Matrix (Fin 2) (Fin 2) R) :
    sliceHyperdet B =
      B 0 0 0 * B 1 1 1 + B 1 0 0 * B 0 1 1 - B 0 0 1 * B 1 1 0 - B 1 0 1 * B 0 1 0 := by
  rw [sliceHyperdet_eq_sum_det]
  have hfin2 : ∀ x : Fin 2, x = 0 ∨ x = 1 := fun x ↦ by fin_cases x <;> simp
  have huniv : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by
    ext σ
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    rcases hfin2 (σ 0) with h0 | h0 <;> rcases hfin2 (σ 1) with h1 | h1
    · exact absurd (σ.injective (h0.trans h1.symm)) (by decide)
    · left; ext i; fin_cases i <;> simp [h0, h1]
    · right; ext i; fin_cases i <;> simp [h0, h1]
    · exact absurd (σ.injective (h0.trans h1.symm)) (by decide)
  have hne : (1 : Equiv.Perm (Fin 2)) ≠ Equiv.swap 0 1 := by
    intro h
    have h0 := congrArg (fun p : Equiv.Perm (Fin 2) ↦ p 0) h
    simp at h0
  rw [huniv, Finset.sum_pair hne, det_fin_two, det_fin_two]
  simp only [Equiv.Perm.coe_one, id_eq, of_apply, Equiv.swap_apply_left, Equiv.swap_apply_right]
  ring

/-- The slice hyperdeterminant of a constant tuple `fun _ ↦ A` equals `k! * A.det`. -/
theorem sliceHyperdet_const (A : Matrix (Fin k) (Fin k) R) :
    sliceHyperdet (fun _ : Fin k ↦ A) = (k.factorial : R) * A.det := by
  rw [sliceHyperdet_eq_sum_det]
  have hof : ∀ τ : Equiv.Perm (Fin k),
      (Matrix.of fun j l ↦ (fun _ : Fin k ↦ A) (τ j) j l).det = A.det := fun _ ↦
    congrArg Matrix.det (Matrix.ext fun _ _ ↦ rfl)
  rw [Finset.sum_congr rfl fun τ _ ↦ hof τ, Finset.sum_const, Finset.card_univ,
    Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]

/-- Entrywise ring homomorphisms commute with `Matrix.sliceHyperdet`. -/
theorem sliceHyperdet_map {S : Type*} [CommRing S] (f : R →+* S)
    (B : Fin k → Matrix (Fin k) (Fin k) R) :
    sliceHyperdet (fun l ↦ (B l).map f) = f (sliceHyperdet B) := by
  simp only [sliceHyperdet_def, zsmul_eq_mul, map_sum, map_mul, map_intCast, map_prod, map_apply]

/-- Transposing every matrix slice leaves `Matrix.sliceHyperdet` unchanged. -/
@[simp]
theorem sliceHyperdet_transpose (B : Fin k → Matrix (Fin k) (Fin k) R) :
    sliceHyperdet (fun l ↦ (B l)ᵀ) = sliceHyperdet B := by
  rw [sliceHyperdet_def, sliceHyperdet_def]
  refine Fintype.sum_equiv (Equiv.inv (Equiv.Perm (Fin k))) _ _ fun σ ↦ ?_
  simp only [Equiv.inv_apply, Equiv.Perm.sign_inv]
  refine Fintype.sum_equiv (Equiv.mulRight σ⁻¹) _ _ fun τ ↦ ?_
  congr 1
  refine (Fintype.prod_equiv σ⁻¹ _ _ fun j ↦ ?_).symm
  simp only [Equiv.coe_mulRight, Equiv.Perm.mul_apply, transpose_apply]
  have hinv : σ (σ⁻¹ j) = j := σ.apply_symm_apply j
  rw [hinv]

/-- Taking the conjugate transpose of every matrix slice conjugates `Matrix.sliceHyperdet`. -/
@[simp]
theorem sliceHyperdet_conjTranspose [StarRing R] (B : Fin k → Matrix (Fin k) (Fin k) R) :
    sliceHyperdet (fun l ↦ (B l)ᴴ) = star (sliceHyperdet B) := by
  have h : (fun l ↦ (B l)ᴴ) = (fun l ↦ ((B l)ᵀ).map (starRingEnd R)) := by
    ext l i j
    simp [starRingEnd_apply]
  rw [h, sliceHyperdet_map, sliceHyperdet_transpose, starRingEnd_apply]

/-- For diagonal matrix slices `B l = diagonal (d l)`, `sliceHyperdet B` equals the permanent
of the matrix `(l, j) ↦ d l j`. -/
theorem sliceHyperdet_diagonal (d : Fin k → Fin k → R) :
    sliceHyperdet (fun l ↦ diagonal (d l)) =
      ∑ τ : Equiv.Perm (Fin k), ∏ j : Fin k, d (τ j) j := by
  rw [sliceHyperdet_def]
  rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin k))]
  · simp
  · intro σ _ hσ
    obtain ⟨j, hj⟩ : ∃ j : Fin k, σ j ≠ j := by
      by_contra hall
      push Not at hall
      exact hσ (Equiv.ext hall)
    refine Finset.sum_eq_zero fun τ _ ↦ ?_
    have hzero : (∏ i : Fin k, diagonal (d (τ i)) i (σ i)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj.symm])
    simp [hzero]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Scaling each slice `B l` by `c l` multiplies `sliceHyperdet B` by `∏ l, c l`. -/
theorem sliceHyperdet_smul (c : Fin k → R) (B : Fin k → Matrix (Fin k) (Fin k) R) :
    sliceHyperdet (fun l ↦ c l • B l) = (∏ l : Fin k, c l) * sliceHyperdet B := by
  simp only [sliceHyperdet_def, zsmul_eq_mul]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun τ _ ↦ ?_
  have hmul : ∀ j : Fin k, (c (τ j) • B (τ j)) j (σ j) = c (τ j) * B (τ j) j (σ j) :=
    fun _ ↦ rfl
  simp_rw [hmul, Finset.prod_mul_distrib]
  rw [Fintype.prod_equiv τ (fun j ↦ c (τ j)) c (fun _ ↦ rfl)]
  ring

/-- Uniformly scaling every slice by `c` multiplies `sliceHyperdet B` by `c ^ k`. -/
theorem sliceHyperdet_smul_const (c : R) (B : Fin k → Matrix (Fin k) (Fin k) R) :
    sliceHyperdet (fun l ↦ c • B l) = c ^ k * sliceHyperdet B := by
  simpa using sliceHyperdet_smul (fun _ ↦ c) B

end Definition

/-! ### Symmetries, Multiplicativity, and Unitary Congruence -/

section Symmetries

variable {k : ℕ} {R : Type*} [CommRing R]

/-- Permuting the slice index by `π : Equiv.Perm (Fin k)` leaves `sliceHyperdet` invariant. -/
theorem sliceHyperdet_reindex (B : Fin k → Matrix (Fin k) (Fin k) R)
    (π : Equiv.Perm (Fin k)) :
    sliceHyperdet (B ∘ π) = sliceHyperdet B := by
  rw [sliceHyperdet_def, sliceHyperdet_def]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  refine Fintype.sum_equiv (Equiv.mulLeft π) _ _ fun τ ↦ ?_
  rfl

/-- Simultaneously permuting rows and columns of every slice by `e : Equiv.Perm (Fin k)` leaves
`sliceHyperdet` invariant. -/
theorem sliceHyperdet_submatrix_equiv (e : Equiv.Perm (Fin k))
    (B : Fin k → Matrix (Fin k) (Fin k) R) :
    sliceHyperdet (fun l ↦ (B l).submatrix e e) = sliceHyperdet B := by
  rw [sliceHyperdet_def, sliceHyperdet_def]
  refine Fintype.sum_equiv (Equiv.permCongr e) _ _ fun σ ↦ ?_
  rw [Equiv.Perm.sign_permCongr]
  refine Fintype.sum_equiv (Equiv.mulRight e.symm) _ _ fun τ ↦ ?_
  congr 1
  refine Fintype.prod_equiv e _ _ fun j ↦ ?_
  simp only [Equiv.permCongr_apply, Equiv.coe_mulRight, Equiv.Perm.mul_apply, submatrix_apply]
  have h1 : e.symm (e j) = j := e.symm_apply_apply j
  rw [h1]

private lemma sliceHyperdet_mul_left_nonbij
    (U : Matrix (Fin k) (Fin k) R) (B : Fin k → Matrix (Fin k) (Fin k) R)
    {r : Fin k → Fin k} (hr : ¬ Function.Bijective r) :
    (∑ p : Equiv.Perm (Fin k) × Equiv.Perm (Fin k),
      ((Equiv.Perm.sign p.1 : ℤ) : R) * (∏ j : Fin k, U j (r j)) *
        ∏ j : Fin k, B (p.2 j) (r j) (p.1 j)) = 0 := by
  obtain ⟨j₁, j₂, hrj, hne⟩ : ∃ j₁ j₂ : Fin k, r j₁ = r j₂ ∧ j₁ ≠ j₂ := by
    rw [← Finite.injective_iff_bijective, Function.Injective] at hr
    push Not at hr; exact hr
  refine Finset.sum_involution (fun p _ ↦ (p.1 * Equiv.swap j₁ j₂, p.2 * Equiv.swap j₁ j₂))
    (fun p _ ↦ ?_) (fun p _ _ h ↦ ?_) (fun _ _ ↦ Finset.mem_univ _)
    (fun p _ ↦ Prod.ext (by ext x; simp) (by ext x; simp))
  · have hprod :
        (∏ j : Fin k, B ((p.2 * Equiv.swap j₁ j₂) j) (r j) ((p.1 * Equiv.swap j₁ j₂) j)) =
          ∏ j : Fin k, B (p.2 j) (r j) (p.1 j) := Fintype.prod_equiv (Equiv.swap j₁ j₂) _ _
      fun j ↦ by simp only [Equiv.Perm.mul_apply, Equiv.apply_swap_eq_self hrj]
    rw [Equiv.Perm.sign_mul, Equiv.Perm.sign_swap hne, Units.val_mul, Units.val_neg,
      Units.val_one, mul_neg, mul_one, Int.cast_neg, hprod]
    ring
  · have hp1 := congrArg (fun q : Equiv.Perm (Fin k) × Equiv.Perm (Fin k) ↦ q.1 j₁) h
    simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_left] at hp1
    exact hne (p.1.injective hp1.symm)

/-- **Left multiplicativity**: multiplying every slice on the left by `U` multiplies
`sliceHyperdet` by `U.det`. -/
theorem sliceHyperdet_mul_left (U : Matrix (Fin k) (Fin k) R)
    (B : Fin k → Matrix (Fin k) (Fin k) R) :
    sliceHyperdet (fun l ↦ U * B l) = U.det * sliceHyperdet B := by
  have hexpand : sliceHyperdet (fun l ↦ U * B l) =
      ∑ r : Fin k → Fin k, ∑ p : Equiv.Perm (Fin k) × Equiv.Perm (Fin k),
        ((Equiv.Perm.sign p.1 : ℤ) : R) * (∏ j : Fin k, U j (r j)) *
          ∏ j : Fin k, B (p.2 j) (r j) (p.1 j) := by
    simp only [sliceHyperdet_def, zsmul_eq_mul, Matrix.mul_apply, Fintype.prod_sum,
      Finset.mul_sum, Finset.prod_mul_distrib]
    rw [← Fintype.sum_prod_type']
    simp_rw [Finset.sum_comm (s := Finset.univ) (t := (Finset.univ : Finset (Fin k → Fin k)))]
    exact Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun p _ ↦ by ring
  rw [hexpand, ← Finset.sum_subset (Finset.subset_univ
    (Finset.univ.filter (Function.Bijective : (Fin k → Fin k) → Prop)))
    (fun r _ hr ↦ sliceHyperdet_mul_left_nonbij U B (by simpa using hr))]
  have hbij :
      (∑ r ∈ Finset.univ.filter (Function.Bijective : (Fin k → Fin k) → Prop),
        ∑ p : Equiv.Perm (Fin k) × Equiv.Perm (Fin k),
          ((Equiv.Perm.sign p.1 : ℤ) : R) * (∏ j : Fin k, U j (r j)) *
            ∏ j : Fin k, B (p.2 j) (r j) (p.1 j)) =
      ∑ ρ : Equiv.Perm (Fin k), ∑ p : Equiv.Perm (Fin k) × Equiv.Perm (Fin k),
        ((Equiv.Perm.sign p.1 : ℤ) : R) * (∏ j : Fin k, U j (ρ j)) *
          ∏ j : Fin k, B (p.2 j) (ρ j) (p.1 j) :=
    Finset.sum_bij (fun r hr ↦ Equiv.ofBijective r (Finset.mem_filter.mp hr).2)
      (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ by injection h)
      (fun ρ _ ↦ ⟨ρ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ρ.bijective⟩,
        Equiv.coe_fn_injective rfl⟩)
      (fun _ _ ↦ rfl)
  rw [hbij]
  have hfactor : ∀ ρ : Equiv.Perm (Fin k),
      (∑ p : Equiv.Perm (Fin k) × Equiv.Perm (Fin k),
        ((Equiv.Perm.sign p.1 : ℤ) : R) * (∏ j : Fin k, U j (ρ j)) *
          ∏ j : Fin k, B (p.2 j) (ρ j) (p.1 j)) =
      (((Equiv.Perm.sign ρ : ℤ) : R) * ∏ j : Fin k, U j (ρ j)) * sliceHyperdet B := fun ρ ↦ by
    refine (Fintype.sum_equiv (Equiv.prodCongr (Equiv.mulRight ρ⁻¹) (Equiv.mulRight ρ⁻¹)) _
      (fun q ↦ (((Equiv.Perm.sign ρ : ℤ) : R) * ∏ j : Fin k, U j (ρ j)) *
        (((Equiv.Perm.sign q.1 : ℤ) : R) * ∏ j : Fin k, B (q.2 j) j (q.1 j))) fun q ↦ ?_).trans ?_
    · have hprodB :
          (∏ j : Fin k, B (q.2 j) (ρ j) (q.1 j)) =
            ∏ x : Fin k, B ((q.2 * ρ⁻¹) x) x ((q.1 * ρ⁻¹) x) :=
        Fintype.prod_equiv ρ _ _ fun j ↦ by simp [Equiv.Perm.mul_apply, ρ.symm_apply_apply j]
      simp only [Equiv.prodCongr_apply, Prod.map, Equiv.coe_mulRight]
      rw [← hprodB, Equiv.Perm.sign_mul, Equiv.Perm.sign_inv, Units.val_mul, Int.cast_mul]
      have hsq : ((Equiv.Perm.sign ρ : ℤ) : R) * ((Equiv.Perm.sign ρ : ℤ) : R) = 1 := by
        rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one]
      linear_combination (∏ j : Fin k, U j (ρ j)) *
        (((Equiv.Perm.sign q.1 : ℤ) : R) * ∏ j : Fin k, B (q.2 j) (ρ j) (q.1 j)) * hsq.symm
    · rw [← Finset.mul_sum, Fintype.sum_prod_type]
      simp only [sliceHyperdet_def, zsmul_eq_mul]
  simp_rw [hfactor, ← Finset.sum_mul]
  rw [← det_transpose U, det_apply']
  simp

/-- **Right multiplicativity**: multiplying every slice on the right by `U` multiplies
`sliceHyperdet` by `U.det`. -/
theorem sliceHyperdet_mul_right (B : Fin k → Matrix (Fin k) (Fin k) R)
    (U : Matrix (Fin k) (Fin k) R) :
    sliceHyperdet (fun l ↦ B l * U) = U.det * sliceHyperdet B := by
  calc sliceHyperdet (fun l ↦ B l * U)
      = sliceHyperdet (fun l ↦ (B l * U)ᵀ) := (sliceHyperdet_transpose _).symm
    _ = sliceHyperdet (fun l ↦ Uᵀ * (B l)ᵀ) := by simp_rw [transpose_mul]
    _ = Uᵀ.det * sliceHyperdet (fun l ↦ (B l)ᵀ) := sliceHyperdet_mul_left _ _
    _ = U.det * sliceHyperdet B := by rw [det_transpose, sliceHyperdet_transpose]

/-- Complex congruence transformation `C * B l * Cᴴ` scales `sliceHyperdet B` by
`star C.det * C.det`. -/
theorem sliceHyperdet_mul_conjTranspose [StarRing R] (C : Matrix (Fin k) (Fin k) R)
    (B : Fin k → Matrix (Fin k) (Fin k) R) :
    sliceHyperdet (fun l ↦ C * B l * Cᴴ) = (star C.det * C.det) * sliceHyperdet B := by
  simp_rw [Matrix.mul_assoc]
  rw [sliceHyperdet_mul_left, sliceHyperdet_mul_right, det_conjTranspose]
  ring

/-- Complex congruence transformation `Cᴴ * B l * C` scales `sliceHyperdet B` by
`star C.det * C.det`. -/
theorem sliceHyperdet_conjTranspose_mul [StarRing R] (C : Matrix (Fin k) (Fin k) R)
    (B : Fin k → Matrix (Fin k) (Fin k) R) :
    sliceHyperdet (fun l ↦ Cᴴ * B l * C) = (star C.det * C.det) * sliceHyperdet B := by
  simp_rw [Matrix.mul_assoc]
  rw [sliceHyperdet_mul_left, sliceHyperdet_mul_right, det_conjTranspose]
  ring

/-- Unitary conjugation `U * B l * Uᴴ` preserves `sliceHyperdet`. -/
theorem sliceHyperdet_unitary_conj [StarRing R] {U : Matrix (Fin k) (Fin k) R}
    (hU : U ∈ Matrix.unitaryGroup (Fin k) R) (B : Fin k → Matrix (Fin k) (Fin k) R) :
    sliceHyperdet (fun l ↦ U * B l * Uᴴ) = sliceHyperdet B := by
  rw [sliceHyperdet_mul_conjTranspose, (det_of_mem_unitary hU).1, one_mul]

/-- Unitary conjugation `Uᴴ * B l * U` preserves `sliceHyperdet`. -/
theorem sliceHyperdet_unitary_conjTranspose_mul [StarRing R] {U : Matrix (Fin k) (Fin k) R}
    (hU : U ∈ Matrix.unitaryGroup (Fin k) R) (B : Fin k → Matrix (Fin k) (Fin k) R) :
    sliceHyperdet (fun l ↦ Uᴴ * B l * U) = sliceHyperdet B := by
  rw [sliceHyperdet_conjTranspose_mul, (det_of_mem_unitary hU).1, one_mul]

/-- The slice hyperdeterminant of a tuple of complex Hermitian matrices is real. -/
theorem sliceHyperdet_im_eq_zero {B : Fin k → Matrix (Fin k) (Fin k) ℂ}
    (hB : ∀ l, (B l).IsHermitian) :
    (sliceHyperdet B).im = 0 := by
  rw [← Complex.conj_eq_iff_im, starRingEnd_apply, ← sliceHyperdet_conjTranspose]
  simp only [fun l ↦ (hB l).eq]

end Symmetries

/-! ### Diagonal-Layer Laplace Expansion -/

section Laplace

variable {k : ℕ} {R : Type*}

/-- Principal slice minor of a `(k + 1)`-tuple of `(k + 1) × (k + 1)` matrices, dropping slice `0`
and deleting row and column `j` via `Fin.succAbove j`. -/
def minorHypermatrix (B : Fin (k + 1) → Matrix (Fin (k + 1)) (Fin (k + 1)) R)
    (j : Fin (k + 1)) : Fin k → Matrix (Fin k) (Fin k) R :=
  fun l ↦ (B l.succ).submatrix j.succAbove j.succAbove

/-- Definitional expansion of `Matrix.minorHypermatrix`. -/
theorem minorHypermatrix_def (B : Fin (k + 1) → Matrix (Fin (k + 1)) (Fin (k + 1)) R)
    (j : Fin (k + 1)) :
    minorHypermatrix B j = fun l ↦ (B l.succ).submatrix j.succAbove j.succAbove := by
  rfl

/-- Slice evaluation of `Matrix.minorHypermatrix`. -/
@[simp, grind =]
theorem minorHypermatrix_apply (B : Fin (k + 1) → Matrix (Fin (k + 1)) (Fin (k + 1)) R)
    (j : Fin (k + 1)) (l : Fin k) :
    minorHypermatrix B j l = (B l.succ).submatrix j.succAbove j.succAbove := by
  rfl

private def permSplitAtZero :
    Equiv.Perm (Fin (k + 1)) ≃ Fin (k + 1) × Equiv.Perm (Fin k) where
  toFun τ :=
    let j := τ.symm 0
    (j, (Equiv.Perm.decomposeFin (τ * j.cycleRange.symm)).2)
  invFun p := Equiv.Perm.decomposeFin.symm (0, p.2) * p.1.cycleRange
  left_inv τ := by
    dsimp only; set j := τ.symm 0
    have hj : (τ * j.cycleRange.symm) 0 = 0 := by simp [Equiv.Perm.mul_apply, j]
    have h0 : (Equiv.Perm.decomposeFin (τ * j.cycleRange.symm)).1 = 0 := by
      have h0' := congrArg (fun π : Equiv.Perm (Fin (k + 1)) ↦ π 0)
        (Equiv.Perm.decomposeFin.symm_apply_apply (τ * j.cycleRange.symm))
      rw [Equiv.Perm.decomposeFin_symm_apply_zero] at h0'
      exact h0'.trans hj
    conv_lhs => rw [← h0, Prod.mk.eta, Equiv.Perm.decomposeFin.symm_apply_apply]
    have hcyc : j.cycleRange.symm * j.cycleRange = 1 := by ext x; simp [Equiv.Perm.mul_apply]
    rw [mul_assoc, hcyc, mul_one]
  right_inv p := by
    rcases p with ⟨j, τ'⟩; dsimp only
    have hj : (Equiv.Perm.decomposeFin.symm (0, τ') * j.cycleRange).symm 0 = j := by
      rw [Equiv.symm_apply_eq, Equiv.Perm.mul_apply, Fin.cycleRange_self,
        Equiv.Perm.decomposeFin_symm_apply_zero]
    have hcyc : j.cycleRange * j.cycleRange.symm = 1 := by ext x; simp [Equiv.Perm.mul_apply]
    rw [hj]; ext1 <;> simp [mul_assoc, hcyc]

private lemma permSplitAtZero_symm_apply_self (j : Fin (k + 1)) (τ' : Equiv.Perm (Fin k)) :
    permSplitAtZero.symm (j, τ') j = 0 := by simp [permSplitAtZero, Equiv.Perm.mul_apply]

private lemma permSplitAtZero_symm_apply_succAbove (j : Fin (k + 1))
    (τ' : Equiv.Perm (Fin k)) (i : Fin k) :
    permSplitAtZero.symm (j, τ') (j.succAbove i) = (τ' i).succ := by
  simp [permSplitAtZero, Equiv.Perm.mul_apply, Fin.cycleRange_succAbove]

/-- **Diagonal-layer Laplace expansion**: if slice `0` of `B` is `Matrix.diagonal d`, then
`sliceHyperdet B` expands along the diagonal entries `d j` and the principal slice minors. -/
theorem sliceHyperdet_diagonal_zero [CommRing R] (d : Fin (k + 1) → R)
    (B : Fin (k + 1) → Matrix (Fin (k + 1)) (Fin (k + 1)) R) (h0 : B 0 = Matrix.diagonal d) :
    sliceHyperdet B = ∑ j : Fin (k + 1),
      d j * sliceHyperdet (fun l : Fin k ↦ (B l.succ).submatrix j.succAbove j.succAbove) := by
  rw [sliceHyperdet_def]
  have htau :
      (∑ σ : Equiv.Perm (Fin (k + 1)), ∑ τ : Equiv.Perm (Fin (k + 1)),
        (Equiv.Perm.sign σ : ℤ) • ∏ i : Fin (k + 1), B (τ i) i (σ i)) =
      ∑ j : Fin (k + 1), ∑ σ : Equiv.Perm (Fin (k + 1)), ∑ τ' : Equiv.Perm (Fin k),
        (Equiv.Perm.sign σ : ℤ) • ∏ i : Fin (k + 1),
          B (permSplitAtZero.symm (j, τ') i) i (σ i) := by
    rw [Finset.sum_comm, ← Fintype.sum_equiv permSplitAtZero.symm
      (fun p ↦ ∑ σ : Equiv.Perm (Fin (k + 1)),
        (Equiv.Perm.sign σ : ℤ) • ∏ i : Fin (k + 1), B (permSplitAtZero.symm p i) i (σ i))
      (fun τ ↦ ∑ σ : Equiv.Perm (Fin (k + 1)),
        (Equiv.Perm.sign σ : ℤ) • ∏ i : Fin (k + 1), B (τ i) i (σ i)) (fun _ ↦ rfl),
      Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_comm
  rw [htau]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  let eσ : Fin (k + 1) × Equiv.Perm (Fin k) ≃ Equiv.Perm (Fin (k + 1)) :=
    Equiv.Perm.decomposeFin.symm.trans (Equiv.permCongr j.cycleRange.symm)
  rw [Fintype.sum_equiv eσ.symm _
    (fun q ↦ ∑ τ' : Equiv.Perm (Fin k), (Equiv.Perm.sign (eσ q) : ℤ) •
      ∏ i : Fin (k + 1), B (permSplitAtZero.symm (j, τ') i) i (eσ q i)) (fun σ ↦ by simp),
    Fintype.sum_prod_type, Finset.sum_eq_single (0 : Fin (k + 1))]
  · rw [sliceHyperdet_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ' _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun τ' _ ↦ ?_
    have hsign : Equiv.Perm.sign (eσ (0, σ')) = Equiv.Perm.sign σ' := by
      dsimp only [eσ, Equiv.trans_apply]; rw [Equiv.Perm.sign_permCongr]; simp
    have hej : eσ (0, σ') j = j := by
      dsimp only [eσ, Equiv.trans_apply]; rw [Equiv.permCongr_apply]; simp
    have hesucc : ∀ i : Fin k, eσ (0, σ') (j.succAbove i) = j.succAbove (σ' i) := fun i ↦ by
      dsimp only [eσ, Equiv.trans_apply]; rw [Equiv.permCongr_apply]
      simp [Fin.cycleRange_succAbove]
    rw [hsign, Fin.prod_univ_succAbove _ j, permSplitAtZero_symm_apply_self, hej, h0,
      diagonal_apply_eq]
    simp_rw [permSplitAtZero_symm_apply_succAbove, hesucc, submatrix_apply, zsmul_eq_mul]; ring
  · intro p _ hp
    refine Finset.sum_eq_zero fun σ' _ ↦ Finset.sum_eq_zero fun τ' _ ↦ ?_
    have hej : eσ (p, σ') j = j.cycleRange.symm p := by
      dsimp only [eσ, Equiv.trans_apply]; rw [Equiv.permCongr_apply]; simp
    have hne : j ≠ j.cycleRange.symm p := fun heq ↦
      hp (by simpa using (congrArg j.cycleRange heq).symm)
    have hzero :
        (∏ i : Fin (k + 1), B (permSplitAtZero.symm (j, τ') i) i (eσ (p, σ') i)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ j)
        (by rw [permSplitAtZero_symm_apply_self, hej, h0, diagonal_apply_ne _ hne])
    simp [hzero]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Equivalence between `sliceHyperdet_diagonal_zero` and the expansion using
`Matrix.minorHypermatrix`. -/
theorem sliceHyperdet_diagonal_zero_eq_minorHypermatrix [CommRing R] (d : Fin (k + 1) → R)
    (B : Fin (k + 1) → Matrix (Fin (k + 1)) (Fin (k + 1)) R)
    (h0 : B 0 = Matrix.diagonal d) :
    sliceHyperdet B = ∑ j : Fin (k + 1), d j * sliceHyperdet (minorHypermatrix B j) :=
  sliceHyperdet_diagonal_zero d B h0

end Laplace

/-! ### Zheng's Spectral Bounds Theorem -/

section ZhengSpectralBounds

section EigenvalueHelpers

variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [DecidableEq m] [Nonempty m]
  [Fintype n] [DecidableEq n] [Nonempty n]

/-- Unitary congruence `Uᴴ * A * U` preserves `IsHermitian.minEigenvalue`. -/
theorem IsHermitian.minEigenvalue_conjTranspose_mul_mul_of_unitary {A U : Matrix n n 𝕜}
    (hA : A.IsHermitian) (hU : Uᴴ * U = 1) :
    (isHermitian_conjTranspose_mul_mul U hA).minEigenvalue = hA.minEigenvalue := by
  rw [minEigenvalue_def, minEigenvalue_def]
  exact hA.eigenvaluesInc_conjTranspose_mul_mul_of_unitary hU ⟨0, Fintype.card_pos⟩

/-- Unitary congruence `Uᴴ * A * U` preserves `IsHermitian.maxEigenvalue`. -/
theorem IsHermitian.maxEigenvalue_conjTranspose_mul_mul_of_unitary {A U : Matrix n n 𝕜}
    (hA : A.IsHermitian) (hU : Uᴴ * U = 1) :
    (isHermitian_conjTranspose_mul_mul U hA).maxEigenvalue = hA.maxEigenvalue := by
  rw [maxEigenvalue_eq_eigenvaluesInc_last, maxEigenvalue_eq_eigenvaluesInc_last]
  exact hA.eigenvaluesInc_conjTranspose_mul_mul_of_unitary hU
    ⟨Fintype.card n - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩

/-- If Hermitian matrix `B` interlaces `A` on nonempty index types, then
`hA.minEigenvalue ≤ hB.minEigenvalue`. -/
theorem Interlaces.minEigenvalue_le {B : Matrix m m 𝕜} {A : Matrix n n 𝕜}
    {hB : B.IsHermitian} {hA : A.IsHermitian} (h : Interlaces hB hA) :
    hA.minEigenvalue ≤ hB.minEigenvalue := by
  rw [IsHermitian.minEigenvalue_def, IsHermitian.minEigenvalue_def]
  exact (le_of_eq (congrArg hA.eigenvaluesInc (Fin.ext rfl))).trans
    (h.le_eigenvaluesInc ⟨0, Fintype.card_pos⟩)

/-- If Hermitian matrix `B` interlaces `A` on nonempty index types, then
`hB.maxEigenvalue ≤ hA.maxEigenvalue`. -/
theorem Interlaces.maxEigenvalue_le {B : Matrix m m 𝕜} {A : Matrix n n 𝕜}
    {hB : B.IsHermitian} {hA : A.IsHermitian} (h : Interlaces hB hA) :
    hB.maxEigenvalue ≤ hA.maxEigenvalue := by
  rw [IsHermitian.maxEigenvalue_eq_eigenvaluesInc_last,
    IsHermitian.maxEigenvalue_eq_eigenvaluesInc_last]
  have hcm := Fintype.card_pos (α := m)
  have hcn := Fintype.card_pos (α := n)
  have hcard := h.card_le
  refine (h.eigenvaluesInc_le ⟨Fintype.card m - 1, Nat.sub_lt hcm Nat.one_pos⟩).trans ?_
  exact le_of_eq (congrArg hA.eigenvaluesInc (Fin.ext (by dsimp; omega)))

end EigenvalueHelpers

private theorem sliceHyperdet_re_bounds_succ (m : ℕ) :
    ∀ (B : Fin (m + 1) → Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ)
      (hB : ∀ l, (B l).PosSemidef),
      ((m + 1).factorial : ℝ) * ∏ l : Fin (m + 1), (hB l).isHermitian.minEigenvalue ≤
        (sliceHyperdet B).re ∧
      (sliceHyperdet B).re ≤
        ((m + 1).factorial : ℝ) * ∏ l : Fin (m + 1), (hB l).isHermitian.maxEigenvalue := by
  induction m with
  | zero =>
    intro B hB
    have h0 := (hB 0).isHermitian
    have h00 : B 0 0 0 = (h0.eigenvalues 0 : ℂ) := by
      simpa [Matrix.trace] using h0.trace_eq_sum_eigenvalues
    have hre : (sliceHyperdet B).re = h0.eigenvalues 0 := by rw [sliceHyperdet_one, h00]; simp
    rw [hre]
    simpa [Nat.factorial_one] using
      ⟨h0.minEigenvalue_le_eigenvalues 0, h0.eigenvalues_le_maxEigenvalue 0⟩
  | succ m ih =>
    intro B hB
    set h0 := (hB 0).isHermitian
    let U : Matrix (Fin (m + 1 + 1)) (Fin (m + 1 + 1)) ℂ := (h0.eigenvectorUnitary : _)
    have hUmem : U ∈ Matrix.unitaryGroup (Fin (m + 1 + 1)) ℂ := h0.eigenvectorUnitary.2
    have hU : Uᴴ * U = 1 := hUmem.1
    let d := h0.eigenvalues
    let B' := fun l ↦ Uᴴ * B l * U
    have hB' : ∀ l, (B' l).PosSemidef := fun l ↦ by
      simpa only [B', Matrix.mul_assoc] using (hB l).conjTranspose_mul_mul_same U
    have hB'0 : B' 0 = Matrix.diagonal (fun j ↦ (d j : ℂ)) := by
      have hdiag := h0.conjStarAlgAut_star_eigenvectorUnitary
      rw [Unitary.conjStarAlgAut_star_apply, star_eq_conjTranspose] at hdiag
      exact hdiag.trans (by ext i j; simp [d, diagonal_apply])
    have hslice : sliceHyperdet B =
        ∑ j : Fin (m + 2), (d j : ℂ) * sliceHyperdet (minorHypermatrix B' j) := by
      rw [← sliceHyperdet_unitary_conjTranspose_mul hUmem B]
      exact sliceHyperdet_diagonal_zero (fun j ↦ (d j : ℂ)) B' hB'0
    have hre : (sliceHyperdet B).re =
        ∑ j : Fin (m + 2), d j * (sliceHyperdet (minorHypermatrix B' j)).re := by
      rw [hslice, Complex.re_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by simp [Complex.mul_re]
    have hsubPSD : ∀ j : Fin (m + 2), ∀ l : Fin (m + 1), (minorHypermatrix B' j l).PosSemidef :=
      fun j l ↦ (hB' l.succ).submatrix j.succAbove
    have hd_nonneg : ∀ j : Fin (m + 2), 0 ≤ d j := fun j ↦ (hB 0).eigenvalues_nonneg j
    have hmin_nonneg : ∀ l : Fin (m + 2), 0 ≤ (hB l).isHermitian.minEigenvalue := fun l ↦
      (hB l).isHermitian.posSemidef_iff_minEigenvalue_nonneg.mp (hB l)
    have hmax_nonneg : ∀ l : Fin (m + 2), 0 ≤ (hB l).isHermitian.maxEigenvalue := fun l ↦
      (hmin_nonneg l).trans (hB l).isHermitian.minEigenvalue_le_maxEigenvalue
    have hmin_sub : ∀ j : Fin (m + 2), ∀ l : Fin (m + 1),
        (hB l.succ).isHermitian.minEigenvalue ≤ (hsubPSD j l).isHermitian.minEigenvalue :=
      fun j l ↦ by
        have hUeq : (hB' l.succ).isHermitian.minEigenvalue =
            (hB l.succ).isHermitian.minEigenvalue := by
          simpa [B', Matrix.mul_assoc] using
            (hB l.succ).isHermitian.minEigenvalue_conjTranspose_mul_mul_of_unitary hU
        simpa only [minorHypermatrix_apply, Fin.coe_succAboveEmb, hUeq] using
          (Interlaces.submatrix (hB' l.succ).isHermitian j.succAboveEmb).minEigenvalue_le
    have hmax_sub : ∀ j : Fin (m + 2), ∀ l : Fin (m + 1),
        (hsubPSD j l).isHermitian.maxEigenvalue ≤ (hB l.succ).isHermitian.maxEigenvalue :=
      fun j l ↦ by
        have hUeq : (hB' l.succ).isHermitian.maxEigenvalue =
            (hB l.succ).isHermitian.maxEigenvalue := by
          simpa [B', Matrix.mul_assoc] using
            (hB l.succ).isHermitian.maxEigenvalue_conjTranspose_mul_mul_of_unitary hU
        simpa only [minorHypermatrix_apply, Fin.coe_succAboveEmb, hUeq] using
          (Interlaces.submatrix (hB' l.succ).isHermitian j.succAboveEmb).maxEigenvalue_le
    have hterm_lo : ∀ j : Fin (m + 2),
        h0.minEigenvalue * (((m + 1).factorial : ℝ) *
          ∏ l : Fin (m + 1), (hB l.succ).isHermitian.minEigenvalue) ≤
        d j * (sliceHyperdet (minorHypermatrix B' j)).re := fun j ↦ by
      have hprod_le :
          ∏ l : Fin (m + 1), (hB l.succ).isHermitian.minEigenvalue ≤
            ∏ l : Fin (m + 1), (hsubPSD j l).isHermitian.minEigenvalue :=
        Finset.prod_le_prod₀ (fun l _ ↦ hmin_nonneg l.succ) (fun l _ ↦ hmin_sub j l)
      have hprod_nonneg : 0 ≤ ((m + 1).factorial : ℝ) *
          ∏ l : Fin (m + 1), (hB l.succ).isHermitian.minEigenvalue :=
        mul_nonneg (Nat.cast_nonneg _) (Finset.prod_nonneg fun l _ ↦ hmin_nonneg l.succ)
      exact mul_le_mul (h0.minEigenvalue_le_eigenvalues j)
        ((mul_le_mul_of_nonneg_left hprod_le (Nat.cast_nonneg _)).trans
          (ih (minorHypermatrix B' j) (hsubPSD j)).1) hprod_nonneg (hd_nonneg j)
    have hterm_hi : ∀ j : Fin (m + 2),
        d j * (sliceHyperdet (minorHypermatrix B' j)).re ≤
        h0.maxEigenvalue * (((m + 1).factorial : ℝ) *
          ∏ l : Fin (m + 1), (hB l.succ).isHermitian.maxEigenvalue) := fun j ↦ by
      have hprod_le :
          ∏ l : Fin (m + 1), (hsubPSD j l).isHermitian.maxEigenvalue ≤
            ∏ l : Fin (m + 1), (hB l.succ).isHermitian.maxEigenvalue :=
        Finset.prod_le_prod₀ (fun l _ ↦ (hmin_nonneg l.succ).trans ((hmin_sub j l).trans
          (hsubPSD j l).isHermitian.minEigenvalue_le_maxEigenvalue)) (fun l _ ↦ hmax_sub j l)
      have hprod_nonneg : 0 ≤ ((m + 1).factorial : ℝ) *
          ∏ l : Fin (m + 1), (hB l.succ).isHermitian.maxEigenvalue :=
        mul_nonneg (Nat.cast_nonneg _) (Finset.prod_nonneg fun l _ ↦ hmax_nonneg l.succ)
      exact (mul_le_mul_of_nonneg_left ((ih (minorHypermatrix B' j) (hsubPSD j)).2.trans
        (mul_le_mul_of_nonneg_left hprod_le (Nat.cast_nonneg _))) (hd_nonneg j)).trans
        (mul_le_mul_of_nonneg_right (h0.eigenvalues_le_maxEigenvalue j) hprod_nonneg)
    have hsum_lo :
        ((m + 2).factorial : ℝ) * ∏ l : Fin (m + 2), (hB l).isHermitian.minEigenvalue =
          ∑ _j : Fin (m + 2), h0.minEigenvalue * (((m + 1).factorial : ℝ) *
            ∏ l : Fin (m + 1), (hB l.succ).isHermitian.minEigenvalue) := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        Nat.factorial_succ, Nat.cast_mul, Fin.prod_univ_succ]; ring
    have hsum_hi :
        ((m + 2).factorial : ℝ) * ∏ l : Fin (m + 2), (hB l).isHermitian.maxEigenvalue =
          ∑ _j : Fin (m + 2), h0.maxEigenvalue * (((m + 1).factorial : ℝ) *
            ∏ l : Fin (m + 1), (hB l.succ).isHermitian.maxEigenvalue) := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        Nat.factorial_succ, Nat.cast_mul, Fin.prod_univ_succ]; ring
    rw [hre]
    exact ⟨hsum_lo ▸ Finset.sum_le_sum fun j _ ↦ hterm_lo j,
      (Finset.sum_le_sum fun j _ ↦ hterm_hi j).trans_eq hsum_hi.symm⟩

/-- **Zheng's lower spectral bound**: for `k ≥ 1` (`[NeZero k]`) and any `k`-tuple of positive
semidefinite complex matrices `B`, `k! * ∏ l, λ_min(B l) ≤ Re(sliceHyperdet B)`. -/
theorem factorial_mul_prod_minEigenvalue_le_sliceHyperdet_re {k : ℕ} [NeZero k]
    {B : Fin k → Matrix (Fin k) (Fin k) ℂ} (hB : ∀ l, (B l).PosSemidef) :
    (k.factorial : ℝ) * ∏ l : Fin k, (hB l).isHermitian.minEigenvalue ≤ (sliceHyperdet B).re := by
  cases k with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ m => exact (sliceHyperdet_re_bounds_succ m B hB).1

/-- **Zheng's upper spectral bound**: for `k ≥ 1` (`[NeZero k]`) and any `k`-tuple of positive
semidefinite complex matrices `B`, `Re(sliceHyperdet B) ≤ k! * ∏ l, λ_max(B l)`. -/
theorem sliceHyperdet_re_le_factorial_mul_prod_maxEigenvalue {k : ℕ} [NeZero k]
    {B : Fin k → Matrix (Fin k) (Fin k) ℂ} (hB : ∀ l, (B l).PosSemidef) :
    (sliceHyperdet B).re ≤ (k.factorial : ℝ) * ∏ l : Fin k, (hB l).isHermitian.maxEigenvalue := by
  cases k with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ m => exact (sliceHyperdet_re_bounds_succ m B hB).2

/-- The slice hyperdeterminant of any tuple of positive semidefinite complex matrices has
nonnegative real part (for all `k : ℕ`). -/
theorem sliceHyperdet_re_nonneg_of_posSemidef {k : ℕ}
    {B : Fin k → Matrix (Fin k) (Fin k) ℂ} (hB : ∀ l, (B l).PosSemidef) :
    0 ≤ (sliceHyperdet B).re := by
  cases k with
  | zero => simp [sliceHyperdet_zero]
  | succ m =>
    exact (mul_nonneg (Nat.cast_nonneg _) (Finset.prod_nonneg fun l _ ↦
      (hB l).isHermitian.posSemidef_iff_minEigenvalue_nonneg.mp (hB l))).trans
      (factorial_mul_prod_minEigenvalue_le_sliceHyperdet_re hB)

/-- The slice hyperdeterminant of any tuple of positive definite complex matrices has strictly
positive real part (for all `k : ℕ`). -/
theorem sliceHyperdet_re_pos_of_posDef {k : ℕ}
    {B : Fin k → Matrix (Fin k) (Fin k) ℂ} (hB : ∀ l, (B l).PosDef) :
    0 < (sliceHyperdet B).re := by
  cases k with
  | zero => simp [sliceHyperdet_zero]
  | succ m =>
    exact (mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos _))
      (Finset.prod_pos fun l _ ↦ (hB l).minEigenvalue_pos)).trans_le
      (factorial_mul_prod_minEigenvalue_le_sliceHyperdet_re fun l ↦ (hB l).posSemidef)

end ZhengSpectralBounds

/-! ### Explicit `2 × 2` Positivity Formula and Witnesses -/

section FinTwoFormulaAndWitnesses

/-- **Exact `2 × 2` slice hyperdeterminant positivity formula**: for Hermitian-parameterized
`2 × 2` matrices with entries `[1, b_l; star b_l, ‖b_l‖² + t_l]`,
`sliceHyperdet B = ((‖b₀ - b₁‖² + t₀ + t₁ : ℝ) : ℂ)`. -/
theorem sliceHyperdet_fin_two_posDef_param (b₀ b₁ : ℂ) (t₀ t₁ : ℝ) :
    let B : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ :=
      ![Matrix.of ![![1, b₀], ![star b₀, ((‖b₀‖ ^ 2 + t₀ : ℝ) : ℂ)]],
        Matrix.of ![![1, b₁], ![star b₁, ((‖b₁‖ ^ 2 + t₁ : ℝ) : ℂ)]]]
    sliceHyperdet B = ((‖b₀ - b₁‖ ^ 2 + t₀ + t₁ : ℝ) : ℂ) := by
  dsimp only
  rw [sliceHyperdet_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.of_apply, Fin.isValue]
  have hnorm : ∀ z : ℂ, ((‖z‖ ^ 2 : ℝ) : ℂ) = z * star z := fun z ↦ by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, Complex.star_def]
  rw [Complex.ofReal_add, Complex.ofReal_add, Complex.ofReal_add, Complex.ofReal_add,
    hnorm b₀, hnorm b₁, hnorm (b₀ - b₁)]
  simp only [star_sub]
  ring

/-- A `2 × 2` parameterized Hermitian matrix `![1, b; star b, ‖b‖² + t]` is positive semidefinite
whenever `0 ≤ t`. -/
theorem posSemidef_fin_two_param (b : ℂ) {t : ℝ} (ht : 0 ≤ t) :
    (Matrix.of ![![1, b], ![star b, ((‖b‖ ^ 2 + t : ℝ) : ℂ)]]).PosSemidef := by
  set M : Matrix (Fin 2) (Fin 2) ℂ :=
    Matrix.of ![![1, b], ![star b, ((‖b‖ ^ 2 + t : ℝ) : ℂ)]]
  have hH : M.IsHermitian := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [M]
  refine PosSemidef.of_dotProduct_mulVec_nonneg hH fun x ↦ ?_
  have hval : star x ⬝ᵥ M *ᵥ x =
      ((‖x 0 + b * x 1‖ ^ 2 + t * ‖x 1‖ ^ 2 : ℝ) : ℂ) := by
    have hnorm : ∀ z : ℂ, ((‖z‖ ^ 2 : ℝ) : ℂ) = star z * z := fun z ↦ by
      rw [mul_comm, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, Complex.star_def]
    simp only [dotProduct, mulVec, Fin.sum_univ_two, M, Matrix.of_apply, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, Pi.star_apply, Complex.ofReal_add,
      Complex.ofReal_mul, hnorm]
    simp only [star_add, star_mul]
    ring
  rw [hval]
  exact_mod_cast add_nonneg (sq_nonneg _) (mul_nonneg ht (sq_nonneg _))

/-- A `2 × 2` parameterized Hermitian matrix `![1, b; star b, ‖b‖² + t]` is positive definite
whenever `0 < t`. -/
theorem posDef_fin_two_param (b : ℂ) {t : ℝ} (ht : 0 < t) :
    (Matrix.of ![![1, b], ![star b, ((‖b‖ ^ 2 + t : ℝ) : ℂ)]]).PosDef := by
  set M : Matrix (Fin 2) (Fin 2) ℂ :=
    Matrix.of ![![1, b], ![star b, ((‖b‖ ^ 2 + t : ℝ) : ℂ)]]
  have hH : M.IsHermitian := (posSemidef_fin_two_param b ht.le).isHermitian
  refine hH.posDef_fin_two_iff_trace_pos_and_det_pos.mpr ?_
  have htr : M.trace = ((1 + ‖b‖ ^ 2 + t : ℝ) : ℂ) := by
    simp [M, trace_fin_two]
    ring
  have hdet : M.det = (t : ℂ) := by
    have hnorm : ((‖b‖ ^ 2 : ℝ) : ℂ) = b * star b := by
      rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, Complex.star_def]
    simp only [M, det_fin_two, Matrix.of_apply, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, Complex.ofReal_add, hnorm]
    ring
  have htr_pos : (0 : ℝ) < 1 + ‖b‖ ^ 2 + t := by positivity
  rw [htr, hdet]
  exact ⟨RCLike.ofReal_pos.mpr htr_pos, RCLike.ofReal_pos.mpr ht⟩

/-- **Equality attainment witness on `Fin 3`**: the three distinct positive-definite scalar
matrices `2I`, `3I`, `4I` satisfy `sliceHyperdet B = 144` and simultaneously attain equality in
both Zheng's lower and upper spectral bounds. -/
theorem sliceHyperdet_equality_witness_fin_three :
    let B : Fin 3 → Matrix (Fin 3) (Fin 3) ℂ :=
      fun l ↦ ((l.1 + 2 : ℝ) : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ)
    ∃ hB : ∀ l, (B l).PosDef,
      sliceHyperdet B = 144 ∧
      ((3 : ℕ).factorial : ℝ) * ∏ l : Fin 3, (hB l).isHermitian.minEigenvalue =
        (sliceHyperdet B).re ∧
      (sliceHyperdet B).re =
        ((3 : ℕ).factorial : ℝ) * ∏ l : Fin 3, (hB l).isHermitian.maxEigenvalue := by
  dsimp only
  let B : Fin 3 → Matrix (Fin 3) (Fin 3) ℂ :=
    fun l ↦ ((l.1 + 2 : ℝ) : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ)
  have hB : ∀ l : Fin 3, (B l).PosDef := fun l ↦ by
    have hpos : (0 : ℝ) < (l.1 : ℝ) + 2 := by positivity
    exact PosDef.one.smul (RCLike.ofReal_pos.mpr hpos)
  have heig : ∀ l : Fin 3, (hB l).isHermitian.minEigenvalue = (l.1 : ℝ) + 2 ∧
      (hB l).isHermitian.maxEigenvalue = (l.1 : ℝ) + 2 := fun l ↦ by
    have hdiag : B l = Matrix.diagonal (fun _ : Fin 3 ↦ (((l.1 : ℝ) + 2 : ℝ) : ℂ)) := by
      rw [← smul_one_eq_diagonal]
    have hD : (Matrix.diagonal (fun _ : Fin 3 ↦ (((l.1 : ℝ) + 2 : ℝ) : ℂ))).IsHermitian :=
      isHermitian_diagonal_iff.mpr fun _ ↦ by simp [IsSelfAdjoint]
    have hev : ∀ i : Fin 3, hD.eigenvaluesInc i = (l.1 : ℝ) + 2 :=
      fun i ↦ hD.eigenvaluesInc_diagonal (fun _ _ _ ↦ le_rfl) i
    rw [IsHermitian.minEigenvalue_congr hdiag (hB l).isHermitian hD,
      IsHermitian.maxEigenvalue_eq_eigenvaluesInc_last,
      IsHermitian.eigenvaluesInc_congr hdiag (hB l).isHermitian hD]
    exact ⟨by rw [IsHermitian.minEigenvalue_def]; exact hev 0, hev ⟨2, by decide⟩⟩
  have hslice : sliceHyperdet B = 144 := by
    rw [sliceHyperdet_smul (fun l : Fin 3 ↦ ((l.1 + 2 : ℝ) : ℂ)) (fun _ ↦ 1),
      sliceHyperdet_const, det_one, mul_one, Fin.prod_univ_three]
    norm_num
  have hmin : ∏ l : Fin 3, (hB l).isHermitian.minEigenvalue = 24 := by
    simp_rw [fun l ↦ (heig l).1, Fin.prod_univ_three]; norm_num
  have hmax : ∏ l : Fin 3, (hB l).isHermitian.maxEigenvalue = 24 := by
    simp_rw [fun l ↦ (heig l).2, Fin.prod_univ_three]; norm_num
  refine ⟨hB, hslice, ?_, ?_⟩ <;> [rw [hslice, hmin]; rw [hslice, hmax]] <;> norm_num

/-- **Strict Zheng inequality witness on `Fin 2`**: the genuine non-commuting complex
positive-definite matrices `B 0 = ![![1, 1], ![1, 2]]` and `B 1 = ![![1, I], ![-I, 2]]` satisfy
`(sliceHyperdet B).re = 4`, `(sliceHyperdet B).im = 0`, and strictly separate both Zheng spectral
bounds. -/
theorem sliceHyperdet_strict_zheng_witness_fin_two :
    let B : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ :=
      ![Matrix.of ![![1, (1 : ℂ)], ![1, 2]],
        Matrix.of ![![1, Complex.I], ![-Complex.I, 2]]]
    ∃ hB : ∀ l, (B l).PosDef,
      (sliceHyperdet B).re = 4 ∧ (sliceHyperdet B).im = 0 ∧
      ((2 : ℕ).factorial : ℝ) * ∏ l : Fin 2, (hB l).isHermitian.minEigenvalue <
        (sliceHyperdet B).re ∧
      (sliceHyperdet B).re <
        ((2 : ℕ).factorial : ℝ) * ∏ l : Fin 2, (hB l).isHermitian.maxEigenvalue := by
  dsimp only
  let B : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ :=
    ![Matrix.of ![![1, (1 : ℂ)], ![1, 2]],
      Matrix.of ![![1, Complex.I], ![-Complex.I, 2]]]
  have hB0eq :
      B 0 = Matrix.of ![![1, (1 : ℂ)], ![star (1 : ℂ), ((‖(1 : ℂ)‖ ^ 2 + 1 : ℝ) : ℂ)]] := by
    norm_num [B]
  have hB1eq : B 1 =
      Matrix.of ![![1, Complex.I], ![star Complex.I, ((‖Complex.I‖ ^ 2 + 1 : ℝ) : ℂ)]] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [B]; norm_num
  have hB : ∀ l : Fin 2, (B l).PosDef := fun l ↦ by
    fin_cases l
    · dsimp; rw [hB0eq]; exact posDef_fin_two_param 1 zero_lt_one
    · dsimp; rw [hB1eq]; exact posDef_fin_two_param Complex.I zero_lt_one
  have hval : sliceHyperdet B = 4 := by
    have hBeq : B = ![Matrix.of ![![1, (1 : ℂ)], ![star (1 : ℂ), ((‖(1 : ℂ)‖ ^ 2 + 1 : ℝ) : ℂ)]],
        Matrix.of ![![1, Complex.I], ![star Complex.I, ((‖Complex.I‖ ^ 2 + 1 : ℝ) : ℂ)]]] := by
      ext l i j
      fin_cases l <;>
        [exact congrFun (congrFun hB0eq i) j; exact congrFun (congrFun hB1eq i) j]
    rw [hBeq, sliceHyperdet_fin_two_posDef_param]
    have hns : ‖(1 : ℂ) - Complex.I‖ ^ 2 = 2 := by
      rw [← Complex.normSq_eq_norm_sq]; simp [Complex.normSq]; norm_num
    rw [hns]; norm_num
  have hbounds : ∀ l : Fin 2,
      (hB l).isHermitian.minEigenvalue < 1 ∧ 2 < (hB l).isHermitian.maxEigenvalue := fun l ↦ by
    have hH := (hB l).isHermitian
    have htr : RCLike.re (B l).trace = 3 := by
      fin_cases l <;> simp [B, trace_fin_two] <;> norm_num
    have hdt : RCLike.re (B l).det = 1 := by
      fin_cases l <;> simp [B, det_fin_two] <;> norm_num
    have hsum := hH.add_eigenvalues_fin_two; have hprod := hH.mul_eigenvalues_fin_two
    rw [htr] at hsum; rw [hdt] at hprod
    have hle := hH.minEigenvalue_le_maxEigenvalue
    have hmin_lt : hH.minEigenvalue < 1 := by nlinarith
    exact ⟨hmin_lt, by linarith⟩
  refine ⟨hB, by rw [hval]; norm_num, by rw [hval]; norm_num, ?_, ?_⟩
  · rw [hval, Fin.prod_univ_two]
    have h0lt := (hbounds 0).1
    have hmul : (hB 0).isHermitian.minEigenvalue * (hB 1).isHermitian.minEigenvalue < 1 :=
      (mul_lt_mul_of_pos_left (hbounds 1).1 (hB 0).minEigenvalue_pos).trans (by linarith)
    change ((2 : ℕ).factorial : ℝ) *
        ((hB 0).isHermitian.minEigenvalue * (hB 1).isHermitian.minEigenvalue) < (4 : ℂ).re
    norm_num; linarith
  · rw [hval, Fin.prod_univ_two]
    have hmul : 4 < (hB 0).isHermitian.maxEigenvalue * (hB 1).isHermitian.maxEigenvalue := by
      nlinarith [(hbounds 0).2, (hbounds 1).2]
    change (4 : ℂ).re < ((2 : ℕ).factorial : ℝ) *
        ((hB 0).isHermitian.maxEigenvalue * (hB 1).isHermitian.maxEigenvalue)
    norm_num; linarith

/-- **Singular positive-semidefinite witness on `Fin 2`**: the rank-1 matrices
`B 0 = ![![1, 0], ![0, 0]]` and `B 1 = ![![1, 1], ![1, 1]]` are positive semidefinite with zero
determinant and `minEigenvalue = 0`, yet satisfy `(sliceHyperdet B).re = 1 > 0`. -/
theorem sliceHyperdet_singular_psd_pos_witness_fin_two :
    let B : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ :=
      ![Matrix.of ![![1, (0 : ℂ)], ![0, 0]],
        Matrix.of ![![1, (1 : ℂ)], ![1, 1]]]
    ∃ hB : ∀ l, (B l).PosSemidef,
      (∀ l, ¬ (B l).PosDef) ∧
      (∀ l, (hB l).isHermitian.minEigenvalue = 0) ∧
      (sliceHyperdet B).re = 1 := by
  dsimp only
  let B : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ :=
    ![Matrix.of ![![1, (0 : ℂ)], ![0, 0]], Matrix.of ![![1, (1 : ℂ)], ![1, 1]]]
  have hB0eq :
      B 0 = Matrix.of ![![1, (0 : ℂ)], ![star (0 : ℂ), ((‖(0 : ℂ)‖ ^ 2 + 0 : ℝ) : ℂ)]] := by
    norm_num [B]
  have hB1eq :
      B 1 = Matrix.of ![![1, (1 : ℂ)], ![star (1 : ℂ), ((‖(1 : ℂ)‖ ^ 2 + 0 : ℝ) : ℂ)]] := by
    norm_num [B]
  have hB : ∀ l : Fin 2, (B l).PosSemidef := fun l ↦ by
    fin_cases l
    · dsimp; rw [hB0eq]; exact posSemidef_fin_two_param 0 le_rfl
    · dsimp; rw [hB1eq]; exact posSemidef_fin_two_param 1 le_rfl
  have hdet0 : ∀ l : Fin 2, (B l).det = 0 := fun l ↦ by fin_cases l <;> simp [B, det_fin_two]
  have hmin0 : ∀ l : Fin 2, (hB l).isHermitian.minEigenvalue = 0 := fun l ↦ by
    have hH := (hB l).isHermitian
    have hprod := hH.mul_eigenvalues_fin_two; have hsum := hH.add_eigenvalues_fin_two
    have htrpos : 0 < RCLike.re (B l).trace := by fin_cases l <;> simp [B, trace_fin_two]
    rw [hdet0 l, map_zero] at hprod
    have h0le := hH.posSemidef_iff_minEigenvalue_nonneg.mp (hB l)
    have hle := hH.minEigenvalue_le_maxEigenvalue
    nlinarith
  have hval : sliceHyperdet B = 1 := by
    have hBeq : B = ![Matrix.of ![![1, (0 : ℂ)], ![star (0 : ℂ), ((‖(0 : ℂ)‖ ^ 2 + 0 : ℝ) : ℂ)]],
        Matrix.of ![![1, (1 : ℂ)], ![star (1 : ℂ), ((‖(1 : ℂ)‖ ^ 2 + 0 : ℝ) : ℂ)]]] := by
      ext l i j
      fin_cases l <;>
        [exact congrFun (congrFun hB0eq i) j; exact congrFun (congrFun hB1eq i) j]
    rw [hBeq, sliceHyperdet_fin_two_posDef_param]; norm_num
  exact ⟨hB, fun l hpd ↦ (hpd.det_pos).ne' (hdet0 l), hmin0, by rw [hval]; norm_num⟩

/-- **Indefinite negative hyperdeterminant witness on `Fin 2`**: dropping positive
semidefiniteness on a single Hermitian slice (`B 0 = diagonal ![1, -3]`, `B 1 = 1`) yields
`sliceHyperdet B = -2 < 0`. -/
theorem sliceHyperdet_indefinite_negative_witness_fin_two :
    let B : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ :=
      ![Matrix.diagonal ![1, -3], 1]
    (∀ l, (B l).IsHermitian) ∧ ¬ (B 0).PosSemidef ∧ (B 1).PosDef ∧
      (sliceHyperdet B).re = -2 ∧ (sliceHyperdet B).re < 0 := by
  dsimp only
  let B : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ := ![Matrix.diagonal ![1, -3], 1]
  have hH : ∀ l : Fin 2, (B l).IsHermitian := fun l ↦ by
    fin_cases l
    · exact isHermitian_diagonal_iff.mpr fun i ↦ by fin_cases i <;> simp [IsSelfAdjoint]
    · exact isHermitian_one
  have hnotPSD : ¬ (B 0).PosSemidef := fun hpsd ↦ by
    have hdiag := hpsd.diag_nonneg (i := (1 : Fin 2))
    simp only [B, Matrix.cons_val_zero, diagonal_apply_eq, Matrix.cons_val_one,
      Matrix.cons_val_fin_one] at hdiag
    have hle : (0 : ℝ) ≤ (-3 : ℂ).re := (RCLike.nonneg_iff.mp hdiag).1; norm_num at hle
  have hval : sliceHyperdet B = -2 := by rw [sliceHyperdet_two]; simp [B]; norm_num
  exact ⟨hH, hnotPSD, PosDef.one, by rw [hval]; norm_num, by rw [hval]; norm_num⟩

/-- **Indefinite Zheng-violation witness on `Fin 2`**: for `B 0 = diagonal ![-4, 1]` and
`B 1 = diagonal ![1, -4]`, both matrices are Hermitian and non-PSD, and `(sliceHyperdet B).re = 17`
simultaneously violates both Zheng's lower bound (`32 ≤ 17` false) and upper bound
(`17 ≤ 2` false). -/
theorem sliceHyperdet_indefinite_violates_zheng_witness_fin_two :
    let B : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ :=
      ![Matrix.diagonal ![(-4 : ℂ), 1], Matrix.diagonal ![(1 : ℂ), -4]]
    ∃ hH : ∀ l, (B l).IsHermitian,
      (∀ l, ¬ (B l).PosSemidef) ∧
      (sliceHyperdet B).re = 17 ∧
      (sliceHyperdet B).re <
        ((2 : ℕ).factorial : ℝ) * ∏ l : Fin 2, (hH l).minEigenvalue ∧
      ((2 : ℕ).factorial : ℝ) * ∏ l : Fin 2, (hH l).maxEigenvalue <
        (sliceHyperdet B).re := by
  dsimp only
  let B : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ :=
    ![Matrix.diagonal ![(-4 : ℂ), 1], Matrix.diagonal ![(1 : ℂ), -4]]
  have hH : ∀ l : Fin 2, (B l).IsHermitian := fun l ↦ by
    fin_cases l <;> exact isHermitian_diagonal_iff.mpr fun i ↦ by
      fin_cases i <;> simp [IsSelfAdjoint]
  have hnotPSD : ∀ l : Fin 2, ¬ (B l).PosSemidef := fun l hpsd ↦ by
    fin_cases l
    · have h0 := hpsd.diag_nonneg (i := (0 : Fin 2))
      dsimp [B] at h0; rw [diagonal_apply_eq] at h0
      have hle : (0 : ℝ) ≤ (-4 : ℂ).re := (RCLike.nonneg_iff.mp h0).1; norm_num at hle
    · have h1 := hpsd.diag_nonneg (i := (1 : Fin 2))
      dsimp [B] at h1; rw [diagonal_apply_eq] at h1
      have hle : (0 : ℝ) ≤ (-4 : ℂ).re := (RCLike.nonneg_iff.mp h1).1; norm_num at hle
  have heig : ∀ l : Fin 2, (hH l).minEigenvalue = -4 ∧ (hH l).maxEigenvalue = 1 := fun l ↦ by
    have hsum := (hH l).add_eigenvalues_fin_two; have hprod := (hH l).mul_eigenvalues_fin_two
    have htr : RCLike.re (B l).trace = -3 := by fin_cases l <;> simp [B] <;> norm_num
    have hdt : RCLike.re (B l).det = -4 := by fin_cases l <;> simp [B]
    rw [htr] at hsum; rw [hdt] at hprod
    have hle := (hH l).minEigenvalue_le_maxEigenvalue
    exact ⟨by nlinarith, by nlinarith⟩
  have hval : sliceHyperdet B = 17 := by rw [sliceHyperdet_two]; simp [B]; norm_num
  refine ⟨hH, hnotPSD, by rw [hval]; norm_num, ?_, ?_⟩
  · rw [hval, Fin.prod_univ_two, (heig 0).1, (heig 1).1]; norm_num
  · rw [hval, Fin.prod_univ_two, (heig 0).2, (heig 1).2]; norm_num

end FinTwoFormulaAndWitnesses

end Matrix
