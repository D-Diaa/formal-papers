module

public import PaperLib.NumericalAnalysis.Multigrid.Circulant.NotaySaddlePoint
public import PaperLib.NumericalAnalysis.Multigrid.Circulant.TrigVanishingOrder

/-!
# Circulant Two-Grid Approximation Property: Nonsingular and Deflated Regimes

Two-grid approximation bounds for Hermitian spectral circulants in both nonsingular and
zero-frequency deflated regimes:

1. **Zero-mode deflation operator (`PaperLib.Matrix.zeroModeDeflation`)**: the `n × (n - 1)` matrix
   formed by the non-zero-mode columns of `(posDFTMatrix n)ᴴ`, satisfying isometric orthogonality
   and full column rank.
2. **Nonsingular circulant two-grid approximation
   (`PaperLib.Matrix.satisfiesWeightedApproxProp_circulant_*`,
   `PaperLib.Matrix.satisfiesDiagApproxProp_circulant_*`)**: harmonic $2 \times 2$ alias-pair block
   bounds and punctured-supremum bounds holding even when an isolated zero `θ₀` coincides with a
   Fourier grid node.
3. **Zero-frequency deflated circulant and prolongation operators
   (`PaperLib.Matrix.deflatedCirculant`, `PaperLib.Matrix.deflatedProlongation`)**: exact
   diagonalization in the non-zero Fourier basis, positive definiteness, sparse Fourier-mode
   entries, right and left deflation intertwining, Petrov–Galerkin coarse closure, full column
   rank, and deflated two-grid approximation theorems
   (`PaperLib.Matrix.satisfiesWeightedApproxProp_deflatedCirculant`,
   `PaperLib.Matrix.satisfiesWeightedApproxProp_deflatedCirculant_of_limsup_lt_top`).

## Main definitions

- `PaperLib.Matrix.zeroModeDeflation`
- `PaperLib.Matrix.deflatedCirculant`
- `PaperLib.Matrix.deflatedProlongation`

## Main results

- `PaperLib.Matrix.conjTranspose_zeroModeDeflation_mul_self`,
  `PaperLib.Matrix.injective_mulVec_zeroModeDeflation`.
- `PaperLib.Matrix.satisfiesWeightedApproxProp_circulant_of_block_bound`,
  `PaperLib.Matrix.satisfiesDiagApproxProp_circulant_of_block_bound`,
  `PaperLib.Matrix.satisfiesWeightedApproxProp_circulant_of_limsup_lt_top`,
  `PaperLib.Matrix.satisfiesDiagApproxProp_circulant_of_limsup_lt_top`.
- `PaperLib.Matrix.deflatedCirculant_eq_diagonal`, `PaperLib.Matrix.posDef_deflatedCirculant`,
  `PaperLib.Matrix.deflatedProlongation_apply`,
  `PaperLib.Matrix.circulantProlongation_mul_zeroModeDeflation`,
  `PaperLib.Matrix.conjTranspose_zeroModeDeflation_mul_circulantProlongation`,
  `PaperLib.Matrix.petrovGalerkin_deflatedCirculant`,
  `PaperLib.Matrix.injective_mulVec_deflatedProlongation`,
  `PaperLib.Matrix.satisfiesWeightedApproxProp_deflatedCirculant`,
  `PaperLib.Matrix.satisfiesWeightedApproxProp_deflatedCirculant_of_limsup_lt_top`.

## References

- S. Serra-Capizzano and C. Tablino-Possio, *Multigrid Methods for Multilevel Circulant Matrices*,
  SIAM J. Sci. Comput. (2004), DOI `10.1137/s1064827501388509`.
- Y. Notay, *A New Analysis of Block Preconditioners for Saddle Point Problems*,
  SIAM J. Matrix Anal. Appl. (2014), DOI `10.1137/130911962`.
- Y. Saad, *Iterative Methods for Sparse Linear Systems*, 2nd ed., SIAM, 2003,
  DOI `10.1137/1.9780898718003`.
- A. Greenbaum, *Iterative Methods for Solving Linear Systems*, Frontiers in Applied Mathematics 17,
  SIAM, 1997, DOI `10.1137/1.9781611970937`.
-/

public section

open scoped BigOperators Matrix ComplexOrder

namespace PaperLib

local instance instFactTwoPiPosTwoGridApprox : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

namespace Matrix

open _root_.Matrix

/-! ### 1. Zero-mode deflation and two-dimensional harmonic block bounds -/

/-- The `n × (n - 1)` zero-frequency deflation matrix `Q_n` formed by the non-zero-mode columns of
`(posDFTMatrix n)ᴴ`. -/
noncomputable def zeroModeDeflation (n : ℕ) :
    Matrix (Fin n) {j : Fin n // j.val ≠ 0} ℂ :=
  Matrix.of fun r j ↦ (posDFTMatrix n)ᴴ r j.1

theorem zeroModeDeflation_def (n : ℕ) :
    zeroModeDeflation n = Matrix.of fun r j ↦ (posDFTMatrix n)ᴴ r j.1 := by rfl

@[simp, grind =] theorem zeroModeDeflation_apply (n : ℕ) (r : Fin n)
    (j : {j : Fin n // j.val ≠ 0}) :
    zeroModeDeflation n r j = (posDFTMatrix n)ᴴ r j.1 := by rfl

/-- The columns of `zeroModeDeflation n` are orthonormal when `n ≠ 0`:
`(zeroModeDeflation n)ᴴ * zeroModeDeflation n = 1`. -/
theorem conjTranspose_zeroModeDeflation_mul_self (n : ℕ) [NeZero n] :
    (zeroModeDeflation n)ᴴ * zeroModeDeflation n = 1 := by
  ext i k
  rw [Matrix.mul_apply]
  have hsum : ∑ r : Fin n, ((zeroModeDeflation n)ᴴ i r * zeroModeDeflation n r k) =
      (posDFTMatrix n * (posDFTMatrix n)ᴴ) i.1 k.1 := by
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    simp [conjTranspose_apply]
  rw [hsum, posDFTMatrix_mul_conjTranspose_self, Matrix.one_apply, Matrix.one_apply]
  simp only [Subtype.ext_iff]

/-- `zeroModeDeflation n` has full column rank when `n ≠ 0` (`mulVec` is injective). -/
theorem injective_mulVec_zeroModeDeflation (n : ℕ) [NeZero n] :
    Function.Injective (zeroModeDeflation n).mulVec := by
  intro u v huv
  calc u = 1 *ᵥ u := (one_mulVec u).symm
    _ = ((zeroModeDeflation n)ᴴ * zeroModeDeflation n) *ᵥ u := by
          rw [conjTranspose_zeroModeDeflation_mul_self]
    _ = (zeroModeDeflation n)ᴴ *ᵥ (zeroModeDeflation n *ᵥ u) := (mulVec_mulVec _ _ _).symm
    _ = (zeroModeDeflation n)ᴴ *ᵥ (zeroModeDeflation n *ᵥ v) := by rw [huv]
    _ = ((zeroModeDeflation n)ᴴ * zeroModeDeflation n) *ᵥ v := mulVec_mulVec _ _ _
    _ = 1 *ᵥ v := by rw [conjTranspose_zeroModeDeflation_mul_self]
    _ = v := one_mulVec v

private lemma sum_fin_two_mul' {α : Type*} [AddCommMonoid α] (m : ℕ) (F : Fin (2 * m) → α) :
    ∑ j : Fin (2 * m), F j =
      ∑ ℓ : Fin m, (F ⟨ℓ.val, by omega⟩ + F ⟨ℓ.val + m, by omega⟩) := by
  have heq : 2 * m = m + m := Nat.two_mul m
  calc ∑ j : Fin (2 * m), F j
      = ∑ j : Fin (m + m), F (finCongr heq.symm j) := (Equiv.sum_comp (finCongr heq.symm) F).symm
    _ = (∑ ℓ : Fin m, F (finCongr heq.symm (Fin.castAdd m ℓ))) +
          ∑ ℓ : Fin m, F (finCongr heq.symm (Fin.natAdd m ℓ)) := Fin.sum_univ_add _
    _ = ∑ ℓ : Fin m, (F ⟨ℓ.val, by omega⟩ + F ⟨ℓ.val + m, by omega⟩) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun ℓ _ ↦ congrArg₂ (· + ·) ?_ ?_
        · exact congrArg F (Fin.ext (by simp))
        · exact congrArg F (Fin.ext (by simp [Nat.add_comm]))

private lemma re_dotProduct_self_eq_sum_norm_sq {I : Type*} [Fintype I] (x : I → ℂ) :
    (star x ⬝ᵥ x).re = ∑ i : I, ‖x i‖ ^ 2 := by
  rw [dotProduct, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hmul : star (x i) * x i = ((‖x i‖ ^ 2 : ℝ) : ℂ) := by
    rw [RCLike.star_def, Complex.conj_mul', ← Complex.ofReal_pow]
  change (star (x i) * x i).re = ‖x i‖ ^ 2
  rw [hmul, Complex.ofReal_re]

private lemma re_dotProduct_self_posDFTMatrix (n : ℕ) [NeZero n] (x : Fin n → ℂ) :
    (star x ⬝ᵥ x).re = ∑ j : Fin n, ‖(posDFTMatrix n *ᵥ x) j‖ ^ 2 := by
  have hunit : star (posDFTMatrix n *ᵥ x) ⬝ᵥ (posDFTMatrix n *ᵥ x) = star x ⬝ᵥ x := by
    rw [star_mulVec, dotProduct_mulVec, vecMul_vecMul, posDFTMatrix_conjTranspose_mul_self,
      vecMul_one]
  rw [← hunit, re_dotProduct_self_eq_sum_norm_sq]

private lemma re_dotProduct_spectralCirculant (n : ℕ)
    (f : C(AddCircle (2 * Real.pi), ℂ)) (u : Fin n → ℂ) :
    (star u ⬝ᵥ (spectralCirculant n f *ᵥ u)).re =
      ∑ j : Fin n, (f (AddCircle.fourierGridNode n j)).re * ‖(posDFTMatrix n *ᵥ u) j‖ ^ 2 := by
  set u_hat := posDFTMatrix n *ᵥ u
  have hquad : star u ⬝ᵥ (spectralCirculant n f *ᵥ u) =
      star u_hat ⬝ᵥ (diagonal (fun j ↦ f (AddCircle.fourierGridNode n j)) *ᵥ u_hat) := by
    rw [spectralCirculant_def, ← mulVec_mulVec, ← mulVec_mulVec]
    change star u ⬝ᵥ ((posDFTMatrix n)ᴴ *ᵥ (diagonal _ *ᵥ u_hat)) = _
    rw [dotProduct_mulVec, ← star_mulVec]
  rw [hquad, dotProduct, Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [mulVec_diagonal]
  have hmul : star (u_hat j) * (f (AddCircle.fourierGridNode n j) * u_hat j) =
      f (AddCircle.fourierGridNode n j) * ((‖u_hat j‖ ^ 2 : ℝ) : ℂ) := by
    calc star (u_hat j) * (f (AddCircle.fourierGridNode n j) * u_hat j)
        = f (AddCircle.fourierGridNode n j) * (star (u_hat j) * u_hat j) := by ring
      _ = f (AddCircle.fourierGridNode n j) * ((‖u_hat j‖ ^ 2 : ℝ) : ℂ) := by
            rw [RCLike.star_def, Complex.conj_mul', ← Complex.ofReal_pow]
  change (star (u_hat j) * (f (AddCircle.fourierGridNode n j) * u_hat j)).re = _
  rw [hmul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]

private lemma two_dim_proj_residual_eq {a b : ℂ} (hD : 0 < ‖a‖ ^ 2 + ‖b‖ ^ 2) (z₀ z₁ : ℂ) :
    let w := (star a * z₀ + star b * z₁) / ((‖a‖ ^ 2 + ‖b‖ ^ 2 : ℝ) : ℂ)
    ‖z₀ - a * w‖ ^ 2 + ‖z₁ - b * w‖ ^ 2 =
      ‖b * z₀ - a * z₁‖ ^ 2 / (‖a‖ ^ 2 + ‖b‖ ^ 2) := by
  set D : ℝ := ‖a‖ ^ 2 + ‖b‖ ^ 2
  have hD_ne : (D : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hD.ne'
  have ha_sq : a * star a = ((‖a‖ ^ 2 : ℝ) : ℂ) := by
    rw [mul_comm, RCLike.star_def, Complex.conj_mul', ← Complex.ofReal_pow]
  have hb_sq : b * star b = ((‖b‖ ^ 2 : ℝ) : ℂ) := by
    rw [mul_comm, RCLike.star_def, Complex.conj_mul', ← Complex.ofReal_pow]
  have hD_coe : (D : ℂ) = a * star a + b * star b := by
    rw [ha_sq, hb_sq, ← Complex.ofReal_add]
  intro w
  have hr₀ : z₀ - a * w = star b * (b * z₀ - a * z₁) / (D : ℂ) := by
    dsimp only [w]
    rw [eq_div_iff hD_ne, sub_mul, mul_assoc a, div_mul_cancel₀ _ hD_ne, hD_coe]; ring
  have hr₁ : z₁ - b * w = -(star a * (b * z₀ - a * z₁)) / (D : ℂ) := by
    dsimp only [w]
    rw [eq_div_iff hD_ne, sub_mul, mul_assoc b, div_mul_cancel₀ _ hD_ne, hD_coe]; ring
  rw [hr₀, hr₁, norm_div, norm_div, norm_neg, norm_mul, norm_mul, norm_star, norm_star,
    Complex.norm_real, Real.norm_of_nonneg hD.le, div_pow, div_pow, mul_pow, mul_pow]
  have hadd : (‖b‖ ^ 2 * ‖b * z₀ - a * z₁‖ ^ 2) / D ^ 2 +
      (‖a‖ ^ 2 * ‖b * z₀ - a * z₁‖ ^ 2) / D ^ 2 =
      (D * ‖b * z₀ - a * z₁‖ ^ 2) / D ^ 2 := by
    dsimp only [D]; ring
  rw [hadd]
  field_simp [hD.ne']

private lemma two_dim_block_bound_nonsing {a b : ℂ} {f₀ f₁ c_f κ : ℝ}
    (hD : 0 < ‖a‖ ^ 2 + ‖b‖ ^ 2) (hf₀ : 0 < f₀) (hf₁ : 0 < f₁) (hc : 0 < c_f)
    (hκ : c_f / (‖a‖ ^ 2 + ‖b‖ ^ 2) * (‖b‖ ^ 2 / f₀ + ‖a‖ ^ 2 / f₁) ≤ κ) (z₀ z₁ : ℂ) :
    let w := (star a * z₀ + star b * z₁) / ((‖a‖ ^ 2 + ‖b‖ ^ 2 : ℝ) : ℂ)
    c_f * (‖z₀ - a * w‖ ^ 2 + ‖z₁ - b * w‖ ^ 2) ≤
      κ * (f₀ * ‖z₀‖ ^ 2 + f₁ * ‖z₁‖ ^ 2) := by
  intro w
  rw [two_dim_proj_residual_eq hD z₀ z₁]
  have htri : ‖b * z₀ - a * z₁‖ ^ 2 ≤ (‖b‖ * ‖z₀‖ + ‖a‖ * ‖z₁‖) ^ 2 := by
    have h1 : ‖b * z₀ - a * z₁‖ ≤ ‖b‖ * ‖z₀‖ + ‖a‖ * ‖z₁‖ :=
      (norm_sub_le _ _).trans (by rw [norm_mul, norm_mul])
    exact pow_le_pow_left₀ (norm_nonneg _) h1 2
  have hcs : (‖b‖ * ‖z₀‖ + ‖a‖ * ‖z₁‖) ^ 2 ≤
      (‖b‖ ^ 2 / f₀ + ‖a‖ ^ 2 / f₁) * (f₀ * ‖z₀‖ ^ 2 + f₁ * ‖z₁‖ ^ 2) := by
    have hmul_pos : 0 < f₀ * f₁ := mul_pos hf₀ hf₁
    refine le_of_mul_le_mul_left ?_ hmul_pos
    have hrhs : f₀ * f₁ * ((‖b‖ ^ 2 / f₀ + ‖a‖ ^ 2 / f₁) * (f₀ * ‖z₀‖ ^ 2 + f₁ * ‖z₁‖ ^ 2)) =
        f₀ * f₁ * (‖b‖ * ‖z₀‖ + ‖a‖ * ‖z₁‖) ^ 2 +
          (‖b‖ * f₁ * ‖z₁‖ - ‖a‖ * f₀ * ‖z₀‖) ^ 2 := by
      field_simp [hf₀.ne', hf₁.ne']; ring
    rw [hrhs]
    linarith [sq_nonneg (‖b‖ * f₁ * ‖z₁‖ - ‖a‖ * f₀ * ‖z₀‖)]
  have hE_nonneg : 0 ≤ f₀ * ‖z₀‖ ^ 2 + f₁ * ‖z₁‖ ^ 2 :=
    add_nonneg (mul_nonneg hf₀.le (sq_nonneg _)) (mul_nonneg hf₁.le (sq_nonneg _))
  calc c_f * (‖b * z₀ - a * z₁‖ ^ 2 / (‖a‖ ^ 2 + ‖b‖ ^ 2))
      = (c_f / (‖a‖ ^ 2 + ‖b‖ ^ 2)) * ‖b * z₀ - a * z₁‖ ^ 2 := by ring
    _ ≤ (c_f / (‖a‖ ^ 2 + ‖b‖ ^ 2)) *
          ((‖b‖ ^ 2 / f₀ + ‖a‖ ^ 2 / f₁) * (f₀ * ‖z₀‖ ^ 2 + f₁ * ‖z₁‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left (htri.trans hcs) (div_nonneg hc.le hD.le)
    _ = (c_f / (‖a‖ ^ 2 + ‖b‖ ^ 2) * (‖b‖ ^ 2 / f₀ + ‖a‖ ^ 2 / f₁)) *
          (f₀ * ‖z₀‖ ^ 2 + f₁ * ‖z₁‖ ^ 2) := by ring
    _ ≤ κ * (f₀ * ‖z₀‖ ^ 2 + f₁ * ‖z₁‖ ^ 2) :=
          mul_le_mul_of_nonneg_right hκ hE_nonneg

/-! ### 2. Circulant two-grid approximation in the nonsingular regime -/

/-- **Harmonic block-bound criterion for the circulant two-grid approximation property**: if every
alias pair `(ϑ_ℓ, ϑ_ℓ + π)` (`0 ≤ ℓ < m`) satisfies the $2 \times 2$ block bound `≤ κ`, then
`(spectralCirculant (2 * m) f, circulantProlongation m p)` satisfies the `((c_f : ℂ) • 1)`-weighted
two-grid approximation property with constant `κ`. -/
theorem satisfiesWeightedApproxProp_circulant_of_block_bound (m : ℕ) [NeZero m]
    {f p : C(AddCircle (2 * Real.pi), ℂ)} {c_f κ : ℝ}
    (hf_im : ∀ θ, (f θ).im = 0)
    (hf_pos : ∀ j : Fin (2 * m), 0 < (f (AddCircle.fourierGridNode (2 * m) j)).re)
    (hp : ∀ θ, 0 < ‖p θ‖ ^ 2 + ‖p (θ + (Real.pi : AddCircle (2 * Real.pi)))‖ ^ 2)
    (hc : 0 < c_f)
    (hκ : ∀ ℓ : Fin m,
      let ϑ := AddCircle.fourierGridNode (2 * m) ⟨ℓ.val, by omega⟩
      c_f / (‖p ϑ‖ ^ 2 + ‖p (ϑ + (Real.pi : AddCircle (2 * Real.pi)))‖ ^ 2) *
        (‖p (ϑ + (Real.pi : AddCircle (2 * Real.pi)))‖ ^ 2 / (f ϑ).re +
          ‖p ϑ‖ ^ 2 / (f (ϑ + (Real.pi : AddCircle (2 * Real.pi)))).re) ≤ κ) :
    SatisfiesWeightedApproxProp (spectralCirculant (2 * m) f)
      ((c_f : ℂ) • 1) (circulantProlongation m p) κ := by
  have _ : NeZero (2 * m) := ⟨by have := NeZero.pos m; omega⟩
  have _ := hf_im
  rw [satisfiesWeightedApproxProp_smul_one_iff]
  intro u
  let u_hat : Fin (2 * m) → ℂ := posDFTMatrix (2 * m) *ᵥ u
  let w : Fin m → ℂ := fun ℓ ↦
    let ϑ := AddCircle.fourierGridNode (2 * m) ⟨ℓ.val, by omega⟩
    let a := p ϑ
    let b := p (ϑ + (Real.pi : AddCircle (2 * Real.pi)))
    (star a * u_hat ⟨ℓ.val, by omega⟩ + star b * u_hat ⟨ℓ.val + m, by omega⟩) /
      ((‖a‖ ^ 2 + ‖b‖ ^ 2 : ℝ) : ℂ)
  let v_hat : Fin m → ℂ := fun ℓ ↦ (Real.sqrt 2 : ℂ) * w ℓ
  refine ⟨(posDFTMatrix m)ᴴ *ᵥ v_hat, ?_⟩
  have hres_dft (j : Fin (2 * m)) :
      (posDFTMatrix (2 * m) *ᵥ (u - circulantProlongation m p *ᵥ ((posDFTMatrix m)ᴴ *ᵥ v_hat))) j =
        u_hat j - p (AddCircle.fourierGridNode (2 * m) j) *
          w ⟨j.val % m, Nat.mod_lt _ (NeZero.pos m)⟩ := by
    rw [mulVec_sub, Pi.sub_apply]
    congr 1
    have hmul : posDFTMatrix (2 * m) *ᵥ
        (circulantProlongation m p *ᵥ ((posDFTMatrix m)ᴴ *ᵥ v_hat)) =
        (posDFTMatrix (2 * m) * circulantProlongation m p * (posDFTMatrix m)ᴴ) *ᵥ v_hat := by
      simp only [mulVec_mulVec, Matrix.mul_assoc]
    rw [hmul, mulVec, dotProduct]
    rw [Finset.sum_eq_single ⟨j.val % m, Nat.mod_lt _ (NeZero.pos m)⟩]
    · rw [posDFTMatrix_mul_circulantProlongation_mul_conjTranspose]
      simp only [↓reduceIte, v_hat]
      have hsq2 : (Real.sqrt 2 : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr zero_lt_two)
      field_simp [hsq2]
    · intro ℓ _ hne
      rw [posDFTMatrix_mul_circulantProlongation_mul_conjTranspose]
      have hmod_ne : j.val % m ≠ ℓ.val := fun h ↦ hne (Fin.ext h.symm)
      simp [hmod_ne]
    · exact fun h ↦ absurd (Finset.mem_univ _) h
  rw [re_dotProduct_self_posDFTMatrix (2 * m), re_dotProduct_spectralCirculant (2 * m)]
  simp only [hres_dft]
  rw [sum_fin_two_mul', sum_fin_two_mul', Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun ℓ _ ↦ ?_
  have hmod₀ : (⟨ℓ.val % m, Nat.mod_lt _ (NeZero.pos m)⟩ : Fin m) = ℓ :=
    Fin.ext (Nat.mod_eq_of_lt ℓ.isLt)
  have hmod₁ : (⟨(ℓ.val + m) % m, Nat.mod_lt _ (NeZero.pos m)⟩ : Fin m) = ℓ :=
    Fin.ext (by dsimp; rw [Nat.add_mod_right, Nat.mod_eq_of_lt ℓ.isLt])
  rw [hmod₀, hmod₁, AddCircle.fourierGridNode_two_mul_add]
  have hf₁ : 0 < (f (AddCircle.fourierGridNode (2 * m) ⟨ℓ.val, by omega⟩ +
      (Real.pi : AddCircle (2 * Real.pi)))).re := by
    rw [← AddCircle.fourierGridNode_two_mul_add]; exact hf_pos ⟨ℓ.val + m, by omega⟩
  exact two_dim_block_bound_nonsing
    (hp (AddCircle.fourierGridNode (2 * m) ⟨ℓ.val, by omega⟩))
    (hf_pos ⟨ℓ.val, by omega⟩) hf₁ hc (hκ ℓ)
    (u_hat ⟨ℓ.val, by omega⟩) (u_hat ⟨ℓ.val + m, by omega⟩)

/-- **Diagonal two-grid approximation property for nonsingular spectral circulants**: specialization
of `PaperLib.Matrix.satisfiesWeightedApproxProp_circulant_of_block_bound` when
`(spectralCirculant (2 * m) f).diagPart = (c_f : ℂ) • 1`. -/
theorem satisfiesDiagApproxProp_circulant_of_block_bound (m : ℕ) [NeZero m]
    {f p : C(AddCircle (2 * Real.pi), ℂ)} {c_f κ : ℝ}
    (hf_im : ∀ θ, (f θ).im = 0)
    (hf_pos : ∀ j : Fin (2 * m), 0 < (f (AddCircle.fourierGridNode (2 * m) j)).re)
    (hp : ∀ θ, 0 < ‖p θ‖ ^ 2 + ‖p (θ + (Real.pi : AddCircle (2 * Real.pi)))‖ ^ 2)
    (hc : 0 < c_f)
    (hdiag : (spectralCirculant (2 * m) f).diagPart = (c_f : ℂ) • 1)
    (hκ : ∀ ℓ : Fin m,
      let ϑ := AddCircle.fourierGridNode (2 * m) ⟨ℓ.val, by omega⟩
      c_f / (‖p ϑ‖ ^ 2 + ‖p (ϑ + (Real.pi : AddCircle (2 * Real.pi)))‖ ^ 2) *
        (‖p (ϑ + (Real.pi : AddCircle (2 * Real.pi)))‖ ^ 2 / (f ϑ).re +
          ‖p ϑ‖ ^ 2 / (f (ϑ + (Real.pi : AddCircle (2 * Real.pi)))).re) ≤ κ) :
    SatisfiesDiagApproxProp (spectralCirculant (2 * m) f) (circulantProlongation m p) κ := by
  rw [satisfiesDiagApproxProp_iff_of_diagPart_eq hdiag]
  exact satisfiesWeightedApproxProp_circulant_of_block_bound m hf_im hf_pos hp hc hκ

private lemma punctured_sup_properties {f p : C(AddCircle (2 * Real.pi), ℂ)}
    {θ₀ : AddCircle (2 * Real.pi)}
    (hf_pos : ∀ θ ≠ θ₀, 0 < (f θ).re)
    (hp : ∀ θ, 0 < ‖p θ‖ ^ 2 + ‖p (θ + (Real.pi : AddCircle (2 * Real.pi)))‖ ^ 2)
    (hlim : Filter.limsup
      (fun θ : AddCircle (2 * Real.pi) ↦
        ((‖p (θ + (Real.pi : AddCircle (2 * Real.pi)))‖ ^ 2 / (f θ).re : ℝ) : EReal))
      (nhdsWithin θ₀ {θ₀}ᶜ) < ⊤) :
    let M := sSup ((fun θ : AddCircle (2 * Real.pi) ↦
      ‖p (θ + (Real.pi : AddCircle (2 * Real.pi)))‖ ^ 2 / (f θ).re) '' {θ | θ ≠ θ₀})
    let S := sSup ((fun θ : AddCircle (2 * Real.pi) ↦
      (‖p θ‖ ^ 2 + ‖p (θ + (Real.pi : AddCircle (2 * Real.pi)))‖ ^ 2)⁻¹) '' Set.univ)
    0 ≤ M ∧ 0 < S ∧
      (∀ θ ≠ θ₀, ‖p (θ + (Real.pi : AddCircle (2 * Real.pi)))‖ ^ 2 / (f θ).re ≤ M) ∧
      (∀ θ, (‖p θ‖ ^ 2 + ‖p (θ + (Real.pi : AddCircle (2 * Real.pi)))‖ ^ 2)⁻¹ ≤ S) := by
  have hcont_M : ContinuousOn
      (fun θ : AddCircle (2 * Real.pi) ↦
        ‖p (θ + (Real.pi : AddCircle (2 * Real.pi)))‖ ^ 2 / (f θ).re) {θ₀}ᶜ := by
    refine ContinuousOn.div ?_ ?_ fun θ hθ ↦ (hf_pos θ hθ).ne'
    · exact (Continuous.comp continuous_norm
        (p.continuous.comp (continuous_id.add continuous_const))).pow 2 |>.continuousOn
    · exact (Complex.continuous_re.comp f.continuous).continuousOn
  have hbdd_M := AddCircle.bddAbove_punctured_of_limsup_lt_top hcont_M hlim
  have hcont_S : Continuous (fun θ : AddCircle (2 * Real.pi) ↦
      (‖p θ‖ ^ 2 + ‖p (θ + (Real.pi : AddCircle (2 * Real.pi)))‖ ^ 2)⁻¹) :=
    Continuous.inv₀ (by fun_prop) fun θ ↦ (hp θ).ne'
  have hbdd_S : BddAbove ((fun θ : AddCircle (2 * Real.pi) ↦
      (‖p θ‖ ^ 2 + ‖p (θ + (Real.pi : AddCircle (2 * Real.pi)))‖ ^ 2)⁻¹) '' Set.univ) :=
    isCompact_univ.bddAbove_image hcont_S.continuousOn
  let θ₁ := θ₀ + (Real.pi : AddCircle (2 * Real.pi))
  have hθ₁ : θ₁ ≠ θ₀ := by simpa [θ₁] using AddCircle.pi_ne_zero_addCircle
  have hle_M : ∀ θ ≠ θ₀,
      ‖p (θ + (Real.pi : AddCircle (2 * Real.pi)))‖ ^ 2 / (f θ).re ≤
      sSup ((fun θ : AddCircle (2 * Real.pi) ↦
        ‖p (θ + (Real.pi : AddCircle (2 * Real.pi)))‖ ^ 2 / (f θ).re) '' {θ | θ ≠ θ₀}) :=
    fun θ hθ ↦ le_csSup hbdd_M ⟨θ, hθ, rfl⟩
  have hle_S : ∀ θ,
      (‖p θ‖ ^ 2 + ‖p (θ + (Real.pi : AddCircle (2 * Real.pi)))‖ ^ 2)⁻¹ ≤
      sSup ((fun θ : AddCircle (2 * Real.pi) ↦
        (‖p θ‖ ^ 2 + ‖p (θ + (Real.pi : AddCircle (2 * Real.pi)))‖ ^ 2)⁻¹) '' Set.univ) :=
    fun θ ↦ le_csSup hbdd_S ⟨θ, Set.mem_univ θ, rfl⟩
  refine ⟨?_, ?_, hle_M, hle_S⟩
  · exact (div_nonneg (sq_nonneg _) (hf_pos θ₁ hθ₁).le).trans (hle_M θ₁ hθ₁)
  · exact (inv_pos.mpr (hp 0)).trans_le (hle_S 0)

private lemma two_dim_block_bound_limsup {f p : C(AddCircle (2 * Real.pi), ℂ)}
    {θ₀ : AddCircle (2 * Real.pi)} {c_f : ℝ}
    (hf_im : ∀ θ, (f θ).im = 0)
    (hf_pos : ∀ θ ≠ θ₀, 0 < (f θ).re)
    (hp : ∀ θ, 0 < ‖p θ‖ ^ 2 + ‖p (θ + (Real.pi : AddCircle (2 * Real.pi)))‖ ^ 2)
    (hlim : Filter.limsup
      (fun θ : AddCircle (2 * Real.pi) ↦
        ((‖p (θ + (Real.pi : AddCircle (2 * Real.pi)))‖ ^ 2 / (f θ).re : ℝ) : EReal))
      (nhdsWithin θ₀ {θ₀}ᶜ) < ⊤)
    (hc : 0 < c_f) (ϑ : AddCircle (2 * Real.pi)) (z₀ z₁ : ℂ) :
    let a := p ϑ
    let b := p (ϑ + (Real.pi : AddCircle (2 * Real.pi)))
    let w := (star a * z₀ + star b * z₁) / ((‖a‖ ^ 2 + ‖b‖ ^ 2 : ℝ) : ℂ)
    let M := sSup ((fun θ : AddCircle (2 * Real.pi) ↦
      ‖p (θ + (Real.pi : AddCircle (2 * Real.pi)))‖ ^ 2 / (f θ).re) '' {θ | θ ≠ θ₀})
    let S := sSup ((fun θ : AddCircle (2 * Real.pi) ↦
      (‖p θ‖ ^ 2 + ‖p (θ + (Real.pi : AddCircle (2 * Real.pi)))‖ ^ 2)⁻¹) '' Set.univ)
    c_f * (‖z₀ - a * w‖ ^ 2 + ‖z₁ - b * w‖ ^ 2) ≤
      (2 * c_f * M * S) *
        ((f ϑ).re * ‖z₀‖ ^ 2 +
          (f (ϑ + (Real.pi : AddCircle (2 * Real.pi)))).re * ‖z₁‖ ^ 2) := by
  obtain ⟨hM_nn, hS_pos, hle_M, hle_S⟩ := punctured_sup_properties hf_pos hp hlim
  set M := sSup ((fun θ : AddCircle (2 * Real.pi) ↦
    ‖p (θ + (Real.pi : AddCircle (2 * Real.pi)))‖ ^ 2 / (f θ).re) '' {θ | θ ≠ θ₀})
  set S := sSup ((fun θ : AddCircle (2 * Real.pi) ↦
    (‖p θ‖ ^ 2 + ‖p (θ + (Real.pi : AddCircle (2 * Real.pi)))‖ ^ 2)⁻¹) '' Set.univ)
  have hf_nn : ∀ θ, 0 ≤ (f θ).re := AddCircle.re_nonneg_of_punctured_pos hf_pos
  have hshift_twice (x : AddCircle (2 * Real.pi)) :
      x + (Real.pi : AddCircle (2 * Real.pi)) + (Real.pi : AddCircle (2 * Real.pi)) = x := by
    rw [add_assoc, AddCircle.pi_add_pi_addCircle, add_zero]
  have hle_M_all (x : AddCircle (2 * Real.pi)) (hx : 0 < (f x).re) :
      ‖p (x + (Real.pi : AddCircle (2 * Real.pi)))‖ ^ 2 / (f x).re ≤ M := by
    by_cases hne : x = θ₀
    · subst hne
      have hneBot := AddCircle.nhdsWithin_addCircle_neBot x
      have hcont : Filter.Tendsto
          (fun θ : AddCircle (2 * Real.pi) ↦
            ‖p (θ + (Real.pi : AddCircle (2 * Real.pi)))‖ ^ 2 / (f θ).re)
          (nhdsWithin x {x}ᶜ)
          (nhds (‖p (x + (Real.pi : AddCircle (2 * Real.pi)))‖ ^ 2 / (f x).re)) := by
        have hc_num : Continuous fun θ : AddCircle (2 * Real.pi) ↦
            ‖p (θ + (Real.pi : AddCircle (2 * Real.pi)))‖ ^ 2 := by fun_prop
        have hc_den : Continuous fun θ : AddCircle (2 * Real.pi) ↦ (f θ).re :=
          Complex.continuous_re.comp f.continuous
        exact ((hc_num.tendsto x).div (hc_den.tendsto x) hx.ne').mono_left nhdsWithin_le_nhds
      exact le_of_tendsto hcont (eventually_nhdsWithin_of_forall fun θ hθ ↦ hle_M θ hθ)
    · exact hle_M x hne
  by_cases hpos₀ : 0 < (f ϑ).re
  · by_cases hpos₁ : 0 < (f (ϑ + (Real.pi : AddCircle (2 * Real.pi)))).re
    · refine two_dim_block_bound_nonsing (hp ϑ) hpos₀ hpos₁ hc ?_ z₀ z₁
      have hb_le : ‖p (ϑ + (Real.pi : AddCircle (2 * Real.pi)))‖ ^ 2 / (f ϑ).re ≤ M :=
        hle_M_all ϑ hpos₀
      have ha_le : ‖p ϑ‖ ^ 2 / (f (ϑ + (Real.pi : AddCircle (2 * Real.pi)))).re ≤ M := by
        simpa [hshift_twice ϑ] using hle_M_all (ϑ + (Real.pi : AddCircle (2 * Real.pi))) hpos₁
      have hD_le := hle_S ϑ
      calc c_f / (‖p ϑ‖ ^ 2 + ‖p (ϑ + (Real.pi : AddCircle (2 * Real.pi)))‖ ^ 2) *
            (‖p (ϑ + (Real.pi : AddCircle (2 * Real.pi)))‖ ^ 2 / (f ϑ).re +
              ‖p ϑ‖ ^ 2 / (f (ϑ + (Real.pi : AddCircle (2 * Real.pi)))).re)
          = c_f * (‖p ϑ‖ ^ 2 + ‖p (ϑ + (Real.pi : AddCircle (2 * Real.pi)))‖ ^ 2)⁻¹ *
              (‖p (ϑ + (Real.pi : AddCircle (2 * Real.pi)))‖ ^ 2 / (f ϑ).re +
                ‖p ϑ‖ ^ 2 / (f (ϑ + (Real.pi : AddCircle (2 * Real.pi)))).re) := by ring
        _ ≤ c_f * S * (M + M) := by
              refine mul_le_mul (mul_le_mul_of_nonneg_left hD_le hc.le) (add_le_add hb_le ha_le)
                (add_nonneg (div_nonneg (sq_nonneg _) hpos₀.le)
                  (div_nonneg (sq_nonneg _) hpos₁.le))
                (mul_nonneg hc.le hS_pos.le)
        _ = 2 * c_f * M * S := by ring
    · have hϑ1_eq : ϑ + (Real.pi : AddCircle (2 * Real.pi)) = θ₀ := by
        by_contra hne; exact hpos₁ (hf_pos _ hne)
      have hfθ0 : f θ₀ = 0 := by
        have hre0 : (f θ₀).re = 0 :=
          le_antisymm (hϑ1_eq ▸ not_lt.mp hpos₁) (hf_nn θ₀)
        exact Complex.ext hre0 (hf_im θ₀)
      have hp_pi0 := AddCircle.eq_zero_of_limsup_norm_sq_div_lt_top hfθ0 hf_pos hlim
      have ha0 : p ϑ = 0 := by
        have hϑ_eq : ϑ = θ₀ + (Real.pi : AddCircle (2 * Real.pi)) := by
          rw [← hϑ1_eq, hshift_twice]
        rwa [hϑ_eq]
      intro a b w
      rw [two_dim_proj_residual_eq (hp ϑ) z₀ z₁]
      dsimp only [a, b]
      have hb_pos : 0 < ‖p (ϑ + (Real.pi : AddCircle (2 * Real.pi)))‖ ^ 2 := by
        simpa [ha0] using hp ϑ
      have hres : ‖p (ϑ + (Real.pi : AddCircle (2 * Real.pi))) * z₀ - p ϑ * z₁‖ ^ 2 /
          (‖p ϑ‖ ^ 2 + ‖p (ϑ + (Real.pi : AddCircle (2 * Real.pi)))‖ ^ 2) = ‖z₀‖ ^ 2 := by
        rw [ha0, zero_mul, sub_zero, norm_zero, zero_pow two_ne_zero, zero_add, norm_mul, mul_pow,
          mul_div_cancel_left₀ _ hb_pos.ne']
      rw [hres, hϑ1_eq, hfθ0, Complex.zero_re, zero_mul, add_zero]
      have hinv_f₀ : 1 / (f ϑ).re ≤ M * S := by
        have h1 : ‖p (ϑ + (Real.pi : AddCircle (2 * Real.pi)))‖ ^ 2 / (f ϑ).re ≤ M :=
          hle_M_all ϑ hpos₀
        have h2 : (‖p (ϑ + (Real.pi : AddCircle (2 * Real.pi)))‖ ^ 2)⁻¹ ≤ S := by
          simpa [ha0] using hle_S ϑ
        have hb_ne : p (ϑ + (Real.pi : AddCircle (2 * Real.pi))) ≠ 0 := by
          intro h; simp [h] at hb_pos
        calc 1 / (f ϑ).re
            = (‖p (ϑ + (Real.pi : AddCircle (2 * Real.pi)))‖ ^ 2 / (f ϑ).re) *
                (‖p (ϑ + (Real.pi : AddCircle (2 * Real.pi)))‖ ^ 2)⁻¹ := by
                  field_simp [hb_ne]
          _ ≤ M * S := mul_le_mul h1 h2 (inv_nonneg.mpr hb_pos.le) hM_nn
      calc c_f * ‖z₀‖ ^ 2
          = c_f * (1 / (f ϑ).re) * ((f ϑ).re * ‖z₀‖ ^ 2) := by field_simp [hpos₀.ne']
        _ ≤ c_f * (2 * M * S) * ((f ϑ).re * ‖z₀‖ ^ 2) := by
              refine mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left (by linarith [mul_nonneg hM_nn hS_pos.le]) hc.le)
                (mul_nonneg hpos₀.le (sq_nonneg _))
        _ = (2 * c_f * M * S) * ((f ϑ).re * ‖z₀‖ ^ 2) := by ring
  · have hϑ_eq : ϑ = θ₀ := by
      by_contra hne; exact hpos₀ (hf_pos _ hne)
    subst hϑ_eq
    have hfθ0 : f ϑ = 0 := by
      have hre0 : (f ϑ).re = 0 := le_antisymm (not_lt.mp hpos₀) (hf_nn ϑ)
      exact Complex.ext hre0 (hf_im ϑ)
    have hb0 : p (ϑ + (Real.pi : AddCircle (2 * Real.pi))) = 0 :=
      AddCircle.eq_zero_of_limsup_norm_sq_div_lt_top hfθ0 hf_pos hlim
    have hpos₁ : 0 < (f (ϑ + (Real.pi : AddCircle (2 * Real.pi)))).re :=
      hf_pos _ (by simpa using AddCircle.pi_ne_zero_addCircle)
    intro a b w
    rw [two_dim_proj_residual_eq (hp ϑ) z₀ z₁]
    dsimp only [a, b]
    have ha_pos : 0 < ‖p ϑ‖ ^ 2 := by simpa [hb0] using hp ϑ
    have hres : ‖p (ϑ + (Real.pi : AddCircle (2 * Real.pi))) * z₀ - p ϑ * z₁‖ ^ 2 /
        (‖p ϑ‖ ^ 2 + ‖p (ϑ + (Real.pi : AddCircle (2 * Real.pi)))‖ ^ 2) = ‖z₁‖ ^ 2 := by
      rw [hb0, zero_mul, zero_sub, norm_neg, norm_zero, zero_pow two_ne_zero, add_zero, norm_mul,
        mul_pow, mul_div_cancel_left₀ _ ha_pos.ne']
    rw [hres, hfθ0, Complex.zero_re, zero_mul, zero_add]
    have hinv_f₁ : 1 / (f (ϑ + (Real.pi : AddCircle (2 * Real.pi)))).re ≤ M * S := by
      have h1 : ‖p ϑ‖ ^ 2 / (f (ϑ + (Real.pi : AddCircle (2 * Real.pi)))).re ≤ M := by
        simpa [hshift_twice ϑ] using
          hle_M_all (ϑ + (Real.pi : AddCircle (2 * Real.pi))) hpos₁
      have h2 : (‖p ϑ‖ ^ 2)⁻¹ ≤ S := by simpa [hb0] using hle_S ϑ
      have ha_ne : p ϑ ≠ 0 := by intro h; simp [h] at ha_pos
      calc 1 / (f (ϑ + (Real.pi : AddCircle (2 * Real.pi)))).re
          = (‖p ϑ‖ ^ 2 / (f (ϑ + (Real.pi : AddCircle (2 * Real.pi)))).re) *
              (‖p ϑ‖ ^ 2)⁻¹ := by
                field_simp [ha_ne]
        _ ≤ M * S := mul_le_mul h1 h2 (inv_nonneg.mpr ha_pos.le) hM_nn
    calc c_f * ‖z₁‖ ^ 2
        = c_f * (1 / (f (ϑ + (Real.pi : AddCircle (2 * Real.pi)))).re) *
            ((f (ϑ + (Real.pi : AddCircle (2 * Real.pi)))).re * ‖z₁‖ ^ 2) := by
              field_simp [hpos₁.ne']
      _ ≤ c_f * (2 * M * S) *
            ((f (ϑ + (Real.pi : AddCircle (2 * Real.pi)))).re * ‖z₁‖ ^ 2) := by
            refine mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (by linarith [mul_nonneg hM_nn hS_pos.le]) hc.le)
              (mul_nonneg hpos₁.le (sq_nonneg _))
      _ = (2 * c_f * M * S) *
            ((f (ϑ + (Real.pi : AddCircle (2 * Real.pi)))).re * ‖z₁‖ ^ 2) := by ring

/-- **Punctured-supremum two-grid approximation bound on `ℂ ^ (Fin (2 * m))`**: holds
unconditionally even when the isolated zero `θ₀` coincides with a Fourier grid node. -/
theorem satisfiesWeightedApproxProp_circulant_of_limsup_lt_top (m : ℕ) [NeZero m]
    {f p : C(AddCircle (2 * Real.pi), ℂ)} {θ₀ : AddCircle (2 * Real.pi)} {c_f : ℝ}
    (hf_im : ∀ θ, (f θ).im = 0)
    (hf_pos : ∀ θ ≠ θ₀, 0 < (f θ).re)
    (hp : ∀ θ, 0 < ‖p θ‖ ^ 2 + ‖p (θ + (Real.pi : AddCircle (2 * Real.pi)))‖ ^ 2)
    (hlim : Filter.limsup
      (fun θ : AddCircle (2 * Real.pi) ↦
        ((‖p (θ + (Real.pi : AddCircle (2 * Real.pi)))‖ ^ 2 / (f θ).re : ℝ) : EReal))
      (nhdsWithin θ₀ {θ₀}ᶜ) < ⊤)
    (hc : 0 < c_f) :
    SatisfiesWeightedApproxProp (spectralCirculant (2 * m) f) ((c_f : ℂ) • 1)
      (circulantProlongation m p)
      (2 * c_f *
        sSup ((fun θ : AddCircle (2 * Real.pi) ↦
          ‖p (θ + (Real.pi : AddCircle (2 * Real.pi)))‖ ^ 2 / (f θ).re) '' {θ | θ ≠ θ₀}) *
        sSup ((fun θ : AddCircle (2 * Real.pi) ↦
          (‖p θ‖ ^ 2 + ‖p (θ + (Real.pi : AddCircle (2 * Real.pi)))‖ ^ 2)⁻¹) '' Set.univ)) := by
  have _ : NeZero (2 * m) := ⟨by have := NeZero.pos m; omega⟩
  rw [satisfiesWeightedApproxProp_smul_one_iff]
  intro u
  let u_hat : Fin (2 * m) → ℂ := posDFTMatrix (2 * m) *ᵥ u
  let w : Fin m → ℂ := fun ℓ ↦
    let ϑ := AddCircle.fourierGridNode (2 * m) ⟨ℓ.val, by omega⟩
    let a := p ϑ
    let b := p (ϑ + (Real.pi : AddCircle (2 * Real.pi)))
    (star a * u_hat ⟨ℓ.val, by omega⟩ + star b * u_hat ⟨ℓ.val + m, by omega⟩) /
      ((‖a‖ ^ 2 + ‖b‖ ^ 2 : ℝ) : ℂ)
  let v_hat : Fin m → ℂ := fun ℓ ↦ (Real.sqrt 2 : ℂ) * w ℓ
  refine ⟨(posDFTMatrix m)ᴴ *ᵥ v_hat, ?_⟩
  have hres_dft (j : Fin (2 * m)) :
      (posDFTMatrix (2 * m) *ᵥ (u - circulantProlongation m p *ᵥ ((posDFTMatrix m)ᴴ *ᵥ v_hat))) j =
        u_hat j - p (AddCircle.fourierGridNode (2 * m) j) *
          w ⟨j.val % m, Nat.mod_lt _ (NeZero.pos m)⟩ := by
    rw [mulVec_sub, Pi.sub_apply]
    congr 1
    have hmul : posDFTMatrix (2 * m) *ᵥ
        (circulantProlongation m p *ᵥ ((posDFTMatrix m)ᴴ *ᵥ v_hat)) =
        (posDFTMatrix (2 * m) * circulantProlongation m p * (posDFTMatrix m)ᴴ) *ᵥ v_hat := by
      simp only [mulVec_mulVec, Matrix.mul_assoc]
    rw [hmul, mulVec, dotProduct]
    rw [Finset.sum_eq_single ⟨j.val % m, Nat.mod_lt _ (NeZero.pos m)⟩]
    · rw [posDFTMatrix_mul_circulantProlongation_mul_conjTranspose]
      simp only [↓reduceIte, v_hat]
      have hsq2 : (Real.sqrt 2 : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr zero_lt_two)
      field_simp [hsq2]
    · intro ℓ _ hne
      rw [posDFTMatrix_mul_circulantProlongation_mul_conjTranspose]
      have hmod_ne : j.val % m ≠ ℓ.val := fun h ↦ hne (Fin.ext h.symm)
      simp [hmod_ne]
    · exact fun h ↦ absurd (Finset.mem_univ _) h
  rw [re_dotProduct_self_posDFTMatrix (2 * m), re_dotProduct_spectralCirculant (2 * m)]
  simp only [hres_dft]
  rw [sum_fin_two_mul', sum_fin_two_mul', Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun ℓ _ ↦ ?_
  have hmod₀ : (⟨ℓ.val % m, Nat.mod_lt _ (NeZero.pos m)⟩ : Fin m) = ℓ :=
    Fin.ext (Nat.mod_eq_of_lt ℓ.isLt)
  have hmod₁ : (⟨(ℓ.val + m) % m, Nat.mod_lt _ (NeZero.pos m)⟩ : Fin m) = ℓ :=
    Fin.ext (by dsimp; rw [Nat.add_mod_right, Nat.mod_eq_of_lt ℓ.isLt])
  rw [hmod₀, hmod₁, AddCircle.fourierGridNode_two_mul_add]
  exact two_dim_block_bound_limsup hf_im hf_pos hp hlim hc
    (AddCircle.fourierGridNode (2 * m) ⟨ℓ.val, by omega⟩)
    (u_hat ⟨ℓ.val, by omega⟩) (u_hat ⟨ℓ.val + m, by omega⟩)

/-- **Punctured-supremum diagonal approximation property for spectral circulants**: specialization
of `PaperLib.Matrix.satisfiesWeightedApproxProp_circulant_of_limsup_lt_top` when
`(spectralCirculant (2 * m) f).diagPart = (c_f : ℂ) • 1`. -/
theorem satisfiesDiagApproxProp_circulant_of_limsup_lt_top (m : ℕ) [NeZero m]
    {f p : C(AddCircle (2 * Real.pi), ℂ)} {θ₀ : AddCircle (2 * Real.pi)} {c_f : ℝ}
    (hf_im : ∀ θ, (f θ).im = 0)
    (hf_pos : ∀ θ ≠ θ₀, 0 < (f θ).re)
    (hp : ∀ θ, 0 < ‖p θ‖ ^ 2 + ‖p (θ + (Real.pi : AddCircle (2 * Real.pi)))‖ ^ 2)
    (hlim : Filter.limsup
      (fun θ : AddCircle (2 * Real.pi) ↦
        ((‖p (θ + (Real.pi : AddCircle (2 * Real.pi)))‖ ^ 2 / (f θ).re : ℝ) : EReal))
      (nhdsWithin θ₀ {θ₀}ᶜ) < ⊤)
    (hc : 0 < c_f)
    (hdiag : (spectralCirculant (2 * m) f).diagPart = (c_f : ℂ) • 1) :
    SatisfiesDiagApproxProp (spectralCirculant (2 * m) f)
      (circulantProlongation m p)
      (2 * c_f *
        sSup ((fun θ : AddCircle (2 * Real.pi) ↦
          ‖p (θ + (Real.pi : AddCircle (2 * Real.pi)))‖ ^ 2 / (f θ).re) '' {θ | θ ≠ θ₀}) *
        sSup ((fun θ : AddCircle (2 * Real.pi) ↦
          (‖p θ‖ ^ 2 + ‖p (θ + (Real.pi : AddCircle (2 * Real.pi)))‖ ^ 2)⁻¹) '' Set.univ)) := by
  rw [satisfiesDiagApproxProp_iff_of_diagPart_eq hdiag]
  exact satisfiesWeightedApproxProp_circulant_of_limsup_lt_top m hf_im hf_pos hp hlim hc

/-! ### 3. Zero-frequency deflated circulant and prolongation operators -/

/-- The zero-frequency deflated circulant operator
`A_def = (zeroModeDeflation n)ᴴ * spectralCirculant n f * zeroModeDeflation n`. -/
noncomputable def deflatedCirculant (n : ℕ) (f : C(AddCircle (2 * Real.pi), ℂ)) :
    Matrix {j : Fin n // j.val ≠ 0} {j : Fin n // j.val ≠ 0} ℂ :=
  (zeroModeDeflation n)ᴴ * spectralCirculant n f * zeroModeDeflation n

theorem deflatedCirculant_def (n : ℕ) (f : C(AddCircle (2 * Real.pi), ℂ)) :
    deflatedCirculant n f =
      (zeroModeDeflation n)ᴴ * spectralCirculant n f * zeroModeDeflation n := by rfl

private lemma posDFTMatrix_mul_zeroModeDeflation_apply (n : ℕ) [NeZero n]
    (i : Fin n) (j : {j : Fin n // j.val ≠ 0}) :
    (posDFTMatrix n * zeroModeDeflation n) i j = if i = j.1 then 1 else 0 := by
  have h : (posDFTMatrix n * zeroModeDeflation n) i j =
      (posDFTMatrix n * (posDFTMatrix n)ᴴ) i j.1 := by
    rw [Matrix.mul_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [zeroModeDeflation_apply]
  rw [h, posDFTMatrix_mul_conjTranspose_self, Matrix.one_apply]

private lemma conjTranspose_zeroModeDeflation_mul_conjTranspose_posDFTMatrix_apply
    (n : ℕ) [NeZero n] (i : {j : Fin n // j.val ≠ 0}) (j : Fin n) :
    ((zeroModeDeflation n)ᴴ * (posDFTMatrix n)ᴴ) i j = if i.1 = j then 1 else 0 := by
  have h : ((zeroModeDeflation n)ᴴ * (posDFTMatrix n)ᴴ) i j =
      (posDFTMatrix n * (posDFTMatrix n)ᴴ) i.1 j := by
    simp [Matrix.mul_apply, conjTranspose_apply]
  rw [h, posDFTMatrix_mul_conjTranspose_self, Matrix.one_apply]

/-- `deflatedCirculant n f` (`n ≠ 0`) is exact diagonal in the non-zero Fourier basis with diagonal
entries `f (AddCircle.fourierGridNode n j.1)`. -/
theorem deflatedCirculant_eq_diagonal (n : ℕ) [NeZero n] (f : C(AddCircle (2 * Real.pi), ℂ)) :
    deflatedCirculant n f =
      diagonal fun j : {j : Fin n // j.val ≠ 0} ↦ f (AddCircle.fourierGridNode n j.1) := by
  have hassoc : deflatedCirculant n f =
      ((zeroModeDeflation n)ᴴ * (posDFTMatrix n)ᴴ) *
        diagonal (fun k : Fin n ↦ f (AddCircle.fourierGridNode n k)) *
        (posDFTMatrix n * zeroModeDeflation n) := by
    rw [deflatedCirculant_def, spectralCirculant_def]; simp only [Matrix.mul_assoc]
  rw [hassoc]
  ext i j
  rw [Matrix.mul_apply, Finset.sum_eq_single j.1]
  · rw [mul_diagonal, conjTranspose_zeroModeDeflation_mul_conjTranspose_posDFTMatrix_apply,
      posDFTMatrix_mul_zeroModeDeflation_apply]
    by_cases h : i.1 = j.1 <;> simp [Matrix.diagonal_apply, Subtype.ext_iff, h]
  · intro k _ hkj
    rw [posDFTMatrix_mul_zeroModeDeflation_apply]; simp [hkj]
  · exact fun h ↦ absurd (Finset.mem_univ _) h

/-- `deflatedCirculant n f` (`n ≠ 0`) is Hermitian positive definite when `f` takes real strictly
positive values at all non-zero Fourier grid nodes. -/
theorem posDef_deflatedCirculant (n : ℕ) [NeZero n] {f : C(AddCircle (2 * Real.pi), ℂ)}
    (hf : ∀ j : Fin n, j.val ≠ 0 →
      (f (AddCircle.fourierGridNode n j)).im = 0 ∧ 0 < (f (AddCircle.fourierGridNode n j)).re) :
    (deflatedCirculant n f).PosDef := by
  rw [deflatedCirculant_eq_diagonal, posDef_diagonal_iff]
  intro j
  rw [RCLike.pos_iff]
  exact ⟨(hf j.1 j.2).2, (hf j.1 j.2).1⟩

/-- The zero-frequency deflated prolongation operator
`P_def = (zeroModeDeflation (2 * m))ᴴ * circulantProlongation m p * zeroModeDeflation m`. -/
noncomputable def deflatedProlongation (m : ℕ) (p : C(AddCircle (2 * Real.pi), ℂ)) :
    Matrix {j : Fin (2 * m) // j.val ≠ 0} {j : Fin m // j.val ≠ 0} ℂ :=
  (zeroModeDeflation (2 * m))ᴴ * circulantProlongation m p * zeroModeDeflation m

theorem deflatedProlongation_def (m : ℕ) (p : C(AddCircle (2 * Real.pi), ℂ)) :
    deflatedProlongation m p =
      (zeroModeDeflation (2 * m))ᴴ * circulantProlongation m p * zeroModeDeflation m := by rfl

/-- Explicit sparse Fourier-mode entries of `deflatedProlongation m p`. -/
theorem deflatedProlongation_apply (m : ℕ) [NeZero m] (p : C(AddCircle (2 * Real.pi), ℂ))
    (j : {j : Fin (2 * m) // j.val ≠ 0}) (ℓ : {ℓ : Fin m // ℓ.val ≠ 0}) :
    deflatedProlongation m p j ℓ =
      if j.1.val % m = ℓ.1.val then
        ((Real.sqrt 2 : ℂ))⁻¹ * p (AddCircle.fourierGridNode (2 * m) j.1)
      else 0 := by
  have heq : deflatedProlongation m p j ℓ =
      (posDFTMatrix (2 * m) * circulantProlongation m p * (posDFTMatrix m)ᴴ) j.1 ℓ.1 := by
    rw [deflatedProlongation_def, Matrix.mul_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Matrix.mul_apply]
    simp only [Finset.sum_mul, conjTranspose_apply, zeroModeDeflation_apply, star_star, mul_assoc,
      Matrix.mul_apply]
  rw [heq, posDFTMatrix_mul_circulantProlongation_mul_conjTranspose]

/-- Intertwining of `circulantProlongation m p` with zero-mode deflation on the right:
`circulantProlongation m p * zeroModeDeflation m =
zeroModeDeflation (2 * m) * deflatedProlongation m p`. -/
theorem circulantProlongation_mul_zeroModeDeflation (m : ℕ)
    (p : C(AddCircle (2 * Real.pi), ℂ)) :
    circulantProlongation m p * zeroModeDeflation m =
      zeroModeDeflation (2 * m) * deflatedProlongation m p := by
  rcases eq_or_ne m 0 with rfl | hm
  · ext r j; exact Fin.elim0 j.1
  · have : NeZero m := ⟨hm⟩
    have : NeZero (2 * m) := ⟨by omega⟩
    suffices hF : posDFTMatrix (2 * m) * (circulantProlongation m p * zeroModeDeflation m) =
        posDFTMatrix (2 * m) * (zeroModeDeflation (2 * m) * deflatedProlongation m p) by
      calc circulantProlongation m p * zeroModeDeflation m
          = ((posDFTMatrix (2 * m))ᴴ * posDFTMatrix (2 * m)) *
              (circulantProlongation m p * zeroModeDeflation m) := by
                rw [posDFTMatrix_conjTranspose_mul_self, Matrix.one_mul]
        _ = (posDFTMatrix (2 * m))ᴴ *
              (posDFTMatrix (2 * m) * (zeroModeDeflation (2 * m) * deflatedProlongation m p)) := by
                rw [Matrix.mul_assoc, hF]
        _ = zeroModeDeflation (2 * m) * deflatedProlongation m p := by
              rw [← Matrix.mul_assoc, posDFTMatrix_conjTranspose_mul_self, Matrix.one_mul]
    ext j ℓ
    have hlhs : (posDFTMatrix (2 * m) * (circulantProlongation m p * zeroModeDeflation m)) j ℓ =
        (posDFTMatrix (2 * m) * circulantProlongation m p * (posDFTMatrix m)ᴴ) j ℓ.1 := by
      simp only [Matrix.mul_apply, conjTranspose_apply, zeroModeDeflation_apply]
      simp only [Finset.mul_sum (R := ℂ), Finset.sum_mul (R := ℂ), mul_assoc]
      exact Finset.sum_comm
    have hrhs :
        (posDFTMatrix (2 * m) * (zeroModeDeflation (2 * m) * deflatedProlongation m p)) j ℓ =
        ∑ k : {k : Fin (2 * m) // k.val ≠ 0},
          (posDFTMatrix (2 * m) * zeroModeDeflation (2 * m)) j k *
            deflatedProlongation m p k ℓ := by
      simp only [Matrix.mul_apply, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun r _ ↦ by ring
    rw [hlhs, hrhs]
    by_cases hj : j.val = 0
    · rw [posDFTMatrix_mul_circulantProlongation_mul_conjTranspose]
      have hmod : j.val % m ≠ ℓ.1.val := by rw [hj, Nat.zero_mod]; exact ℓ.2.symm
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hmod, eq_comm]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      rw [posDFTMatrix_mul_zeroModeDeflation_apply]
      have hjk : j ≠ k.1 := fun hEq ↦ k.2 (by rw [← hEq, hj])
      simp [hjk]
    · rw [Finset.sum_eq_single ⟨j, hj⟩]
      · rw [posDFTMatrix_mul_zeroModeDeflation_apply, ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
          one_mul, deflatedProlongation_apply,
          posDFTMatrix_mul_circulantProlongation_mul_conjTranspose]
      · intro k _ hk
        rw [posDFTMatrix_mul_zeroModeDeflation_apply]
        have hjk : j ≠ k.1 := fun hEq ↦ hk (Subtype.ext hEq.symm)
        simp [hjk]
      · exact fun h ↦ absurd (Finset.mem_univ _) h

/-- When `p(π) = 0`, left deflation also intertwines `circulantProlongation m p`:
`(zeroModeDeflation (2 * m))ᴴ * circulantProlongation m p =
deflatedProlongation m p * (zeroModeDeflation m)ᴴ`. -/
theorem conjTranspose_zeroModeDeflation_mul_circulantProlongation (m : ℕ) [NeZero m]
    {p : C(AddCircle (2 * Real.pi), ℂ)}
    (hp_pi : p (Real.pi : AddCircle (2 * Real.pi)) = 0) :
    (zeroModeDeflation (2 * m))ᴴ * circulantProlongation m p =
      deflatedProlongation m p * (zeroModeDeflation m)ᴴ := by
  suffices hF : ((zeroModeDeflation (2 * m))ᴴ * circulantProlongation m p) * (posDFTMatrix m)ᴴ =
      (deflatedProlongation m p * (zeroModeDeflation m)ᴴ) * (posDFTMatrix m)ᴴ by
    calc (zeroModeDeflation (2 * m))ᴴ * circulantProlongation m p
        = (((zeroModeDeflation (2 * m))ᴴ * circulantProlongation m p) * (posDFTMatrix m)ᴴ) *
            posDFTMatrix m := by
              rw [Matrix.mul_assoc, posDFTMatrix_conjTranspose_mul_self, Matrix.mul_one]
      _ = deflatedProlongation m p * (zeroModeDeflation m)ᴴ := by
            rw [hF, Matrix.mul_assoc, posDFTMatrix_conjTranspose_mul_self, Matrix.mul_one]
  ext j ℓ
  have hlhs : (((zeroModeDeflation (2 * m))ᴴ * circulantProlongation m p) *
      (posDFTMatrix m)ᴴ) j ℓ =
      (posDFTMatrix (2 * m) * circulantProlongation m p * (posDFTMatrix m)ᴴ) j.1 ℓ := by
    simp [Matrix.mul_apply, conjTranspose_apply]
  have hrhs : ((deflatedProlongation m p * (zeroModeDeflation m)ᴴ) * (posDFTMatrix m)ᴴ) j ℓ =
      ∑ k : {k : Fin m // k.val ≠ 0},
        deflatedProlongation m p j k * ((zeroModeDeflation m)ᴴ * (posDFTMatrix m)ᴴ) k ℓ := by
    simp only [Matrix.mul_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ by ring
  rw [hlhs, hrhs]
  by_cases hℓ : ℓ.val = 0
  · rw [posDFTMatrix_mul_circulantProlongation_mul_conjTranspose]
    have hpi : AddCircle.fourierGridNode (2 * m) j.1 =
        (Real.pi : AddCircle (2 * Real.pi)) ∨ j.1.val % m ≠ ℓ.val := by
      rw [hℓ]
      by_cases hmod : j.1.val % m = 0
      · left
        have hj_lt := j.1.isLt
        have hm_pos := NeZero.pos m
        have hj_eq : j.1 = ⟨m, by omega⟩ := by
          ext
          have hmul : j.1.val = m * (j.1.val / m) :=
            (Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hmod)).symm
          have hq_pos : 0 < j.1.val / m :=
            Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero j.2) (Nat.dvd_of_mod_eq_zero hmod))
              hm_pos
          have hq_lt : j.1.val / m < 2 := (Nat.div_lt_iff_lt_mul hm_pos).mpr (by omega)
          have hq1 : j.1.val / m = 1 := by omega
          rw [hmul, hq1, mul_one]
        rw [hj_eq, AddCircle.fourierGridNode_two_mul_half]
      · right; exact hmod
    have hlhs0 : (if j.1.val % m = ℓ.val then
        ((Real.sqrt 2 : ℂ))⁻¹ * p (AddCircle.fourierGridNode (2 * m) j.1) else 0) = 0 := by
      rcases hpi with h1 | h2
      · simp [h1, hp_pi]
      · simp [h2]
    rw [hlhs0, eq_comm]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [conjTranspose_zeroModeDeflation_mul_conjTranspose_posDFTMatrix_apply]
    have hkℓ : k.1 ≠ ℓ := fun hEq ↦ k.2 (by rw [hEq, hℓ])
    simp [hkℓ]
  · rw [Finset.sum_eq_single ⟨ℓ, hℓ⟩]
    · rw [conjTranspose_zeroModeDeflation_mul_conjTranspose_posDFTMatrix_apply,
        ite_eq_left_iff.mpr fun h ↦ absurd rfl h, mul_one,
        deflatedProlongation_apply, posDFTMatrix_mul_circulantProlongation_mul_conjTranspose]
    · intro k _ hk
      rw [conjTranspose_zeroModeDeflation_mul_conjTranspose_posDFTMatrix_apply]
      have hkℓ : k.1 ≠ ℓ := fun hEq ↦ hk (Subtype.ext hEq)
      simp [hkℓ]
    · exact fun h ↦ absurd (Finset.mem_univ _) h

/-- Petrov–Galerkin coarse closure on the zero-frequency deflated space:
`(deflatedProlongation m p₁)ᴴ * deflatedCirculant (2 * m) f * deflatedProlongation m p₂ =
deflatedCirculant m (PaperLib.AddCircle.dyadicFold (star p₁ * f * p₂))`. -/
theorem petrovGalerkin_deflatedCirculant (m : ℕ)
    (p₁ p₂ f : C(AddCircle (2 * Real.pi), ℂ)) :
    (deflatedProlongation m p₁)ᴴ * deflatedCirculant (2 * m) f * deflatedProlongation m p₂ =
      deflatedCirculant m (AddCircle.dyadicFold (star p₁ * f * p₂)) := by
  rcases eq_or_ne m 0 with rfl | hm
  · ext i j; exact Fin.elim0 i.1
  · have : NeZero m := ⟨hm⟩
    have hp₁ := circulantProlongation_mul_zeroModeDeflation m p₁
    have hp₂ := circulantProlongation_mul_zeroModeDeflation m p₂
    have hp₁' : (deflatedProlongation m p₁)ᴴ * (zeroModeDeflation (2 * m))ᴴ =
        (zeroModeDeflation m)ᴴ * (circulantProlongation m p₁)ᴴ := by
      rw [← conjTranspose_mul, ← hp₁, conjTranspose_mul]
    calc (deflatedProlongation m p₁)ᴴ * deflatedCirculant (2 * m) f * deflatedProlongation m p₂
        = ((deflatedProlongation m p₁)ᴴ * (zeroModeDeflation (2 * m))ᴴ) *
            spectralCirculant (2 * m) f *
            (zeroModeDeflation (2 * m) * deflatedProlongation m p₂) := by
            rw [deflatedCirculant_def]; simp only [Matrix.mul_assoc]
      _ = (zeroModeDeflation m)ᴴ *
            ((circulantProlongation m p₁)ᴴ * spectralCirculant (2 * m) f *
              circulantProlongation m p₂) * zeroModeDeflation m := by
            rw [hp₁', ← hp₂]; simp only [Matrix.mul_assoc]
      _ = deflatedCirculant m (AddCircle.dyadicFold (star p₁ * f * p₂)) := by
            rw [petrovGalerkin_spectralCirculant, deflatedCirculant_def]

/-- If `‖p(θ)‖ ^ 2 + ‖p(θ + π)‖ ^ 2 > 0` for all `θ`, then `deflatedProlongation m p` has full
column rank (`mulVec` is injective). -/
theorem injective_mulVec_deflatedProlongation (m : ℕ)
    {p : C(AddCircle (2 * Real.pi), ℂ)}
    (hp : ∀ θ, 0 < ‖p θ‖ ^ 2 + ‖p (θ + (Real.pi : AddCircle (2 * Real.pi)))‖ ^ 2) :
    Function.Injective (deflatedProlongation m p).mulVec := by
  rcases eq_or_ne m 0 with rfl | hm
  · intro u v _; ext j; exact Fin.elim0 j.1
  · have : NeZero m := ⟨hm⟩
    have : NeZero (2 * m) := ⟨by omega⟩
    have hp_real : ∀ θ : ℝ, 0 < ‖p (θ : AddCircle (2 * Real.pi))‖ ^ 2 +
        ‖p ((θ + Real.pi : ℝ) : AddCircle (2 * Real.pi))‖ ^ 2 := fun θ ↦ by
      rw [QuotientAddGroup.mk_add]; exact hp _
    intro u v huv
    apply injective_mulVec_zeroModeDeflation m
    apply injective_mulVec_circulantProlongation m hp_real
    rw [mulVec_mulVec, circulantProlongation_mul_zeroModeDeflation, ← mulVec_mulVec, huv,
      mulVec_mulVec, ← circulantProlongation_mul_zeroModeDeflation, ← mulVec_mulVec]

private lemma sum_deflated_two_mul {α : Type*} [AddCommMonoid α] (m : ℕ) [NeZero m]
    (H : {j : Fin (2 * m) // j.val ≠ 0} → α) :
    ∑ j : {j : Fin (2 * m) // j.val ≠ 0}, H j =
      H ⟨Fin.mk (n := 2 * m) m (by have := NeZero.pos m; omega), NeZero.ne m⟩ +
        ∑ ℓ : {ℓ : Fin m // ℓ.val ≠ 0},
          (H ⟨Fin.mk (n := 2 * m) ℓ.1.val (by have := ℓ.1.isLt; omega), ℓ.2⟩ +
            H ⟨Fin.mk (n := 2 * m) (ℓ.1.val + m) (by have := ℓ.1.isLt; omega),
              by dsimp; have := NeZero.pos m; omega⟩) := by
  classical
  have hm_pos := NeZero.pos m
  let G : Fin (2 * m) → α := fun j ↦ if hj : j.val ≠ 0 then H ⟨j, hj⟩ else 0
  have hsumG : ∑ j : Fin (2 * m), G j = ∑ j : {j : Fin (2 * m) // j.val ≠ 0}, H j := by
    rw [← Finset.sum_filter_of_ne (p := fun j : Fin (2 * m) ↦ j.val ≠ 0)
      (fun j _ h0 hj ↦ h0 (by dsimp only [G]; exact dite_eq_right_iff.mpr fun h ↦ absurd hj h))]
    rw [Finset.sum_subtype (Finset.univ.filter fun j : Fin (2 * m) ↦ j.val ≠ 0)
      (fun _ ↦ Finset.mem_filter.trans (and_iff_right (Finset.mem_univ _))) G]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp only [G]; split_ifs with h
    · rfl
    · exact absurd j.2 h
  rw [← hsumG, sum_fin_two_mul']
  let F : Fin m → α := fun ℓ ↦ G ⟨ℓ.val, by omega⟩ + G ⟨ℓ.val + m, by omega⟩
  change ∑ ℓ : Fin m, F ℓ = _
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin m))]
  congr 1
  · dsimp only [F, G]
    simp [NeZero.ne m]
  · refine Finset.sum_bij
      (fun ℓ hℓ ↦ (⟨ℓ, Fin.val_ne_of_ne (Finset.mem_erase.mp hℓ).1⟩ :
        {ℓ : Fin m // ℓ.val ≠ 0}))
      (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ Subtype.ext_iff.mp h)
      (fun ℓ _ ↦ ⟨ℓ.1, Finset.mem_erase.mpr ⟨Fin.ne_of_val_ne ℓ.2, Finset.mem_univ _⟩, rfl⟩)
      (fun ℓ hℓ ↦ ?_)
    have h1 : ℓ.val ≠ 0 := Fin.val_ne_of_ne (Finset.mem_erase.mp hℓ).1
    have h2 : ℓ.val + m ≠ 0 := by omega
    dsimp only [F, G]
    split_ifs
    rfl

/-- **Weighted two-grid approximation property for the zero-frequency deflated circulant**: holds
for all `m ≥ 1` (including `m = 1`, where the coarse deflated space is zero-dimensional). -/
theorem satisfiesWeightedApproxProp_deflatedCirculant (m : ℕ) [NeZero m]
    {f p : C(AddCircle (2 * Real.pi), ℂ)} {c_f κ : ℝ}
    (hf_pos : ∀ j : Fin (2 * m), j.val ≠ 0 → 0 < (f (AddCircle.fourierGridNode (2 * m) j)).re)
    (hp : ∀ θ, 0 < ‖p θ‖ ^ 2 + ‖p (θ + (Real.pi : AddCircle (2 * Real.pi)))‖ ^ 2)
    (hc : 0 < c_f)
    (hκ_pair : ∀ ℓ : Fin m, ℓ.val ≠ 0 →
      let ϑ := AddCircle.fourierGridNode (2 * m) ⟨ℓ.val, by omega⟩
      c_f / (‖p ϑ‖ ^ 2 + ‖p (ϑ + (Real.pi : AddCircle (2 * Real.pi)))‖ ^ 2) *
        (‖p (ϑ + (Real.pi : AddCircle (2 * Real.pi)))‖ ^ 2 / (f ϑ).re +
          ‖p ϑ‖ ^ 2 / (f (ϑ + (Real.pi : AddCircle (2 * Real.pi)))).re) ≤ κ)
    (hκ_pi : c_f / (f (Real.pi : AddCircle (2 * Real.pi))).re ≤ κ) :
    SatisfiesWeightedApproxProp (deflatedCirculant (2 * m) f)
      ((c_f : ℂ) • 1) (deflatedProlongation m p) κ := by
  have hm_pos := NeZero.pos m
  have _ : NeZero (2 * m) := ⟨by omega⟩
  rw [satisfiesWeightedApproxProp_smul_one_iff]
  intro u
  let w : {ℓ : Fin m // ℓ.val ≠ 0} → ℂ := fun ℓ ↦
    have hℓ_lt := ℓ.1.isLt
    let ϑ := AddCircle.fourierGridNode (2 * m) (Fin.mk (n := 2 * m) ℓ.1.val (by omega))
    let a := p ϑ
    let b := p (ϑ + (Real.pi : AddCircle (2 * Real.pi)))
    (star a * u ⟨Fin.mk (n := 2 * m) ℓ.1.val (by omega), ℓ.2⟩ +
      star b * u ⟨Fin.mk (n := 2 * m) (ℓ.1.val + m) (by omega), by dsimp; omega⟩) /
      ((‖a‖ ^ 2 + ‖b‖ ^ 2 : ℝ) : ℂ)
  let v : {ℓ : Fin m // ℓ.val ≠ 0} → ℂ := fun ℓ ↦ (Real.sqrt 2 : ℂ) * w ℓ
  refine ⟨v, ?_⟩
  have hquad_rhs : (star u ⬝ᵥ (deflatedCirculant (2 * m) f *ᵥ u)).re =
      ∑ j : {j : Fin (2 * m) // j.val ≠ 0},
        (f (AddCircle.fourierGridNode (2 * m) j.1)).re * ‖u j‖ ^ 2 := by
    rw [deflatedCirculant_eq_diagonal, dotProduct, Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [mulVec_diagonal]
    have hmul : star (u j) * (f (AddCircle.fourierGridNode (2 * m) j.1) * u j) =
        f (AddCircle.fourierGridNode (2 * m) j.1) * ((‖u j‖ ^ 2 : ℝ) : ℂ) := by
      calc star (u j) * (f (AddCircle.fourierGridNode (2 * m) j.1) * u j)
          = f (AddCircle.fourierGridNode (2 * m) j.1) * (star (u j) * u j) := by ring
        _ = f (AddCircle.fourierGridNode (2 * m) j.1) * ((‖u j‖ ^ 2 : ℝ) : ℂ) := by
              rw [RCLike.star_def, Complex.conj_mul', ← Complex.ofReal_pow]
    change (star (u j) * (f (AddCircle.fourierGridNode (2 * m) j.1) * u j)).re = _
    rw [hmul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  rw [re_dotProduct_self_eq_sum_norm_sq, hquad_rhs, sum_deflated_two_mul m,
    sum_deflated_two_mul m, mul_add, mul_add, Finset.mul_sum, Finset.mul_sum]
  refine add_le_add ?_ (Finset.sum_le_sum fun ℓ _ ↦ ?_)
  · set j_pi : {j : Fin (2 * m) // j.val ≠ 0} :=
      ⟨Fin.mk (n := 2 * m) m (by omega), NeZero.ne m⟩
    have hPv_pi : (deflatedProlongation m p *ᵥ v) j_pi = 0 := by
      rw [mulVec, dotProduct]
      refine Finset.sum_eq_zero fun ℓ _ ↦ ?_
      rw [deflatedProlongation_apply]
      have hmod : j_pi.1.val % m ≠ ℓ.1.val := by
        dsimp [j_pi]; rw [Nat.mod_self]; exact ℓ.2.symm
      simp [hmod]
    simp only [Pi.sub_apply, hPv_pi, sub_zero]
    have hnode_pi : AddCircle.fourierGridNode (2 * m) j_pi.1 =
        (Real.pi : AddCircle (2 * Real.pi)) := AddCircle.fourierGridNode_two_mul_half m
    have hf_pi_pos : 0 < (f (Real.pi : AddCircle (2 * Real.pi))).re := by
      rw [← hnode_pi]; exact hf_pos j_pi.1 j_pi.2
    rw [hnode_pi]
    have hle := mul_le_mul_of_nonneg_right ((div_le_iff₀ hf_pi_pos).mp hκ_pi)
      (sq_nonneg ‖u j_pi‖)
    linarith
  · have hℓ_lt := ℓ.1.isLt
    set j₀ : {j : Fin (2 * m) // j.val ≠ 0} :=
      ⟨Fin.mk (n := 2 * m) ℓ.1.val (by omega), ℓ.2⟩
    set j₁ : {j : Fin (2 * m) // j.val ≠ 0} :=
      ⟨Fin.mk (n := 2 * m) (ℓ.1.val + m) (by omega), by dsimp; omega⟩
    have hsq2 : (Real.sqrt 2 : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr zero_lt_two)
    have hPv₀ : (deflatedProlongation m p *ᵥ v) j₀ =
        p (AddCircle.fourierGridNode (2 * m) j₀.1) * w ℓ := by
      rw [mulVec, dotProduct, Finset.sum_eq_single ℓ]
      · rw [deflatedProlongation_apply]
        have hmod : j₀.1.val % m = ℓ.1.val := Nat.mod_eq_of_lt ℓ.1.isLt
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hmod h]; dsimp only [v]; field_simp [hsq2]
      · intro k _ hk; rw [deflatedProlongation_apply]
        have hmod : j₀.1.val % m ≠ k.1.val := by
          dsimp [j₀]; rw [Nat.mod_eq_of_lt ℓ.1.isLt]
          exact fun hEq ↦ hk (Subtype.ext (Fin.ext hEq.symm))
        simp [hmod]
      · exact fun h ↦ absurd (Finset.mem_univ _) h
    have hPv₁ : (deflatedProlongation m p *ᵥ v) j₁ =
        p (AddCircle.fourierGridNode (2 * m) j₁.1) * w ℓ := by
      rw [mulVec, dotProduct, Finset.sum_eq_single ℓ]
      · rw [deflatedProlongation_apply]
        have hmod : j₁.1.val % m = ℓ.1.val := by
          dsimp [j₁]; rw [Nat.add_mod_right, Nat.mod_eq_of_lt ℓ.1.isLt]
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hmod h]; dsimp only [v]; field_simp [hsq2]
      · intro k _ hk; rw [deflatedProlongation_apply]
        have hmod : j₁.1.val % m ≠ k.1.val := by
          dsimp [j₁]; rw [Nat.add_mod_right, Nat.mod_eq_of_lt ℓ.1.isLt]
          exact fun hEq ↦ hk (Subtype.ext (Fin.ext hEq.symm))
        simp [hmod]
      · exact fun h ↦ absurd (Finset.mem_univ _) h
    simp only [Pi.sub_apply, hPv₀]
    rw [hPv₁]
    have hnode₁ : AddCircle.fourierGridNode (2 * m) j₁.1 =
        AddCircle.fourierGridNode (2 * m) j₀.1 + (Real.pi : AddCircle (2 * Real.pi)) :=
      AddCircle.fourierGridNode_two_mul_add m ℓ.1
    rw [hnode₁]
    have hf₁ : 0 < (f (AddCircle.fourierGridNode (2 * m) j₀.1 +
        (Real.pi : AddCircle (2 * Real.pi)))).re := by
      rw [← hnode₁]; exact hf_pos j₁.1 j₁.2
    exact two_dim_block_bound_nonsing
      (hp (AddCircle.fourierGridNode (2 * m) j₀.1))
      (hf_pos j₀.1 j₀.2) hf₁ hc (hκ_pair ℓ.1 ℓ.2) (u j₀) (u j₁)

/-- **Punctured-supremum two-grid approximation bound for the zero-frequency deflated circulant**:
when `f(0) = 0`, `Re f(θ) > 0` for `θ ≠ 0`, and `limsup_{θ → 0} ‖p(θ + π)‖ ^ 2 / Re f(θ) < ⊤`,
`(deflatedCirculant (2 * m) f, deflatedProlongation m p)` satisfies the `((c_f : ℂ) • 1)`-weighted
approximation property with constant `2 * c_f * M_{p, f} * S_p`. -/
theorem satisfiesWeightedApproxProp_deflatedCirculant_of_limsup_lt_top (m : ℕ) [NeZero m]
    {f p : C(AddCircle (2 * Real.pi), ℂ)} {c_f : ℝ}
    (hf0 : f 0 = 0)
    (hf_pos : ∀ θ : AddCircle (2 * Real.pi), θ ≠ 0 → 0 < (f θ).re)
    (hp : ∀ θ, 0 < ‖p θ‖ ^ 2 + ‖p (θ + (Real.pi : AddCircle (2 * Real.pi)))‖ ^ 2)
    (hlim : Filter.limsup
      (fun θ : AddCircle (2 * Real.pi) ↦
        ((‖p (θ + (Real.pi : AddCircle (2 * Real.pi)))‖ ^ 2 / (f θ).re : ℝ) : EReal))
      (nhdsWithin 0 {0}ᶜ) < ⊤)
    (hc : 0 < c_f) :
    SatisfiesWeightedApproxProp (deflatedCirculant (2 * m) f) ((c_f : ℂ) • 1)
      (deflatedProlongation m p)
      (2 * c_f *
        sSup ((fun θ : AddCircle (2 * Real.pi) ↦
          ‖p (θ + (Real.pi : AddCircle (2 * Real.pi)))‖ ^ 2 / (f θ).re) '' {θ | θ ≠ 0}) *
        sSup ((fun θ : AddCircle (2 * Real.pi) ↦
          (‖p θ‖ ^ 2 + ‖p (θ + (Real.pi : AddCircle (2 * Real.pi)))‖ ^ 2)⁻¹) '' Set.univ)) := by
  have hm_pos := NeZero.pos m
  have _ : NeZero (2 * m) := ⟨by omega⟩
  obtain ⟨hM_nn, hS_pos, hle_M, hle_S⟩ := punctured_sup_properties hf_pos hp hlim
  set M := sSup ((fun θ : AddCircle (2 * Real.pi) ↦
    ‖p (θ + (Real.pi : AddCircle (2 * Real.pi)))‖ ^ 2 / (f θ).re) '' {θ | θ ≠ 0})
  set S := sSup ((fun θ : AddCircle (2 * Real.pi) ↦
    (‖p θ‖ ^ 2 + ‖p (θ + (Real.pi : AddCircle (2 * Real.pi)))‖ ^ 2)⁻¹) '' Set.univ)
  have hgrid_ne (j : Fin (2 * m)) (hj : j.val ≠ 0) :
      AddCircle.fourierGridNode (2 * m) j ≠ 0 := by
    rwa [Ne, AddCircle.fourierGridNode_eq_zero_iff]
  refine satisfiesWeightedApproxProp_deflatedCirculant m
    (fun j hj ↦ hf_pos _ (hgrid_ne j hj)) hp hc (fun ℓ hℓ ↦ ?_) ?_
  · have hℓ_lt := ℓ.isLt
    set ϑ := AddCircle.fourierGridNode (2 * m) (Fin.mk (n := 2 * m) ℓ.val (by omega))
    have hϑ_ne : ϑ ≠ 0 := hgrid_ne (Fin.mk (n := 2 * m) ℓ.val (by omega)) hℓ
    have hϑ1_ne : ϑ + (Real.pi : AddCircle (2 * Real.pi)) ≠ 0 := by
      rw [← AddCircle.fourierGridNode_two_mul_add]
      exact hgrid_ne (Fin.mk (n := 2 * m) (ℓ.val + m) (by omega)) (by dsimp; omega)
    have hshift : ϑ + (Real.pi : AddCircle (2 * Real.pi)) +
        (Real.pi : AddCircle (2 * Real.pi)) = ϑ := by
      rw [add_assoc, AddCircle.pi_add_pi_addCircle, add_zero]
    have hb_le := hle_M ϑ hϑ_ne
    have ha_le : ‖p ϑ‖ ^ 2 / (f (ϑ + (Real.pi : AddCircle (2 * Real.pi)))).re ≤ M := by
      simpa [hshift] using hle_M (ϑ + (Real.pi : AddCircle (2 * Real.pi))) hϑ1_ne
    have hD_le := hle_S ϑ
    calc c_f / (‖p ϑ‖ ^ 2 + ‖p (ϑ + (Real.pi : AddCircle (2 * Real.pi)))‖ ^ 2) *
          (‖p (ϑ + (Real.pi : AddCircle (2 * Real.pi)))‖ ^ 2 / (f ϑ).re +
            ‖p ϑ‖ ^ 2 / (f (ϑ + (Real.pi : AddCircle (2 * Real.pi)))).re)
        = c_f * (‖p ϑ‖ ^ 2 + ‖p (ϑ + (Real.pi : AddCircle (2 * Real.pi)))‖ ^ 2)⁻¹ *
            (‖p (ϑ + (Real.pi : AddCircle (2 * Real.pi)))‖ ^ 2 / (f ϑ).re +
              ‖p ϑ‖ ^ 2 / (f (ϑ + (Real.pi : AddCircle (2 * Real.pi)))).re) := by ring
      _ ≤ c_f * S * (M + M) := by
            refine mul_le_mul (mul_le_mul_of_nonneg_left hD_le hc.le) (add_le_add hb_le ha_le)
              (add_nonneg (div_nonneg (sq_nonneg _) (hf_pos ϑ hϑ_ne).le)
                (div_nonneg (sq_nonneg _) (hf_pos _ hϑ1_ne).le))
              (mul_nonneg hc.le hS_pos.le)
      _ = 2 * c_f * M * S := by ring
  · have hp_pi0 : p (Real.pi : AddCircle (2 * Real.pi)) = 0 := by
      simpa using AddCircle.eq_zero_of_limsup_norm_sq_div_lt_top hf0 hf_pos hlim
    have hp0_pos : 0 < ‖p 0‖ ^ 2 := by simpa [hp_pi0] using hp 0
    have hp0_ne : p 0 ≠ 0 := by intro h; simp [h] at hp0_pos
    have hf_pi_pos : 0 < (f (Real.pi : AddCircle (2 * Real.pi))).re :=
      hf_pos _ AddCircle.pi_ne_zero_addCircle
    have h1 : ‖p 0‖ ^ 2 / (f (Real.pi : AddCircle (2 * Real.pi))).re ≤ M := by
      simpa [AddCircle.pi_add_pi_addCircle] using
        hle_M (Real.pi : AddCircle (2 * Real.pi)) AddCircle.pi_ne_zero_addCircle
    have h2 : (‖p 0‖ ^ 2)⁻¹ ≤ S := by simpa [hp_pi0] using hle_S 0
    have hinv : 1 / (f (Real.pi : AddCircle (2 * Real.pi))).re ≤ M * S := by
      calc 1 / (f (Real.pi : AddCircle (2 * Real.pi))).re
          = (‖p 0‖ ^ 2 / (f (Real.pi : AddCircle (2 * Real.pi))).re) * (‖p 0‖ ^ 2)⁻¹ := by
              field_simp [hp0_ne]
        _ ≤ M * S := mul_le_mul h1 h2 (inv_nonneg.mpr hp0_pos.le) hM_nn
    calc c_f / (f (Real.pi : AddCircle (2 * Real.pi))).re
        = c_f * (1 / (f (Real.pi : AddCircle (2 * Real.pi))).re) := by ring
      _ ≤ c_f * (2 * M * S) :=
            mul_le_mul_of_nonneg_left (by linarith [mul_nonneg hM_nn hS_pos.le]) hc.le
      _ = 2 * c_f * M * S := by ring

end Matrix

end PaperLib
