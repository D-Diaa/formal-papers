module

public import PaperLib.Analysis.Spectral.PointScatterer.TorusLaplacian
public import PaperLib.Analysis.UnboundedOperator.SelfAdjointExtension
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import TauCeti.Analysis.Fourier.Monomial

/-!
# Point-Scatterer Self-Adjoint Extensions and Spectral Equation on the 2-Torus

One-parameter family of self-adjoint point-scatterer Laplacians $-\Delta_\varphi$ on
`UnitAddTorus (Fin 2)` extending the punctured Laplacian `puncturedLaplacian x₀`, together with
exact eigenspace and Green's-function spectral characterizations:

1. **Deficiency basis and self-adjoint extensions**: `deficiencyPlusVec` and `deficiencyMinusVec`
   (normalized via `pointScattererSpectralNorm = ∑' n, r₂(n) / (n² + 1)`), defining
   `pointScattererLaplacian x₀ φ`, establishing self-adjointness, exhaustiveness over all
   self-adjoint extensions of `puncturedLaplacian x₀`, and the Friedrichs/free-Laplacian
   identification `pointScattererLaplacian x₀ Real.pi = posLaplacian`.
2. **Unperturbed ("old") Laplace eigenspaces**: for every sum of two squares `n`,
   `laplaceEigenspace n` has dimension `Nat.r2 n`, `oldEigenspace x₀ n` (the kernel of point
   evaluation at `x₀` inside `laplaceEigenspace n`) has dimension `Nat.r2 n - 1`, and for
   `Real.cos (φ / 2) ≠ 0`, the `n`-eigenspace of `pointScattererLaplacian x₀ φ` equals
   `oldEigenspace x₀ n`.
3. **New eigenvalues, spectral equation, and momentum distribution**: for
   `lam : ℝ` avoiding `Nat.IsSumTwoSq` and `Real.cos (φ / 2) ≠ 0`, `resolventKernel x₀ lam _`
   lies in `(pointScattererLaplacian x₀ φ).domain` if and only if
   `pointScattererSpectralFn lam = pointScattererSpectralNorm * Real.tan (φ / 2)`, giving a simple
   eigenspace spanned by `resolventKernel x₀ lam _`, together with the `L²`-normalized Green's
   function `normalizedResolventKernel` and its Fourier momentum distribution.

## Main declarations

* `UnitAddTorus.deficiencyPlusVec`, `UnitAddTorus.deficiencyMinusVec`,
  `UnitAddTorus.deficiencyPlusVec_mem_deficiencyPlus`,
  `UnitAddTorus.deficiencyMinusVec_mem_deficiencyMinus`, `UnitAddTorus.deficiencyPlusVec_ne_zero`,
  `UnitAddTorus.deficiencyMinusVec_ne_zero`, `UnitAddTorus.pointScattererSpectralNorm`,
  `UnitAddTorus.summable_r2_div_sq_add_one`, `UnitAddTorus.pointScattererSpectralNorm_pos`,
  `UnitAddTorus.norm_sq_deficiencyPlusVec`, `UnitAddTorus.norm_sq_deficiencyMinusVec`,
  `UnitAddTorus.norm_deficiencyPlusVec_eq_norm_deficiencyMinusVec`:
  deficiency vectors and norm.
* `UnitAddTorus.pointScattererLaplacian`,
  `UnitAddTorus.puncturedLaplacian_le_pointScattererLaplacian`,
  `UnitAddTorus.pointScattererLaplacian_le_adjoint`,
  `UnitAddTorus.isSelfAdjoint_pointScattererLaplacian`,
  `UnitAddTorus.exists_pointScattererLaplacian_of_isSelfAdjoint`,
  `UnitAddTorus.pointScattererLaplacian_pi_eq_posLaplacian`: one-parameter self-adjoint
  extensions $-\Delta_\varphi$ on $\mathbb{T}^2$.
* `UnitAddTorus.laplaceEigenspace`, `UnitAddTorus.mem_laplaceEigenspace_iff`,
  `UnitAddTorus.mem_laplaceEigenspace_iff_mFourierCoeff`, `UnitAddTorus.finrank_laplaceEigenspace`,
  `UnitAddTorus.oldEigenspace`, `UnitAddTorus.mem_oldEigenspace_iff`,
  `UnitAddTorus.finrank_oldEigenspace`,
  `UnitAddTorus.pointScattererLaplacian_eigenvector_of_sumTwoSq_iff`: old Laplace eigenspaces.
* `UnitAddTorus.pointScattererSpectralFn`,
  `UnitAddTorus.resolventKernel_mem_pointScattererLaplacian_iff`,
  `UnitAddTorus.pointScattererLaplacian_resolventKernel_eq`,
  `UnitAddTorus.pointScattererLaplacian_eigenvector_of_not_sumTwoSq_iff`,
  `UnitAddTorus.normalizedResolventKernel`, `UnitAddTorus.norm_normalizedResolventKernel`,
  `UnitAddTorus.norm_sq_resolventKernel_eq_tsum`,
  `UnitAddTorus.norm_sq_mFourierCoeff_normalizedResolventKernel`,
  `UnitAddTorus.mFourierCoeff_resolventKernel_zero`: new eigenvalues, spectral equation, and
  normalized momentum distribution.

## Formalization notes

None.

## References

* S. Albeverio, F. Gesztesy, R. Høegh-Krohn, and H. Holden, *Solvable Models in Quantum Mechanics*,
  2nd ed., AMS Chelsea Publishing (2005).
* P. Šeba, *Wave chaos in singular quantum billiard*, Phys. Rev. Lett. 64 (1990), 1855–1858.
* S. Shigehara, *Conditions for the appearance of wave chaos in quantum singular systems with a
  pointlike scatterer*, Phys. Rev. E 50 (1994), 4357–4370.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Metric Set Topology
open Nat (IsSumTwoSq r2 r2_pos_iff r2_eq_zero_iff r2_zero)
open scoped ComplexConjugate ENNReal InnerProductSpace LinearPMap NNReal Real

namespace UnitAddTorus

/-! ### 0. Internal Fiber-Summation, Trigonometric, and Lattice Tail Helpers -/

section Helpers

private def fiberMap (k : Fin 2 → ℤ) : ℕ := (k 0 ^ 2 + k 1 ^ 2).toNat

private lemma fiberMap_eq_iff (k : Fin 2 → ℤ) (n : ℕ) :
    fiberMap k = n ↔ k 0 ^ 2 + k 1 ^ 2 = (n : ℤ) := by
  have hnn : 0 ≤ k 0 ^ 2 + k 1 ^ 2 := by positivity
  constructor
  · intro h
    have hz : ((fiberMap k : ℕ) : ℤ) = (n : ℤ) := congrArg Nat.cast h
    rwa [fiberMap, Int.toNat_of_nonneg hnn] at hz
  · intro h
    exact Int.ofNat.inj (by
      change ((fiberMap k : ℕ) : ℤ) = (n : ℤ)
      rw [fiberMap, Int.toNat_of_nonneg hnn, h])

private lemma modeEnergy_eq_fiberMap (k : Fin 2 → ℤ) :
    modeEnergy k = (fiberMap k : ℝ) :=
  modeEnergy_eq_natCast k

private lemma int_abs_le_sq (x : ℤ) : -(x ^ 2) ≤ x ∧ x ≤ x ^ 2 := by
  rcases Int.lt_trichotomy x 0 with hx | rfl | hx
  · have hle : x ≤ -1 := Int.le_sub_one_of_lt hx
    constructor <;> nlinarith
  · simp
  · have hge : 1 ≤ x := Int.add_one_le_iff.mpr hx
    constructor <;> nlinarith

private def latticeShellFinset (n : ℕ) : Finset (Fin 2 → ℤ) :=
  let box := Finset.Icc (-(n : ℤ)) (n : ℤ) ×ˢ Finset.Icc (-(n : ℤ)) (n : ℤ)
  (box.filter fun p : ℤ × ℤ ↦ p.1 ^ 2 + p.2 ^ 2 = (n : ℤ)).image fun p ↦ ![p.1, p.2]

private lemma mem_latticeShellFinset_iff (n : ℕ) (k : Fin 2 → ℤ) :
    k ∈ latticeShellFinset n ↔ fiberMap k = n := by
  rw [fiberMap_eq_iff]
  simp only [latticeShellFinset, Finset.mem_image, Finset.mem_filter, Finset.mem_product,
    Finset.mem_Icc]
  constructor
  · rintro ⟨⟨a, b⟩, ⟨_, hab⟩, rfl⟩
    simpa using hab
  · intro hk
    refine ⟨(k 0, k 1), ⟨⟨?_, ?_⟩, hk⟩, funext fun i ↦ by fin_cases i <;> rfl⟩
    · have hk0 := int_abs_le_sq (k 0)
      have hsq : k 0 ^ 2 ≤ (n : ℤ) := by linarith [sq_nonneg (k 1)]
      exact ⟨by linarith [hk0.1], by linarith [hk0.2]⟩
    · have hk1 := int_abs_le_sq (k 1)
      have hsq : k 1 ^ 2 ≤ (n : ℤ) := by linarith [sq_nonneg (k 0)]
      exact ⟨by linarith [hk1.1], by linarith [hk1.2]⟩

private lemma card_latticeShellFinset (n : ℕ) :
    (latticeShellFinset n).card = r2 n := by
  rw [latticeShellFinset, Finset.card_image_of_injective]
  · exact (Nat.r2_eq_card_int_sq_add_sq n).symm
  · intro p q h
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
    exact Prod.ext h0 h1

private def fiberEquiv (n : ℕ) :
    {k : Fin 2 → ℤ // fiberMap k = n} ≃ ↥(latticeShellFinset n) where
  toFun k := ⟨k.1, (mem_latticeShellFinset_iff n k.1).mpr k.2⟩
  invFun k := ⟨k.1, (mem_latticeShellFinset_iff n k.1).mp k.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private lemma tsum_comp_fiberMap_eq {g : ℕ → ℝ}
    (hsum : Summable fun k : Fin 2 → ℤ ↦ g (fiberMap k)) :
    Summable (fun n : ℕ ↦ (r2 n : ℝ) * g n) ∧
      ∑' k : Fin 2 → ℤ, g (fiberMap k) = ∑' n : ℕ, (r2 n : ℝ) * g n := by
  let e : (Σ n : ℕ, {k : Fin 2 → ℤ // fiberMap k = n}) ≃ (Fin 2 → ℤ) :=
    Equiv.sigmaFiberEquiv fiberMap
  let f : (Fin 2 → ℤ) → ℝ := fun k ↦ g (fiberMap k)
  have hS : HasSum (f ∘ ⇑e) (∑' k : Fin 2 → ℤ, f k) :=
    (e.hasSum_iff (f := f)).mpr hsum.hasSum
  have hS' : HasSum (fun p : Σ n : ℕ, {k : Fin 2 → ℤ // fiberMap k = n} ↦ g p.1)
      (∑' k : Fin 2 → ℤ, f k) := by
    refine hS.congr_fun fun p ↦ ?_
    dsimp only [Function.comp_def, f, e]
    rw [Equiv.sigmaFiberEquiv_apply, p.2.2]
  have hfib : ∀ n : ℕ, HasSum (fun _ : {k : Fin 2 → ℤ // fiberMap k = n} ↦ g n)
      ((r2 n : ℝ) * g n) := fun n ↦ by
    let _ : Fintype {k : Fin 2 → ℤ // fiberMap k = n} := Fintype.ofEquiv _ (fiberEquiv n).symm
    have hcard : Fintype.card {k : Fin 2 → ℤ // fiberMap k = n} = r2 n := by
      rw [Fintype.card_congr (fiberEquiv n), Fintype.card_coe, card_latticeShellFinset]
    simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard] using
      hasSum_fintype (fun _ : {k : Fin 2 → ℤ // fiberMap k = n} ↦ g n)
  have hN : HasSum (fun n : ℕ ↦ (r2 n : ℝ) * g n) (∑' k : Fin 2 → ℤ, f k) :=
    hS'.sigma hfib
  exact ⟨hN.summable, hN.tsum_eq.symm⟩

private lemma mFourier_apply_zero (k : Fin 2 → ℤ) :
    mFourier k (0 : UnitAddTorus (Fin 2)) = 1 := by
  have hmul : mFourier k (0 : UnitAddTorus (Fin 2)) =
      mFourier k (0 : UnitAddTorus (Fin 2)) * mFourier k (0 : UnitAddTorus (Fin 2)) := by
    simpa only [add_zero] using mFourier_apply_add k 0 0
  have hne : mFourier k (0 : UnitAddTorus (Fin 2)) ≠ 0 := fun h ↦ by
    have hn := norm_mFourier_apply k (0 : UnitAddTorus (Fin 2))
    rw [h, norm_zero] at hn
    exact zero_ne_one hn
  exact mul_left_cancel₀ hne (by simpa only [mul_one] using hmul.symm)

private lemma circleExp_eq_half_angle (φ : ℝ) :
    (Circle.exp φ : ℂ) =
      ((2 * Real.cos (φ / 2) ^ 2 - 1 : ℝ) : ℂ) +
        ((2 * Real.sin (φ / 2) * Real.cos (φ / 2) : ℝ) : ℂ) * Complex.I := by
  have hcos : Real.cos φ = 2 * Real.cos (φ / 2) ^ 2 - 1 := by
    simpa only [mul_div_cancel₀ _ (two_ne_zero : (2 : ℝ) ≠ 0)] using Real.cos_two_mul (φ / 2)
  have hsin : Real.sin φ = 2 * Real.sin (φ / 2) * Real.cos (φ / 2) := by
    simpa only [mul_div_cancel₀ _ (two_ne_zero : (2 : ℝ) ≠ 0)] using Real.sin_two_mul (φ / 2)
  rw [Circle.coe_exp, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, hcos, hsin]

private lemma one_add_circleExp_ne_zero {φ : ℝ} (hφ : Real.cos (φ / 2) ≠ 0) :
    1 + (Circle.exp φ : ℂ) ≠ 0 := by
  rw [circleExp_eq_half_angle]
  have hfac : 1 + (((2 * Real.cos (φ / 2) ^ 2 - 1 : ℝ) : ℂ) +
      ((2 * Real.sin (φ / 2) * Real.cos (φ / 2) : ℝ) : ℂ) * Complex.I) =
      2 * (Real.cos (φ / 2) : ℂ) *
        ((Real.cos (φ / 2) : ℂ) + (Real.sin (φ / 2) : ℂ) * Complex.I) := by
    push_cast; ring
  rw [hfac]
  refine mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr hφ)) ?_
  intro h0
  have hre := congrArg Complex.re h0
  have him := congrArg Complex.im h0
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
    Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero, Complex.zero_re] at hre
  simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, mul_zero,
    Complex.ofReal_re, Complex.I_im, mul_one, zero_add, Complex.zero_im] at him
  nlinarith [Real.cos_sq_add_sin_sq (φ / 2)]

private lemma I_mul_one_sub_circleExp_div {φ : ℝ} (hφ : Real.cos (φ / 2) ≠ 0) :
    Complex.I * (1 - (Circle.exp φ : ℂ)) / (1 + (Circle.exp φ : ℂ)) = (Real.tan (φ / 2) : ℂ) := by
  have hden := one_add_circleExp_ne_zero hφ
  rw [div_eq_iff hden, circleExp_eq_half_angle, Real.tan_eq_sin_div_cos, Complex.ofReal_div]
  set c : ℂ := (Real.cos (φ / 2) : ℂ)
  set s : ℂ := (Real.sin (φ / 2) : ℂ)
  have hc : c ≠ 0 := Complex.ofReal_ne_zero.mpr hφ
  simp only [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_ofNat,
    Complex.ofReal_one]
  change Complex.I * (1 - ((2 * c ^ 2 - 1) + (2 * s * c) * Complex.I)) =
    (s / c) * (1 + ((2 * c ^ 2 - 1) + (2 * s * c) * Complex.I))
  have hcs : c ^ 2 + s ^ 2 = 1 := by
    simp [c, s]
  field_simp [hc]
  ring_nf
  simp only [Complex.I_sq]
  linear_combination -2 * Complex.I * c * hcs

private lemma exists_finset_modeEnergy_gt (R : ℝ) :
    ∃ B : Finset (Fin 2 → ℤ), ∀ k : Fin 2 → ℤ, k ∉ B → R < modeEnergy k ∧ 1 ≤ modeEnergy k := by
  let M : ℕ := ⌈max R 1⌉₊ + 1
  let B : Finset (Fin 2 → ℤ) :=
    Fintype.piFinset fun _ : Fin 2 ↦ Finset.Icc (-(M : ℤ)) (M : ℤ)
  refine ⟨B, fun k hk ↦ ?_⟩
  simp only [B, Fintype.mem_piFinset, Finset.mem_Icc, not_forall, not_and, not_le] at hk
  obtain ⟨i, hi⟩ := hk
  have habs : (M : ℝ) < |(k i : ℝ)| := by
    rcases le_or_gt (-(M : ℤ)) (k i) with hle | hlt
    · exact (by exact_mod_cast hi hle : (M : ℝ) < (k i : ℝ)).trans_le (le_abs_self _)
    · have : (M : ℤ) < -(k i) := by omega
      exact (by exact_mod_cast this : (M : ℝ) < -(k i : ℝ)).trans_le (neg_le_abs (k i : ℝ))
  have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast (by omega : 1 ≤ M)
  have hMR : max R 1 < (M : ℝ) :=
    (Nat.le_ceil _).trans_lt (by exact_mod_cast (by omega : ⌈max R 1⌉₊ < M))
  have hsq : (M : ℝ) ^ 2 ≤ (k i : ℝ) ^ 2 := by
    rw [← sq_abs (k i : ℝ)]
    exact pow_le_pow_left₀ (by positivity) habs.le 2
  have hM_le_sq : (M : ℝ) ≤ (M : ℝ) ^ 2 := by nlinarith
  have hki_le : (k i : ℝ) ^ 2 ≤ modeEnergy k := by
    rw [modeEnergy_apply]
    fin_cases i
    · exact le_add_of_nonneg_right (sq_nonneg _)
    · exact le_add_of_nonneg_left (sq_nonneg _)
  have hgt : max R 1 < modeEnergy k := by linarith
  exact ⟨(le_max_left R 1).trans_lt hgt, ((le_max_right R 1).trans_lt hgt).le⟩

end Helpers

/-! ### 1. Deficiency Basis and One-Parameter Self-Adjoint Extensions $-\Delta_\varphi$ -/

section Extensions

/-- Positive deficiency vector $v_+ = g_i(\cdot\,; x_0) \in K_+(T_{x_0})$. -/
def deficiencyPlusVec (x₀ : UnitAddTorus (Fin 2)) : TorusL2 :=
  resolventKernel x₀ Complex.I I_not_mem_sumTwoSq

/-- Definitional formula for `deficiencyPlusVec`. -/
theorem deficiencyPlusVec_def (x₀ : UnitAddTorus (Fin 2)) :
    deficiencyPlusVec x₀ = resolventKernel x₀ Complex.I I_not_mem_sumTwoSq := by rfl

/-- Negative deficiency vector $v_- = g_{-i}(\cdot\,; x_0) \in K_-(T_{x_0})$. -/
def deficiencyMinusVec (x₀ : UnitAddTorus (Fin 2)) : TorusL2 :=
  resolventKernel x₀ (-Complex.I) neg_I_not_mem_sumTwoSq

/-- Definitional formula for `deficiencyMinusVec`. -/
theorem deficiencyMinusVec_def (x₀ : UnitAddTorus (Fin 2)) :
    deficiencyMinusVec x₀ = resolventKernel x₀ (-Complex.I) neg_I_not_mem_sumTwoSq := by rfl

/-- `deficiencyPlusVec x₀` lies in the positive deficiency subspace
`(puncturedLaplacian x₀).deficiencyPlus`. -/
theorem deficiencyPlusVec_mem_deficiencyPlus (x₀ : UnitAddTorus (Fin 2)) :
    deficiencyPlusVec x₀ ∈ (puncturedLaplacian x₀).deficiencyPlus :=
  resolventKernel_mem_deficiencySubspace x₀ Complex.I I_not_mem_sumTwoSq

/-- `deficiencyMinusVec x₀` lies in the negative deficiency subspace
`(puncturedLaplacian x₀).deficiencyMinus`. -/
theorem deficiencyMinusVec_mem_deficiencyMinus (x₀ : UnitAddTorus (Fin 2)) :
    deficiencyMinusVec x₀ ∈ (puncturedLaplacian x₀).deficiencyMinus :=
  resolventKernel_mem_deficiencySubspace x₀ (-Complex.I) neg_I_not_mem_sumTwoSq

/-- `deficiencyPlusVec x₀` is nonzero in `TorusL2`. -/
theorem deficiencyPlusVec_ne_zero (x₀ : UnitAddTorus (Fin 2)) :
    deficiencyPlusVec x₀ ≠ 0 :=
  resolventKernel_ne_zero x₀ Complex.I I_not_mem_sumTwoSq

/-- `deficiencyMinusVec x₀` is nonzero in `TorusL2`. -/
theorem deficiencyMinusVec_ne_zero (x₀ : UnitAddTorus (Fin 2)) :
    deficiencyMinusVec x₀ ≠ 0 :=
  resolventKernel_ne_zero x₀ (-Complex.I) neg_I_not_mem_sumTwoSq

/-- Spectral norm constant $\sum_{n=0}^{\infty} r_2(n) / (n^2 + 1) = \|v_{\pm}\|_{L^2}^2$. -/
def pointScattererSpectralNorm : ℝ :=
  ∑' n : ℕ, (r2 n : ℝ) / ((n : ℝ) ^ 2 + 1)

/-- Definitional formula for `pointScattererSpectralNorm`. -/
theorem pointScattererSpectralNorm_def :
    pointScattererSpectralNorm = ∑' n : ℕ, (r2 n : ℝ) / ((n : ℝ) ^ 2 + 1) := by rfl

/-- Summability of the squared deficiency norm series $\sum_{n=0}^{\infty} r_2(n) / (n^2 + 1)$. -/
theorem summable_r2_div_sq_add_one :
    Summable fun n : ℕ ↦ (r2 n : ℝ) / ((n : ℝ) ^ 2 + 1) := by
  have hs : Summable fun n : ℕ ↦ (r2 (n + 1) : ℝ) / (((n + 1 : ℕ) : ℝ) ^ (2 : ℝ)) :=
    (summable_nat_add_iff (f := fun n : ℕ ↦ (r2 n : ℝ) / (n : ℝ) ^ (2 : ℝ)) 1).mpr
      (Nat.summable_r2_div_rpow (by norm_num : (1 : ℝ) < 2))
  refine (summable_nat_add_iff (f := fun n : ℕ ↦ (r2 n : ℝ) / ((n : ℝ) ^ 2 + 1)) 1).mp ?_
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_) hs
  have hpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) ^ (2 : ℝ) := by positivity
  refine div_le_div_of_nonneg_left (Nat.cast_nonneg _) hpos ?_
  rw [Real.rpow_two]
  linarith

/-- Strict positivity `0 < pointScattererSpectralNorm`. -/
theorem pointScattererSpectralNorm_pos : 0 < pointScattererSpectralNorm := by
  rw [pointScattererSpectralNorm_def]
  exact summable_r2_div_sq_add_one.tsum_pos (fun _ ↦ by positivity) 0 (by simp [r2_zero])

private lemma norm_sq_deficiency_common (x₀ : UnitAddTorus (Fin 2)) (z : ℂ)
    (hz : ∀ n : ℕ, IsSumTwoSq n → (n : ℂ) ≠ z)
    (hnorm : ∀ k : Fin 2 → ℤ, ‖(modeEnergy k : ℂ) - z‖ ^ 2 = (fiberMap k : ℝ) ^ 2 + 1) :
    ‖resolventKernel x₀ z hz‖ ^ 2 = pointScattererSpectralNorm := by
  have hpl := (hasSum_norm_sq_torusL2 (resolventKernel x₀ z hz)).summable
  have hcongr : (fun k : Fin 2 → ℤ ↦ ‖mFourierCoeff (resolventKernel x₀ z hz) k‖ ^ 2) =
      fun k : Fin 2 → ℤ ↦ 1 / ((fiberMap k : ℝ) ^ 2 + 1) := by
    funext k
    rw [mFourierCoeff_resolventKernel, norm_div, norm_star, norm_mFourier_apply, div_pow, one_pow,
      hnorm k]
  rw [hcongr] at hpl
  have hfib := tsum_comp_fiberMap_eq (g := fun n : ℕ ↦ 1 / ((n : ℝ) ^ 2 + 1)) hpl
  have htsum : ∑' k : Fin 2 → ℤ, 1 / ((fiberMap k : ℝ) ^ 2 + 1) =
      ∑' n : ℕ, (r2 n : ℝ) * (1 / ((n : ℝ) ^ 2 + 1)) := hfib.2
  rw [← (hasSum_norm_sq_torusL2 (resolventKernel x₀ z hz)).tsum_eq, hcongr, htsum,
    pointScattererSpectralNorm_def]
  refine tsum_congr fun n ↦ ?_
  ring

/-- Squared $L^2$-norm of `deficiencyPlusVec x₀`. -/
theorem norm_sq_deficiencyPlusVec (x₀ : UnitAddTorus (Fin 2)) :
    ‖deficiencyPlusVec x₀‖ ^ 2 = pointScattererSpectralNorm := by
  rw [deficiencyPlusVec_def]
  refine norm_sq_deficiency_common x₀ Complex.I I_not_mem_sumTwoSq fun k ↦ ?_
  rw [← Complex.normSq_eq_norm_sq, modeEnergy_eq_fiberMap, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.ofReal_re, Complex.I_re, sub_zero,
    Complex.sub_im, Complex.ofReal_im, Complex.I_im, zero_sub, mul_neg, mul_one, neg_neg]
  ring

/-- Squared $L^2$-norm of `deficiencyMinusVec x₀`. -/
theorem norm_sq_deficiencyMinusVec (x₀ : UnitAddTorus (Fin 2)) :
    ‖deficiencyMinusVec x₀‖ ^ 2 = pointScattererSpectralNorm := by
  rw [deficiencyMinusVec_def]
  refine norm_sq_deficiency_common x₀ (-Complex.I) neg_I_not_mem_sumTwoSq fun k ↦ ?_
  rw [← Complex.normSq_eq_norm_sq, modeEnergy_eq_fiberMap, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.ofReal_re, Complex.neg_re, Complex.I_re, neg_zero, sub_zero,
    Complex.sub_im, Complex.ofReal_im, Complex.neg_im, Complex.I_im, zero_sub, neg_neg, mul_one]
  ring

/-- Equal-norm identity `‖deficiencyPlusVec x₀‖ = ‖deficiencyMinusVec x₀‖`. -/
theorem norm_deficiencyPlusVec_eq_norm_deficiencyMinusVec (x₀ : UnitAddTorus (Fin 2)) :
    ‖deficiencyPlusVec x₀‖ = ‖deficiencyMinusVec x₀‖ :=
  (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    ((norm_sq_deficiencyPlusVec x₀).trans (norm_sq_deficiencyMinusVec x₀).symm)

/-- **One-parameter point-scatterer self-adjoint extension** $-\Delta_\varphi$ on
`UnitAddTorus (Fin 2)` parametrized by the angle `φ : ℝ`. -/
def pointScattererLaplacian (x₀ : UnitAddTorus (Fin 2)) (φ : ℝ) :
    TorusL2 →ₗ.[ℂ] TorusL2 :=
  LinearPMap.oneParamExtensionAngle (puncturedLaplacian x₀)
    (deficiencyPlusVec x₀) (deficiencyMinusVec x₀) φ

/-- Definitional formula for `pointScattererLaplacian`. -/
theorem pointScattererLaplacian_def (x₀ : UnitAddTorus (Fin 2)) (φ : ℝ) :
    pointScattererLaplacian x₀ φ =
      LinearPMap.oneParamExtensionAngle (puncturedLaplacian x₀)
        (deficiencyPlusVec x₀) (deficiencyMinusVec x₀) φ := by rfl

private noncomputable def unitDefPlusVec (x₀ : UnitAddTorus (Fin 2)) : TorusL2 :=
  ((‖deficiencyPlusVec x₀‖⁻¹ : ℝ) : ℂ) • deficiencyPlusVec x₀

private noncomputable def unitDefMinusVec (x₀ : UnitAddTorus (Fin 2)) : TorusL2 :=
  ((‖deficiencyPlusVec x₀‖⁻¹ : ℝ) : ℂ) • deficiencyMinusVec x₀

private lemma unitDefPlusVec_mem (x₀ : UnitAddTorus (Fin 2)) :
    unitDefPlusVec x₀ ∈ (puncturedLaplacian x₀).deficiencyPlus :=
  (puncturedLaplacian x₀).deficiencyPlus.smul_mem _ (deficiencyPlusVec_mem_deficiencyPlus x₀)

private lemma unitDefMinusVec_mem (x₀ : UnitAddTorus (Fin 2)) :
    unitDefMinusVec x₀ ∈ (puncturedLaplacian x₀).deficiencyMinus :=
  (puncturedLaplacian x₀).deficiencyMinus.smul_mem _ (deficiencyMinusVec_mem_deficiencyMinus x₀)

private lemma norm_unitDefPlusVec (x₀ : UnitAddTorus (Fin 2)) :
    ‖unitDefPlusVec x₀‖ = 1 := by
  have hne : ‖deficiencyPlusVec x₀‖ ≠ 0 := norm_ne_zero_iff.mpr (deficiencyPlusVec_ne_zero x₀)
  rw [unitDefPlusVec, norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
    inv_mul_cancel₀ hne]

private lemma norm_unitDefMinusVec (x₀ : UnitAddTorus (Fin 2)) :
    ‖unitDefMinusVec x₀‖ = 1 := by
  have hne : ‖deficiencyPlusVec x₀‖ ≠ 0 := norm_ne_zero_iff.mpr (deficiencyPlusVec_ne_zero x₀)
  rw [unitDefMinusVec, norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
    ← norm_deficiencyPlusVec_eq_norm_deficiencyMinusVec x₀, inv_mul_cancel₀ hne]

private lemma oneParamExtension_unitDef_eq (x₀ : UnitAddTorus (Fin 2)) (ζ : Circle) :
    LinearPMap.oneParamExtension (puncturedLaplacian x₀)
        (unitDefPlusVec x₀) (unitDefMinusVec x₀) ζ =
      LinearPMap.oneParamExtension (puncturedLaplacian x₀)
        (deficiencyPlusVec x₀) (deficiencyMinusVec x₀) ζ := by
  have hr : ((‖deficiencyPlusVec x₀‖⁻¹ : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (inv_ne_zero (norm_ne_zero_iff.mpr (deficiencyPlusVec_ne_zero x₀)))
  have hdom : LinearPMap.oneParamExtensionDom (puncturedLaplacian x₀)
      (unitDefPlusVec x₀) (unitDefMinusVec x₀) ζ =
      LinearPMap.oneParamExtensionDom (puncturedLaplacian x₀)
        (deficiencyPlusVec x₀) (deficiencyMinusVec x₀) ζ := by
    ext x
    simp only [LinearPMap.mem_oneParamExtensionDom_iff]
    have hvec : unitDefPlusVec x₀ + (ζ : ℂ) • unitDefMinusVec x₀ =
        ((‖deficiencyPlusVec x₀‖⁻¹ : ℝ) : ℂ) •
          (deficiencyPlusVec x₀ + (ζ : ℂ) • deficiencyMinusVec x₀) := by
      simp only [unitDefPlusVec, unitDefMinusVec, smul_add, smul_smul, mul_comm (ζ : ℂ)]
    constructor
    · rintro ⟨x₀', c, rfl⟩
      exact ⟨x₀', c * ((‖deficiencyPlusVec x₀‖⁻¹ : ℝ) : ℂ), by rw [hvec, smul_smul]⟩
    · rintro ⟨x₀', c, rfl⟩
      refine ⟨x₀', c * (((‖deficiencyPlusVec x₀‖⁻¹ : ℝ) : ℂ))⁻¹, ?_⟩
      rw [hvec, smul_smul, mul_assoc, inv_mul_cancel₀ hr, mul_one]
  rw [LinearPMap.oneParamExtension_def, LinearPMap.oneParamExtension_def, hdom]

private lemma pointScattererLaplacian_eq_unit (x₀ : UnitAddTorus (Fin 2)) (φ : ℝ) :
    pointScattererLaplacian x₀ φ =
      LinearPMap.oneParamExtensionAngle (puncturedLaplacian x₀)
        (unitDefPlusVec x₀) (unitDefMinusVec x₀) φ := by
  rw [pointScattererLaplacian_def, LinearPMap.oneParamExtensionAngle_def,
    LinearPMap.oneParamExtensionAngle_def, oneParamExtension_unitDef_eq]

/-- `pointScattererLaplacian x₀ φ` extends `puncturedLaplacian x₀`. -/
theorem puncturedLaplacian_le_pointScattererLaplacian (x₀ : UnitAddTorus (Fin 2)) (φ : ℝ) :
    puncturedLaplacian x₀ ≤ pointScattererLaplacian x₀ φ := by
  rw [pointScattererLaplacian_def, LinearPMap.oneParamExtensionAngle_def]
  exact LinearPMap.le_oneParamExtension (dense_puncturedLaplacian_domain x₀)
    (isFormalAdjoint_puncturedLaplacian x₀) _ _ _

/-- `pointScattererLaplacian x₀ φ` is a restriction of `(puncturedLaplacian x₀)†`. -/
theorem pointScattererLaplacian_le_adjoint (x₀ : UnitAddTorus (Fin 2)) (φ : ℝ) :
    pointScattererLaplacian x₀ φ ≤ (puncturedLaplacian x₀)† := by
  rw [pointScattererLaplacian_def, LinearPMap.oneParamExtensionAngle_def]
  exact LinearPMap.oneParamExtension_le_adjoint _ _ _ _

/-- Every `pointScattererLaplacian x₀ φ` is self-adjoint on `TorusL2`. -/
theorem isSelfAdjoint_pointScattererLaplacian (x₀ : UnitAddTorus (Fin 2)) (φ : ℝ) :
    IsSelfAdjoint (pointScattererLaplacian x₀ φ) := by
  rw [pointScattererLaplacian_eq_unit]
  exact LinearPMap.isSelfAdjoint_oneParamExtensionAngle (dense_puncturedLaplacian_domain x₀)
    (isFormalAdjoint_puncturedLaplacian x₀) (isClosed_puncturedLaplacian x₀)
    (hasDeficiencyIndicesOneOne_puncturedLaplacian x₀)
    (unitDefPlusVec_mem x₀) (unitDefMinusVec_mem x₀)
    (norm_unitDefPlusVec x₀) (norm_unitDefMinusVec x₀) φ

/-- Exhaustiveness: every self-adjoint extension of `puncturedLaplacian x₀` equals
`pointScattererLaplacian x₀ φ` for some `φ : ℝ`. -/
theorem exists_pointScattererLaplacian_of_isSelfAdjoint (x₀ : UnitAddTorus (Fin 2))
    {A : TorusL2 →ₗ.[ℂ] TorusL2} (hTA : puncturedLaplacian x₀ ≤ A) (hSA : IsSelfAdjoint A) :
    ∃ φ : ℝ, A = pointScattererLaplacian x₀ φ := by
  obtain ⟨φ, hφ⟩ := LinearPMap.exists_oneParamExtensionAngle_of_isSelfAdjoint
    (dense_puncturedLaplacian_domain x₀) (isFormalAdjoint_puncturedLaplacian x₀)
    (isClosed_puncturedLaplacian x₀) (hasDeficiencyIndicesOneOne_puncturedLaplacian x₀)
    (unitDefPlusVec_mem x₀) (unitDefMinusVec_mem x₀)
    (norm_unitDefPlusVec x₀) (norm_unitDefMinusVec x₀) hTA hSA
  exact ⟨φ, hφ.trans (pointScattererLaplacian_eq_unit x₀ φ).symm⟩

private lemma deficiencyPlusVec_sub_deficiencyMinusVec_mem_posLaplacian_domain
    (x₀ : UnitAddTorus (Fin 2)) :
    deficiencyPlusVec x₀ - deficiencyMinusVec x₀ ∈ posLaplacian.domain := by
  let w := (2 * Complex.I) •
    (posResolvent Complex.I I_not_mem_sumTwoSq (deficiencyMinusVec x₀) : TorusL2)
  have hw_mem : w ∈ posLaplacian.domain :=
    posLaplacian.domain.smul_mem _ (posResolvent Complex.I I_not_mem_sumTwoSq _).2
  have heq : deficiencyPlusVec x₀ - deficiencyMinusVec x₀ = w := by
    refine eq_of_mFourierCoeff_eq fun k ↦ ?_
    rw [mFourierCoeff_sub_torusL2, deficiencyPlusVec_def, deficiencyMinusVec_def,
      mFourierCoeff_resolventKernel, mFourierCoeff_resolventKernel]
    dsimp only [w]
    rw [mFourierCoeff_smul_torusL2, mFourierCoeff_posResolvent, deficiencyMinusVec_def,
      mFourierCoeff_resolventKernel]
    have hne1 : (modeEnergy k : ℂ) - Complex.I ≠ 0 := sub_ne_zero.mpr (by
      rw [modeEnergy_eq_natCast]; exact I_not_mem_sumTwoSq _ (isSumTwoSq_modeEnergy_toNat k))
    have hne2 : (modeEnergy k : ℂ) - (-Complex.I) ≠ 0 := sub_ne_zero.mpr (by
      rw [modeEnergy_eq_natCast]; exact neg_I_not_mem_sumTwoSq _ (isSumTwoSq_modeEnergy_toNat k))
    field_simp [hne1, hne2]
    ring
  rwa [heq]

private lemma pointScattererLaplacian_domain_eq (x₀ : UnitAddTorus (Fin 2)) (φ : ℝ) :
    (pointScattererLaplacian x₀ φ).domain =
      LinearPMap.oneParamExtensionDom (puncturedLaplacian x₀)
        (deficiencyPlusVec x₀) (deficiencyMinusVec x₀) (Circle.exp φ) := by
  rw [pointScattererLaplacian_def, LinearPMap.oneParamExtensionAngle_def]
  exact LinearPMap.oneParamExtension_domain (dense_puncturedLaplacian_domain x₀)
    (isFormalAdjoint_puncturedLaplacian x₀)
    (deficiencyPlusVec_mem_deficiencyPlus x₀) (deficiencyMinusVec_mem_deficiencyMinus x₀) _

/-- The self-adjoint extension at angle `φ = π` coincides with the unperturbed positive torus
Laplacian `posLaplacian`. -/
theorem pointScattererLaplacian_pi_eq_posLaplacian (x₀ : UnitAddTorus (Fin 2)) :
    pointScattererLaplacian x₀ Real.pi = posLaplacian := by
  have hpi : (Circle.exp Real.pi : ℂ) = -1 := by
    rw [Circle.coe_exp, Complex.exp_pi_mul_I]
  have hdom : (pointScattererLaplacian x₀ Real.pi).domain ≤ posLaplacian.domain := by
    intro u hu
    rw [pointScattererLaplacian_domain_eq, LinearPMap.mem_oneParamExtensionDom_iff] at hu
    obtain ⟨u₀, c, rfl⟩ := hu
    rw [hpi, neg_one_smul, ← sub_eq_add_neg]
    exact posLaplacian.domain.add_mem ((puncturedLaplacian_le x₀).1 u₀.2)
      (posLaplacian.domain.smul_mem c
        (deficiencyPlusVec_sub_deficiencyMinusVec_mem_posLaplacian_domain x₀))
  have hpos_le_adj : posLaplacian ≤ (puncturedLaplacian x₀)† := by
    have hadj := LinearPMap.adjoint_antitone (dense_puncturedLaplacian_domain x₀)
      (puncturedLaplacian_le x₀)
    have hpos_adj : posLaplacian† = posLaplacian :=
      LinearPMap.isSelfAdjoint_def.mp isSelfAdjoint_posLaplacian
    rwa [hpos_adj] at hadj
  have hle : pointScattererLaplacian x₀ Real.pi ≤ posLaplacian := by
    refine ⟨hdom, fun x y hxy ↦ ?_⟩
    have hx_adj := (pointScattererLaplacian_le_adjoint x₀ Real.pi).2
      (x := x) (y := ⟨(x : TorusL2), (pointScattererLaplacian_le_adjoint x₀ Real.pi).1 x.2⟩) rfl
    have hy_adj := hpos_le_adj.2 (x := y) (y := ⟨(y : TorusL2), hpos_le_adj.1 y.2⟩) rfl
    rw [hx_adj, hy_adj]
    exact congrArg (puncturedLaplacian x₀)† (Subtype.ext hxy)
  exact (isSelfAdjoint_pointScattererLaplacian x₀ Real.pi).eq_of_le isSelfAdjoint_posLaplacian hle

end Extensions

/-! ### 2. Unperturbed ("Old") Laplace Eigenspaces -/

section OldEigenspaces

/-- Unperturbed `n`-eigenspace of `posLaplacian` on `TorusL2`. -/
def laplaceEigenspace (n : ℕ) : Submodule ℂ TorusL2 where
  carrier := {u : TorusL2 | ∃ hu : u ∈ posLaplacian.domain, posLaplacian ⟨u, hu⟩ = (n : ℂ) • u}
  zero_mem' := ⟨posLaplacian.domain.zero_mem, by
    change posLaplacian (0 : posLaplacian.domain) = (n : ℂ) • (0 : TorusL2)
    rw [LinearPMap.map_zero, smul_zero]⟩
  add_mem' := fun {u v} ⟨hu, hTu⟩ ⟨hv, hTv⟩ ↦ ⟨posLaplacian.domain.add_mem hu hv, by
    have hadd : (⟨u + v, posLaplacian.domain.add_mem hu hv⟩ : posLaplacian.domain) =
        ⟨u, hu⟩ + ⟨v, hv⟩ := rfl
    rw [hadd, LinearPMap.map_add, hTu, hTv, smul_add]⟩
  smul_mem' := fun c {u} ⟨hu, hTu⟩ ↦ ⟨posLaplacian.domain.smul_mem c hu, by
    have hsmul : (⟨c • u, posLaplacian.domain.smul_mem c hu⟩ : posLaplacian.domain) =
        c • ⟨u, hu⟩ := rfl
    rw [hsmul, LinearPMap.map_smul, hTu, smul_comm]⟩

/-- Definitional carrier formula for `laplaceEigenspace`. -/
theorem laplaceEigenspace_def (n : ℕ) :
    (laplaceEigenspace n : Set TorusL2) =
      {u : TorusL2 | ∃ hu : u ∈ posLaplacian.domain, posLaplacian ⟨u, hu⟩ = (n : ℂ) • u} := by rfl

/-- Membership characterization of `laplaceEigenspace`. -/
@[simp, grind =]
theorem mem_laplaceEigenspace_iff (n : ℕ) (u : TorusL2) :
    u ∈ laplaceEigenspace n ↔
      ∃ hu : u ∈ posLaplacian.domain, posLaplacian ⟨u, hu⟩ = (n : ℂ) • u := by rfl

/-- Fourier characterization of `laplaceEigenspace n`: `u ∈ laplaceEigenspace n` iff every mode
with `modeEnergy k ≠ n` vanishes. -/
theorem mem_laplaceEigenspace_iff_mFourierCoeff (n : ℕ) (u : TorusL2) :
    u ∈ laplaceEigenspace n ↔
      ∀ k : Fin 2 → ℤ, modeEnergy k ≠ (n : ℝ) → mFourierCoeff u k = 0 := by
  constructor
  · rintro ⟨hu, hTu⟩ k hk
    have hcoeff := congrArg (fun f : TorusL2 ↦ mFourierCoeff f k) hTu
    rw [mFourierCoeff_posLaplacian, mFourierCoeff_smul_torusL2] at hcoeff
    have hsub : ((modeEnergy k : ℂ) - (n : ℂ)) * mFourierCoeff u k = 0 := by
      linear_combination hcoeff
    have hne : (modeEnergy k : ℂ) - (n : ℂ) ≠ 0 := sub_ne_zero.mpr (by
      exact_mod_cast hk)
    exact (mul_eq_zero.mp hsub).resolve_left hne
  · intro hzero
    have hmatch : ∀ k : Fin 2 → ℤ,
        (modeEnergy k : ℂ) * mFourierCoeff u k = (n : ℂ) * mFourierCoeff u k := fun k ↦ by
      by_cases hk : modeEnergy k = (n : ℝ)
      · rw [hk, Complex.ofReal_natCast]
      · rw [hzero k hk, mul_zero, mul_zero]
    have hdom : u ∈ posLaplacian.domain := by
      rw [posLaplacian_domain, mem_posLaplacianDom_iff_summable_modeEnergy_sq]
      refine ((hasSum_norm_sq_torusL2 u).summable.mul_left ((n : ℝ) ^ 2)).congr fun k ↦ ?_
      rw [hmatch k, norm_mul, Complex.norm_natCast, mul_pow]
    refine ⟨hdom, eq_of_mFourierCoeff_eq fun k ↦ ?_⟩
    rw [mFourierCoeff_posLaplacian, mFourierCoeff_smul_torusL2, hmatch k]

/-- The unperturbed `n`-eigenspace has complex dimension `Nat.r2 n`. -/
theorem finrank_laplaceEigenspace (n : ℕ) :
    Module.finrank ℂ (laplaceEigenspace n) = r2 n := by
  let S := latticeShellFinset n
  have hS (k : Fin 2 → ℤ) : k ∈ S ↔ modeEnergy k = (n : ℝ) := by
    rw [mem_latticeShellFinset_iff, modeEnergy_eq_fiberMap]
    exact ⟨fun h ↦ by rw [h], fun h ↦ Nat.cast_injective h⟩
  let e : laplaceEigenspace n ≃ₗ[ℂ] (↥S → ℂ) :=
    { toFun := fun u k ↦ mFourierCoeff (u : TorusL2) k.1
      map_add' := fun u v ↦ funext fun k ↦ mFourierCoeff_add_torusL2 (u : TorusL2) (v : TorusL2) k.1
      map_smul' := fun c u ↦ funext fun k ↦ mFourierCoeff_smul_torusL2 c (u : TorusL2) k.1
      invFun := fun c ↦
        ⟨torusL2OfCoeffs (fun k ↦ if hk : k ∈ S then c ⟨k, hk⟩ else 0)
            (summable_of_ne_finset_zero (s := S) fun k hk ↦ by simp [hk]),
          (mem_laplaceEigenspace_iff_mFourierCoeff n _).mpr fun k hk ↦ by
            rw [mFourierCoeff_torusL2OfCoeffs]
            split_ifs with hm
            · exact absurd ((hS k).mp hm) hk
            · rfl⟩
      left_inv := fun u ↦ Subtype.ext (eq_of_mFourierCoeff_eq fun k ↦ by
        rw [mFourierCoeff_torusL2OfCoeffs]
        split_ifs with hk
        · rfl
        · exact ((mem_laplaceEigenspace_iff_mFourierCoeff n (u : TorusL2)).mp u.2 k
            (fun hm ↦ hk ((hS k).mpr hm))).symm)
      right_inv := fun c ↦ funext fun ⟨k, hk⟩ ↦ by
        dsimp only
        rw [mFourierCoeff_torusL2OfCoeffs]
        simp [hk] }
  rw [LinearEquiv.finrank_eq e, Module.finrank_fintype_fun_eq_card, Fintype.card_coe]
  exact card_latticeShellFinset n

/-- Punctured ("old") `n`-eigenspace of `puncturedLaplacian x₀`. -/
def oldEigenspace (x₀ : UnitAddTorus (Fin 2)) (n : ℕ) : Submodule ℂ TorusL2 where
  carrier := {u : TorusL2 | ∃ hu : u ∈ (puncturedLaplacian x₀).domain,
    puncturedLaplacian x₀ ⟨u, hu⟩ = (n : ℂ) • u}
  zero_mem' := ⟨(puncturedLaplacian x₀).domain.zero_mem, by
    change puncturedLaplacian x₀ (0 : (puncturedLaplacian x₀).domain) = (n : ℂ) • (0 : TorusL2)
    rw [LinearPMap.map_zero, smul_zero]⟩
  add_mem' := fun {u v} ⟨hu, hTu⟩ ⟨hv, hTv⟩ ↦
    ⟨(puncturedLaplacian x₀).domain.add_mem hu hv, by
      have hadd : (⟨u + v, (puncturedLaplacian x₀).domain.add_mem hu hv⟩ :
          (puncturedLaplacian x₀).domain) = ⟨u, hu⟩ + ⟨v, hv⟩ := rfl
      rw [hadd, LinearPMap.map_add, hTu, hTv, smul_add]⟩
  smul_mem' := fun c {u} ⟨hu, hTu⟩ ↦
    ⟨(puncturedLaplacian x₀).domain.smul_mem c hu, by
      have hsmul : (⟨c • u, (puncturedLaplacian x₀).domain.smul_mem c hu⟩ :
          (puncturedLaplacian x₀).domain) = c • ⟨u, hu⟩ := rfl
      rw [hsmul, LinearPMap.map_smul, hTu, smul_comm]⟩

/-- Definitional carrier formula for `oldEigenspace`. -/
theorem oldEigenspace_def (x₀ : UnitAddTorus (Fin 2)) (n : ℕ) :
    (oldEigenspace x₀ n : Set TorusL2) =
      {u : TorusL2 | ∃ hu : u ∈ (puncturedLaplacian x₀).domain,
        puncturedLaplacian x₀ ⟨u, hu⟩ = (n : ℂ) • u} := by rfl

/-- Characterization of `oldEigenspace x₀ n` as elements of `laplaceEigenspace n` vanishing at
`x₀`. -/
theorem mem_oldEigenspace_iff (x₀ : UnitAddTorus (Fin 2)) (n : ℕ) (u : TorusL2) :
    u ∈ oldEigenspace x₀ n ↔
      u ∈ laplaceEigenspace n ∧ ∃ hu : u ∈ posLaplacian.domain, pointEvalCLM x₀ ⟨u, hu⟩ = 0 := by
  constructor
  · rintro ⟨hu, hTu⟩
    have hu_dom : u ∈ puncturedLaplacianDom x₀ := (puncturedLaplacian_domain x₀) ▸ hu
    obtain ⟨hu_pos, heval⟩ := (mem_puncturedLaplacianDom_iff x₀ u).mp hu_dom
    rw [puncturedLaplacian_apply] at hTu
    exact ⟨⟨hu_pos, hTu⟩, hu_pos, heval⟩
  · rintro ⟨⟨hu_pos, hTu⟩, hu', heval⟩
    have hu_punc : u ∈ (puncturedLaplacian x₀).domain := by
      rw [puncturedLaplacian_domain, mem_puncturedLaplacianDom_iff]
      exact ⟨hu', heval⟩
    refine ⟨hu_punc, ?_⟩
    rw [puncturedLaplacian_apply]
    exact hTu

private lemma exists_wavevector_modeEnergy_eq {n : ℕ} (hn : IsSumTwoSq n) :
    ∃ k : Fin 2 → ℤ, modeEnergy k = (n : ℝ) := by
  obtain ⟨a, b, rfl⟩ := hn
  refine ⟨![(a : ℤ), (b : ℤ)], ?_⟩
  rw [modeEnergy_apply]
  push_cast
  rfl

/-- Multiplicity reduction by `1`: for every sum of two squares `n`, `oldEigenspace x₀ n` has
complex dimension `Nat.r2 n - 1`. -/
theorem finrank_oldEigenspace (x₀ : UnitAddTorus (Fin 2)) {n : ℕ} (hn : IsSumTwoSq n) :
    Module.finrank ℂ (oldEigenspace x₀ n) = r2 n - 1 := by
  have hfin_pos : 0 < Module.finrank ℂ (laplaceEigenspace n) := by
    rw [finrank_laplaceEigenspace]; exact r2_pos_iff.mpr hn
  have : FiniteDimensional ℂ (laplaceEigenspace n) :=
    FiniteDimensional.of_finrank_pos hfin_pos
  let L : laplaceEigenspace n →ₗ[ℂ] ℂ :=
    { toFun := fun u ↦ pointEvalCLM x₀ ⟨u.1, (mem_laplaceEigenspace_iff n u.1).mp u.2 |>.1⟩
      map_add' := fun u v ↦ by
        have hu := (mem_laplaceEigenspace_iff n u.1).mp u.2 |>.1
        have hv := (mem_laplaceEigenspace_iff n v.1).mp v.2 |>.1
        have huv := (mem_laplaceEigenspace_iff n (u + v).1).mp (u + v).2 |>.1
        have hsub : (⟨(u + v).1, huv⟩ : FracSobolev (Fin 2) 2) =
            ⟨u.1, hu⟩ + ⟨v.1, hv⟩ :=
          FracSobolev.eq_of_mFourierCoeff_eq fun k ↦ by
            change mFourierCoeff (u.1 + v.1) k =
              mFourierCoeff (⟨u.1, hu⟩ + ⟨v.1, hv⟩ : FracSobolev (Fin 2) 2).val k
            rw [FracSobolev.val_add]
        change pointEvalCLM x₀ ⟨(u + v).1, huv⟩ =
          pointEvalCLM x₀ ⟨u.1, hu⟩ + pointEvalCLM x₀ ⟨v.1, hv⟩
        rw [hsub, map_add]
      map_smul' := fun c u ↦ by
        have hu := (mem_laplaceEigenspace_iff n u.1).mp u.2 |>.1
        have hcu := (mem_laplaceEigenspace_iff n (c • u).1).mp (c • u).2 |>.1
        have hsub : (⟨(c • u).1, hcu⟩ : FracSobolev (Fin 2) 2) = c • ⟨u.1, hu⟩ :=
          FracSobolev.eq_of_mFourierCoeff_eq fun k ↦ by
            change mFourierCoeff (c • u.1) k =
              mFourierCoeff (c • ⟨u.1, hu⟩ : FracSobolev (Fin 2) 2).val k
            rw [FracSobolev.val_smul]
        change pointEvalCLM x₀ ⟨(c • u).1, hcu⟩ = c • pointEvalCLM x₀ ⟨u.1, hu⟩
        rw [hsub, map_smul] }
  have hker : oldEigenspace x₀ n =
    Submodule.map (laplaceEigenspace n).subtype (LinearMap.ker L) := by
    ext u
    simp only [Submodule.mem_map, LinearMap.mem_ker, Submodule.coe_subtype]
    constructor
    · intro hu
      obtain ⟨huL, hu_pos, heval⟩ := (mem_oldEigenspace_iff x₀ n u).mp hu
      refine ⟨⟨u, huL⟩, ?_, rfl⟩
      simpa only [L, LinearMap.coe_mk, AddHom.coe_mk] using heval
    · rintro ⟨⟨u', huL⟩, hL0, rfl⟩
      exact (mem_oldEigenspace_iff x₀ n u').mpr ⟨huL, _, hL0⟩
  have hker_dim : Module.finrank ℂ (oldEigenspace x₀ n) = Module.finrank ℂ (LinearMap.ker L) := by
    rw [hker]
    exact (LinearEquiv.finrank_eq
      (Submodule.equivMapOfInjective (laplaceEigenspace n).subtype
        (Submodule.subtype_injective _) (LinearMap.ker L))).symm
  obtain ⟨k, hk⟩ := exists_wavevector_modeEnergy_eq hn
  have hek_mem : mFourierMonomialL2 k ∈ laplaceEigenspace n := by
    refine ⟨mFourierMonomialL2_mem_posLaplacian_domain k, ?_⟩
    rw [posLaplacian_mFourierMonomialL2, hk, Complex.ofReal_natCast]
  have hsurj : LinearMap.range L = ⊤ := by
    rw [Submodule.eq_top_iff']
    intro c
    have hval : L ⟨mFourierMonomialL2 k, hek_mem⟩ = mFourier k x₀ :=
      pointEvalCLM_mFourierMonomialL2 x₀ k
    have hne : mFourier k x₀ ≠ 0 := fun h ↦ by
      have hn1 := norm_mFourier_apply k x₀
      rw [h, norm_zero] at hn1
      exact zero_ne_one hn1
    refine ⟨(c / mFourier k x₀) • ⟨mFourierMonomialL2 k, hek_mem⟩, ?_⟩
    rw [map_smul, hval, smul_eq_mul, div_mul_cancel₀ _ hne]
  have hrn := LinearMap.finrank_range_add_finrank_ker L
  rw [hsurj, finrank_top, Module.finrank_self, finrank_laplaceEigenspace, ← hker_dim] at hrn
  omega

/-- For `Real.cos (φ / 2) ≠ 0` and `IsSumTwoSq n`, the `n`-eigenspace of
`pointScattererLaplacian x₀ φ` coincides with `oldEigenspace x₀ n`. -/
theorem pointScattererLaplacian_eigenvector_of_sumTwoSq_iff (x₀ : UnitAddTorus (Fin 2))
    {φ : ℝ} (hφ : Real.cos (φ / 2) ≠ 0) {n : ℕ} (hn : IsSumTwoSq n) (u : TorusL2) :
    (∃ hu : u ∈ (pointScattererLaplacian x₀ φ).domain,
        pointScattererLaplacian x₀ φ ⟨u, hu⟩ = (n : ℂ) • u) ↔ u ∈ oldEigenspace x₀ n := by
  constructor
  · rintro ⟨hu, hTu⟩
    have hu_dom := hu
    rw [pointScattererLaplacian_domain_eq, LinearPMap.mem_oneParamExtensionDom_iff] at hu_dom
    obtain ⟨u₀, c, hu_eq⟩ := hu_dom
    have hact : pointScattererLaplacian x₀ φ ⟨u, hu⟩ =
        puncturedLaplacian x₀ u₀ + (c * Complex.I) • deficiencyPlusVec x₀ -
          (c * (Circle.exp φ : ℂ) * Complex.I) • deficiencyMinusVec x₀ := by
      have hdom_eq : (pointScattererLaplacian x₀ φ).domain =
          (LinearPMap.oneParamExtension (puncturedLaplacian x₀)
            (deficiencyPlusVec x₀) (deficiencyMinusVec x₀) (Circle.exp φ)).domain := by rfl
      have hop_eq : pointScattererLaplacian x₀ φ ⟨u, hu⟩ =
          LinearPMap.oneParamExtension (puncturedLaplacian x₀)
            (deficiencyPlusVec x₀) (deficiencyMinusVec x₀) (Circle.exp φ)
            ⟨u, hdom_eq ▸ hu⟩ := by rfl
      rw [hop_eq]
      exact LinearPMap.oneParamExtension_apply_decomp (dense_puncturedLaplacian_domain x₀)
        (isFormalAdjoint_puncturedLaplacian x₀)
        (deficiencyPlusVec_mem_deficiencyPlus x₀) (deficiencyMinusVec_mem_deficiencyMinus x₀)
        (Circle.exp φ) ⟨u, hdom_eq ▸ hu⟩ u₀ c hu_eq
    obtain ⟨k, hk⟩ := exists_wavevector_modeEnergy_eq hn
    have hcoeff := congrArg (fun f : TorusL2 ↦ mFourierCoeff f k) (hact.symm.trans hTu)
    rw [mFourierCoeff_sub_torusL2, mFourierCoeff_add_torusL2, puncturedLaplacian_apply,
      mFourierCoeff_posLaplacian, mFourierCoeff_smul_torusL2, mFourierCoeff_smul_torusL2,
      deficiencyPlusVec_def, deficiencyMinusVec_def, mFourierCoeff_resolventKernel,
      mFourierCoeff_resolventKernel, mFourierCoeff_smul_torusL2] at hcoeff
    have hu_coeff : mFourierCoeff u k = mFourierCoeff (u₀ : TorusL2) k +
        c * (star (mFourier k x₀) / ((n : ℂ) - Complex.I) +
          (Circle.exp φ : ℂ) * (star (mFourier k x₀) / ((n : ℂ) - (-Complex.I)))) := by
      rw [hu_eq, mFourierCoeff_add_torusL2, mFourierCoeff_smul_torusL2, mFourierCoeff_add_torusL2,
        mFourierCoeff_smul_torusL2, deficiencyPlusVec_def, deficiencyMinusVec_def,
        mFourierCoeff_resolventKernel, mFourierCoeff_resolventKernel, hk, Complex.ofReal_natCast]
    rw [hk, Complex.ofReal_natCast, hu_coeff] at hcoeff
    have hneP : (n : ℂ) - Complex.I ≠ 0 := sub_ne_zero.mpr (I_not_mem_sumTwoSq n hn)
    have hneM : (n : ℂ) - (-Complex.I) ≠ 0 := sub_ne_zero.mpr (neg_I_not_mem_sumTwoSq n hn)
    have halg : -(c * star (mFourier k x₀) * (1 + (Circle.exp φ : ℂ))) = 0 := by
      have hdiff : ((n : ℂ) * mFourierCoeff (u₀ : TorusL2) k +
          c * Complex.I * (star (mFourier k x₀) / ((n : ℂ) - Complex.I)) -
          c * (Circle.exp φ : ℂ) * Complex.I *
            (star (mFourier k x₀) / ((n : ℂ) - (-Complex.I)))) -
          (n : ℂ) * (mFourierCoeff (u₀ : TorusL2) k +
            c * (star (mFourier k x₀) / ((n : ℂ) - Complex.I) +
              (Circle.exp φ : ℂ) * (star (mFourier k x₀) / ((n : ℂ) - (-Complex.I))))) =
          -(c * star (mFourier k x₀) * (1 + (Circle.exp φ : ℂ))) := by
        field_simp [hneP, hneM]
        ring
      rw [← hdiff, hcoeff, sub_self]
    have hstar_ne : star (mFourier k x₀) ≠ 0 := fun h ↦ by
      have hn1 := norm_mFourier_apply k x₀
      rw [← norm_star, h, norm_zero] at hn1
      exact zero_ne_one hn1
    have hc0 : c = 0 := by
      have h0 : c * star (mFourier k x₀) * (1 + (Circle.exp φ : ℂ)) = 0 := neg_eq_zero.mp halg
      exact (mul_eq_zero.mp ((mul_eq_zero.mp h0).resolve_right
        (one_add_circleExp_ne_zero hφ))).resolve_right hstar_ne
    have hu0 : u = (u₀ : TorusL2) := by rw [hu_eq, hc0, zero_smul, add_zero]
    refine ⟨hu0 ▸ u₀.2, ?_⟩
    have hsub : (⟨u, hu0 ▸ u₀.2⟩ : (puncturedLaplacian x₀).domain) = u₀ := Subtype.ext hu0
    rw [hsub, (puncturedLaplacian_le_pointScattererLaplacian x₀ φ).2
      (x := u₀) (y := ⟨u, hu⟩) hu0.symm, hTu]
  · rintro ⟨hu, hTu⟩
    have hu' : u ∈ (pointScattererLaplacian x₀ φ).domain :=
      (puncturedLaplacian_le_pointScattererLaplacian x₀ φ).1 hu
    refine ⟨hu', ?_⟩
    rw [← (puncturedLaplacian_le_pointScattererLaplacian x₀ φ).2
      (x := ⟨u, hu⟩) (y := ⟨u, hu'⟩) rfl, hTu]

end OldEigenspaces

/-! ### 3. New Eigenvalues, Spectral Equation, and Normalized Momentum Distribution -/

section NewEigenvalues

/-- Spectral renormalization function
$F(\lambda) := \sum_{n=0}^{\infty} r_2(n) \left(\frac{1}{n - \lambda} - \frac{n}{n^2 + 1}\right)$
for $\lambda \in \mathbb{R} \setminus \mathcal{N}$. -/
def pointScattererSpectralFn (lam : ℝ) : ℝ :=
  ∑' n : ℕ, (r2 n : ℝ) * (1 / ((n : ℝ) - lam) - (n : ℝ) / ((n : ℝ) ^ 2 + 1))

/-- Definitional formula for `pointScattererSpectralFn`. -/
theorem pointScattererSpectralFn_def (lam : ℝ) :
    pointScattererSpectralFn lam =
      ∑' n : ℕ, (r2 n : ℝ) * (1 / ((n : ℝ) - lam) - (n : ℝ) / ((n : ℝ) ^ 2 + 1)) := by rfl

private lemma spectral_diff_alg {E lam : ℝ} (hE : E ≠ lam) :
    1 / (E - lam) - E / (E ^ 2 + 1) = (lam * E + 1) / ((E - lam) * (E ^ 2 + 1)) := by
  have h1 : E - lam ≠ 0 := sub_ne_zero.mpr hE
  have h2 : E ^ 2 + 1 ≠ 0 := by positivity
  field_simp [h1, h2]
  ring

private lemma spectral_diff_tail_bound {lam E : ℝ} (hE : 2 * |lam| + 2 < E) :
    |1 / (E - lam) - E / (E ^ 2 + 1)| ≤ 2 * (|lam| + 1) / E ^ 2 := by
  have hE0 : 0 < E := by linarith [abs_nonneg lam]
  have hElam : E / 2 < E - lam := by linarith [le_abs_self lam, neg_le_abs lam]
  have hEne : E ≠ lam := fun h ↦ by linarith
  rw [spectral_diff_alg hEne, abs_div, abs_mul, abs_of_pos (by positivity : 0 < E ^ 2 + 1),
    abs_of_pos (by linarith : 0 < E - lam)]
  have hnum : |lam * E + 1| ≤ (|lam| + 1) * E := by
    calc |lam * E + 1| ≤ |lam * E| + |1| := abs_add_le _ _
      _ = |lam| * E + 1 := by rw [abs_mul, abs_of_pos hE0, abs_one]
      _ ≤ |lam| * E + E := by linarith [abs_nonneg lam]
      _ = (|lam| + 1) * E := by ring
  have hden : (E / 2) * E ^ 2 ≤ (E - lam) * (E ^ 2 + 1) := by
    nlinarith [sq_nonneg E]
  calc |lam * E + 1| / ((E - lam) * (E ^ 2 + 1))
      ≤ ((|lam| + 1) * E) / ((E / 2) * E ^ 2) :=
        div_le_div₀ (by positivity) hnum (by positivity) hden
    _ = 2 * (|lam| + 1) / E ^ 2 := by field_simp [hE0.ne']

private lemma spectral_diff_summable (lam : ℝ)
    (_hlam : ∀ n : ℕ, IsSumTwoSq n → (n : ℝ) ≠ lam) :
    Summable fun k : Fin 2 → ℤ ↦
      1 / (modeEnergy k - lam) - modeEnergy k / (modeEnergy k ^ 2 + 1) := by
  obtain ⟨B, hB⟩ := exists_finset_modeEnergy_gt (2 * |lam| + 2)
  have hmaj : Summable fun k : Fin 2 → ℤ ↦
      8 * (|lam| + 1) * torusBracketSq k ^ (-2 : ℝ) :=
    (summable_torusBracketSq_rpow_neg (d := Fin 2)
      (by norm_num : (Fintype.card (Fin 2) : ℝ) / 2 < 2)).mul_left (8 * (|lam| + 1))
  refine Summable.of_norm_bounded_eventually hmaj ?_
  filter_upwards [B.finite_toSet.compl_mem_cofinite] with k hk
  obtain ⟨hE, hE1⟩ := hB k hk
  have hbr : torusBracketSq k ≤ 2 * modeEnergy k := by
    rw [← one_add_modeEnergy_eq_torusBracketSq]; linarith
  have hbr_sq : torusBracketSq k ^ 2 ≤ 4 * modeEnergy k ^ 2 := by
    calc torusBracketSq k ^ 2 ≤ (2 * modeEnergy k) ^ 2 :=
          pow_le_pow_left₀ (torusBracketSq_pos k).le hbr 2
      _ = 4 * modeEnergy k ^ 2 := by ring
  have hpow : 1 / modeEnergy k ^ 2 ≤ 4 * torusBracketSq k ^ (-2 : ℝ) := by
    rw [Real.rpow_neg (torusBracketSq_pos k).le, Real.rpow_two, ← div_eq_mul_inv]
    exact (div_le_div_iff₀ (pow_pos (by linarith) 2) (pow_pos (torusBracketSq_pos k) 2)).mpr
      (by linarith)
  rw [Real.norm_eq_abs]
  calc |1 / (modeEnergy k - lam) - modeEnergy k / (modeEnergy k ^ 2 + 1)|
      ≤ 2 * (|lam| + 1) / modeEnergy k ^ 2 := spectral_diff_tail_bound hE
    _ = 2 * (|lam| + 1) * (1 / modeEnergy k ^ 2) := by ring
    _ ≤ 2 * (|lam| + 1) * (4 * torusBracketSq k ^ (-2 : ℝ)) :=
        mul_le_mul_of_nonneg_left hpow (by positivity)
    _ = 8 * (|lam| + 1) * torusBracketSq k ^ (-2 : ℝ) := by ring

private lemma inv_sq_add_one_summable :
    Summable fun k : Fin 2 → ℤ ↦ 1 / (modeEnergy k ^ 2 + 1) := by
  have hmaj : Summable fun k : Fin 2 → ℤ ↦ 2 * torusBracketSq k ^ (-2 : ℝ) :=
    (summable_torusBracketSq_rpow_neg (d := Fin 2)
      (by norm_num : (Fintype.card (Fin 2) : ℝ) / 2 < 2)).mul_left 2
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_) hmaj
  rw [Real.rpow_neg (torusBracketSq_pos k).le, Real.rpow_two,
    ← one_add_modeEnergy_eq_torusBracketSq]
  have hsq : (1 + modeEnergy k) ^ 2 ≤ 2 * (modeEnergy k ^ 2 + 1) := by
    nlinarith [sq_nonneg (1 - modeEnergy k)]
  rw [← div_eq_mul_inv]
  exact (div_le_div_iff₀ (by positivity)
    (pow_pos (by linarith [modeEnergy_nonneg k]) 2)).mpr (by linarith)

private lemma spectral_u0_mem_posLaplacian_domain (x₀ : UnitAddTorus (Fin 2))
    {φ : ℝ} (hφ : Real.cos (φ / 2) ≠ 0) {lam : ℝ}
    (hlam : ∀ n : ℕ, IsSumTwoSq n → (n : ℝ) ≠ lam) :
    let ζ := Circle.exp φ
    let hz : ∀ n : ℕ, IsSumTwoSq n → (n : ℂ) ≠ (lam : ℂ) :=
      fun n hn h ↦ hlam n hn (by exact_mod_cast h)
    let u₀ := resolventKernel x₀ (lam : ℂ) hz -
      (1 + (ζ : ℂ))⁻¹ • (deficiencyPlusVec x₀ + (ζ : ℂ) • deficiencyMinusVec x₀)
    u₀ ∈ posLaplacian.domain ∧
      ∀ k : Fin 2 → ℤ, mFourierCoeff u₀ k = star (mFourier k x₀) *
        (((1 / (modeEnergy k - lam) - modeEnergy k / (modeEnergy k ^ 2 + 1)) -
          Real.tan (φ / 2) / (modeEnergy k ^ 2 + 1) : ℝ) : ℂ) := by
  intro ζ hz u₀
  have hden_ne := one_add_circleExp_ne_zero hφ
  have htan := I_mul_one_sub_circleExp_div hφ
  have hcoeff (k : Fin 2 → ℤ) : mFourierCoeff u₀ k = star (mFourier k x₀) *
      (((1 / (modeEnergy k - lam) - modeEnergy k / (modeEnergy k ^ 2 + 1)) -
        Real.tan (φ / 2) / (modeEnergy k ^ 2 + 1) : ℝ) : ℂ) := by
    have hE_lam : (modeEnergy k : ℂ) - (lam : ℂ) ≠ 0 := sub_ne_zero.mpr (by
      rw [modeEnergy_eq_natCast]; exact hz _ (isSumTwoSq_modeEnergy_toNat k))
    have hE_P : (modeEnergy k : ℂ) - Complex.I ≠ 0 := sub_ne_zero.mpr (by
      rw [modeEnergy_eq_natCast]; exact I_not_mem_sumTwoSq _ (isSumTwoSq_modeEnergy_toNat k))
    have hE_M : (modeEnergy k : ℂ) - (-Complex.I) ≠ 0 := sub_ne_zero.mpr (by
      rw [modeEnergy_eq_natCast]; exact neg_I_not_mem_sumTwoSq _ (isSumTwoSq_modeEnergy_toNat k))
    have hprod : ((modeEnergy k : ℂ) - Complex.I) * ((modeEnergy k : ℂ) - (-Complex.I)) =
        (modeEnergy k : ℂ) ^ 2 + 1 := by
      ring_nf
      rw [Complex.I_sq]
      ring
    have hmid : (1 + (ζ : ℂ))⁻¹ *
        (1 / ((modeEnergy k : ℂ) - Complex.I) + (ζ : ℂ) / ((modeEnergy k : ℂ) - (-Complex.I))) =
        ((modeEnergy k : ℂ) + (Real.tan (φ / 2) : ℂ)) / ((modeEnergy k : ℂ) ^ 2 + 1) := by
      dsimp only [ζ]
      rw [← htan, ← hprod]
      field_simp [hden_ne, hE_P, hE_M]
      ring
    dsimp only [u₀]
    rw [mFourierCoeff_sub_torusL2, mFourierCoeff_resolventKernel, mFourierCoeff_smul_torusL2,
      mFourierCoeff_add_torusL2, mFourierCoeff_smul_torusL2, deficiencyPlusVec_def,
      deficiencyMinusVec_def, mFourierCoeff_resolventKernel, mFourierCoeff_resolventKernel]
    have hfactor : star (mFourier k x₀) / ((modeEnergy k : ℂ) - (lam : ℂ)) -
        (1 + (ζ : ℂ))⁻¹ * (star (mFourier k x₀) / ((modeEnergy k : ℂ) - Complex.I) +
          (ζ : ℂ) * (star (mFourier k x₀) / ((modeEnergy k : ℂ) - (-Complex.I)))) =
        star (mFourier k x₀) * (1 / ((modeEnergy k : ℂ) - (lam : ℂ)) -
          (1 + (ζ : ℂ))⁻¹ * (1 / ((modeEnergy k : ℂ) - Complex.I) +
            (ζ : ℂ) / ((modeEnergy k : ℂ) - (-Complex.I)))) := by ring
    rw [hfactor, hmid]
    push_cast
    ring
  refine ⟨?_, hcoeff⟩
  rw [posLaplacian_domain, mem_posLaplacianDom_iff_summable_modeEnergy_sq]
  obtain ⟨B, hB⟩ := exists_finset_modeEnergy_gt (2 * |lam| + 2)
  let C : ℝ := 2 * (16 * (|lam| + 1) ^ 2 + 4 * Real.tan (φ / 2) ^ 2)
  have hmaj : Summable fun k : Fin 2 → ℤ ↦ C * torusBracketSq k ^ (-2 : ℝ) :=
    (summable_torusBracketSq_rpow_neg (d := Fin 2)
      (by norm_num : (Fintype.card (Fin 2) : ℝ) / 2 < 2)).mul_left C
  refine Summable.of_norm_bounded_eventually hmaj ?_
  filter_upwards [B.finite_toSet.compl_mem_cofinite] with k hk
  obtain ⟨hE, hE1⟩ := hB k hk
  have hE0 : 0 ≤ modeEnergy k := modeEnergy_nonneg k
  have hbr : torusBracketSq k ≤ 2 * modeEnergy k := by
    rw [← one_add_modeEnergy_eq_torusBracketSq]; linarith
  have hbr_inv : 1 / modeEnergy k ^ 2 ≤ 4 * torusBracketSq k ^ (-2 : ℝ) := by
    rw [Real.rpow_neg (torusBracketSq_pos k).le, Real.rpow_two, ← div_eq_mul_inv]
    have hsq : torusBracketSq k ^ 2 ≤ 4 * modeEnergy k ^ 2 := by
      calc torusBracketSq k ^ 2 ≤ (2 * modeEnergy k) ^ 2 :=
            pow_le_pow_left₀ (torusBracketSq_pos k).le hbr 2
        _ = 4 * modeEnergy k ^ 2 := by ring
    exact (div_le_div_iff₀ (pow_pos (by linarith) 2) (pow_pos (torusBracketSq_pos k) 2)).mpr
      (by linarith)
  have ht1 : (modeEnergy k * |1 / (modeEnergy k - lam) - modeEnergy k / (modeEnergy k ^ 2 + 1)|) ^
      2 ≤ 16 * (|lam| + 1) ^ 2 * torusBracketSq k ^ (-2 : ℝ) := by
    have hb : modeEnergy k * |1 / (modeEnergy k - lam) - modeEnergy k / (modeEnergy k ^ 2 + 1)| ≤
        2 * (|lam| + 1) / modeEnergy k := by
      calc modeEnergy k * |1 / (modeEnergy k - lam) - modeEnergy k / (modeEnergy k ^ 2 + 1)|
          ≤ modeEnergy k * (2 * (|lam| + 1) / modeEnergy k ^ 2) :=
            mul_le_mul_of_nonneg_left (spectral_diff_tail_bound hE) hE0
        _ = 2 * (|lam| + 1) / modeEnergy k := by field_simp [(by linarith : modeEnergy k ≠ 0)]
    calc (modeEnergy k * |1 / (modeEnergy k - lam) - modeEnergy k / (modeEnergy k ^ 2 + 1)|) ^ 2
        ≤ (2 * (|lam| + 1) / modeEnergy k) ^ 2 := pow_le_pow_left₀ (by positivity) hb 2
      _ = 4 * (|lam| + 1) ^ 2 * (1 / modeEnergy k ^ 2) := by ring
      _ ≤ 4 * (|lam| + 1) ^ 2 * (4 * torusBracketSq k ^ (-2 : ℝ)) :=
          mul_le_mul_of_nonneg_left hbr_inv (by positivity)
      _ = 16 * (|lam| + 1) ^ 2 * torusBracketSq k ^ (-2 : ℝ) := by ring
  have ht2 : (modeEnergy k * |Real.tan (φ / 2) / (modeEnergy k ^ 2 + 1)|) ^ 2 ≤
      4 * Real.tan (φ / 2) ^ 2 * torusBracketSq k ^ (-2 : ℝ) := by
    have hb : modeEnergy k * |Real.tan (φ / 2) / (modeEnergy k ^ 2 + 1)| ≤
        |Real.tan (φ / 2)| / modeEnergy k := by
      rw [abs_div, abs_of_pos (by positivity : 0 < modeEnergy k ^ 2 + 1)]
      have hden : modeEnergy k ^ 2 ≤ modeEnergy k ^ 2 + 1 := le_add_of_nonneg_right zero_le_one
      calc modeEnergy k * (|Real.tan (φ / 2)| / (modeEnergy k ^ 2 + 1))
          ≤ modeEnergy k * (|Real.tan (φ / 2)| / modeEnergy k ^ 2) :=
            mul_le_mul_of_nonneg_left
              (div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) hden) hE0
        _ = |Real.tan (φ / 2)| / modeEnergy k := by field_simp [(by linarith : modeEnergy k ≠ 0)]
    calc (modeEnergy k * |Real.tan (φ / 2) / (modeEnergy k ^ 2 + 1)|) ^ 2
        ≤ (|Real.tan (φ / 2)| / modeEnergy k) ^ 2 := pow_le_pow_left₀ (by positivity) hb 2
      _ = Real.tan (φ / 2) ^ 2 * (1 / modeEnergy k ^ 2) := by rw [div_pow, sq_abs]; ring
      _ ≤ Real.tan (φ / 2) ^ 2 * (4 * torusBracketSq k ^ (-2 : ℝ)) :=
          mul_le_mul_of_nonneg_left hbr_inv (sq_nonneg _)
      _ = 4 * Real.tan (φ / 2) ^ 2 * torusBracketSq k ^ (-2 : ℝ) := by ring
  rw [Real.norm_of_nonneg (sq_nonneg _), hcoeff k, ← mul_assoc, norm_mul, norm_mul,
    Complex.norm_real, Real.norm_of_nonneg hE0, norm_star, norm_mFourier_apply, mul_one,
    Complex.norm_real, Real.norm_eq_abs]
  set X := modeEnergy k * |1 / (modeEnergy k - lam) - modeEnergy k / (modeEnergy k ^ 2 + 1)|
  set Y := modeEnergy k * |Real.tan (φ / 2) / (modeEnergy k ^ 2 + 1)|
  have htri : |1 / (modeEnergy k - lam) - modeEnergy k / (modeEnergy k ^ 2 + 1) -
      Real.tan (φ / 2) / (modeEnergy k ^ 2 + 1)| ≤
      |1 / (modeEnergy k - lam) - modeEnergy k / (modeEnergy k ^ 2 + 1)| +
      |Real.tan (φ / 2) / (modeEnergy k ^ 2 + 1)| := abs_sub _ _
  have hmul_tri : modeEnergy k * |1 / (modeEnergy k - lam) - modeEnergy k / (modeEnergy k ^ 2 + 1) -
      Real.tan (φ / 2) / (modeEnergy k ^ 2 + 1)| ≤ X + Y := by
    calc modeEnergy k * _ ≤ modeEnergy k * (_ + _) := mul_le_mul_of_nonneg_left htri hE0
      _ = X + Y := mul_add _ _ _
  have hsq : (modeEnergy k * |1 / (modeEnergy k - lam) - modeEnergy k / (modeEnergy k ^ 2 + 1) -
      Real.tan (φ / 2) / (modeEnergy k ^ 2 + 1)|) ^ 2 ≤ 2 * (X ^ 2 + Y ^ 2) := by
    calc _ ≤ (X + Y) ^ 2 := pow_le_pow_left₀ (by positivity) hmul_tri 2
      _ ≤ 2 * (X ^ 2 + Y ^ 2) := by nlinarith [sq_nonneg (X - Y)]
  calc _ ≤ 2 * (16 * (|lam| + 1) ^ 2 * torusBracketSq k ^ (-2 : ℝ) +
          4 * Real.tan (φ / 2) ^ 2 * torusBracketSq k ^ (-2 : ℝ)) := by
        linarith [hsq, ht1, ht2]
    _ = C * torusBracketSq k ^ (-2 : ℝ) := by dsimp only [C]; ring

/-- **Spectral equation for new eigenvalues**: for `Real.cos (φ / 2) ≠ 0` and
`lam : ℝ` avoiding sums of two squares, `resolventKernel x₀ (lam : ℂ) _` lies in the domain of
`pointScattererLaplacian x₀ φ` if and only if
`pointScattererSpectralFn lam = pointScattererSpectralNorm * Real.tan (φ / 2)`. -/
theorem resolventKernel_mem_pointScattererLaplacian_iff (x₀ : UnitAddTorus (Fin 2))
    {φ : ℝ} (hφ : Real.cos (φ / 2) ≠ 0)
    {lam : ℝ} (hlam : ∀ n : ℕ, IsSumTwoSq n → (n : ℝ) ≠ lam) :
    resolventKernel x₀ (lam : ℂ) (fun n hn h ↦ hlam n hn (by exact_mod_cast h)) ∈
        (pointScattererLaplacian x₀ φ).domain ↔
      pointScattererSpectralFn lam = pointScattererSpectralNorm * Real.tan (φ / 2) := by
  let ζ := Circle.exp φ
  let hz : ∀ n : ℕ, IsSumTwoSq n → (n : ℂ) ≠ (lam : ℂ) :=
    fun n hn h ↦ hlam n hn (by exact_mod_cast h)
  let g := resolventKernel x₀ (lam : ℂ) hz
  let u₀ := g - (1 + (ζ : ℂ))⁻¹ • (deficiencyPlusVec x₀ + (ζ : ℂ) • deficiencyMinusVec x₀)
  obtain ⟨hu₀_dom, hu₀_coeff⟩ := spectral_u0_mem_posLaplacian_domain x₀ hφ hlam
  have hdom_iff : g ∈ (pointScattererLaplacian x₀ φ).domain ↔
      u₀ ∈ (puncturedLaplacian x₀).domain := by
    constructor
    · intro hg
      have hg_dom := hg
      rw [pointScattererLaplacian_domain_eq, LinearPMap.mem_oneParamExtensionDom_iff] at hg_dom
      obtain ⟨w₀, c, hwg⟩ := hg_dom
      have hc_eq : c = (1 + (ζ : ℂ))⁻¹ := by
        by_contra hne
        have hdiff_dom : (c - (1 + (ζ : ℂ))⁻¹) •
            (deficiencyPlusVec x₀ + (ζ : ℂ) • deficiencyMinusVec x₀) ∈ posLaplacian.domain := by
          have heq : (c - (1 + (ζ : ℂ))⁻¹) •
              (deficiencyPlusVec x₀ + (ζ : ℂ) • deficiencyMinusVec x₀) = u₀ - (w₀ : TorusL2) := by
            dsimp only [u₀]; rw [hwg]; simp only [sub_smul]; abel
          rw [heq]
          exact posLaplacian.domain.sub_mem hu₀_dom ((puncturedLaplacian_le x₀).1 w₀.2)
        let d : ℂ := (c - (1 + (ζ : ℂ))⁻¹) * (1 + (ζ : ℂ))
        have hd_ne : d ≠ 0 := mul_ne_zero (sub_ne_zero.mpr hne) (one_add_circleExp_ne_zero hφ)
        have hsplit : deficiencyPlusVec x₀ + (ζ : ℂ) • deficiencyMinusVec x₀ =
            (1 + (ζ : ℂ)) • deficiencyPlusVec x₀ -
              (ζ : ℂ) • (deficiencyPlusVec x₀ - deficiencyMinusVec x₀) := by
          simp only [add_smul, one_smul, smul_sub]; abel
        have hdv : d • deficiencyPlusVec x₀ ∈ posLaplacian.domain := by
          have heq : d • deficiencyPlusVec x₀ =
              (c - (1 + (ζ : ℂ))⁻¹) • (deficiencyPlusVec x₀ + (ζ : ℂ) • deficiencyMinusVec x₀) +
                ((c - (1 + (ζ : ℂ))⁻¹) * (ζ : ℂ)) •
                  (deficiencyPlusVec x₀ - deficiencyMinusVec x₀) := by
            rw [hsplit, smul_sub, smul_smul, smul_smul]; dsimp only [d]; abel
          rw [heq]
          exact posLaplacian.domain.add_mem hdiff_dom (posLaplacian.domain.smul_mem _
            (deficiencyPlusVec_sub_deficiencyMinusVec_mem_posLaplacian_domain x₀))
        have hv_dom : deficiencyPlusVec x₀ ∈ posLaplacian.domain := by
          simpa only [smul_smul, inv_mul_cancel₀ hd_ne, one_smul] using
            posLaplacian.domain.smul_mem d⁻¹ hdv
        exact resolventKernel_not_mem_posLaplacian_domain x₀ Complex.I I_not_mem_sumTwoSq hv_dom
      have hu₀_w₀ : u₀ = (w₀ : TorusL2) := by
        dsimp only [u₀]; rw [hwg, hc_eq, add_sub_cancel_right]
      exact hu₀_w₀ ▸ w₀.2
    · intro hu₀_punc
      rw [pointScattererLaplacian_domain_eq, LinearPMap.mem_oneParamExtensionDom_iff]
      refine ⟨⟨u₀, hu₀_punc⟩, (1 + (ζ : ℂ))⁻¹, ?_⟩
      dsimp only [u₀]; abel
  have heval : pointEvalCLM x₀ ⟨u₀, hu₀_dom⟩ =
      ((pointScattererSpectralFn lam - pointScattererSpectralNorm * Real.tan (φ / 2) : ℝ) : ℂ) := by
    rw [pointEvalCLM_apply]
    let f₁ : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) - lam) - (n : ℝ) / ((n : ℝ) ^ 2 + 1)
    let f₂ : ℕ → ℝ := fun n ↦ Real.tan (φ / 2) / ((n : ℝ) ^ 2 + 1)
    have hterm (k : Fin 2 → ℤ) : mFourierCoeff (⟨u₀, hu₀_dom⟩ : FracSobolev (Fin 2) 2).val k *
        mFourier k x₀ = ((f₁ (fiberMap k) - f₂ (fiberMap k) : ℝ) : ℂ) := by
      change mFourierCoeff u₀ k * mFourier k x₀ = _
      rw [hu₀_coeff k, mul_right_comm]
      have hunit : star (mFourier k x₀) * mFourier k x₀ = 1 := by
        rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
          norm_mFourier_apply, one_pow, Complex.ofReal_one]
      rw [hunit, one_mul, modeEnergy_eq_fiberMap]
    simp_rw [hterm]
    rw [← Complex.ofReal_tsum]
    congr 1
    have hsum1 : Summable fun k : Fin 2 → ℤ ↦ f₁ (fiberMap k) := by
      simpa only [f₁, modeEnergy_eq_fiberMap] using spectral_diff_summable lam hlam
    have hsum2 : Summable fun k : Fin 2 → ℤ ↦ f₂ (fiberMap k) := by
      refine (inv_sq_add_one_summable.mul_left (Real.tan (φ / 2))).congr fun k ↦ ?_
      dsimp only [f₂]
      rw [modeEnergy_eq_fiberMap, mul_one_div]
    rw [hsum1.tsum_sub hsum2, (tsum_comp_fiberMap_eq (g := f₁) hsum1).2,
      (tsum_comp_fiberMap_eq (g := f₂) hsum2).2]
    have hspec : ∑' n : ℕ, (r2 n : ℝ) * f₁ n = pointScattererSpectralFn lam := rfl
    have hnorm_tan : ∑' n : ℕ, (r2 n : ℝ) * f₂ n =
        pointScattererSpectralNorm * Real.tan (φ / 2) := by
      rw [pointScattererSpectralNorm_def, ← tsum_mul_right]
      refine tsum_congr fun n ↦ ?_
      dsimp only [f₂]; ring
    rw [hspec, hnorm_tan]
  rw [hdom_iff, puncturedLaplacian_domain, mem_puncturedLaplacianDom_iff]
  constructor
  · rintro ⟨hu', h0⟩
    have h0' : pointEvalCLM x₀ ⟨u₀, hu₀_dom⟩ = 0 := h0
    rw [heval, Complex.ofReal_eq_zero, sub_eq_zero] at h0'
    exact h0'
  · intro hspec
    refine ⟨hu₀_dom, ?_⟩
    rw [heval, hspec, sub_self, Complex.ofReal_zero]

/-- Whenever `resolventKernel x₀ (lam : ℂ) _` lies in `(pointScattererLaplacian x₀ φ).domain`,
it is a `lam`-eigenvector of `pointScattererLaplacian x₀ φ`. -/
theorem pointScattererLaplacian_resolventKernel_eq (x₀ : UnitAddTorus (Fin 2)) (φ : ℝ)
    {lam : ℝ} (hlam : ∀ n : ℕ, IsSumTwoSq n → (n : ℝ) ≠ lam)
    (hmem : resolventKernel x₀ (lam : ℂ) (fun n hn h ↦ hlam n hn (by exact_mod_cast h)) ∈
      (pointScattererLaplacian x₀ φ).domain) :
    pointScattererLaplacian x₀ φ
        ⟨resolventKernel x₀ (lam : ℂ) (fun n hn h ↦ hlam n hn (by exact_mod_cast h)), hmem⟩ =
      (lam : ℂ) • resolventKernel x₀ (lam : ℂ) (fun n hn h ↦ hlam n hn (by exact_mod_cast h)) := by
  have hadj := (pointScattererLaplacian_le_adjoint x₀ φ).2
    (x := ⟨resolventKernel x₀ (lam : ℂ) (fun n hn h ↦ hlam n hn (by exact_mod_cast h)), hmem⟩)
    (y := ⟨resolventKernel x₀ (lam : ℂ) (fun n hn h ↦ hlam n hn (by exact_mod_cast h)),
      (pointScattererLaplacian_le_adjoint x₀ φ).1 hmem⟩) rfl
  rw [hadj]
  exact adjoint_puncturedLaplacian_resolventKernel x₀ (lam : ℂ) _

/-- Complete characterization of new eigenvalues `lam ∉ sumTwoSqSet` of
`pointScattererLaplacian x₀ φ` for `Real.cos (φ / 2) ≠ 0`. -/
theorem pointScattererLaplacian_eigenvector_of_not_sumTwoSq_iff (x₀ : UnitAddTorus (Fin 2))
    {φ : ℝ} (hφ : Real.cos (φ / 2) ≠ 0)
    {lam : ℝ} (hlam : ∀ n : ℕ, IsSumTwoSq n → (n : ℝ) ≠ lam) (u : TorusL2) :
    (∃ hu : u ∈ (pointScattererLaplacian x₀ φ).domain,
        pointScattererLaplacian x₀ φ ⟨u, hu⟩ = (lam : ℂ) • u) ↔
      (u = 0 ∨ (pointScattererSpectralFn lam = pointScattererSpectralNorm * Real.tan (φ / 2) ∧
        ∃ c : ℂ, u = c • resolventKernel x₀ (lam : ℂ)
          (fun n hn h ↦ hlam n hn (by exact_mod_cast h)))) := by
  let hz : ∀ n : ℕ, IsSumTwoSq n → (n : ℂ) ≠ (lam : ℂ) :=
    fun n hn h ↦ hlam n hn (by exact_mod_cast h)
  let g := resolventKernel x₀ (lam : ℂ) hz
  constructor
  · rintro ⟨hu, hTu⟩
    have hadj_dom : u ∈ (puncturedLaplacian x₀)†.domain :=
      (pointScattererLaplacian_le_adjoint x₀ φ).1 hu
    have hadj_eq : (puncturedLaplacian x₀)† ⟨u, hadj_dom⟩ = (lam : ℂ) • u := by
      have h := (pointScattererLaplacian_le_adjoint x₀ φ).2
        (x := ⟨u, hu⟩) (y := ⟨u, hadj_dom⟩) rfl
      exact h.symm.trans hTu
    obtain ⟨c, hc⟩ := eq_smul_resolventKernel_of_adjoint_apply_eq x₀ (lam : ℂ) hz
      ⟨u, hadj_dom⟩ hadj_eq
    change u = c • g at hc
    by_cases hc0 : c = 0
    · exact Or.inl (by rw [hc, hc0, zero_smul])
    · have hg_dom : g ∈ (pointScattererLaplacian x₀ φ).domain := by
        have heq : g = c⁻¹ • u := by rw [hc, smul_smul, inv_mul_cancel₀ hc0, one_smul]
        rw [heq]
        exact (pointScattererLaplacian x₀ φ).domain.smul_mem c⁻¹ hu
      have hspec := (resolventKernel_mem_pointScattererLaplacian_iff x₀ hφ hlam).mp hg_dom
      exact Or.inr ⟨hspec, ⟨c, hc⟩⟩
  · rintro (rfl | ⟨hspec, c, rfl⟩)
    · exact ⟨(pointScattererLaplacian x₀ φ).domain.zero_mem, by
        change pointScattererLaplacian x₀ φ (0 : (pointScattererLaplacian x₀ φ).domain) =
          (lam : ℂ) • (0 : TorusL2)
        rw [LinearPMap.map_zero, smul_zero]⟩
    · have hg_dom : g ∈ (pointScattererLaplacian x₀ φ).domain :=
        (resolventKernel_mem_pointScattererLaplacian_iff x₀ hφ hlam).mpr hspec
      have hcg_dom : c • g ∈ (pointScattererLaplacian x₀ φ).domain :=
        (pointScattererLaplacian x₀ φ).domain.smul_mem c hg_dom
      refine ⟨hcg_dom, ?_⟩
      have hsmul : (⟨c • g, hcg_dom⟩ : (pointScattererLaplacian x₀ φ).domain) =
          c • ⟨g, hg_dom⟩ := rfl
      rw [hsmul, LinearPMap.map_smul, pointScattererLaplacian_resolventKernel_eq x₀ φ hlam hg_dom,
        smul_comm]

/-- $L^2$-normalized Green's function (eigenfunction) at energy `lam ∉ sumTwoSqSet`. -/
def normalizedResolventKernel (x₀ : UnitAddTorus (Fin 2)) (lam : ℝ)
    (hlam : ∀ n : ℕ, IsSumTwoSq n → (n : ℝ) ≠ lam) : TorusL2 :=
  ((‖resolventKernel x₀ (lam : ℂ) (fun n hn h ↦ hlam n hn (by exact_mod_cast h))‖⁻¹ : ℝ) : ℂ) •
    resolventKernel x₀ (lam : ℂ) (fun n hn h ↦ hlam n hn (by exact_mod_cast h))

/-- Definitional formula for `normalizedResolventKernel`. -/
theorem normalizedResolventKernel_def (x₀ : UnitAddTorus (Fin 2)) (lam : ℝ)
    (hlam : ∀ n : ℕ, IsSumTwoSq n → (n : ℝ) ≠ lam) :
    normalizedResolventKernel x₀ lam hlam =
      ((‖resolventKernel x₀ (lam : ℂ)
        (fun n hn h ↦ hlam n hn (by exact_mod_cast h))‖⁻¹ : ℝ) : ℂ) •
        resolventKernel x₀ (lam : ℂ) (fun n hn h ↦ hlam n hn (by exact_mod_cast h)) := by rfl

/-- `normalizedResolventKernel x₀ lam hlam` has unit $L^2$-norm. -/
theorem norm_normalizedResolventKernel (x₀ : UnitAddTorus (Fin 2)) (lam : ℝ)
    (hlam : ∀ n : ℕ, IsSumTwoSq n → (n : ℝ) ≠ lam) :
    ‖normalizedResolventKernel x₀ lam hlam‖ = 1 := by
  let hz : ∀ n : ℕ, IsSumTwoSq n → (n : ℂ) ≠ (lam : ℂ) :=
    fun n hn h ↦ hlam n hn (by exact_mod_cast h)
  have hne : ‖resolventKernel x₀ (lam : ℂ) hz‖ ≠ 0 :=
    norm_ne_zero_iff.mpr (resolventKernel_ne_zero x₀ (lam : ℂ) hz)
  rw [normalizedResolventKernel_def, norm_smul, Complex.norm_real,
    Real.norm_of_nonneg (by positivity)]
  exact inv_mul_cancel₀ hne

/-- Squared $L^2$-norm of `resolventKernel x₀ (lam : ℂ) _` in terms of `Nat.r2`. -/
theorem norm_sq_resolventKernel_eq_tsum (x₀ : UnitAddTorus (Fin 2)) (lam : ℝ)
    (hlam : ∀ n : ℕ, IsSumTwoSq n → (n : ℝ) ≠ lam) :
    ‖resolventKernel x₀ (lam : ℂ) (fun n hn h ↦ hlam n hn (by exact_mod_cast h))‖ ^ 2 =
      ∑' m : ℕ, (r2 m : ℝ) * |(m : ℝ) - lam| ^ (-2 : ℝ) := by
  let hz : ∀ n : ℕ, IsSumTwoSq n → (n : ℂ) ≠ (lam : ℂ) :=
    fun n hn h ↦ hlam n hn (by exact_mod_cast h)
  let g := resolventKernel x₀ (lam : ℂ) hz
  have hpl := (hasSum_norm_sq_torusL2 g).summable
  have hcongr : (fun k : Fin 2 → ℤ ↦ ‖mFourierCoeff g k‖ ^ 2) =
      fun k : Fin 2 → ℤ ↦ |(fiberMap k : ℝ) - lam| ^ (-2 : ℝ) := by
    funext k
    dsimp only [g]
    rw [mFourierCoeff_resolventKernel, norm_div, norm_star, norm_mFourier_apply, div_pow, one_pow,
      modeEnergy_eq_fiberMap, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
      Real.rpow_neg (abs_nonneg _), Real.rpow_two, one_div]
  rw [hcongr] at hpl
  have hfib := tsum_comp_fiberMap_eq (g := fun m : ℕ ↦ |(m : ℝ) - lam| ^ (-2 : ℝ)) hpl
  have htsum : ∑' k : Fin 2 → ℤ, |(fiberMap k : ℝ) - lam| ^ (-2 : ℝ) =
      ∑' m : ℕ, (r2 m : ℝ) * |(m : ℝ) - lam| ^ (-2 : ℝ) := hfib.2
  rw [← (hasSum_norm_sq_torusL2 g).tsum_eq, hcongr, htsum]

/-- Squared Fourier-mode momentum distribution of `normalizedResolventKernel x₀ lam hlam`. -/
theorem norm_sq_mFourierCoeff_normalizedResolventKernel (x₀ : UnitAddTorus (Fin 2)) (lam : ℝ)
    (hlam : ∀ n : ℕ, IsSumTwoSq n → (n : ℝ) ≠ lam) (k : Fin 2 → ℤ) :
    ‖mFourierCoeff (normalizedResolventKernel x₀ lam hlam) k‖ ^ 2 =
      |modeEnergy k - lam| ^ (-2 : ℝ) /
        (∑' m : ℕ, (r2 m : ℝ) * |(m : ℝ) - lam| ^ (-2 : ℝ)) := by
  rw [normalizedResolventKernel_def, mFourierCoeff_smul_torusL2, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (by positivity), mul_pow, inv_pow, ← div_eq_inv_mul,
    norm_sq_resolventKernel_eq_tsum x₀ lam hlam]
  congr 1
  rw [mFourierCoeff_resolventKernel, norm_div, norm_star, norm_mFourier_apply, div_pow, one_pow,
    ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, Real.rpow_neg (abs_nonneg _),
    Real.rpow_two, one_div]

/-- At scatterer site `x₀ = 0`, the Fourier coefficients of `resolventKernel 0 (lam : ℂ) _`
simplify to `1 / ((modeEnergy k : ℂ) - (lam : ℂ))`. -/
theorem mFourierCoeff_resolventKernel_zero (lam : ℝ)
    (hlam : ∀ n : ℕ, IsSumTwoSq n → (n : ℝ) ≠ lam) (k : Fin 2 → ℤ) :
    mFourierCoeff (resolventKernel 0 (lam : ℂ) (fun n hn h ↦ hlam n hn (by exact_mod_cast h))) k =
      1 / ((modeEnergy k : ℂ) - (lam : ℂ)) := by
  rw [mFourierCoeff_resolventKernel, mFourier_apply_zero, star_one]

end NewEigenvalues

end UnitAddTorus

end
