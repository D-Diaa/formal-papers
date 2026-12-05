module

public import PaperLib.NumericalAnalysis.Approximation.DiscreteHaar
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Discrete Periodic Daubechies D4 Wavelet Transforms in 1D and 2D

Finite-dimensional periodic orthogonal Daubechies D4 (4-tap) wavelet transforms on dyadic grids
of sizes `2 ^ L` and `2 ^ L × 2 ^ L` inside `namespace DaubechiesD4`:

1. **Daubechies D4 filters and two vanishing moments**: `d4Low` (`h₀, h₁, h₂, h₃`) and quadrature
   mirror `d4High` (`g₀, g₁, g₂, g₃`), orthogonality across even shifts, normalization
   `∑ m, d4Low m = √2`, and vanishing moments `∑ m, d4High m = 0` and `∑ m, m * d4High m = 0`.
2. **Periodic single-step D4 filter bank**: `d4StepEquiv` (`ℝ^{2n} ≃ₗᵢ ℝ^n ⊕ ℝ^n`, agreeing with
   `DiscreteHaar.haarStepEquiv 1` at `n = 1`), explicit inverse, orthogonal `d4StepMatrix`, and
   Lebesgue volume preservation.
3. **Iterated 1D and separable 2D periodic D4 transforms**: `d4Transform1D L` and
   `d4Transform2D L` onto `EuclideanSpace ℝ (DiscreteHaar.HaarIndex{1,2}D L)`, step recurrences,
   global scaling sums, commutation `d4Step2DEquiv_comm`, Parseval identities, `d4Matrix1D`, and
   Lebesgue volume preservation.
4. **Exactness, concrete witnesses, and sharpness**: annihilation of constant and interior affine
   signals in 1D and 2D, exact `L = 2` 1D and `L = 1` 2D witnesses, nonzero second moment, and
   normalization sharpness.

## Main declarations

* Filters: `DaubechiesD4.d4Low`, `DaubechiesD4.d4High`, `DaubechiesD4.sum_d4Low_sq`,
  `DaubechiesD4.sum_d4High_sq`, `DaubechiesD4.d4Low_shift_ortho`,
  `DaubechiesD4.d4High_shift_ortho`, `DaubechiesD4.d4Low_d4High_ortho`,
  `DaubechiesD4.d4Low_d4High_shift_ortho`, `DaubechiesD4.d4High_d4Low_shift_ortho`,
  `DaubechiesD4.sum_d4Low_eq_sqrt_two`, `DaubechiesD4.d4High_vanishing_zero`,
  `DaubechiesD4.d4High_vanishing_one`.
* 1D & 2D transforms: `DaubechiesD4.d4StepEquiv`, `DaubechiesD4.d4StepMatrix`,
  `DaubechiesD4.measurePreserving_d4StepEquiv`, `DaubechiesD4.d4Transform1D`,
  `DaubechiesD4.d4Transform1D_apply_none_eq_sum`, `DaubechiesD4.d4Transform1D_norm_sq`,
  `DaubechiesD4.d4Matrix1D`, `DaubechiesD4.measurePreserving_d4Transform1D`,
  `DaubechiesD4.d4StepHoriz`, `DaubechiesD4.d4StepVert`, `DaubechiesD4.d4Step2DEquiv`,
  `DaubechiesD4.d4Step2DEquiv_comm`, `DaubechiesD4.d4Transform2D`,
  `DaubechiesD4.d4Transform2D_apply_none_eq_sum`, `DaubechiesD4.measurePreserving_d4Transform2D`.
* Exactness & sharpness: `DaubechiesD4.d4StepEquiv_const_detail_eq_zero`,
  `DaubechiesD4.d4StepEquiv_linear_interior_detail_eq_zero`,
  `DaubechiesD4.d4Transform1D_two_witness`, `DaubechiesD4.d4Transform2D_one_witness`,
  `DaubechiesD4.d4High_second_moment_ne_zero`, `DaubechiesD4.unnormalized_d4_not_isometry`.
-/

public section

open scoped BigOperators Matrix RealInnerProductSpace

namespace DaubechiesD4

/-! ### Helper Arithmetic, Periodic Shifts, and Orthogonal Matrix Lemmas -/

section Helpers

private lemma sqrt_two_ne_zero : Real.sqrt 2 ≠ 0 := by positivity

private lemma sq_sqrt_two : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)

private lemma sq_sqrt_three : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)

private lemma mul_self_sqrt_two : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)

private lemma sum_fin_two_mul {M : Type*} [AddCommMonoid M] (n : ℕ) (f : Fin (2 * n) → M) :
    ∑ i : Fin (2 * n), f i =
      ∑ j : Fin n, (f ⟨2 * j.1, by omega⟩ + f ⟨2 * j.1 + 1, by omega⟩) := by
  let e : Fin n ⊕ Fin n ≃ Fin (2 * n) :=
    { toFun := Sum.elim (fun j ↦ ⟨2 * j.1, by omega⟩) (fun j ↦ ⟨2 * j.1 + 1, by omega⟩)
      invFun := fun i ↦ if i.1 % 2 = 0 then Sum.inl ⟨i.1 / 2, by omega⟩
        else Sum.inr ⟨i.1 / 2, by omega⟩
      left_inv := fun s ↦ by
        cases s with
        | inl j => simp [show (2 * j.1) % 2 = 0 by omega, show (2 * j.1) / 2 = j.1 by omega]
        | inr j => simp [show (2 * j.1 + 1) / 2 = j.1 by omega]
      right_inv := fun i ↦ by
        by_cases h : i.1 % 2 = 0
        · simp only [h, ↓reduceIte, Sum.elim_inl]; exact Fin.ext (by dsimp; omega)
        · simp only [h, ↓reduceIte, Sum.elim_inr]; exact Fin.ext (by dsimp; omega) }
  rw [← Fintype.sum_equiv e (fun s ↦ f (e s)) f (fun _ ↦ rfl), Fintype.sum_sum_type,
    ← Finset.sum_add_distrib]
  rfl

private def d4Next {n : ℕ} (j : Fin n) : Fin n :=
  ⟨(j.1 + 1) % n, Nat.mod_lt _ (Fin.pos j)⟩

private def d4Prev {n : ℕ} (j : Fin n) : Fin n :=
  ⟨(j.1 + n - 1) % n, Nat.mod_lt _ (Fin.pos j)⟩

private lemma d4Prev_d4Next {n : ℕ} (j : Fin n) : d4Prev (d4Next j) = j := by
  apply Fin.ext; dsimp [d4Prev, d4Next]; have hj : j.1 < n := j.2
  by_cases h : j.1 + 1 < n
  · rw [Nat.mod_eq_of_lt h, show j.1 + 1 + n - 1 = j.1 + n by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt hj]
  · have hjn : j.1 + 1 = n := by omega
    rw [hjn, Nat.mod_self, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]; omega

private lemma d4Next_d4Prev {n : ℕ} (j : Fin n) : d4Next (d4Prev j) = j := by
  apply Fin.ext; dsimp [d4Next, d4Prev]; have hj : j.1 < n := j.2; have hn := Fin.pos j
  by_cases h : j.1 = 0
  · have hm : (n - 1) % n = n - 1 := Nat.mod_eq_of_lt (by omega)
    rw [h, Nat.zero_add, hm, show n - 1 + 1 = n by omega, Nat.mod_self]
  · have hm : (j.1 + n - 1) % n = j.1 - 1 := by
      rw [show j.1 + n - 1 = (j.1 - 1) + n by omega, Nat.add_mod_right]
      exact Nat.mod_eq_of_lt (by omega)
    rw [hm, show j.1 - 1 + 1 = j.1 by omega, Nat.mod_eq_of_lt hj]

private def d4NextEquiv (n : ℕ) : Fin n ≃ Fin n where
  toFun := d4Next
  invFun := d4Prev
  left_inv := d4Prev_d4Next
  right_inv := d4Next_d4Prev

private lemma d4Wrap_zero {n : ℕ} (j : Fin n) :
    (⟨(2 * j.1 + 0) % (2 * n), Nat.mod_lt _ (by have := Fin.pos j; omega)⟩ : Fin (2 * n)) =
      ⟨2 * j.1, by omega⟩ :=
  Fin.ext (by dsimp; exact Nat.mod_eq_of_lt (by omega))

private lemma d4Wrap_one {n : ℕ} (j : Fin n) :
    (⟨(2 * j.1 + 1) % (2 * n), Nat.mod_lt _ (by have := Fin.pos j; omega)⟩ : Fin (2 * n)) =
      ⟨2 * j.1 + 1, by omega⟩ :=
  Fin.ext (by dsimp; exact Nat.mod_eq_of_lt (by omega))

private lemma d4Wrap_two {n : ℕ} (j : Fin n) :
    (⟨(2 * j.1 + 2) % (2 * n), Nat.mod_lt _ (by have := Fin.pos j; omega)⟩ : Fin (2 * n)) =
      ⟨2 * (d4Next j).1, by omega⟩ := by
  apply Fin.ext; dsimp [d4Next]; have hj : j.1 < n := j.2
  by_cases h : j.1 + 1 < n
  · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt h]; omega
  · have hjn : j.1 + 1 = n := by omega
    rw [show 2 * j.1 + 2 = 2 * n by omega, Nat.mod_self, hjn, Nat.mod_self]

private lemma d4Wrap_three {n : ℕ} (j : Fin n) :
    (⟨(2 * j.1 + 3) % (2 * n), Nat.mod_lt _ (by have := Fin.pos j; omega)⟩ : Fin (2 * n)) =
      ⟨2 * (d4Next j).1 + 1, by omega⟩ := by
  apply Fin.ext; dsimp [d4Next]; have hj : j.1 < n := j.2; have hn := Fin.pos j
  by_cases h : j.1 + 1 < n
  · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt h]; omega
  · have hjn : j.1 + 1 = n := by omega
    have hmod : (2 * n + 1) % (2 * n) = 1 := by
      rw [Nat.add_mod, Nat.mod_self, Nat.zero_add, Nat.mod_mod, Nat.mod_eq_of_lt (by omega)]
    rw [show 2 * j.1 + 3 = 2 * n + 1 by omega, hmod, hjn, Nat.mod_self]

private noncomputable def orthoMat {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α]
    (f : EuclideanSpace ℝ α ≃ₗᵢ[ℝ] EuclideanSpace ℝ β) : Matrix β α ℝ :=
  Matrix.of fun b a ↦ f (EuclideanSpace.single a 1) b

private lemma orthoMat_mulVec {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α]
    (f : EuclideanSpace ℝ α ≃ₗᵢ[ℝ] EuclideanSpace ℝ β) (x : EuclideanSpace ℝ α) :
    orthoMat f *ᵥ x.ofLp = (f x).ofLp := by
  have hx : x = ∑ a : α, x a • EuclideanSpace.single a (1 : ℝ) := by
    ext a; simp [Pi.single_apply]
  ext b; conv_rhs => rw [hx, map_sum]
  simp only [orthoMat, Matrix.mulVec, dotProduct, Matrix.of_apply, map_smul, WithLp.ofLp_sum,
    Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, mul_comm]

private lemma orthoMat_transpose_mulVec {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α]
    (f : EuclideanSpace ℝ α ≃ₗᵢ[ℝ] EuclideanSpace ℝ β) (y : EuclideanSpace ℝ β) :
    (orthoMat f)ᵀ *ᵥ y.ofLp = (f.symm y).ofLp := by
  ext a
  have h1 : inner ℝ (f (EuclideanSpace.single a 1)) y =
      inner ℝ (EuclideanSpace.single a (1 : ℝ)) (f.symm y) := by
    simpa [LinearIsometryEquiv.apply_symm_apply] using
      f.inner_map_map (EuclideanSpace.single a 1) (f.symm y)
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial] at h1
  have hrhs : ∑ i : α, (f.symm y) i * (EuclideanSpace.single a (1 : ℝ)) i = (f.symm y) a := by simp
  rw [hrhs] at h1
  simp only [orthoMat, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.of_apply]
  simpa [mul_comm] using h1

private lemma orthoMat_mul_transpose {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α]
    [DecidableEq β] (f : EuclideanSpace ℝ α ≃ₗᵢ[ℝ] EuclideanSpace ℝ β) :
    orthoMat f * (orthoMat f)ᵀ = 1 := by
  ext b₁ b₂
  have hv := congrFun (by
    rw [← Matrix.mulVec_mulVec, orthoMat_transpose_mulVec f (EuclideanSpace.single b₂ 1),
      orthoMat_mulVec f, LinearIsometryEquiv.apply_symm_apply] :
    (orthoMat f * (orthoMat f)ᵀ) *ᵥ (EuclideanSpace.single b₂ (1 : ℝ)).ofLp =
      (EuclideanSpace.single b₂ (1 : ℝ)).ofLp) b₁
  have hs : (EuclideanSpace.single b₂ (1 : ℝ)).ofLp = Pi.single b₂ 1 := by
    ext b; simp [PiLp.single_apply, Pi.single_apply]
  rw [hs, Matrix.mulVec_single_one] at hv
  simpa [Matrix.one_apply, Pi.single_apply, eq_comm] using hv

private lemma orthoMat_transpose_mul {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α]
    (f : EuclideanSpace ℝ α ≃ₗᵢ[ℝ] EuclideanSpace ℝ β) :
    (orthoMat f)ᵀ * orthoMat f = 1 := by
  ext a₁ a₂
  have hv := congrFun (by
    rw [← Matrix.mulVec_mulVec, orthoMat_mulVec f (EuclideanSpace.single a₂ 1),
      orthoMat_transpose_mulVec f, LinearIsometryEquiv.symm_apply_apply] :
    ((orthoMat f)ᵀ * orthoMat f) *ᵥ (EuclideanSpace.single a₂ (1 : ℝ)).ofLp =
      (EuclideanSpace.single a₂ (1 : ℝ)).ofLp) a₁
  have hs : (EuclideanSpace.single a₂ (1 : ℝ)).ofLp = Pi.single a₂ 1 := by
    ext a; simp [PiLp.single_apply, Pi.single_apply]
  rw [hs, Matrix.mulVec_single_one] at hv
  simpa [Matrix.one_apply, Pi.single_apply, eq_comm] using hv

end Helpers

/-! ### 1. Daubechies D4 Filter Coefficients, Orthogonality, and Vanishing Moments -/

section Filters

/-- Daubechies D4 low-pass scaling filter coefficients `(h₀, h₁, h₂, h₃)`:
`h₀ = (1 + √3)/(4√2)`, `h₁ = (3 + √3)/(4√2)`, `h₂ = (3 - √3)/(4√2)`, `h₃ = (1 - √3)/(4√2)`. -/
noncomputable def d4Low (m : Fin 4) : ℝ :=
  match m with
  | 0 => (1 + Real.sqrt 3) / (4 * Real.sqrt 2)
  | 1 => (3 + Real.sqrt 3) / (4 * Real.sqrt 2)
  | 2 => (3 - Real.sqrt 3) / (4 * Real.sqrt 2)
  | 3 => (1 - Real.sqrt 3) / (4 * Real.sqrt 2)

/-- Definitional expansion of `DaubechiesD4.d4Low`. -/
theorem d4Low_def :
    d4Low = fun m : Fin 4 ↦
      match m with
      | 0 => (1 + Real.sqrt 3) / (4 * Real.sqrt 2)
      | 1 => (3 + Real.sqrt 3) / (4 * Real.sqrt 2)
      | 2 => (3 - Real.sqrt 3) / (4 * Real.sqrt 2)
      | 3 => (1 - Real.sqrt 3) / (4 * Real.sqrt 2) := by rfl

/-- Value of `DaubechiesD4.d4Low 0`. -/
@[simp, grind =] theorem d4Low_zero : d4Low 0 = (1 + Real.sqrt 3) / (4 * Real.sqrt 2) := by rfl

/-- Value of `DaubechiesD4.d4Low 1`. -/
@[simp, grind =] theorem d4Low_one : d4Low 1 = (3 + Real.sqrt 3) / (4 * Real.sqrt 2) := by rfl

/-- Value of `DaubechiesD4.d4Low 2`. -/
@[simp, grind =] theorem d4Low_two : d4Low 2 = (3 - Real.sqrt 3) / (4 * Real.sqrt 2) := by rfl

/-- Value of `DaubechiesD4.d4Low 3`. -/
@[simp, grind =] theorem d4Low_three : d4Low 3 = (1 - Real.sqrt 3) / (4 * Real.sqrt 2) := by rfl

/-- Daubechies D4 quadrature mirror high-pass wavelet filter `(g₀, g₁, g₂, g₃)`. -/
noncomputable def d4High (m : Fin 4) : ℝ :=
  match m with
  | 0 => (1 - Real.sqrt 3) / (4 * Real.sqrt 2)
  | 1 => -(3 - Real.sqrt 3) / (4 * Real.sqrt 2)
  | 2 => (3 + Real.sqrt 3) / (4 * Real.sqrt 2)
  | 3 => -(1 + Real.sqrt 3) / (4 * Real.sqrt 2)

/-- Definitional expansion of `DaubechiesD4.d4High`. -/
theorem d4High_def :
    d4High = fun m : Fin 4 ↦
      match m with
      | 0 => (1 - Real.sqrt 3) / (4 * Real.sqrt 2)
      | 1 => -(3 - Real.sqrt 3) / (4 * Real.sqrt 2)
      | 2 => (3 + Real.sqrt 3) / (4 * Real.sqrt 2)
      | 3 => -(1 + Real.sqrt 3) / (4 * Real.sqrt 2) := by rfl

/-- Value of `DaubechiesD4.d4High 0`. -/
@[simp, grind =] theorem d4High_zero : d4High 0 = (1 - Real.sqrt 3) / (4 * Real.sqrt 2) := by rfl

/-- Value of `DaubechiesD4.d4High 1`. -/
@[simp, grind =] theorem d4High_one : d4High 1 = -(3 - Real.sqrt 3) / (4 * Real.sqrt 2) := by rfl

/-- Value of `DaubechiesD4.d4High 2`. -/
@[simp, grind =] theorem d4High_two : d4High 2 = (3 + Real.sqrt 3) / (4 * Real.sqrt 2) := by rfl

/-- Value of `DaubechiesD4.d4High 3`. -/
@[simp, grind =] theorem d4High_three : d4High 3 = -(1 + Real.sqrt 3) / (4 * Real.sqrt 2) := by rfl

/-- Quadrature mirror relation `g m = (-1) ^ m * h (3 - m)`. -/
theorem d4High_eq_qmf (m : Fin 4) :
    d4High m = (-1 : ℝ) ^ m.1 * d4Low ⟨3 - m.1, by omega⟩ := by fin_cases m <;> simp <;> ring

/-- Unit `ℓ²` normalization of the Daubechies D4 scaling filter: `∑ m, h m ^ 2 = 1`. -/
theorem sum_d4Low_sq : ∑ m : Fin 4, d4Low m ^ 2 = 1 := by
  have hs2 := sqrt_two_ne_zero; have hsq2 := sq_sqrt_two; have hsq3 := sq_sqrt_three
  rw [Fin.sum_univ_four]; simp only [d4Low_zero, d4Low_one, d4Low_two, d4Low_three]
  field_simp [hs2]; nlinarith

/-- Unit `ℓ²` normalization of the Daubechies D4 wavelet filter: `∑ m, g m ^ 2 = 1`. -/
theorem sum_d4High_sq : ∑ m : Fin 4, d4High m ^ 2 = 1 := by
  have hs2 := sqrt_two_ne_zero; have hsq2 := sq_sqrt_two; have hsq3 := sq_sqrt_three
  rw [Fin.sum_univ_four]; simp only [d4High_zero, d4High_one, d4High_two, d4High_three]
  field_simp [hs2]; nlinarith

/-- Two-shift orthogonality of the D4 scaling filter: `h₀ h₂ + h₁ h₃ = 0`. -/
theorem d4Low_shift_ortho : d4Low 0 * d4Low 2 + d4Low 1 * d4Low 3 = 0 := by
  have hs2 := sqrt_two_ne_zero; have hsq3 := sq_sqrt_three
  simp only [d4Low_zero, d4Low_one, d4Low_two, d4Low_three]; field_simp [hs2]; nlinarith

/-- Two-shift orthogonality of the D4 wavelet filter: `g₀ g₂ + g₁ g₃ = 0`. -/
theorem d4High_shift_ortho : d4High 0 * d4High 2 + d4High 1 * d4High 3 = 0 := by
  have hs2 := sqrt_two_ne_zero; have hsq3 := sq_sqrt_three
  simp only [d4High_zero, d4High_one, d4High_two, d4High_three]; field_simp [hs2]; nlinarith

/-- Zero-shift cross-orthogonality between scaling and wavelet filters: `∑ m, h m * g m = 0`. -/
theorem d4Low_d4High_ortho : ∑ m : Fin 4, d4Low m * d4High m = 0 := by
  rw [Fin.sum_univ_four]; simp; ring

/-- Forward two-shift cross-orthogonality: `h₀ g₂ + h₁ g₃ = 0`. -/
theorem d4Low_d4High_shift_ortho : d4Low 0 * d4High 2 + d4Low 1 * d4High 3 = 0 := by simp; ring

/-- Backward two-shift cross-orthogonality: `g₀ h₂ + g₁ h₃ = 0`. -/
theorem d4High_d4Low_shift_ortho : d4High 0 * d4Low 2 + d4High 1 * d4Low 3 = 0 := by simp; ring

/-- Normalization sum of the D4 scaling filter: `∑ m, h m = √2`. -/
theorem sum_d4Low_eq_sqrt_two : ∑ m : Fin 4, d4Low m = Real.sqrt 2 := by
  have hs2 := sqrt_two_ne_zero; have hsq2 := sq_sqrt_two
  rw [Fin.sum_univ_four]; simp only [d4Low_zero, d4Low_one, d4Low_two, d4Low_three]
  field_simp [hs2]; nlinarith

/-- Even-tap sum of the D4 scaling filter: `h₀ + h₂ = 1 / √2`. -/
theorem d4Low_even_sum : d4Low 0 + d4Low 2 = 1 / Real.sqrt 2 := by
  have hs2 := sqrt_two_ne_zero; simp only [d4Low_zero, d4Low_two]; field_simp [hs2]; ring

/-- Odd-tap sum of the D4 scaling filter: `h₁ + h₃ = 1 / √2`. -/
theorem d4Low_odd_sum : d4Low 1 + d4Low 3 = 1 / Real.sqrt 2 := by
  have hs2 := sqrt_two_ne_zero; simp only [d4Low_one, d4Low_three]; field_simp [hs2]; ring

/-- Even-tap sum of the D4 wavelet filter: `g₀ + g₂ = 1 / √2`. -/
theorem d4High_even_sum : d4High 0 + d4High 2 = 1 / Real.sqrt 2 := by
  have hs2 := sqrt_two_ne_zero; simp only [d4High_zero, d4High_two]; field_simp [hs2]; ring

/-- Odd-tap sum of the D4 wavelet filter: `g₁ + g₃ = -1 / √2`. -/
theorem d4High_odd_sum : d4High 1 + d4High 3 = -(1 / Real.sqrt 2) := by
  have hs2 := sqrt_two_ne_zero; simp only [d4High_one, d4High_three]; field_simp [hs2]; ring

/-- Zeroth vanishing moment of the Daubechies D4 wavelet filter: `∑ m, g m = 0`. -/
theorem d4High_vanishing_zero : ∑ m : Fin 4, d4High m = 0 := by
  rw [Fin.sum_univ_four]; simp only [d4High_zero, d4High_one, d4High_two, d4High_three]; ring

/-- First vanishing moment of the Daubechies D4 wavelet filter: `∑ m, m * g m = 0`. -/
theorem d4High_vanishing_one : ∑ m : Fin 4, (m.1 : ℝ) * d4High m = 0 := by
  rw [Fin.sum_univ_four]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, d4High_zero, d4High_one, d4High_two,
    d4High_three]
  norm_num; ring

end Filters

/-! ### 2. Single-Step Periodic D4 Filter Bank -/

section Step1D

private lemma d4_local_energy (a b u v : ℝ) :
    (d4Low 0 * a + d4Low 1 * b + d4Low 2 * u + d4Low 3 * v) ^ 2 +
        (d4High 0 * a + d4High 1 * b + d4High 2 * u + d4High 3 * v) ^ 2 =
      (a ^ 2 + b ^ 2) +
        (3 / 4 * (u ^ 2 - a ^ 2) + 1 / 4 * (v ^ 2 - b ^ 2) +
          Real.sqrt 3 / 2 * (a * b - u * v)) := by
  have hs2 := sqrt_two_ne_zero; have hsq2 := sq_sqrt_two; have hsq3 := sq_sqrt_three
  simp only [d4Low_zero, d4Low_one, d4Low_two, d4Low_three,
    d4High_zero, d4High_one, d4High_two, d4High_three]
  field_simp [hs2]; ring_nf; simp only [hsq2, hsq3]; ring

private lemma d4_left_even_id (a b u v w z : ℝ) :
    d4Low 0 * (d4Low 0 * u + d4Low 1 * v + d4Low 2 * w + d4Low 3 * z) +
      d4High 0 * (d4High 0 * u + d4High 1 * v + d4High 2 * w + d4High 3 * z) +
      d4Low 2 * (d4Low 0 * a + d4Low 1 * b + d4Low 2 * u + d4Low 3 * v) +
      d4High 2 * (d4High 0 * a + d4High 1 * b + d4High 2 * u + d4High 3 * v) = u := by
  have hs2 := sqrt_two_ne_zero; have hsq2 := sq_sqrt_two; have hsq3 := sq_sqrt_three
  simp only [d4Low_zero, d4Low_one, d4Low_two, d4Low_three,
    d4High_zero, d4High_one, d4High_two, d4High_three]
  field_simp [hs2]; ring_nf; simp only [hsq2, hsq3]; ring

private lemma d4_left_odd_id (a b u v w z : ℝ) :
    d4Low 1 * (d4Low 0 * u + d4Low 1 * v + d4Low 2 * w + d4Low 3 * z) +
      d4High 1 * (d4High 0 * u + d4High 1 * v + d4High 2 * w + d4High 3 * z) +
      d4Low 3 * (d4Low 0 * a + d4Low 1 * b + d4Low 2 * u + d4Low 3 * v) +
      d4High 3 * (d4High 0 * a + d4High 1 * b + d4High 2 * u + d4High 3 * v) = v := by
  have hs2 := sqrt_two_ne_zero; have hsq2 := sq_sqrt_two; have hsq3 := sq_sqrt_three
  simp only [d4Low_zero, d4Low_one, d4Low_two, d4Low_three,
    d4High_zero, d4High_one, d4High_two, d4High_three]
  field_simp [hs2]; ring_nf; simp only [hsq2, hsq3]; ring

private lemma d4_right_inl_id (yp cp y0 c0 yn cn : ℝ) :
    d4Low 0 * (d4Low 0 * y0 + d4High 0 * c0 + d4Low 2 * yp + d4High 2 * cp) +
      d4Low 1 * (d4Low 1 * y0 + d4High 1 * c0 + d4Low 3 * yp + d4High 3 * cp) +
      d4Low 2 * (d4Low 0 * yn + d4High 0 * cn + d4Low 2 * y0 + d4High 2 * c0) +
      d4Low 3 * (d4Low 1 * yn + d4High 1 * cn + d4Low 3 * y0 + d4High 3 * c0) = y0 := by
  have hs2 := sqrt_two_ne_zero; have hsq2 := sq_sqrt_two; have hsq3 := sq_sqrt_three
  simp only [d4Low_zero, d4Low_one, d4Low_two, d4Low_three,
    d4High_zero, d4High_one, d4High_two, d4High_three]
  field_simp [hs2]; ring_nf; simp only [hsq2, hsq3]; ring

private lemma d4_right_inr_id (yp cp y0 c0 yn cn : ℝ) :
    d4High 0 * (d4Low 0 * y0 + d4High 0 * c0 + d4Low 2 * yp + d4High 2 * cp) +
      d4High 1 * (d4Low 1 * y0 + d4High 1 * c0 + d4Low 3 * yp + d4High 3 * cp) +
      d4High 2 * (d4Low 0 * yn + d4High 0 * cn + d4Low 2 * y0 + d4High 2 * c0) +
      d4High 3 * (d4Low 1 * yn + d4High 1 * cn + d4Low 3 * y0 + d4High 3 * c0) = c0 := by
  have hs2 := sqrt_two_ne_zero; have hsq2 := sq_sqrt_two; have hsq3 := sq_sqrt_three
  simp only [d4Low_zero, d4Low_one, d4Low_two, d4Low_three,
    d4High_zero, d4High_one, d4High_two, d4High_three]
  field_simp [hs2]; ring_nf; simp only [hsq2, hsq3]; ring

private lemma d4_sum_expand {n : ℕ} (w : Fin 4 → ℝ) (f : Fin (2 * n) → ℝ) (j : Fin n) :
    (∑ m : Fin 4,
      w m * f ⟨(2 * j.1 + m.1) % (2 * n), Nat.mod_lt _ (by have := Fin.pos j; omega)⟩) =
      w 0 * f ⟨2 * j.1, by omega⟩ + w 1 * f ⟨2 * j.1 + 1, by omega⟩ +
        w 2 * f ⟨2 * (d4Next j).1, by omega⟩ + w 3 * f ⟨2 * (d4Next j).1 + 1, by omega⟩ := by
  rw [Fin.sum_univ_four]
  have h0 : ((0 : Fin 4) : ℕ) = 0 := rfl; have h1 : ((1 : Fin 4) : ℕ) = 1 := rfl
  have h2 : ((2 : Fin 4) : ℕ) = 2 := rfl; have h3 : ((3 : Fin 4) : ℕ) = 3 := rfl
  simp_rw [h0, h1, h2, h3]
  rw [d4Wrap_zero j, d4Wrap_one j, d4Wrap_two j, d4Wrap_three j]

private noncomputable def d4StepInvFun (n : ℕ) (y : EuclideanSpace ℝ (Fin n ⊕ Fin n))
    (i : Fin (2 * n)) : ℝ :=
  let q : Fin n := ⟨i.1 / 2, by omega⟩
  let p : Fin n := ⟨(q.1 + n - 1) % n, Nat.mod_lt _ (Fin.pos q)⟩
  if i.1 % 2 = 0 then
    d4Low 0 * y (Sum.inl q) + d4High 0 * y (Sum.inr q) +
      d4Low 2 * y (Sum.inl p) + d4High 2 * y (Sum.inr p)
  else
    d4Low 1 * y (Sum.inl q) + d4High 1 * y (Sum.inr q) +
      d4Low 3 * y (Sum.inl p) + d4High 3 * y (Sum.inr p)

private lemma d4StepInvFun_even {n : ℕ} (y : EuclideanSpace ℝ (Fin n ⊕ Fin n)) (j : Fin n) :
    d4StepInvFun n y ⟨2 * j.1, by omega⟩ =
      d4Low 0 * y (Sum.inl j) + d4High 0 * y (Sum.inr j) +
        d4Low 2 * y (Sum.inl (d4Prev j)) + d4High 2 * y (Sum.inr (d4Prev j)) := by
  have h0 : (2 * j.1) % 2 = 0 := by omega
  have hd : (2 * j.1) / 2 = j.1 := by omega
  dsimp [d4StepInvFun, d4Prev]; simp only [h0, ↓reduceIte, hd]

private lemma d4StepInvFun_odd {n : ℕ} (y : EuclideanSpace ℝ (Fin n ⊕ Fin n)) (j : Fin n) :
    d4StepInvFun n y ⟨2 * j.1 + 1, by omega⟩ =
      d4Low 1 * y (Sum.inl j) + d4High 1 * y (Sum.inr j) +
        d4Low 3 * y (Sum.inl (d4Prev j)) + d4High 3 * y (Sum.inr (d4Prev j)) := by
  have h1 : (2 * j.1 + 1) % 2 ≠ 0 := by omega
  have hd : (2 * j.1 + 1) / 2 = j.1 := by omega
  dsimp [d4StepInvFun, d4Prev]; simp only [h1, ↓reduceIte, hd]

private lemma d4_norm_map_aux (n : ℕ) (x : EuclideanSpace ℝ (Fin (2 * n))) :
    ∑ j : Fin n,
      ((∑ m : Fin 4, d4Low m * x.ofLp ⟨(2 * j.1 + m.1) % (2 * n),
          Nat.mod_lt _ (by have := Fin.pos j; omega)⟩) ^ 2 +
       (∑ m : Fin 4, d4High m * x.ofLp ⟨(2 * j.1 + m.1) % (2 * n),
          Nat.mod_lt _ (by have := Fin.pos j; omega)⟩) ^ 2) =
    ∑ j : Fin n, (x.ofLp ⟨2 * j.1, by omega⟩ ^ 2 + x.ofLp ⟨2 * j.1 + 1, by omega⟩ ^ 2) := by
  have hloc (j : Fin n) :
      (∑ m : Fin 4, d4Low m * x.ofLp ⟨(2 * j.1 + m.1) % (2 * n),
          Nat.mod_lt _ (by have := Fin.pos j; omega)⟩) ^ 2 +
        (∑ m : Fin 4, d4High m * x.ofLp ⟨(2 * j.1 + m.1) % (2 * n),
          Nat.mod_lt _ (by have := Fin.pos j; omega)⟩) ^ 2 =
        (x.ofLp ⟨2 * j.1, by omega⟩ ^ 2 + x.ofLp ⟨2 * j.1 + 1, by omega⟩ ^ 2) +
          (3 / 4 * (x.ofLp ⟨2 * (d4Next j).1, by omega⟩ ^ 2 - x.ofLp ⟨2 * j.1, by omega⟩ ^ 2) +
           1 / 4 * (x.ofLp ⟨2 * (d4Next j).1 + 1, by omega⟩ ^ 2 -
             x.ofLp ⟨2 * j.1 + 1, by omega⟩ ^ 2) +
           Real.sqrt 3 / 2 * (x.ofLp ⟨2 * j.1, by omega⟩ * x.ofLp ⟨2 * j.1 + 1, by omega⟩ -
             x.ofLp ⟨2 * (d4Next j).1, by omega⟩ *
               x.ofLp ⟨2 * (d4Next j).1 + 1, by omega⟩)) := by
    rw [d4_sum_expand d4Low x.ofLp, d4_sum_expand d4High x.ofLp]; exact d4_local_energy _ _ _ _
  rw [Finset.sum_congr rfl fun j _ ↦ hloc j, Finset.sum_add_distrib]
  have hz1 : ∑ j : Fin n, x.ofLp ⟨2 * (d4Next j).1, by omega⟩ ^ 2 =
      ∑ j : Fin n, x.ofLp ⟨2 * j.1, by omega⟩ ^ 2 :=
    Fintype.sum_equiv (d4NextEquiv n) _ _ fun _ ↦ rfl
  have hz2 : ∑ j : Fin n, x.ofLp ⟨2 * (d4Next j).1 + 1, by omega⟩ ^ 2 =
      ∑ j : Fin n, x.ofLp ⟨2 * j.1 + 1, by omega⟩ ^ 2 :=
    Fintype.sum_equiv (d4NextEquiv n) _ _ fun _ ↦ rfl
  have hz3 : ∑ j : Fin n,
        x.ofLp ⟨2 * (d4Next j).1, by omega⟩ * x.ofLp ⟨2 * (d4Next j).1 + 1, by omega⟩ =
      ∑ j : Fin n, x.ofLp ⟨2 * j.1, by omega⟩ * x.ofLp ⟨2 * j.1 + 1, by omega⟩ :=
    Fintype.sum_equiv (d4NextEquiv n) _ _ fun _ ↦ rfl
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib,
    hz1, hz2, hz3, sub_self, mul_zero, add_zero]

/-- The single-step 1D periodic orthogonal Daubechies D4 filter bank `ℝ^{2n} ≃ₗᵢ ℝ^n ⊕ ℝ^n`. -/
noncomputable def d4StepEquiv (n : ℕ) :
    EuclideanSpace ℝ (Fin (2 * n)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n ⊕ Fin n) where
  toFun x := WithLp.toLp 2 <| Sum.elim
    (fun j ↦ ∑ m : Fin 4, d4Low m *
      x ⟨(2 * j.1 + m.1) % (2 * n), Nat.mod_lt _ (by have := Fin.pos j; omega)⟩)
    (fun j ↦ ∑ m : Fin 4, d4High m *
      x ⟨(2 * j.1 + m.1) % (2 * n), Nat.mod_lt _ (by have := Fin.pos j; omega)⟩)
  invFun y := WithLp.toLp 2 (d4StepInvFun n y)
  map_add' x₁ x₂ := by
    ext s; cases s <;> simp [PiLp.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' r x := by
    ext s; cases s with
    | inl j =>
      simp only [Sum.elim_inl, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    | inr j =>
      simp only [Sum.elim_inr, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
  left_inv x := by
    ext i; let q : Fin n := ⟨i.1 / 2, by omega⟩
    have hq0 : (⟨2 * (d4Next (d4Prev q)).1, by omega⟩ : Fin (2 * n)) = ⟨2 * q.1, by omega⟩ := by
      simp [d4Next_d4Prev]
    have hq1 : (⟨2 * (d4Next (d4Prev q)).1 + 1, by omega⟩ : Fin (2 * n)) =
        ⟨2 * q.1 + 1, by omega⟩ := by simp [d4Next_d4Prev]
    have hl := d4_sum_expand d4Low x.ofLp q; have hr := d4_sum_expand d4High x.ofLp q
    have hlp := d4_sum_expand d4Low x.ofLp (d4Prev q)
    have hrp := d4_sum_expand d4High x.ofLp (d4Prev q)
    change d4StepInvFun n (WithLp.toLp 2 _) i = x i
    by_cases hmod : i.1 % 2 = 0
    · have hi : (⟨2 * q.1, by omega⟩ : Fin (2 * n)) = i := Fin.ext (by dsimp [q]; omega)
      rw [← hi, d4StepInvFun_even]; dsimp only [Sum.elim_inl, Sum.elim_inr]
      rw [hl, hr, hlp, hrp, hq0, hq1, hi]; exact d4_left_even_id _ _ (x i) _ _ _
    · have hi : (⟨2 * q.1 + 1, by omega⟩ : Fin (2 * n)) = i := Fin.ext (by dsimp [q]; omega)
      rw [← hi, d4StepInvFun_odd]; dsimp only [Sum.elim_inl, Sum.elim_inr]
      rw [hl, hr, hlp, hrp, hq0, hq1, hi]; exact d4_left_odd_id _ _ _ (x i) _ _
  right_inv y := by
    ext s; cases s with
    | inl j =>
      dsimp only [Sum.elim_inl]
      rw [d4_sum_expand d4Low (d4StepInvFun n y) j, d4StepInvFun_even, d4StepInvFun_odd,
        d4StepInvFun_even, d4StepInvFun_odd, d4Prev_d4Next]
      exact d4_right_inl_id _ _ (y (Sum.inl j)) (y (Sum.inr j)) _ _
    | inr j =>
      dsimp only [Sum.elim_inr]
      rw [d4_sum_expand d4High (d4StepInvFun n y) j, d4StepInvFun_even, d4StepInvFun_odd,
        d4StepInvFun_even, d4StepInvFun_odd, d4Prev_d4Next]
      exact d4_right_inr_id _ _ (y (Sum.inl j)) (y (Sum.inr j)) _ _
  norm_map' x := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]; congr 1
    rw [Fintype.sum_sum_type, ← Finset.sum_add_distrib, sum_fin_two_mul]
    simp only [Real.norm_eq_abs, sq_abs]
    exact d4_norm_map_aux n x

/-- Low-pass scaling coordinate of `DaubechiesD4.d4StepEquiv`. -/
@[simp, grind =]
theorem d4StepEquiv_apply_inl (n : ℕ) (x : EuclideanSpace ℝ (Fin (2 * n))) (j : Fin n) :
    d4StepEquiv n x (Sum.inl j) =
      ∑ m : Fin 4, d4Low m *
        x ⟨(2 * j.1 + m.1) % (2 * n), Nat.mod_lt _ (by have := Fin.pos j; omega)⟩ := by rfl

/-- High-pass detail coordinate of `DaubechiesD4.d4StepEquiv`. -/
@[simp, grind =]
theorem d4StepEquiv_apply_inr (n : ℕ) (x : EuclideanSpace ℝ (Fin (2 * n))) (j : Fin n) :
    d4StepEquiv n x (Sum.inr j) =
      ∑ m : Fin 4, d4High m *
        x ⟨(2 * j.1 + m.1) % (2 * n), Nat.mod_lt _ (by have := Fin.pos j; omega)⟩ := by rfl

/-- Even-index coordinate of `(DaubechiesD4.d4StepEquiv n).symm`. -/
@[simp, grind =]
theorem d4StepEquiv_symm_apply_even (n : ℕ) (y : EuclideanSpace ℝ (Fin n ⊕ Fin n)) (j : Fin n) :
    (d4StepEquiv n).symm y ⟨2 * j.1, by omega⟩ =
      d4Low 0 * y (Sum.inl j) + d4High 0 * y (Sum.inr j) +
        d4Low 2 * y (Sum.inl ⟨(j.1 + n - 1) % n, Nat.mod_lt _ (Fin.pos j)⟩) +
        d4High 2 * y (Sum.inr ⟨(j.1 + n - 1) % n, Nat.mod_lt _ (Fin.pos j)⟩) :=
  d4StepInvFun_even y j

/-- Odd-index coordinate of `(DaubechiesD4.d4StepEquiv n).symm`. -/
@[simp, grind =]
theorem d4StepEquiv_symm_apply_odd (n : ℕ) (y : EuclideanSpace ℝ (Fin n ⊕ Fin n)) (j : Fin n) :
    (d4StepEquiv n).symm y ⟨2 * j.1 + 1, by omega⟩ =
      d4Low 1 * y (Sum.inl j) + d4High 1 * y (Sum.inr j) +
        d4Low 3 * y (Sum.inl ⟨(j.1 + n - 1) % n, Nat.mod_lt _ (Fin.pos j)⟩) +
        d4High 3 * y (Sum.inr ⟨(j.1 + n - 1) % n, Nat.mod_lt _ (Fin.pos j)⟩) :=
  d4StepInvFun_odd y j

/-- General coordinate formula for `(DaubechiesD4.d4StepEquiv n).symm`. -/
theorem d4StepEquiv_symm_apply (n : ℕ) (y : EuclideanSpace ℝ (Fin n ⊕ Fin n)) (i : Fin (2 * n)) :
    (d4StepEquiv n).symm y i =
      let q : Fin n := ⟨i.1 / 2, by omega⟩
      let p : Fin n := ⟨(q.1 + n - 1) % n, Nat.mod_lt _ (Fin.pos q)⟩
      if i.1 % 2 = 0 then
        d4Low 0 * y (Sum.inl q) + d4High 0 * y (Sum.inr q) +
          d4Low 2 * y (Sum.inl p) + d4High 2 * y (Sum.inr p)
      else
        d4Low 1 * y (Sum.inl q) + d4High 1 * y (Sum.inr q) +
          d4Low 3 * y (Sum.inl p) + d4High 3 * y (Sum.inr p) := by rfl

/-- When `n = 1`, periodic wrap collapses D4 to Haar:
`d4StepEquiv 1 = DiscreteHaar.haarStepEquiv 1`. -/
theorem d4StepEquiv_one_eq_haarStepEquiv : d4StepEquiv 1 = DiscreteHaar.haarStepEquiv 1 := by
  ext x s
  have he0 : (⟨2 * (d4Next (0 : Fin 1)).1, by omega⟩ : Fin (2 * 1)) = ⟨0, by omega⟩ := rfl
  have he1 : (⟨2 * (d4Next (0 : Fin 1)).1 + 1, by omega⟩ : Fin (2 * 1)) = ⟨1, by omega⟩ := rfl
  rcases s with j | j
  · obtain rfl : j = 0 := Subsingleton.elim _ _
    rw [d4StepEquiv_apply_inl, d4_sum_expand d4Low x.ofLp, he0, he1,
      DiscreteHaar.haarStepEquiv_apply_inl]
    simp only [Fin.val_zero, Nat.mul_zero, Nat.zero_add]
    have h : (d4Low 0 + d4Low 2) * x ⟨0, by omega⟩ + (d4Low 1 + d4Low 3) * x ⟨1, by omega⟩ =
        (x ⟨0, by omega⟩ + x ⟨1, by omega⟩) / Real.sqrt 2 := by
      rw [d4Low_even_sum, d4Low_odd_sum]; ring
    linarith
  · obtain rfl : j = 0 := Subsingleton.elim _ _
    rw [d4StepEquiv_apply_inr, d4_sum_expand d4High x.ofLp, he0, he1,
      DiscreteHaar.haarStepEquiv_apply_inr]
    simp only [Fin.val_zero, Nat.mul_zero, Nat.zero_add]
    have h : (d4High 0 + d4High 2) * x ⟨0, by omega⟩ + (d4High 1 + d4High 3) * x ⟨1, by omega⟩ =
        (x ⟨0, by omega⟩ - x ⟨1, by omega⟩) / Real.sqrt 2 := by
      rw [d4High_even_sum, d4High_odd_sum]; ring
    linarith

/-- Sum of the single-step D4 scaling subband equals `(∑ i, x i) / √2`. -/
theorem sum_d4StepEquiv_inl (n : ℕ) (x : EuclideanSpace ℝ (Fin (2 * n))) :
    ∑ j : Fin n, d4StepEquiv n x (Sum.inl j) = (∑ i : Fin (2 * n), x i) / Real.sqrt 2 := by
  simp_rw [d4StepEquiv_apply_inl, d4_sum_expand d4Low x.ofLp, Finset.sum_add_distrib]
  have hn0 : ∑ j : Fin n, d4Low 2 * x ⟨2 * (d4Next j).1, by omega⟩ =
      ∑ j : Fin n, d4Low 2 * x ⟨2 * j.1, by omega⟩ :=
    Fintype.sum_equiv (d4NextEquiv n) _ _ fun _ ↦ rfl
  have hn1 : ∑ j : Fin n, d4Low 3 * x ⟨2 * (d4Next j).1 + 1, by omega⟩ =
      ∑ j : Fin n, d4Low 3 * x ⟨2 * j.1 + 1, by omega⟩ :=
    Fintype.sum_equiv (d4NextEquiv n) _ _ fun _ ↦ rfl
  rw [hn0, hn1, sum_fin_two_mul, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    ← Finset.mul_sum, ← Finset.mul_sum]
  calc
    d4Low 0 * ∑ j : Fin n, x ⟨2 * j.1, by omega⟩ +
        d4Low 1 * ∑ j : Fin n, x ⟨2 * j.1 + 1, by omega⟩ +
        d4Low 2 * ∑ j : Fin n, x ⟨2 * j.1, by omega⟩ +
        d4Low 3 * ∑ j : Fin n, x ⟨2 * j.1 + 1, by omega⟩
        = (d4Low 0 + d4Low 2) * ∑ j : Fin n, x ⟨2 * j.1, by omega⟩ +
            (d4Low 1 + d4Low 3) * ∑ j : Fin n, x ⟨2 * j.1 + 1, by omega⟩ := by ring
    _ = (∑ j : Fin n, x ⟨2 * j.1, by omega⟩ +
          ∑ j : Fin n, x ⟨2 * j.1 + 1, by omega⟩) / Real.sqrt 2 := by
          rw [d4Low_even_sum, d4Low_odd_sum]; ring

/-- Orthogonal matrix representation of the single-step 1D periodic D4 filter bank. -/
noncomputable def d4StepMatrix (n : ℕ) : Matrix (Fin n ⊕ Fin n) (Fin (2 * n)) ℝ :=
  orthoMat (d4StepEquiv n)

/-- Definitional expansion of `DaubechiesD4.d4StepMatrix`. -/
theorem d4StepMatrix_def (n : ℕ) :
    d4StepMatrix n = Matrix.of fun s j ↦ d4StepEquiv n (EuclideanSpace.single j 1) s := by rfl

/-- Action of `DaubechiesD4.d4StepMatrix` agrees with `DaubechiesD4.d4StepEquiv`. -/
theorem d4StepMatrix_mulVec (n : ℕ) (x : EuclideanSpace ℝ (Fin (2 * n))) :
    d4StepMatrix n *ᵥ x.ofLp = (d4StepEquiv n x).ofLp :=
  orthoMat_mulVec (d4StepEquiv n) x

/-- Row orthonormality of `DaubechiesD4.d4StepMatrix`: `M * Mᵀ = 1`. -/
@[simp, grind =]
theorem d4StepMatrix_mul_transpose (n : ℕ) : d4StepMatrix n * (d4StepMatrix n)ᵀ = 1 :=
  orthoMat_mul_transpose (d4StepEquiv n)

/-- Column orthonormality of `DaubechiesD4.d4StepMatrix`: `Mᵀ * M = 1`. -/
@[simp, grind =]
theorem d4StepMatrix_transpose_mul (n : ℕ) : (d4StepMatrix n)ᵀ * d4StepMatrix n = 1 :=
  orthoMat_transpose_mul (d4StepEquiv n)

/-- The single-step 1D periodic D4 transform preserves Lebesgue volume measure. -/
theorem measurePreserving_d4StepEquiv (n : ℕ) :
    MeasureTheory.MeasurePreserving (d4StepEquiv n)
      MeasureTheory.volume MeasureTheory.volume :=
  (d4StepEquiv n).measurePreserving

end Step1D

/-! ### 3. Iterated 1D Periodic Daubechies D4 Transform -/

section Transform1D

/-- The iterated `L`-level 1D periodic discrete orthogonal Daubechies D4 wavelet transform as a
linear isometry equivalence `ℝ^{2^L} ≃ₗᵢ ℝ^{DiscreteHaar.HaarIndex1D L}`. -/
noncomputable def d4Transform1D :
    (L : ℕ) →
      EuclideanSpace ℝ (Fin (2 ^ L)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (DiscreteHaar.HaarIndex1D L)
  | 0 => DiscreteHaar.reindexEquiv DiscreteHaar.haarIndex1DZeroEquiv
  | L + 1 =>
      (DiscreteHaar.reindexEquiv (finCongr (pow_succ' 2 L))).trans <|
        (d4StepEquiv (2 ^ L)).trans <|
          (DiscreteHaar.sumCongrEquiv (d4Transform1D L)
              (LinearIsometryEquiv.refl ℝ _)).trans <|
            DiscreteHaar.reindexEquiv (DiscreteHaar.haarIndex1DSuccEquiv L)

/-- Base case `L = 0`: `d4Transform1D 0 x none = x 0`. -/
theorem d4Transform1D_zero_apply_none (x : EuclideanSpace ℝ (Fin (2 ^ 0))) :
    d4Transform1D 0 x none = x 0 := by rfl

/-- Scaling-subband vector extracted by the first single-step D4 filter at level `L + 1`. -/
noncomputable def d4CoarseStep (L : ℕ) (x : EuclideanSpace ℝ (Fin (2 ^ (L + 1)))) :
    EuclideanSpace ℝ (Fin (2 ^ L)) :=
  WithLp.toLp 2 fun j ↦
    ∑ m : Fin 4, d4Low m * x ⟨(2 * j.1 + m.1) % (2 ^ (L + 1)),
      Nat.mod_lt _ (pow_pos (by norm_num) (L + 1))⟩

/-- Coordinate formula for `DaubechiesD4.d4CoarseStep`. -/
@[simp, grind =]
theorem d4CoarseStep_apply (L : ℕ) (x : EuclideanSpace ℝ (Fin (2 ^ (L + 1))))
    (j : Fin (2 ^ L)) :
    d4CoarseStep L x j =
      ∑ m : Fin 4, d4Low m * x ⟨(2 * j.1 + m.1) % (2 ^ (L + 1)),
        Nat.mod_lt _ (pow_pos (by norm_num) (L + 1))⟩ := by rfl

private lemma fin_cast_mod_pow_succ {L a : ℕ} (h1 : a % (2 * 2 ^ L) < 2 * 2 ^ L)
    (h2 : a % (2 ^ (L + 1)) < 2 ^ (L + 1)) :
    (finCongr (pow_succ' 2 L)).symm ⟨a % (2 * 2 ^ L), h1⟩ = ⟨a % (2 ^ (L + 1)), h2⟩ :=
  Fin.ext (by dsimp [finCongr]; rw [pow_succ'])

/-- Finest-level detail coefficient of `d4Transform1D (L + 1)`. -/
@[simp, grind =]
theorem d4Transform1D_succ_apply_last (L : ℕ) (x : EuclideanSpace ℝ (Fin (2 ^ (L + 1))))
    (k : Fin (2 ^ L)) :
    d4Transform1D (L + 1) x (some ⟨Fin.last L, k⟩) =
      ∑ m : Fin 4, d4High m * x ⟨(2 * k.1 + m.1) % (2 ^ (L + 1)),
        Nat.mod_lt _ (pow_pos (by norm_num) (L + 1))⟩ := by
  have hsymm : (DiscreteHaar.haarIndex1DSuccEquiv L).symm (some ⟨Fin.last L, k⟩) = Sum.inr k := by
    rw [Equiv.symm_apply_eq]; rfl
  simp only [d4Transform1D, LinearIsometryEquiv.trans_apply, DiscreteHaar.reindexEquiv_apply,
    hsymm, DiscreteHaar.sumCongrEquiv_apply_inr, LinearIsometryEquiv.coe_refl, id_eq,
    d4StepEquiv_apply_inr]
  exact Finset.sum_congr rfl fun m _ ↦ congrArg (fun idx ↦ d4High m * x idx)
    (fin_cast_mod_pow_succ _ _)

/-- Recursive scaling-coefficient identity for `d4Transform1D (L + 1)` at `none`. -/
theorem d4Transform1D_succ_apply_none (L : ℕ) (x : EuclideanSpace ℝ (Fin (2 ^ (L + 1)))) :
    d4Transform1D (L + 1) x none = d4Transform1D L (d4CoarseStep L x) none := by
  have hsymm : (DiscreteHaar.haarIndex1DSuccEquiv L).symm none = Sum.inl none := rfl
  simp only [d4Transform1D, LinearIsometryEquiv.trans_apply, DiscreteHaar.reindexEquiv_apply,
    hsymm, DiscreteHaar.sumCongrEquiv_apply_inl]
  refine congrArg (fun v ↦ d4Transform1D L v none) ?_
  ext j; simp only [d4StepEquiv_apply_inl, DiscreteHaar.reindexEquiv_apply, d4CoarseStep_apply]
  exact Finset.sum_congr rfl fun m _ ↦ congrArg (fun idx ↦ d4Low m * x idx)
    (fin_cast_mod_pow_succ _ _)

/-- Recursive coarser-detail identity for `d4Transform1D (L + 1)` at `l.castSucc`. -/
theorem d4Transform1D_succ_apply_castSucc (L : ℕ) (x : EuclideanSpace ℝ (Fin (2 ^ (L + 1))))
    (l : Fin L) (k : Fin (2 ^ l.1)) :
    d4Transform1D (L + 1) x (some ⟨l.castSucc, k⟩) =
      d4Transform1D L (d4CoarseStep L x) (some ⟨l, k⟩) := by
  have hsymm : (DiscreteHaar.haarIndex1DSuccEquiv L).symm (some ⟨l.castSucc, k⟩) =
      Sum.inl (some ⟨l, k⟩) := by
    rw [Equiv.symm_apply_eq]; rfl
  simp only [d4Transform1D, LinearIsometryEquiv.trans_apply, DiscreteHaar.reindexEquiv_apply,
    hsymm, DiscreteHaar.sumCongrEquiv_apply_inl]
  refine congrArg (fun v ↦ d4Transform1D L v (some ⟨l, k⟩)) ?_
  ext j; simp only [d4StepEquiv_apply_inl, DiscreteHaar.reindexEquiv_apply, d4CoarseStep_apply]
  exact Finset.sum_congr rfl fun m _ ↦ congrArg (fun idx ↦ d4Low m * x idx)
    (fin_cast_mod_pow_succ _ _)

/-- Closed-form global scaling coefficient of the `L`-level 1D periodic D4 transform:
`d4Transform1D L x none = (∑ i, x i) / √(2 ^ L)`. -/
theorem d4Transform1D_apply_none_eq_sum (L : ℕ) (x : EuclideanSpace ℝ (Fin (2 ^ L))) :
    d4Transform1D L x none = (∑ i : Fin (2 ^ L), x i) / Real.sqrt ((2 ^ L : ℕ) : ℝ) := by
  induction L with
  | zero => rw [d4Transform1D_zero_apply_none]; simp
  | succ L ih =>
    rw [d4Transform1D_succ_apply_none, ih]
    have hcoarse : d4CoarseStep L x =
        WithLp.toLp 2 (fun j : Fin (2 ^ L) ↦
          d4StepEquiv (2 ^ L) (DiscreteHaar.reindexEquiv (finCongr (pow_succ' 2 L)) x)
            (Sum.inl j)) := by
      ext j; simp only [d4CoarseStep_apply, d4StepEquiv_apply_inl, DiscreteHaar.reindexEquiv_apply]
      exact Finset.sum_congr rfl fun m _ ↦ congrArg (fun idx ↦ d4Low m * x idx)
        (fin_cast_mod_pow_succ _ _).symm
    have hsum : ∑ j : Fin (2 ^ L), d4CoarseStep L x j =
        (∑ i : Fin (2 ^ (L + 1)), x i) / Real.sqrt 2 := by
      rw [hcoarse]
      change ∑ j : Fin (2 ^ L),
          d4StepEquiv (2 ^ L) (DiscreteHaar.reindexEquiv (finCongr (pow_succ' 2 L)) x)
            (Sum.inl j) = _
      rw [sum_d4StepEquiv_inl]
      congr 1
      exact Fintype.sum_equiv (finCongr (pow_succ' 2 L)).symm _ _ fun i ↦ by
        simp [DiscreteHaar.reindexEquiv_apply]
    rw [hsum, div_div, ← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), mul_comm 2]
    congr 2; push_cast; ring

/-- Explicit scaling coefficient for `L = 1` (`d = 2`): `(x 0 + x 1) / √2`. -/
theorem d4Transform1D_one_apply_none (x : EuclideanSpace ℝ (Fin (2 ^ 1))) :
    d4Transform1D 1 x none = (x 0 + x 1) / Real.sqrt 2 := by
  rw [d4Transform1D_apply_none_eq_sum]; simp [Fin.sum_univ_two]

/-- Explicit detail coefficient for `L = 1` (`d = 2`): `(x 0 - x 1) / √2`. -/
theorem d4Transform1D_one_apply_detail (x : EuclideanSpace ℝ (Fin (2 ^ 1))) :
    d4Transform1D 1 x (some ⟨0, 0⟩) = (x 0 - x 1) / Real.sqrt 2 := by
  have hidx : (some ⟨Fin.last 0, (0 : Fin (2 ^ 0))⟩ : DiscreteHaar.HaarIndex1D 1) =
      some ⟨0, 0⟩ := rfl
  rw [← hidx, d4Transform1D_succ_apply_last, Fin.sum_univ_four]
  have h0 : ((0 : Fin 4) : ℕ) = 0 := rfl; have h1 : ((1 : Fin 4) : ℕ) = 1 := rfl
  have h2 : ((2 : Fin 4) : ℕ) = 2 := rfl; have h3 : ((3 : Fin 4) : ℕ) = 3 := rfl
  simp_rw [h0, h1, h2, h3]
  have hc0 : (⟨(2 * (0 : Fin (2 ^ 0)).1 + 0) % 2 ^ 1, by omega⟩ : Fin (2 ^ 1)) = 0 := rfl
  have hc1 : (⟨(2 * (0 : Fin (2 ^ 0)).1 + 1) % 2 ^ 1, by omega⟩ : Fin (2 ^ 1)) = 1 := rfl
  have hc2 : (⟨(2 * (0 : Fin (2 ^ 0)).1 + 2) % 2 ^ 1, by omega⟩ : Fin (2 ^ 1)) = 0 := rfl
  have hc3 : (⟨(2 * (0 : Fin (2 ^ 0)).1 + 3) % 2 ^ 1, by omega⟩ : Fin (2 ^ 1)) = 1 := rfl
  rw [hc0, hc1, hc2, hc3]
  have hsum : (d4High 0 + d4High 2) * x 0 + (d4High 1 + d4High 3) * x 1 =
      (x 0 - x 1) / Real.sqrt 2 := by rw [d4High_even_sum, d4High_odd_sum]; ring
  linarith

/-- At `L = 1` (`d = 2`), periodic D4 agrees with Haar:
`d4Transform1D 1 = DiscreteHaar.haarTransform1D 1`. -/
theorem d4Transform1D_one_eq_haarTransform1D :
    d4Transform1D 1 = DiscreteHaar.haarTransform1D 1 := by
  ext x idx; cases idx with
  | none => rw [d4Transform1D_one_apply_none, DiscreteHaar.haarTransform1D_one_apply_none]
  | some p =>
    rcases p with ⟨l, k⟩
    obtain rfl : l = 0 := Subsingleton.elim _ _
    obtain rfl : k = 0 := Fin.ext (by simp)
    exact (d4Transform1D_one_apply_detail x).trans
      (DiscreteHaar.haarTransform1D_one_apply_detail x).symm

/-- Parseval identity for the `L`-level 1D periodic D4 transform:
`∑ idx, (d4Transform1D L x idx) ^ 2 = ∑ i, (x i) ^ 2`. -/
theorem d4Transform1D_norm_sq (L : ℕ) (x : EuclideanSpace ℝ (Fin (2 ^ L))) :
    ∑ idx : DiscreteHaar.HaarIndex1D L, (d4Transform1D L x idx) ^ 2 =
      ∑ i : Fin (2 ^ L), (x i) ^ 2 := by
  have h := congrArg (fun r : ℝ ↦ r ^ 2) ((d4Transform1D L).norm_map x)
  simpa only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs] using h

/-- Inner-product preservation for `DaubechiesD4.d4Transform1D`. -/
theorem d4Transform1D_inner (L : ℕ) (x y : EuclideanSpace ℝ (Fin (2 ^ L))) :
    inner ℝ (d4Transform1D L x) (d4Transform1D L y) = inner ℝ x y :=
  (d4Transform1D L).inner_map_map x y

/-- Orthogonal matrix representation of the `L`-level 1D periodic D4 transform. -/
noncomputable def d4Matrix1D (L : ℕ) : Matrix (DiscreteHaar.HaarIndex1D L) (Fin (2 ^ L)) ℝ :=
  orthoMat (d4Transform1D L)

/-- Definitional expansion of `DaubechiesD4.d4Matrix1D`. -/
theorem d4Matrix1D_def (L : ℕ) :
    d4Matrix1D L = Matrix.of fun idx j ↦ d4Transform1D L (EuclideanSpace.single j 1) idx := by
  rfl

/-- Action of `DaubechiesD4.d4Matrix1D` agrees with `DaubechiesD4.d4Transform1D`. -/
theorem d4Matrix1D_mulVec (L : ℕ) (x : EuclideanSpace ℝ (Fin (2 ^ L))) :
    d4Matrix1D L *ᵥ x.ofLp = (d4Transform1D L x).ofLp :=
  orthoMat_mulVec (d4Transform1D L) x

/-- Row orthonormality of `DaubechiesD4.d4Matrix1D`: `W * Wᵀ = 1`. -/
@[simp, grind =]
theorem d4Matrix1D_mul_transpose (L : ℕ) : d4Matrix1D L * (d4Matrix1D L)ᵀ = 1 :=
  orthoMat_mul_transpose (d4Transform1D L)

/-- Column orthonormality of `DaubechiesD4.d4Matrix1D`: `Wᵀ * W = 1`. -/
@[simp, grind =]
theorem d4Matrix1D_transpose_mul (L : ℕ) : (d4Matrix1D L)ᵀ * d4Matrix1D L = 1 :=
  orthoMat_transpose_mul (d4Transform1D L)

/-- The `L`-level 1D periodic D4 transform preserves Lebesgue volume measure. -/
theorem measurePreserving_d4Transform1D (L : ℕ) :
    MeasureTheory.MeasurePreserving (d4Transform1D L)
      MeasureTheory.volume MeasureTheory.volume :=
  (d4Transform1D L).measurePreserving

end Transform1D

/-! ### 4. Separable 2D Periodic Daubechies D4 Transform -/

section Transform2D

/-- Horizontal single-step 2D periodic D4 filter applying `d4StepEquiv n` along the first
coordinate for every fixed second coordinate `j : β`. -/
noncomputable def d4StepHoriz (n : ℕ) (β : Type*) [Fintype β] :
    EuclideanSpace ℝ (Fin (2 * n) × β) ≃ₗᵢ[ℝ] EuclideanSpace ℝ ((Fin n ⊕ Fin n) × β) where
  toFun x := WithLp.toLp 2 fun p ↦ d4StepEquiv n (WithLp.toLp 2 fun i ↦ x (i, p.2)) p.1
  invFun y := WithLp.toLp 2 fun p ↦ (d4StepEquiv n).symm (WithLp.toLp 2 fun s ↦ y (s, p.2)) p.1
  map_add' x₁ x₂ := by
    ext ⟨s, b⟩
    have ha : (WithLp.toLp 2 fun i ↦ x₁ (i, b) + x₂ (i, b)) =
        (WithLp.toLp 2 fun i ↦ x₁ (i, b)) + (WithLp.toLp 2 fun i ↦ x₂ (i, b)) := rfl
    change d4StepEquiv n (WithLp.toLp 2 fun i ↦ x₁ (i, b) + x₂ (i, b)) s = _
    rw [ha, map_add]; rfl
  map_smul' r x := by
    ext ⟨s, b⟩
    have hs : (WithLp.toLp 2 fun i ↦ r * x (i, b)) =
        r • (WithLp.toLp 2 fun i ↦ x (i, b)) := rfl
    change d4StepEquiv n (WithLp.toLp 2 fun i ↦ r * x (i, b)) s = _
    rw [hs, map_smul]; rfl
  left_inv x := by
    ext ⟨i, b⟩
    have heq : (WithLp.toLp 2 fun s ↦ d4StepEquiv n (WithLp.toLp 2 fun i' ↦ x (i', b)) s) =
        d4StepEquiv n (WithLp.toLp 2 fun i' ↦ x (i', b)) := by ext s; rfl
    change (d4StepEquiv n).symm
      (WithLp.toLp 2 fun s ↦ d4StepEquiv n (WithLp.toLp 2 fun i' ↦ x (i', b)) s) i = x (i, b)
    rw [heq, LinearIsometryEquiv.symm_apply_apply]
  right_inv y := by
    ext ⟨s, b⟩
    have heq : (WithLp.toLp 2 fun i ↦ (d4StepEquiv n).symm
        (WithLp.toLp 2 fun s' ↦ y (s', b)) i) =
        (d4StepEquiv n).symm (WithLp.toLp 2 fun s' ↦ y (s', b)) := by ext i; rfl
    change d4StepEquiv n (WithLp.toLp 2 fun i ↦ (d4StepEquiv n).symm
      (WithLp.toLp 2 fun s' ↦ y (s', b)) i) s = y (s, b)
    rw [heq, LinearIsometryEquiv.apply_symm_apply]
  norm_map' x := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]; congr 1
    rw [Fintype.sum_prod_type_right, Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    have h := congrArg (fun r : ℝ ↦ r ^ 2)
      ((d4StepEquiv n).norm_map (WithLp.toLp 2 fun i ↦ x (i, b)))
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq] at h; exact h

/-- Coordinate evaluation of `DaubechiesD4.d4StepHoriz`. -/
@[simp, grind =]
theorem d4StepHoriz_apply (n : ℕ) {β : Type*} [Fintype β]
    (x : EuclideanSpace ℝ (Fin (2 * n) × β)) (s : Fin n ⊕ Fin n) (b : β) :
    d4StepHoriz n β x (s, b) = d4StepEquiv n (WithLp.toLp 2 fun i ↦ x (i, b)) s := by rfl

/-- Vertical single-step 2D periodic D4 filter applying `d4StepEquiv n` along the second
coordinate for every fixed first coordinate `i : α`. -/
noncomputable def d4StepVert (α : Type*) [Fintype α] (n : ℕ) :
    EuclideanSpace ℝ (α × Fin (2 * n)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (α × (Fin n ⊕ Fin n)) :=
  (DiscreteHaar.reindexEquiv (Equiv.prodComm α (Fin (2 * n)))).trans <|
    (d4StepHoriz n α).trans <|
      DiscreteHaar.reindexEquiv (Equiv.prodComm (Fin n ⊕ Fin n) α)

/-- Coordinate evaluation of `DaubechiesD4.d4StepVert`. -/
@[simp, grind =]
theorem d4StepVert_apply {α : Type*} [Fintype α] (n : ℕ)
    (x : EuclideanSpace ℝ (α × Fin (2 * n))) (a : α) (s : Fin n ⊕ Fin n) :
    d4StepVert α n x (a, s) = d4StepEquiv n (WithLp.toLp 2 fun j ↦ x (a, j)) s := by rfl

/-- Single-step separable 2D periodic orthogonal D4 transform (horizontal filter followed by
vertical filter). -/
noncomputable def d4Step2DEquiv (n : ℕ) :
    EuclideanSpace ℝ (Fin (2 * n) × Fin (2 * n)) ≃ₗᵢ[ℝ]
      EuclideanSpace ℝ ((Fin n ⊕ Fin n) × (Fin n ⊕ Fin n)) :=
  (d4StepHoriz n (Fin (2 * n))).trans (d4StepVert (Fin n ⊕ Fin n) n)

private lemma d4_separable_hv (n : ℕ) (f₁ f₂ : Fin 4 → ℝ) (i j : Fin n)
    (g : Fin (2 * n) × Fin (2 * n) → ℝ) :
    (∑ m₂ : Fin 4, f₂ m₂ *
        ∑ m₁ : Fin 4, f₁ m₁ *
          g (⟨(2 * i.1 + m₁.1) % (2 * n), Nat.mod_lt _ (by have := Fin.pos i; omega)⟩,
             ⟨(2 * j.1 + m₂.1) % (2 * n), Nat.mod_lt _ (by have := Fin.pos j; omega)⟩)) =
      ∑ m₁ : Fin 4, ∑ m₂ : Fin 4, f₁ m₁ * f₂ m₂ *
        g (⟨(2 * i.1 + m₁.1) % (2 * n), Nat.mod_lt _ (by have := Fin.pos i; omega)⟩,
           ⟨(2 * j.1 + m₂.1) % (2 * n), Nat.mod_lt _ (by have := Fin.pos j; omega)⟩) := by
  simp only [Finset.mul_sum]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma d4_separable_vh (n : ℕ) (f₁ f₂ : Fin 4 → ℝ) (i j : Fin n)
    (g : Fin (2 * n) × Fin (2 * n) → ℝ) :
    (∑ m₁ : Fin 4, f₁ m₁ *
        ∑ m₂ : Fin 4, f₂ m₂ *
          g (⟨(2 * i.1 + m₁.1) % (2 * n), Nat.mod_lt _ (by have := Fin.pos i; omega)⟩,
             ⟨(2 * j.1 + m₂.1) % (2 * n), Nat.mod_lt _ (by have := Fin.pos j; omega)⟩)) =
      ∑ m₁ : Fin 4, ∑ m₂ : Fin 4, f₁ m₁ * f₂ m₂ *
        g (⟨(2 * i.1 + m₁.1) % (2 * n), Nat.mod_lt _ (by have := Fin.pos i; omega)⟩,
           ⟨(2 * j.1 + m₂.1) % (2 * n), Nat.mod_lt _ (by have := Fin.pos j; omega)⟩) := by
  refine Finset.sum_congr rfl fun _ _ ↦ ?_; simp only [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Low-low (`ll`) subband formula for `DaubechiesD4.d4Step2DEquiv`. -/
theorem d4Step2DEquiv_apply_ll (n : ℕ) (x : EuclideanSpace ℝ (Fin (2 * n) × Fin (2 * n)))
    (i j : Fin n) :
    d4Step2DEquiv n x (Sum.inl i, Sum.inl j) =
      ∑ m₁ : Fin 4, ∑ m₂ : Fin 4, d4Low m₁ * d4Low m₂ *
        x (⟨(2 * i.1 + m₁.1) % (2 * n), Nat.mod_lt _ (by have := Fin.pos i; omega)⟩,
           ⟨(2 * j.1 + m₂.1) % (2 * n), Nat.mod_lt _ (by have := Fin.pos j; omega)⟩) := by
  simp only [d4Step2DEquiv, LinearIsometryEquiv.trans_apply, d4StepVert_apply,
    d4StepEquiv_apply_inl, d4StepHoriz_apply]
  exact d4_separable_hv n d4Low d4Low i j (fun p ↦ x p)

/-- Low-high (`lh`) subband formula for `DaubechiesD4.d4Step2DEquiv`. -/
theorem d4Step2DEquiv_apply_lh (n : ℕ) (x : EuclideanSpace ℝ (Fin (2 * n) × Fin (2 * n)))
    (i j : Fin n) :
    d4Step2DEquiv n x (Sum.inl i, Sum.inr j) =
      ∑ m₁ : Fin 4, ∑ m₂ : Fin 4, d4Low m₁ * d4High m₂ *
        x (⟨(2 * i.1 + m₁.1) % (2 * n), Nat.mod_lt _ (by have := Fin.pos i; omega)⟩,
           ⟨(2 * j.1 + m₂.1) % (2 * n), Nat.mod_lt _ (by have := Fin.pos j; omega)⟩) := by
  simp only [d4Step2DEquiv, LinearIsometryEquiv.trans_apply, d4StepVert_apply,
    d4StepEquiv_apply_inr, d4StepEquiv_apply_inl, d4StepHoriz_apply]
  exact d4_separable_hv n d4Low d4High i j (fun p ↦ x p)

/-- High-low (`hl`) subband formula for `DaubechiesD4.d4Step2DEquiv`. -/
theorem d4Step2DEquiv_apply_hl (n : ℕ) (x : EuclideanSpace ℝ (Fin (2 * n) × Fin (2 * n)))
    (i j : Fin n) :
    d4Step2DEquiv n x (Sum.inr i, Sum.inl j) =
      ∑ m₁ : Fin 4, ∑ m₂ : Fin 4, d4High m₁ * d4Low m₂ *
        x (⟨(2 * i.1 + m₁.1) % (2 * n), Nat.mod_lt _ (by have := Fin.pos i; omega)⟩,
           ⟨(2 * j.1 + m₂.1) % (2 * n), Nat.mod_lt _ (by have := Fin.pos j; omega)⟩) := by
  simp only [d4Step2DEquiv, LinearIsometryEquiv.trans_apply, d4StepVert_apply,
    d4StepEquiv_apply_inl, d4StepEquiv_apply_inr, d4StepHoriz_apply]
  exact d4_separable_hv n d4High d4Low i j (fun p ↦ x p)

/-- High-high (`hh`) subband formula for `DaubechiesD4.d4Step2DEquiv`. -/
theorem d4Step2DEquiv_apply_hh (n : ℕ) (x : EuclideanSpace ℝ (Fin (2 * n) × Fin (2 * n)))
    (i j : Fin n) :
    d4Step2DEquiv n x (Sum.inr i, Sum.inr j) =
      ∑ m₁ : Fin 4, ∑ m₂ : Fin 4, d4High m₁ * d4High m₂ *
        x (⟨(2 * i.1 + m₁.1) % (2 * n), Nat.mod_lt _ (by have := Fin.pos i; omega)⟩,
           ⟨(2 * j.1 + m₂.1) % (2 * n), Nat.mod_lt _ (by have := Fin.pos j; omega)⟩) := by
  simp only [d4Step2DEquiv, LinearIsometryEquiv.trans_apply, d4StepVert_apply,
    d4StepEquiv_apply_inr, d4StepHoriz_apply]
  exact d4_separable_hv n d4High d4High i j (fun p ↦ x p)

/-- Commutativity of horizontal and vertical 1D periodic D4 filters on `ℝ^{2n × 2n}`. -/
theorem d4Step2DEquiv_comm (n : ℕ) :
    d4Step2DEquiv n =
      (d4StepVert (Fin (2 * n)) n).trans (d4StepHoriz n (Fin n ⊕ Fin n)) := by
  ext x ⟨s₁, s₂⟩
  rcases s₁ with i | i <;> rcases s₂ with j | j
  · rw [d4Step2DEquiv_apply_ll]; simp only [LinearIsometryEquiv.trans_apply, d4StepHoriz_apply,
      d4StepEquiv_apply_inl, d4StepVert_apply]
    exact (d4_separable_vh n d4Low d4Low i j (fun p ↦ x p)).symm
  · rw [d4Step2DEquiv_apply_lh]; simp only [LinearIsometryEquiv.trans_apply, d4StepHoriz_apply,
      d4StepEquiv_apply_inl, d4StepEquiv_apply_inr, d4StepVert_apply]
    exact (d4_separable_vh n d4Low d4High i j (fun p ↦ x p)).symm
  · rw [d4Step2DEquiv_apply_hl]; simp only [LinearIsometryEquiv.trans_apply, d4StepHoriz_apply,
      d4StepEquiv_apply_inr, d4StepEquiv_apply_inl, d4StepVert_apply]
    exact (d4_separable_vh n d4High d4Low i j (fun p ↦ x p)).symm
  · rw [d4Step2DEquiv_apply_hh]; simp only [LinearIsometryEquiv.trans_apply, d4StepHoriz_apply,
      d4StepEquiv_apply_inr, d4StepVert_apply]
    exact (d4_separable_vh n d4High d4High i j (fun p ↦ x p)).symm

private lemma d4Step2DEquiv_one_sum (x : EuclideanSpace ℝ (Fin (2 * 1) × Fin (2 * 1)))
    (f₁ f₂ : Fin 4 → ℝ) :
    (∑ m₁ : Fin 4, ∑ m₂ : Fin 4, f₁ m₁ * f₂ m₂ *
      x (⟨(2 * (0 : Fin 1).1 + m₁.1) % (2 * 1), by omega⟩,
         ⟨(2 * (0 : Fin 1).1 + m₂.1) % (2 * 1), by omega⟩)) =
    (f₁ 0 + f₁ 2) * (f₂ 0 + f₂ 2) * x (0, 0) + (f₁ 0 + f₁ 2) * (f₂ 1 + f₂ 3) * x (0, 1) +
    (f₁ 1 + f₁ 3) * (f₂ 0 + f₂ 2) * x (1, 0) + (f₁ 1 + f₁ 3) * (f₂ 1 + f₂ 3) * x (1, 1) := by
  simp only [Fin.sum_univ_four]
  have h0 : ((0 : Fin 4) : ℕ) = 0 := rfl; have h1 : ((1 : Fin 4) : ℕ) = 1 := rfl
  have h2 : ((2 : Fin 4) : ℕ) = 2 := rfl; have h3 : ((3 : Fin 4) : ℕ) = 3 := rfl
  simp_rw [h0, h1, h2, h3]
  have ha0 : (⟨(2 * (0 : Fin 1).1 + 0) % (2 * 1), by omega⟩ : Fin (2 * 1)) = 0 := rfl
  have ha1 : (⟨(2 * (0 : Fin 1).1 + 1) % (2 * 1), by omega⟩ : Fin (2 * 1)) = 1 := rfl
  have ha2 : (⟨(2 * (0 : Fin 1).1 + 2) % (2 * 1), by omega⟩ : Fin (2 * 1)) = 0 := rfl
  have ha3 : (⟨(2 * (0 : Fin 1).1 + 3) % (2 * 1), by omega⟩ : Fin (2 * 1)) = 1 := rfl
  rw [ha0, ha1, ha2, ha3]; ring

private lemma d4Transform2D_one_sum (x : EuclideanSpace ℝ (Fin (2 ^ 1) × Fin (2 ^ 1)))
    (f₁ f₂ : Fin 4 → ℝ) :
    (∑ m₁ : Fin 4, ∑ m₂ : Fin 4, f₁ m₁ * f₂ m₂ *
      x (⟨(2 * (0 : Fin (2 ^ 0)).1 + m₁.1) % (2 ^ (0 + 1)), by omega⟩,
         ⟨(2 * (0 : Fin (2 ^ 0)).1 + m₂.1) % (2 ^ (0 + 1)), by omega⟩)) =
    (f₁ 0 + f₁ 2) * (f₂ 0 + f₂ 2) * x (0, 0) + (f₁ 0 + f₁ 2) * (f₂ 1 + f₂ 3) * x (0, 1) +
    (f₁ 1 + f₁ 3) * (f₂ 0 + f₂ 2) * x (1, 0) + (f₁ 1 + f₁ 3) * (f₂ 1 + f₂ 3) * x (1, 1) := by
  simp only [Fin.sum_univ_four]
  have h0 : ((0 : Fin 4) : ℕ) = 0 := rfl; have h1 : ((1 : Fin 4) : ℕ) = 1 := rfl
  have h2 : ((2 : Fin 4) : ℕ) = 2 := rfl; have h3 : ((3 : Fin 4) : ℕ) = 3 := rfl
  simp_rw [h0, h1, h2, h3]
  have ha0 : (⟨(2 * (0 : Fin (2 ^ 0)).1 + 0) % (2 ^ (0 + 1)), by omega⟩ : Fin (2 ^ 1)) = 0 := rfl
  have ha1 : (⟨(2 * (0 : Fin (2 ^ 0)).1 + 1) % (2 ^ (0 + 1)), by omega⟩ : Fin (2 ^ 1)) = 1 := rfl
  have ha2 : (⟨(2 * (0 : Fin (2 ^ 0)).1 + 2) % (2 ^ (0 + 1)), by omega⟩ : Fin (2 ^ 1)) = 0 := rfl
  have ha3 : (⟨(2 * (0 : Fin (2 ^ 0)).1 + 3) % (2 ^ (0 + 1)), by omega⟩ : Fin (2 ^ 1)) = 1 := rfl
  rw [ha0, ha1, ha2, ha3]; ring

/-- At `n = 1`, the single-step 2D periodic D4 transform equals `DiscreteHaar.haarStep2DEquiv 1`. -/
theorem d4Step2DEquiv_one_eq_haarStep2DEquiv :
    d4Step2DEquiv 1 = DiscreteHaar.haarStep2DEquiv 1 := by
  ext x ⟨s₁, s₂⟩
  have hs2 := sqrt_two_ne_zero; have hsq2 := sq_sqrt_two
  have h00 : (⟨2 * (0 : Fin 1).1, by omega⟩ : Fin 2) = 0 := rfl
  have h01 : (⟨2 * (0 : Fin 1).1 + 1, by omega⟩ : Fin 2) = 1 := rfl
  rcases s₁ with i | i <;> rcases s₂ with j | j <;>
    (obtain rfl : i = 0 := Subsingleton.elim _ _; obtain rfl : j = 0 := Subsingleton.elim _ _)
  · rw [d4Step2DEquiv_apply_ll, d4Step2DEquiv_one_sum, DiscreteHaar.haarStep2DEquiv_apply_ll,
      d4Low_even_sum, d4Low_odd_sum, h00, h01]; field_simp [hs2]; rw [hsq2]; ring
  · rw [d4Step2DEquiv_apply_lh, d4Step2DEquiv_one_sum, DiscreteHaar.haarStep2DEquiv_apply_lh,
      d4Low_even_sum, d4Low_odd_sum, d4High_even_sum, d4High_odd_sum, h00, h01]
    field_simp [hs2]; rw [hsq2]; ring
  · rw [d4Step2DEquiv_apply_hl, d4Step2DEquiv_one_sum, DiscreteHaar.haarStep2DEquiv_apply_hl,
      d4High_even_sum, d4High_odd_sum, d4Low_even_sum, d4Low_odd_sum, h00, h01]
    field_simp [hs2]; rw [hsq2]; ring
  · rw [d4Step2DEquiv_apply_hh, d4Step2DEquiv_one_sum, DiscreteHaar.haarStep2DEquiv_apply_hh,
      d4High_even_sum, d4High_odd_sum, h00, h01]; field_simp [hs2]; rw [hsq2]; ring

/-- The single-step separable 2D periodic D4 transform preserves Lebesgue volume measure. -/
theorem measurePreserving_d4Step2DEquiv (n : ℕ) :
    MeasureTheory.MeasurePreserving (d4Step2DEquiv n)
      MeasureTheory.volume MeasureTheory.volume :=
  (d4Step2DEquiv n).measurePreserving

/-- The iterated `L`-level 2D separable periodic orthogonal D4 transform as a linear isometry
equivalence `ℝ^{2^L × 2^L} ≃ₗᵢ ℝ^{DiscreteHaar.HaarIndex2D L}`. -/
noncomputable def d4Transform2D :
    (L : ℕ) →
      EuclideanSpace ℝ (Fin (2 ^ L) × Fin (2 ^ L)) ≃ₗᵢ[ℝ]
        EuclideanSpace ℝ (DiscreteHaar.HaarIndex2D L)
  | 0 => DiscreteHaar.reindexEquiv DiscreteHaar.haarIndex2DZeroEquiv
  | L + 1 =>
      (DiscreteHaar.reindexEquiv
          ((finCongr (pow_succ' 2 L)).prodCongr (finCongr (pow_succ' 2 L)))).trans <|
        (d4Step2DEquiv (2 ^ L)).trans <|
          (DiscreteHaar.reindexEquiv (DiscreteHaar.splitSubbands2DEquiv (2 ^ L))).trans <|
            (DiscreteHaar.sumCongrEquiv (d4Transform2D L)
                (LinearIsometryEquiv.refl ℝ _)).trans <|
              DiscreteHaar.reindexEquiv (DiscreteHaar.haarIndex2DSuccEquiv L)

/-- Base case `L = 0`: `d4Transform2D 0 x none = x (0, 0)`. -/
theorem d4Transform2D_zero_apply_none (x : EuclideanSpace ℝ (Fin (2 ^ 0) × Fin (2 ^ 0))) :
    d4Transform2D 0 x none = x (0, 0) := by rfl

/-- Low-low scaling subband extracted by the first 2D periodic D4 step at level `L + 1`. -/
noncomputable def d4CoarseStep2D (L : ℕ)
    (x : EuclideanSpace ℝ (Fin (2 ^ (L + 1)) × Fin (2 ^ (L + 1)))) :
    EuclideanSpace ℝ (Fin (2 ^ L) × Fin (2 ^ L)) :=
  WithLp.toLp 2 fun p ↦
    ∑ m₁ : Fin 4, ∑ m₂ : Fin 4, d4Low m₁ * d4Low m₂ *
      x (⟨(2 * p.1.1 + m₁.1) % (2 ^ (L + 1)), Nat.mod_lt _ (pow_pos (by norm_num) (L + 1))⟩,
         ⟨(2 * p.2.1 + m₂.1) % (2 ^ (L + 1)), Nat.mod_lt _ (pow_pos (by norm_num) (L + 1))⟩)

/-- Coordinate formula for `DaubechiesD4.d4CoarseStep2D`. -/
@[simp, grind =]
theorem d4CoarseStep2D_apply (L : ℕ)
    (x : EuclideanSpace ℝ (Fin (2 ^ (L + 1)) × Fin (2 ^ (L + 1)))) (i j : Fin (2 ^ L)) :
    d4CoarseStep2D L x (i, j) =
      ∑ m₁ : Fin 4, ∑ m₂ : Fin 4, d4Low m₁ * d4Low m₂ *
        x (⟨(2 * i.1 + m₁.1) % (2 ^ (L + 1)), Nat.mod_lt _ (pow_pos (by norm_num) (L + 1))⟩,
           ⟨(2 * j.1 + m₂.1) % (2 ^ (L + 1)), Nat.mod_lt _ (pow_pos (by norm_num) (L + 1))⟩) := by
  rfl

private lemma prod_fin_cast_mod {L a b : ℕ} (ha1 : a % (2 * 2 ^ L) < 2 * 2 ^ L)
    (hb1 : b % (2 * 2 ^ L) < 2 * 2 ^ L)
    (ha2 : a % (2 ^ (L + 1)) < 2 ^ (L + 1))
    (hb2 : b % (2 ^ (L + 1)) < 2 ^ (L + 1)) :
    (((finCongr (pow_succ' 2 L)).prodCongr (finCongr (pow_succ' 2 L))).symm
        (⟨a % (2 * 2 ^ L), ha1⟩, ⟨b % (2 * 2 ^ L), hb1⟩)) =
      (⟨a % (2 ^ (L + 1)), ha2⟩, ⟨b % (2 ^ (L + 1)), hb2⟩) :=
  Prod.ext (fin_cast_mod_pow_succ ha1 ha2) (fin_cast_mod_pow_succ hb1 hb2)

/-- Recursive scaling-coefficient identity for `d4Transform2D (L + 1)` at `none`. -/
theorem d4Transform2D_succ_apply_none (L : ℕ)
    (x : EuclideanSpace ℝ (Fin (2 ^ (L + 1)) × Fin (2 ^ (L + 1)))) :
    d4Transform2D (L + 1) x none = d4Transform2D L (d4CoarseStep2D L x) none := by
  have hsymm : (DiscreteHaar.haarIndex2DSuccEquiv L).symm none = Sum.inl none := rfl
  simp only [d4Transform2D, LinearIsometryEquiv.trans_apply, DiscreteHaar.reindexEquiv_apply,
    hsymm, DiscreteHaar.sumCongrEquiv_apply_inl]
  refine congrArg (fun v ↦ d4Transform2D L v none) ?_
  ext ⟨i, j⟩
  have hsp : (DiscreteHaar.splitSubbands2DEquiv (2 ^ L)).symm (Sum.inl (i, j)) =
      (Sum.inl i, Sum.inl j) := rfl
  simp only [DiscreteHaar.reindexEquiv_apply, hsp, d4Step2DEquiv_apply_ll, d4CoarseStep2D_apply]
  refine Finset.sum_congr rfl fun m₁ _ ↦ Finset.sum_congr rfl fun m₂ _ ↦ ?_
  exact congrArg (fun p ↦ d4Low m₁ * d4Low m₂ * x p) (prod_fin_cast_mod _ _ _ _)

/-- Finest-level `lh` detail coefficient of `d4Transform2D (L + 1)`. -/
theorem d4Transform2D_succ_apply_last_lh (L : ℕ)
    (x : EuclideanSpace ℝ (Fin (2 ^ (L + 1)) × Fin (2 ^ (L + 1)))) (i j : Fin (2 ^ L)) :
    d4Transform2D (L + 1) x (some ⟨Fin.last L, .lh, i, j⟩) =
      ∑ m₁ : Fin 4, ∑ m₂ : Fin 4, d4Low m₁ * d4High m₂ *
        x (⟨(2 * i.1 + m₁.1) % (2 ^ (L + 1)), Nat.mod_lt _ (pow_pos (by norm_num) (L + 1))⟩,
           ⟨(2 * j.1 + m₂.1) % (2 ^ (L + 1)), Nat.mod_lt _ (pow_pos (by norm_num) (L + 1))⟩) := by
  have hsymm : (DiscreteHaar.haarIndex2DSuccEquiv L).symm (some ⟨Fin.last L, .lh, i, j⟩) =
      Sum.inr (.lh, i, j) := by rw [Equiv.symm_apply_eq]; rfl
  have hsp : (DiscreteHaar.splitSubbands2DEquiv (2 ^ L)).symm (Sum.inr (.lh, i, j)) =
      (Sum.inl i, Sum.inr j) := rfl
  simp only [d4Transform2D, LinearIsometryEquiv.trans_apply, DiscreteHaar.reindexEquiv_apply,
    hsymm, DiscreteHaar.sumCongrEquiv_apply_inr, LinearIsometryEquiv.coe_refl, id_eq, hsp,
    d4Step2DEquiv_apply_lh]
  refine Finset.sum_congr rfl fun m₁ _ ↦ Finset.sum_congr rfl fun m₂ _ ↦ ?_
  exact congrArg (fun p ↦ d4Low m₁ * d4High m₂ * x p) (prod_fin_cast_mod _ _ _ _)

/-- Finest-level `hl` detail coefficient of `d4Transform2D (L + 1)`. -/
theorem d4Transform2D_succ_apply_last_hl (L : ℕ)
    (x : EuclideanSpace ℝ (Fin (2 ^ (L + 1)) × Fin (2 ^ (L + 1)))) (i j : Fin (2 ^ L)) :
    d4Transform2D (L + 1) x (some ⟨Fin.last L, .hl, i, j⟩) =
      ∑ m₁ : Fin 4, ∑ m₂ : Fin 4, d4High m₁ * d4Low m₂ *
        x (⟨(2 * i.1 + m₁.1) % (2 ^ (L + 1)), Nat.mod_lt _ (pow_pos (by norm_num) (L + 1))⟩,
           ⟨(2 * j.1 + m₂.1) % (2 ^ (L + 1)), Nat.mod_lt _ (pow_pos (by norm_num) (L + 1))⟩) := by
  have hsymm : (DiscreteHaar.haarIndex2DSuccEquiv L).symm (some ⟨Fin.last L, .hl, i, j⟩) =
      Sum.inr (.hl, i, j) := by rw [Equiv.symm_apply_eq]; rfl
  have hsp : (DiscreteHaar.splitSubbands2DEquiv (2 ^ L)).symm (Sum.inr (.hl, i, j)) =
      (Sum.inr i, Sum.inl j) := rfl
  simp only [d4Transform2D, LinearIsometryEquiv.trans_apply, DiscreteHaar.reindexEquiv_apply,
    hsymm, DiscreteHaar.sumCongrEquiv_apply_inr, LinearIsometryEquiv.coe_refl, id_eq, hsp,
    d4Step2DEquiv_apply_hl]
  refine Finset.sum_congr rfl fun m₁ _ ↦ Finset.sum_congr rfl fun m₂ _ ↦ ?_
  exact congrArg (fun p ↦ d4High m₁ * d4Low m₂ * x p) (prod_fin_cast_mod _ _ _ _)

/-- Finest-level `hh` detail coefficient of `d4Transform2D (L + 1)`. -/
theorem d4Transform2D_succ_apply_last_hh (L : ℕ)
    (x : EuclideanSpace ℝ (Fin (2 ^ (L + 1)) × Fin (2 ^ (L + 1)))) (i j : Fin (2 ^ L)) :
    d4Transform2D (L + 1) x (some ⟨Fin.last L, .hh, i, j⟩) =
      ∑ m₁ : Fin 4, ∑ m₂ : Fin 4, d4High m₁ * d4High m₂ *
        x (⟨(2 * i.1 + m₁.1) % (2 ^ (L + 1)), Nat.mod_lt _ (pow_pos (by norm_num) (L + 1))⟩,
           ⟨(2 * j.1 + m₂.1) % (2 ^ (L + 1)), Nat.mod_lt _ (pow_pos (by norm_num) (L + 1))⟩) := by
  have hsymm : (DiscreteHaar.haarIndex2DSuccEquiv L).symm (some ⟨Fin.last L, .hh, i, j⟩) =
      Sum.inr (.hh, i, j) := by rw [Equiv.symm_apply_eq]; rfl
  have hsp : (DiscreteHaar.splitSubbands2DEquiv (2 ^ L)).symm (Sum.inr (.hh, i, j)) =
      (Sum.inr i, Sum.inr j) := rfl
  simp only [d4Transform2D, LinearIsometryEquiv.trans_apply, DiscreteHaar.reindexEquiv_apply,
    hsymm, DiscreteHaar.sumCongrEquiv_apply_inr, LinearIsometryEquiv.coe_refl, id_eq, hsp,
    d4Step2DEquiv_apply_hh]
  refine Finset.sum_congr rfl fun m₁ _ ↦ Finset.sum_congr rfl fun m₂ _ ↦ ?_
  exact congrArg (fun p ↦ d4High m₁ * d4High m₂ * x p) (prod_fin_cast_mod _ _ _ _)

/-- Closed-form global scaling coefficient of the `L`-level 2D periodic D4 transform:
`d4Transform2D L x none = (∑ i, ∑ j, x (i, j)) / 2 ^ L`. -/
theorem d4Transform2D_apply_none_eq_sum (L : ℕ)
    (x : EuclideanSpace ℝ (Fin (2 ^ L) × Fin (2 ^ L))) :
    d4Transform2D L x none =
      (∑ i : Fin (2 ^ L), ∑ j : Fin (2 ^ L), x (i, j)) / (2 : ℝ) ^ L := by
  induction L with
  | zero => rw [d4Transform2D_zero_apply_none]; simp
  | succ L ih =>
    rw [d4Transform2D_succ_apply_none, ih]
    let e := (finCongr (pow_succ' 2 L)).prodCongr (finCongr (pow_succ' 2 L))
    let rx : EuclideanSpace ℝ (Fin (2 * 2 ^ L) × Fin (2 * 2 ^ L)) :=
      DiscreteHaar.reindexEquiv e x
    have hcoarse (i j : Fin (2 ^ L)) :
        d4CoarseStep2D L x (i, j) = d4Step2DEquiv (2 ^ L) rx (Sum.inl i, Sum.inl j) := by
      rw [d4CoarseStep2D_apply, d4Step2DEquiv_apply_ll]
      refine Finset.sum_congr rfl fun m₁ _ ↦ Finset.sum_congr rfl fun m₂ _ ↦ ?_
      simp only [rx, DiscreteHaar.reindexEquiv_apply, e]
      exact congrArg (fun p ↦ d4Low m₁ * d4Low m₂ * x p) (prod_fin_cast_mod _ _ _ _).symm
    have hsum_ll :
        ∑ i : Fin (2 ^ L), ∑ j : Fin (2 ^ L), d4CoarseStep2D L x (i, j) =
          (∑ r : Fin (2 ^ (L + 1)), ∑ s : Fin (2 ^ (L + 1)), x (r, s)) / 2 := by
      simp_rw [hcoarse]
      have hs1 (i : Fin (2 ^ L)) :
          ∑ j : Fin (2 ^ L), d4Step2DEquiv (2 ^ L) rx (Sum.inl i, Sum.inl j) =
            (∑ s : Fin (2 * 2 ^ L),
              d4StepHoriz (2 ^ L) (Fin (2 * 2 ^ L)) rx (Sum.inl i, s)) / Real.sqrt 2 := by
        simpa [d4Step2DEquiv, d4StepVert_apply] using sum_d4StepEquiv_inl (2 ^ L)
          (WithLp.toLp 2 fun s ↦ d4StepHoriz (2 ^ L) (Fin (2 * 2 ^ L)) rx (Sum.inl i, s))
      simp_rw [hs1, ← Finset.sum_div]; rw [Finset.sum_comm]
      have hs2 (s : Fin (2 * 2 ^ L)) :
          ∑ i : Fin (2 ^ L), d4StepHoriz (2 ^ L) (Fin (2 * 2 ^ L)) rx (Sum.inl i, s) =
            (∑ r : Fin (2 * 2 ^ L), rx (r, s)) / Real.sqrt 2 := by
        simpa [d4StepHoriz_apply] using
          sum_d4StepEquiv_inl (2 ^ L) (WithLp.toLp 2 fun r ↦ rx (r, s))
      simp_rw [hs2, ← Finset.sum_div, div_div, mul_self_sqrt_two]; rw [Finset.sum_comm]
      congr 1
      have hcast_r (r : Fin (2 * 2 ^ L)) :
          ∑ s : Fin (2 * 2 ^ L), rx (r, s) =
            ∑ s : Fin (2 ^ (L + 1)), x ((finCongr (pow_succ' 2 L)).symm r, s) :=
        Fintype.sum_equiv (finCongr (pow_succ' 2 L)).symm _ _ fun s ↦ by
          simp [rx, DiscreteHaar.reindexEquiv_apply, e]
      simp_rw [hcast_r]
      exact Fintype.sum_equiv (finCongr (pow_succ' 2 L)).symm _ _ fun _ ↦ rfl
    rw [hsum_ll, div_div, ← pow_succ']

/-- At `L = 1` (`2 × 2` grid), periodic 2D D4 agrees with Haar:
`d4Transform2D 1 = DiscreteHaar.haarTransform2D 1`. -/
theorem d4Transform2D_one_eq_haarTransform2D :
    d4Transform2D 1 = DiscreteHaar.haarTransform2D 1 := by
  ext x idx; cases idx with
  | none =>
    rw [d4Transform2D_apply_none_eq_sum, DiscreteHaar.haarTransform2D_apply_none_eq_sum]
  | some p =>
    rcases p with ⟨q, sb, i, j⟩
    obtain rfl : q = 0 := Subsingleton.elim _ _
    obtain rfl : i = 0 := Fin.ext (by simp)
    obtain rfl : j = 0 := Fin.ext (by simp)
    have hs2 := sqrt_two_ne_zero; have hsq2 := sq_sqrt_two
    have hidx (sb' : DiscreteHaar.DetailSubband2D) :
        (some ⟨Fin.last 0, sb', (0 : Fin (2 ^ 0)), (0 : Fin (2 ^ 0))⟩ :
          DiscreteHaar.HaarIndex2D 1) = some ⟨0, sb', 0, 0⟩ := rfl
    have h00 : (⟨2 * (0 : Fin (2 ^ 0)).1, by omega⟩ : Fin (2 ^ 1)) = 0 := rfl
    have h01 : (⟨2 * (0 : Fin (2 ^ 0)).1 + 1, by omega⟩ : Fin (2 ^ 1)) = 1 := rfl
    cases sb with
    | lh =>
      rw [← hidx .lh, d4Transform2D_succ_apply_last_lh,
        DiscreteHaar.haarTransform2D_succ_apply_last_lh, d4Transform2D_one_sum,
        d4Low_even_sum, d4Low_odd_sum, d4High_even_sum, d4High_odd_sum, h00, h01]
      field_simp [hs2]; rw [hsq2]; ring
    | hl =>
      rw [← hidx .hl, d4Transform2D_succ_apply_last_hl,
        DiscreteHaar.haarTransform2D_succ_apply_last_hl, d4Transform2D_one_sum,
        d4High_even_sum, d4High_odd_sum, d4Low_even_sum, d4Low_odd_sum, h00, h01]
      field_simp [hs2]; rw [hsq2]; ring
    | hh =>
      rw [← hidx .hh, d4Transform2D_succ_apply_last_hh,
        DiscreteHaar.haarTransform2D_succ_apply_last_hh, d4Transform2D_one_sum,
        d4High_even_sum, d4High_odd_sum, h00, h01]
      field_simp [hs2]; rw [hsq2]; ring

/-- Parseval identity for the `L`-level 2D periodic D4 transform. -/
theorem d4Transform2D_norm_sq (L : ℕ)
    (x : EuclideanSpace ℝ (Fin (2 ^ L) × Fin (2 ^ L))) :
    ∑ idx : DiscreteHaar.HaarIndex2D L, (d4Transform2D L x idx) ^ 2 =
      ∑ p : Fin (2 ^ L) × Fin (2 ^ L), (x p) ^ 2 := by
  have h := congrArg (fun r : ℝ ↦ r ^ 2) ((d4Transform2D L).norm_map x)
  simpa only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs] using h

/-- Inner-product preservation for `DaubechiesD4.d4Transform2D`. -/
theorem d4Transform2D_inner (L : ℕ)
    (x y : EuclideanSpace ℝ (Fin (2 ^ L) × Fin (2 ^ L))) :
    inner ℝ (d4Transform2D L x) (d4Transform2D L y) = inner ℝ x y :=
  (d4Transform2D L).inner_map_map x y

/-- The `L`-level 2D periodic D4 transform preserves Lebesgue volume measure. -/
theorem measurePreserving_d4Transform2D (L : ℕ) :
    MeasureTheory.MeasurePreserving (d4Transform2D L)
      MeasureTheory.volume MeasureTheory.volume :=
  (d4Transform2D L).measurePreserving

end Transform2D

/-! ### 5. Vanishing-Moment Exactness, Concrete Witnesses, and Sharpness -/

section Witnesses

private lemma sum_d4High_affine (c d : ℝ) :
    ∑ m : Fin 4, d4High m * (c + d * (m.1 : ℝ)) = 0 := by
  have ht (m : Fin 4) : d4High m * (c + d * (m.1 : ℝ)) =
      c * d4High m + d * ((m.1 : ℝ) * d4High m) := by ring
  simp_rw [ht]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    d4High_vanishing_zero, d4High_vanishing_one, mul_zero, mul_zero, add_zero]

private lemma sum_d4_bilin_high_right {n : ℕ} (f₁ : Fin 4 → ℝ) (α β γ : ℝ) (i j : Fin n)
    (hj : j.1 + 1 < n) :
    (∑ m₁ : Fin 4, ∑ m₂ : Fin 4, f₁ m₁ * d4High m₂ *
      (α + β * (((2 * i.1 + m₁.1) % (2 * n) : ℕ) : ℝ) +
        γ * (((2 * j.1 + m₂.1) % (2 * n) : ℕ) : ℝ))) = 0 := by
  refine Finset.sum_eq_zero fun m₁ _ ↦ ?_
  have ht (m₂ : Fin 4) :
      f₁ m₁ * d4High m₂ * (α + β * (((2 * i.1 + m₁.1) % (2 * n) : ℕ) : ℝ) +
          γ * (((2 * j.1 + m₂.1) % (2 * n) : ℕ) : ℝ)) =
        f₁ m₁ * (d4High m₂ * ((α + β * (((2 * i.1 + m₁.1) % (2 * n) : ℕ) : ℝ) +
          γ * (2 * (j.1 : ℝ))) + γ * (m₂.1 : ℝ))) := by
    have hm : (2 * j.1 + m₂.1) % (2 * n) = 2 * j.1 + m₂.1 :=
      Nat.mod_eq_of_lt (by have := m₂.2; omega)
    rw [hm]; push_cast; ring
  rw [Finset.sum_congr rfl fun m₂ _ ↦ ht m₂, ← Finset.mul_sum, sum_d4High_affine, mul_zero]

private lemma sum_d4_bilin_high_left {n : ℕ} (f₂ : Fin 4 → ℝ) (α β γ : ℝ) (i j : Fin n)
    (hi : i.1 + 1 < n) :
    (∑ m₁ : Fin 4, ∑ m₂ : Fin 4, d4High m₁ * f₂ m₂ *
      (α + β * (((2 * i.1 + m₁.1) % (2 * n) : ℕ) : ℝ) +
        γ * (((2 * j.1 + m₂.1) % (2 * n) : ℕ) : ℝ))) = 0 := by
  rw [Finset.sum_comm]; refine Finset.sum_eq_zero fun m₂ _ ↦ ?_
  have ht (m₁ : Fin 4) :
      d4High m₁ * f₂ m₂ * (α + β * (((2 * i.1 + m₁.1) % (2 * n) : ℕ) : ℝ) +
          γ * (((2 * j.1 + m₂.1) % (2 * n) : ℕ) : ℝ)) =
        f₂ m₂ * (d4High m₁ * ((α + β * (2 * (i.1 : ℝ)) +
          γ * (((2 * j.1 + m₂.1) % (2 * n) : ℕ) : ℝ)) + β * (m₁.1 : ℝ))) := by
    have hm : (2 * i.1 + m₁.1) % (2 * n) = 2 * i.1 + m₁.1 :=
      Nat.mod_eq_of_lt (by have := m₁.2; omega)
    rw [hm]; push_cast; ring
  rw [Finset.sum_congr rfl fun m₁ _ ↦ ht m₁, ← Finset.mul_sum, sum_d4High_affine, mul_zero]

/-- A constant signal `x_i = α` has scaling coefficients `√2 * α` under `d4StepEquiv`. -/
theorem d4StepEquiv_const_inl (n : ℕ) (α : ℝ) (j : Fin n) :
    d4StepEquiv n (WithLp.toLp 2 fun _ ↦ α) (Sum.inl j) = Real.sqrt 2 * α := by
  rw [d4StepEquiv_apply_inl]
  change ∑ m : Fin 4, d4Low m * α = Real.sqrt 2 * α
  rw [← Finset.sum_mul, sum_d4Low_eq_sqrt_two]

/-- A constant signal `x_i = α` has zero detail coefficients under `d4StepEquiv`. -/
theorem d4StepEquiv_const_detail_eq_zero (n : ℕ) (α : ℝ) (j : Fin n) :
    d4StepEquiv n (WithLp.toLp 2 fun _ ↦ α) (Sum.inr j) = 0 := by
  rw [d4StepEquiv_apply_inr]
  change ∑ m : Fin 4, d4High m * α = 0
  rw [← Finset.sum_mul, d4High_vanishing_zero, zero_mul]

/-- Every detail coefficient of `d4Transform1D L` vanishes on a constant signal `x_i = α`. -/
theorem d4Transform1D_const_detail_eq_zero (L : ℕ) (α : ℝ) (l : Fin L) (k : Fin (2 ^ l.1)) :
    d4Transform1D L (WithLp.toLp 2 fun _ ↦ α) (some ⟨l, k⟩) = 0 := by
  induction L generalizing α with
  | zero => exact Fin.elim0 l
  | succ L ih =>
    have hcoarse : d4CoarseStep L (WithLp.toLp 2 fun _ ↦ α) =
        WithLp.toLp 2 fun _ ↦ Real.sqrt 2 * α := by
      ext j; simp only [d4CoarseStep_apply]
      change ∑ m : Fin 4, d4Low m * α = Real.sqrt 2 * α
      rw [← Finset.sum_mul, sum_d4Low_eq_sqrt_two]
    cases l using Fin.lastCases with
    | last =>
      rw [d4Transform1D_succ_apply_last]
      change ∑ m : Fin 4, d4High m * α = 0
      rw [← Finset.sum_mul, d4High_vanishing_zero, zero_mul]
    | cast l' =>
      rw [d4Transform1D_succ_apply_castSucc, hcoarse]; exact ih (Real.sqrt 2 * α) l' k

/-- Interior linear-signal exactness: for any affine ramp `x_i = α + β * i` and any interior
index `j` with `j + 1 < n`, the D4 detail coefficient vanishes identically. -/
theorem d4StepEquiv_linear_interior_detail_eq_zero (n : ℕ) (α β : ℝ) (j : Fin n)
    (hj : j.1 + 1 < n) :
    d4StepEquiv n (WithLp.toLp 2 fun i ↦ α + β * (i.1 : ℝ)) (Sum.inr j) = 0 := by
  rw [d4StepEquiv_apply_inr]
  have ht (m : Fin 4) :
      d4High m * (WithLp.toLp 2 fun i : Fin (2 * n) ↦ α + β * (i.1 : ℝ))
          ⟨(2 * j.1 + m.1) % (2 * n), Nat.mod_lt _ (by have := Fin.pos j; omega)⟩ =
        d4High m * ((α + β * (2 * (j.1 : ℝ))) + β * (m.1 : ℝ)) := by
    change d4High m * (α + β * (((2 * j.1 + m.1) % (2 * n) : ℕ) : ℝ)) = _
    rw [Nat.mod_eq_of_lt (by have := m.2; omega)]; push_cast; ring
  rw [Finset.sum_congr rfl fun m _ ↦ ht m]; exact sum_d4High_affine _ _

/-- Interior 2D affine exactness in the `lh` subband: for `x(r, s) = α + β * r + γ * s`, every
`lh` coefficient with `j + 1 < n` vanishes. -/
theorem d4Step2DEquiv_affine_lh_eq_zero (n : ℕ) (α β γ : ℝ) (i j : Fin n) (hj : j.1 + 1 < n) :
    d4Step2DEquiv n (WithLp.toLp 2 fun p ↦ α + β * (p.1.1 : ℝ) + γ * (p.2.1 : ℝ))
      (Sum.inl i, Sum.inr j) = 0 := by
  rw [d4Step2DEquiv_apply_lh]; exact sum_d4_bilin_high_right d4Low α β γ i j hj

/-- Interior 2D affine exactness in the `hl` subband: for `x(r, s) = α + β * r + γ * s`, every
`hl` coefficient with `i + 1 < n` vanishes. -/
theorem d4Step2DEquiv_affine_hl_eq_zero (n : ℕ) (α β γ : ℝ) (i j : Fin n) (hi : i.1 + 1 < n) :
    d4Step2DEquiv n (WithLp.toLp 2 fun p ↦ α + β * (p.1.1 : ℝ) + γ * (p.2.1 : ℝ))
      (Sum.inr i, Sum.inl j) = 0 := by
  rw [d4Step2DEquiv_apply_hl]; exact sum_d4_bilin_high_left d4Low α β γ i j hi

/-- Interior 2D affine exactness in the `hh` subband: for `x(r, s) = α + β * r + γ * s`, every
`hh` coefficient with `i + 1 < n` or `j + 1 < n` vanishes. -/
theorem d4Step2DEquiv_affine_hh_eq_zero (n : ℕ) (α β γ : ℝ) (i j : Fin n)
    (hij : i.1 + 1 < n ∨ j.1 + 1 < n) :
    d4Step2DEquiv n (WithLp.toLp 2 fun p ↦ α + β * (p.1.1 : ℝ) + γ * (p.2.1 : ℝ))
      (Sum.inr i, Sum.inr j) = 0 := by
  rw [d4Step2DEquiv_apply_hh]
  cases hij with
  | inl hi => exact sum_d4_bilin_high_left d4High α β γ i j hi
  | inr hj => exact sum_d4_bilin_high_right d4High α β γ i j hj

/-- Concrete `L = 2` (`Fin 4`) witness evaluating `DaubechiesD4.d4Transform1D 2` on
`x = (1, 3, 5, 7)`: `c_{-1} = 8`, `c_{0, 0} = -2√3`, `c_{1, 0} = 0`, and `c_{1, 1} = -2√2`. -/
theorem d4Transform1D_two_witness :
    let x : EuclideanSpace ℝ (Fin (2 ^ 2)) := WithLp.toLp 2 ![1, 3, 5, 7]
    d4Transform1D 2 x none = 8 ∧
      d4Transform1D 2 x (some ⟨0, 0⟩) = -2 * Real.sqrt 3 ∧
      d4Transform1D 2 x (some ⟨1, 0⟩) = 0 ∧
      d4Transform1D 2 x (some ⟨1, 1⟩) = -2 * Real.sqrt 2 := by
  intro x
  have hs2 := sqrt_two_ne_zero; have hsq2 := sq_sqrt_two
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [d4Transform1D_apply_none_eq_sum]
    have hsum : ∑ i : Fin (2 ^ 2), x i = 16 := by simp [x, Fin.sum_univ_four]; norm_num
    have h4 : Real.sqrt ((2 ^ 2 : ℕ) : ℝ) = 2 := by
      rw [show ((2 ^ 2 : ℕ) : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [hsum, h4]; norm_num
  · have hstep := d4Transform1D_succ_apply_castSucc (L := 1) x 0 0
    have hidx : (some ⟨(0 : Fin 1).castSucc, (0 : Fin (2 ^ 0))⟩ :
        DiscreteHaar.HaarIndex1D 2) = some ⟨0, 0⟩ := rfl
    rw [← hidx, hstep, d4Transform1D_one_apply_detail]
    simp only [d4CoarseStep_apply, Fin.sum_univ_four, x]
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, d4Low_zero, d4Low_one, d4Low_two,
      d4Low_three]
    norm_num; field_simp [hs2]; rw [hsq2]; ring
  · have hstep := d4Transform1D_succ_apply_last (L := 1) x 0
    have hidx : (some ⟨Fin.last 1, (0 : Fin (2 ^ 1))⟩ :
        DiscreteHaar.HaarIndex1D 2) = some ⟨1, 0⟩ := rfl
    rw [← hidx, hstep]; simp only [Fin.sum_univ_four, x]
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, d4High_zero, d4High_one, d4High_two,
      d4High_three]
    norm_num; ring
  · have hstep := d4Transform1D_succ_apply_last (L := 1) x 1
    have hidx : (some ⟨Fin.last 1, (1 : Fin (2 ^ 1))⟩ :
        DiscreteHaar.HaarIndex1D 2) = some ⟨1, 1⟩ := rfl
    rw [← hidx, hstep]; simp only [Fin.sum_univ_four, x]
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, d4High_zero, d4High_one, d4High_two,
      d4High_three]
    norm_num; field_simp [hs2]; nlinarith

/-- Concrete `L = 1` (`Fin 2 × Fin 2`) witness evaluating `DaubechiesD4.d4Transform2D 1` on
`[[1, 2], [3, 4]]`: `ll = 5`, `lh = -1`, `hl = -2`, and `hh = 0`. -/
theorem d4Transform2D_one_witness :
    let x : EuclideanSpace ℝ (Fin (2 ^ 1) × Fin (2 ^ 1)) :=
      WithLp.toLp 2 fun p ↦
        if p.1 = 0 then (if p.2 = 0 then 1 else 2) else (if p.2 = 0 then 3 else 4)
    d4Transform2D 1 x none = 5 ∧
      d4Transform2D 1 x (some ⟨0, .lh, 0, 0⟩) = -1 ∧
      d4Transform2D 1 x (some ⟨0, .hl, 0, 0⟩) = -2 ∧
      d4Transform2D 1 x (some ⟨0, .hh, 0, 0⟩) = 0 := by
  intro x; rw [d4Transform2D_one_eq_haarTransform2D]; exact DiscreteHaar.haarTransform2D_one_witness

/-- Concrete periodic linear-ramp witness on `Fin 4` (`n = 2`): interior detail `c₀ = 0` while
periodic wrap across the boundary yields nonzero detail `c₁ = -2√2 ≠ 0`. -/
theorem d4StepEquiv_linear_periodic_witness :
    let x : EuclideanSpace ℝ (Fin (2 * 2)) := WithLp.toLp 2 fun i ↦ 1 + 2 * (i.1 : ℝ)
    d4StepEquiv 2 x (Sum.inr 0) = 0 ∧ d4StepEquiv 2 x (Sum.inr 1) = -2 * Real.sqrt 2 := by
  intro x; refine ⟨d4StepEquiv_linear_interior_detail_eq_zero 2 1 2 0 (by decide), ?_⟩
  have hs2 := sqrt_two_ne_zero; have hsq2 := sq_sqrt_two
  simp only [d4StepEquiv_apply_inr, Fin.sum_univ_four, x]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, d4High_zero, d4High_one, d4High_two,
    d4High_three]
  norm_num; field_simp [hs2]; nlinarith

/-- Sharpness of having exactly two vanishing moments: the second moment of `DaubechiesD4.d4High`
is nonzero (`∑ m, m ^ 2 * d4High m ≠ 0`). -/
theorem d4High_second_moment_ne_zero : ∑ m : Fin 4, (m.1 : ℝ) ^ 2 * d4High m ≠ 0 := by
  have hs3 : (0 : ℝ) < Real.sqrt 3 := by positivity
  have hs2 : (0 : ℝ) < Real.sqrt 2 := by positivity
  have hval : ∑ m : Fin 4, (m.1 : ℝ) ^ 2 * d4High m = -(Real.sqrt 3 / Real.sqrt 2) := by
    rw [Fin.sum_univ_four]
    have h0 : ((0 : Fin 4) : ℕ) = 0 := rfl; have h1 : ((1 : Fin 4) : ℕ) = 1 := rfl
    have h2 : ((2 : Fin 4) : ℕ) = 2 := rfl; have h3 : ((3 : Fin 4) : ℕ) = 3 := rfl
    simp_rw [h0, h1, h2, h3]
    simp only [d4High_zero, d4High_one, d4High_two, d4High_three]; norm_num; ring
  rw [hval]; exact neg_ne_zero.mpr (div_ne_zero hs3.ne' hs2.ne')

/-- Normalization sharpness: omitting the `1 / (4√2)` factor from the D4 filter taps breaks
Euclidean isometry. -/
theorem unnormalized_d4_not_isometry :
    let f : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 2 ⊕ Fin 2) :=
      fun x ↦ WithLp.toLp 2 <| Sum.elim
        (fun j ↦ (1 + Real.sqrt 3) * x ⟨(2 * j.1) % 4, by omega⟩ +
          (3 + Real.sqrt 3) * x ⟨(2 * j.1 + 1) % 4, by omega⟩ +
          (3 - Real.sqrt 3) * x ⟨(2 * j.1 + 2) % 4, by omega⟩ +
          (1 - Real.sqrt 3) * x ⟨(2 * j.1 + 3) % 4, by omega⟩)
        (fun j ↦ (1 - Real.sqrt 3) * x ⟨(2 * j.1) % 4, by omega⟩ -
          (3 - Real.sqrt 3) * x ⟨(2 * j.1 + 1) % 4, by omega⟩ +
          (3 + Real.sqrt 3) * x ⟨(2 * j.1 + 2) % 4, by omega⟩ -
          (1 + Real.sqrt 3) * x ⟨(2 * j.1 + 3) % 4, by omega⟩)
    ∃ x : EuclideanSpace ℝ (Fin 4), ‖f x‖ ^ 2 ≠ ‖x‖ ^ 2 := by
  intro f; refine ⟨WithLp.toLp 2 ![1, 0, 0, 0], ?_⟩
  have hsq3 := sq_sqrt_three
  simp only [f, EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type, Fin.sum_univ_two,
    Fin.sum_univ_four, Sum.elim_inl, Sum.elim_inr, Real.norm_eq_abs, sq_abs]
  norm_num; nlinarith

end Witnesses

end DaubechiesD4
