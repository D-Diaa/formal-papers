module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Matrix.Block
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.LinearAlgebra.Matrix.Trace

import Mathlib.Analysis.Complex.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Doubled Unitary Seesaw Unfolding and Skew-Doubled Hermitian Polarizations

This module formalizes under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`)
the algebraic and combinatorial foundations of the unitary doubling seesaw identity:

* **Siegel–Weil critical-point arithmetic**: real and complex evaluation points
  `s₀ = (m - n) / 2`, Witt-step shifts, and the partition of `n ≤ m` into boundary (`m < 2n`)
  and stable (`2n ≤ m`) Siegel–Weil regimes.
* **Skew-doubled Hermitian spaces**: sesquilinear pairings `hermitianPair` and
  `doubledPairing` for a Hermitian Gram matrix `G : Matrix ι ι R` (`G.IsHermitian`) over a
  commutative star ring `R`, the `2n × 2n` block Gram matrix `doubledBlockGram G`, trace,
  determinant, and nondegeneracy.
* **Maximal isotropic polarizations**: diagonal and anti-diagonal embeddings `diagIsotropic` and
  `antiDiagIsotropic`, polarized projections `diagProj` and `antiDiagProj`, hyperbolic Witt
  reconstruction, and Lagrangian maximality `(V^Δ)^⊥ = V^Δ`.
* **Isometric seesaw embeddings**: `IsUnitaryOnForm G`, the block embedding `seesawBlockOp`,
  product action `seesawVecAct`, and the Kudla–Rallis diagonal stabilizer characterizations
  for `V^Δ` and `V^∇`.
* **Weil-oscillator Fubini–Seesaw unfolding**: `SeesawOscillatorKernel`, tensor factorization
  `doubledOscillator`, theta inner product `oscillatorThetaInner`, sesquilinearity, and exact
  finite unfolding into `seesawDoubledKernel`.

## References

* W. T. Gan, Y. Qiu, and S. Takeda, *The regularized Siegel–Weil formula (the second term
  identity) and the Rallis inner product formula*, Invent. Math. **198** (2014), 739–831.
* I. I. Piatetski-Shapiro and S. Rallis, *L-functions for the classical groups*, in *Explicit
  Constructions of Automorphic L-Functions*, Lecture Notes in Math. **1254**, Springer, 1987.
* S. Rallis, *Injectivity properties of liftings associated to Weil representations*, Compos.
  Math. **52** (1984), 139–169.
-/

public section

open scoped BigOperators Matrix

namespace PaperLib.NumberTheory.Automorphic

/-! ## Critical Siegel–Weil Evaluation Point `s₀ = (m - n) / 2` -/

/-- Real critical Siegel–Weil evaluation point `s₀ = (m - n) / 2` associated with a rank-`n`
Hermitian space `V` and an `m`-dimensional Witt-tower target `W`. -/
@[expose] noncomputable def siegelWeilCriticalPoint (m n : ℕ) : ℝ :=
  ((m : ℝ) - (n : ℝ)) / 2

/-- Complex critical Siegel–Weil evaluation point `s₀ = (m - n) / 2 ∈ ℂ`. -/
@[expose] noncomputable def siegelWeilCriticalPointComplex (m n : ℕ) : ℂ :=
  ((m : ℂ) - (n : ℂ)) / 2

/-- Equal-rank boundary critical point (`m = n`): `s₀ = 0`. -/
@[scoped simp]
theorem siegelWeilCriticalPoint_self (n : ℕ) :
    siegelWeilCriticalPoint n n = 0 := by
  unfold siegelWeilCriticalPoint
  ring

/-- Near-boundary critical point (`m = n + 1`): `s₀ = 1 / 2`. -/
@[scoped simp]
theorem siegelWeilCriticalPoint_succ (n : ℕ) :
    siegelWeilCriticalPoint (n + 1) n = 1 / 2 := by
  unfold siegelWeilCriticalPoint
  push_cast
  ring

/-- Complex cast of `siegelWeilCriticalPoint m n` agrees with
`siegelWeilCriticalPointComplex m n`. -/
@[scoped simp]
theorem ofReal_siegelWeilCriticalPoint (m n : ℕ) :
    (siegelWeilCriticalPoint m n : ℂ) = siegelWeilCriticalPointComplex m n := by
  unfold siegelWeilCriticalPoint siegelWeilCriticalPointComplex
  push_cast
  ring

/-- Nonnegativity of `s₀ = (m - n) / 2` throughout the range `n ≤ m`. -/
theorem siegelWeilCriticalPoint_nonneg {m n : ℕ} (hmn : n ≤ m) :
    0 ≤ siegelWeilCriticalPoint m n := by
  unfold siegelWeilCriticalPoint
  have hcast : (n : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hmn
  linarith

/-! ## Range Arithmetic, Witt-Step Shifts, and Boundary vs. Stable Regimes -/

/-- Boundary Siegel–Weil regime `n ≤ m < 2 * n` (`0 ≤ s₀ < n / 2`). -/
@[expose] def IsBoundarySiegelWeilRange (m n : ℕ) : Prop :=
  n ≤ m ∧ m < 2 * n

/-- Weil absolute convergence / stable Siegel–Weil regime `2 * n ≤ m` (`n / 2 ≤ s₀`). -/
@[expose] def IsStableSiegelWeilRange (m n : ℕ) : Prop :=
  2 * n ≤ m

/-- Doubling `siegelWeilCriticalPoint m n` recovers the signed rank difference `m - n`. -/
theorem two_mul_siegelWeilCriticalPoint (m n : ℕ) :
    2 * siegelWeilCriticalPoint m n = (m : ℝ) - (n : ℝ) := by
  unfold siegelWeilCriticalPoint
  ring

/-- Adding one hyperbolic plane `W_m → W_{m+2}` shifts `siegelWeilCriticalPoint` by `+1`. -/
@[scoped simp]
theorem siegelWeilCriticalPoint_add_two (m n : ℕ) :
    siegelWeilCriticalPoint (m + 2) n = siegelWeilCriticalPoint m n + 1 := by
  unfold siegelWeilCriticalPoint
  push_cast
  ring

/-- Adding `k` hyperbolic planes `W_m → W_{m + 2k}` shifts `s₀` by `+k`. -/
theorem siegelWeilCriticalPoint_add_two_mul (m n k : ℕ) :
    siegelWeilCriticalPoint (m + 2 * k) n = siegelWeilCriticalPoint m n + (k : ℝ) := by
  unfold siegelWeilCriticalPoint
  push_cast
  ring

/-- Descending by `k` hyperbolic planes `W_m → W_{m - 2k}` (`2 * k ≤ m`) shifts `s₀` by `-k`. -/
theorem siegelWeilCriticalPoint_sub_two_mul {m n k : ℕ} (hk : 2 * k ≤ m) :
    siegelWeilCriticalPoint (m - 2 * k) n = siegelWeilCriticalPoint m n - (k : ℝ) := by
  unfold siegelWeilCriticalPoint
  rw [Nat.cast_sub hk]
  push_cast
  ring

/-- Half-integer shift identity `s₀ + 1 / 2 = (m - n + 1) / 2` for the doubled `L`-factor. -/
theorem siegelWeilCriticalPoint_add_half (m n : ℕ) :
    siegelWeilCriticalPoint m n + 1 / 2 = ((m : ℝ) - (n : ℝ) + 1) / 2 := by
  unfold siegelWeilCriticalPoint
  ring

/-- Complex half-integer shift identity `s₀ + 1 / 2 = (m - n + 1) / 2` in `ℂ`. -/
theorem siegelWeilCriticalPointComplex_add_half (m n : ℕ) :
    siegelWeilCriticalPointComplex m n + 1 / 2 = ((m : ℂ) - (n : ℂ) + 1) / 2 := by
  unfold siegelWeilCriticalPointComplex
  ring

/-- Real part of `siegelWeilCriticalPointComplex m n` equals `siegelWeilCriticalPoint m n`. -/
@[scoped simp]
theorem re_siegelWeilCriticalPointComplex (m n : ℕ) :
    (siegelWeilCriticalPointComplex m n).re = siegelWeilCriticalPoint m n := by
  rw [← ofReal_siegelWeilCriticalPoint]
  exact Complex.ofReal_re (siegelWeilCriticalPoint m n)

/-- Imaginary part of `siegelWeilCriticalPointComplex m n` vanishes identically. -/
@[scoped simp]
theorem im_siegelWeilCriticalPointComplex (m n : ℕ) :
    (siegelWeilCriticalPointComplex m n).im = 0 := by
  rw [← ofReal_siegelWeilCriticalPoint]
  exact Complex.ofReal_im (siegelWeilCriticalPoint m n)

/-- Monotonicity of `siegelWeilCriticalPoint m n` in the Witt-tower dimension `m`. -/
theorem siegelWeilCriticalPoint_mono {m₁ m₂ n : ℕ} (hm : m₁ ≤ m₂) :
    siegelWeilCriticalPoint m₁ n ≤ siegelWeilCriticalPoint m₂ n := by
  unfold siegelWeilCriticalPoint
  have hcast : (m₁ : ℝ) ≤ (m₂ : ℝ) := Nat.cast_le.mpr hm
  linarith

/-- The critical point `s₀ = (m - n) / 2` vanishes if and only if `m = n`. -/
theorem siegelWeilCriticalPoint_eq_zero_iff {m n : ℕ} :
    siegelWeilCriticalPoint m n = 0 ↔ m = n := by
  constructor
  · intro h
    unfold siegelWeilCriticalPoint at h
    have heq : (m : ℝ) = (n : ℝ) := by linarith
    exact Nat.cast_injective heq
  · intro h
    subst h
    exact siegelWeilCriticalPoint_self m

/-- In `IsBoundarySiegelWeilRange m n`, the critical point satisfies `0 ≤ s₀ < n / 2`. -/
theorem siegelWeilCriticalPoint_boundary_bounds {m n : ℕ} (hb : IsBoundarySiegelWeilRange m n) :
    0 ≤ siegelWeilCriticalPoint m n ∧ siegelWeilCriticalPoint m n < (n : ℝ) / 2 := by
  rcases hb with ⟨hnm, hm2n⟩
  refine ⟨siegelWeilCriticalPoint_nonneg hnm, ?_⟩
  unfold siegelWeilCriticalPoint
  have hcast : (m : ℝ) < (2 * n : ℕ) := Nat.cast_lt.mpr hm2n
  push_cast at hcast
  linarith

/-- In `IsStableSiegelWeilRange m n`, the critical point satisfies `n / 2 ≤ s₀`. -/
theorem siegelWeilCriticalPoint_stable_bounds {m n : ℕ} (hs : IsStableSiegelWeilRange m n) :
    (n : ℝ) / 2 ≤ siegelWeilCriticalPoint m n := by
  have hm_cast : ((2 * n : ℕ) : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hs
  push_cast at hm_cast
  unfold siegelWeilCriticalPoint
  linarith

/-- Exhaustive dichotomy of `n ≤ m` into the boundary regime or the stable Weil regime. -/
theorem boundary_or_stable_of_le {m n : ℕ} (hmn : n ≤ m) :
    IsBoundarySiegelWeilRange m n ∨ IsStableSiegelWeilRange m n := by
  by_cases h : m < 2 * n
  · exact Or.inl ⟨hmn, h⟩
  · exact Or.inr (Nat.not_lt.mp h)

/-! ## Sesquilinear Algebra, Block Gram Matrix, and Nondegeneracy -/

section SesquilinearAlgebra

/-- Explicit block Gram matrix `diag(G, -G)` of `V ⊕ (-V)`. -/
@[expose] def doubledBlockGram {ι α : Type*} [Zero α] [Neg α] (G : Matrix ι ι α) :
    Matrix (ι ⊕ ι) (ι ⊕ ι) α :=
  Matrix.fromBlocks G 0 0 (-G)

/-- Under `G.IsHermitian`, `doubledBlockGram G` is Hermitian (`Matrix.IsHermitian`). -/
theorem isHermitian_doubledBlockGram {ι R : Type*} [Ring R] [StarRing R]
    {G : Matrix ι ι R} (hG : G.IsHermitian) :
    (doubledBlockGram G).IsHermitian :=
  Matrix.IsHermitian.fromBlocks hG (by simp) hG.neg

/-- The trace of `doubledBlockGram G` vanishes identically for any matrix `G`. -/
@[scoped simp]
theorem trace_doubledBlockGram {ι R : Type*} [Fintype ι] [Ring R] (G : Matrix ι ι R) :
    Matrix.trace (doubledBlockGram G) = 0 := by
  unfold doubledBlockGram Matrix.trace Matrix.diag
  rw [Fintype.sum_sum_type]
  simp [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₂₂]

/-- Block determinant identity `det (doubledBlockGram G) = (-1)^(card ι) * (det G)^2`. -/
theorem det_doubledBlockGram {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    (G : Matrix ι ι R) :
    Matrix.det (doubledBlockGram G) = (-1 : R) ^ Fintype.card ι * Matrix.det G ^ 2 := by
  unfold doubledBlockGram
  rw [Matrix.det_fromBlocks_zero₂₁, Matrix.det_neg]
  ring

/-- Invertibility of `det G` transfers to `det (doubledBlockGram G)`. -/
theorem isUnit_det_doubledBlockGram {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    {G : Matrix ι ι R} (hdet : IsUnit G.det) :
    IsUnit (Matrix.det (doubledBlockGram G)) := by
  rw [det_doubledBlockGram]
  exact IsUnit.mul (IsUnit.pow _ isUnit_one.neg) (hdet.pow 2)

variable {ι R : Type*} [Fintype ι] [CommRing R] [StarRing R]

/-- Sesquilinear Hermitian pairing `⟨v₁, v₂⟩_G = star v₁ ⬝ᵥ (G *ᵥ v₂)` on `ι → R`
(conjugate-linear in `v₁`, `R`-linear in `v₂`). -/
@[expose] def hermitianPair (G : Matrix ι ι R) (v₁ v₂ : ι → R) : R :=
  star v₁ ⬝ᵥ G.mulVec v₂

/-- Skew-doubled pairing `⟨(u₁, w₁), (u₂, w₂)⟩_{V ⊕ (-V)} = ⟨u₁, u₂⟩_G - ⟨w₁, w₂⟩_G` on
`(ι → R) × (ι → R)`. -/
@[expose] def doubledPairing (G : Matrix ι ι R) (x y : (ι → R) × (ι → R)) : R :=
  hermitianPair G x.1 y.1 - hermitianPair G x.2 y.2

/-- Explicit double-sum formula `⟨v₁, v₂⟩_G = ∑ i, ∑ j, star (v₁ i) * G i j * v₂ j`. -/
theorem hermitianPair_eq_sum (G : Matrix ι ι R) (v₁ v₂ : ι → R) :
    hermitianPair G v₁ v₂ = ∑ i : ι, ∑ j : ι, star (v₁ i) * G i j * v₂ j := by
  unfold hermitianPair dotProduct Matrix.mulVec
  apply Finset.sum_congr rfl
  intro i _
  unfold dotProduct
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  dsimp only [Pi.star_apply]
  ring

/-- Right additivity of `hermitianPair`. -/
theorem hermitianPair_add_right (G : Matrix ι ι R) (v₁ v₂ v₃ : ι → R) :
    hermitianPair G v₁ (v₂ + v₃) = hermitianPair G v₁ v₂ + hermitianPair G v₁ v₃ := by
  simp only [hermitianPair, Matrix.mulVec_add, dotProduct_add]

/-- Right `R`-linearity of `hermitianPair`. -/
theorem hermitianPair_smul_right (G : Matrix ι ι R) (c : R) (v₁ v₂ : ι → R) :
    hermitianPair G v₁ (c • v₂) = c * hermitianPair G v₁ v₂ := by
  simp only [hermitianPair, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]

/-- Right zero annihilation of `hermitianPair`. -/
@[scoped simp]
theorem hermitianPair_zero_right (G : Matrix ι ι R) (v : ι → R) :
    hermitianPair G v 0 = 0 := by
  simp only [hermitianPair, Matrix.mulVec_zero, dotProduct_zero]

/-- Left additivity of `hermitianPair`. -/
theorem hermitianPair_add_left (G : Matrix ι ι R) (v₁ v₂ v₃ : ι → R) :
    hermitianPair G (v₁ + v₂) v₃ = hermitianPair G v₁ v₃ + hermitianPair G v₂ v₃ := by
  simp only [hermitianPair, star_add, add_dotProduct]

/-- Left conjugate-linearity of `hermitianPair`. -/
theorem hermitianPair_smul_left (G : Matrix ι ι R) (c : R) (v₁ v₂ : ι → R) :
    hermitianPair G (c • v₁) v₂ = star c * hermitianPair G v₁ v₂ := by
  simp only [hermitianPair, star_smul, smul_dotProduct, smul_eq_mul]

/-- Left zero annihilation of `hermitianPair`. -/
@[scoped simp]
theorem hermitianPair_zero_left (G : Matrix ι ι R) (v : ι → R) :
    hermitianPair G 0 v = 0 := by
  simp only [hermitianPair, star_zero, zero_dotProduct]

/-- Conjugate symmetry `star ⟨v₁, v₂⟩_G = ⟨v₂, v₁⟩_G` for a Hermitian matrix `G.IsHermitian`. -/
theorem hermitianPair_conj_symm {G : Matrix ι ι R} (hG : G.IsHermitian) (v₁ v₂ : ι → R) :
    star (hermitianPair G v₁ v₂) = hermitianPair G v₂ v₁ := by
  rw [hermitianPair_eq_sum, hermitianPair_eq_sum, star_sum]
  have hstep :
      (∑ i : ι, star (∑ j : ι, star (v₁ i) * G i j * v₂ j)) =
        ∑ i : ι, ∑ j : ι, star (v₂ j) * G j i * v₁ i := by
    apply Finset.sum_congr rfl
    intro i _
    rw [star_sum]
    apply Finset.sum_congr rfl
    intro j _
    have hgram : star (G i j) = G j i := by
      have hct : G.conjTranspose j i = G j i := by rw [hG.eq]
      exact hct
    simp only [star_mul, star_star, hgram]
    ring
  rw [hstep]
  exact Finset.sum_comm

/-- Diagonal norms `⟨v, v⟩_G` are self-adjoint (`star x = x`) under `G.IsHermitian`. -/
theorem hermitianPair_self_isSelfAdjoint {G : Matrix ι ι R} (hG : G.IsHermitian) (v : ι → R) :
    IsSelfAdjoint (hermitianPair G v v) :=
  hermitianPair_conj_symm hG v v

/-- Right additivity of `doubledPairing` on `V ⊕ (-V)`. -/
theorem doubledPairing_add_right (G : Matrix ι ι R) (x y₁ y₂ : (ι → R) × (ι → R)) :
    doubledPairing G x (y₁ + y₂) = doubledPairing G x y₁ + doubledPairing G x y₂ := by
  unfold doubledPairing
  change hermitianPair G x.1 (y₁.1 + y₂.1) - hermitianPair G x.2 (y₁.2 + y₂.2) = _
  rw [hermitianPair_add_right, hermitianPair_add_right]
  ring

/-- Right `R`-linearity of `doubledPairing` on `V ⊕ (-V)`. -/
theorem doubledPairing_smul_right (G : Matrix ι ι R) (c : R) (x y : (ι → R) × (ι → R)) :
    doubledPairing G x (c • y) = c * doubledPairing G x y := by
  unfold doubledPairing
  change hermitianPair G x.1 (c • y.1) - hermitianPair G x.2 (c • y.2) = _
  rw [hermitianPair_smul_right, hermitianPair_smul_right]
  ring

/-- Left additivity of `doubledPairing` on `V ⊕ (-V)`. -/
theorem doubledPairing_add_left (G : Matrix ι ι R) (x₁ x₂ y : (ι → R) × (ι → R)) :
    doubledPairing G (x₁ + x₂) y = doubledPairing G x₁ y + doubledPairing G x₂ y := by
  unfold doubledPairing
  change hermitianPair G (x₁.1 + x₂.1) y.1 - hermitianPair G (x₁.2 + x₂.2) y.2 = _
  rw [hermitianPair_add_left, hermitianPair_add_left]
  ring

/-- Left conjugate-linearity of `doubledPairing` on `V ⊕ (-V)`. -/
theorem doubledPairing_smul_left (G : Matrix ι ι R) (c : R) (x y : (ι → R) × (ι → R)) :
    doubledPairing G (c • x) y = star c * doubledPairing G x y := by
  unfold doubledPairing
  change hermitianPair G (c • x.1) y.1 - hermitianPair G (c • x.2) y.2 = _
  rw [hermitianPair_smul_left, hermitianPair_smul_left]
  ring

/-- Conjugate symmetry of `doubledPairing` under `G.IsHermitian`. -/
theorem doubledPairing_conj_symm {G : Matrix ι ι R} (hG : G.IsHermitian)
    (x y : (ι → R) × (ι → R)) :
    star (doubledPairing G x y) = doubledPairing G y x := by
  unfold doubledPairing
  rw [star_sub, hermitianPair_conj_symm hG x.1 y.1, hermitianPair_conj_symm hG x.2 y.2]

/-- Self-adjointness of the skew-doubled quadratic norm `⟨x, x⟩_{V ⊕ (-V)}`. -/
theorem doubledPairing_self_isSelfAdjoint {G : Matrix ι ι R} (hG : G.IsHermitian)
    (x : (ι → R) × (ι → R)) :
    IsSelfAdjoint (doubledPairing G x x) :=
  doubledPairing_conj_symm hG x x

/-- Equivalence between `doubledPairing G x y` and matrix sesquilinear evaluation via `Sum.elim`. -/
theorem doubledPairing_eq_doubledBlockGram_dotProduct (G : Matrix ι ι R)
    (x y : (ι → R) × (ι → R)) :
    doubledPairing G x y =
      star (Sum.elim x.1 x.2) ⬝ᵥ (doubledBlockGram G).mulVec (Sum.elim y.1 y.2) := by
  unfold doubledPairing doubledBlockGram
  rw [Matrix.fromBlocks_mulVec]
  unfold dotProduct hermitianPair
  rw [Fintype.sum_sum_type]
  unfold dotProduct
  rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  · apply Finset.sum_congr rfl
    intro i _
    simp
  · apply Finset.sum_congr rfl
    intro i _
    simp [Matrix.neg_mulVec]

/-- Nondegeneracy of `hermitianPair G` when `G.det` is a unit. -/
theorem hermitianPair_eq_zero_forall_right_iff [DecidableEq ι] {G : Matrix ι ι R}
    (hdet : IsUnit G.det) (v : ι → R) :
    (∀ w : ι → R, hermitianPair G v w = 0) ↔ v = 0 := by
  constructor
  · intro hv
    ext i
    have hspec := hv (G⁻¹.mulVec (Pi.single i 1))
    rw [hermitianPair, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv G hdet, Matrix.one_mulVec, dotProduct_single_one] at hspec
    exact star_eq_zero.mp hspec
  · intro hv w
    subst hv
    exact hermitianPair_zero_left G w

end SesquilinearAlgebra

section ComplexImaginary

variable {ι : Type*} [Fintype ι]

/-- Over `ℂ`, diagonal Hermitian norms `⟨v, v⟩_G` are real-valued (`im = 0`). -/
theorem hermitianPair_self_im_eq_zero {G : Matrix ι ι ℂ} (hG : G.IsHermitian) (v : ι → ℂ) :
    (hermitianPair G v v).im = 0 :=
  Complex.conj_eq_iff_im.mp (hermitianPair_conj_symm hG v v)

/-- Over `ℂ`, the skew-doubled quadratic norm `(doubledPairing G x x).im` vanishes. -/
theorem doubledPairing_self_im_eq_zero {G : Matrix ι ι ℂ} (hG : G.IsHermitian)
    (x : (ι → ℂ) × (ι → ℂ)) :
    (doubledPairing G x x).im = 0 :=
  Complex.conj_eq_iff_im.mp (doubledPairing_conj_symm hG x x)

end ComplexImaginary

/-! ## Maximal Isotropic Diagonal/Anti-Diagonal Polarization and Witt Decomposition -/

section Polarization

/-- Diagonal embedding `v ↦ (v, v)` parametrizing the maximal isotropic subspace `V^Δ`. -/
@[expose] def diagIsotropic {ι R : Type*} (v : ι → R) : (ι → R) × (ι → R) := (v, v)

/-- Anti-diagonal embedding `v ↦ (v, -v)` parametrizing the dual isotropic subspace `V^∇`. -/
@[expose] def antiDiagIsotropic {ι R : Type*} [Neg R] (v : ι → R) : (ι → R) × (ι → R) :=
  (v, -v)

/-- Polarized coordinate projection `(x.1 + x.2) / 2` onto `V^Δ`. -/
@[expose] def diagProj {ι E : Type*} [Field E] (x : (ι → E) × (ι → E)) : ι → E :=
  (x.1 + x.2) / 2

/-- Polarized coordinate projection `(x.1 - x.2) / 2` onto `V^∇`. -/
@[expose] def antiDiagProj {ι E : Type*} [Field E] (x : (ι → E) × (ι → E)) : ι → E :=
  (x.1 - x.2) / 2

/-- Transversality `V^Δ ∩ V^∇ = {0}` of the diagonal and anti-diagonal subspaces when
`2 ≠ 0`. -/
theorem diagIsotropic_eq_antiDiagIsotropic_iff {ι E : Type*} [Field E] [NeZero (2 : E)]
    (u w : ι → E) :
    diagIsotropic u = antiDiagIsotropic w ↔ u = 0 ∧ w = 0 := by
  constructor
  · intro h
    have h1 : u = w := congr_arg Prod.fst h
    have h2 : u = -w := congr_arg Prod.snd h
    have hw : w = 0 := by
      ext i
      have hi1 : u i = w i := congr_fun h1 i
      have hi2 : u i = (-w) i := congr_fun h2 i
      dsimp only [Pi.neg_apply] at hi2
      have hsum : (2 : E) * w i = 0 := by
        calc (2 : E) * w i = w i + w i := two_mul (w i)
          _ = u i - (-w i) := by rw [hi1]; ring
          _ = 0 := by rw [← hi2, sub_self]
      exact (mul_eq_zero.mp hsum).resolve_left (NeZero.ne (2 : E))
    rw [h1, hw]
    exact ⟨rfl, rfl⟩
  · rintro ⟨rfl, rfl⟩
    unfold diagIsotropic antiDiagIsotropic
    simp

/-- Total isotropy of the diagonal subspace `V^Δ`: `⟨(v₁, v₁), (v₂, v₂)⟩_{V ⊕ (-V)} = 0`. -/
@[scoped simp]
theorem doubledPairing_diagIsotropic_eq_zero {ι R : Type*} [Fintype ι] [CommRing R] [StarRing R]
    (G : Matrix ι ι R) (v₁ v₂ : ι → R) :
    doubledPairing G (diagIsotropic v₁) (diagIsotropic v₂) = 0 := by
  unfold doubledPairing diagIsotropic
  exact sub_self (hermitianPair G v₁ v₂)

/-- Total isotropy of the anti-diagonal subspace `V^∇`. -/
@[scoped simp]
theorem doubledPairing_antiDiagIsotropic_eq_zero {ι R : Type*} [Fintype ι] [CommRing R]
    [StarRing R] (G : Matrix ι ι R) (v₁ v₂ : ι → R) :
    doubledPairing G (antiDiagIsotropic v₁) (antiDiagIsotropic v₂) = 0 := by
  unfold doubledPairing antiDiagIsotropic
  dsimp only
  simp only [hermitianPair, star_neg, neg_dotProduct, Matrix.mulVec_neg, dotProduct_neg, neg_neg,
    sub_self]

/-- Hyperbolic cross-pairing `⟨(u, u), (w, -w)⟩_{V ⊕ (-V)} = 2 ⟨u, w⟩_G`. -/
theorem doubledPairing_diag_antiDiag {ι R : Type*} [Fintype ι] [CommRing R] [StarRing R]
    (G : Matrix ι ι R) (u w : ι → R) :
    doubledPairing G (diagIsotropic u) (antiDiagIsotropic w) = 2 * hermitianPair G u w := by
  unfold doubledPairing diagIsotropic antiDiagIsotropic
  dsimp only
  simp only [hermitianPair, Matrix.mulVec_neg, dotProduct_neg]
  ring

/-- Dual hyperbolic cross-pairing `⟨(u, -u), (w, w)⟩_{V ⊕ (-V)} = 2 ⟨u, w⟩_G`. -/
theorem doubledPairing_antiDiag_diag {ι R : Type*} [Fintype ι] [CommRing R] [StarRing R]
    (G : Matrix ι ι R) (u w : ι → R) :
    doubledPairing G (antiDiagIsotropic u) (diagIsotropic w) = 2 * hermitianPair G u w := by
  unfold doubledPairing diagIsotropic antiDiagIsotropic
  dsimp only
  simp only [hermitianPair, star_neg, neg_dotProduct]
  ring

/-- Left-inverse law `diagProj (diagIsotropic v) = v`. -/
@[scoped simp]
theorem diagProj_diagIsotropic {ι E : Type*} [Field E] [NeZero (2 : E)] (v : ι → E) :
    diagProj (diagIsotropic v) = v := by
  ext i
  dsimp only [diagProj, diagIsotropic, Pi.add_apply, Pi.div_apply, Pi.ofNat_apply]
  rw [← two_mul, mul_div_cancel_left₀ (v i) (NeZero.ne (2 : E))]

/-- Orthogonality of projections `antiDiagProj (diagIsotropic v) = 0`. -/
@[scoped simp]
theorem antiDiagProj_diagIsotropic {ι E : Type*} [Field E] (v : ι → E) :
    antiDiagProj (diagIsotropic v) = 0 := by
  ext i
  dsimp only [antiDiagProj, diagIsotropic, Pi.sub_apply, Pi.div_apply,
    Pi.ofNat_apply, Pi.zero_apply]
  rw [sub_self, zero_div]

/-- Orthogonality of projections `diagProj (antiDiagIsotropic v) = 0`. -/
@[scoped simp]
theorem diagProj_antiDiagIsotropic {ι E : Type*} [Field E] (v : ι → E) :
    diagProj (antiDiagIsotropic v) = 0 := by
  ext i
  dsimp only [diagProj, antiDiagIsotropic, Pi.add_apply, Pi.neg_apply, Pi.div_apply,
    Pi.ofNat_apply, Pi.zero_apply]
  rw [add_neg_cancel, zero_div]

/-- Left-inverse law `antiDiagProj (antiDiagIsotropic v) = v`. -/
@[scoped simp]
theorem antiDiagProj_antiDiagIsotropic {ι E : Type*} [Field E] [NeZero (2 : E)] (v : ι → E) :
    antiDiagProj (antiDiagIsotropic v) = v := by
  ext i
  dsimp only [antiDiagProj, antiDiagIsotropic, Pi.sub_apply, Pi.neg_apply, Pi.div_apply,
    Pi.ofNat_apply]
  rw [sub_neg_eq_add, ← two_mul, mul_div_cancel_left₀ (v i) (NeZero.ne (2 : E))]

/-- Exact linear Witt hyperbolic reconstruction `V ⊕ (-V) = V^Δ ⊕ V^∇`. -/
theorem diagIsotropic_diagProj_add_antiDiagIsotropic_antiDiagProj {ι E : Type*} [Field E]
    [NeZero (2 : E)] (x : (ι → E) × (ι → E)) :
    diagIsotropic (diagProj x) + antiDiagIsotropic (antiDiagProj x) = x := by
  have h2 : (2 : E) ≠ 0 := NeZero.ne (2 : E)
  unfold diagIsotropic antiDiagIsotropic diagProj antiDiagProj
  ext i
  · dsimp only [Prod.fst_add, Pi.add_apply, Pi.sub_apply, Pi.div_apply, Pi.ofNat_apply]
    field_simp [h2]
    ring
  · dsimp only [Prod.snd_add, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.div_apply,
      Pi.ofNat_apply]
    field_simp [h2]
    ring

/-- Uniqueness characterization of the polarized decomposition `x = (u, u) + (w, -w)`. -/
theorem diagIsotropic_add_antiDiagIsotropic_eq_iff {ι E : Type*} [Field E] [NeZero (2 : E)]
    (x : (ι → E) × (ι → E)) (u w : ι → E) :
    diagIsotropic u + antiDiagIsotropic w = x ↔ u = diagProj x ∧ w = antiDiagProj x := by
  have h2 : (2 : E) ≠ 0 := NeZero.ne (2 : E)
  constructor
  · intro h
    rw [← h]
    unfold diagProj antiDiagProj diagIsotropic antiDiagIsotropic
    constructor
    · ext i
      dsimp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, Pi.neg_apply, Pi.div_apply,
        Pi.ofNat_apply]
      field_simp [h2]
      ring
    · ext i
      dsimp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, Pi.sub_apply, Pi.neg_apply,
        Pi.div_apply, Pi.ofNat_apply]
      field_simp [h2]
      ring
  · rintro ⟨rfl, rfl⟩
    exact diagIsotropic_diagProj_add_antiDiagIsotropic_antiDiagProj x

/-- Polarized hyperbolic expansion of `doubledPairing G x y` via `diagProj` and `antiDiagProj`. -/
theorem doubledPairing_eq_polarized_hyperbolic {ι E : Type*} [Fintype ι] [Field E] [StarRing E]
    [NeZero (2 : E)] (G : Matrix ι ι E) (x y : (ι → E) × (ι → E)) :
    doubledPairing G x y =
      2 * hermitianPair G (diagProj x) (antiDiagProj y) +
        2 * hermitianPair G (antiDiagProj x) (diagProj y) := by
  conv_lhs =>
    rw [← diagIsotropic_diagProj_add_antiDiagIsotropic_antiDiagProj x]
    rw [← diagIsotropic_diagProj_add_antiDiagIsotropic_antiDiagProj y]
  rw [doubledPairing_add_left, doubledPairing_add_right, doubledPairing_add_right]
  rw [doubledPairing_diagIsotropic_eq_zero, doubledPairing_antiDiagIsotropic_eq_zero]
  rw [doubledPairing_diag_antiDiag, doubledPairing_antiDiag_diag]
  ring

/-- Maximal isotropy `(V^Δ)^⊥ = V^Δ` for a nonsingular Hermitian form `G`. -/
theorem doubledPairing_ortho_diagIsotropic_iff {ι E : Type*} [Fintype ι] [DecidableEq ι]
    [Field E] [StarRing E] [NeZero (2 : E)] {G : Matrix ι ι E} (hG : G.IsHermitian)
    (hdet : G.det ≠ 0) (x : (ι → E) × (ι → E)) :
    (∀ u : ι → E, doubledPairing G (diagIsotropic u) x = 0) ↔
      x = diagIsotropic (diagProj x) := by
  constructor
  · intro hortho
    have hanti : antiDiagProj x = 0 := by
      have hall_right : ∀ u : ι → E, hermitianPair G (antiDiagProj x) u = 0 := by
        intro u
        have hu := hortho u
        rw [doubledPairing_eq_polarized_hyperbolic, diagProj_diagIsotropic,
          antiDiagProj_diagIsotropic, hermitianPair_zero_left] at hu
        have hleft : hermitianPair G u (antiDiagProj x) = 0 := by
          have hmul : (2 : E) * hermitianPair G u (antiDiagProj x) = 0 := by
            simpa [mul_zero, zero_add] using hu
          exact (mul_eq_zero.mp hmul).resolve_left (NeZero.ne (2 : E))
        rw [← hermitianPair_conj_symm hG u (antiDiagProj x), hleft, star_zero]
      exact (hermitianPair_eq_zero_forall_right_iff (isUnit_iff_ne_zero.mpr hdet)
        (antiDiagProj x)).mp hall_right
    have hrec := diagIsotropic_diagProj_add_antiDiagIsotropic_antiDiagProj x
    have haz : antiDiagIsotropic (0 : ι → E) = 0 := by
      unfold antiDiagIsotropic
      simp
    rw [hanti, haz, add_zero] at hrec
    exact hrec.symm
  · intro hx u
    rw [hx]
    exact doubledPairing_diagIsotropic_eq_zero G u (diagProj x)

end Polarization

/-! ## Isometric Seesaw Embedding `U(V) × U(-V) ↪ U(V ⊕ (-V))` and Diagonal Stabilizer -/

section SeesawEmbedding

/-- Block-diagonal seesaw operator `diag(g₁, g₂)` for `U(V) × U(-V) ↪ U(V ⊕ (-V))`. -/
@[expose] def seesawBlockOp {ι α : Type*} [Zero α] (g₁ g₂ : Matrix ι ι α) :
    Matrix (ι ⊕ ι) (ι ⊕ ι) α :=
  Matrix.fromBlocks g₁ 0 0 g₂

/-- Product action `(g₁ *ᵥ x.1, g₂ *ᵥ x.2)` of `U(V) × U(-V)` on `V ⊕ (-V)`. -/
@[expose] def seesawVecAct {ι α : Type*} [Fintype ι] [NonUnitalNonAssocSemiring α]
    (g₁ g₂ : Matrix ι ι α) (x : (ι → α) × (ι → α)) : (ι → α) × (ι → α) :=
  (g₁.mulVec x.1, g₂.mulVec x.2)

/-- Identity law `seesawBlockOp 1 1 = 1`. -/
@[scoped simp]
theorem seesawBlockOp_one (ι α : Type*) [DecidableEq ι] [Zero α] [One α] :
    seesawBlockOp (1 : Matrix ι ι α) 1 = 1 :=
  Matrix.fromBlocks_one

/-- Multiplicativity of `seesawBlockOp` on block pairs `(g₁, g₂)` and `(h₁, h₂)`. -/
theorem seesawBlockOp_mul {ι α : Type*} [Fintype ι] [NonUnitalNonAssocSemiring α]
    (g₁ g₂ h₁ h₂ : Matrix ι ι α) :
    seesawBlockOp (g₁ * h₁) (g₂ * h₂) = seesawBlockOp g₁ g₂ * seesawBlockOp h₁ h₂ := by
  unfold seesawBlockOp
  rw [Matrix.fromBlocks_multiply]
  simp

/-- Determinant factorization `det (seesawBlockOp g₁ g₂) = det g₁ * det g₂`. -/
theorem det_seesawBlockOp {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    (g₁ g₂ : Matrix ι ι R) :
    Matrix.det (seesawBlockOp g₁ g₂) = Matrix.det g₁ * Matrix.det g₂ :=
  Matrix.det_fromBlocks_zero₂₁ g₁ 0 g₂

/-- Diagonal seesaw elements `(g, g)` equivariantly preserve `diagIsotropic`. -/
@[scoped simp]
theorem seesawVecAct_diag_diagIsotropic {ι α : Type*} [Fintype ι]
    [NonUnitalNonAssocSemiring α] (g : Matrix ι ι α) (v : ι → α) :
    seesawVecAct g g (diagIsotropic v) = diagIsotropic (g.mulVec v) :=
  rfl

/-- Diagonal seesaw elements `(g, g)` equivariantly preserve `antiDiagIsotropic`. -/
@[scoped simp]
theorem seesawVecAct_diag_antiDiagIsotropic {ι R : Type*} [Fintype ι] [Ring R]
    (g : Matrix ι ι R) (v : ι → R) :
    seesawVecAct g g (antiDiagIsotropic v) = antiDiagIsotropic (g.mulVec v) := by
  simp only [seesawVecAct, antiDiagIsotropic, Matrix.mulVec_neg]

/-- Kudla–Rallis diagonal seesaw stabilizer theorem: `(g₁, g₂)` stabilizes `V^Δ` iff `g₁ = g₂`. -/
theorem seesaw_preserves_diagIsotropic_iff {ι R : Type*} [Fintype ι] [Semiring R]
    (g₁ g₂ : Matrix ι ι R) :
    (∀ v : ι → R, ∃ u : ι → R,
      seesawVecAct g₁ g₂ (diagIsotropic v) = diagIsotropic u) ↔ g₁ = g₂ := by
  classical
  constructor
  · intro hstab
    ext i j
    rcases hstab (Pi.single j 1) with ⟨u, hu⟩
    have h1 : g₁.mulVec (Pi.single j 1) = u := congr_arg Prod.fst hu
    have h2 : g₂.mulVec (Pi.single j 1) = u := congr_arg Prod.snd hu
    have heq : g₁.mulVec (Pi.single j 1) i = g₂.mulVec (Pi.single j 1) i := by rw [h1, h2]
    simpa [Matrix.mulVec_single_one] using heq
  · intro h v
    subst h
    exact ⟨g₁.mulVec v, rfl⟩

/-- Dual stabilizer theorem: `(g₁, g₂)` stabilizes `V^∇` iff `g₁ = g₂`. -/
theorem seesaw_preserves_antiDiagIsotropic_iff {ι R : Type*} [Fintype ι] [Ring R]
    (g₁ g₂ : Matrix ι ι R) :
    (∀ v : ι → R, ∃ u : ι → R,
      seesawVecAct g₁ g₂ (antiDiagIsotropic v) = antiDiagIsotropic u) ↔ g₁ = g₂ := by
  classical
  constructor
  · intro hstab
    ext i j
    rcases hstab (Pi.single j 1) with ⟨u, hu⟩
    have h1 : g₁.mulVec (Pi.single j 1) = u := congr_arg Prod.fst hu
    have h2 : g₂.mulVec (-Pi.single j 1) = -u := congr_arg Prod.snd hu
    rw [Matrix.mulVec_neg] at h2
    have h2' : g₂.mulVec (Pi.single j 1) = u := neg_injective h2
    have heq : g₁.mulVec (Pi.single j 1) i = g₂.mulVec (Pi.single j 1) i := by rw [h1, h2']
    simpa [Matrix.mulVec_single_one] using heq
  · intro h v
    subst h
    exact ⟨g₁.mulVec v, seesawVecAct_diag_antiDiagIsotropic g₁ v⟩

section UnitaryForms

variable {ι R : Type*} [Fintype ι] [CommRing R] [StarRing R]

/-- Unitary group membership predicate `gᴴ * G * g = G` with respect to Gram matrix `G`. -/
@[expose] def IsUnitaryOnForm (G g : Matrix ι ι R) : Prop :=
  g.conjTranspose * G * g = G

/-- Identity matrix `1` preserves every Gram matrix `G`. -/
theorem isUnitaryOnForm_one [DecidableEq ι] (G : Matrix ι ι R) : IsUnitaryOnForm G 1 := by
  unfold IsUnitaryOnForm
  rw [Matrix.conjTranspose_one, one_mul, mul_one]

/-- Closure of `IsUnitaryOnForm G` under matrix multiplication. -/
theorem isUnitaryOnForm_mul {G g₁ g₂ : Matrix ι ι R}
    (hg₁ : IsUnitaryOnForm G g₁) (hg₂ : IsUnitaryOnForm G g₂) :
    IsUnitaryOnForm G (g₁ * g₂) := by
  unfold IsUnitaryOnForm at hg₁ hg₂ ⊢
  rw [Matrix.conjTranspose_mul]
  calc
    g₂.conjTranspose * g₁.conjTranspose * G * (g₁ * g₂) =
        g₂.conjTranspose * (g₁.conjTranspose * G * g₁) * g₂ := by
      simp only [Matrix.mul_assoc]
    _ = g₂.conjTranspose * G * g₂ := by rw [hg₁]
    _ = G := hg₂

/-- Unit-modulus determinant `star (det g) * det g = 1` for `IsUnitaryOnForm G g` when
`G.det` is a unit. -/
theorem star_det_mul_det_of_isUnitaryOnForm [DecidableEq ι] {G g : Matrix ι ι R}
    (hdet : IsUnit G.det) (hg : IsUnitaryOnForm G g) :
    star (Matrix.det g) * Matrix.det g = 1 := by
  have hmul := congr_arg Matrix.det hg
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_conjTranspose] at hmul
  have hreg : IsRegular G.det := hdet.isRegular
  have h1 : (star (Matrix.det g) * Matrix.det g) * G.det = 1 * G.det := by
    calc (star (Matrix.det g) * Matrix.det g) * G.det
        = star (Matrix.det g) * G.det * Matrix.det g := by ring
      _ = G.det := hmul
      _ = 1 * G.det := (one_mul G.det).symm
  exact hreg.right h1

/-- Every `g` satisfying `IsUnitaryOnForm G g` with `IsUnit G.det` has `IsUnit g.det`. -/
theorem isUnit_det_of_isUnitaryOnForm [DecidableEq ι] {G g : Matrix ι ι R}
    (hdet : IsUnit G.det) (hg : IsUnitaryOnForm G g) :
    IsUnit (Matrix.det g) :=
  ⟨⟨Matrix.det g, star (Matrix.det g),
      by rw [mul_comm]; exact star_det_mul_det_of_isUnitaryOnForm hdet hg,
      star_det_mul_det_of_isUnitaryOnForm hdet hg⟩, rfl⟩

/-- Isometric preservation of `hermitianPair G` under `g.mulVec` for `IsUnitaryOnForm G g`. -/
theorem hermitianPair_mulVec_unitary {G g : Matrix ι ι R} (hg : IsUnitaryOnForm G g)
    (v₁ v₂ : ι → R) :
    hermitianPair G (g.mulVec v₁) (g.mulVec v₂) = hermitianPair G v₁ v₂ := by
  unfold hermitianPair
  have hstar : star (g.mulVec v₁) = Matrix.vecMul (star v₁) g.conjTranspose := by
    rw [Matrix.vecMul_conjTranspose, star_star]
  rw [hstar, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hg]

/-- Isometric preservation of `doubledBlockGram G` by `seesawBlockOp g₁ g₂`. -/
theorem seesawBlockOp_preserves_doubledBlockGram {G g₁ g₂ : Matrix ι ι R}
    (hg₁ : IsUnitaryOnForm G g₁) (hg₂ : IsUnitaryOnForm G g₂) :
    (seesawBlockOp g₁ g₂).conjTranspose * doubledBlockGram G * seesawBlockOp g₁ g₂ =
      doubledBlockGram G := by
  unfold seesawBlockOp doubledBlockGram
  rw [Matrix.fromBlocks_conjTranspose, Matrix.conjTranspose_zero]
  rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
  unfold IsUnitaryOnForm at hg₁ hg₂
  simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.mul_neg,
    Matrix.neg_mul, neg_zero]
  rw [hg₁, hg₂]

/-- Isometric preservation of `doubledPairing G` under `seesawVecAct g₁ g₂`. -/
theorem doubledPairing_seesawVecAct {G g₁ g₂ : Matrix ι ι R}
    (hg₁ : IsUnitaryOnForm G g₁) (hg₂ : IsUnitaryOnForm G g₂)
    (x y : (ι → R) × (ι → R)) :
    doubledPairing G (seesawVecAct g₁ g₂ x) (seesawVecAct g₁ g₂ y) = doubledPairing G x y := by
  unfold doubledPairing seesawVecAct
  dsimp only
  rw [hermitianPair_mulVec_unitary hg₁ x.1 y.1, hermitianPair_mulVec_unitary hg₂ x.2 y.2]

end UnitaryForms

end SeesawEmbedding

/-! ## Weil-Oscillator Tensor Factorization and Finite Fubini–Seesaw Unfolding -/

section OscillatorUnfolding

/-- Finite-quotient Weil-oscillator kernel over index types `ιG` and `ιH` with values in `R`,
storing left/right theta kernels and Siegel/Haar weights. -/
@[ext]
structure SeesawOscillatorKernel (ιG ιH R : Type*) where
  /-- Left Weil oscillator matrix coefficient `θ_L(g, h₁)`. -/
  oscillatorLeft : ιG → ιH → R
  /-- Right Weil oscillator matrix coefficient `θ_R(g, h₂)`. -/
  oscillatorRight : ιG → ιH → R
  /-- Siegel–Eisenstein weight `E(g, s₀) dg` on `ιG`. -/
  siegelWeight : ιG → R
  /-- Haar integration weight `dh` on `ιH`. -/
  haarWeight : ιH → R

variable {ιG ιH R : Type*} [CommRing R] [StarRing R]

/-- Skew-doubled Weil oscillator `θ_{V ⊕ (-V)}(g, (h₁, h₂)) = θ_L(g, h₁) * star (θ_R(g, h₂))`. -/
@[expose] def doubledOscillator (K : SeesawOscillatorKernel ιG ιH R) (g : ιG) (h : ιH × ιH) : R :=
  K.oscillatorLeft g h.1 * star (K.oscillatorRight g h.2)

/-- Left global theta lift `Θ_L(φ₁)(g) = ∑ h₁, haarWeight(h₁) * θ_L(g, h₁) * φ₁(h₁)`. -/
@[expose] def thetaLiftLeft [Fintype ιH] (K : SeesawOscillatorKernel ιG ιH R)
    (φ₁ : ιH → R) (g : ιG) : R :=
  ∑ h₁ : ιH, K.haarWeight h₁ * K.oscillatorLeft g h₁ * φ₁ h₁

/-- Right global theta lift `Θ_R(φ₂)(g) = ∑ h₂, haarWeight(h₂) * θ_R(g, h₂) * φ₂(h₂)`. -/
@[expose] def thetaLiftRight [Fintype ιH] (K : SeesawOscillatorKernel ιG ιH R)
    (φ₂ : ιH → R) (g : ιG) : R :=
  ∑ h₂ : ιH, K.haarWeight h₂ * K.oscillatorRight g h₂ * φ₂ h₂

/-- Global Siegel-weighted theta inner product of `thetaLiftLeft` and `thetaLiftRight`. -/
@[expose] def oscillatorThetaInner [Fintype ιG] [Fintype ιH]
    (K : SeesawOscillatorKernel ιG ιH R) (φ₁ φ₂ : ιH → R) : R :=
  ∑ g : ιG, K.siegelWeight g * thetaLiftLeft K φ₁ g * star (thetaLiftRight K φ₂ g)

/-- Doubled Siegel–Weil seesaw kernel `∑ g, siegelWeight(g) * θ_L(g, h₁) * star (θ_R(g, h₂))`. -/
@[expose] def seesawDoubledKernel [Fintype ιG]
    (K : SeesawOscillatorKernel ιG ιH R) (h₁ h₂ : ιH) : R :=
  ∑ g : ιG, K.siegelWeight g * K.oscillatorLeft g h₁ * star (K.oscillatorRight g h₂)

/-- Symmetry condition asserting `θ_L = θ_R` and self-adjoint Siegel weight `w_G`. -/
@[expose] def IsSymmetricOscillatorKernel (K : SeesawOscillatorKernel ιG ιH R) : Prop :=
  K.oscillatorLeft = K.oscillatorRight ∧ ∀ g : ιG, IsSelfAdjoint (K.siegelWeight g)

/-- Tensor factorization of `seesawDoubledKernel` in terms of `doubledOscillator`. -/
theorem seesawDoubledKernel_eq_sum_doubledOscillator [Fintype ιG]
    (K : SeesawOscillatorKernel ιG ιH R) (h₁ h₂ : ιH) :
    seesawDoubledKernel K h₁ h₂ = ∑ g : ιG, K.siegelWeight g * doubledOscillator K g (h₁, h₂) := by
  unfold seesawDoubledKernel doubledOscillator
  apply Finset.sum_congr rfl
  intro g _
  ring

/-- Exact Fubini–Seesaw unfolding identity transforming `oscillatorThetaInner` into the doubled
zeta sum against `seesawDoubledKernel`. -/
theorem oscillatorThetaInner_eq_seesawUnfolded [Fintype ιG] [Fintype ιH]
    (K : SeesawOscillatorKernel ιG ιH R) (φ₁ φ₂ : ιH → R) :
    oscillatorThetaInner K φ₁ φ₂ =
      ∑ h₁ : ιH, ∑ h₂ : ιH,
        K.haarWeight h₁ * star (K.haarWeight h₂) *
          seesawDoubledKernel K h₁ h₂ * φ₁ h₁ * star (φ₂ h₂) := by
  unfold oscillatorThetaInner thetaLiftLeft thetaLiftRight seesawDoubledKernel
  have hstep1 :
      (∑ g : ιG,
          K.siegelWeight g * (∑ h₁ : ιH, K.haarWeight h₁ * K.oscillatorLeft g h₁ * φ₁ h₁) *
            star (∑ h₂ : ιH, K.haarWeight h₂ * K.oscillatorRight g h₂ * φ₂ h₂)) =
        ∑ g : ιG, ∑ h₁ : ιH, ∑ h₂ : ιH,
          K.haarWeight h₁ * star (K.haarWeight h₂) *
            (K.siegelWeight g * K.oscillatorLeft g h₁ * star (K.oscillatorRight g h₂)) *
            φ₁ h₁ * star (φ₂ h₂) := by
    apply Finset.sum_congr rfl
    intro g _
    have hw :
        K.siegelWeight g * (∑ h₁ : ιH, K.haarWeight h₁ * K.oscillatorLeft g h₁ * φ₁ h₁) =
          ∑ h₁ : ιH, K.siegelWeight g * (K.haarWeight h₁ * K.oscillatorLeft g h₁ * φ₁ h₁) :=
      Finset.mul_sum _ _ _
    rw [hw, star_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro h₁ _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro h₂ _
    simp only [star_mul]
    ring
  rw [hstep1, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro h₁ _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro h₂ _
  rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]

/-- Left `R`-additivity of `oscillatorThetaInner`. -/
theorem oscillatorThetaInner_add_left [Fintype ιG] [Fintype ιH]
    (K : SeesawOscillatorKernel ιG ιH R) (φ₁ ψ₁ φ₂ : ιH → R) :
    oscillatorThetaInner K (φ₁ + ψ₁) φ₂ =
      oscillatorThetaInner K φ₁ φ₂ + oscillatorThetaInner K ψ₁ φ₂ := by
  unfold oscillatorThetaInner thetaLiftLeft
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro g _
  simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  ring

/-- Left `R`-scalar linearity of `oscillatorThetaInner`. -/
theorem oscillatorThetaInner_smul_left [Fintype ιG] [Fintype ιH]
    (K : SeesawOscillatorKernel ιG ιH R) (c : R) (φ₁ φ₂ : ιH → R) :
    oscillatorThetaInner K (c • φ₁) φ₂ = c * oscillatorThetaInner K φ₁ φ₂ := by
  unfold oscillatorThetaInner thetaLiftLeft
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro g _
  have hsum : (∑ h₁ : ιH, K.haarWeight h₁ * K.oscillatorLeft g h₁ * (c • φ₁) h₁) =
      c * ∑ h₁ : ιH, K.haarWeight h₁ * K.oscillatorLeft g h₁ * φ₁ h₁ := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro h _
    dsimp only [Pi.smul_apply, smul_eq_mul]
    ring
  rw [hsum]
  ring

/-- Right additivity of `oscillatorThetaInner`. -/
theorem oscillatorThetaInner_add_right [Fintype ιG] [Fintype ιH]
    (K : SeesawOscillatorKernel ιG ιH R) (φ₁ φ₂ ψ₂ : ιH → R) :
    oscillatorThetaInner K φ₁ (φ₂ + ψ₂) =
      oscillatorThetaInner K φ₁ φ₂ + oscillatorThetaInner K φ₁ ψ₂ := by
  unfold oscillatorThetaInner thetaLiftRight
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro g _
  simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, star_add]

/-- Right conjugate-linearity of `oscillatorThetaInner`. -/
theorem oscillatorThetaInner_smul_right [Fintype ιG] [Fintype ιH]
    (K : SeesawOscillatorKernel ιG ιH R) (c : R) (φ₁ φ₂ : ιH → R) :
    oscillatorThetaInner K φ₁ (c • φ₂) = star c * oscillatorThetaInner K φ₁ φ₂ := by
  unfold oscillatorThetaInner thetaLiftRight
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro g _
  have hsum : (∑ h₂ : ιH, K.haarWeight h₂ * K.oscillatorRight g h₂ * (c • φ₂) h₂) =
      c * ∑ h₂ : ιH, K.haarWeight h₂ * K.oscillatorRight g h₂ * φ₂ h₂ := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro h _
    dsimp only [Pi.smul_apply, smul_eq_mul]
    ring
  rw [hsum, star_mul]
  ring

/-- Conjugate-Hermitian symmetry of `seesawDoubledKernel` under `IsSymmetricOscillatorKernel`. -/
theorem seesawDoubledKernel_conj_symm [Fintype ιG]
    {K : SeesawOscillatorKernel ιG ιH R} (hK : IsSymmetricOscillatorKernel K) (h₁ h₂ : ιH) :
    star (seesawDoubledKernel K h₁ h₂) = seesawDoubledKernel K h₂ h₁ := by
  unfold seesawDoubledKernel
  rw [star_sum]
  apply Finset.sum_congr rfl
  intro g _
  simp only [star_mul, star_star, (hK.2 g).star_eq, hK.1]
  ring

/-- Conjugate-Hermitian symmetry of `oscillatorThetaInner` under `IsSymmetricOscillatorKernel`. -/
theorem oscillatorThetaInner_conj_symm [Fintype ιG] [Fintype ιH]
    {K : SeesawOscillatorKernel ιG ιH R} (hK : IsSymmetricOscillatorKernel K) (φ₁ φ₂ : ιH → R) :
    star (oscillatorThetaInner K φ₁ φ₂) = oscillatorThetaInner K φ₂ φ₁ := by
  unfold oscillatorThetaInner thetaLiftLeft thetaLiftRight
  rw [star_sum]
  apply Finset.sum_congr rfl
  intro g _
  simp only [star_mul, star_star, (hK.2 g).star_eq, hK.1]
  ring

end OscillatorUnfolding

/-! ## Non-vacuity Examples -/

example : IsBoundarySiegelWeilRange 3 2 ∧ IsStableSiegelWeilRange 4 2 := by
  unfold IsBoundarySiegelWeilRange IsStableSiegelWeilRange
  exact ⟨⟨by decide, by decide⟩, by decide⟩

example :
    let G : Matrix (Fin 2) (Fin 2) ℂ := 1
    let g : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of (fun i j => if i = j then 0 else 1)
    G.IsHermitian ∧ IsUnit G.det ∧ IsUnitaryOnForm G g := by
  refine ⟨Matrix.isHermitian_one, ?_, ?_⟩
  · simp
  · unfold IsUnitaryOnForm
    rw [mul_one]
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> simp

example :
    let K : SeesawOscillatorKernel (Fin 2) (Fin 2) ℂ :=
      { oscillatorLeft := fun g h => if g = h then 1 else Complex.I
        oscillatorRight := fun g h => if g = h then 1 else Complex.I
        siegelWeight := fun _ => 1
        haarWeight := fun _ => 1 }
    IsSymmetricOscillatorKernel K ∧ oscillatorThetaInner K ![1, 0] ![1, 0] ≠ 0 := by
  refine ⟨⟨rfl, fun _ => by simp [IsSelfAdjoint]⟩, ?_⟩
  unfold oscillatorThetaInner thetaLiftLeft thetaLiftRight
  simp [Fin.sum_univ_two, Complex.conj_I]

end PaperLib.NumberTheory.Automorphic
