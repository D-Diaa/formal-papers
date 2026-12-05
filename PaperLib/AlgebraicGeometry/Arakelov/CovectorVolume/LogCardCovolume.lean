module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Int.Interval

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases

/-!
# Gillet–Soulé Log-Cardinality vs. Covolume Comparison and Slope Asymptotics

This module develops the quantitative geometry-of-numbers core of Gillet–Soulé's arithmetic
Hilbert–Samuel theorem on finite-rank weighted Hermitian lattices. Given positive coordinate metric
weights $w : \iota \to \mathbb{R}$ on a finite index type $\iota$, we compare the logarithmic count
of small integer lattice vectors in the radius-$R$ box against both the weighted Arakelov Euler
characteristic $\widehat{\chi}(w) = -\sum_{i \in \iota} \log w_i = -\log \mathrm{covol}(w)$ and the
coordinate-sublattice positive-part supremum $\sum_{i \in \iota} \max(0, \log(R / w_i))$.

## Main declarations

* `AlgebraicGeometry.Arakelov.CovectorVolume.weightedCovolume`,
  `AlgebraicGeometry.Arakelov.CovectorVolume.weightedArithChi`,
  `AlgebraicGeometry.Arakelov.CovectorVolume.weightedArithSlope`: lattice covolume, Arakelov Euler
  characteristic, and Arakelov slope, with covolume comparison, orthogonal direct-sum and
  filtration additivity, dual-weight antisymmetry, tensor-product formulas, and rescaling shifts.
* `AlgebraicGeometry.Arakelov.CovectorVolume.weightedSmallVectors`,
  `AlgebraicGeometry.Arakelov.CovectorVolume.weightedBoxCard`,
  `AlgebraicGeometry.Arakelov.CovectorVolume.weightedLogCard`: the finite lattice box
  $\{n \in \iota \to \mathbb{Z} : |n_i| w_i \le R\}$, its cardinality, unconditional positivity,
  scaling invariance, and two-sided small-minima Gillet–Soulé comparison bounds.
* `AlgebraicGeometry.Arakelov.CovectorVolume.positiveSublatticeChi`,
  `AlgebraicGeometry.Arakelov.CovectorVolume.positiveSublatticeTerm`,
  `AlgebraicGeometry.Arakelov.CovectorVolume.positiveSublatticeActiveSet`: the positive-part Euler
  characteristic, its `Finset` supremum identity (`positiveSublatticeChi_eq_sup'_finset`), and
  unconditional positive-weight bounds (`positiveSublatticeChi_le_weightedLogCard`,
  `weightedLogCard_le_positiveSublatticeChi_add`).
* `AlgebraicGeometry.Arakelov.CovectorVolume.weightedMaxLog`,
  `AlgebraicGeometry.Arakelov.CovectorVolume.weightedRescaledError`,
  `AlgebraicGeometry.Arakelov.CovectorVolume.weightedLogCard_exp_neg_div_tendsto`,
  `AlgebraicGeometry.Arakelov.CovectorVolume.weightedArithChi_tendsto_iff_weightedLogCard_tendsto`:
  uniform `[0, d log 3]` rescaled error bounds, asymptotic rank limits, and Hilbert–Samuel transfer.
* `AlgebraicGeometry.Arakelov.CovectorVolume.mixedWeights`,
  `AlgebraicGeometry.Arakelov.CovectorVolume.mixedWeights_asymptotic_slope_separation`: the rank-2
  mixed-curvature counterexample $w_k = (e^{-2k}, e^k)$, alongside concrete non-isomorphic rational
  and exponential lattice producers in ranks 1, 2, and 3.

## References

* H. Gillet and C. Soulé, *An arithmetic Riemann–Roch theorem*, Invent. Math. **110** (1992),
  473–543, §2.1, Proposition 2.1 and Theorem 2.
* S.-W. Zhang, *Positive line bundles on arithmetic varieties*, J. Amer. Math. Soc. **8** (1995),
  187–221, §1.3.
-/

@[expose] public section

namespace AlgebraicGeometry.Arakelov.CovectorVolume

universe u v

/-! ### 1. Weighted Lattice Covolume, Arakelov Euler Characteristic, and Filtrations -/

section WeightedChi

variable {ι : Type u} [Fintype ι] {ι₁ : Type u} {ι₂ : Type v} [Fintype ι₁] [Fintype ι₂]

/-- The **weighted lattice covolume** $\prod_{i \in \iota} w_i$ of metric basis weights
$w : \iota \to \mathbb{R}$ on a finite index type $\iota$. -/
def weightedCovolume (w : ι → ℝ) : ℝ := ∏ i, w i

/-- Definitional unfolding of `weightedCovolume`. -/
theorem weightedCovolume_def (w : ι → ℝ) : weightedCovolume w = ∏ i, w i := rfl

/-- On an empty index type, the weighted covolume equals `1`. -/
@[scoped simp] theorem weightedCovolume_empty [IsEmpty ι] (w : ι → ℝ) : weightedCovolume w = 1 := by
  simp [weightedCovolume]

/-- Constant weights `c` have covolume `c ^ Fintype.card ι`. -/
theorem weightedCovolume_const (c : ℝ) :
    weightedCovolume (fun _ : ι ↦ c) = c ^ Fintype.card ι := by simp [weightedCovolume]

/-- Positivity of `weightedCovolume w` when every coordinate weight is strictly positive. -/
theorem weightedCovolume_pos {w : ι → ℝ} (hw : ∀ i, 0 < w i) : 0 < weightedCovolume w :=
  Finset.prod_pos fun i _ ↦ hw i

/-- Nonnegativity of `weightedCovolume w` when every coordinate weight is nonnegative. -/
theorem weightedCovolume_nonneg {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) : 0 ≤ weightedCovolume w :=
  Finset.prod_nonneg fun i _ ↦ hw i

/-- Nonvanishing of `weightedCovolume w` when every coordinate weight is nonzero. -/
theorem weightedCovolume_ne_zero {w : ι → ℝ} (hw : ∀ i, w i ≠ 0) : weightedCovolume w ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun i _ ↦ hw i

/-- Pointwise multiplication of weights multiplies covolumes. -/
theorem weightedCovolume_mul (w₁ w₂ : ι → ℝ) :
    weightedCovolume (fun i ↦ w₁ i * w₂ i) = weightedCovolume w₁ * weightedCovolume w₂ :=
  Finset.prod_mul_distrib

/-- Pointwise inversion of weights inverts the covolume. -/
theorem weightedCovolume_inv (w : ι → ℝ) :
    weightedCovolume (fun i ↦ (w i)⁻¹) = (weightedCovolume w)⁻¹ := by
  simp [weightedCovolume, Finset.prod_inv_distrib]

/-- Pointwise natural powers raise the covolume to the same power. -/
theorem weightedCovolume_pow (w : ι → ℝ) (m : ℕ) :
    weightedCovolume (fun i ↦ w i ^ m) = weightedCovolume w ^ m :=
  Finset.prod_pow Finset.univ m w

/-- Reindexing along an equivalence preserves `weightedCovolume`. -/
theorem weightedCovolume_reindex (e : ι₁ ≃ ι₂) (w : ι₂ → ℝ) :
    weightedCovolume (w ∘ e) = weightedCovolume w :=
  Fintype.prod_equiv e (w ∘ e) w fun _ ↦ rfl

/-- Orthogonal direct-sum multiplicativity of `weightedCovolume` on `ι₁ ⊕ ι₂`. -/
@[scoped simp] theorem weightedCovolume_sumElim (w₁ : ι₁ → ℝ) (w₂ : ι₂ → ℝ) :
    weightedCovolume (Sum.elim w₁ w₂) = weightedCovolume w₁ * weightedCovolume w₂ := by
  simp [weightedCovolume, Fintype.prod_sum_type]

/-- Two-step coordinate filtration factorization of `weightedCovolume` across `S` and `Sᶜ`. -/
theorem weightedCovolume_subtype_mul_compl [DecidableEq ι] (S : Finset ι) (w : ι → ℝ) :
    weightedCovolume (fun i : S ↦ w i) * weightedCovolume (fun i : (Sᶜ : Finset ι) ↦ w i) =
      weightedCovolume w := by
  simp only [weightedCovolume, Finset.univ_eq_attach, Finset.prod_attach]
  exact Finset.prod_mul_prod_compl S w

/-- The **weighted Arakelov Euler characteristic**
$\widehat{\chi}(w) := -\sum_{i \in \iota} \log w_i$ of metric weights $w : \iota \to \mathbb{R}$. -/
noncomputable def weightedArithChi (w : ι → ℝ) : ℝ := -∑ i, Real.log (w i)

/-- Definitional unfolding of `weightedArithChi`. -/
theorem weightedArithChi_def (w : ι → ℝ) : weightedArithChi w = -∑ i, Real.log (w i) := rfl

/-- On an empty index type, the weighted Arakelov Euler characteristic vanishes. -/
@[scoped simp] theorem weightedArithChi_empty [IsEmpty ι] (w : ι → ℝ) : weightedArithChi w = 0 := by
  simp [weightedArithChi]

/-- Unit weights `1` have vanishing Arakelov Euler characteristic. -/
theorem weightedArithChi_one : weightedArithChi (fun _ : ι ↦ (1 : ℝ)) = 0 := by
  simp [weightedArithChi]

/-- Constant weights `c` yield `-(Fintype.card ι : ℝ) * Real.log c`. -/
theorem weightedArithChi_const (c : ℝ) :
    weightedArithChi (fun _ : ι ↦ c) = -(Fintype.card ι : ℝ) * Real.log c := by
  simp [weightedArithChi, neg_mul]

/-- When all weights are positive, `weightedArithChi w` equals `-Real.log (weightedCovolume w)`. -/
theorem weightedArithChi_eq_neg_log_weightedCovolume {w : ι → ℝ} (hw : ∀ i, 0 < w i) :
    weightedArithChi w = -Real.log (weightedCovolume w) := by
  rw [weightedArithChi, weightedCovolume, Real.log_prod fun i _ ↦ (hw i).ne']

/-- Reindexing along an equivalence preserves `weightedArithChi`. -/
theorem weightedArithChi_reindex (e : ι₁ ≃ ι₂) (w : ι₂ → ℝ) :
    weightedArithChi (w ∘ e) = weightedArithChi w := by
  simp only [weightedArithChi, neg_inj]
  exact Fintype.sum_equiv e (fun i ↦ Real.log (w (e i))) (fun j ↦ Real.log (w j)) fun _ ↦ rfl

/-- Orthogonal direct-sum additivity of `weightedArithChi` on `ι₁ ⊕ ι₂`. -/
@[scoped simp] theorem weightedArithChi_sumElim (w₁ : ι₁ → ℝ) (w₂ : ι₂ → ℝ) :
    weightedArithChi (Sum.elim w₁ w₂) = weightedArithChi w₁ + weightedArithChi w₂ := by
  simp only [weightedArithChi, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
  ring

/-- Dual-weight antisymmetry: inverting every weight negates `weightedArithChi`. -/
@[scoped simp] theorem weightedArithChi_inv (w : ι → ℝ) :
    weightedArithChi (fun i ↦ (w i)⁻¹) = -weightedArithChi w := by
  simp [weightedArithChi, Real.log_inv, Finset.sum_neg_distrib]

/-- Pointwise multiplication of positive weights adds Arakelov Euler characteristics. -/
theorem weightedArithChi_mul {w₁ w₂ : ι → ℝ} (hw₁ : ∀ i, 0 < w₁ i) (hw₂ : ∀ i, 0 < w₂ i) :
    weightedArithChi (fun i ↦ w₁ i * w₂ i) = weightedArithChi w₁ + weightedArithChi w₂ := by
  have hlog : ∀ i : ι, Real.log (w₁ i * w₂ i) = Real.log (w₁ i) + Real.log (w₂ i) :=
    fun i ↦ Real.log_mul (hw₁ i).ne' (hw₂ i).ne'
  simp only [weightedArithChi, hlog, Finset.sum_add_distrib, neg_add]

/-- Pointwise natural powers scale `weightedArithChi` by `(m : ℝ)`. -/
theorem weightedArithChi_pow (w : ι → ℝ) (m : ℕ) :
    weightedArithChi (fun i ↦ w i ^ m) = (m : ℝ) * weightedArithChi w := by
  simp only [weightedArithChi, Real.log_pow, ← Finset.mul_sum]
  ring

/-- Constant exponential metric rescaling `e^{-c} * w i` shifts `weightedArithChi` by
`(Fintype.card ι : ℝ) * c`. -/
theorem weightedArithChi_exp_neg_mul {w : ι → ℝ} (hw : ∀ i, 0 < w i) (c : ℝ) :
    weightedArithChi (fun i ↦ Real.exp (-c) * w i) =
      weightedArithChi w + (Fintype.card ι : ℝ) * c := by
  rw [weightedArithChi_mul (fun _ ↦ Real.exp_pos (-c)) hw]
  simp only [weightedArithChi, Real.log_exp, Finset.sum_neg_distrib, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, neg_neg]
  ring

/-- Positive scalar rescaling `s * w i` shifts `weightedArithChi` by
`-(Fintype.card ι : ℝ) * Real.log s`. -/
theorem weightedArithChi_const_mul {w : ι → ℝ} (hw : ∀ i, 0 < w i) {s : ℝ} (hs : 0 < s) :
    weightedArithChi (fun i ↦ s * w i) =
      weightedArithChi w - (Fintype.card ι : ℝ) * Real.log s := by
  rw [weightedArithChi_mul (fun _ ↦ hs) hw, weightedArithChi_const]
  ring

/-- Antitonicity of `weightedArithChi` in positive coordinate weights. -/
theorem weightedArithChi_anti {w₁ w₂ : ι → ℝ} (hw₁ : ∀ i, 0 < w₁ i) (hle : ∀ i, w₁ i ≤ w₂ i) :
    weightedArithChi w₂ ≤ weightedArithChi w₁ := by
  simp only [weightedArithChi, neg_le_neg_iff]
  exact Finset.sum_le_sum fun i _ ↦ Real.log_le_log (hw₁ i) (hle i)

/-- Strict antitonicity of `weightedArithChi` when at least one positive weight increases. -/
theorem weightedArithChi_strictAnti {w₁ w₂ : ι → ℝ} (hw₁ : ∀ i, 0 < w₁ i)
    (hle : ∀ i, w₁ i ≤ w₂ i) (hlt : ∃ i, w₁ i < w₂ i) :
    weightedArithChi w₂ < weightedArithChi w₁ := by
  rcases hlt with ⟨i₀, hi₀⟩
  simp only [weightedArithChi, neg_lt_neg_iff]
  exact Finset.sum_lt_sum (fun i _ ↦ Real.log_le_log (hw₁ i) (hle i))
    ⟨i₀, Finset.mem_univ i₀, Real.log_lt_log (hw₁ i₀) hi₀⟩

/-- Exact additivity of `weightedArithChi` across a coordinate sublattice `S` and quotient `Sᶜ`. -/
theorem weightedArithChi_subtype_add_compl [DecidableEq ι] (S : Finset ι) (w : ι → ℝ) :
    weightedArithChi (fun i : S ↦ w i) + weightedArithChi (fun i : (Sᶜ : Finset ι) ↦ w i) =
      weightedArithChi w := by
  simp only [weightedArithChi, Finset.univ_eq_attach, ← neg_add]
  rw [Finset.sum_attach S fun i ↦ Real.log (w i),
    Finset.sum_attach (Sᶜ : Finset ι) fun i ↦ Real.log (w i),
    Finset.sum_add_sum_compl S fun i ↦ Real.log (w i)]

/-- Multi-step filtration additivity of `weightedArithChi` over `(s : σ) × κ s`. -/
theorem weightedArithChi_sigma {σ : Type u} [Fintype σ] {κ : σ → Type v} [∀ s, Fintype (κ s)]
    (w : ((s : σ) × κ s) → ℝ) :
    weightedArithChi w = ∑ s : σ, weightedArithChi (fun j : κ s ↦ w ⟨s, j⟩) := by
  simp only [weightedArithChi, Fintype.sum_sigma, Finset.sum_neg_distrib]

/-- Short-exact-sequence distortion identity: if `weightedCovolume w = D * (covol w₁ * covol w₂)`
with `0 < D`, then `weightedArithChi w = weightedArithChi w₁ + weightedArithChi w₂ - Real.log D`. -/
theorem weightedArithChi_shortExact_distortion {w : ι → ℝ} {w₁ : ι₁ → ℝ} {w₂ : ι₂ → ℝ} {D : ℝ}
    (hw : ∀ i, 0 < w i) (hw₁ : ∀ a, 0 < w₁ a) (hw₂ : ∀ b, 0 < w₂ b) (hD : 0 < D)
    (hcov : weightedCovolume w = D * (weightedCovolume w₁ * weightedCovolume w₂)) :
    weightedArithChi w = weightedArithChi w₁ + weightedArithChi w₂ - Real.log D := by
  have hpos₁ : 0 < weightedCovolume w₁ := weightedCovolume_pos hw₁
  have hpos₂ : 0 < weightedCovolume w₂ := weightedCovolume_pos hw₂
  rw [weightedArithChi_eq_neg_log_weightedCovolume hw,
    weightedArithChi_eq_neg_log_weightedCovolume hw₁,
    weightedArithChi_eq_neg_log_weightedCovolume hw₂, hcov,
    Real.log_mul hD.ne' (mul_pos hpos₁ hpos₂).ne', Real.log_mul hpos₁.ne' hpos₂.ne']
  ring

/-- Isometric short-exact-sequence additivity (`D = 1`). -/
theorem weightedArithChi_shortExact_isometric {w : ι → ℝ} {w₁ : ι₁ → ℝ} {w₂ : ι₂ → ℝ}
    (hw : ∀ i, 0 < w i) (hw₁ : ∀ a, 0 < w₁ a) (hw₂ : ∀ b, 0 < w₂ b)
    (hcov : weightedCovolume w = weightedCovolume w₁ * weightedCovolume w₂) :
    weightedArithChi w = weightedArithChi w₁ + weightedArithChi w₂ := by
  have hcov' : weightedCovolume w = 1 * (weightedCovolume w₁ * weightedCovolume w₂) := by
    rw [one_mul, hcov]
  simpa using weightedArithChi_shortExact_distortion hw hw₁ hw₂ zero_lt_one hcov'

/-- Tensor-product formula for `weightedArithChi` on `ι₁ × ι₂`. -/
theorem weightedArithChi_prodTensor {w₁ : ι₁ → ℝ} {w₂ : ι₂ → ℝ}
    (hw₁ : ∀ a, 0 < w₁ a) (hw₂ : ∀ b, 0 < w₂ b) :
    weightedArithChi (fun p : ι₁ × ι₂ ↦ w₁ p.1 * w₂ p.2) =
      (Fintype.card ι₂ : ℝ) * weightedArithChi w₁ +
        (Fintype.card ι₁ : ℝ) * weightedArithChi w₂ := by
  have hlog : ∀ p : ι₁ × ι₂, Real.log (w₁ p.1 * w₂ p.2) = Real.log (w₁ p.1) + Real.log (w₂ p.2) :=
    fun p ↦ Real.log_mul (hw₁ p.1).ne' (hw₂ p.2).ne'
  simp only [weightedArithChi, hlog, Fintype.sum_prod_type, Finset.sum_add_distrib,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
  ring

/-- The **weighted Arakelov slope** $\widehat{\mu}(w) := \widehat{\chi}(w) / \mathrm{rk}(\iota)$. -/
noncomputable def weightedArithSlope (w : ι → ℝ) : ℝ := weightedArithChi w / (Fintype.card ι : ℝ)

/-- Definitional unfolding of `weightedArithSlope`. -/
theorem weightedArithSlope_def (w : ι → ℝ) :
    weightedArithSlope w = weightedArithChi w / (Fintype.card ι : ℝ) := rfl

/-- On an empty index type, `weightedArithSlope` vanishes. -/
@[scoped simp] theorem weightedArithSlope_empty [IsEmpty ι] (w : ι → ℝ) :
    weightedArithSlope w = 0 := by simp [weightedArithSlope]

/-- Constant weights `c` on a nonempty index type have slope `-Real.log c`. -/
theorem weightedArithSlope_const [Nonempty ι] (c : ℝ) :
    weightedArithSlope (fun _ : ι ↦ c) = -Real.log c := by
  have hcard : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [weightedArithSlope, weightedArithChi_const]
  field_simp

/-- Dual-weight antisymmetry of `weightedArithSlope`. -/
@[scoped simp] theorem weightedArithSlope_inv (w : ι → ℝ) :
    weightedArithSlope (fun i ↦ (w i)⁻¹) = -weightedArithSlope w := by
  simp [weightedArithSlope, neg_div]

/-- Constant exponential rescaling `e^{-c} * w i` on `[Nonempty ι]` shifts slope by `c`. -/
theorem weightedArithSlope_exp_neg_mul [Nonempty ι] {w : ι → ℝ} (hw : ∀ i, 0 < w i) (c : ℝ) :
    weightedArithSlope (fun i ↦ Real.exp (-c) * w i) = weightedArithSlope w + c := by
  have hcard : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [weightedArithSlope, weightedArithChi_exp_neg_mul hw, add_div,
    mul_div_cancel_left₀ c hcard, ← weightedArithSlope]

/-- Slope additivity under tensor products on nonempty index types `ι₁` and `ι₂`. -/
theorem weightedArithSlope_prodTensor [Nonempty ι₁] [Nonempty ι₂] {w₁ : ι₁ → ℝ} {w₂ : ι₂ → ℝ}
    (hw₁ : ∀ a, 0 < w₁ a) (hw₂ : ∀ b, 0 < w₂ b) :
    weightedArithSlope (fun p : ι₁ × ι₂ ↦ w₁ p.1 * w₂ p.2) =
      weightedArithSlope w₁ + weightedArithSlope w₂ := by
  have hc₁ : (Fintype.card ι₁ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hc₂ : (Fintype.card ι₂ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp only [weightedArithSlope, weightedArithChi_prodTensor hw₁ hw₂, Fintype.card_prod,
    Nat.cast_mul]
  field_simp

end WeightedChi

/-! ### 2. Small-Vector Integer Lattice Box and Small-Minima Gillet–Soulé Bounds -/

section SmallMinimaComparison

variable {ι : Type u} [Fintype ι] {ι₁ : Type u} {ι₂ : Type v} [Fintype ι₁] [Fintype ι₂]

/-- The finite set of integer lattice vectors $n \in \iota \to \mathbb{Z}$ lying in the coordinate
box $|n_i| \le \lfloor R / w_i \rfloor$. -/
noncomputable def weightedSmallVectors (w : ι → ℝ) (R : ℝ) : Finset (ι → ℤ) :=
  @Fintype.piFinset ι (Classical.decEq ι) _ (fun _ ↦ ℤ) fun i ↦
    Finset.Icc (-(Nat.floor (R / w i) : ℤ)) (Nat.floor (R / w i) : ℤ)

/-- Definitional unfolding of `weightedSmallVectors`. -/
theorem weightedSmallVectors_def (w : ι → ℝ) (R : ℝ) :
    weightedSmallVectors w R =
      @Fintype.piFinset ι (Classical.decEq ι) _ (fun _ ↦ ℤ) fun i ↦
        Finset.Icc (-(Nat.floor (R / w i) : ℤ)) (Nat.floor (R / w i) : ℤ) := rfl

/-- The **weighted box small-vector cardinality**
$\prod_{i \in \iota} (2 \lfloor R / w_i \rfloor + 1)$. -/
noncomputable def weightedBoxCard (w : ι → ℝ) (R : ℝ) : ℕ :=
  ∏ i, (2 * Nat.floor (R / w i) + 1)

/-- Definitional unfolding of `weightedBoxCard`. -/
theorem weightedBoxCard_def (w : ι → ℝ) (R : ℝ) :
    weightedBoxCard w R = ∏ i, (2 * Nat.floor (R / w i) + 1) := rfl

/-- The **weighted logarithmic small-vector count** $\log(\mathrm{weightedBoxCard}(w, R))$. -/
noncomputable def weightedLogCard (w : ι → ℝ) (R : ℝ) : ℝ := Real.log (weightedBoxCard w R : ℝ)

/-- Definitional unfolding of `weightedLogCard`. -/
theorem weightedLogCard_def (w : ι → ℝ) (R : ℝ) :
    weightedLogCard w R = Real.log (weightedBoxCard w R : ℝ) := rfl

/-- Membership characterization of `weightedSmallVectors w R` via integer intervals. -/
theorem weightedSmallVectors_mem_Icc_iff (w : ι → ℝ) (R : ℝ) (n : ι → ℤ) :
    n ∈ weightedSmallVectors w R ↔
      ∀ i, -(Nat.floor (R / w i) : ℤ) ≤ n i ∧ n i ≤ (Nat.floor (R / w i) : ℤ) := by
  rw [weightedSmallVectors, @Fintype.mem_piFinset ι (Classical.decEq ι) _ (fun _ ↦ ℤ)]
  exact forall_congr' fun _ ↦ Finset.mem_Icc

/-- The zero lattice vector always belongs to `weightedSmallVectors w R`. -/
theorem weightedSmallVectors_zero_mem (w : ι → ℝ) (R : ℝ) :
    (0 : ι → ℤ) ∈ weightedSmallVectors w R := by
  rw [weightedSmallVectors_mem_Icc_iff]
  exact fun _ ↦ ⟨neg_nonpos.mpr (Nat.cast_nonneg _), Nat.cast_nonneg _⟩

/-- Symmetry of `weightedSmallVectors w R` under negation of lattice vectors. -/
theorem weightedSmallVectors_neg_mem {w : ι → ℝ} {R : ℝ} {n : ι → ℤ}
    (hn : n ∈ weightedSmallVectors w R) : -n ∈ weightedSmallVectors w R := by
  rw [weightedSmallVectors_mem_Icc_iff] at hn ⊢
  intro i
  obtain ⟨hl, hu⟩ := hn i
  rw [Pi.neg_apply]
  omega

/-- Geometric membership characterization: for `0 < w i` and `0 ≤ R`, `n ∈ weightedSmallVectors w R`
iff `|(n i : ℝ)| * w i ≤ R` for every `i`. -/
theorem weightedSmallVectors_mem_iff {w : ι → ℝ} (hw : ∀ i, 0 < w i) {R : ℝ} (hR : 0 ≤ R)
    (n : ι → ℤ) :
    n ∈ weightedSmallVectors w R ↔ ∀ i, |(n i : ℝ)| * w i ≤ R := by
  rw [weightedSmallVectors_mem_Icc_iff]
  refine forall_congr' fun i ↦ ?_
  rw [← abs_le, ← le_div_iff₀ (hw i)]
  have habs_int : |n i| ≤ (Nat.floor (R / w i) : ℤ) ↔ (n i).natAbs ≤ Nat.floor (R / w i) := by
    rw [← Int.ofNat_le, Int.natCast_natAbs]
  rw [habs_int, Nat.le_floor_iff (div_nonneg hR (hw i).le)]
  have habs_real : ((n i).natAbs : ℝ) = |(n i : ℝ)| := by
    rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
  rw [habs_real]

/-- Monotonicity of `weightedSmallVectors` in `R` when weights are nonnegative. -/
theorem weightedSmallVectors_mono_radius {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) {R₁ R₂ : ℝ}
    (hR : R₁ ≤ R₂) : weightedSmallVectors w R₁ ⊆ weightedSmallVectors w R₂ := by
  intro n hn
  rw [weightedSmallVectors_mem_Icc_iff] at hn ⊢
  intro i
  obtain ⟨hl, hu⟩ := hn i
  have hfl : (Nat.floor (R₁ / w i) : ℤ) ≤ (Nat.floor (R₂ / w i) : ℤ) :=
    Nat.cast_le.mpr (Nat.floor_mono (div_le_div_of_nonneg_right hR (hw i)))
  omega

/-- The cardinality of `weightedSmallVectors w R` equals `weightedBoxCard w R`. -/
theorem weightedSmallVectors_card (w : ι → ℝ) (R : ℝ) :
    (weightedSmallVectors w R).card = weightedBoxCard w R := by
  rw [weightedSmallVectors, @Fintype.card_piFinset ι (fun _ ↦ ℤ) (Classical.decEq ι) _,
    weightedBoxCard]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [Int.card_Icc]
  omega

/-- On an empty index type, `weightedBoxCard w R = 1`. -/
@[scoped simp] theorem weightedBoxCard_empty [IsEmpty ι] (w : ι → ℝ) (R : ℝ) :
    weightedBoxCard w R = 1 := by simp [weightedBoxCard]

/-- On an empty index type, `weightedLogCard w R = 0`. -/
@[scoped simp] theorem weightedLogCard_empty [IsEmpty ι] (w : ι → ℝ) (R : ℝ) :
    weightedLogCard w R = 0 := by simp [weightedLogCard]

/-- Unconditional lower bound `1 ≤ weightedBoxCard w R`. -/
theorem weightedBoxCard_one_le (w : ι → ℝ) (R : ℝ) : 1 ≤ weightedBoxCard w R :=
  Finset.one_le_prod fun _ _ ↦ Nat.le_add_left 1 _

/-- Unconditional strict positivity `0 < weightedBoxCard w R`. -/
theorem weightedBoxCard_pos (w : ι → ℝ) (R : ℝ) : 0 < weightedBoxCard w R :=
  Nat.lt_of_lt_of_le Nat.zero_lt_one (weightedBoxCard_one_le w R)

/-- Unconditional nonnegativity `0 ≤ weightedLogCard w R`. -/
theorem weightedLogCard_nonneg (w : ι → ℝ) (R : ℝ) : 0 ≤ weightedLogCard w R :=
  Real.log_nonneg (by exact_mod_cast weightedBoxCard_one_le w R)

/-- When every weight is nonnegative and `R ≤ 0`, `weightedBoxCard w R = 1`. -/
theorem weightedBoxCard_eq_one_of_nonpos {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) {R : ℝ} (hR : R ≤ 0) :
    weightedBoxCard w R = 1 := by
  rw [weightedBoxCard]
  refine Finset.prod_eq_one fun i _ ↦ ?_
  rw [Nat.floor_of_nonpos (div_nonpos_of_nonpos_of_nonneg hR (hw i))]
  rfl

/-- When every weight is nonnegative and `R ≤ 0`, `weightedLogCard w R = 0`. -/
theorem weightedLogCard_eq_zero_of_nonpos {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) {R : ℝ} (hR : R ≤ 0) :
    weightedLogCard w R = 0 := by
  rw [weightedLogCard, weightedBoxCard_eq_one_of_nonpos hw hR, Nat.cast_one, Real.log_one]

/-- When every weight strictly exceeds `R` (`0 < w i` and `R < w i`), `weightedBoxCard w R = 1`. -/
theorem weightedBoxCard_eq_one_of_lt {w : ι → ℝ} (hw : ∀ i, 0 < w i) {R : ℝ}
    (hlt : ∀ i, R < w i) : weightedBoxCard w R = 1 := by
  rw [weightedBoxCard]
  refine Finset.prod_eq_one fun i _ ↦ ?_
  rw [Nat.floor_eq_zero.mpr ((div_lt_one (hw i)).mpr (hlt i))]
  rfl

/-- When every weight strictly exceeds `R` (`0 < w i` and `R < w i`), `weightedLogCard w R = 0`. -/
theorem weightedLogCard_eq_zero_of_lt {w : ι → ℝ} (hw : ∀ i, 0 < w i) {R : ℝ}
    (hlt : ∀ i, R < w i) : weightedLogCard w R = 0 := by
  rw [weightedLogCard, weightedBoxCard_eq_one_of_lt hw hlt, Nat.cast_one, Real.log_one]

/-- Orthogonal direct-sum multiplicativity of `weightedBoxCard` on `ι₁ ⊕ ι₂`. -/
@[scoped simp] theorem weightedBoxCard_sumElim (w₁ : ι₁ → ℝ) (w₂ : ι₂ → ℝ) (R : ℝ) :
    weightedBoxCard (Sum.elim w₁ w₂) R = weightedBoxCard w₁ R * weightedBoxCard w₂ R := by
  simp [weightedBoxCard, Fintype.prod_sum_type]

/-- Orthogonal direct-sum additivity of `weightedLogCard` on `ι₁ ⊕ ι₂`. -/
@[scoped simp] theorem weightedLogCard_sumElim (w₁ : ι₁ → ℝ) (w₂ : ι₂ → ℝ) (R : ℝ) :
    weightedLogCard (Sum.elim w₁ w₂) R = weightedLogCard w₁ R + weightedLogCard w₂ R := by
  have h₁ : (weightedBoxCard w₁ R : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (weightedBoxCard_pos w₁ R).ne'
  have h₂ : (weightedBoxCard w₂ R : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (weightedBoxCard_pos w₂ R).ne'
  rw [weightedLogCard, weightedBoxCard_sumElim, Nat.cast_mul, Real.log_mul h₁ h₂,
    ← weightedLogCard, ← weightedLogCard]

/-- Reindexing invariance of `weightedBoxCard`. -/
theorem weightedBoxCard_reindex (e : ι₁ ≃ ι₂) (w : ι₂ → ℝ) (R : ℝ) :
    weightedBoxCard (w ∘ e) R = weightedBoxCard w R :=
  Fintype.prod_equiv e (fun i ↦ 2 * Nat.floor (R / w (e i)) + 1)
    (fun j ↦ 2 * Nat.floor (R / w j) + 1) fun _ ↦ rfl

/-- Reindexing invariance of `weightedLogCard`. -/
theorem weightedLogCard_reindex (e : ι₁ ≃ ι₂) (w : ι₂ → ℝ) (R : ℝ) :
    weightedLogCard (w ∘ e) R = weightedLogCard w R := by
  rw [weightedLogCard, weightedBoxCard_reindex, ← weightedLogCard]

/-- Simultaneous positive scaling invariance of `weightedBoxCard`. -/
theorem weightedBoxCard_scale (w : ι → ℝ) (R : ℝ) {s : ℝ} (hs : 0 < s) :
    weightedBoxCard (fun i ↦ s * w i) (s * R) = weightedBoxCard w R := by
  simp only [weightedBoxCard, mul_div_mul_left _ _ hs.ne']

/-- Simultaneous positive scaling invariance of `weightedLogCard`. -/
theorem weightedLogCard_scale (w : ι → ℝ) (R : ℝ) {s : ℝ} (hs : 0 < s) :
    weightedLogCard (fun i ↦ s * w i) (s * R) = weightedLogCard w R := by
  rw [weightedLogCard, weightedBoxCard_scale w R hs, ← weightedLogCard]

/-- Expressing exponential rescaling `e^{-t} * w i` at radius `1` as radius scaling `R = e^t`. -/
theorem weightedLogCard_exp_neg_mul_one (w : ι → ℝ) (t : ℝ) :
    weightedLogCard (fun i ↦ Real.exp (-t) * w i) 1 = weightedLogCard w (Real.exp t) := by
  have hscale := weightedLogCard_scale w (Real.exp t) (Real.exp_pos (-t))
  rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at hscale
  exact hscale

/-- Monotonicity of `weightedBoxCard` in `R` when weights are nonnegative. -/
theorem weightedBoxCard_mono_radius {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) {R₁ R₂ : ℝ}
    (hR : R₁ ≤ R₂) : weightedBoxCard w R₁ ≤ weightedBoxCard w R₂ := by
  refine Finset.prod_le_prod fun i _ ↦ ?_
  have hfl := Nat.floor_mono (div_le_div_of_nonneg_right hR (hw i))
  omega

/-- Monotonicity of `weightedLogCard` in `R` when weights are nonnegative. -/
theorem weightedLogCard_mono_radius {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) {R₁ R₂ : ℝ}
    (hR : R₁ ≤ R₂) : weightedLogCard w R₁ ≤ weightedLogCard w R₂ := by
  refine Real.log_le_log (Nat.cast_pos.mpr (weightedBoxCard_pos w R₁)) ?_
  exact_mod_cast weightedBoxCard_mono_radius hw hR

/-- Antitonicity of `weightedBoxCard` in positive coordinate weights when `0 ≤ R`. -/
theorem weightedBoxCard_anti_weight {w₁ w₂ : ι → ℝ} (hw₁ : ∀ i, 0 < w₁ i)
    (hle : ∀ i, w₁ i ≤ w₂ i) {R : ℝ} (hR : 0 ≤ R) :
    weightedBoxCard w₂ R ≤ weightedBoxCard w₁ R := by
  refine Finset.prod_le_prod fun i _ ↦ ?_
  have hfl := Nat.floor_mono (div_le_div_of_nonneg_left hR (hw₁ i) (hle i))
  omega

/-- Antitonicity of `weightedLogCard` in positive coordinate weights when `0 ≤ R`. -/
theorem weightedLogCard_anti_weight {w₁ w₂ : ι → ℝ} (hw₁ : ∀ i, 0 < w₁ i)
    (hle : ∀ i, w₁ i ≤ w₂ i) {R : ℝ} (hR : 0 ≤ R) :
    weightedLogCard w₂ R ≤ weightedLogCard w₁ R := by
  refine Real.log_le_log (Nat.cast_pos.mpr (weightedBoxCard_pos w₂ R)) ?_
  exact_mod_cast weightedBoxCard_anti_weight hw₁ hle hR

/-- Decomposing `weightedLogCard w R` as the coordinate sum of `Real.log (2 * ⌊R / w i⌋ + 1)`. -/
theorem weightedLogCard_eq_sum_log (w : ι → ℝ) (R : ℝ) :
    weightedLogCard w R = ∑ i, Real.log ((2 * Nat.floor (R / w i) + 1 : ℕ) : ℝ) := by
  rw [weightedLogCard, weightedBoxCard, Nat.cast_prod,
    Real.log_prod fun i _ ↦ Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)]

private lemma sum_log_div_eq {w : ι → ℝ} (hw : ∀ i, 0 < w i) {R : ℝ} (hR : 0 < R) :
    ∑ i, Real.log (R / w i) = weightedArithChi w + (Fintype.card ι : ℝ) * Real.log R := by
  have hlog : ∀ i : ι, Real.log (R / w i) = Real.log R - Real.log (w i) :=
    fun i ↦ Real.log_div hR.ne' (hw i).ne'
  simp only [hlog, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    weightedArithChi]
  ring

private lemma factor_bounds_of_one_le {x : ℝ} (hx : 1 ≤ x) :
    x < ((2 * Nat.floor x + 1 : ℕ) : ℝ) ∧ ((2 * Nat.floor x + 1 : ℕ) : ℝ) ≤ 3 * x := by
  have hfl_lt : x < (Nat.floor x : ℝ) + 1 := Nat.lt_floor_add_one x
  have hfl_le : (Nat.floor x : ℝ) ≤ x := Nat.floor_le (le_trans zero_le_one hx)
  have hfl_nonneg : 0 ≤ (Nat.floor x : ℝ) := Nat.cast_nonneg _
  push_cast
  exact ⟨by linarith, by linarith⟩

/-- **Small-Minima Lower Bound**: when every weight satisfies `0 < w i` and `w i ≤ R`,
`weightedArithChi w + (Fintype.card ι : ℝ) * Real.log R ≤ weightedLogCard w R`. -/
theorem weightedArithChi_add_le_weightedLogCard {w : ι → ℝ} (hw : ∀ i, 0 < w i) {R : ℝ}
    (hwR : ∀ i, w i ≤ R) :
    weightedArithChi w + (Fintype.card ι : ℝ) * Real.log R ≤ weightedLogCard w R := by
  by_cases hι : Nonempty ι
  · obtain ⟨i₀⟩ := hι
    rw [← sum_log_div_eq hw (lt_of_lt_of_le (hw i₀) (hwR i₀)), weightedLogCard_eq_sum_log]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have h1 : 1 ≤ R / w i := (one_le_div (hw i)).mpr (hwR i)
    exact Real.log_le_log (lt_of_lt_of_le zero_lt_one h1) (factor_bounds_of_one_le h1).1.le
  · have hEmpty : IsEmpty ι := not_nonempty_iff.mp hι
    simp

/-- Strict Small-Minima Lower Bound on a nonempty index type `[Nonempty ι]`. -/
theorem weightedArithChi_add_lt_weightedLogCard [Nonempty ι] {w : ι → ℝ} (hw : ∀ i, 0 < w i)
    {R : ℝ} (hwR : ∀ i, w i ≤ R) :
    weightedArithChi w + (Fintype.card ι : ℝ) * Real.log R < weightedLogCard w R := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  rw [← sum_log_div_eq hw (lt_of_lt_of_le (hw i₀) (hwR i₀)), weightedLogCard_eq_sum_log]
  refine Finset.sum_lt_sum (fun i _ ↦ ?_) ⟨i₀, Finset.mem_univ i₀, ?_⟩
  · have h1 : 1 ≤ R / w i := (one_le_div (hw i)).mpr (hwR i)
    exact Real.log_le_log (lt_of_lt_of_le zero_lt_one h1) (factor_bounds_of_one_le h1).1.le
  · have h1 : 1 ≤ R / w i₀ := (one_le_div (hw i₀)).mpr (hwR i₀)
    exact Real.log_lt_log (lt_of_lt_of_le zero_lt_one h1) (factor_bounds_of_one_le h1).1

/-- **Small-Minima Upper Bound**: when every weight satisfies `0 < w i` and `w i ≤ R`,
`weightedLogCard w R` is bounded above by
`weightedArithChi w + (Fintype.card ι : ℝ) * Real.log R + (Fintype.card ι : ℝ) * Real.log 3`. -/
theorem weightedLogCard_le_weightedArithChi_add {w : ι → ℝ} (hw : ∀ i, 0 < w i) {R : ℝ}
    (hwR : ∀ i, w i ≤ R) :
    weightedLogCard w R ≤
      weightedArithChi w + (Fintype.card ι : ℝ) * Real.log R +
        (Fintype.card ι : ℝ) * Real.log 3 := by
  by_cases hι : Nonempty ι
  · obtain ⟨i₀⟩ := hι
    have hR : 0 < R := lt_of_lt_of_le (hw i₀) (hwR i₀)
    have hsum_rhs :
        ∑ i, Real.log (3 * (R / w i)) =
          weightedArithChi w + (Fintype.card ι : ℝ) * Real.log R +
            (Fintype.card ι : ℝ) * Real.log 3 := by
      have hlog : ∀ i : ι, Real.log (3 * (R / w i)) = Real.log 3 + Real.log (R / w i) :=
        fun i ↦ Real.log_mul (by norm_num) (div_pos hR (hw i)).ne'
      simp only [hlog, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        sum_log_div_eq hw hR]
      ring
    rw [← hsum_rhs, weightedLogCard_eq_sum_log]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have h1 : 1 ≤ R / w i := (one_le_div (hw i)).mpr (hwR i)
    have hpos : 0 < ((2 * Nat.floor (R / w i) + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos _)
    exact Real.log_le_log hpos (factor_bounds_of_one_le h1).2
  · have hEmpty : IsEmpty ι := not_nonempty_iff.mp hι
    simp

/-- Combined absolute deviation bound at radius `R` in the small-minima regime. -/
theorem weightedLogCard_sub_weightedArithChi_add_abs_le {w : ι → ℝ} (hw : ∀ i, 0 < w i) {R : ℝ}
    (hwR : ∀ i, w i ≤ R) :
    |weightedLogCard w R - (weightedArithChi w + (Fintype.card ι : ℝ) * Real.log R)| ≤
      (Fintype.card ι : ℝ) * Real.log 3 := by
  have hlow := weightedArithChi_add_le_weightedLogCard hw hwR
  have hupp := weightedLogCard_le_weightedArithChi_add hw hwR
  have hlog3 : 0 ≤ (Fintype.card ι : ℝ) * Real.log 3 :=
    mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by norm_num))
  rw [abs_le]
  exact ⟨by linarith, by linarith⟩

/-- Unit-ball small-minima lower bound (`R = 1`). -/
theorem weightedArithChi_le_weightedLogCard_one {w : ι → ℝ} (hw : ∀ i, 0 < w i ∧ w i ≤ 1) :
    weightedArithChi w ≤ weightedLogCard w 1 := by
  simpa using weightedArithChi_add_le_weightedLogCard (fun i ↦ (hw i).1) (fun i ↦ (hw i).2)

/-- Unit-ball small-minima upper bound (`R = 1`). -/
theorem weightedLogCard_one_le_weightedArithChi_add {w : ι → ℝ} (hw : ∀ i, 0 < w i ∧ w i ≤ 1) :
    weightedLogCard w 1 ≤ weightedArithChi w + (Fintype.card ι : ℝ) * Real.log 3 := by
  simpa using weightedLogCard_le_weightedArithChi_add (fun i ↦ (hw i).1) (fun i ↦ (hw i).2)

/-- **Unit-Ball Quantitative Gillet–Soulé Comparison**: whenever `∀ i, 0 < w i ∧ w i ≤ 1`,
`|weightedLogCard w 1 - weightedArithChi w| ≤ (Fintype.card ι : ℝ) * Real.log 3`. -/
theorem weightedLogCard_one_sub_weightedArithChi_abs_le {w : ι → ℝ}
    (hw : ∀ i, 0 < w i ∧ w i ≤ 1) :
    |weightedLogCard w 1 - weightedArithChi w| ≤ (Fintype.card ι : ℝ) * Real.log 3 := by
  simpa using
    weightedLogCard_sub_weightedArithChi_add_abs_le (fun i ↦ (hw i).1) (fun i ↦ (hw i).2)

end SmallMinimaComparison

/-! ### 3. General Gillet–Soulé Positive-Part and Sublattice Supremum Bounds -/

section PositiveSublattice

/-- Relative logarithmic Euler characteristic $\sum_{i \in S} \log(R / w_i)$ of the coordinate
sublattice indexed by `S : Finset ι`. -/
noncomputable def positiveSublatticeTerm {ι : Type u} (w : ι → ℝ) (R : ℝ) (S : Finset ι) : ℝ :=
  ∑ i ∈ S, Real.log (R / w i)

/-- Definitional unfolding of `positiveSublatticeTerm`. -/
theorem positiveSublatticeTerm_def {ι : Type u} (w : ι → ℝ) (R : ℝ) (S : Finset ι) :
    positiveSublatticeTerm w R S = ∑ i ∈ S, Real.log (R / w i) := rfl

/-- Empty-subset evaluation of `positiveSublatticeTerm`. -/
theorem positiveSublatticeTerm_empty {ι : Type u} (w : ι → ℝ) (R : ℝ) :
    positiveSublatticeTerm w R ∅ = 0 := by simp [positiveSublatticeTerm]

/-- Expressing `positiveSublatticeTerm w R S` as the sublattice Arakelov Euler characteristic plus
`(S.card : ℝ) * Real.log R` when `0 < R` and `0 < w i` on `S`. -/
theorem positiveSublatticeTerm_eq_weightedArithChi {ι : Type u} {w : ι → ℝ} {R : ℝ}
    {S : Finset ι} (hR : 0 < R) (hw : ∀ i ∈ S, 0 < w i) :
    positiveSublatticeTerm w R S =
      weightedArithChi (fun i : S ↦ w i) + (S.card : ℝ) * Real.log R := by
  rw [positiveSublatticeTerm, weightedArithChi, Finset.univ_eq_attach,
    Finset.sum_attach S fun i ↦ Real.log (w i)]
  have hcongr : ∑ i ∈ S, Real.log (R / w i) = ∑ i ∈ S, (Real.log R - Real.log (w i)) :=
    Finset.sum_congr rfl fun i hi ↦ Real.log_div hR.ne' (hw i hi).ne'
  rw [hcongr, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
  ring

variable {ι : Type u} [Fintype ι] {ι₁ : Type u} {ι₂ : Type v} [Fintype ι₁] [Fintype ι₂]

/-- The **positive-part sublattice Euler characteristic**
$\widehat{\chi}_+(w, R) := \sum_{i \in \iota} \max(0, \log(R / w_i))$. -/
noncomputable def positiveSublatticeChi (w : ι → ℝ) (R : ℝ) : ℝ := ∑ i, max 0 (Real.log (R / w i))

/-- Definitional unfolding of `positiveSublatticeChi`. -/
theorem positiveSublatticeChi_def (w : ι → ℝ) (R : ℝ) :
    positiveSublatticeChi w R = ∑ i, max 0 (Real.log (R / w i)) := rfl

/-- The active coordinate subset `{i : ι | 0 ≤ Real.log (R / w i)}` maximizing the coordinate
sublattice Euler characteristic. -/
noncomputable def positiveSublatticeActiveSet (w : ι → ℝ) (R : ℝ) : Finset ι :=
  @Finset.filter ι (fun i ↦ 0 ≤ Real.log (R / w i)) (Classical.decPred _) Finset.univ

/-- Definitional unfolding of `positiveSublatticeActiveSet`. -/
theorem positiveSublatticeActiveSet_def (w : ι → ℝ) (R : ℝ) :
    positiveSublatticeActiveSet w R =
      @Finset.filter ι (fun i ↦ 0 ≤ Real.log (R / w i)) (Classical.decPred _) Finset.univ := rfl

/-- On an empty index type, `positiveSublatticeChi w R = 0`. -/
@[scoped simp] theorem positiveSublatticeChi_empty [IsEmpty ι] (w : ι → ℝ) (R : ℝ) :
    positiveSublatticeChi w R = 0 := by simp [positiveSublatticeChi]

/-- Orthogonal direct-sum additivity of `positiveSublatticeChi` on `ι₁ ⊕ ι₂`. -/
@[scoped simp] theorem positiveSublatticeChi_sumElim (w₁ : ι₁ → ℝ) (w₂ : ι₂ → ℝ) (R : ℝ) :
    positiveSublatticeChi (Sum.elim w₁ w₂) R =
      positiveSublatticeChi w₁ R + positiveSublatticeChi w₂ R := by
  simp [positiveSublatticeChi, Fintype.sum_sum_type]

/-- Reindexing invariance of `positiveSublatticeChi`. -/
theorem positiveSublatticeChi_reindex (e : ι₁ ≃ ι₂) (w : ι₂ → ℝ) (R : ℝ) :
    positiveSublatticeChi (w ∘ e) R = positiveSublatticeChi w R :=
  Fintype.sum_equiv e (fun i ↦ max 0 (Real.log (R / w (e i))))
    (fun j ↦ max 0 (Real.log (R / w j))) fun _ ↦ rfl

/-- Unconditional nonnegativity of `positiveSublatticeChi w R`. -/
theorem positiveSublatticeChi_nonneg (w : ι → ℝ) (R : ℝ) : 0 ≤ positiveSublatticeChi w R :=
  Finset.sum_nonneg fun _ _ ↦ le_max_left 0 _

/-- Simultaneous positive scaling invariance of `positiveSublatticeChi`. -/
theorem positiveSublatticeChi_scale (w : ι → ℝ) (R : ℝ) {s : ℝ} (hs : 0 < s) :
    positiveSublatticeChi (fun i ↦ s * w i) (s * R) = positiveSublatticeChi w R := by
  simp only [positiveSublatticeChi, mul_div_mul_left _ _ hs.ne']

/-- Monotonicity of `positiveSublatticeChi` in `0 < R₁ ≤ R₂` for `0 < w i`. -/
theorem positiveSublatticeChi_mono_radius {w : ι → ℝ} (hw : ∀ i, 0 < w i) {R₁ R₂ : ℝ}
    (hR₁ : 0 < R₁) (hR : R₁ ≤ R₂) :
    positiveSublatticeChi w R₁ ≤ positiveSublatticeChi w R₂ := by
  refine Finset.sum_le_sum fun i _ ↦ max_le_max_left 0 ?_
  exact Real.log_le_log (div_pos hR₁ (hw i)) (div_le_div_of_nonneg_right hR (hw i).le)

/-- Antitonicity of `positiveSublatticeChi` in `0 < w₁ i ≤ w₂ i` for `0 < R`. -/
theorem positiveSublatticeChi_anti_weight {w₁ w₂ : ι → ℝ} (hw₁ : ∀ i, 0 < w₁ i)
    (hle : ∀ i, w₁ i ≤ w₂ i) {R : ℝ} (hR : 0 < R) :
    positiveSublatticeChi w₂ R ≤ positiveSublatticeChi w₁ R := by
  refine Finset.sum_le_sum fun i _ ↦ max_le_max_left 0 ?_
  exact Real.log_le_log (div_pos hR (lt_of_lt_of_le (hw₁ i) (hle i)))
    (div_le_div_of_nonneg_left hR.le (hw₁ i) (hle i))

/-- Membership characterization of `positiveSublatticeActiveSet`. -/
theorem positiveSublatticeActiveSet_mem_iff (w : ι → ℝ) (R : ℝ) (i : ι) :
    i ∈ positiveSublatticeActiveSet w R ↔ 0 ≤ Real.log (R / w i) := by
  simp [positiveSublatticeActiveSet]

/-- For positive weights and `0 < R`, `i ∈ positiveSublatticeActiveSet w R` iff `w i ≤ R`. -/
theorem positiveSublatticeActiveSet_mem_iff_le {w : ι → ℝ} (hw : ∀ i, 0 < w i) {R : ℝ}
    (hR : 0 < R) (i : ι) :
    i ∈ positiveSublatticeActiveSet w R ↔ w i ≤ R := by
  rw [positiveSublatticeActiveSet_mem_iff]
  refine ⟨fun hlog ↦ ?_, fun hle ↦ Real.log_nonneg ((one_le_div (hw i)).mpr hle)⟩
  by_contra! hlt
  linarith [Real.log_neg (div_pos hR (hw i)) ((div_lt_one (hw i)).mpr hlt)]

/-- Every coordinate subset sum `∑ i ∈ S, Real.log (R / w i)` is bounded above by
`positiveSublatticeChi w R`. -/
theorem positiveSublatticeTerm_le_positiveSublatticeChi (w : ι → ℝ) (R : ℝ) (S : Finset ι) :
    ∑ i ∈ S, Real.log (R / w i) ≤ positiveSublatticeChi w R :=
  (Finset.sum_le_sum fun _ _ ↦ le_max_right 0 _).trans
    (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ le_max_left 0 _)

/-- The active coordinate subset `positiveSublatticeActiveSet w R` achieves equality in
`positiveSublatticeChi w R`. -/
theorem positiveSublatticeChi_eq_sum_activeSet (w : ι → ℝ) (R : ℝ) :
    ∑ i ∈ positiveSublatticeActiveSet w R, Real.log (R / w i) = positiveSublatticeChi w R := by
  have hcongr :
      ∑ i ∈ positiveSublatticeActiveSet w R, Real.log (R / w i) =
        ∑ i ∈ positiveSublatticeActiveSet w R, max 0 (Real.log (R / w i)) :=
    Finset.sum_congr rfl fun i hi ↦
      (max_eq_right ((positiveSublatticeActiveSet_mem_iff w R i).mp hi)).symm
  rw [hcongr, positiveSublatticeChi]
  refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ ?_
  exact max_eq_left (lt_of_not_ge ((positiveSublatticeActiveSet_mem_iff w R i).not.mp hi)).le

/-- **Exact Coordinate-Sublattice Supremum Identity**: `positiveSublatticeChi w R` equals the
maximum over all coordinate subsets `S : Finset ι` of `∑ i ∈ S, Real.log (R / w i)`. -/
theorem positiveSublatticeChi_eq_sup'_finset (w : ι → ℝ) (R : ℝ) :
    positiveSublatticeChi w R =
      Finset.univ.sup' ⟨∅, Finset.mem_univ ∅⟩ (fun S : Finset ι ↦ ∑ i ∈ S, Real.log (R / w i)) := by
  refine le_antisymm ?_ ?_
  · rw [← positiveSublatticeChi_eq_sum_activeSet w R]
    exact Finset.le_sup' (fun S : Finset ι ↦ ∑ i ∈ S, Real.log (R / w i))
      (Finset.mem_univ (positiveSublatticeActiveSet w R))
  · exact Finset.sup'_le ⟨∅, Finset.mem_univ ∅⟩ _
      fun S _ ↦ positiveSublatticeTerm_le_positiveSublatticeChi w R S

/-- Order-theoretic maximum characterization of `positiveSublatticeChi w R` over `Finset ι`. -/
theorem positiveSublatticeChi_isGreatest_range (w : ι → ℝ) (R : ℝ) :
    IsGreatest (Set.range fun S : Finset ι ↦ ∑ i ∈ S, Real.log (R / w i))
      (positiveSublatticeChi w R) := by
  refine ⟨⟨positiveSublatticeActiveSet w R, positiveSublatticeChi_eq_sum_activeSet w R⟩, ?_⟩
  rintro _ ⟨S, rfl⟩
  exact positiveSublatticeTerm_le_positiveSublatticeChi w R S

/-- Lower bound comparing `positiveSublatticeChi w R` with the full lattice Euler characteristic. -/
theorem positiveSublatticeChi_ge_weightedArithChi_add {w : ι → ℝ} (hw : ∀ i, 0 < w i) {R : ℝ}
    (hR : 0 < R) :
    weightedArithChi w + (Fintype.card ι : ℝ) * Real.log R ≤ positiveSublatticeChi w R := by
  rw [← sum_log_div_eq hw hR]
  exact positiveSublatticeTerm_le_positiveSublatticeChi w R Finset.univ

/-- Characterization: `positiveSublatticeChi w R` equals
`weightedArithChi w + (Fintype.card ι : ℝ) * Real.log R` iff `∀ i, w i ≤ R`. -/
theorem positiveSublatticeChi_eq_weightedArithChi_add_iff {w : ι → ℝ} (hw : ∀ i, 0 < w i) {R : ℝ}
    (hR : 0 < R) :
    positiveSublatticeChi w R = weightedArithChi w + (Fintype.card ι : ℝ) * Real.log R ↔
      ∀ i, w i ≤ R := by
  rw [← sum_log_div_eq hw hR, positiveSublatticeChi]
  constructor
  · intro heq i
    have hterm_eq :=
      (Finset.sum_eq_sum_iff_of_le fun j _ ↦ le_max_right 0 _).mp heq.symm i (Finset.mem_univ i)
    have hi : 0 ≤ Real.log (R / w i) := by linarith [le_max_left 0 (Real.log (R / w i))]
    exact (positiveSublatticeActiveSet_mem_iff_le hw hR i).mp
      ((positiveSublatticeActiveSet_mem_iff w R i).mpr hi)
  · intro hle
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    exact max_eq_right (Real.log_nonneg ((one_le_div (hw i)).mpr (hle i)))

/-- **General Gillet–Soulé Positive-Part Lower Bound**: for all `0 < w i` and `0 < R` (without
`w i ≤ R`), `positiveSublatticeChi w R ≤ weightedLogCard w R`. -/
theorem positiveSublatticeChi_le_weightedLogCard {w : ι → ℝ} (hw : ∀ i, 0 < w i) {R : ℝ}
    (hR : 0 < R) :
    positiveSublatticeChi w R ≤ weightedLogCard w R := by
  rw [positiveSublatticeChi, weightedLogCard_eq_sum_log]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  by_cases hle : w i ≤ R
  · have h1 : 1 ≤ R / w i := (one_le_div (hw i)).mpr hle
    rw [max_eq_right (Real.log_nonneg h1)]
    exact Real.log_le_log (lt_of_lt_of_le zero_lt_one h1) (factor_bounds_of_one_le h1).1.le
  · push Not at hle
    have hdiv : R / w i < 1 := (div_lt_one (hw i)).mpr hle
    rw [max_eq_left (Real.log_neg (div_pos hR (hw i)) hdiv).le, Nat.floor_eq_zero.mpr hdiv]
    simp

/-- Active-rank refinement of the Gillet–Soulé upper bound: only active coordinates (`w i ≤ R`)
contribute to the `Real.log 3` error. -/
theorem weightedLogCard_le_positiveSublatticeChi_add_activeCard {w : ι → ℝ} (hw : ∀ i, 0 < w i)
    {R : ℝ} (hR : 0 < R) :
    weightedLogCard w R ≤
      positiveSublatticeChi w R +
        ((positiveSublatticeActiveSet w R).card : ℝ) * Real.log 3 := by
  classical
  have hind :
      ((positiveSublatticeActiveSet w R).card : ℝ) * Real.log 3 =
        ∑ i : ι, if i ∈ positiveSublatticeActiveSet w R then Real.log 3 else 0 := by
    have hconst :
        ((positiveSublatticeActiveSet w R).card : ℝ) * Real.log 3 =
          ∑ _i ∈ positiveSublatticeActiveSet w R, Real.log 3 := by
      rw [Finset.sum_const, nsmul_eq_mul]
    rw [hconst]
    have hcongr :
        ∑ i ∈ positiveSublatticeActiveSet w R, Real.log 3 =
          ∑ i ∈ positiveSublatticeActiveSet w R,
            if i ∈ positiveSublatticeActiveSet w R then Real.log 3 else 0 :=
      Finset.sum_congr rfl fun i hi ↦ by simp [hi]
    rw [hcongr]
    exact Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ by simp [hi]
  rw [weightedLogCard_eq_sum_log, positiveSublatticeChi, hind, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  by_cases hmem : i ∈ positiveSublatticeActiveSet w R
  · simp only [hmem, ↓reduceIte]
    have hle : w i ≤ R := (positiveSublatticeActiveSet_mem_iff_le hw hR i).mp hmem
    have h1 : 1 ≤ R / w i := (one_le_div (hw i)).mpr hle
    rw [max_eq_right (Real.log_nonneg h1)]
    have hpos : 0 < ((2 * Nat.floor (R / w i) + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos _)
    have hlog3 : Real.log (R / w i) + Real.log 3 = Real.log (3 * (R / w i)) := by
      rw [Real.log_mul (by norm_num) (div_pos hR (hw i)).ne']
      ring
    rw [hlog3]
    exact Real.log_le_log hpos (factor_bounds_of_one_le h1).2
  · simp only [hmem, ↓reduceIte, add_zero]
    have hnotle : R < w i :=
      lt_of_not_ge ((positiveSublatticeActiveSet_mem_iff_le hw hR i).not.mp hmem)
    have hdiv : R / w i < 1 := (div_lt_one (hw i)).mpr hnotle
    rw [max_eq_left (Real.log_neg (div_pos hR (hw i)) hdiv).le, Nat.floor_eq_zero.mpr hdiv]
    simp

/-- **General Gillet–Soulé Positive-Part Upper Bound**: for all `0 < w i` and `0 < R` (without
any `w i ≤ R` hypothesis), `weightedLogCard w R` is bounded above by
`positiveSublatticeChi w R + (Fintype.card ι : ℝ) * Real.log 3`. -/
theorem weightedLogCard_le_positiveSublatticeChi_add {w : ι → ℝ} (hw : ∀ i, 0 < w i) {R : ℝ}
    (hR : 0 < R) :
    weightedLogCard w R ≤ positiveSublatticeChi w R + (Fintype.card ι : ℝ) * Real.log 3 := by
  have hcard : ((positiveSublatticeActiveSet w R).card : ℝ) ≤ (Fintype.card ι : ℝ) := by
    exact_mod_cast Finset.card_le_univ (positiveSublatticeActiveSet w R)
  have hlog3 : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  have hmul := mul_le_mul_of_nonneg_right hcard hlog3
  linarith [weightedLogCard_le_positiveSublatticeChi_add_activeCard hw hR]

/-- Combined absolute deviation `|weightedLogCard w R - positiveSublatticeChi w R| ≤ d log 3`
for arbitrary positive weights `0 < w i` and `0 < R`. -/
theorem weightedLogCard_sub_positiveSublatticeChi_abs_le {w : ι → ℝ} (hw : ∀ i, 0 < w i) {R : ℝ}
    (hR : 0 < R) :
    |weightedLogCard w R - positiveSublatticeChi w R| ≤ (Fintype.card ι : ℝ) * Real.log 3 := by
  have hlow := positiveSublatticeChi_le_weightedLogCard hw hR
  have hupp := weightedLogCard_le_positiveSublatticeChi_add hw hR
  have hlog3 : 0 ≤ (Fintype.card ι : ℝ) * Real.log 3 :=
    mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by norm_num))
  rw [abs_le]
  exact ⟨by linarith, by linarith⟩

end PositiveSublattice

/-! ### 4. Rescaled Slope Asymptotics and Graded Hilbert–Samuel Transfer -/

section RescaledAsymptotics

/-- Whenever `∀ i, Real.log (w i) ≤ t` and `∀ i, 0 < w i`, the rescaled weights satisfy
`0 < e^{-t} * w i ∧ e^{-t} * w i ≤ 1`. -/
theorem weightedRescaled_pos_and_le_one {ι : Type u} {w : ι → ℝ} (hw : ∀ i, 0 < w i) {t : ℝ}
    (ht : ∀ i, Real.log (w i) ≤ t) (i : ι) :
    0 < Real.exp (-t) * w i ∧ Real.exp (-t) * w i ≤ 1 := by
  refine ⟨mul_pos (Real.exp_pos (-t)) (hw i), ?_⟩
  have hw_le : w i ≤ Real.exp t := by
    rw [← Real.exp_log (hw i)]
    exact Real.exp_le_exp.mpr (ht i)
  calc
    Real.exp (-t) * w i ≤ Real.exp (-t) * Real.exp t :=
      mul_le_mul_of_nonneg_left hw_le (Real.exp_pos (-t)).le
    _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]

private lemma tendsto_const_add_div_atTop (a b : ℝ) :
    Filter.Tendsto (fun t : ℝ ↦ a + b / t) Filter.atTop (nhds a) := by
  have h0 : Filter.Tendsto (fun t : ℝ ↦ b / t) Filter.atTop (nhds (0 : ℝ)) :=
    (tendsto_const_nhds (x := b)).div_atTop Filter.tendsto_id
  simpa using (tendsto_const_nhds (x := a)).add h0

private lemma tendsto_const_add_div_natCast (a b : ℝ) :
    Filter.Tendsto (fun k : ℕ ↦ a + b / (k : ℝ)) Filter.atTop (nhds a) :=
  (tendsto_const_add_div_atTop a b).comp tendsto_natCast_atTop_atTop

variable {ι : Type u} [Fintype ι]

/-- The **maximal logarithmic weight** $\max_{i \in \iota} \log w_i$ (defaulting to `0` when `ι` is
empty) governing entry into the small-minima regime under metric rescaling $e^{-t} w_i$. -/
noncomputable def weightedMaxLog (w : ι → ℝ) : ℝ :=
  if h : (Finset.univ : Finset ι).Nonempty then Finset.univ.sup' h (fun i ↦ Real.log (w i)) else 0

/-- Definitional unfolding of `weightedMaxLog`. -/
theorem weightedMaxLog_def (w : ι → ℝ) :
    weightedMaxLog w =
      if h : (Finset.univ : Finset ι).Nonempty then
        Finset.univ.sup' h (fun i ↦ Real.log (w i))
      else 0 := rfl

/-- On an empty index type, `weightedMaxLog w = 0`. -/
@[scoped simp] theorem weightedMaxLog_empty [IsEmpty ι] (w : ι → ℝ) : weightedMaxLog w = 0 := by
  simp [weightedMaxLog]

/-- Every coordinate logarithmic weight `Real.log (w i)` is bounded above by `weightedMaxLog w`. -/
theorem weightedMaxLog_ge_log (w : ι → ℝ) (i : ι) : Real.log (w i) ≤ weightedMaxLog w := by
  have hne : (Finset.univ : Finset ι).Nonempty := ⟨i, Finset.mem_univ i⟩
  simp only [weightedMaxLog, hne, ↓reduceDIte]
  exact Finset.le_sup' (fun j ↦ Real.log (w j)) (Finset.mem_univ i)

/-- On a nonempty index type, `weightedMaxLog w ≤ t` iff `∀ i, Real.log (w i) ≤ t`. -/
theorem weightedMaxLog_le_iff [Nonempty ι] (w : ι → ℝ) (t : ℝ) :
    weightedMaxLog w ≤ t ↔ ∀ i, Real.log (w i) ≤ t := by
  have hne : (Finset.univ : Finset ι).Nonempty := Finset.univ_nonempty
  simp only [weightedMaxLog, hne, ↓reduceDIte, Finset.sup'_le_iff, Finset.mem_univ,
    forall_true_left]

/-- On a nonempty index type, `weightedMaxLog w` is attained at some coordinate `i : ι`. -/
theorem weightedMaxLog_exists_eq [Nonempty ι] (w : ι → ℝ) :
    ∃ i : ι, Real.log (w i) = weightedMaxLog w := by
  have hne : (Finset.univ : Finset ι).Nonempty := Finset.univ_nonempty
  simp only [weightedMaxLog, hne, ↓reduceDIte]
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' hne (fun j ↦ Real.log (w j))
  exact ⟨i, hi.symm⟩

/-- The **rescaled log-cardinality remainder**
$\mathrm{weightedLogCard}(e^{-t} w, 1) - (\widehat{\chi}(w) + \mathrm{rk}(\iota)\,t)$. -/
noncomputable def weightedRescaledError (w : ι → ℝ) (t : ℝ) : ℝ :=
  weightedLogCard (fun i ↦ Real.exp (-t) * w i) 1 -
    (weightedArithChi w + (Fintype.card ι : ℝ) * t)

/-- Definitional unfolding of `weightedRescaledError`. -/
theorem weightedRescaledError_def (w : ι → ℝ) (t : ℝ) :
    weightedRescaledError w t =
      weightedLogCard (fun i ↦ Real.exp (-t) * w i) 1 -
        (weightedArithChi w + (Fintype.card ι : ℝ) * t) := rfl

/-- **Uniform Rescaled Remainder Bound (Pointwise Form)**: for `0 < w i` and
`∀ i, Real.log (w i) ≤ t`, the difference
`weightedLogCard (fun i ↦ Real.exp (-t) * w i) 1 - (weightedArithChi w + (Fintype.card ι : ℝ) * t)`
lies in `Set.Icc 0 ((Fintype.card ι : ℝ) * Real.log 3)`. -/
theorem weightedRescaledError_mem_Icc_of_forall_le {w : ι → ℝ} (hw : ∀ i, 0 < w i) {t : ℝ}
    (ht : ∀ i, Real.log (w i) ≤ t) :
    weightedLogCard (fun i ↦ Real.exp (-t) * w i) 1 -
        (weightedArithChi w + (Fintype.card ι : ℝ) * t) ∈
      Set.Icc 0 ((Fintype.card ι : ℝ) * Real.log 3) := by
  have hsmall := weightedRescaled_pos_and_le_one hw ht
  have hchi := weightedArithChi_exp_neg_mul hw t
  have hlow := weightedArithChi_le_weightedLogCard_one hsmall
  have hupp := weightedLogCard_one_le_weightedArithChi_add hsmall
  rw [hchi] at hlow hupp
  rw [Set.mem_Icc]
  exact ⟨by linarith, by linarith⟩

/-- **Uniform Rescaled Remainder Bound (`t ≥ weightedMaxLog w`)**: for all `t ≥ weightedMaxLog w`
and `∀ i, 0 < w i`, the rescaled log-cardinality error lies in
`Set.Icc 0 ((Fintype.card ι : ℝ) * Real.log 3)`. -/
theorem weightedRescaledError_mem_Icc {w : ι → ℝ} (hw : ∀ i, 0 < w i) {t : ℝ}
    (ht : weightedMaxLog w ≤ t) :
    weightedLogCard (fun i ↦ Real.exp (-t) * w i) 1 -
        (weightedArithChi w + (Fintype.card ι : ℝ) * t) ∈
      Set.Icc 0 ((Fintype.card ι : ℝ) * Real.log 3) :=
  weightedRescaledError_mem_Icc_of_forall_le hw fun i ↦ le_trans (weightedMaxLog_ge_log w i) ht

/-- **Asymptotic Rescaled Slope Limit**: for any positive weights `w : ι → ℝ` (`∀ i, 0 < w i`),
`weightedLogCard (fun i ↦ Real.exp (-t) * w i) 1 / t` converges to `(Fintype.card ι : ℝ)` as
`t → ∞`. -/
theorem weightedLogCard_exp_neg_div_tendsto {w : ι → ℝ} (hw : ∀ i, 0 < w i) :
    Filter.Tendsto (fun t : ℝ ↦ weightedLogCard (fun i ↦ Real.exp (-t) * w i) 1 / t)
      Filter.atTop (nhds (Fintype.card ι : ℝ)) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (tendsto_const_add_div_atTop (Fintype.card ι : ℝ) (weightedArithChi w))
    (tendsto_const_add_div_atTop (Fintype.card ι : ℝ)
      (weightedArithChi w + (Fintype.card ι : ℝ) * Real.log 3)) ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop (max 1 (weightedMaxLog w))] with t ht
    have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one (le_trans (le_max_left 1 _) ht)
    have hlow := (weightedRescaledError_mem_Icc hw (le_trans (le_max_right 1 _) ht)).1
    have hle :
        weightedArithChi w + (Fintype.card ι : ℝ) * t ≤
          weightedLogCard (fun i ↦ Real.exp (-t) * w i) 1 := by linarith
    have hdiv := div_le_div_of_nonneg_right hle ht_pos.le
    rwa [add_div, mul_div_cancel_right₀ _ ht_pos.ne', add_comm] at hdiv
  · filter_upwards [Filter.eventually_ge_atTop (max 1 (weightedMaxLog w))] with t ht
    have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one (le_trans (le_max_left 1 _) ht)
    have hupp := (weightedRescaledError_mem_Icc hw (le_trans (le_max_right 1 _) ht)).2
    have hle :
        weightedLogCard (fun i ↦ Real.exp (-t) * w i) 1 ≤
          (Fintype.card ι : ℝ) * t +
            (weightedArithChi w + (Fintype.card ι : ℝ) * Real.log 3) := by linarith
    have hdiv := div_le_div_of_nonneg_right hle ht_pos.le
    rwa [add_div, mul_div_cancel_right₀ _ ht_pos.ne'] at hdiv

/-- Radius-growth asymptotic limit: `weightedLogCard w R / Real.log R → Fintype.card ι` as
`R → ∞` for any positive weights `w : ι → ℝ`. -/
theorem weightedLogCard_div_log_tendsto {w : ι → ℝ} (hw : ∀ i, 0 < w i) :
    Filter.Tendsto (fun R : ℝ ↦ weightedLogCard w R / Real.log R)
      Filter.atTop (nhds (Fintype.card ι : ℝ)) := by
  refine ((weightedLogCard_exp_neg_div_tendsto hw).comp Real.tendsto_log_atTop).congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with R hR
  simp only [Function.comp_apply, weightedLogCard_exp_neg_mul_one, Real.exp_log hR]

/-- **Graded Positive-Sublattice Asymptotic Transfer**: if `(Fintype.card (ι k) : ℝ) / scale k → 0`
on positive weights `w k` and positive scales `scale k`, then `weightedLogCard (w k) 1 / scale k`
and `positiveSublatticeChi (w k) 1 / scale k` share the same limit `L`. -/
theorem positiveSublatticeChi_tendsto_iff_weightedLogCard_tendsto {ι : ℕ → Type u}
    [∀ k, Fintype (ι k)] {w : ∀ k, ι k → ℝ} {scale : ℕ → ℝ} {L : ℝ}
    (hw : ∀ᶠ k in Filter.atTop, (∀ i : ι k, 0 < w k i) ∧ 0 < scale k)
    (hcard : Filter.Tendsto (fun k ↦ (Fintype.card (ι k) : ℝ) / scale k) Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun k ↦ weightedLogCard (w k) 1 / scale k) Filter.atTop (nhds L) ↔
      Filter.Tendsto (fun k ↦ positiveSublatticeChi (w k) 1 / scale k) Filter.atTop (nhds L) := by
  have herr :
      Filter.Tendsto
        (fun k ↦ (weightedLogCard (w k) 1 - positiveSublatticeChi (w k) 1) / scale k)
        Filter.atTop (nhds 0) := by
    have hbound :
        Filter.Tendsto (fun k ↦ ((Fintype.card (ι k) : ℝ) / scale k) * Real.log 3)
          Filter.atTop (nhds 0) := by simpa using hcard.mul_const (Real.log 3)
    have hbound_neg :
        Filter.Tendsto (fun k ↦ -(((Fintype.card (ι k) : ℝ) / scale k) * Real.log 3))
          Filter.atTop (nhds 0) := by simpa using hbound.neg
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hbound_neg hbound ?_ ?_
    · filter_upwards [hw] with k ⟨hwk, hsk⟩
      have hlow := (abs_le.mp (weightedLogCard_sub_positiveSublatticeChi_abs_le hwk zero_lt_one)).1
      have hdiv := div_le_div_of_nonneg_right hlow hsk.le
      rwa [neg_div, mul_div_right_comm] at hdiv
    · filter_upwards [hw] with k ⟨hwk, hsk⟩
      have hupp := (abs_le.mp (weightedLogCard_sub_positiveSublatticeChi_abs_le hwk zero_lt_one)).2
      have hdiv := div_le_div_of_nonneg_right hupp hsk.le
      rwa [mul_div_right_comm] at hdiv
  constructor
  · intro hlog
    have hsub := hlog.sub herr
    rw [sub_zero] at hsub
    exact hsub.congr fun _ ↦ by ring
  · intro hpos
    have hadd := hpos.add herr
    rw [add_zero] at hadd
    exact hadd.congr fun _ ↦ by ring

/-- **Graded Ample Hilbert–Samuel Asymptotic Transfer**: when `0 < w k i ∧ w k i ≤ 1` eventually
and `(Fintype.card (ι k) : ℝ) / scale k → 0`, `weightedLogCard (w k) 1 / scale k → L` iff
`weightedArithChi (w k) / scale k → L`. -/
theorem weightedArithChi_tendsto_iff_weightedLogCard_tendsto {ι : ℕ → Type u}
    [∀ k, Fintype (ι k)] {w : ∀ k, ι k → ℝ} {scale : ℕ → ℝ} {L : ℝ}
    (hw : ∀ᶠ k in Filter.atTop, (∀ i : ι k, 0 < w k i ∧ w k i ≤ 1) ∧ 0 < scale k)
    (hcard : Filter.Tendsto (fun k ↦ (Fintype.card (ι k) : ℝ) / scale k) Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun k ↦ weightedLogCard (w k) 1 / scale k) Filter.atTop (nhds L) ↔
      Filter.Tendsto (fun k ↦ weightedArithChi (w k) / scale k) Filter.atTop (nhds L) := by
  have hw_pos : ∀ᶠ k in Filter.atTop, (∀ i : ι k, 0 < w k i) ∧ 0 < scale k := by
    filter_upwards [hw] with k ⟨hk, hsk⟩
    exact ⟨fun i ↦ (hk i).1, hsk⟩
  rw [positiveSublatticeChi_tendsto_iff_weightedLogCard_tendsto hw_pos hcard]
  refine Filter.tendsto_congr' ?_
  filter_upwards [hw] with k ⟨hk, _⟩
  have heq := (positiveSublatticeChi_eq_weightedArithChi_add_iff
    (fun i ↦ (hk i).1) zero_lt_one).mpr (fun i ↦ (hk i).2)
  rw [Real.log_one, mul_zero, add_zero] at heq
  rw [heq]

/-- Polynomial degree-`d` rank specialization: if `Fintype.card (ι k) ≤ C * (k + 1) ^ d` and
`0 < w k i ≤ 1`, then `(weightedLogCard (w k) 1 - weightedArithChi (w k)) / k ^ (d + 1) → 0`. -/
theorem weightedLogCard_sub_weightedArithChi_div_pow_tendsto_zero {ι : ℕ → Type u}
    [∀ k, Fintype (ι k)] {w : ∀ k, ι k → ℝ} {C d : ℕ}
    (hw : ∀ k (i : ι k), 0 < w k i ∧ w k i ≤ 1)
    (hrank : ∀ k, Fintype.card (ι k) ≤ C * (k + 1) ^ d) :
    Filter.Tendsto
      (fun k : ℕ ↦ (weightedLogCard (w k) 1 - weightedArithChi (w k)) / (k : ℝ) ^ (d + 1))
      Filter.atTop (nhds 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_const_add_div_natCast 0 ((C : ℝ) * (2 : ℝ) ^ d * Real.log 3)) ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop 1] with k _
    exact div_nonneg (sub_nonneg.mpr (weightedArithChi_le_weightedLogCard_one (hw k)))
      (pow_nonneg (Nat.cast_nonneg k) (d + 1))
  · filter_upwards [Filter.eventually_ge_atTop 1] with k hk
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
    have hk1_le : (k : ℝ) + 1 ≤ 2 * (k : ℝ) := by
      have h1 : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk
      linarith
    have hpow_le : ((k : ℝ) + 1) ^ d ≤ (2 : ℝ) ^ d * (k : ℝ) ^ d := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by positivity) hk1_le d
    have hcard_le : (Fintype.card (ι k) : ℝ) ≤ (C : ℝ) * (2 : ℝ) ^ d * (k : ℝ) ^ d := by
      have hr : (Fintype.card (ι k) : ℝ) ≤ (C : ℝ) * ((k : ℝ) + 1) ^ d := by
        exact_mod_cast hrank k
      linarith [mul_le_mul_of_nonneg_left hpow_le (Nat.cast_nonneg C)]
    have hupp := weightedLogCard_one_le_weightedArithChi_add (hw k)
    have hlog3 : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
    have hnum_le :
        weightedLogCard (w k) 1 - weightedArithChi (w k) ≤
          ((C : ℝ) * (2 : ℝ) ^ d * Real.log 3) * (k : ℝ) ^ d := by
      linarith [mul_le_mul_of_nonneg_right hcard_le hlog3]
    have hk_pow_pos : 0 < (k : ℝ) ^ (d + 1) := pow_pos hk_pos (d + 1)
    have hdiv := div_le_div_of_nonneg_right hnum_le hk_pow_pos.le
    have hsimp :
        (((C : ℝ) * (2 : ℝ) ^ d * Real.log 3) * (k : ℝ) ^ d) / (k : ℝ) ^ (d + 1) =
          0 + ((C : ℝ) * (2 : ℝ) ^ d * Real.log 3) / (k : ℝ) := by
      rw [zero_add, pow_succ]
      field_simp [hk_pos.ne', (pow_pos hk_pos d).ne']
    rwa [hsimp] at hdiv

end RescaledAsymptotics

/-! ### 5. Mixed-Curvature Sharpness Counterexample (`mixedWeights`) -/

section MixedSharpness

/-- Anisotropic rank-2 weight sequence $w_k = (e^{-2k}, e^k)$ modeling a Hermitian bundle with one
ample direction ($e^{-2k} \le 1$) and one anti-ample direction ($e^k \ge 1$). -/
noncomputable def mixedWeights (k : ℕ) : Fin 2 → ℝ :=
  ![Real.exp (-2 * (k : ℝ)), Real.exp (k : ℝ)]

/-- Definitional unfolding of `mixedWeights`. -/
theorem mixedWeights_def (k : ℕ) :
    mixedWeights k = ![Real.exp (-2 * (k : ℝ)), Real.exp (k : ℝ)] := rfl

/-- Coordinate `0` of `mixedWeights k` equals `Real.exp (-2 * (k : ℝ))`. -/
@[scoped simp] theorem mixedWeights_zero (k : ℕ) : mixedWeights k 0 = Real.exp (-2 * (k : ℝ)) :=
  rfl

/-- Coordinate `1` of `mixedWeights k` equals `Real.exp (k : ℝ)`. -/
@[scoped simp] theorem mixedWeights_one (k : ℕ) : mixedWeights k 1 = Real.exp (k : ℝ) := rfl

/-- Strict positivity of `mixedWeights k i` for all `k : ℕ` and `i : Fin 2`. -/
theorem mixedWeights_pos (k : ℕ) (i : Fin 2) : 0 < mixedWeights k i := by
  fin_cases i
  · exact Real.exp_pos _
  · exact Real.exp_pos _

/-- For every `1 ≤ k`, `mixedWeights k` violates `w i ≤ 1` at `i = 1`. -/
theorem mixedWeights_not_le_one {k : ℕ} (hk : 1 ≤ k) : 1 < mixedWeights k 1 :=
  Real.one_lt_exp_iff.mpr (Nat.cast_pos.mpr hk)

/-- The covolume of `mixedWeights k` equals `Real.exp (-(k : ℝ))`. -/
theorem weightedCovolume_mixedWeights (k : ℕ) :
    weightedCovolume (mixedWeights k) = Real.exp (-(k : ℝ)) := by
  rw [weightedCovolume, Fin.prod_univ_two, mixedWeights_zero, mixedWeights_one, ← Real.exp_add]
  congr 1
  ring

/-- The Arakelov Euler characteristic of `mixedWeights k` equals `(k : ℝ)`. -/
@[scoped simp] theorem weightedArithChi_mixedWeights (k : ℕ) :
    weightedArithChi (mixedWeights k) = (k : ℝ) := by
  rw [weightedArithChi, Fin.sum_univ_two, mixedWeights_zero, mixedWeights_one, Real.log_exp,
    Real.log_exp]
  ring

/-- The positive-part sublattice Euler characteristic `positiveSublatticeChi (mixedWeights k) 1`
equals `2 * (k : ℝ)` — twice `weightedArithChi (mixedWeights k)`. -/
@[scoped simp] theorem positiveSublatticeChi_mixedWeights_one (k : ℕ) :
    positiveSublatticeChi (mixedWeights k) 1 = 2 * (k : ℝ) := by
  rw [positiveSublatticeChi, Fin.sum_univ_two, mixedWeights_zero, mixedWeights_one]
  have h0 : Real.log (1 / Real.exp (-2 * (k : ℝ))) = 2 * (k : ℝ) := by
    rw [one_div, Real.log_inv, Real.log_exp]
    ring
  have h1 : Real.log (1 / Real.exp (k : ℝ)) = -(k : ℝ) := by
    rw [one_div, Real.log_inv, Real.log_exp]
  rw [h0, h1, max_eq_right (by positivity), max_eq_left (neg_nonpos.mpr (Nat.cast_nonneg k)),
    add_zero]

/-- For `1 ≤ k`, every small integer vector in `weightedSmallVectors (mixedWeights k) 1` vanishes
in coordinate `1`, so small sections span only a proper rank-1 sublattice. -/
theorem mixedWeights_smallVectors_coord_one_eq_zero {k : ℕ} (hk : 1 ≤ k) {n : Fin 2 → ℤ}
    (hn : n ∈ weightedSmallVectors (mixedWeights k) 1) : n 1 = 0 := by
  have hmem := (weightedSmallVectors_mem_Icc_iff (mixedWeights k) 1 n).mp hn 1
  have hdiv : 1 / mixedWeights k 1 < 1 :=
    (div_lt_one (mixedWeights_pos k 1)).mpr (mixedWeights_not_le_one hk)
  rw [Nat.floor_eq_zero.mpr hdiv] at hmem
  omega

/-- Two-sided bounds on `weightedLogCard (mixedWeights k) 1` for all `k : ℕ`:
`2 * (k : ℝ) ≤ weightedLogCard (mixedWeights k) 1 ≤ 2 * (k : ℝ) + 2 * Real.log 3`. -/
theorem mixedWeights_weightedLogCard_bounds (k : ℕ) :
    2 * (k : ℝ) ≤ weightedLogCard (mixedWeights k) 1 ∧
      weightedLogCard (mixedWeights k) 1 ≤ 2 * (k : ℝ) + 2 * Real.log 3 := by
  have hlow := positiveSublatticeChi_le_weightedLogCard (mixedWeights_pos k) zero_lt_one
  have hupp := weightedLogCard_le_positiveSublatticeChi_add (mixedWeights_pos k) zero_lt_one
  rw [positiveSublatticeChi_mixedWeights_one] at hlow hupp
  rw [Fintype.card_fin, Nat.cast_ofNat] at hupp
  exact ⟨hlow, hupp⟩

private lemma two_mul_log_three_lt_three : 2 * Real.log 3 < 3 := by
  have hehalf : (3 / 2 : ℝ) ≤ Real.exp (1 / 2 : ℝ) := by
    linarith [Real.add_one_le_exp (1 / 2 : ℝ)]
  have hcube : (27 / 8 : ℝ) ≤ Real.exp (3 / 2 : ℝ) := by
    have hpow := pow_le_pow_left₀ (by norm_num) hehalf 3
    have hexp3 : (Real.exp (1 / 2 : ℝ)) ^ 3 = Real.exp (3 / 2 : ℝ) := by
      rw [← Real.exp_nat_mul]
      congr 1
      norm_num
    rw [hexp3] at hpow
    linarith
  have h3_lt : (3 : ℝ) < Real.exp (3 / 2 : ℝ) := lt_of_lt_of_le (by norm_num) hcube
  have hlt := Real.log_lt_log (by norm_num) h3_lt
  rw [Real.log_exp] at hlt
  linarith

/-- Explicit quantitative refutation of the small-minima bound without `w i ≤ 1`: for every `k ≥ 3`,
`|weightedLogCard (mixedWeights k) 1 - weightedArithChi (mixedWeights k)|` strictly exceeds
`(Fintype.card (Fin 2) : ℝ) * Real.log 3 = 2 * Real.log 3`. -/
theorem mixedWeights_abs_sub_gt_two_mul_log_three {k : ℕ} (hk : 3 ≤ k) :
    (Fintype.card (Fin 2) : ℝ) * Real.log 3 <
      |weightedLogCard (mixedWeights k) 1 - weightedArithChi (mixedWeights k)| := by
  have hlow := (mixedWeights_weightedLogCard_bounds k).1
  rw [weightedArithChi_mixedWeights, Fintype.card_fin]
  push_cast
  have hk3 : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hpos : 0 ≤ weightedLogCard (mixedWeights k) 1 - (k : ℝ) := by linarith
  rw [abs_of_nonneg hpos]
  linarith [two_mul_log_three_lt_three]

/-- As `k → ∞`, `weightedLogCard (mixedWeights k) 1 / (k : ℝ) → 2`. -/
theorem mixedWeights_tendsto_weightedLogCard_div :
    Filter.Tendsto (fun k : ℕ ↦ weightedLogCard (mixedWeights k) 1 / (k : ℝ))
      Filter.atTop (nhds (2 : ℝ)) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_const_add_div_natCast (2 : ℝ) (2 * Real.log 3)) ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop 1] with k hk
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
    have hdiv := div_le_div_of_nonneg_right (mixedWeights_weightedLogCard_bounds k).1 hk_pos.le
    rwa [mul_div_cancel_right₀ _ hk_pos.ne'] at hdiv
  · filter_upwards [Filter.eventually_ge_atTop 1] with k hk
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
    have hdiv := div_le_div_of_nonneg_right (mixedWeights_weightedLogCard_bounds k).2 hk_pos.le
    rwa [add_div, mul_div_cancel_right₀ _ hk_pos.ne'] at hdiv

/-- As `k → ∞`, `weightedArithChi (mixedWeights k) / (k : ℝ) → 1`. -/
theorem mixedWeights_tendsto_weightedArithChi_div :
    Filter.Tendsto (fun k : ℕ ↦ weightedArithChi (mixedWeights k) / (k : ℝ))
      Filter.atTop (nhds (1 : ℝ)) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with k hk
  rw [weightedArithChi_mixedWeights, div_self (Nat.cast_pos.mpr hk).ne']

/-- **Sharpness of Ampleness in Gillet–Soulé Comparison**: on `mixedWeights`, the normalized
logarithmic section count converges to `2`, whereas the normalized Arakelov Euler characteristic
converges to `1 ≠ 2`. -/
theorem mixedWeights_asymptotic_slope_separation :
    Filter.Tendsto (fun k : ℕ ↦ weightedLogCard (mixedWeights k) 1 / (k : ℝ))
        Filter.atTop (nhds (2 : ℝ)) ∧
      Filter.Tendsto (fun k : ℕ ↦ weightedArithChi (mixedWeights k) / (k : ℝ))
        Filter.atTop (nhds (1 : ℝ)) ∧
      (2 : ℝ) ≠ 1 :=
  ⟨mixedWeights_tendsto_weightedLogCard_div, mixedWeights_tendsto_weightedArithChi_div,
    by norm_num⟩
end MixedSharpness
/-! ### 6. Concrete Non-Isomorphic Rational and Exponential Lattice Producers -/
section ConcreteProducers
/-- Explicit rank-1 rational lattice weight $w = (1 / 4)$ modeling $\frac{1}{4}\mathbb{Z}$. -/
noncomputable def weightedRationalFin1 : Fin 1 → ℝ := ![1 / 4]

/-- Definitional unfolding of `weightedRationalFin1`. -/
theorem weightedRationalFin1_def : weightedRationalFin1 = ![1 / 4] := rfl

/-- Explicit rank-2 anisotropic rational lattice weights $w = (1 / 2, 1 / 3)$. -/
noncomputable def weightedRationalFin2 : Fin 2 → ℝ := ![1 / 2, 1 / 3]

/-- Definitional unfolding of `weightedRationalFin2`. -/
theorem weightedRationalFin2_def : weightedRationalFin2 = ![1 / 2, 1 / 3] := rfl

/-- Explicit rank-3 ample exponential lattice weights $w = (e^{-1}, e^{-2}, e^{-3})$. -/
noncomputable def weightedExpFin3 : Fin 3 → ℝ := ![Real.exp (-1), Real.exp (-2), Real.exp (-3)]

/-- Definitional unfolding of `weightedExpFin3`. -/
theorem weightedExpFin3_def :
    weightedExpFin3 = ![Real.exp (-1), Real.exp (-2), Real.exp (-3)] := rfl

/-- Explicit rank-3 partially ample rational lattice weights $w = (1 / 2, 1 / 5, 2)$. -/
noncomputable def weightedPartiallyAmpleFin3 : Fin 3 → ℝ := ![1 / 2, 1 / 5, 2]

/-- Definitional unfolding of `weightedPartiallyAmpleFin3`. -/
theorem weightedPartiallyAmpleFin3_def : weightedPartiallyAmpleFin3 = ![1 / 2, 1 / 5, 2] := rfl

/-- Pairwise non-isomorphism of the finite rank carriers `Fin 1`, `Fin 2`, and `Fin 3`. -/
theorem weightedRankCarriers_nonisomorphic :
    IsEmpty (Fin 1 ≃ Fin 2) ∧ IsEmpty (Fin 2 ≃ Fin 3) ∧ IsEmpty (Fin 1 ≃ Fin 3) := by
  refine ⟨⟨fun e ↦ ?_⟩, ⟨fun e ↦ ?_⟩, ⟨fun e ↦ ?_⟩⟩
  · have hc := Fintype.card_congr e
    norm_num at hc
  · have hc := Fintype.card_congr e
    norm_num at hc
  · have hc := Fintype.card_congr e
    norm_num at hc

/-- Joint small-minima verification `0 < w i ∧ w i ≤ 1` for `weightedRationalFin1`. -/
theorem weightedRationalFin1_pos_and_le_one (i : Fin 1) :
    0 < weightedRationalFin1 i ∧ weightedRationalFin1 i ≤ 1 := by
  fin_cases i
  norm_num [weightedRationalFin1]

/-- Exact invariants of `weightedRationalFin1`: `covol = 1 / 4`, `χ = log 4`, and
`weightedBoxCard = 9`. -/
theorem weightedRationalFin1_invariants :
    weightedCovolume weightedRationalFin1 = 1 / 4 ∧
      weightedArithChi weightedRationalFin1 = Real.log 4 ∧
      weightedBoxCard weightedRationalFin1 1 = 9 ∧
      weightedLogCard weightedRationalFin1 1 = Real.log 9 := by
  have hb : weightedBoxCard weightedRationalFin1 1 = 9 := by
    rw [weightedBoxCard, Fin.prod_univ_one]
    have hdiv : (1 : ℝ) / weightedRationalFin1 0 = (4 : ℕ) := by norm_num [weightedRationalFin1]
    rw [hdiv, Nat.floor_natCast]
  refine ⟨?_, ?_, hb, ?_⟩
  · rw [weightedCovolume, Fin.prod_univ_one]
    rfl
  · rw [weightedArithChi, Fin.sum_univ_one]
    simp only [weightedRationalFin1, Matrix.cons_val_zero, one_div, Real.log_inv, neg_neg]
  · rw [weightedLogCard, hb]
    norm_num

/-- Joint small-minima verification and anisotropy (`w 0 ≠ w 1`) of `weightedRationalFin2`. -/
theorem weightedRationalFin2_pos_le_one_anisotropic :
    (∀ i, 0 < weightedRationalFin2 i ∧ weightedRationalFin2 i ≤ 1) ∧
      weightedRationalFin2 0 ≠ weightedRationalFin2 1 := by
  refine ⟨fun i ↦ ?_, by norm_num [weightedRationalFin2]⟩
  fin_cases i
  · norm_num [weightedRationalFin2]
  · norm_num [weightedRationalFin2]

/-- Exact invariants of `weightedRationalFin2`: `covol = 1 / 6`, `χ = log 6`, and
`weightedBoxCard = 35`. -/
theorem weightedRationalFin2_invariants :
    weightedCovolume weightedRationalFin2 = 1 / 6 ∧
      weightedArithChi weightedRationalFin2 = Real.log 6 ∧
      weightedBoxCard weightedRationalFin2 1 = 35 ∧
      (weightedSmallVectors weightedRationalFin2 1).card = 35 := by
  have hb : weightedBoxCard weightedRationalFin2 1 = 35 := by
    rw [weightedBoxCard, Fin.prod_univ_two]
    have h0 : (1 : ℝ) / weightedRationalFin2 0 = (2 : ℕ) := by norm_num [weightedRationalFin2]
    have h1 : (1 : ℝ) / weightedRationalFin2 1 = (3 : ℕ) := by norm_num [weightedRationalFin2]
    rw [h0, h1, Nat.floor_natCast, Nat.floor_natCast]
    norm_num
  refine ⟨?_, ?_, hb, by rw [weightedSmallVectors_card, hb]⟩
  · rw [weightedCovolume, Fin.prod_univ_two]
    norm_num [weightedRationalFin2]
  · have hpos : ∀ i, 0 < weightedRationalFin2 i :=
      fun i ↦ (weightedRationalFin2_pos_le_one_anisotropic.1 i).1
    rw [weightedArithChi_eq_neg_log_weightedCovolume hpos, weightedCovolume, Fin.prod_univ_two]
    have h6 : weightedRationalFin2 0 * weightedRationalFin2 1 = (6 : ℝ)⁻¹ := by
      norm_num [weightedRationalFin2]
    rw [h6, Real.log_inv, neg_neg]

/-- Joint small-minima verification `0 < w i ∧ w i ≤ 1` for `weightedExpFin3`. -/
theorem weightedExpFin3_pos_and_le_one (i : Fin 3) :
    0 < weightedExpFin3 i ∧ weightedExpFin3 i ≤ 1 := by
  fin_cases i
  · change 0 < Real.exp (-1) ∧ Real.exp (-1) ≤ 1
    exact ⟨Real.exp_pos _, Real.exp_le_one_iff.mpr (by norm_num)⟩
  · change 0 < Real.exp (-2) ∧ Real.exp (-2) ≤ 1
    exact ⟨Real.exp_pos _, Real.exp_le_one_iff.mpr (by norm_num)⟩
  · change 0 < Real.exp (-3) ∧ Real.exp (-3) ≤ 1
    exact ⟨Real.exp_pos _, Real.exp_le_one_iff.mpr (by norm_num)⟩

/-- Exact invariants and Gillet–Soulé error bound for `weightedExpFin3`: `covol = e^{-6}`, `χ = 6`,
`χ_+ = 6`, and `|weightedLogCard - 6| ≤ 3 log 3`. -/
theorem weightedExpFin3_invariants :
    weightedCovolume weightedExpFin3 = Real.exp (-6) ∧
      weightedArithChi weightedExpFin3 = 6 ∧
      positiveSublatticeChi weightedExpFin3 1 = 6 ∧
      |weightedLogCard weightedExpFin3 1 - 6| ≤ 3 * Real.log 3 := by
  have he0 : weightedExpFin3 0 = Real.exp (-1) := rfl
  have he1 : weightedExpFin3 1 = Real.exp (-2) := rfl
  have he2 : weightedExpFin3 2 = Real.exp (-3) := rfl
  have hchi : weightedArithChi weightedExpFin3 = 6 := by
    rw [weightedArithChi, Fin.sum_univ_three, he0, he1, he2, Real.log_exp, Real.log_exp,
      Real.log_exp]
    norm_num
  refine ⟨?_, hchi, ?_, ?_⟩
  · rw [weightedCovolume, Fin.prod_univ_three, he0, he1, he2, ← Real.exp_add, ← Real.exp_add]
    congr 1
    norm_num
  · have hpos := (positiveSublatticeChi_eq_weightedArithChi_add_iff
      (fun i ↦ (weightedExpFin3_pos_and_le_one i).1) zero_lt_one).mpr
      (fun i ↦ (weightedExpFin3_pos_and_le_one i).2)
    rw [hchi, Real.log_one, mul_zero, add_zero] at hpos
    exact hpos
  · have habs := weightedLogCard_one_sub_weightedArithChi_abs_le weightedExpFin3_pos_and_le_one
    rw [hchi, Fintype.card_fin] at habs
    simpa using habs

/-- Positivity of `weightedPartiallyAmpleFin3` on `Fin 3`. -/
theorem weightedPartiallyAmpleFin3_pos (i : Fin 3) : 0 < weightedPartiallyAmpleFin3 i := by
  fin_cases i
  · norm_num [weightedPartiallyAmpleFin3]
  · norm_num [weightedPartiallyAmpleFin3]
  · norm_num [weightedPartiallyAmpleFin3]

/-- Exact invariants of `weightedPartiallyAmpleFin3`: `covol = 1 / 5`, `χ = log 5`,
`χ_+ = log 10`, `weightedBoxCard = 55`, and strict sublattice gap `χ < χ_+`. -/
theorem weightedPartiallyAmpleFin3_invariants :
    weightedCovolume weightedPartiallyAmpleFin3 = 1 / 5 ∧
      weightedArithChi weightedPartiallyAmpleFin3 = Real.log 5 ∧
      positiveSublatticeChi weightedPartiallyAmpleFin3 1 = Real.log 10 ∧
      weightedBoxCard weightedPartiallyAmpleFin3 1 = 55 ∧
      weightedArithChi weightedPartiallyAmpleFin3 <
        positiveSublatticeChi weightedPartiallyAmpleFin3 1 := by
  have hp0 : weightedPartiallyAmpleFin3 0 = 1 / 2 := rfl
  have hp1 : weightedPartiallyAmpleFin3 1 = 1 / 5 := rfl
  have hp2 : weightedPartiallyAmpleFin3 2 = 2 := rfl
  have hcov : weightedCovolume weightedPartiallyAmpleFin3 = 1 / 5 := by
    rw [weightedCovolume, Fin.prod_univ_three, hp0, hp1, hp2]
    norm_num
  have hchi : weightedArithChi weightedPartiallyAmpleFin3 = Real.log 5 := by
    rw [weightedArithChi_eq_neg_log_weightedCovolume weightedPartiallyAmpleFin3_pos, hcov,
      one_div, Real.log_inv, neg_neg]
  have hposchi : positiveSublatticeChi weightedPartiallyAmpleFin3 1 = Real.log 10 := by
    rw [positiveSublatticeChi, Fin.sum_univ_three, hp0, hp1, hp2]
    have h0 : (1 : ℝ) / (1 / 2 : ℝ) = 2 := by norm_num
    have h1 : (1 : ℝ) / (1 / 5 : ℝ) = 5 := by norm_num
    have h2 : Real.log ((1 : ℝ) / 2) ≤ 0 := (Real.log_neg (by norm_num) (by norm_num)).le
    rw [h0, h1, max_eq_right (Real.log_nonneg (by norm_num)),
      max_eq_right (Real.log_nonneg (by norm_num)), max_eq_left h2, add_zero,
      ← Real.log_mul (by norm_num) (by norm_num)]
    norm_num
  have hbox : weightedBoxCard weightedPartiallyAmpleFin3 1 = 55 := by
    rw [weightedBoxCard, Fin.prod_univ_three, hp0, hp1, hp2]
    have h0 : (1 : ℝ) / (1 / 2 : ℝ) = (2 : ℕ) := by norm_num
    have h1 : (1 : ℝ) / (1 / 5 : ℝ) = (5 : ℕ) := by norm_num
    have h2 : (1 : ℝ) / (2 : ℝ) < 1 := by norm_num
    rw [h0, h1, Nat.floor_natCast, Nat.floor_natCast, Nat.floor_eq_zero.mpr h2]
    norm_num
  refine ⟨hcov, hchi, hposchi, hbox, ?_⟩
  rw [hchi, hposchi]
  exact Real.log_lt_log (by norm_num) (by norm_num)

end ConcreteProducers

end AlgebraicGeometry.Arakelov.CovectorVolume
