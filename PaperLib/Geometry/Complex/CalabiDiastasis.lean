module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Finsupp.Antidiagonal

/-!
# Calabi Diastasis, Bochner Coordinate Series, and Logarithmic Reduction

Algebraic and formal power-series foundations for Calabi's diastasis and Bochner normal
coordinates on complex Kähler manifolds: polarized Hermitian potentials, Kähler gauge invariance,
pullback functoriality, bi-graded formal power series and coordinate rescaling, direct-sum
product series, Cauchy convolution and truncated Taylor logarithm reduction of forbidden bidegrees,
and concrete examples.

## Main declarations

* `Complex.IsHermitianKernel`, `Complex.kahlerGaugeTransform`, `Complex.calabiDiastasis`,
  `Complex.calabiDiastasisReal`, `Complex.calabiDiastasis_kahlerGaugeTransform`,
  `Complex.calabiDiastasis_comp`, `Complex.IsHermitianKernel.ofReal_calabiDiastasisReal`.
* `Complex.multiDegree`, `Complex.IsDiastasisSeries`, `Complex.IsForbiddenBidegree`,
  `Complex.HasNoForbiddenMonomials`, `Complex.HasNoForbiddenTrinomials`,
  `Complex.rescaleBidegreeSeries`, `Complex.IsUnitQuadraticSeries`, `Complex.IsBochnerSeries`,
  `Complex.IsBochnerUpToRescaling`, `Complex.exists_isBochnerSeries_rescale_iff`,
  `Complex.isBochnerUpToRescaling_smul_iff`.
* `Complex.prodBidegreeSeries`, `Complex.isDiastasisSeries_prodBidegreeSeries_iff`,
  `Complex.hasNoForbiddenMonomials_prodBidegreeSeries_iff`,
  `Complex.hasNoForbiddenTrinomials_prodBidegreeSeries_iff`,
  `Complex.isBochnerSeries_prodBidegreeSeries_iff`,
  `Complex.isBochnerUpToRescaling_prodBidegreeSeries_iff`.
* `Complex.bidegreeMul`, `Complex.bidegreeOne`, `Complex.bidegreePow`,
  `Complex.bidegreeLogTrunc`, `Complex.bidegreeAddConst`,
  `Complex.bidegreePow_eq_zero_of_lt_multiDegree`,
  `Complex.bidegreePow_eq_zero_of_isForbiddenBidegree`,
  `Complex.sum_bidegreeLogTrunc_eq_sum_addConst_of_isForbiddenBidegree`,
  `Complex.hasNoForbiddenMonomials_sum_bidegreeLogTrunc_iff`,
  `Complex.hasNoForbiddenTrinomials_sum_bidegreeLogTrunc_iff`.
* `Complex.flatKahlerKernel`, `Complex.asymKahlerKernel`, `Complex.standardBochnerSeries`,
  `Complex.cubicTrinomialSeries`.
-/

@[expose] public section

namespace Complex

/-! ### Polarized Kähler potentials and Calabi diastasis -/

section PolarizedPotential

variable {M N : Type*}

/-- A polarized complex kernel `Φ : M → M → ℂ` is Hermitian if `star (Φ q p) = Φ p q`. -/
def IsHermitianKernel (Φ : M → M → ℂ) : Prop := ∀ p q : M, star (Φ q p) = Φ p q

theorem isHermitianKernel_def (Φ : M → M → ℂ) :
    IsHermitianKernel Φ = ∀ p q : M, star (Φ q p) = Φ p q := rfl

theorem isHermitianKernel_iff (Φ : M → M → ℂ) :
    IsHermitianKernel Φ ↔ ∀ p q : M, star (Φ q p) = Φ p q := Iff.rfl

/-- Kähler gauge transformation `(q, p) ↦ Φ q p + f q + star (f p)` of a polarized potential `Φ`. -/
def kahlerGaugeTransform (Φ : M → M → ℂ) (f : M → ℂ) : M → M → ℂ :=
  fun q p ↦ Φ q p + f q + star (f p)

theorem kahlerGaugeTransform_def (Φ : M → M → ℂ) (f : M → ℂ) :
    kahlerGaugeTransform Φ f = fun q p ↦ Φ q p + f q + star (f p) := rfl

@[simp, grind =]
theorem kahlerGaugeTransform_apply (Φ : M → M → ℂ) (f : M → ℂ) (q p : M) :
    kahlerGaugeTransform Φ f q p = Φ q p + f q + star (f p) := rfl

/-- A Kähler gauge transformation preserves Hermitian symmetry of a polarized potential. -/
theorem IsHermitianKernel.kahlerGaugeTransform {Φ : M → M → ℂ} (hΦ : IsHermitianKernel Φ)
    (f : M → ℂ) : IsHermitianKernel (kahlerGaugeTransform Φ f) := fun p q ↦ by
  simp only [kahlerGaugeTransform_apply, star_add, star_star, hΦ p q]; ring

/-- Pullback of a Hermitian kernel along any map `φ : N → M` remains Hermitian. -/
theorem IsHermitianKernel.comp {Φ : M → M → ℂ} (hΦ : IsHermitianKernel Φ) (φ : N → M) :
    IsHermitianKernel (fun x y ↦ Φ (φ x) (φ y)) := fun p q ↦ hΦ (φ p) (φ q)

/-- Calabi's diastasis `D_p(q) = Φ(q, q) + Φ(p, p) - Φ(p, q) - Φ(q, p)`. -/
def calabiDiastasis (Φ : M → M → ℂ) (p q : M) : ℂ := Φ q q + Φ p p - Φ p q - Φ q p

theorem calabiDiastasis_def (Φ : M → M → ℂ) (p q : M) :
    calabiDiastasis Φ p q = Φ q q + Φ p p - Φ p q - Φ q p := rfl

/-- The real part of Calabi's diastasis `calabiDiastasis Φ p q`. -/
def calabiDiastasisReal (Φ : M → M → ℂ) (p q : M) : ℝ := (calabiDiastasis Φ p q).re

theorem calabiDiastasisReal_def (Φ : M → M → ℂ) (p q : M) :
    calabiDiastasisReal Φ p q = (calabiDiastasis Φ p q).re := rfl

@[simp]
theorem calabiDiastasis_self (Φ : M → M → ℂ) (p : M) : calabiDiastasis Φ p p = 0 := by
  simp only [calabiDiastasis_def]; ring

@[simp]
theorem calabiDiastasisReal_self (Φ : M → M → ℂ) (p : M) : calabiDiastasisReal Φ p p = 0 := by
  simp only [calabiDiastasisReal_def, calabiDiastasis_self, Complex.zero_re]

/-- Symmetry of Calabi's diastasis: `D_p(q) = D_q(p)`. -/
theorem calabiDiastasis_comm (Φ : M → M → ℂ) (p q : M) :
    calabiDiastasis Φ p q = calabiDiastasis Φ q p := by simp only [calabiDiastasis_def]; ring

/-- Symmetry of the real part of Calabi's diastasis. -/
theorem calabiDiastasisReal_comm (Φ : M → M → ℂ) (p q : M) :
    calabiDiastasisReal Φ p q = calabiDiastasisReal Φ q p := by
  simp only [calabiDiastasisReal_def, calabiDiastasis_comm]

/-- For a Hermitian polarized potential, Calabi's diastasis is conjugation-invariant. -/
theorem IsHermitianKernel.star_calabiDiastasis {Φ : M → M → ℂ} (hΦ : IsHermitianKernel Φ)
    (p q : M) : star (calabiDiastasis Φ p q) = calabiDiastasis Φ p q := by
  simp only [calabiDiastasis_def, star_sub, star_add, hΦ p p, hΦ q q, hΦ p q, hΦ q p]; ring

/-- For a Hermitian polarized potential, Calabi's diastasis has vanishing imaginary part. -/
theorem IsHermitianKernel.calabiDiastasis_im {Φ : M → M → ℂ} (hΦ : IsHermitianKernel Φ)
    (p q : M) : (calabiDiastasis Φ p q).im = 0 :=
  Complex.conj_eq_iff_im.mp (hΦ.star_calabiDiastasis p q)

/-- For a Hermitian polarized potential, Calabi's diastasis equals the complex coercion of its real
part `calabiDiastasisReal Φ p q`. -/
theorem IsHermitianKernel.ofReal_calabiDiastasisReal {Φ : M → M → ℂ} (hΦ : IsHermitianKernel Φ)
    (p q : M) : (calabiDiastasisReal Φ p q : ℂ) = calabiDiastasis Φ p q :=
  Complex.ext (by simp [calabiDiastasisReal_def]) (by simp [hΦ.calabiDiastasis_im p q])

/-- Kähler gauge invariance of Calabi's diastasis. -/
@[simp]
theorem calabiDiastasis_kahlerGaugeTransform (Φ : M → M → ℂ) (f : M → ℂ) (p q : M) :
    calabiDiastasis (kahlerGaugeTransform Φ f) p q = calabiDiastasis Φ p q := by
  simp only [calabiDiastasis_def, kahlerGaugeTransform_apply]; ring

/-- Kähler gauge invariance of the real Calabi diastasis. -/
@[simp]
theorem calabiDiastasisReal_kahlerGaugeTransform (Φ : M → M → ℂ) (f : M → ℂ) (p q : M) :
    calabiDiastasisReal (kahlerGaugeTransform Φ f) p q = calabiDiastasisReal Φ p q := by
  simp only [calabiDiastasisReal_def, calabiDiastasis_kahlerGaugeTransform]

/-- Pullback functoriality of Calabi's diastasis along any map `φ : N → M`. -/
theorem calabiDiastasis_comp (Φ : M → M → ℂ) (φ : N → M) (p q : N) :
    calabiDiastasis (fun x y ↦ Φ (φ x) (φ y)) p q = calabiDiastasis Φ (φ p) (φ q) := rfl

/-- Pullback functoriality of the real Calabi diastasis along any map `φ : N → M`. -/
theorem calabiDiastasisReal_comp (Φ : M → M → ℂ) (φ : N → M) (p q : N) :
    calabiDiastasisReal (fun x y ↦ Φ (φ x) (φ y)) p q = calabiDiastasisReal Φ (φ p) (φ q) := rfl

end PolarizedPotential

/-! ### Bi-graded formal power series, Bochner coordinates, and rescaling -/

section BidegreeSeries

variable {ι : Type*}

/-- Total degree `|j| = ∑ α, j α` of a multi-index `j : ι →₀ ℕ`. -/
def multiDegree (j : ι →₀ ℕ) : ℕ := j.sum fun _ n ↦ n

theorem multiDegree_def (j : ι →₀ ℕ) : multiDegree j = j.sum fun _ n ↦ n := rfl

@[simp, grind =]
theorem multiDegree_zero : multiDegree (0 : ι →₀ ℕ) = 0 := by simp [multiDegree_def]

@[simp, grind =]
theorem multiDegree_single (α : ι) (n : ℕ) : multiDegree (Finsupp.single α n) = n := by
  simp [multiDegree_def]

@[simp, grind =]
theorem multiDegree_add (j₁ j₂ : ι →₀ ℕ) :
    multiDegree (j₁ + j₂) = multiDegree j₁ + multiDegree j₂ :=
  Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)

@[simp, grind =]
theorem multiDegree_eq_zero_iff (j : ι →₀ ℕ) : multiDegree j = 0 ↔ j = 0 := by
  refine ⟨fun h ↦ Finsupp.ext fun α ↦ ?_, fun h ↦ by simp [h]⟩
  by_cases hα : α ∈ j.support
  · exact Finset.sum_eq_zero_iff.mp h α hα
  · exact Finsupp.notMem_support_iff.mp hα

/-- A bi-graded formal power series `a` is a *diastasis series* if `a j 0 = 0` and `a 0 k = 0`. -/
def IsDiastasisSeries (a : (ι →₀ ℕ) → (ι →₀ ℕ) → ℂ) : Prop :=
  (∀ j : ι →₀ ℕ, a j 0 = 0) ∧ (∀ k : ι →₀ ℕ, a 0 k = 0)

theorem isDiastasisSeries_def (a : (ι →₀ ℕ) → (ι →₀ ℕ) → ℂ) :
    IsDiastasisSeries a = ((∀ j, a j 0 = 0) ∧ (∀ k, a 0 k = 0)) := rfl

theorem isDiastasisSeries_iff (a : (ι →₀ ℕ) → (ι →₀ ℕ) → ℂ) :
    IsDiastasisSeries a ↔ (∀ j, a j 0 = 0) ∧ (∀ k, a 0 k = 0) := Iff.rfl

theorem IsDiastasisSeries.right_zero {a : (ι →₀ ℕ) → (ι →₀ ℕ) → ℂ} (ha : IsDiastasisSeries a)
    (j : ι →₀ ℕ) : a j 0 = 0 := ha.1 j

theorem IsDiastasisSeries.left_zero {a : (ι →₀ ℕ) → (ι →₀ ℕ) → ℂ} (ha : IsDiastasisSeries a)
    (k : ι →₀ ℕ) : a 0 k = 0 := ha.2 k

/-- Every nonzero coefficient of a diastasis series has both multi-degrees at least `1`. -/
theorem IsDiastasisSeries.one_le_multiDegree_of_ne_zero {a : (ι →₀ ℕ) → (ι →₀ ℕ) → ℂ}
    (ha : IsDiastasisSeries a) {j k : ι →₀ ℕ} (hjk : a j k ≠ 0) :
    1 ≤ multiDegree j ∧ 1 ≤ multiDegree k :=
  ⟨Nat.pos_of_ne_zero (mt (multiDegree_eq_zero_iff j).mp fun h ↦ hjk (h ▸ ha.left_zero k)),
    Nat.pos_of_ne_zero (mt (multiDegree_eq_zero_iff k).mp fun h ↦ hjk (h ▸ ha.right_zero j))⟩

/-- A bidegree `(p, q)` is *forbidden* for Bochner coordinates if `(p = 1 ∧ 2 ≤ q)` or
`(2 ≤ p ∧ q = 1)`. -/
def IsForbiddenBidegree (p q : ℕ) : Prop := (p = 1 ∧ 2 ≤ q) ∨ (2 ≤ p ∧ q = 1)

theorem isForbiddenBidegree_def (p q : ℕ) :
    IsForbiddenBidegree p q = ((p = 1 ∧ 2 ≤ q) ∨ (2 ≤ p ∧ q = 1)) := rfl

@[simp, grind =]
theorem isForbiddenBidegree_iff (p q : ℕ) :
    IsForbiddenBidegree p q ↔ (p = 1 ∧ 2 ≤ q) ∨ (2 ≤ p ∧ q = 1) := Iff.rfl

theorem isForbiddenBidegree_one_two : IsForbiddenBidegree 1 2 := Or.inl ⟨rfl, le_rfl⟩

theorem isForbiddenBidegree_two_one : IsForbiddenBidegree 2 1 := Or.inr ⟨le_rfl, rfl⟩

theorem isForbiddenBidegree_comm (p q : ℕ) : IsForbiddenBidegree p q ↔ IsForbiddenBidegree q p := by
  simp only [isForbiddenBidegree_iff]; tauto

/-- A bi-graded series `a` has *no forbidden monomials* if every forbidden-bidegree coefficient
vanishes. -/
def HasNoForbiddenMonomials (a : (ι →₀ ℕ) → (ι →₀ ℕ) → ℂ) : Prop :=
  ∀ j k : ι →₀ ℕ, IsForbiddenBidegree (multiDegree j) (multiDegree k) → a j k = 0

theorem hasNoForbiddenMonomials_iff (a : (ι →₀ ℕ) → (ι →₀ ℕ) → ℂ) :
    HasNoForbiddenMonomials a ↔
      ∀ j k, IsForbiddenBidegree (multiDegree j) (multiDegree k) → a j k = 0 := Iff.rfl

/-- A bi-graded series `a` has no degree-`3` forbidden monomials if every `(1, 2)` and `(2, 1)`
coefficient vanishes. -/
def HasNoForbiddenTrinomials (a : (ι →₀ ℕ) → (ι →₀ ℕ) → ℂ) : Prop :=
  ∀ j k : ι →₀ ℕ,
    ((multiDegree j = 1 ∧ multiDegree k = 2) ∨ (multiDegree j = 2 ∧ multiDegree k = 1)) →
      a j k = 0

theorem hasNoForbiddenTrinomials_iff (a : (ι →₀ ℕ) → (ι →₀ ℕ) → ℂ) :
    HasNoForbiddenTrinomials a ↔
      ∀ j k, ((multiDegree j = 1 ∧ multiDegree k = 2) ∨ (multiDegree j = 2 ∧ multiDegree k = 1)) →
        a j k = 0 := Iff.rfl

/-- Vanishing of all forbidden monomials implies vanishing of degree-`3` forbidden monomials. -/
theorem HasNoForbiddenMonomials.hasNoForbiddenTrinomials {a : (ι →₀ ℕ) → (ι →₀ ℕ) → ℂ}
    (ha : HasNoForbiddenMonomials a) : HasNoForbiddenTrinomials a :=
  fun j k hjk ↦ ha j k (hjk.elim (fun ⟨h1, h2⟩ ↦ Or.inl ⟨h1, by omega⟩)
    (fun ⟨h1, h2⟩ ↦ Or.inr ⟨by omega, h2⟩))

/-- Contrapositive obstruction: a nonzero degree-`3` forbidden monomial refutes
`HasNoForbiddenMonomials`. -/
theorem not_hasNoForbiddenMonomials_of_not_hasNoForbiddenTrinomials {a : (ι →₀ ℕ) → (ι →₀ ℕ) → ℂ}
    (ha : ¬ HasNoForbiddenTrinomials a) : ¬ HasNoForbiddenMonomials a :=
  fun h ↦ ha h.hasNoForbiddenTrinomials

/-- A nonzero coefficient of bidegree `(1, 2)` or `(2, 1)` refutes `HasNoForbiddenTrinomials`. -/
theorem not_hasNoForbiddenTrinomials_of_ne_zero {a : (ι →₀ ℕ) → (ι →₀ ℕ) → ℂ} {j k : ι →₀ ℕ}
    (hjk : (multiDegree j = 1 ∧ multiDegree k = 2) ∨ (multiDegree j = 2 ∧ multiDegree k = 1))
    (hne : a j k ≠ 0) : ¬ HasNoForbiddenTrinomials a :=
  fun h ↦ hne (h j k hjk)

/-- Coordinate rescaling `z_α ↦ scale α * z_α` acting on a bi-graded formal power series `a`. -/
def rescaleBidegreeSeries (scale : ι → ℂ) (a : (ι →₀ ℕ) → (ι →₀ ℕ) → ℂ) (j k : ι →₀ ℕ) : ℂ :=
  (j.prod fun α n ↦ scale α ^ n) * (k.prod fun β n ↦ star (scale β) ^ n) * a j k

@[simp, grind =]
theorem rescaleBidegreeSeries_apply (scale : ι → ℂ) (a : (ι →₀ ℕ) → (ι →₀ ℕ) → ℂ)
    (j k : ι →₀ ℕ) :
    rescaleBidegreeSeries scale a j k =
      (j.prod fun α n ↦ scale α ^ n) * (k.prod fun β n ↦ star (scale β) ^ n) * a j k := rfl

theorem rescaleBidegreeSeries_single_one (scale : ι → ℂ) (a : (ι →₀ ℕ) → (ι →₀ ℕ) → ℂ)
    (α β : ι) :
    rescaleBidegreeSeries scale a (Finsupp.single α 1) (Finsupp.single β 1) =
      scale α * star (scale β) * a (Finsupp.single α 1) (Finsupp.single β 1) := by
  simp [rescaleBidegreeSeries_apply]

/-- A nondegenerate coordinate rescaling preserves vanishing of every coefficient. -/
theorem rescaleBidegreeSeries_eq_zero_iff {scale : ι → ℂ} (hscale : ∀ α, scale α ≠ 0)
    (a : (ι →₀ ℕ) → (ι →₀ ℕ) → ℂ) (j k : ι →₀ ℕ) :
    rescaleBidegreeSeries scale a j k = 0 ↔ a j k = 0 := by
  have hj : (j.prod fun α n ↦ scale α ^ n) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun α _ ↦ pow_ne_zero (j α) (hscale α)
  have hk : (k.prod fun β n ↦ star (scale β) ^ n) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun β _ ↦ pow_ne_zero (k β) (star_ne_zero.mpr (hscale β))
  rw [rescaleBidegreeSeries_apply, mul_eq_zero, mul_eq_zero]
  simp only [hj, hk, or_self, false_or]

theorem isDiastasisSeries_rescaleBidegreeSeries_iff {scale : ι → ℂ} (hscale : ∀ α, scale α ≠ 0)
    (a : (ι →₀ ℕ) → (ι →₀ ℕ) → ℂ) :
    IsDiastasisSeries (rescaleBidegreeSeries scale a) ↔ IsDiastasisSeries a := by
  simp only [isDiastasisSeries_iff, rescaleBidegreeSeries_eq_zero_iff hscale]

theorem hasNoForbiddenMonomials_rescaleBidegreeSeries_iff {scale : ι → ℂ}
    (hscale : ∀ α, scale α ≠ 0) (a : (ι →₀ ℕ) → (ι →₀ ℕ) → ℂ) :
    HasNoForbiddenMonomials (rescaleBidegreeSeries scale a) ↔ HasNoForbiddenMonomials a := by
  simp only [hasNoForbiddenMonomials_iff, rescaleBidegreeSeries_eq_zero_iff hscale]

theorem hasNoForbiddenTrinomials_rescaleBidegreeSeries_iff {scale : ι → ℂ}
    (hscale : ∀ α, scale α ≠ 0) (a : (ι →₀ ℕ) → (ι →₀ ℕ) → ℂ) :
    HasNoForbiddenTrinomials (rescaleBidegreeSeries scale a) ↔ HasNoForbiddenTrinomials a := by
  simp only [hasNoForbiddenTrinomials_iff, rescaleBidegreeSeries_eq_zero_iff hscale]

section Bochner

variable [DecidableEq ι]

/-- A bi-graded series `a` has *unit quadratic part* if `a (single α 1) (single β 1) = δ_{αβ}`. -/
def IsUnitQuadraticSeries (a : (ι →₀ ℕ) → (ι →₀ ℕ) → ℂ) : Prop :=
  ∀ α β : ι, a (Finsupp.single α 1) (Finsupp.single β 1) = if α = β then 1 else 0

theorem isUnitQuadraticSeries_iff (a : (ι →₀ ℕ) → (ι →₀ ℕ) → ℂ) :
    IsUnitQuadraticSeries a ↔
      ∀ α β : ι, a (Finsupp.single α 1) (Finsupp.single β 1) = if α = β then 1 else 0 := Iff.rfl

/-- A bi-graded series `a` is a *Bochner series* if it is a diastasis series with unit quadratic
part `|z|^2` and no forbidden monomials. -/
def IsBochnerSeries (a : (ι →₀ ℕ) → (ι →₀ ℕ) → ℂ) : Prop :=
  IsDiastasisSeries a ∧ IsUnitQuadraticSeries a ∧ HasNoForbiddenMonomials a

theorem isBochnerSeries_iff (a : (ι →₀ ℕ) → (ι →₀ ℕ) → ℂ) :
    IsBochnerSeries a ↔
      IsDiastasisSeries a ∧ IsUnitQuadraticSeries a ∧ HasNoForbiddenMonomials a := Iff.rfl

/-- A bi-graded series `a` is *Bochner up to rescaling* with positive weights `c : ι → ℝ` if
`∀ α, 0 < c α`, `a` is a diastasis series with diagonal quadratic part `∑ α, c α |z_α|^2`, and
`a` has no forbidden monomials. -/
def IsBochnerUpToRescaling (c : ι → ℝ) (a : (ι →₀ ℕ) → (ι →₀ ℕ) → ℂ) : Prop :=
  (∀ α : ι, 0 < c α) ∧ IsDiastasisSeries a ∧
    (∀ α β : ι, a (Finsupp.single α 1) (Finsupp.single β 1) = if α = β then (c α : ℂ) else 0) ∧
    HasNoForbiddenMonomials a

theorem isBochnerUpToRescaling_iff (c : ι → ℝ) (a : (ι →₀ ℕ) → (ι →₀ ℕ) → ℂ) :
    IsBochnerUpToRescaling c a ↔
      (∀ α : ι, 0 < c α) ∧ IsDiastasisSeries a ∧
        (∀ α β : ι, a (Finsupp.single α 1) (Finsupp.single β 1) = if α = β then (c α : ℂ) else 0) ∧
        HasNoForbiddenMonomials a := Iff.rfl

theorem isBochnerUpToRescaling_one_iff (a : (ι →₀ ℕ) → (ι →₀ ℕ) → ℂ) :
    IsBochnerUpToRescaling (fun _ ↦ 1) a ↔ IsBochnerSeries a := by
  simp [isBochnerUpToRescaling_iff, isBochnerSeries_iff, isUnitQuadraticSeries_iff]

theorem IsBochnerSeries.hasNoForbiddenTrinomials {a : (ι →₀ ℕ) → (ι →₀ ℕ) → ℂ}
    (ha : IsBochnerSeries a) : HasNoForbiddenTrinomials a := ha.2.2.hasNoForbiddenTrinomials

theorem IsBochnerUpToRescaling.hasNoForbiddenTrinomials {c : ι → ℝ}
    {a : (ι →₀ ℕ) → (ι →₀ ℕ) → ℂ} (ha : IsBochnerUpToRescaling c a) :
    HasNoForbiddenTrinomials a := ha.2.2.2.hasNoForbiddenTrinomials

/-- Rescaling equivalence for Bochner coordinates: `a` is Bochner up to rescaling for some positive
weights `c : ι → ℝ` iff some nondegenerate diagonal coordinate rescaling transforms `a` into a
Bochner series. -/
theorem exists_isBochnerSeries_rescale_iff (a : (ι →₀ ℕ) → (ι →₀ ℕ) → ℂ) :
    (∃ c : ι → ℝ, IsBochnerUpToRescaling c a) ↔
      ∃ scale : ι → ℂ, (∀ α, scale α ≠ 0) ∧ IsBochnerSeries (rescaleBidegreeSeries scale a) := by
  constructor
  · rintro ⟨c, hc, hD, hQ, hF⟩
    let scale : ι → ℂ := fun α ↦ (((Real.sqrt (c α))⁻¹ : ℝ) : ℂ)
    have hscale : ∀ α, scale α ≠ 0 := fun α ↦
      Complex.ofReal_ne_zero.mpr (inv_ne_zero (Real.sqrt_pos.mpr (hc α)).ne')
    refine ⟨scale, hscale, (isDiastasisSeries_rescaleBidegreeSeries_iff hscale a).mpr hD,
      fun α β ↦ ?_, (hasNoForbiddenMonomials_rescaleBidegreeSeries_iff hscale a).mpr hF⟩
    rw [rescaleBidegreeSeries_single_one, hQ α β]
    split_ifs with h
    · subst h; dsimp only [scale]; rw [Complex.star_def, Complex.conj_ofReal]; norm_cast
      rw [← mul_inv, Real.mul_self_sqrt (hc α).le, inv_mul_cancel₀ (hc α).ne']
    · simp
  · rintro ⟨scale, hscale, hD, hQ, hF⟩
    refine ⟨fun α ↦ (Complex.normSq (scale α))⁻¹,
      fun α ↦ inv_pos.mpr (Complex.normSq_pos.mpr (hscale α)),
      (isDiastasisSeries_rescaleBidegreeSeries_iff hscale a).mp hD, fun α β ↦ ?_,
      (hasNoForbiddenMonomials_rescaleBidegreeSeries_iff hscale a).mp hF⟩
    have hαβ := hQ α β
    rw [rescaleBidegreeSeries_single_one] at hαβ
    split_ifs at hαβ ⊢ with h
    · subst h; rw [Complex.star_def, Complex.mul_conj] at hαβ
      rw [Complex.ofReal_inv]; exact eq_inv_of_mul_eq_one_right hαβ
    · exact (mul_eq_zero.mp hαβ).resolve_left
        (mul_ne_zero (hscale α) (star_ne_zero.mpr (hscale β)))

/-- Positive homothety invariance of Bochner-up-to-rescaling series: multiplying `a` by `r > 0`
scales the positive quadratic weights by `r`. -/
theorem isBochnerUpToRescaling_smul_iff {r : ℝ} (hr : 0 < r) (c : ι → ℝ)
    (a : (ι →₀ ℕ) → (ι →₀ ℕ) → ℂ) :
    IsBochnerUpToRescaling (fun α ↦ r * c α) (fun j k ↦ (r : ℂ) * a j k) ↔
      IsBochnerUpToRescaling c a := by
  have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  simp only [isBochnerUpToRescaling_iff, isDiastasisSeries_iff, hasNoForbiddenMonomials_iff,
    mul_eq_zero, hrC, false_or]
  refine ⟨fun ⟨hc, hD, hQ, hF⟩ ↦ ⟨fun α ↦ pos_of_mul_pos_right (hc α) hr.le, hD, fun α β ↦ ?_, hF⟩,
    fun ⟨hc, hD, hQ, hF⟩ ↦ ⟨fun α ↦ mul_pos hr (hc α), hD, fun α β ↦ ?_, hF⟩⟩
  · have hαβ := hQ α β
    split_ifs at hαβ ⊢
    · exact mul_left_cancel₀ hrC (by simpa [Complex.ofReal_mul] using hαβ)
    · exact (mul_eq_zero.mp hαβ).resolve_left hrC
  · rw [hQ α β]; split_ifs <;> simp [Complex.ofReal_mul]

/-- Existence of positive Bochner-up-to-rescaling weights is invariant under positive homotheties.
-/
theorem exists_isBochnerUpToRescaling_smul_iff {r : ℝ} (hr : 0 < r)
    (a : (ι →₀ ℕ) → (ι →₀ ℕ) → ℂ) :
    (∃ c : ι → ℝ, IsBochnerUpToRescaling c (fun j k ↦ (r : ℂ) * a j k)) ↔
      ∃ c : ι → ℝ, IsBochnerUpToRescaling c a := by
  refine ⟨fun ⟨c, hc⟩ ↦ ⟨fun α ↦ r⁻¹ * c α, (isBochnerUpToRescaling_smul_iff hr _ a).mp ?_⟩,
    fun ⟨c, hc⟩ ↦ ⟨fun α ↦ r * c α, (isBochnerUpToRescaling_smul_iff hr c a).mpr hc⟩⟩
  convert hc using 1; ext α; exact mul_inv_cancel_left₀ hr.ne' (c α)

end Bochner

end BidegreeSeries

/-! ### Direct-sum product diastasis series -/

section ProductSeries

variable {ι₁ ι₂ : Type*}

private lemma multiDegree_mapDomain {α β : Type*} (f : α → β) (j : α →₀ ℕ) :
    multiDegree (Finsupp.mapDomain f j) = multiDegree j :=
  Finsupp.sum_mapDomain_index (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)

private lemma comapDomain_inl_mapDomain_inl (j : ι₁ →₀ ℕ) :
    (Finsupp.mapDomain (Sum.inl : ι₁ → ι₁ ⊕ ι₂) j).comapDomain Sum.inl
      Sum.inl_injective.injOn = j :=
  Finsupp.ext fun _ ↦ by simp [Finsupp.mapDomain_apply_of_injective Sum.inl_injective]

private lemma comapDomain_inr_mapDomain_inl (j : ι₁ →₀ ℕ) :
    (Finsupp.mapDomain (Sum.inl : ι₁ → ι₁ ⊕ ι₂) j).comapDomain Sum.inr
      Sum.inr_injective.injOn = 0 :=
  Finsupp.ext fun β ↦ by simpa using Finsupp.mapDomain_of_notMem_range j (Sum.inr β) (by simp)

private lemma comapDomain_inr_mapDomain_inr (j : ι₂ →₀ ℕ) :
    (Finsupp.mapDomain (Sum.inr : ι₂ → ι₁ ⊕ ι₂) j).comapDomain Sum.inr
      Sum.inr_injective.injOn = j :=
  Finsupp.ext fun _ ↦ by simp [Finsupp.mapDomain_apply_of_injective Sum.inr_injective]

private lemma comapDomain_inl_mapDomain_inr (j : ι₂ →₀ ℕ) :
    (Finsupp.mapDomain (Sum.inr : ι₂ → ι₁ ⊕ ι₂) j).comapDomain Sum.inl
      Sum.inl_injective.injOn = 0 :=
  Finsupp.ext fun α ↦ by simpa using Finsupp.mapDomain_of_notMem_range j (Sum.inl α) (by simp)

private lemma multiDegree_eq_comapDomain_add (j : (ι₁ ⊕ ι₂) →₀ ℕ) :
    multiDegree j =
      multiDegree (j.comapDomain Sum.inl Sum.inl_injective.injOn) +
      multiDegree (j.comapDomain Sum.inr Sum.inr_injective.injOn) := by
  have hj : j = Finsupp.mapDomain Sum.inl (j.comapDomain Sum.inl Sum.inl_injective.injOn) +
      Finsupp.mapDomain Sum.inr (j.comapDomain Sum.inr Sum.inr_injective.injOn) := by
    ext x; cases x with
    | inl α =>
      simp only [Finsupp.add_apply, Finsupp.mapDomain_apply_of_injective Sum.inl_injective,
        Finsupp.comapDomain_apply]
      rw [Finsupp.mapDomain_of_notMem_range _ (Sum.inl α) (by simp), add_zero]
    | inr β =>
      simp only [Finsupp.add_apply, Finsupp.mapDomain_apply_of_injective Sum.inr_injective,
        Finsupp.comapDomain_apply]
      rw [Finsupp.mapDomain_of_notMem_range _ (Sum.inr β) (by simp), zero_add]
  conv_lhs => rw [hj]
  rw [multiDegree_add, multiDegree_mapDomain, multiDegree_mapDomain]

/-- Direct-sum product of two bi-graded series `a₁` on `ι₁` and `a₂` on `ι₂`, representing
`D₁(z₁, z̄₁) + D₂(z₂, z̄₂)` on a product Kähler manifold indexed by `ι₁ ⊕ ι₂`. -/
noncomputable def prodBidegreeSeries (a₁ : (ι₁ →₀ ℕ) → (ι₁ →₀ ℕ) → ℂ)
    (a₂ : (ι₂ →₀ ℕ) → (ι₂ →₀ ℕ) → ℂ) (j k : (ι₁ ⊕ ι₂) →₀ ℕ) : ℂ :=
  (if multiDegree (j.comapDomain Sum.inr Sum.inr_injective.injOn) = 0 ∧
      multiDegree (k.comapDomain Sum.inr Sum.inr_injective.injOn) = 0 then
    a₁ (j.comapDomain Sum.inl Sum.inl_injective.injOn)
      (k.comapDomain Sum.inl Sum.inl_injective.injOn) else 0) +
  (if multiDegree (j.comapDomain Sum.inl Sum.inl_injective.injOn) = 0 ∧
      multiDegree (k.comapDomain Sum.inl Sum.inl_injective.injOn) = 0 then
    a₂ (j.comapDomain Sum.inr Sum.inr_injective.injOn)
      (k.comapDomain Sum.inr Sum.inr_injective.injOn) else 0)

@[simp, grind =]
theorem prodBidegreeSeries_apply (a₁ : (ι₁ →₀ ℕ) → (ι₁ →₀ ℕ) → ℂ)
    (a₂ : (ι₂ →₀ ℕ) → (ι₂ →₀ ℕ) → ℂ) (j k : (ι₁ ⊕ ι₂) →₀ ℕ) :
    prodBidegreeSeries a₁ a₂ j k =
      (if multiDegree (j.comapDomain Sum.inr Sum.inr_injective.injOn) = 0 ∧
          multiDegree (k.comapDomain Sum.inr Sum.inr_injective.injOn) = 0 then
        a₁ (j.comapDomain Sum.inl Sum.inl_injective.injOn)
          (k.comapDomain Sum.inl Sum.inl_injective.injOn) else 0) +
      (if multiDegree (j.comapDomain Sum.inl Sum.inl_injective.injOn) = 0 ∧
          multiDegree (k.comapDomain Sum.inl Sum.inl_injective.injOn) = 0 then
        a₂ (j.comapDomain Sum.inr Sum.inr_injective.injOn)
          (k.comapDomain Sum.inr Sum.inr_injective.injOn) else 0) := rfl

theorem prodBidegreeSeries_zero_zero (a₁ : (ι₁ →₀ ℕ) → (ι₁ →₀ ℕ) → ℂ)
    (a₂ : (ι₂ →₀ ℕ) → (ι₂ →₀ ℕ) → ℂ) :
    prodBidegreeSeries a₁ a₂ 0 0 = a₁ 0 0 + a₂ 0 0 := by simp [prodBidegreeSeries_apply]

theorem prodBidegreeSeries_mapDomain_inl (a₁ : (ι₁ →₀ ℕ) → (ι₁ →₀ ℕ) → ℂ)
    (a₂ : (ι₂ →₀ ℕ) → (ι₂ →₀ ℕ) → ℂ) {j₁ k₁ : ι₁ →₀ ℕ} (h : j₁ ≠ 0 ∨ k₁ ≠ 0) :
    prodBidegreeSeries a₁ a₂ (Finsupp.mapDomain Sum.inl j₁) (Finsupp.mapDomain Sum.inl k₁) =
      a₁ j₁ k₁ := by
  rw [prodBidegreeSeries_apply, comapDomain_inr_mapDomain_inl, comapDomain_inr_mapDomain_inl,
    comapDomain_inl_mapDomain_inl, comapDomain_inl_mapDomain_inl]
  have hnot : ¬ (j₁ = 0 ∧ k₁ = 0) := fun ⟨hj, hk⟩ ↦ h.elim (· hj) (· hk)
  simp [hnot]

theorem prodBidegreeSeries_mapDomain_inr (a₁ : (ι₁ →₀ ℕ) → (ι₁ →₀ ℕ) → ℂ)
    (a₂ : (ι₂ →₀ ℕ) → (ι₂ →₀ ℕ) → ℂ) {j₂ k₂ : ι₂ →₀ ℕ} (h : j₂ ≠ 0 ∨ k₂ ≠ 0) :
    prodBidegreeSeries a₁ a₂ (Finsupp.mapDomain Sum.inr j₂) (Finsupp.mapDomain Sum.inr k₂) =
      a₂ j₂ k₂ := by
  rw [prodBidegreeSeries_apply, comapDomain_inl_mapDomain_inr, comapDomain_inl_mapDomain_inr,
    comapDomain_inr_mapDomain_inr, comapDomain_inr_mapDomain_inr]
  have hnot : ¬ (j₂ = 0 ∧ k₂ = 0) := fun ⟨hj, hk⟩ ↦ h.elim (· hj) (· hk)
  simp [hnot]

/-- The direct-sum product of two diastasis series is a diastasis series. -/
theorem IsDiastasisSeries.prodBidegreeSeries {a₁ : (ι₁ →₀ ℕ) → (ι₁ →₀ ℕ) → ℂ}
    {a₂ : (ι₂ →₀ ℕ) → (ι₂ →₀ ℕ) → ℂ} (ha₁ : IsDiastasisSeries a₁) (ha₂ : IsDiastasisSeries a₂) :
    IsDiastasisSeries (prodBidegreeSeries a₁ a₂) :=
  ⟨fun j ↦ by simp [prodBidegreeSeries_apply, ha₁.right_zero, ha₂.right_zero],
    fun k ↦ by simp [prodBidegreeSeries_apply, ha₁.left_zero, ha₂.left_zero]⟩

/-- Fixing `a₁ 0 0 = 0`, the direct-sum product series is a diastasis series iff both factors are.
-/
theorem isDiastasisSeries_prodBidegreeSeries_iff {a₁ : (ι₁ →₀ ℕ) → (ι₁ →₀ ℕ) → ℂ}
    {a₂ : (ι₂ →₀ ℕ) → (ι₂ →₀ ℕ) → ℂ} (ha₁0 : a₁ 0 0 = 0) :
    IsDiastasisSeries (prodBidegreeSeries a₁ a₂) ↔
      IsDiastasisSeries a₁ ∧ IsDiastasisSeries a₂ := by
  refine ⟨fun hprod ↦ ?_, fun ⟨ha₁, ha₂⟩ ↦ ha₁.prodBidegreeSeries ha₂⟩
  have ha₂0 : a₂ 0 0 = 0 := by
    have h00 := hprod.right_zero 0; rwa [prodBidegreeSeries_zero_zero, ha₁0, zero_add] at h00
  refine ⟨⟨fun j₁ ↦ ?_, fun k₁ ↦ ?_⟩, ⟨fun j₂ ↦ ?_, fun k₂ ↦ ?_⟩⟩
  · by_cases h : j₁ = 0; · simpa [h] using ha₁0
    rw [← prodBidegreeSeries_mapDomain_inl a₁ a₂ (Or.inl h), Finsupp.mapDomain_zero]
    exact hprod.right_zero _
  · by_cases h : k₁ = 0; · simpa [h] using ha₁0
    rw [← prodBidegreeSeries_mapDomain_inl a₁ a₂ (Or.inr h), Finsupp.mapDomain_zero]
    exact hprod.left_zero _
  · by_cases h : j₂ = 0; · simpa [h] using ha₂0
    rw [← prodBidegreeSeries_mapDomain_inr a₁ a₂ (Or.inl h), Finsupp.mapDomain_zero]
    exact hprod.right_zero _
  · by_cases h : k₂ = 0; · simpa [h] using ha₂0
    rw [← prodBidegreeSeries_mapDomain_inr a₁ a₂ (Or.inr h), Finsupp.mapDomain_zero]
    exact hprod.left_zero _

private lemma prodBidegreeSeries_vanish_of_deg_pred_iff (P : ℕ → ℕ → Prop)
    (hP : ∀ p q, P p q → p ≠ 0 ∨ q ≠ 0) (a₁ : (ι₁ →₀ ℕ) → (ι₁ →₀ ℕ) → ℂ)
    (a₂ : (ι₂ →₀ ℕ) → (ι₂ →₀ ℕ) → ℂ) :
    (∀ j k, P (multiDegree j) (multiDegree k) → prodBidegreeSeries a₁ a₂ j k = 0) ↔
      (∀ j₁ k₁, P (multiDegree j₁) (multiDegree k₁) → a₁ j₁ k₁ = 0) ∧
      (∀ j₂ k₂, P (multiDegree j₂) (multiDegree k₂) → a₂ j₂ k₂ = 0) := by
  refine ⟨fun hprod ↦ ⟨fun j₁ k₁ h ↦ ?_, fun j₂ k₂ h ↦ ?_⟩, fun ⟨h₁, h₂⟩ j k h ↦ ?_⟩
  · have hne := (hP _ _ h).imp (mt (multiDegree_eq_zero_iff j₁).mpr)
      (mt (multiDegree_eq_zero_iff k₁).mpr)
    rw [← prodBidegreeSeries_mapDomain_inl a₁ a₂ hne]
    exact hprod _ _ (by simpa [multiDegree_mapDomain] using h)
  · have hne := (hP _ _ h).imp (mt (multiDegree_eq_zero_iff j₂).mpr)
      (mt (multiDegree_eq_zero_iff k₂).mpr)
    rw [← prodBidegreeSeries_mapDomain_inr a₁ a₂ hne]
    exact hprod _ _ (by simpa [multiDegree_mapDomain] using h)
  · rw [prodBidegreeSeries_apply]
    have hj := multiDegree_eq_comapDomain_add j; have hk := multiDegree_eq_comapDomain_add k
    split_ifs with hr hl hl
    · exfalso; rw [hl.1, hr.1] at hj; rw [hl.2, hr.2] at hk
      exact (hP _ _ h).elim (· hj) (· hk)
    · rw [hr.1, add_zero] at hj; rw [hr.2, add_zero] at hk; rw [h₁ _ _ (hj ▸ hk ▸ h), add_zero]
    · rw [hl.1, zero_add] at hj; rw [hl.2, zero_add] at hk; rw [zero_add, h₂ _ _ (hj ▸ hk ▸ h)]
    · simp

/-- A direct-sum product series has no forbidden monomials iff both factors do. -/
theorem hasNoForbiddenMonomials_prodBidegreeSeries_iff (a₁ : (ι₁ →₀ ℕ) → (ι₁ →₀ ℕ) → ℂ)
    (a₂ : (ι₂ →₀ ℕ) → (ι₂ →₀ ℕ) → ℂ) :
    HasNoForbiddenMonomials (prodBidegreeSeries a₁ a₂) ↔
      HasNoForbiddenMonomials a₁ ∧ HasNoForbiddenMonomials a₂ :=
  prodBidegreeSeries_vanish_of_deg_pred_iff IsForbiddenBidegree
    (fun _ _ h ↦ Or.inl (by rcases h with ⟨h1, _⟩ | ⟨h2, _⟩ <;> omega)) a₁ a₂

/-- A direct-sum product series has no degree-`3` forbidden monomials iff both factors do. -/
theorem hasNoForbiddenTrinomials_prodBidegreeSeries_iff (a₁ : (ι₁ →₀ ℕ) → (ι₁ →₀ ℕ) → ℂ)
    (a₂ : (ι₂ →₀ ℕ) → (ι₂ →₀ ℕ) → ℂ) :
    HasNoForbiddenTrinomials (prodBidegreeSeries a₁ a₂) ↔
      HasNoForbiddenTrinomials a₁ ∧ HasNoForbiddenTrinomials a₂ :=
  prodBidegreeSeries_vanish_of_deg_pred_iff (fun p q ↦ (p = 1 ∧ q = 2) ∨ (p = 2 ∧ q = 1))
    (fun _ _ h ↦ Or.inl (by rcases h with ⟨h1, _⟩ | ⟨h2, _⟩ <;> omega)) a₁ a₂

section ProductBochner

variable [DecidableEq ι₁] [DecidableEq ι₂]

private lemma diagQuad_prodBidegreeSeries_iff (w₁ : ι₁ → ℂ) (w₂ : ι₂ → ℂ)
    (a₁ : (ι₁ →₀ ℕ) → (ι₁ →₀ ℕ) → ℂ) (a₂ : (ι₂ →₀ ℕ) → (ι₂ →₀ ℕ) → ℂ) :
    (∀ x y : ι₁ ⊕ ι₂, prodBidegreeSeries a₁ a₂ (Finsupp.single x 1) (Finsupp.single y 1) =
        if x = y then Sum.elim w₁ w₂ x else 0) ↔
      (∀ α β : ι₁, a₁ (Finsupp.single α 1) (Finsupp.single β 1) = if α = β then w₁ α else 0) ∧
      (∀ α β : ι₂, a₂ (Finsupp.single α 1) (Finsupp.single β 1) = if α = β then w₂ α else 0) := by
  have hll (α β : ι₁) : prodBidegreeSeries a₁ a₂ (Finsupp.single (Sum.inl α) 1)
      (Finsupp.single (Sum.inl β) 1) = a₁ (Finsupp.single α 1) (Finsupp.single β 1) := by
    rw [← Finsupp.mapDomain_single, ← Finsupp.mapDomain_single]
    exact prodBidegreeSeries_mapDomain_inl a₁ a₂ (Or.inl (Finsupp.single_ne_zero.mpr one_ne_zero))
  have hrr (α β : ι₂) : prodBidegreeSeries a₁ a₂ (Finsupp.single (Sum.inr α) 1)
      (Finsupp.single (Sum.inr β) 1) = a₂ (Finsupp.single α 1) (Finsupp.single β 1) := by
    rw [← Finsupp.mapDomain_single, ← Finsupp.mapDomain_single]
    exact prodBidegreeSeries_mapDomain_inr a₁ a₂ (Or.inl (Finsupp.single_ne_zero.mpr one_ne_zero))
  refine ⟨fun hQ ↦ ⟨fun α β ↦ by simpa [hll] using hQ (Sum.inl α) (Sum.inl β),
      fun α β ↦ by simpa [hrr] using hQ (Sum.inr α) (Sum.inr β)⟩, fun ⟨hQ₁, hQ₂⟩ x y ↦ ?_⟩
  cases x <;> cases y
  · simpa [hll] using hQ₁ _ _
  · rw [← Finsupp.mapDomain_single, ← Finsupp.mapDomain_single, prodBidegreeSeries_apply,
      comapDomain_inr_mapDomain_inr, comapDomain_inl_mapDomain_inl]; simp
  · rw [← Finsupp.mapDomain_single, ← Finsupp.mapDomain_single, prodBidegreeSeries_apply,
      comapDomain_inr_mapDomain_inr, comapDomain_inl_mapDomain_inl]; simp
  · simpa [hrr] using hQ₂ _ _

theorem isUnitQuadraticSeries_prodBidegreeSeries_iff (a₁ : (ι₁ →₀ ℕ) → (ι₁ →₀ ℕ) → ℂ)
    (a₂ : (ι₂ →₀ ℕ) → (ι₂ →₀ ℕ) → ℂ) :
    IsUnitQuadraticSeries (prodBidegreeSeries a₁ a₂) ↔
      IsUnitQuadraticSeries a₁ ∧ IsUnitQuadraticSeries a₂ := by
  have h1 : ∀ x : ι₁ ⊕ ι₂, Sum.elim (fun _ : ι₁ ↦ (1 : ℂ)) (fun _ : ι₂ ↦ (1 : ℂ)) x = 1 :=
    fun x ↦ by cases x <;> rfl
  simpa only [isUnitQuadraticSeries_iff, h1] using
    diagQuad_prodBidegreeSeries_iff (fun _ : ι₁ ↦ (1 : ℂ)) (fun _ : ι₂ ↦ (1 : ℂ)) a₁ a₂

/-- The direct-sum product of two Bochner series is a Bochner series. -/
theorem IsBochnerSeries.prodBidegreeSeries {a₁ : (ι₁ →₀ ℕ) → (ι₁ →₀ ℕ) → ℂ}
    {a₂ : (ι₂ →₀ ℕ) → (ι₂ →₀ ℕ) → ℂ} (ha₁ : IsBochnerSeries a₁) (ha₂ : IsBochnerSeries a₂) :
    IsBochnerSeries (prodBidegreeSeries a₁ a₂) :=
  ⟨ha₁.1.prodBidegreeSeries ha₂.1,
    (isUnitQuadraticSeries_prodBidegreeSeries_iff a₁ a₂).mpr ⟨ha₁.2.1, ha₂.2.1⟩,
    (hasNoForbiddenMonomials_prodBidegreeSeries_iff a₁ a₂).mpr ⟨ha₁.2.2, ha₂.2.2⟩⟩

/-- Fixing `a₁ 0 0 = 0`, the direct-sum product series is Bochner iff both factors are Bochner. -/
theorem isBochnerSeries_prodBidegreeSeries_iff {a₁ : (ι₁ →₀ ℕ) → (ι₁ →₀ ℕ) → ℂ}
    {a₂ : (ι₂ →₀ ℕ) → (ι₂ →₀ ℕ) → ℂ} (ha₁0 : a₁ 0 0 = 0) :
    IsBochnerSeries (prodBidegreeSeries a₁ a₂) ↔ IsBochnerSeries a₁ ∧ IsBochnerSeries a₂ := by
  simp only [isBochnerSeries_iff, isDiastasisSeries_prodBidegreeSeries_iff ha₁0,
    isUnitQuadraticSeries_prodBidegreeSeries_iff, hasNoForbiddenMonomials_prodBidegreeSeries_iff]
  tauto

/-- The direct-sum product of two Bochner-up-to-rescaling series is Bochner up to rescaling with
weights `Sum.elim c₁ c₂`. -/
theorem IsBochnerUpToRescaling.prodBidegreeSeries {c₁ : ι₁ → ℝ} {c₂ : ι₂ → ℝ}
    {a₁ : (ι₁ →₀ ℕ) → (ι₁ →₀ ℕ) → ℂ} {a₂ : (ι₂ →₀ ℕ) → (ι₂ →₀ ℕ) → ℂ}
    (ha₁ : IsBochnerUpToRescaling c₁ a₁) (ha₂ : IsBochnerUpToRescaling c₂ a₂) :
    IsBochnerUpToRescaling (Sum.elim c₁ c₂) (prodBidegreeSeries a₁ a₂) :=
  ⟨fun x ↦ Sum.casesOn x ha₁.1 ha₂.1, ha₁.2.1.prodBidegreeSeries ha₂.2.1,
    by simpa [Sum.elim_comp_map] using
      (diagQuad_prodBidegreeSeries_iff (fun α ↦ (c₁ α : ℂ)) (fun β ↦ (c₂ β : ℂ)) a₁ a₂).mpr
        ⟨ha₁.2.2.1, ha₂.2.2.1⟩,
    (hasNoForbiddenMonomials_prodBidegreeSeries_iff a₁ a₂).mpr ⟨ha₁.2.2.2, ha₂.2.2.2⟩⟩

/-- Fixing `a₁ 0 0 = 0`, the direct-sum product series is Bochner up to rescaling with weights
`Sum.elim c₁ c₂` iff both factors are Bochner up to rescaling. -/
theorem isBochnerUpToRescaling_prodBidegreeSeries_iff {c₁ : ι₁ → ℝ} {c₂ : ι₂ → ℝ}
    {a₁ : (ι₁ →₀ ℕ) → (ι₁ →₀ ℕ) → ℂ} {a₂ : (ι₂ →₀ ℕ) → (ι₂ →₀ ℕ) → ℂ} (ha₁0 : a₁ 0 0 = 0) :
    IsBochnerUpToRescaling (Sum.elim c₁ c₂) (prodBidegreeSeries a₁ a₂) ↔
      IsBochnerUpToRescaling c₁ a₁ ∧ IsBochnerUpToRescaling c₂ a₂ := by
  refine ⟨fun hprod ↦ ?_, fun ⟨ha₁, ha₂⟩ ↦ ha₁.prodBidegreeSeries ha₂⟩
  have ⟨hD₁, hD₂⟩ := (isDiastasisSeries_prodBidegreeSeries_iff ha₁0).mp hprod.2.1
  have ⟨hQ₁, hQ₂⟩ :=
    (diagQuad_prodBidegreeSeries_iff (fun α ↦ (c₁ α : ℂ)) (fun β ↦ (c₂ β : ℂ)) a₁ a₂).mp
      (by simpa [Sum.elim_comp_map] using hprod.2.2.1)
  have ⟨hF₁, hF₂⟩ := (hasNoForbiddenMonomials_prodBidegreeSeries_iff a₁ a₂).mp hprod.2.2.2
  exact ⟨⟨fun α ↦ hprod.1 (Sum.inl α), hD₁, hQ₁, hF₁⟩, ⟨fun β ↦ hprod.1 (Sum.inr β), hD₂, hQ₂, hF₂⟩⟩

end ProductBochner

end ProductSeries

/-! ### Formal Cauchy convolution and Taylor logarithm reduction -/

section FormalLogReduction

variable {ι : Type*} [DecidableEq ι]

/-- Cauchy product (bi-graded convolution) of two formal power series on `(ι →₀ ℕ) × (ι →₀ ℕ)`. -/
noncomputable def bidegreeMul (a b : (ι →₀ ℕ) → (ι →₀ ℕ) → ℂ) (j k : ι →₀ ℕ) : ℂ :=
  ∑ p ∈ Finset.antidiagonal j, ∑ q ∈ Finset.antidiagonal k, a p.1 q.1 * b p.2 q.2

@[simp, grind =]
theorem bidegreeMul_apply (a b : (ι →₀ ℕ) → (ι →₀ ℕ) → ℂ) (j k : ι →₀ ℕ) :
    bidegreeMul a b j k =
      ∑ p ∈ Finset.antidiagonal j, ∑ q ∈ Finset.antidiagonal k, a p.1 q.1 * b p.2 q.2 := rfl

/-- The multiplicative identity `1` in the ring of bi-graded formal power series. -/
def bidegreeOne (j k : ι →₀ ℕ) : ℂ := if j = 0 ∧ k = 0 then 1 else 0

@[simp, grind =]
theorem bidegreeOne_apply (j k : ι →₀ ℕ) : bidegreeOne j k = if j = 0 ∧ k = 0 then 1 else 0 := rfl

private lemma sum_antidiagonal_ite_fst (j : ι →₀ ℕ) (f : (ι →₀ ℕ) → ℂ) :
    (∑ p ∈ Finset.antidiagonal j, if p.1 = 0 then f p.2 else 0) = f j := by
  rw [Finset.sum_eq_single (0, j)]
  · simp
  · intro p hp hne
    have h1 : p.1 ≠ 0 :=
      fun h0 ↦ hne (Prod.ext h0 (by simpa [h0] using Finset.mem_antidiagonal.mp hp))
    simp [h1]
  · exact fun h ↦ absurd (Finset.mem_antidiagonal.mpr (zero_add j)) h

private lemma sum_antidiagonal_ite_snd (j : ι →₀ ℕ) (f : (ι →₀ ℕ) → ℂ) :
    (∑ p ∈ Finset.antidiagonal j, if p.2 = 0 then f p.1 else 0) = f j := by
  rw [Finset.sum_eq_single (j, 0)]
  · simp
  · intro p hp hne
    have h2 : p.2 ≠ 0 :=
      fun h0 ↦ hne (Prod.ext (by simpa [h0] using Finset.mem_antidiagonal.mp hp) h0)
    simp [h2]
  · exact fun h ↦ absurd (Finset.mem_antidiagonal.mpr (add_zero j)) h

@[simp]
theorem bidegreeMul_one_left (a : (ι →₀ ℕ) → (ι →₀ ℕ) → ℂ) : bidegreeMul bidegreeOne a = a := by
  ext j k
  simp only [bidegreeMul_apply, bidegreeOne_apply, ite_and, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_irrel, Finset.sum_const_zero, sum_antidiagonal_ite_fst]
  exact sum_antidiagonal_ite_fst j (a · k)

@[simp]
theorem bidegreeMul_one_right (a : (ι →₀ ℕ) → (ι →₀ ℕ) → ℂ) : bidegreeMul a bidegreeOne = a := by
  ext j k
  simp only [bidegreeMul_apply, bidegreeOne_apply, ite_and, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_irrel, Finset.sum_const_zero, sum_antidiagonal_ite_snd]
  exact sum_antidiagonal_ite_snd j (a · k)

/-- Formal power `a ^ m` under bi-graded Cauchy convolution. -/
noncomputable def bidegreePow (a : (ι →₀ ℕ) → (ι →₀ ℕ) → ℂ) : ℕ → (ι →₀ ℕ) → (ι →₀ ℕ) → ℂ
  | 0 => bidegreeOne
  | m + 1 => bidegreeMul (bidegreePow a m) a

@[simp]
theorem bidegreePow_zero (a : (ι →₀ ℕ) → (ι →₀ ℕ) → ℂ) : bidegreePow a 0 = bidegreeOne := rfl

theorem bidegreePow_succ (a : (ι →₀ ℕ) → (ι →₀ ℕ) → ℂ) (m : ℕ) :
    bidegreePow a (m + 1) = bidegreeMul (bidegreePow a m) a := rfl

@[simp]
theorem bidegreePow_one (a : (ι →₀ ℕ) → (ι →₀ ℕ) → ℂ) : bidegreePow a 1 = a :=
  bidegreeMul_one_left a

/-- Order-`M` truncated Taylor logarithm `∑_{m=1}^M ((-1)^{m-1} / m) x^m` of `ln (1 + x)`. -/
noncomputable def bidegreeLogTrunc (M : ℕ) (x : (ι →₀ ℕ) → (ι →₀ ℕ) → ℂ) (j k : ι →₀ ℕ) : ℂ :=
  ∑ m ∈ Finset.Icc 1 M, ((-1 : ℂ) ^ (m - 1) / (m : ℂ)) * bidegreePow x m j k

@[simp, grind =]
theorem bidegreeLogTrunc_apply (M : ℕ) (x : (ι →₀ ℕ) → (ι →₀ ℕ) → ℂ) (j k : ι →₀ ℕ) :
    bidegreeLogTrunc M x j k =
      ∑ m ∈ Finset.Icc 1 M, ((-1 : ℂ) ^ (m - 1) / (m : ℂ)) * bidegreePow x m j k := rfl

/-- Adding a constant term `c` to a bi-graded formal power series `x`. -/
def bidegreeAddConst (c : ℂ) (x : (ι →₀ ℕ) → (ι →₀ ℕ) → ℂ) (j k : ι →₀ ℕ) : ℂ :=
  c * bidegreeOne j k + x j k

@[simp, grind =]
theorem bidegreeAddConst_apply (c : ℂ) (x : (ι →₀ ℕ) → (ι →₀ ℕ) → ℂ) (j k : ι →₀ ℕ) :
    bidegreeAddConst c x j k = c * bidegreeOne j k + x j k := rfl

/-- Degree-threshold vanishing: if `x` is a diastasis series, then `bidegreePow x m` vanishes at
every `(j, k)` with `|j| < m` or `|k| < m`. -/
theorem bidegreePow_eq_zero_of_lt_multiDegree {x : (ι →₀ ℕ) → (ι →₀ ℕ) → ℂ}
    (hx : IsDiastasisSeries x) :
    ∀ {m : ℕ} {j k : ι →₀ ℕ}, multiDegree j < m ∨ multiDegree k < m → bidegreePow x m j k = 0
  | 0, _, _, h => by omega
  | m + 1, j, k, h => by
    rw [bidegreePow_succ, bidegreeMul_apply]
    refine Finset.sum_eq_zero fun p hp ↦ Finset.sum_eq_zero fun q hq ↦ ?_
    by_cases hxpq : x p.2 q.2 = 0
    · simp [hxpq]
    · have ⟨hp2, hq2⟩ := hx.one_le_multiDegree_of_ne_zero hxpq
      have hpdeg : multiDegree p.1 + multiDegree p.2 = multiDegree j := by
        rw [← multiDegree_add, Finset.mem_antidiagonal.mp hp]
      have hqdeg : multiDegree q.1 + multiDegree q.2 = multiDegree k := by
        rw [← multiDegree_add, Finset.mem_antidiagonal.mp hq]
      rw [bidegreePow_eq_zero_of_lt_multiDegree hx (by omega), zero_mul]

/-- Every power `bidegreePow x m` (`2 ≤ m`) of a diastasis series vanishes on forbidden bidegrees.
-/
theorem bidegreePow_eq_zero_of_isForbiddenBidegree {x : (ι →₀ ℕ) → (ι →₀ ℕ) → ℂ}
    (hx : IsDiastasisSeries x) {m : ℕ} (hm : 2 ≤ m) {j k : ι →₀ ℕ}
    (hforb : IsForbiddenBidegree (multiDegree j) (multiDegree k)) :
    bidegreePow x m j k = 0 :=
  bidegreePow_eq_zero_of_lt_multiDegree hx
    (hforb.elim (fun ⟨hj, _⟩ ↦ Or.inl (by omega)) (fun ⟨_, hk⟩ ↦ Or.inr (by omega)))

/-- The truncated logarithm `bidegreeLogTrunc M x` of a diastasis series is a diastasis series. -/
theorem isDiastasisSeries_bidegreeLogTrunc (M : ℕ) {x : (ι →₀ ℕ) → (ι →₀ ℕ) → ℂ}
    (hx : IsDiastasisSeries x) : IsDiastasisSeries (bidegreeLogTrunc M x) := by
  refine ⟨fun j ↦ Finset.sum_eq_zero fun m hm ↦ ?_, fun k ↦ Finset.sum_eq_zero fun m hm ↦ ?_⟩
  · have hm1 := (Finset.mem_Icc.mp hm).1
    rw [bidegreePow_eq_zero_of_lt_multiDegree hx (Or.inr (by simp; omega)), mul_zero]
  · have hm1 := (Finset.mem_Icc.mp hm).1
    rw [bidegreePow_eq_zero_of_lt_multiDegree hx (Or.inl (by simp; omega)), mul_zero]

/-- For `1 ≤ M` and a diastasis series `x`, `bidegreeLogTrunc M x` agrees with `x` on every
forbidden bidegree. -/
theorem bidegreeLogTrunc_eq_of_isForbiddenBidegree {M : ℕ} (hM : 1 ≤ M)
    {x : (ι →₀ ℕ) → (ι →₀ ℕ) → ℂ} (hx : IsDiastasisSeries x) {j k : ι →₀ ℕ}
    (hforb : IsForbiddenBidegree (multiDegree j) (multiDegree k)) :
    bidegreeLogTrunc M x j k = x j k := by
  rw [bidegreeLogTrunc_apply, Finset.sum_eq_single 1]
  · simp [bidegreePow_one]
  · intro m hm hm1
    have h2 : 2 ≤ m := by have := (Finset.mem_Icc.mp hm).1; omega
    rw [bidegreePow_eq_zero_of_isForbiddenBidegree hx h2 hforb, mul_zero]
  · exact fun h1 ↦ absurd (Finset.mem_Icc.mpr ⟨le_rfl, hM⟩) h1

/-- Logarithmic reduction theorem: for `1 ≤ M` and any finite family of diastasis series `x_r`,
every forbidden-bidegree coefficient of `∑ r ∈ S, c r * ln_M(1 + x_r)` equals that of
`∑ r ∈ S, c r * (1 + x_r)`. -/
theorem sum_bidegreeLogTrunc_eq_sum_addConst_of_isForbiddenBidegree {κ : Type*} {M : ℕ}
    (hM : 1 ≤ M) (S : Finset κ) (c : κ → ℂ) (x : κ → (ι →₀ ℕ) → (ι →₀ ℕ) → ℂ)
    (hx : ∀ r ∈ S, IsDiastasisSeries (x r)) {j k : ι →₀ ℕ}
    (hforb : IsForbiddenBidegree (multiDegree j) (multiDegree k)) :
    (∑ r ∈ S, c r * bidegreeLogTrunc M (x r) j k) =
      ∑ r ∈ S, c r * bidegreeAddConst 1 (x r) j k := by
  have hj0 : j ≠ 0 := fun h0 ↦ by
    rw [h0, multiDegree_zero] at hforb; rcases hforb with ⟨h1, _⟩ | ⟨h2, _⟩ <;> omega
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  rw [bidegreeLogTrunc_eq_of_isForbiddenBidegree hM (hx r hr) hforb, bidegreeAddConst_apply,
    bidegreeOne_apply]; simp [hj0]

/-- Equivalence of forbidden-monomial vanishing between `∑ r ∈ S, c r * ln_M(1 + x_r)` and
`∑ r ∈ S, c r * (1 + x_r)` for a finite family of diastasis series (`1 ≤ M`). -/
theorem hasNoForbiddenMonomials_sum_bidegreeLogTrunc_iff {κ : Type*} {M : ℕ} (hM : 1 ≤ M)
    (S : Finset κ) (c : κ → ℂ) (x : κ → (ι →₀ ℕ) → (ι →₀ ℕ) → ℂ)
    (hx : ∀ r ∈ S, IsDiastasisSeries (x r)) :
    HasNoForbiddenMonomials (fun j k ↦ ∑ r ∈ S, c r * bidegreeLogTrunc M (x r) j k) ↔
      HasNoForbiddenMonomials (fun j k ↦ ∑ r ∈ S, c r * bidegreeAddConst 1 (x r) j k) := by
  constructor <;> intro h j k hforb <;> dsimp only
  · rw [← sum_bidegreeLogTrunc_eq_sum_addConst_of_isForbiddenBidegree hM S c x hx hforb]
    exact h j k hforb
  · rw [sum_bidegreeLogTrunc_eq_sum_addConst_of_isForbiddenBidegree hM S c x hx hforb]
    exact h j k hforb

/-- Equivalence of degree-`3` forbidden-monomial vanishing between `∑ r ∈ S, c r * ln_M(1 + x_r)`
and `∑ r ∈ S, c r * (1 + x_r)` for a finite family of diastasis series (`1 ≤ M`). -/
theorem hasNoForbiddenTrinomials_sum_bidegreeLogTrunc_iff {κ : Type*} {M : ℕ} (hM : 1 ≤ M)
    (S : Finset κ) (c : κ → ℂ) (x : κ → (ι →₀ ℕ) → (ι →₀ ℕ) → ℂ)
    (hx : ∀ r ∈ S, IsDiastasisSeries (x r)) :
    HasNoForbiddenTrinomials (fun j k ↦ ∑ r ∈ S, c r * bidegreeLogTrunc M (x r) j k) ↔
      HasNoForbiddenTrinomials (fun j k ↦ ∑ r ∈ S, c r * bidegreeAddConst 1 (x r) j k) := by
  have toForb : ∀ {j k : ι →₀ ℕ},
      ((multiDegree j = 1 ∧ multiDegree k = 2) ∨ (multiDegree j = 2 ∧ multiDegree k = 1)) →
        IsForbiddenBidegree (multiDegree j) (multiDegree k) :=
    fun h ↦ h.elim (fun ⟨h1, h2⟩ ↦ Or.inl ⟨h1, by omega⟩) (fun ⟨h1, h2⟩ ↦ Or.inr ⟨by omega, h2⟩)
  constructor <;> intro h j k htri <;> dsimp only
  · rw [← sum_bidegreeLogTrunc_eq_sum_addConst_of_isForbiddenBidegree hM S c x hx (toForb htri)]
    exact h j k htri
  · rw [sum_bidegreeLogTrunc_eq_sum_addConst_of_isForbiddenBidegree hM S c x hx (toForb htri)]
    exact h j k htri

end FormalLogReduction

/-! ### Concrete examples -/

section Examples

/-- The flat Euclidean polarized Kähler potential `(q, p) ↦ q * star p` on `ℂ`. -/
def flatKahlerKernel : ℂ → ℂ → ℂ := fun q p ↦ q * star p

@[simp, grind =]
theorem flatKahlerKernel_apply (q p : ℂ) : flatKahlerKernel q p = q * star p := rfl

/-- The flat Kähler kernel on `ℂ` is Hermitian. -/
theorem isHermitianKernel_flatKahlerKernel : IsHermitianKernel flatKahlerKernel :=
  fun p q ↦ by simp [flatKahlerKernel_apply, mul_comm]

/-- Calabi's diastasis for the flat Kähler potential on `ℂ` is the squared distance `|q - p|^2`. -/
theorem calabiDiastasis_flatKahlerKernel (p q : ℂ) :
    calabiDiastasis flatKahlerKernel p q = ((Complex.normSq (q - p) : ℝ) : ℂ) := by
  rw [calabiDiastasis_def]; simp only [flatKahlerKernel_apply, Complex.star_def]
  rw [← Complex.mul_conj, map_sub]; ring

theorem calabiDiastasisReal_flatKahlerKernel (p q : ℂ) :
    calabiDiastasisReal flatKahlerKernel p q = Complex.normSq (q - p) := by
  rw [calabiDiastasisReal_def, calabiDiastasis_flatKahlerKernel, Complex.ofReal_re]

/-- An asymmetric non-Hermitian kernel `(q, _) ↦ q` on `ℂ`. -/
def asymKahlerKernel : ℂ → ℂ → ℂ := fun q _ ↦ q

@[simp, grind =]
theorem asymKahlerKernel_apply (q p : ℂ) : asymKahlerKernel q p = q := rfl

/-- `asymKahlerKernel` is not Hermitian. -/
theorem not_isHermitianKernel_asymKahlerKernel : ¬ IsHermitianKernel asymKahlerKernel := fun h ↦ by
  have h01 := h 1 0; simp [asymKahlerKernel_apply] at h01

/-- The standard Euclidean Bochner series `∑ α, |z_α|^2` on an arbitrary index set `ι`. -/
def standardBochnerSeries {ι : Type*} [DecidableEq ι] (j k : ι →₀ ℕ) : ℂ :=
  if j = k ∧ multiDegree j = 1 then 1 else 0

@[simp, grind =]
theorem standardBochnerSeries_apply {ι : Type*} [DecidableEq ι] (j k : ι →₀ ℕ) :
    standardBochnerSeries j k = if j = k ∧ multiDegree j = 1 then 1 else 0 := rfl

/-- `standardBochnerSeries` is a Bochner series for every coordinate index type `ι`. -/
theorem isBochnerSeries_standardBochnerSeries {ι : Type*} [DecidableEq ι] :
    IsBochnerSeries (standardBochnerSeries (ι := ι)) := by
  refine ⟨⟨fun j ↦ ?_, fun k ↦ ?_⟩, fun α β ↦ ?_, fun j k hforb ↦ ?_⟩
  · simp only [standardBochnerSeries_apply]; split_ifs with h
    · rcases h with ⟨rfl, h1⟩; simp at h1
    · rfl
  · simp [standardBochnerSeries_apply]
  · simp only [standardBochnerSeries_apply, multiDegree_single, and_true]
    by_cases hαβ : α = β; · simp [hαβ]
    have hne : Finsupp.single α 1 ≠ Finsupp.single β 1 :=
      fun h ↦ hαβ ((Finsupp.single_left_inj one_ne_zero).mp h)
    simp [hαβ, hne]
  · simp only [standardBochnerSeries_apply]; split_ifs with h
    · rcases h with ⟨rfl, h1⟩; rcases hforb with ⟨_, h2⟩ | ⟨h2, _⟩ <;> omega
    · rfl

/-- On `Fin 2`, `standardBochnerSeries` is Bochner up to rescaling with unit weights. -/
theorem isBochnerUpToRescaling_standardBochnerSeries_finTwo :
    IsBochnerUpToRescaling (fun _ : Fin 2 ↦ (1 : ℝ)) (standardBochnerSeries (ι := Fin 2)) :=
  (isBochnerUpToRescaling_one_iff _).mpr isBochnerSeries_standardBochnerSeries

/-- A diastasis series on `Fin 2` with unit quadratic part plus a conjugate pair of degree-`3`
forbidden monomials `z_0 z̄_1^2 + z̄_0 z_1^2`. -/
noncomputable def cubicTrinomialSeries (j k : Fin 2 →₀ ℕ) : ℂ :=
  standardBochnerSeries j k +
    (if j = Finsupp.single 0 1 ∧ k = Finsupp.single 1 2 then 1 else 0) +
    (if j = Finsupp.single 1 2 ∧ k = Finsupp.single 0 1 then 1 else 0)

@[simp, grind =]
theorem cubicTrinomialSeries_apply (j k : Fin 2 →₀ ℕ) :
    cubicTrinomialSeries j k =
      standardBochnerSeries j k +
        (if j = Finsupp.single 0 1 ∧ k = Finsupp.single 1 2 then 1 else 0) +
        (if j = Finsupp.single 1 2 ∧ k = Finsupp.single 0 1 then 1 else 0) := rfl

/-- `cubicTrinomialSeries` is a diastasis series on `Fin 2`. -/
theorem isDiastasisSeries_cubicTrinomialSeries : IsDiastasisSeries cubicTrinomialSeries := by
  have h1 : (0 : Fin 2 →₀ ℕ) ≠ Finsupp.single 0 1 := (Finsupp.single_ne_zero.mpr one_ne_zero).symm
  have h2 : (0 : Fin 2 →₀ ℕ) ≠ Finsupp.single 1 2 := (Finsupp.single_ne_zero.mpr (by decide)).symm
  refine ⟨fun j ↦ ?_, fun k ↦ ?_⟩
  · rw [cubicTrinomialSeries_apply, isBochnerSeries_standardBochnerSeries.1.right_zero j]
    simp [h1, h2]
  · rw [cubicTrinomialSeries_apply, isBochnerSeries_standardBochnerSeries.1.left_zero k]
    simp [h1, h2]

/-- `cubicTrinomialSeries` has a nonzero degree-`3` forbidden monomial of bidegree `(1, 2)`. -/
theorem not_hasNoForbiddenTrinomials_cubicTrinomialSeries :
    ¬ HasNoForbiddenTrinomials cubicTrinomialSeries := by
  apply not_hasNoForbiddenTrinomials_of_ne_zero (j := Finsupp.single 0 1) (k := Finsupp.single 1 2)
  · exact Or.inl ⟨by simp, by simp⟩
  · have hne : Finsupp.single (0 : Fin 2) 1 ≠ Finsupp.single 1 2 := fun h ↦ by
      have h0 := congrArg (fun f ↦ f 0) h; simp at h0
    simp [cubicTrinomialSeries_apply, standardBochnerSeries_apply, hne]

/-- `cubicTrinomialSeries` is not a Bochner series. -/
theorem not_isBochnerSeries_cubicTrinomialSeries : ¬ IsBochnerSeries cubicTrinomialSeries :=
  fun h ↦ not_hasNoForbiddenTrinomials_cubicTrinomialSeries h.hasNoForbiddenTrinomials

/-- `cubicTrinomialSeries` is not Bochner up to rescaling for any weights `c : Fin 2 → ℝ`. -/
theorem not_isBochnerUpToRescaling_cubicTrinomialSeries (c : Fin 2 → ℝ) :
    ¬ IsBochnerUpToRescaling c cubicTrinomialSeries :=
  fun h ↦ not_hasNoForbiddenTrinomials_cubicTrinomialSeries h.hasNoForbiddenTrinomials

end Examples

end Complex
