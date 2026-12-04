module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Nat.Factorial.Basic

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Confluent Hypergeometric Archimedean Factors at Holomorphic Weights

In Goro Shimura's analytic continuation of Siegel and unitary Eisenstein series (Shimura 1997,
Chapter 4, Sections 16–18), the archimedean confluent hypergeometric integral $\xi(Y, H, s, s')$
over a tube domain of Hermitian or symmetric matrices of rank $r \ge 1$ simplifies explicitly at
scalar holomorphic modular weights $(k, 0)$ satisfying the Siegel bound $0 < r \le k$:

1. **Rationalized Hermitian Gamma denominators**: Up to an archimedean power of $\pi$, the
   multivariate Gamma product $\Gamma_r(k)$ reduces to the descending factorial product
   $$
     \Gamma_r^{\mathrm{alg}}(k) = \prod_{j = 0}^{r - 1} (k - 1 - j)! \in \mathbb{Q}.
   $$
   Incrementing the weight $k \mapsto k + 1$ via the Maass–Shimura differential operator multiplies
   $\Gamma_r^{\mathrm{alg}}(k)$ by the degree-$r$ integer Pochhammer polynomial
   $\prod_{j = 0}^{r - 1} (k - j)$, which is strictly positive in the holomorphic regime $k \ge r$
   and vanishes identically in the subcritical regime $k < r$.
2. **Koecher support and critical boundary constant term**: For period determinant $y > 0$,
   Fourier index determinant $d = \det H \in \mathbb{R}$, and trace pairing
   $t = \mathrm{tr}(H Y) \in \mathbb{R}$, the holomorphic archimedean Fourier kernel
   $\mathcal{K}_{r, k}(y, d, t)$ vanishes identically whenever $d < 0$ (indefinite Fourier indices)
   and whenever $d = 0$ with $k > r$ (singular non-zero-rank boundary indices above the critical
   weight), while specializing at the critical Klingen boundary weight $k = r$ to the non-vanishing
   boundary exponential $y^r e^{-2\pi t}$ at $d = 0$.
3. **Parabolic covariance, block-diagonal multiplicativity, and rapid decay**: The kernel satisfies
   exact Siegel modular scaling covariance $(y, d) \mapsto (c y, c^{-1} d)$ of weight $c^r$,
   multiplicativity across block-diagonal embeddings, polynomial compatibility under Maass–Shimura
   weight-raising and Klingen rank-lowering, smooth eigenfunction differentiation
   $\partial_t^n \mathcal{K}_{r, k} = (-2\pi)^n \mathcal{K}_{r, k}$, and Schwartz-type rapid
   exponential decay $t^n \mathcal{K}_{r, k}(y, d, t) \to 0$ as $t \to +\infty$.

## Main declarations

* `UnitaryShimura.ConfluentArchimedeanFactor.HolomorphicSiegelWeight`: structure packaging a
  tube-domain rank $r > 0$ and holomorphic modular weight $k \ge r$.
* `UnitaryShimura.ConfluentArchimedeanFactor.ellipticWeight`,
  `UnitaryShimura.ConfluentArchimedeanFactor.picardUnitaryWeight`,
  `UnitaryShimura.ConfluentArchimedeanFactor.criticalBoundaryWeight`,
  `UnitaryShimura.ConfluentArchimedeanFactor.raiseWeight`,
  `UnitaryShimura.ConfluentArchimedeanFactor.klingenSubWeight`: concrete ground constructors and
  parabolic weight transformations.
* `UnitaryShimura.ConfluentArchimedeanFactor.hermitianGammaFactorial`,
  `UnitaryShimura.ConfluentArchimedeanFactor.maassWeightPochhammer`,
  `UnitaryShimura.ConfluentArchimedeanFactor.iteratedMaassPochhammer`: rationalized Hermitian Gamma
  factorial product and single/iterated Maass–Shimura Pochhammer polynomials.
* `UnitaryShimura.ConfluentArchimedeanFactor.hermitianGammaFactorial_pos`,
  `UnitaryShimura.ConfluentArchimedeanFactor.hermitianGammaFactorial_succ_weight`,
  `UnitaryShimura.ConfluentArchimedeanFactor.hermitianGammaFactorial_add_weight`,
  `UnitaryShimura.ConfluentArchimedeanFactor.subcritical_pochhammer_vanishes`: strict positivity,
  polynomial weight-shift identities, and subcritical vanishing sharpness.
* `UnitaryShimura.ConfluentArchimedeanFactor.holomorphicArchKernel`,
  `UnitaryShimura.ConfluentArchimedeanFactor.normalizedArchimedeanFactor`: piecewise holomorphic
  archimedean Fourier kernel and its Gamma-normalized counterpart.
* `UnitaryShimura.ConfluentArchimedeanFactor.holomorphicArchKernel_pos_of_det_pos`,
  `UnitaryShimura.ConfluentArchimedeanFactor.holomorphicArchKernel_neg_det_eq_zero`,
  `UnitaryShimura.ConfluentArchimedeanFactor.holomorphicArchKernel_zero_det_gt_eq_zero`,
  `UnitaryShimura.ConfluentArchimedeanFactor.holomorphicArchKernel_critical_zero`,
  `UnitaryShimura.ConfluentArchimedeanFactor.holomorphicArchKernel_blockDiag`,
  `UnitaryShimura.ConfluentArchimedeanFactor.holomorphicArchKernel_scale_covariant`,
  `UnitaryShimura.ConfluentArchimedeanFactor.hasDerivAt_holomorphicArchKernel_trace`,
  `UnitaryShimura.ConfluentArchimedeanFactor.tendsto_holomorphicArchKernel_atTop`: positivity,
  Koecher vanishing, boundary evaluation, modular covariance, derivatives, and rapid decay.

## References

* G. Shimura, *Euler Products and Eisenstein Series*, CBMS Regional Conference Series in
  Mathematics, Vol. 93, American Mathematical Society, 1997, Chapter 4, Sections 16–18.
-/

@[expose] public section

namespace UnitaryShimura.ConfluentArchimedeanFactor

/-! ### 1. Holomorphic Siegel Weight Regimes and Parabolic Weight Operations -/

/-- A holomorphic Siegel or Hermitian modular weight pair `(r, k)` consisting of a strictly
positive matrix rank `0 < r` and a scalar modular weight `k` satisfying `r ≤ k`. -/
structure HolomorphicSiegelWeight where
  /-- Matrix rank `r ≥ 1` of the symmetric or Hermitian tube domain. -/
  rank : ℕ
  /-- Scalar holomorphic modular weight `k ≥ r`. -/
  weight : ℕ
  /-- Strict positivity `0 < rank` of the tube-domain rank. -/
  pos_rank : 0 < rank
  /-- Holomorphic Siegel weight lower bound `rank ≤ weight`. -/
  above_siegel_bound : rank ≤ weight

/-- Two holomorphic Siegel weights are equal when their ranks and scalar weights coincide. -/
theorem HolomorphicSiegelWeight.ext {W₁ W₂ : HolomorphicSiegelWeight}
    (hr : W₁.rank = W₂.rank) (hw : W₁.weight = W₂.weight) : W₁ = W₂ := by
  cases W₁
  cases W₂
  congr

/-- Extensional characterization of equality in `HolomorphicSiegelWeight`. -/
theorem HolomorphicSiegelWeight.ext_iff {W₁ W₂ : HolomorphicSiegelWeight} :
    W₁ = W₂ ↔ W₁.rank = W₂.rank ∧ W₁.weight = W₂.weight := by
  constructor
  · intro h
    subst h
    exact ⟨rfl, rfl⟩
  · rintro ⟨hr, hw⟩
    exact HolomorphicSiegelWeight.ext hr hw

/-- Every holomorphic Siegel weight has strictly positive scalar weight `0 < W.weight`. -/
theorem HolomorphicSiegelWeight.weight_pos (W : HolomorphicSiegelWeight) : 0 < W.weight :=
  lt_of_lt_of_le W.pos_rank W.above_siegel_bound

/-- Every holomorphic Siegel weight satisfies `1 ≤ W.rank`. -/
theorem HolomorphicSiegelWeight.one_le_rank (W : HolomorphicSiegelWeight) : 1 ≤ W.rank :=
  Nat.succ_le_of_lt W.pos_rank

/-- Every holomorphic Siegel weight satisfies `1 ≤ W.weight`. -/
theorem HolomorphicSiegelWeight.one_le_weight (W : HolomorphicSiegelWeight) : 1 ≤ W.weight :=
  Nat.succ_le_of_lt W.weight_pos

/-- Non-vanishing of the matrix rank `W.rank ≠ 0`. -/
theorem HolomorphicSiegelWeight.rank_ne_zero (W : HolomorphicSiegelWeight) : W.rank ≠ 0 :=
  Nat.ne_of_gt W.pos_rank

/-- Non-vanishing of the scalar modular weight `W.weight ≠ 0`. -/
theorem HolomorphicSiegelWeight.weight_ne_zero (W : HolomorphicSiegelWeight) : W.weight ≠ 0 :=
  Nat.ne_of_gt W.weight_pos

/-- The non-negative excess `k - r` of the scalar weight above the critical Siegel bound. -/
def weightExcess (W : HolomorphicSiegelWeight) : ℕ :=
  W.weight - W.rank

@[scoped simp]
theorem weightExcess_def (W : HolomorphicSiegelWeight) :
    weightExcess W = W.weight - W.rank :=
  rfl

/-- Additive recovery `r + (k - r) = k` for a holomorphic Siegel weight. -/
theorem rank_add_weightExcess (W : HolomorphicSiegelWeight) :
    W.rank + weightExcess W = W.weight :=
  Nat.add_sub_of_le W.above_siegel_bound

/-- The weight excess vanishes if and only if the weight sits at the critical boundary `k = r`. -/
theorem weightExcess_eq_zero_iff (W : HolomorphicSiegelWeight) :
    weightExcess W = 0 ↔ W.weight = W.rank := by
  rw [weightExcess_def]
  have hle : W.rank ≤ W.weight := W.above_siegel_bound
  omega

/-- The weight excess is strictly positive if and only if `W.rank < W.weight`. -/
theorem weightExcess_pos_iff (W : HolomorphicSiegelWeight) :
    0 < weightExcess W ↔ W.rank < W.weight := by
  rw [weightExcess_def]
  omega

/-- Classical elliptic modular weight `(1, k)` on the upper half-plane for `1 ≤ k`. -/
def ellipticWeight (k : ℕ) (hk : 1 ≤ k) : HolomorphicSiegelWeight where
  rank := 1
  weight := k
  pos_rank := Nat.one_pos
  above_siegel_bound := hk

@[scoped simp]
theorem ellipticWeight_rank (k : ℕ) (hk : 1 ≤ k) :
    (ellipticWeight k hk).rank = 1 :=
  rfl

@[scoped simp]
theorem ellipticWeight_weight (k : ℕ) (hk : 1 ≤ k) :
    (ellipticWeight k hk).weight = k :=
  rfl

@[scoped simp]
theorem weightExcess_ellipticWeight (k : ℕ) (hk : 1 ≤ k) :
    weightExcess (ellipticWeight k hk) = k - 1 :=
  rfl

/-- Picard unitary / genus-2 Siegel modular weight `(2, k)` for `2 ≤ k`. -/
def picardUnitaryWeight (k : ℕ) (hk : 2 ≤ k) : HolomorphicSiegelWeight where
  rank := 2
  weight := k
  pos_rank := Nat.zero_lt_two
  above_siegel_bound := hk

@[scoped simp]
theorem picardUnitaryWeight_rank (k : ℕ) (hk : 2 ≤ k) :
    (picardUnitaryWeight k hk).rank = 2 :=
  rfl

@[scoped simp]
theorem picardUnitaryWeight_weight (k : ℕ) (hk : 2 ≤ k) :
    (picardUnitaryWeight k hk).weight = k :=
  rfl

@[scoped simp]
theorem weightExcess_picardUnitaryWeight (k : ℕ) (hk : 2 ≤ k) :
    weightExcess (picardUnitaryWeight k hk) = k - 2 :=
  rfl

/-- Critical Klingen boundary weight `(r, r)` at rank `r > 0`, where the archimedean confluent
hypergeometric factor admits a non-zero constant term at `det H = 0`. -/
def criticalBoundaryWeight (r : ℕ) (hr : 0 < r) : HolomorphicSiegelWeight where
  rank := r
  weight := r
  pos_rank := hr
  above_siegel_bound := le_rfl

@[scoped simp]
theorem criticalBoundaryWeight_rank (r : ℕ) (hr : 0 < r) :
    (criticalBoundaryWeight r hr).rank = r :=
  rfl

@[scoped simp]
theorem criticalBoundaryWeight_weight (r : ℕ) (hr : 0 < r) :
    (criticalBoundaryWeight r hr).weight = r :=
  rfl

@[scoped simp]
theorem weightExcess_criticalBoundaryWeight (r : ℕ) (hr : 0 < r) :
    weightExcess (criticalBoundaryWeight r hr) = 0 :=
  Nat.sub_self r

/-- Maass–Shimura weight-raising shift `(r, k) ↦ (r, k + m)` by `m : ℕ` units. -/
def raiseWeight (W : HolomorphicSiegelWeight) (m : ℕ) : HolomorphicSiegelWeight where
  rank := W.rank
  weight := W.weight + m
  pos_rank := W.pos_rank
  above_siegel_bound := le_trans W.above_siegel_bound (Nat.le_add_right W.weight m)

@[scoped simp]
theorem raiseWeight_rank (W : HolomorphicSiegelWeight) (m : ℕ) :
    (raiseWeight W m).rank = W.rank :=
  rfl

@[scoped simp]
theorem raiseWeight_weight (W : HolomorphicSiegelWeight) (m : ℕ) :
    (raiseWeight W m).weight = W.weight + m :=
  rfl

@[scoped simp]
theorem weightExcess_raiseWeight (W : HolomorphicSiegelWeight) (m : ℕ) :
    weightExcess (raiseWeight W m) = weightExcess W + m := by
  rw [weightExcess_def, weightExcess_def, raiseWeight_rank, raiseWeight_weight]
  have hle : W.rank ≤ W.weight := W.above_siegel_bound
  omega

/-- Klingen parabolic corank-1 boundary weight `(r - 1, k)` associated to a weight `(r, k)` of
rank `1 < r`. -/
def klingenSubWeight (W : HolomorphicSiegelWeight) (hr : 1 < W.rank) :
    HolomorphicSiegelWeight where
  rank := W.rank - 1
  weight := W.weight
  pos_rank := Nat.sub_pos_of_lt hr
  above_siegel_bound := le_trans (Nat.sub_le W.rank 1) W.above_siegel_bound

@[scoped simp]
theorem klingenSubWeight_rank (W : HolomorphicSiegelWeight) (hr : 1 < W.rank) :
    (klingenSubWeight W hr).rank = W.rank - 1 :=
  rfl

@[scoped simp]
theorem klingenSubWeight_weight (W : HolomorphicSiegelWeight) (hr : 1 < W.rank) :
    (klingenSubWeight W hr).weight = W.weight :=
  rfl

@[scoped simp]
theorem weightExcess_klingenSubWeight (W : HolomorphicSiegelWeight) (hr : 1 < W.rank) :
    weightExcess (klingenSubWeight W hr) = weightExcess W + 1 := by
  rw [weightExcess_def, weightExcess_def, klingenSubWeight_rank, klingenSubWeight_weight]
  have hle : W.rank ≤ W.weight := W.above_siegel_bound
  omega

/-- Every Klingen corank-1 subweight sits strictly above its Siegel bound, even when the ambient
weight `W` is critical (`k = r`). -/
theorem klingenSubWeight_rank_lt_weight (W : HolomorphicSiegelWeight) (hr : 1 < W.rank) :
    (klingenSubWeight W hr).rank < (klingenSubWeight W hr).weight := by
  rw [klingenSubWeight_rank, klingenSubWeight_weight]
  have hle : W.rank ≤ W.weight := W.above_siegel_bound
  omega

@[scoped simp]
theorem raiseWeight_zero (W : HolomorphicSiegelWeight) : raiseWeight W 0 = W := by
  apply HolomorphicSiegelWeight.ext
  · rfl
  · exact Nat.add_zero W.weight

/-- Associativity of iterated Maass–Shimura weight shifts. -/
theorem raiseWeight_add (W : HolomorphicSiegelWeight) (m n : ℕ) :
    raiseWeight (raiseWeight W m) n = raiseWeight W (m + n) := by
  apply HolomorphicSiegelWeight.ext
  · rfl
  · exact Nat.add_assoc W.weight m n

/-- Injectivity of `raiseWeight W` in the shift parameter `m`. -/
theorem raiseWeight_injective (W : HolomorphicSiegelWeight) :
    Function.Injective (raiseWeight W) := by
  intro m₁ m₂ h
  have hw : (raiseWeight W m₁).weight = (raiseWeight W m₂).weight := congrArg (·.weight) h
  rw [raiseWeight_weight, raiseWeight_weight] at hw
  exact Nat.add_left_cancel hw

/-- Canonical decomposition of every holomorphic Siegel weight as its critical boundary weight
shifted upward by `weightExcess W`. -/
theorem eq_raiseWeight_criticalBoundaryWeight (W : HolomorphicSiegelWeight) :
    W = raiseWeight (criticalBoundaryWeight W.rank W.pos_rank) (weightExcess W) := by
  apply HolomorphicSiegelWeight.ext
  · rfl
  · exact (rank_add_weightExcess W).symm

/-- Characterization of the critical boundary weight `(r, r)` inside `HolomorphicSiegelWeight`. -/
theorem eq_criticalBoundaryWeight_iff (W : HolomorphicSiegelWeight) :
    W = criticalBoundaryWeight W.rank W.pos_rank ↔ W.weight = W.rank := by
  rw [HolomorphicSiegelWeight.ext_iff, criticalBoundaryWeight_rank, criticalBoundaryWeight_weight]
  simp

/-- Commutation of Klingen rank reduction and Maass–Shimura weight raising. -/
theorem klingenSubWeight_raiseWeight (W : HolomorphicSiegelWeight) (m : ℕ) (hr : 1 < W.rank) :
    klingenSubWeight (raiseWeight W m) hr = raiseWeight (klingenSubWeight W hr) m := by
  apply HolomorphicSiegelWeight.ext
  · rfl
  · rfl

/-- Klingen corank-1 restriction sends the Picard unitary weight `(2, k)` to the elliptic modular
weight `(1, k)`. -/
theorem klingenSubWeight_picardUnitaryWeight (k : ℕ) (hk : 2 ≤ k) :
    klingenSubWeight (picardUnitaryWeight k hk) Nat.one_lt_two =
      ellipticWeight k (le_trans (Nat.le_succ 1) hk) := by
  apply HolomorphicSiegelWeight.ext
  · rfl
  · rfl

/-- Weight `1` elliptic modular weight coincides with the rank-`1` critical boundary weight. -/
theorem ellipticWeight_one_eq_critical :
    ellipticWeight 1 le_rfl = criticalBoundaryWeight 1 Nat.one_pos := by
  apply HolomorphicSiegelWeight.ext
  · rfl
  · rfl

/-- Weight `2` Picard unitary weight coincides with the rank-`2` critical boundary weight. -/
theorem picardUnitaryWeight_two_eq_critical :
    picardUnitaryWeight 2 le_rfl = criticalBoundaryWeight 2 Nat.zero_lt_two := by
  apply HolomorphicSiegelWeight.ext
  · rfl
  · rfl

/-! ### 2. Hermitian Gamma Factorial Products and Maass–Shimura Pochhammer Ratios -/

/-- Rationalized Hermitian Gamma denominator $\Gamma_r^{\mathrm{alg}}(k) =
\prod_{j = 0}^{r - 1} (k - 1 - j)! \in \mathbb{Q}$ governing holomorphic Eisenstein Fourier
coefficients in Shimura (1997), Section 16. -/
def hermitianGammaFactorial (r k : ℕ) : ℚ :=
  ∏ j ∈ Finset.range r, ((k - 1 - j).factorial : ℚ)

/-- Single-step Maass–Shimura weight-shift Pochhammer polynomial
$\prod_{j = 0}^{r - 1} (k - j) \in \mathbb{Z}$. -/
def maassWeightPochhammer (r k : ℕ) : ℤ :=
  ∏ j ∈ Finset.range r, ((k : ℤ) - (j : ℤ))

/-- Iterated $m$-step Maass–Shimura Pochhammer polynomial
$\prod_{i = 0}^{m - 1} \prod_{j = 0}^{r - 1} (k + i - j) \in \mathbb{Z}$ arising from $m$
successive applications of the weight-raising differential operator. -/
def iteratedMaassPochhammer (r k m : ℕ) : ℤ :=
  ∏ i ∈ Finset.range m, maassWeightPochhammer r (k + i)

@[scoped simp]
theorem hermitianGammaFactorial_zero_rank (k : ℕ) :
    hermitianGammaFactorial 0 k = 1 := by
  simp [hermitianGammaFactorial]

@[scoped simp]
theorem hermitianGammaFactorial_one_rank (k : ℕ) :
    hermitianGammaFactorial 1 k = ((k - 1).factorial : ℚ) := by
  simp [hermitianGammaFactorial]

/-- Explicit two-factor formula for `hermitianGammaFactorial` at Picard rank `r = 2`. -/
theorem hermitianGammaFactorial_two_rank (k : ℕ) :
    hermitianGammaFactorial 2 k = ((k - 1).factorial : ℚ) * ((k - 2).factorial : ℚ) := by
  rw [hermitianGammaFactorial, Finset.prod_range_succ, Finset.prod_range_one]
  have hsub : k - 1 - 1 = k - 2 := by omega
  rw [Nat.sub_zero, hsub]

/-- Rank-increment recurrence for `hermitianGammaFactorial`. -/
theorem hermitianGammaFactorial_succ_rank (r k : ℕ) :
    hermitianGammaFactorial (r + 1) k =
      hermitianGammaFactorial r k * ((k - 1 - r).factorial : ℚ) := by
  rw [hermitianGammaFactorial, Finset.prod_range_succ, ← hermitianGammaFactorial]

@[scoped simp]
theorem maassWeightPochhammer_zero_rank (k : ℕ) :
    maassWeightPochhammer 0 k = 1 := by
  simp [maassWeightPochhammer]

@[scoped simp]
theorem maassWeightPochhammer_one_rank (k : ℕ) :
    maassWeightPochhammer 1 k = (k : ℤ) := by
  simp [maassWeightPochhammer]

/-- Explicit quadratic polynomial formula for `maassWeightPochhammer` at rank `r = 2`. -/
theorem maassWeightPochhammer_two_rank (k : ℕ) :
    maassWeightPochhammer 2 k = (k : ℤ) * ((k : ℤ) - 1) := by
  rw [maassWeightPochhammer, Finset.prod_range_succ, Finset.prod_range_one]
  simp

/-- Rank-increment recurrence for `maassWeightPochhammer`. -/
theorem maassWeightPochhammer_succ_rank (r k : ℕ) :
    maassWeightPochhammer (r + 1) k =
      maassWeightPochhammer r k * ((k : ℤ) - (r : ℤ)) := by
  rw [maassWeightPochhammer, Finset.prod_range_succ, ← maassWeightPochhammer]

@[scoped simp]
theorem iteratedMaassPochhammer_zero (r k : ℕ) :
    iteratedMaassPochhammer r k 0 = 1 := by
  simp [iteratedMaassPochhammer]

@[scoped simp]
theorem iteratedMaassPochhammer_one (r k : ℕ) :
    iteratedMaassPochhammer r k 1 = maassWeightPochhammer r k := by
  simp [iteratedMaassPochhammer]

/-- Step recurrence for `iteratedMaassPochhammer`. -/
theorem iteratedMaassPochhammer_succ (r k m : ℕ) :
    iteratedMaassPochhammer r k (m + 1) =
      iteratedMaassPochhammer r k m * maassWeightPochhammer r (k + m) := by
  rw [iteratedMaassPochhammer, Finset.prod_range_succ, ← iteratedMaassPochhammer]

/-- Multiplicative cocycle law for `iteratedMaassPochhammer` under composition of shifts. -/
theorem iteratedMaassPochhammer_add (r k m n : ℕ) :
    iteratedMaassPochhammer r k (m + n) =
      iteratedMaassPochhammer r k m * iteratedMaassPochhammer r (k + m) n := by
  induction n with
  | zero =>
    rw [Nat.add_zero, iteratedMaassPochhammer_zero, mul_one]
  | succ n ih =>
    rw [← Nat.add_assoc, iteratedMaassPochhammer_succ, ih, iteratedMaassPochhammer_succ]
    rw [Nat.add_assoc, mul_assoc]

private lemma hermitianGammaFactorial_eq_natCast (r k : ℕ) :
    hermitianGammaFactorial r k =
      (((∏ j ∈ Finset.range r, (k - 1 - j).factorial) : ℕ) : ℚ) := by
  rw [hermitianGammaFactorial, Nat.cast_prod]

private lemma one_le_natGammaProd (r k : ℕ) :
    1 ≤ ∏ j ∈ Finset.range r, (k - 1 - j).factorial := by
  induction r with
  | zero =>
    simp
  | succ r ih =>
    rw [Finset.prod_range_succ]
    exact le_trans ih (Nat.le_mul_of_pos_right _ (Nat.factorial_pos _))

/-- Every rationalized Hermitian Gamma product is bounded below by `1`. -/
theorem one_le_hermitianGammaFactorial (r k : ℕ) : 1 ≤ hermitianGammaFactorial r k := by
  rw [hermitianGammaFactorial_eq_natCast]
  exact_mod_cast one_le_natGammaProd r k

/-- Unconditional positivity `0 < hermitianGammaFactorial r k` for all natural parameters. -/
theorem hermitianGammaFactorial_pos_all (r k : ℕ) : 0 < hermitianGammaFactorial r k :=
  lt_of_lt_of_le zero_lt_one (one_le_hermitianGammaFactorial r k)

/-- Strict positivity of the Hermitian Gamma factorial denominator for any holomorphic Siegel
weight `W`. -/
theorem hermitianGammaFactorial_pos (W : HolomorphicSiegelWeight) :
    0 < hermitianGammaFactorial W.rank W.weight :=
  hermitianGammaFactorial_pos_all W.rank W.weight

/-- Non-vanishing of `hermitianGammaFactorial W.rank W.weight` in `ℚ`. -/
theorem hermitianGammaFactorial_ne_zero (W : HolomorphicSiegelWeight) :
    hermitianGammaFactorial W.rank W.weight ≠ 0 :=
  ne_of_gt (hermitianGammaFactorial_pos W)

/-- Monotonicity of `hermitianGammaFactorial r k` with respect to the scalar weight `k`. -/
theorem hermitianGammaFactorial_mono_weight {r k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    hermitianGammaFactorial r k₁ ≤ hermitianGammaFactorial r k₂ := by
  rw [hermitianGammaFactorial_eq_natCast, hermitianGammaFactorial_eq_natCast]
  suffices h :
      (∏ j ∈ Finset.range r, (k₁ - 1 - j).factorial) ≤
        ∏ j ∈ Finset.range r, (k₂ - 1 - j).factorial by
    exact_mod_cast h
  induction r with
  | zero =>
    simp
  | succ r ih =>
    rw [Finset.prod_range_succ, Finset.prod_range_succ]
    have hsub : k₁ - 1 - r ≤ k₂ - 1 - r := by omega
    exact Nat.mul_le_mul ih (Nat.factorial_le hsub)

/-- Monotonicity of `hermitianGammaFactorial r k` with respect to the matrix rank `r`. -/
theorem hermitianGammaFactorial_mono_rank {r₁ r₂ k : ℕ} (hr : r₁ ≤ r₂) :
    hermitianGammaFactorial r₁ k ≤ hermitianGammaFactorial r₂ k := by
  rw [hermitianGammaFactorial_eq_natCast, hermitianGammaFactorial_eq_natCast]
  suffices h :
      (∏ j ∈ Finset.range r₁, (k - 1 - j).factorial) ≤
        ∏ j ∈ Finset.range r₂, (k - 1 - j).factorial by
    exact_mod_cast h
  induction hr with
  | refl =>
    exact le_rfl
  | step _ ih =>
    rw [Finset.prod_range_succ]
    exact le_trans ih (Nat.le_mul_of_pos_right _ (Nat.factorial_pos _))

/-- Specialization of `hermitianGammaFactorial` to elliptic modular weights `(1, k)`. -/
theorem hermitianGammaFactorial_ellipticWeight (k : ℕ) (hk : 1 ≤ k) :
    hermitianGammaFactorial (ellipticWeight k hk).rank (ellipticWeight k hk).weight =
      ((k - 1).factorial : ℚ) := by
  simp

/-- Specialization of `hermitianGammaFactorial` to Picard unitary weights `(2, k)`. -/
theorem hermitianGammaFactorial_picardUnitaryWeight (k : ℕ) (hk : 2 ≤ k) :
    hermitianGammaFactorial (picardUnitaryWeight k hk).rank (picardUnitaryWeight k hk).weight =
      ((k - 1).factorial : ℚ) * ((k - 2).factorial : ℚ) := by
  rw [picardUnitaryWeight_rank, picardUnitaryWeight_weight]
  exact hermitianGammaFactorial_two_rank k

/-- At the critical boundary weight `(r, r)`, `hermitianGammaFactorial` equals the Barnes
superfactorial product $\prod_{j = 0}^{r - 1} j!$. -/
theorem hermitianGammaFactorial_criticalBoundaryWeight (r : ℕ) (hr : 0 < r) :
    hermitianGammaFactorial (criticalBoundaryWeight r hr).rank
        (criticalBoundaryWeight r hr).weight =
      ∏ j ∈ Finset.range r, (j.factorial : ℚ) := by
  rw [criticalBoundaryWeight_rank, criticalBoundaryWeight_weight, hermitianGammaFactorial]
  exact Finset.prod_range_reflect (fun j => (j.factorial : ℚ)) r

/-- Klingen corank-1 Gamma factorization: restricting `(r, k)` to `(r - 1, k)` divides
`hermitianGammaFactorial` by `(k - r)!`. -/
theorem hermitianGammaFactorial_klingenSubWeight (W : HolomorphicSiegelWeight)
    (hr : 1 < W.rank) :
    hermitianGammaFactorial W.rank W.weight =
      hermitianGammaFactorial (klingenSubWeight W hr).rank (klingenSubWeight W hr).weight *
        ((W.weight - W.rank).factorial : ℚ) := by
  rw [klingenSubWeight_rank, klingenSubWeight_weight]
  have hr_eq : W.rank = (W.rank - 1) + 1 := by omega
  conv_lhs => rw [hr_eq]
  rw [hermitianGammaFactorial_succ_rank]
  have hsub : W.weight - 1 - (W.rank - 1) = W.weight - W.rank := by
    have hle : W.rank ≤ W.weight := W.above_siegel_bound
    omega
  rw [hsub]

/-- Strict positivity of `maassWeightPochhammer r k` whenever `r ≤ k`. -/
theorem maassWeightPochhammer_pos_of_le {r k : ℕ} (hrk : r ≤ k) :
    0 < maassWeightPochhammer r k := by
  rw [maassWeightPochhammer]
  refine Finset.prod_pos ?_
  intro j hj
  have hjr : j < r := Finset.mem_range.mp hj
  omega

/-- Strict positivity of `maassWeightPochhammer` on every `HolomorphicSiegelWeight`. -/
theorem maassWeightPochhammer_pos (W : HolomorphicSiegelWeight) :
    0 < maassWeightPochhammer W.rank W.weight :=
  maassWeightPochhammer_pos_of_le W.above_siegel_bound

/-- Non-vanishing of `maassWeightPochhammer` on every `HolomorphicSiegelWeight`. -/
theorem maassWeightPochhammer_ne_zero (W : HolomorphicSiegelWeight) :
    maassWeightPochhammer W.rank W.weight ≠ 0 :=
  ne_of_gt (maassWeightPochhammer_pos W)

/-- At the critical diagonal `k = r`, the Maass–Shimura Pochhammer polynomial evaluates to `r!`. -/
theorem maassWeightPochhammer_self (r : ℕ) :
    maassWeightPochhammer r r = (r.factorial : ℤ) := by
  induction r with
  | zero =>
    simp
  | succ r ih =>
    rw [maassWeightPochhammer, Finset.prod_range_succ']
    have hshift :
        (∏ i ∈ Finset.range r, (((r + 1 : ℕ) : ℤ) - ((i + 1 : ℕ) : ℤ))) =
          maassWeightPochhammer r r := by
      rw [maassWeightPochhammer]
      refine Finset.prod_congr rfl ?_
      intro i _
      push_cast
      ring
    rw [hshift, ih, Nat.factorial_succ]
    push_cast
    ring

/-- Subcritical vanishing sharpness: when `k < r`, the Maass–Shimura Pochhammer polynomial
$\prod_{j = 0}^{r - 1} (k - j)$ vanishes identically because the factor `j = k` lies in the
product range. -/
theorem subcritical_pochhammer_vanishes {r k : ℕ} (hkr : k < r) :
    maassWeightPochhammer r k = 0 := by
  rw [maassWeightPochhammer]
  refine Finset.prod_eq_zero (Finset.mem_range.mpr hkr) ?_
  exact sub_self (k : ℤ)

/-- Exact vanishing characterization: `maassWeightPochhammer r k = 0` holds if and only if the
weight is subcritical (`k < r`). -/
theorem maassWeightPochhammer_eq_zero_iff (r k : ℕ) :
    maassWeightPochhammer r k = 0 ↔ k < r := by
  constructor
  · intro hz
    by_contra hge
    have hrk : r ≤ k := Nat.le_of_not_lt hge
    exact (ne_of_gt (maassWeightPochhammer_pos_of_le hrk)) hz
  · exact subcritical_pochhammer_vanishes

private lemma factorial_succ_weight_factor {r k j : ℕ} (hrk : r ≤ k) (hjr : j < r) :
    ((k - j).factorial : ℚ) = ((k - 1 - j).factorial : ℚ) * ((k : ℚ) - (j : ℚ)) := by
  have h1 : k - j = (k - 1 - j) + 1 := by omega
  have hle : j ≤ k := by omega
  conv_lhs => rw [h1]
  rw [Nat.factorial_succ, ← h1]
  push_cast [Nat.cast_sub hle]
  ring

/-- Single-step polynomial weight-shift identity for `hermitianGammaFactorial` whenever `r ≤ k`. -/
theorem hermitianGammaFactorial_succ_weight_of_le {r k : ℕ} (hrk : r ≤ k) :
    hermitianGammaFactorial r (k + 1) =
      hermitianGammaFactorial r k * (maassWeightPochhammer r k : ℚ) := by
  rw [hermitianGammaFactorial, hermitianGammaFactorial, maassWeightPochhammer]
  push_cast
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl ?_
  intro j hj
  exact factorial_succ_weight_factor hrk (Finset.mem_range.mp hj)

/-- Exact Maass–Shimura polynomial weight-shift ratio for `hermitianGammaFactorial` on any
holomorphic Siegel weight `(r, k)` with `0 < r ≤ k`. -/
theorem hermitianGammaFactorial_succ_weight (W : HolomorphicSiegelWeight) :
    hermitianGammaFactorial W.rank (W.weight + 1) =
      hermitianGammaFactorial W.rank W.weight * (maassWeightPochhammer W.rank W.weight : ℚ) :=
  hermitianGammaFactorial_succ_weight_of_le W.above_siegel_bound

/-- Hypothesis-sharpness witness at `(r, k) = (2, 1)`: in the subcritical regime `k < r`, the
truncated factorial weight-shift formula fails because `maassWeightPochhammer 2 1 = 0` while
`hermitianGammaFactorial 2 2 = 1`. -/
theorem hermitianGammaFactorial_succ_weight_subcritical_ne :
    hermitianGammaFactorial 2 (1 + 1) ≠
      hermitianGammaFactorial 2 1 * (maassWeightPochhammer 2 1 : ℚ) := by
  have hlhs : hermitianGammaFactorial 2 (1 + 1) = 1 := by
    rw [hermitianGammaFactorial_two_rank]
    norm_num
  have hrhs : maassWeightPochhammer 2 1 = 0 :=
    subcritical_pochhammer_vanishes Nat.one_lt_two
  rw [hlhs, hrhs]
  norm_num

/-- Iterated $m$-step weight-shift identity for `hermitianGammaFactorial` under `k ↦ k + m`. -/
theorem hermitianGammaFactorial_add_weight (W : HolomorphicSiegelWeight) (m : ℕ) :
    hermitianGammaFactorial W.rank (W.weight + m) =
      hermitianGammaFactorial W.rank W.weight *
        (iteratedMaassPochhammer W.rank W.weight m : ℚ) := by
  induction m with
  | zero =>
    rw [Nat.add_zero, iteratedMaassPochhammer_zero]
    simp
  | succ m ih =>
    have hle : W.rank ≤ W.weight + m :=
      le_trans W.above_siegel_bound (Nat.le_add_right W.weight m)
    rw [← Nat.add_assoc, hermitianGammaFactorial_succ_weight_of_le hle, ih]
    rw [iteratedMaassPochhammer_succ]
    push_cast
    ring

/-- Rational Gamma ratio between a raised weight `raiseWeight W m` and `W` equals the integer
iterated Maass–Shimura Pochhammer polynomial. -/
theorem hermitianGammaFactorial_raiseWeight_div (W : HolomorphicSiegelWeight) (m : ℕ) :
    hermitianGammaFactorial (raiseWeight W m).rank (raiseWeight W m).weight /
        hermitianGammaFactorial W.rank W.weight =
      (iteratedMaassPochhammer W.rank W.weight m : ℚ) := by
  rw [raiseWeight_rank, raiseWeight_weight, hermitianGammaFactorial_add_weight]
  exact mul_div_cancel_left₀ _ (hermitianGammaFactorial_ne_zero W)

/-- Strict positivity of `iteratedMaassPochhammer` on every holomorphic Siegel weight and shift
length `m : ℕ`. -/
theorem iteratedMaassPochhammer_pos (W : HolomorphicSiegelWeight) (m : ℕ) :
    0 < iteratedMaassPochhammer W.rank W.weight m := by
  rw [iteratedMaassPochhammer]
  refine Finset.prod_pos ?_
  intro i _
  exact maassWeightPochhammer_pos (raiseWeight W i)

/-- Non-vanishing of `iteratedMaassPochhammer` on every holomorphic Siegel weight. -/
theorem iteratedMaassPochhammer_ne_zero (W : HolomorphicSiegelWeight) (m : ℕ) :
    iteratedMaassPochhammer W.rank W.weight m ≠ 0 :=
  ne_of_gt (iteratedMaassPochhammer_pos W m)

/-- Subcritical vanishing of the iterated Maass–Shimura Pochhammer polynomial for `0 < m` and
`k < r`. -/
theorem iteratedMaassPochhammer_subcritical_vanishes {r k m : ℕ} (hm : 0 < m) (hkr : k < r) :
    iteratedMaassPochhammer r k m = 0 := by
  rw [iteratedMaassPochhammer]
  refine Finset.prod_eq_zero (Finset.mem_range.mpr hm) ?_
  rw [Nat.add_zero]
  exact subcritical_pochhammer_vanishes hkr

/-! ### 3. Holomorphic Archimedean Fourier Kernel, Koecher Vanishing, and Boundary Terms -/

/-- Polynomial Fourier-determinant prefactor of the holomorphic archimedean kernel prior to
multiplying by the trace exponential $\exp(-2\pi t)$. -/
noncomputable def holomorphicArchCoeff (W : HolomorphicSiegelWeight) (y d : ℝ) : ℝ :=
  if 0 < d then
    y ^ W.weight * d ^ (W.weight - W.rank)
  else if d = 0 ∧ W.weight = W.rank then
    y ^ W.rank
  else
    0

/-- Holomorphic archimedean confluent hypergeometric Fourier kernel $\mathcal{K}_{r, k}(y, d, t)$
for period determinant `y`, Fourier index determinant `d`, and trace pairing `t` (Shimura 1997,
Sections 16–18). -/
noncomputable def holomorphicArchKernel (W : HolomorphicSiegelWeight) (y d t : ℝ) : ℝ :=
  if 0 < d then
    y ^ W.weight * d ^ (W.weight - W.rank) * Real.exp (-2 * Real.pi * t)
  else if d = 0 ∧ W.weight = W.rank then
    y ^ W.rank * Real.exp (-2 * Real.pi * t)
  else
    0

/-- Separation of variables factoring `holomorphicArchKernel` into its `(y, d)`-polynomial
prefactor and the universal trace exponential $\exp(-2\pi t)$. -/
theorem holomorphicArchKernel_eq_coeff_mul_exp (W : HolomorphicSiegelWeight) (y d t : ℝ) :
    holomorphicArchKernel W y d t =
      holomorphicArchCoeff W y d * Real.exp (-2 * Real.pi * t) := by
  unfold holomorphicArchKernel holomorphicArchCoeff
  split_ifs
  · rfl
  · rfl
  · rw [zero_mul]

@[scoped simp]
theorem holomorphicArchKernel_zero_trace (W : HolomorphicSiegelWeight) (y d : ℝ) :
    holomorphicArchKernel W y d 0 = holomorphicArchCoeff W y d := by
  rw [holomorphicArchKernel_eq_coeff_mul_exp, mul_zero, Real.exp_zero, mul_one]

/-- Explicit evaluation of `holomorphicArchCoeff` on positive-definite Fourier indices `0 < d`. -/
theorem holomorphicArchCoeff_of_det_pos (W : HolomorphicSiegelWeight) (y : ℝ) {d : ℝ}
    (hd : 0 < d) :
    holomorphicArchCoeff W y d = y ^ W.weight * d ^ (W.weight - W.rank) := by
  unfold holomorphicArchCoeff
  split_ifs
  rfl

/-- Explicit evaluation of `holomorphicArchKernel` on positive-definite Fourier indices `0 < d`. -/
theorem holomorphicArchKernel_of_det_pos (W : HolomorphicSiegelWeight) (y : ℝ) {d : ℝ}
    (hd : 0 < d) (t : ℝ) :
    holomorphicArchKernel W y d t =
      y ^ W.weight * d ^ (W.weight - W.rank) * Real.exp (-2 * Real.pi * t) := by
  rw [holomorphicArchKernel_eq_coeff_mul_exp, holomorphicArchCoeff_of_det_pos W y hd]

/-- Unified semi-definite formula: for every `0 ≤ d`, `holomorphicArchCoeff W y d` equals the
monomial `y ^ W.weight * d ^ (W.weight - W.rank)` (using `0 ^ 0 = 1` at the critical weight
`k = r` and `0 ^ (k - r) = 0` for `k > r`). -/
theorem holomorphicArchCoeff_of_det_nonneg (W : HolomorphicSiegelWeight) (y : ℝ) {d : ℝ}
    (hd : 0 ≤ d) :
    holomorphicArchCoeff W y d = y ^ W.weight * d ^ (W.weight - W.rank) := by
  rcases lt_or_eq_of_le hd with hpos | rfl
  · exact holomorphicArchCoeff_of_det_pos W y hpos
  · unfold holomorphicArchCoeff
    split_ifs with h₁ h₂
    · exfalso
      exact lt_irrefl 0 h₁
    · rw [h₂.2, Nat.sub_self, pow_zero, mul_one]
    · by_cases hcrit : W.weight = W.rank
      · exact absurd ⟨rfl, hcrit⟩ h₂
      · have hsub : W.weight - W.rank ≠ 0 := by
          have hle : W.rank ≤ W.weight := W.above_siegel_bound
          omega
        rw [zero_pow hsub, mul_zero]

/-- Unified semi-definite formula for `holomorphicArchKernel` across the entire closed positive
cone `0 ≤ d`, seamlessly uniting the interior `0 < d` and the critical/non-critical boundary
`d = 0`. -/
theorem holomorphicArchKernel_of_det_nonneg (W : HolomorphicSiegelWeight) (y : ℝ) {d : ℝ}
    (hd : 0 ≤ d) (t : ℝ) :
    holomorphicArchKernel W y d t =
      y ^ W.weight * d ^ (W.weight - W.rank) * Real.exp (-2 * Real.pi * t) := by
  rw [holomorphicArchKernel_eq_coeff_mul_exp, holomorphicArchCoeff_of_det_nonneg W y hd]

/-- Vanishing of `holomorphicArchCoeff` on indefinite Fourier indices `d < 0`. -/
theorem holomorphicArchCoeff_neg_det_eq_zero (W : HolomorphicSiegelWeight) (y : ℝ) {d : ℝ}
    (hd : d < 0) :
    holomorphicArchCoeff W y d = 0 := by
  unfold holomorphicArchCoeff
  split_ifs with h₁ h₂
  · exfalso
    exact not_lt_of_gt hd h₁
  · exfalso
    exact (ne_of_lt hd) h₂.1
  · rfl

/-- Koecher vanishing on indefinite Fourier indices: whenever `d < 0`, the holomorphic archimedean
Fourier kernel vanishes identically. -/
theorem holomorphicArchKernel_neg_det_eq_zero (W : HolomorphicSiegelWeight) {y d t : ℝ}
    (hd : d < 0) :
    holomorphicArchKernel W y d t = 0 := by
  rw [holomorphicArchKernel_eq_coeff_mul_exp, holomorphicArchCoeff_neg_det_eq_zero W y hd]
  exact zero_mul _

/-- Vanishing of `holomorphicArchCoeff` on singular Fourier indices `d = 0` strictly above the
critical weight (`W.rank < W.weight`). -/
theorem holomorphicArchCoeff_zero_det_gt_eq_zero (W : HolomorphicSiegelWeight) (y : ℝ)
    (hgt : W.rank < W.weight) :
    holomorphicArchCoeff W y 0 = 0 := by
  rw [holomorphicArchCoeff_of_det_nonneg W y le_rfl]
  have hsub : W.weight - W.rank ≠ 0 := Nat.sub_ne_zero_of_lt hgt
  rw [zero_pow hsub, mul_zero]

/-- Boundary cusp vanishing above the critical weight: when `d = 0` and `W.rank < W.weight`, only
positive-definite Fourier terms survive because `holomorphicArchKernel W y 0 t = 0`. -/
theorem holomorphicArchKernel_zero_det_gt_eq_zero (W : HolomorphicSiegelWeight) {y t : ℝ}
    (hgt : W.rank < W.weight) :
    holomorphicArchKernel W y 0 t = 0 := by
  rw [holomorphicArchKernel_eq_coeff_mul_exp, holomorphicArchCoeff_zero_det_gt_eq_zero W y hgt]
  exact zero_mul _

/-- At the critical boundary weight `(r, r)`, the kernel is independent of `d` across the entire
closed semi-definite cone `0 ≤ d`. -/
theorem holomorphicArchKernel_critical_of_det_nonneg (r : ℕ) (hr : 0 < r) (y : ℝ) {d : ℝ}
    (hd : 0 ≤ d) (t : ℝ) :
    holomorphicArchKernel (criticalBoundaryWeight r hr) y d t =
      y ^ r * Real.exp (-2 * Real.pi * t) := by
  rw [holomorphicArchKernel_of_det_nonneg (criticalBoundaryWeight r hr) y hd t]
  rw [criticalBoundaryWeight_rank, criticalBoundaryWeight_weight, Nat.sub_self, pow_zero, mul_one]

/-- Boundary evaluation of `holomorphicArchKernel` at `d = 0` for the critical weight `(r, r)`. -/
theorem holomorphicArchKernel_zero_det_critical (r : ℕ) (hr : 0 < r) (y t : ℝ) :
    holomorphicArchKernel (criticalBoundaryWeight r hr) y 0 t =
      y ^ r * Real.exp (-2 * Real.pi * t) :=
  holomorphicArchKernel_critical_of_det_nonneg r hr y le_rfl t

/-- Constant-term evaluation at `(d, t) = (0, 0)` for the critical Klingen boundary weight
`(r, r)`. -/
@[scoped simp]
theorem holomorphicArchKernel_critical_zero (r : ℕ) (hr : 0 < r) (y : ℝ) :
    holomorphicArchKernel (criticalBoundaryWeight r hr) y 0 0 = y ^ r := by
  rw [holomorphicArchKernel_zero_det_critical, mul_zero, Real.exp_zero, mul_one]

/-- Exact characterization of non-vanishing boundary terms at `d = 0` for `y ≠ 0`: the degenerate
Fourier kernel `holomorphicArchKernel W y 0 t` is non-zero if and only if `W` is critical
(`W.weight = W.rank`). -/
theorem holomorphicArchKernel_zero_det_ne_zero_iff (W : HolomorphicSiegelWeight) {y : ℝ}
    (hy : y ≠ 0) (t : ℝ) :
    holomorphicArchKernel W y 0 t ≠ 0 ↔ W.weight = W.rank := by
  constructor
  · intro hne
    by_contra hne_w
    have hgt : W.rank < W.weight :=
      lt_of_le_of_ne W.above_siegel_bound (Ne.symm hne_w)
    exact hne (holomorphicArchKernel_zero_det_gt_eq_zero W hgt)
  · intro hcrit
    rw [holomorphicArchKernel_of_det_nonneg W y le_rfl t, hcrit, Nat.sub_self, pow_zero, mul_one]
    exact mul_ne_zero (pow_ne_zero W.rank hy) (Real.exp_ne_zero _)

/-- Strict positivity of `holomorphicArchCoeff` on `0 < y` and `0 < d`. -/
theorem holomorphicArchCoeff_pos_of_det_pos (W : HolomorphicSiegelWeight) {y d : ℝ}
    (hy : 0 < y) (hd : 0 < d) :
    0 < holomorphicArchCoeff W y d := by
  rw [holomorphicArchCoeff_of_det_pos W y hd]
  exact mul_pos (pow_pos hy W.weight) (pow_pos hd (W.weight - W.rank))

/-- Strict positivity of the holomorphic archimedean Fourier kernel on positive-definite period
and Fourier parameters `0 < y` and `0 < d`. -/
theorem holomorphicArchKernel_pos_of_det_pos (W : HolomorphicSiegelWeight) {y d t : ℝ}
    (hy : 0 < y) (hd : 0 < d) :
    0 < holomorphicArchKernel W y d t := by
  rw [holomorphicArchKernel_eq_coeff_mul_exp]
  exact mul_pos (holomorphicArchCoeff_pos_of_det_pos W hy hd) (Real.exp_pos _)

/-- Global non-negativity of `holomorphicArchCoeff` for `0 ≤ y` and arbitrary `d : ℝ`. -/
theorem holomorphicArchCoeff_nonneg (W : HolomorphicSiegelWeight) {y : ℝ} (hy : 0 ≤ y)
    (d : ℝ) :
    0 ≤ holomorphicArchCoeff W y d := by
  rcases lt_or_ge d 0 with hneg | hnonneg
  · rw [holomorphicArchCoeff_neg_det_eq_zero W y hneg]
  · rw [holomorphicArchCoeff_of_det_nonneg W y hnonneg]
    exact mul_nonneg (pow_nonneg hy W.weight) (pow_nonneg hnonneg (W.weight - W.rank))

/-- Global non-negativity of `holomorphicArchKernel` for `0 ≤ y` and arbitrary `d, t : ℝ`. -/
theorem holomorphicArchKernel_nonneg (W : HolomorphicSiegelWeight) {y : ℝ} (hy : 0 ≤ y)
    (d t : ℝ) :
    0 ≤ holomorphicArchKernel W y d t := by
  rw [holomorphicArchKernel_eq_coeff_mul_exp]
  exact mul_nonneg (holomorphicArchCoeff_nonneg W hy d) (le_of_lt (Real.exp_pos _))

/-- Exact positive-support characterization of `holomorphicArchKernel` for `0 < y`: the kernel is
strictly positive if and only if `0 < d` or `(d = 0 ∧ W.weight = W.rank)`. -/
theorem holomorphicArchKernel_pos_iff (W : HolomorphicSiegelWeight) {y : ℝ} (hy : 0 < y)
    (d t : ℝ) :
    0 < holomorphicArchKernel W y d t ↔ 0 < d ∨ (d = 0 ∧ W.weight = W.rank) := by
  constructor
  · intro hpos
    rcases lt_trichotomy d 0 with hneg | rfl | hdpos
    · exfalso
      rw [holomorphicArchKernel_neg_det_eq_zero W hneg] at hpos
      exact lt_irrefl 0 hpos
    · right
      refine ⟨rfl, ?_⟩
      exact (holomorphicArchKernel_zero_det_ne_zero_iff W (ne_of_gt hy) t).mp (ne_of_gt hpos)
    · exact Or.inl hdpos
  · rintro (hdpos | ⟨rfl, hcrit⟩)
    · exact holomorphicArchKernel_pos_of_det_pos W hy hdpos
    · rw [holomorphicArchKernel_of_det_nonneg W y le_rfl t, hcrit, Nat.sub_self, pow_zero, mul_one]
      exact mul_pos (pow_pos hy W.rank) (Real.exp_pos _)

/-! ### 4. Block-Diagonal Multiplicativity, Doubling Pullback, and Modular Scaling Covariance -/

/-- Additive-to-multiplicative semigroup law in the trace variable `t`. -/
theorem holomorphicArchKernel_trace_add (W : HolomorphicSiegelWeight) (y d t₁ t₂ : ℝ) :
    holomorphicArchKernel W y d (t₁ + t₂) =
      holomorphicArchKernel W y d t₁ * Real.exp (-2 * Real.pi * t₂) := by
  rw [holomorphicArchKernel_eq_coeff_mul_exp, holomorphicArchKernel_eq_coeff_mul_exp]
  have hexp : -2 * Real.pi * (t₁ + t₂) = -2 * Real.pi * t₁ + -2 * Real.pi * t₂ := by
    ring
  rw [hexp, Real.exp_add]
  ring

/-- Multiplicativity of `holomorphicArchKernel` across semi-definite parameter products
`(y₁ * y₂, d₁ * d₂, t₁ + t₂)` for `0 ≤ d₁` and `0 ≤ d₂`. -/
theorem holomorphicArchKernel_mul_nonneg (W : HolomorphicSiegelWeight) (y₁ y₂ : ℝ) {d₁ d₂ : ℝ}
    (hd₁ : 0 ≤ d₁) (hd₂ : 0 ≤ d₂) (t₁ t₂ : ℝ) :
    holomorphicArchKernel W (y₁ * y₂) (d₁ * d₂) (t₁ + t₂) =
      holomorphicArchKernel W y₁ d₁ t₁ * holomorphicArchKernel W y₂ d₂ t₂ := by
  rw [holomorphicArchKernel_of_det_nonneg W (y₁ * y₂) (mul_nonneg hd₁ hd₂) (t₁ + t₂)]
  rw [holomorphicArchKernel_of_det_nonneg W y₁ hd₁ t₁]
  rw [holomorphicArchKernel_of_det_nonneg W y₂ hd₂ t₂]
  have hexp : -2 * Real.pi * (t₁ + t₂) = -2 * Real.pi * t₁ + -2 * Real.pi * t₂ := by
    ring
  rw [mul_pow, mul_pow, hexp, Real.exp_add]
  ring

/-- Block-diagonal multiplicativity of `holomorphicArchKernel` on positive-definite Fourier
blocks `0 < d₁` and `0 < d₂`. -/
theorem holomorphicArchKernel_blockDiag (W : HolomorphicSiegelWeight) (y₁ y₂ : ℝ) {d₁ d₂ : ℝ}
    (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) (t₁ t₂ : ℝ) :
    holomorphicArchKernel W (y₁ * y₂) (d₁ * d₂) (t₁ + t₂) =
      holomorphicArchKernel W y₁ d₁ t₁ * holomorphicArchKernel W y₂ d₂ t₂ :=
  holomorphicArchKernel_mul_nonneg W y₁ y₂ (le_of_lt hd₁) (le_of_lt hd₂) t₁ t₂

/-- Garrett–Shimura Hermitian doubling restriction identity: restricting an ambient holomorphic
weight `W₁₂` of rank `r₁ + r₂` and scalar weight `k` to diagonal blocks of weights `W₁ = (r₁, k)`
and `W₂ = (r₂, k)` introduces the exact cross-determinant factor `d₁ ^ r₂ * d₂ ^ r₁`. -/
theorem holomorphicArchKernel_doubling_split
    (W₁ W₂ W₁₂ : HolomorphicSiegelWeight)
    (hrank : W₁₂.rank = W₁.rank + W₂.rank)
    (hw₁ : W₁.weight = W₁₂.weight) (hw₂ : W₂.weight = W₁₂.weight)
    (y₁ y₂ : ℝ) {d₁ d₂ : ℝ} (hd₁ : 0 ≤ d₁) (hd₂ : 0 ≤ d₂) (t₁ t₂ : ℝ) :
    d₁ ^ W₂.rank * d₂ ^ W₁.rank *
        holomorphicArchKernel W₁₂ (y₁ * y₂) (d₁ * d₂) (t₁ + t₂) =
      holomorphicArchKernel W₁ y₁ d₁ t₁ * holomorphicArchKernel W₂ y₂ d₂ t₂ := by
  rw [holomorphicArchKernel_of_det_nonneg W₁₂ (y₁ * y₂) (mul_nonneg hd₁ hd₂) (t₁ + t₂)]
  rw [holomorphicArchKernel_of_det_nonneg W₁ y₁ hd₁ t₁]
  rw [holomorphicArchKernel_of_det_nonneg W₂ y₂ hd₂ t₂]
  have he₁ : W₂.rank + (W₁₂.weight - W₁₂.rank) = W₁₂.weight - W₁.rank := by
    have hle : W₁₂.rank ≤ W₁₂.weight := W₁₂.above_siegel_bound
    omega
  have he₂ : W₁.rank + (W₁₂.weight - W₁₂.rank) = W₁₂.weight - W₂.rank := by
    have hle : W₁₂.rank ≤ W₁₂.weight := W₁₂.above_siegel_bound
    omega
  have hexp : -2 * Real.pi * (t₁ + t₂) = -2 * Real.pi * t₁ + -2 * Real.pi * t₂ := by ring
  rw [hw₁, hw₂, mul_pow, mul_pow, hexp, Real.exp_add]
  have hd_prod :
      d₁ ^ W₂.rank * d₂ ^ W₁.rank *
          (d₁ ^ (W₁₂.weight - W₁₂.rank) * d₂ ^ (W₁₂.weight - W₁₂.rank)) =
        d₁ ^ (W₁₂.weight - W₁.rank) * d₂ ^ (W₁₂.weight - W₂.rank) := by
    have hmul :
        d₁ ^ W₂.rank * d₂ ^ W₁.rank *
            (d₁ ^ (W₁₂.weight - W₁₂.rank) * d₂ ^ (W₁₂.weight - W₁₂.rank)) =
          (d₁ ^ W₂.rank * d₁ ^ (W₁₂.weight - W₁₂.rank)) *
            (d₂ ^ W₁.rank * d₂ ^ (W₁₂.weight - W₁₂.rank)) := by ring
    rw [hmul, ← pow_add, ← pow_add, he₁, he₂]
  calc
    d₁ ^ W₂.rank * d₂ ^ W₁.rank *
        ((y₁ ^ W₁₂.weight * y₂ ^ W₁₂.weight) *
          (d₁ ^ (W₁₂.weight - W₁₂.rank) * d₂ ^ (W₁₂.weight - W₁₂.rank)) *
          (Real.exp (-2 * Real.pi * t₁) * Real.exp (-2 * Real.pi * t₂)))
      = (y₁ ^ W₁₂.weight * y₂ ^ W₁₂.weight) *
          (d₁ ^ W₂.rank * d₂ ^ W₁.rank *
            (d₁ ^ (W₁₂.weight - W₁₂.rank) * d₂ ^ (W₁₂.weight - W₁₂.rank))) *
          (Real.exp (-2 * Real.pi * t₁) * Real.exp (-2 * Real.pi * t₂)) := by ring
    _ = (y₁ ^ W₁₂.weight * y₂ ^ W₁₂.weight) *
          (d₁ ^ (W₁₂.weight - W₁.rank) * d₂ ^ (W₁₂.weight - W₂.rank)) *
          (Real.exp (-2 * Real.pi * t₁) * Real.exp (-2 * Real.pi * t₂)) := by rw [hd_prod]
    _ = y₁ ^ W₁₂.weight * d₁ ^ (W₁₂.weight - W₁.rank) * Real.exp (-2 * Real.pi * t₁) *
          (y₂ ^ W₁₂.weight * d₂ ^ (W₁₂.weight - W₂.rank) *
            Real.exp (-2 * Real.pi * t₂)) := by ring

/-- Siegel modular weight covariance on `holomorphicArchCoeff`: contragredient scaling
`(y, d) ↦ (c * y, c⁻¹ * d)` for `0 < c` scales the Fourier prefactor by `c ^ W.rank` for every
`y, d : ℝ`. -/
theorem holomorphicArchCoeff_scale_covariant (W : HolomorphicSiegelWeight) {c : ℝ} (hc : 0 < c)
    (y d : ℝ) :
    holomorphicArchCoeff W (c * y) (c⁻¹ * d) = c ^ W.rank * holomorphicArchCoeff W y d := by
  have hcinv : 0 < c⁻¹ := inv_pos.mpr hc
  have hcne : c ≠ 0 := ne_of_gt hc
  rcases lt_or_ge d 0 with hneg | hnonneg
  · have hneg' : c⁻¹ * d < 0 := mul_neg_of_pos_of_neg hcinv hneg
    rw [holomorphicArchCoeff_neg_det_eq_zero W (c * y) hneg']
    rw [holomorphicArchCoeff_neg_det_eq_zero W y hneg, mul_zero]
  · have hnonneg' : 0 ≤ c⁻¹ * d := mul_nonneg (le_of_lt hcinv) hnonneg
    rw [holomorphicArchCoeff_of_det_nonneg W (c * y) hnonneg']
    rw [holomorphicArchCoeff_of_det_nonneg W y hnonneg]
    have hc_pow : c ^ W.weight = c ^ W.rank * c ^ (W.weight - W.rank) := by
      rw [← pow_add, Nat.add_sub_of_le W.above_siegel_bound]
    rw [mul_pow, mul_pow]
    have hc_cancel : c ^ W.weight * (c⁻¹) ^ (W.weight - W.rank) = c ^ W.rank := by
      rw [hc_pow, mul_assoc, ← mul_pow, mul_inv_cancel₀ hcne, one_pow, mul_one]
    calc
      c ^ W.weight * y ^ W.weight * ((c⁻¹) ^ (W.weight - W.rank) * d ^ (W.weight - W.rank))
        = (c ^ W.weight * (c⁻¹) ^ (W.weight - W.rank)) *
            (y ^ W.weight * d ^ (W.weight - W.rank)) := by ring
      _ = c ^ W.rank * (y ^ W.weight * d ^ (W.weight - W.rank)) := by rw [hc_cancel]

/-- Classic Siegel modular weight covariance: under contragredient determinant scaling
`(y, d) ↦ (c * y, c⁻¹ * d)` with `0 < c` (leaving `tr(H Y) = t` invariant), the archimedean
kernel transforms by `c ^ W.rank` across all `y, d, t : ℝ`. -/
theorem holomorphicArchKernel_scale_covariant (W : HolomorphicSiegelWeight) {c : ℝ} (hc : 0 < c)
    (y d t : ℝ) :
    holomorphicArchKernel W (c * y) (c⁻¹ * d) t =
      c ^ W.rank * holomorphicArchKernel W y d t := by
  rw [holomorphicArchKernel_eq_coeff_mul_exp, holomorphicArchKernel_eq_coeff_mul_exp]
  rw [holomorphicArchCoeff_scale_covariant W hc y d, mul_assoc]

/-- Effect of Maass–Shimura weight raising `raiseWeight W m` on `holomorphicArchKernel` for
semi-definite Fourier indices `0 ≤ d`. -/
theorem holomorphicArchKernel_raiseWeight (W : HolomorphicSiegelWeight) (m : ℕ) (y : ℝ) {d : ℝ}
    (hd : 0 ≤ d) (t : ℝ) :
    holomorphicArchKernel (raiseWeight W m) y d t =
      (y * d) ^ m * holomorphicArchKernel W y d t := by
  rw [holomorphicArchKernel_of_det_nonneg (raiseWeight W m) y hd t]
  rw [holomorphicArchKernel_of_det_nonneg W y hd t]
  rw [raiseWeight_rank, raiseWeight_weight]
  have hsub : W.weight + m - W.rank = (W.weight - W.rank) + m := by
    have hle : W.rank ≤ W.weight := W.above_siegel_bound
    omega
  rw [hsub, pow_add, pow_add, mul_pow]
  ring

/-- Unconditional Klingen rank-lowering identity for `holomorphicArchKernel`: for every weight `W`
with `1 < W.rank` and arbitrary real arguments `y, d, t : ℝ`, passing to `klingenSubWeight W hr`
multiplies the archimedean kernel by `d` (killing the `d = 0` boundary term even when `W` is
critical). -/
theorem holomorphicArchKernel_klingenSubWeight (W : HolomorphicSiegelWeight) (hr : 1 < W.rank)
    (y d t : ℝ) :
    holomorphicArchKernel (klingenSubWeight W hr) y d t =
      d * holomorphicArchKernel W y d t := by
  rcases lt_trichotomy d 0 with hneg | rfl | hdpos
  · rw [holomorphicArchKernel_neg_det_eq_zero (klingenSubWeight W hr) hneg]
    rw [holomorphicArchKernel_neg_det_eq_zero W hneg, mul_zero]
  · rw [holomorphicArchKernel_zero_det_gt_eq_zero (klingenSubWeight W hr)
      (klingenSubWeight_rank_lt_weight W hr)]
    rw [zero_mul]
  · rw [holomorphicArchKernel_of_det_pos (klingenSubWeight W hr) y hdpos t]
    rw [holomorphicArchKernel_of_det_pos W y hdpos t]
    rw [klingenSubWeight_rank, klingenSubWeight_weight]
    have hsub : W.weight - (W.rank - 1) = (W.weight - W.rank) + 1 := by
      have hle : W.rank ≤ W.weight := W.above_siegel_bound
      omega
    rw [hsub, pow_succ]
    ring

/-! ### 5. Smooth Trace Derivatives, Rapid Exponential Decay, and Normalized Factors -/

private lemma hasDerivAt_exp_neg_two_pi (t : ℝ) :
    HasDerivAt (fun s : ℝ => Real.exp (-2 * Real.pi * s))
      (-2 * Real.pi * Real.exp (-2 * Real.pi * t)) t := by
  have h_id : HasDerivAt (fun s : ℝ => s) 1 t := hasDerivAt_id' t
  have hlin : HasDerivAt (fun s : ℝ => -2 * Real.pi * s) (-2 * Real.pi * 1) t :=
    h_id.const_mul (-2 * Real.pi)
  have hexp := hlin.exp
  have hderiv :
      Real.exp (-2 * Real.pi * t) * (-2 * Real.pi * 1) =
        -2 * Real.pi * Real.exp (-2 * Real.pi * t) := by
    ring
  rw [hderiv] at hexp
  exact hexp

/-- Continuity of `holomorphicArchKernel W y d` as a function of the trace pairing `t : ℝ`. -/
theorem continuous_holomorphicArchKernel_trace (W : HolomorphicSiegelWeight) (y d : ℝ) :
    Continuous (fun t => holomorphicArchKernel W y d t) := by
  have h_eq :
      (fun t => holomorphicArchKernel W y d t) =
        fun t => holomorphicArchCoeff W y d * Real.exp (-2 * Real.pi * t) := by
    funext t
    exact holomorphicArchKernel_eq_coeff_mul_exp W y d t
  rw [h_eq]
  exact continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))

/-- Exact Fréchet/scalar derivative of `holomorphicArchKernel` with respect to the trace variable
`t`: $\frac{d}{dt} \mathcal{K}_{r, k}(y, d, t) = -2\pi\,\mathcal{K}_{r, k}(y, d, t)$. -/
theorem hasDerivAt_holomorphicArchKernel_trace (W : HolomorphicSiegelWeight) (y d t : ℝ) :
    HasDerivAt (fun s => holomorphicArchKernel W y d s)
      (-2 * Real.pi * holomorphicArchKernel W y d t) t := by
  have h_eq :
      (fun s => holomorphicArchKernel W y d s) =
        fun s => holomorphicArchCoeff W y d * Real.exp (-2 * Real.pi * s) := by
    funext s
    exact holomorphicArchKernel_eq_coeff_mul_exp W y d s
  rw [h_eq]
  have hd_raw := (hasDerivAt_exp_neg_two_pi t).const_mul (holomorphicArchCoeff W y d)
  have hval :
      holomorphicArchCoeff W y d * (-2 * Real.pi * Real.exp (-2 * Real.pi * t)) =
        -2 * Real.pi * holomorphicArchKernel W y d t := by
    rw [holomorphicArchKernel_eq_coeff_mul_exp]
    ring
  rw [hval] at hd_raw
  exact hd_raw

/-- Global differentiability of `t ↦ holomorphicArchKernel W y d t` on `ℝ`. -/
theorem differentiable_holomorphicArchKernel_trace (W : HolomorphicSiegelWeight) (y d : ℝ) :
    Differentiable ℝ (fun t => holomorphicArchKernel W y d t) :=
  fun t => (hasDerivAt_holomorphicArchKernel_trace W y d t).differentiableAt

/-- Pointwise formula for `deriv` of `holomorphicArchKernel` with respect to `t`. -/
theorem deriv_holomorphicArchKernel_trace (W : HolomorphicSiegelWeight) (y d t : ℝ) :
    deriv (fun s => holomorphicArchKernel W y d s) t =
      -2 * Real.pi * holomorphicArchKernel W y d t :=
  (hasDerivAt_holomorphicArchKernel_trace W y d t).deriv

/-- Smoothness (`C^n` for any `n : WithTop ℕ∞`, including `C^∞`) of `holomorphicArchKernel` in the
trace variable `t`. -/
theorem contDiff_holomorphicArchKernel_trace (W : HolomorphicSiegelWeight) (y d : ℝ)
    {n : WithTop ℕ∞} :
    ContDiff ℝ n (fun t => holomorphicArchKernel W y d t) := by
  have h_eq :
      (fun t => holomorphicArchKernel W y d t) =
        fun t => holomorphicArchCoeff W y d * Real.exp (-2 * Real.pi * t) := by
    funext t
    exact holomorphicArchKernel_eq_coeff_mul_exp W y d t
  rw [h_eq]
  exact contDiff_const.mul ((contDiff_const.mul contDiff_id).exp)

/-- Iterated `n`-th trace derivative eigenfunction formula
$\frac{d^n}{dt^n} \mathcal{K}_{r, k}(y, d, t) = (-2\pi)^n \mathcal{K}_{r, k}(y, d, t)$. -/
theorem iteratedDeriv_holomorphicArchKernel_trace (W : HolomorphicSiegelWeight) (y d : ℝ)
    (n : ℕ) (t : ℝ) :
    iteratedDeriv n (fun s => holomorphicArchKernel W y d s) t =
      (-2 * Real.pi) ^ n * holomorphicArchKernel W y d t := by
  induction n generalizing t with
  | zero =>
    rw [iteratedDeriv_zero, pow_zero, one_mul]
  | succ n ih =>
    rw [iteratedDeriv_succ]
    have hfun :
        iteratedDeriv n (fun s => holomorphicArchKernel W y d s) =
          fun s => (-2 * Real.pi) ^ n * holomorphicArchKernel W y d s := by
      funext s
      exact ih s
    rw [hfun]
    have hd :=
      ((hasDerivAt_holomorphicArchKernel_trace W y d t).const_mul ((-2 * Real.pi) ^ n)).deriv
    rw [hd, pow_succ]
    ring

/-- Strict decrease of `t ↦ holomorphicArchKernel W y d t` for positive-definite `0 < y` and
`0 < d`. -/
theorem strictAnti_holomorphicArchKernel_trace (W : HolomorphicSiegelWeight) {y d : ℝ}
    (hy : 0 < y) (hd : 0 < d) :
    StrictAnti (fun t => holomorphicArchKernel W y d t) := by
  intro t₁ t₂ ht
  dsimp only
  rw [holomorphicArchKernel_eq_coeff_mul_exp, holomorphicArchKernel_eq_coeff_mul_exp]
  have hc : 0 < holomorphicArchCoeff W y d := holomorphicArchCoeff_pos_of_det_pos W hy hd
  have hneg : -2 * Real.pi < 0 := by
    have hpi : 0 < Real.pi := Real.pi_pos
    linarith
  have harg : -2 * Real.pi * t₂ < -2 * Real.pi * t₁ := mul_lt_mul_of_neg_left ht hneg
  exact mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr harg) hc

/-- Antitonicity of `t ↦ holomorphicArchKernel W y d t` whenever `0 ≤ y` across all `d : ℝ`. -/
theorem antitone_holomorphicArchKernel_trace (W : HolomorphicSiegelWeight) {y : ℝ}
    (hy : 0 ≤ y) (d : ℝ) :
    Antitone (fun t => holomorphicArchKernel W y d t) := by
  intro t₁ t₂ ht
  dsimp only
  rw [holomorphicArchKernel_eq_coeff_mul_exp, holomorphicArchKernel_eq_coeff_mul_exp]
  have hc : 0 ≤ holomorphicArchCoeff W y d := holomorphicArchCoeff_nonneg W hy d
  have hneg : -2 * Real.pi ≤ 0 := by
    have hpi : 0 < Real.pi := Real.pi_pos
    linarith
  have harg : -2 * Real.pi * t₂ ≤ -2 * Real.pi * t₁ := mul_le_mul_of_nonpos_left ht hneg
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr harg) hc

private lemma tendsto_two_pi_mul_atTop :
    Filter.Tendsto (fun t : ℝ => 2 * Real.pi * t) Filter.atTop Filter.atTop := by
  have htwo_pi : 0 < 2 * Real.pi := mul_pos zero_lt_two Real.pi_pos
  exact Filter.tendsto_id.const_mul_atTop htwo_pi

private lemma tendsto_exp_neg_two_pi_atTop :
    Filter.Tendsto (fun t : ℝ => Real.exp (-2 * Real.pi * t)) Filter.atTop (nhds 0) := by
  have hcomp := Real.tendsto_exp_neg_atTop_nhds_zero.comp tendsto_two_pi_mul_atTop
  refine hcomp.congr ?_
  intro t
  simp only [Function.comp_apply]
  congr 1
  ring

/-- Exponential decay of the holomorphic archimedean Fourier kernel as the trace pairing
`t → +∞`: $\lim_{t \to +\infty} \mathcal{K}_{r, k}(y, d, t) = 0$. -/
theorem tendsto_holomorphicArchKernel_atTop (W : HolomorphicSiegelWeight) (y d : ℝ) :
    Filter.Tendsto (fun t => holomorphicArchKernel W y d t) Filter.atTop (nhds 0) := by
  have hmul := tendsto_exp_neg_two_pi_atTop.const_mul (holomorphicArchCoeff W y d)
  rw [mul_zero] at hmul
  refine hmul.congr ?_
  intro t
  exact (holomorphicArchKernel_eq_coeff_mul_exp W y d t).symm

/-- Schwartz-type rapid decay at infinity: for every polynomial degree `n : ℕ`,
$\lim_{t \to +\infty} t^n \mathcal{K}_{r, k}(y, d, t) = 0$. -/
theorem tendsto_pow_mul_holomorphicArchKernel_atTop (W : HolomorphicSiegelWeight) (y d : ℝ)
    (n : ℕ) :
    Filter.Tendsto (fun t => t ^ n * holomorphicArchKernel W y d t) Filter.atTop (nhds 0) := by
  have htwo_pi : 0 < 2 * Real.pi := mul_pos zero_lt_two Real.pi_pos
  have hpow_ne : (2 * Real.pi) ^ n ≠ 0 := ne_of_gt (pow_pos htwo_pi n)
  have hbase := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero n).comp tendsto_two_pi_mul_atTop
  have hscaled := hbase.const_mul (holomorphicArchCoeff W y d * ((2 * Real.pi) ^ n)⁻¹)
  rw [mul_zero] at hscaled
  refine hscaled.congr ?_
  intro t
  simp only [Function.comp_apply]
  rw [holomorphicArchKernel_eq_coeff_mul_exp, mul_pow (2 * Real.pi) t n]
  have hexp : -(2 * Real.pi * t) = -2 * Real.pi * t := by ring
  rw [hexp]
  calc
    holomorphicArchCoeff W y d * ((2 * Real.pi) ^ n)⁻¹ *
        (((2 * Real.pi) ^ n * t ^ n) * Real.exp (-2 * Real.pi * t))
      = ((2 * Real.pi) ^ n * ((2 * Real.pi) ^ n)⁻¹) *
          (t ^ n * (holomorphicArchCoeff W y d * Real.exp (-2 * Real.pi * t))) := by ring
    _ = 1 * (t ^ n * (holomorphicArchCoeff W y d * Real.exp (-2 * Real.pi * t))) := by
          rw [mul_inv_cancel₀ hpow_ne]
    _ = t ^ n * (holomorphicArchCoeff W y d * Real.exp (-2 * Real.pi * t)) := one_mul _

/-- Gamma-normalized holomorphic archimedean Fourier factor
$\Gamma_r^{\mathrm{alg}}(k)^{-1} \mathcal{K}_{r, k}(y, d, t)$, combining the rationalized
Hermitian Gamma denominator with the archimedean Fourier kernel. -/
noncomputable def normalizedArchimedeanFactor (W : HolomorphicSiegelWeight) (y d t : ℝ) : ℝ :=
  (hermitianGammaFactorial W.rank W.weight : ℝ)⁻¹ * holomorphicArchKernel W y d t

@[scoped simp]
theorem normalizedArchimedeanFactor_def (W : HolomorphicSiegelWeight) (y d t : ℝ) :
    normalizedArchimedeanFactor W y d t =
      (hermitianGammaFactorial W.rank W.weight : ℝ)⁻¹ * holomorphicArchKernel W y d t :=
  rfl

/-- Strict positivity of `normalizedArchimedeanFactor` on `0 < y` and `0 < d`. -/
theorem normalizedArchimedeanFactor_pos_of_det_pos (W : HolomorphicSiegelWeight) {y d t : ℝ}
    (hy : 0 < y) (hd : 0 < d) :
    0 < normalizedArchimedeanFactor W y d t := by
  rw [normalizedArchimedeanFactor_def]
  have hgamma : (0 : ℝ) < (hermitianGammaFactorial W.rank W.weight : ℝ) := by
    exact_mod_cast hermitianGammaFactorial_pos W
  exact mul_pos (inv_pos.mpr hgamma) (holomorphicArchKernel_pos_of_det_pos W hy hd)

/-- Koecher vanishing of `normalizedArchimedeanFactor` on indefinite Fourier indices `d < 0`. -/
theorem normalizedArchimedeanFactor_neg_det_eq_zero (W : HolomorphicSiegelWeight) {y d t : ℝ}
    (hd : d < 0) :
    normalizedArchimedeanFactor W y d t = 0 := by
  rw [normalizedArchimedeanFactor_def, holomorphicArchKernel_neg_det_eq_zero W hd, mul_zero]

/-- Vanishing of `normalizedArchimedeanFactor` at `d = 0` strictly above the critical weight. -/
theorem normalizedArchimedeanFactor_zero_det_gt_eq_zero (W : HolomorphicSiegelWeight) {y t : ℝ}
    (hgt : W.rank < W.weight) :
    normalizedArchimedeanFactor W y 0 t = 0 := by
  rw [normalizedArchimedeanFactor_def, holomorphicArchKernel_zero_det_gt_eq_zero W hgt, mul_zero]

/-- Fundamental Maass–Shimura bridge between the Gamma Pochhammer polynomial and the normalized
archimedean Fourier factor under $m$-fold weight raising `raiseWeight W m` on `0 ≤ d`. -/
theorem normalizedArchimedeanFactor_raiseWeight (W : HolomorphicSiegelWeight) (m : ℕ) (y : ℝ)
    {d : ℝ} (hd : 0 ≤ d) (t : ℝ) :
    (iteratedMaassPochhammer W.rank W.weight m : ℝ) *
        normalizedArchimedeanFactor (raiseWeight W m) y d t =
      (y * d) ^ m * normalizedArchimedeanFactor W y d t := by
  rw [normalizedArchimedeanFactor_def, normalizedArchimedeanFactor_def]
  rw [raiseWeight_rank, raiseWeight_weight, hermitianGammaFactorial_add_weight W m]
  rw [holomorphicArchKernel_raiseWeight W m y hd t]
  have hp_ne : (iteratedMaassPochhammer W.rank W.weight m : ℝ) ≠ 0 := by
    exact_mod_cast iteratedMaassPochhammer_ne_zero W m
  push_cast
  rw [mul_inv]
  set g : ℝ := (hermitianGammaFactorial W.rank W.weight : ℝ)⁻¹
  set p : ℝ := (iteratedMaassPochhammer W.rank W.weight m : ℝ)
  calc
    p * ((g * p⁻¹) * ((y * d) ^ m * holomorphicArchKernel W y d t))
      = (p * p⁻¹) * ((y * d) ^ m * (g * holomorphicArchKernel W y d t)) := by ring
    _ = 1 * ((y * d) ^ m * (g * holomorphicArchKernel W y d t)) := by rw [mul_inv_cancel₀ hp_ne]
    _ = (y * d) ^ m * (g * holomorphicArchKernel W y d t) := one_mul _

/-- Unconditional Klingen parabolic relation for `normalizedArchimedeanFactor`: restricting `W` to
`klingenSubWeight W hr` multiplies the Gamma-normalized archimedean factor by `(k - r)! * d` for
all real `y, d, t : ℝ`. -/
theorem normalizedArchimedeanFactor_klingenSubWeight (W : HolomorphicSiegelWeight)
    (hr : 1 < W.rank) (y d t : ℝ) :
    normalizedArchimedeanFactor (klingenSubWeight W hr) y d t =
      ((W.weight - W.rank).factorial : ℝ) * d * normalizedArchimedeanFactor W y d t := by
  rw [normalizedArchimedeanFactor_def, normalizedArchimedeanFactor_def]
  rw [holomorphicArchKernel_klingenSubWeight W hr y d t]
  have hgamma := hermitianGammaFactorial_klingenSubWeight W hr
  have hfac_ne : ((W.weight - W.rank).factorial : ℝ) ≠ 0 := by
    exact_mod_cast Nat.factorial_ne_zero (W.weight - W.rank)
  have hcast :
      (hermitianGammaFactorial W.rank W.weight : ℝ) =
        (hermitianGammaFactorial (klingenSubWeight W hr).rank
          (klingenSubWeight W hr).weight : ℝ) * ((W.weight - W.rank).factorial : ℝ) := by
    exact_mod_cast hgamma
  rw [hcast, mul_inv]
  set g : ℝ :=
    (hermitianGammaFactorial (klingenSubWeight W hr).rank (klingenSubWeight W hr).weight : ℝ)⁻¹
  set f : ℝ := ((W.weight - W.rank).factorial : ℝ)
  calc
    g * (d * holomorphicArchKernel W y d t)
      = 1 * (g * (d * holomorphicArchKernel W y d t)) := (one_mul _).symm
    _ = (f * f⁻¹) * (g * (d * holomorphicArchKernel W y d t)) := by rw [mul_inv_cancel₀ hfac_ne]
    _ = f * d * ((g * f⁻¹) * holomorphicArchKernel W y d t) := by ring

/-- Exact trace derivative of `normalizedArchimedeanFactor`. -/
theorem hasDerivAt_normalizedArchimedeanFactor_trace (W : HolomorphicSiegelWeight) (y d t : ℝ) :
    HasDerivAt (fun s => normalizedArchimedeanFactor W y d s)
      (-2 * Real.pi * normalizedArchimedeanFactor W y d t) t := by
  have hd :=
    (hasDerivAt_holomorphicArchKernel_trace W y d t).const_mul
      ((hermitianGammaFactorial W.rank W.weight : ℝ)⁻¹)
  have hval :
      (hermitianGammaFactorial W.rank W.weight : ℝ)⁻¹ *
          (-2 * Real.pi * holomorphicArchKernel W y d t) =
        -2 * Real.pi * normalizedArchimedeanFactor W y d t := by
    rw [normalizedArchimedeanFactor_def]
    ring
  rw [hval] at hd
  exact hd

/-- Exponential decay of `normalizedArchimedeanFactor` as `t → +∞`. -/
theorem tendsto_normalizedArchimedeanFactor_atTop (W : HolomorphicSiegelWeight) (y d : ℝ) :
    Filter.Tendsto (fun t => normalizedArchimedeanFactor W y d t) Filter.atTop (nhds 0) := by
  have hmul :=
    (tendsto_holomorphicArchKernel_atTop W y d).const_mul
      ((hermitianGammaFactorial W.rank W.weight : ℝ)⁻¹)
  rw [mul_zero] at hmul
  exact hmul

end UnitaryShimura.ConfluentArchimedeanFactor
