module

public import Mathlib.Algebra.BigOperators.Finsupp.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.NumberTheory.LegendreSymbol.AddCharacter

/-!
# Rank-Deficit Vanishing and Representation-Density Matching for Local Siegel Theta Sections

Let $E / F$ be a local field extension (or field equipped with a ring involution $x \mapsto x^*$)
and let $(V, H_V)$ be an $m$-dimensional Hermitian space with $m \ge 1$. For Siegel degree
$r \ge 2$, the Schrödinger model of the local Weil representation acts on Schwartz test functions
$\Phi$ on $r$-frames $X \in \mathrm{Mat}_{m \times r}(E)$ via the Hermitian moment map
$T(X) = X^\dagger H_V X \in \mathrm{Herm}_r(E)$. Evaluating the Weil action along the open Bruhat
cell $w_r n(Y)$ at the Kudla–Rallis critical point $s_0(m, r) = (m - r) / 2$ yields the standard
Siegel–Weil section $F_\Phi$ spanning the Howe coinvariant subspace $R_r(V)$.

Following Kudla–Rallis (1988, Section 4) and Kudla–Sweet (1997, Theorem 4.4), this module
develops the algebraic, rank-theoretic, and local harmonic-analytic theory of $F_\Phi$, its
Siegel Whittaker Fourier coefficients $\mathrm{Wh}_\beta(F_\Phi)$, and the local representation
density $\alpha(\Phi, H_V, \beta)$:

1. **Kudla–Rallis critical parameters and complementary duality**:
   Local parameter tuples (`RdtThetaParam`), critical exponents $s_0(m, r) = (m - r) / 2$, and
   complementary dimension $m' = 2 r - m$ satisfying $s_0(m, r) + s_0(2 r - m, r) = 0$.
2. **Hermitian moment map, unitary invariance, Levi congruence, and orthogonal direct sums**:
   The moment matrix $T(X) = X^\dagger H_V X$, Hermiticity, $U(H_V)$-invariance, right
   $\mathrm{GL}_r(E)$ congruence equivariance, and orthogonal direct sum additivity.
3. **Matrix rank filtration and strict rank-deficit non-representability**:
   Over any field $E$ with involution, $\mathrm{rank}(X^\dagger H_V X) \le \min(m, r)$, forcing
   non-representability whenever $\mathrm{rank}(\beta) > m$ and $\det(\beta) = 0$ when $m < r$.
4. **Local representation density over arbitrary fields**:
   Fiber sums $\alpha(\Phi, H_V, \beta)$ of finitely supported Schwartz packets, linearity, fiber
   mass partition, $U(H_V)$-invariance, $\mathrm{GL}_r(E)$-covariance, and rank-deficit vanishing.
5. **Finite-quotient character orthogonality and matrix trace Fourier kernel**:
   Normalized character averages, trace pairing nondegeneracy under a primitive additive character
   $\psi$, and exact Kronecker delta evaluation of $\mathcal{K}_\psi(A - B)$.
6. **Bruhat-cell Siegel–Weil sections and the Kudla–Sweet Whittaker theorem**:
   Fourier–density matching $\mathrm{Wh}_\beta(F_\Phi) = \gamma \cdot \alpha(\Phi, H_V, \beta)$,
   Fourier inversion, rank-deficit vanishing for $\mathrm{rank}(\beta) > m$, rank-truncated
   Fourier expansion, and sharp rank-$k$ nonvanishing for all $0 \le k \le \min(m, r)$.
7. **Paired Siegel–Hermitian configurations and concrete ground realizations**:
   Paired configurations (`RdtSiegelPair`) with ground realizations over finite fields of orders
   $3, 5, 7$, over $\mathbb{Q}$, and for non-real Hermitian forms over $\mathbb{C}$.
-/

@[expose] public section

namespace PadicGroups.RankDeficitTheta

noncomputable section

open scoped BigOperators Matrix

/-- Scoped primality fact for modulus `5` enabling field synthesis on `ZMod 5`. -/
scoped instance instRdtPrimeFive : Fact (Nat.Prime 5) := ⟨by decide⟩

/-- Scoped primality fact for modulus `7` enabling field synthesis on `ZMod 7`. -/
scoped instance instRdtPrimeSeven : Fact (Nat.Prime 7) := ⟨by decide⟩

/-- Scoped trivial ring involution on `ZMod q` modeling split/symmetric residue forms. -/
scoped instance instRdtZModStar (q : ℕ) : StarRing (ZMod q) := starRingOfComm

/-! ### Subsection 1: Kudla–Rallis Critical Point and Complementary Duality -/

/-- Parameter tuple for a local Siegel–Weil theta lift: Hermitian dimension `hermDim`, Siegel
degree `siegelDeg`, local residue cardinality `resCard`, and Weil index `weilIdx`. -/
structure RdtThetaParam where
  /-- Dimension `m` of the Hermitian space `V`. -/
  hermDim : ℕ
  /-- Siegel degree `r` of the ambient Hermitian tube group `U(r, r)`. -/
  siegelDeg : ℕ
  /-- Local residue field cardinality `q`. -/
  resCard : ℕ
  /-- Nonzero complex local Weil index `γ_v`. -/
  weilIdx : ℂ

/-- Componentwise extensionality for `RdtThetaParam`. -/
@[scoped ext]
theorem rdtThetaParam_ext {P Q : RdtThetaParam} (hm : P.hermDim = Q.hermDim)
    (hr : P.siegelDeg = Q.siegelDeg) (hq : P.resCard = Q.resCard) (hγ : P.weilIdx = Q.weilIdx) :
    P = Q := by
  cases P
  cases Q
  congr

/-- Admissibility predicate: `1 ≤ m`, `2 ≤ r`, strict `2 ≤ q`, and `γ_v ≠ 0`. -/
def IsAdmissibleRdtParam (P : RdtThetaParam) : Prop :=
  1 ≤ P.hermDim ∧ 2 ≤ P.siegelDeg ∧ 2 ≤ P.resCard ∧ P.weilIdx ≠ 0

/-- Kudla–Sweet rank-deficit regime predicate: admissible local parameters with `m < r`. -/
def IsRankDeficitParam (P : RdtThetaParam) : Prop :=
  IsAdmissibleRdtParam P ∧ P.hermDim < P.siegelDeg

/-- Kudla–Rallis stable/boundary regime predicate: admissible local parameters with `r ≤ m`. -/
def IsStableRdtParam (P : RdtThetaParam) : Prop :=
  IsAdmissibleRdtParam P ∧ P.siegelDeg ≤ P.hermDim

/-- Real Kudla–Rallis critical Siegel Eisenstein exponent `s₀(m, r) = (m - r) / 2`. -/
def rdtCritReal (m r : ℕ) : ℝ := ((m : ℝ) - (r : ℝ)) / 2

/-- Complex Kudla–Rallis critical Siegel Eisenstein exponent `s₀(m, r) = (m - r) / 2`. -/
def rdtCritPoint (m r : ℕ) : ℂ := ((m : ℂ) - (r : ℂ)) / 2

/-- Complex critical exponent attached to a parameter tuple `P`. -/
def rdtParamCrit (P : RdtThetaParam) : ℂ := rdtCritPoint P.hermDim P.siegelDeg

/-- Maximum matrix rank `min(m, r)` representable by an `m`-dimensional space in degree `r`. -/
def rdtRankBound (P : RdtThetaParam) : ℕ := min P.hermDim P.siegelDeg

/-- Kudla–Sweet complementary Hermitian dimension `m' = 2r - m` for `m ≤ 2r`. -/
def rdtDualDim (m r : ℕ) : ℕ := 2 * r - m

/-- Complementary parameter tuple `(2r - m, r, q, conj γ_v)` under local theta dichotomy. -/
def rdtDualParam (P : RdtThetaParam) : RdtThetaParam :=
  ⟨rdtDualDim P.hermDim P.siegelDeg, P.siegelDeg, P.resCard, star P.weilIdx⟩

/-- Cardinality `q^(r^2)` of the `r × r` residue matrix space over a `q`-element quotient. -/
def rdtUnipOrder (P : RdtThetaParam) : ℕ := P.resCard ^ (P.siegelDeg * P.siegelDeg)

/-- At the self-dual dimension `m = r`, the Kudla–Rallis critical exponent vanishes. -/
@[scoped simp]
theorem rdtCritPoint_self (r : ℕ) : rdtCritPoint r r = 0 := by simp [rdtCritPoint]

/-- Compatibility between the real and complex Kudla–Rallis critical exponents. -/
theorem rdtCritPoint_ofReal (m r : ℕ) : rdtCritPoint m r = (rdtCritReal m r : ℂ) := by
  simp [rdtCritPoint, rdtCritReal]

/-- In the rank-deficit range `m < r`, the real critical exponent `s₀(m, r)` is negative. -/
theorem rdtCritReal_lt_zero {m r : ℕ} (h : m < r) : rdtCritReal m r < 0 := by
  unfold rdtCritReal
  have hcast : (m : ℝ) < (r : ℝ) := Nat.cast_lt.mpr h
  linarith

/-- In the stable/boundary range `r ≤ m`, the real critical exponent `s₀(m, r)` is nonnegative. -/
theorem rdtCritReal_nonneg {m r : ℕ} (h : r ≤ m) : 0 ≤ rdtCritReal m r := by
  unfold rdtCritReal
  have hcast : (r : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr h
  linarith

/-- Complementary Kudla–Sweet critical-point symmetry `s₀(m, r) + s₀(2r - m, r) = 0` (`m ≤ 2r`). -/
theorem rdtCritPoint_dual_add {m r : ℕ} (hm : m ≤ 2 * r) :
    rdtCritPoint m r + rdtCritPoint (rdtDualDim m r) r = 0 := by
  unfold rdtCritPoint rdtDualDim
  rw [Nat.cast_sub hm, Nat.cast_mul, Nat.cast_ofNat]
  ring

/-- Involution law `2r - (2r - m) = m` for the complementary Kudla–Sweet dimension. -/
theorem rdtDualDim_involutive {m r : ℕ} (hm : m ≤ 2 * r) : rdtDualDim (rdtDualDim m r) r = m := by
  unfold rdtDualDim
  omega

/-- Admissibility is preserved under complementary duality whenever `m + 1 ≤ 2r`. -/
theorem isAdmissible_dual {P : RdtThetaParam} (hP : IsAdmissibleRdtParam P)
    (hm : P.hermDim + 1 ≤ 2 * P.siegelDeg) : IsAdmissibleRdtParam (rdtDualParam P) := by
  rcases hP with ⟨_, hr, hq, hγ⟩
  refine ⟨?_, hr, hq, star_ne_zero.mpr hγ⟩
  change 1 ≤ 2 * P.siegelDeg - P.hermDim
  omega

/-- Kudla–Sweet regime duality: rank-deficit `P` (`1 ≤ m < r`) maps to stable `rdtDualParam P`. -/
theorem isStable_dual_of_deficit {P : RdtThetaParam} (hP : IsRankDeficitParam P) :
    IsStableRdtParam (rdtDualParam P) := by
  rcases hP with ⟨hval, hlt⟩
  have hm : P.hermDim + 1 ≤ 2 * P.siegelDeg := by omega
  refine ⟨isAdmissible_dual hval hm, ?_⟩
  change P.siegelDeg ≤ 2 * P.siegelDeg - P.hermDim
  omega

/-- In the rank-deficit regime `m < r`, the rank threshold `min(m, r)` equals `m`. -/
theorem rdtRankBound_eq_hermDim {P : RdtThetaParam} (hP : IsRankDeficitParam P) :
    rdtRankBound P = P.hermDim := Nat.min_eq_left (Nat.le_of_lt hP.2)

/-- In the stable regime `r ≤ m`, the rank threshold `min(m, r)` equals `r`. -/
theorem rdtRankBound_eq_siegelDeg {P : RdtThetaParam} (hP : IsStableRdtParam P) :
    rdtRankBound P = P.siegelDeg := Nat.min_eq_right hP.2

/-- Strict nontriviality `1 < q^(r^2)` of the unipotent matrix cardinality for admissible `P`. -/
theorem rdtUnipOrder_gt_one {P : RdtThetaParam} (hP : IsAdmissibleRdtParam P) :
    1 < rdtUnipOrder P := by
  rcases hP with ⟨_, hr, hq, _⟩
  have hr0 : 0 < P.siegelDeg := by omega
  exact Nat.one_lt_pow (Nat.mul_pos hr0 hr0).ne' hq

/-- Ground producer 1 for `RdtThetaParam`: minimal rank-deficit parameters `(m=1, r=2, q=3)`. -/
def rdtParamDeficitOne : RdtThetaParam := ⟨1, 2, 3, 1⟩

/-- Ground producer 2 for `RdtThetaParam`: rank-deficit parameters `(m=2, r=3, q=5, γ=i)`. -/
def rdtParamDeficitTwo : RdtThetaParam := ⟨2, 3, 5, Complex.I⟩

/-- Ground producer 3 for `RdtThetaParam`: stable parameters `(m=4, r=2, q=7, γ=-1)`. -/
def rdtParamStableFour : RdtThetaParam := ⟨4, 2, 7, -1⟩

/-- Standalone producer theorem verifying `IsAdmissibleRdtParam` on `rdtParamDeficitOne`. -/
theorem isAdmissible_paramOne : IsAdmissibleRdtParam rdtParamDeficitOne :=
  ⟨by decide, by decide, by decide, one_ne_zero⟩

/-- Standalone producer theorem verifying `IsRankDeficitParam` on `rdtParamDeficitOne`. -/
theorem isDeficit_paramOne : IsRankDeficitParam rdtParamDeficitOne :=
  ⟨isAdmissible_paramOne, by decide⟩

/-- Closed ground verification of rank-deficit regime, critical point `-1/2`, and order `81`. -/
theorem isRankDeficit_paramOne :
    IsRankDeficitParam rdtParamDeficitOne ∧ rdtParamCrit rdtParamDeficitOne = -(1 / 2 : ℂ) ∧
      rdtUnipOrder rdtParamDeficitOne = 81 := by
  refine ⟨isDeficit_paramOne, ?_, by decide⟩
  simp [rdtParamCrit, rdtCritPoint, rdtParamDeficitOne]
  ring

/-- Closed ground verification for `rdtParamDeficitTwo` and its complementary dual. -/
theorem isRankDeficit_paramTwo :
    IsRankDeficitParam rdtParamDeficitTwo ∧ rdtRankBound rdtParamDeficitTwo = 2 ∧
      (rdtDualParam rdtParamDeficitTwo).hermDim = 4 ∧
      (rdtDualParam rdtParamDeficitTwo).weilIdx = -Complex.I := by
  have hval : IsAdmissibleRdtParam rdtParamDeficitTwo :=
    ⟨by decide, by decide, by decide, Complex.I_ne_zero⟩
  refine ⟨⟨hval, by decide⟩, by decide, by decide, ?_⟩
  simp [rdtDualParam, rdtParamDeficitTwo]

/-- Closed ground verification of stable regime and invariants for `rdtParamStableFour`. -/
theorem isStable_paramFour :
    IsStableRdtParam rdtParamStableFour ∧ rdtParamCrit rdtParamStableFour = 1 ∧
      rdtRankBound rdtParamStableFour = 2 ∧ rdtUnipOrder rdtParamStableFour = 2401 := by
  have hval : IsAdmissibleRdtParam rdtParamStableFour :=
    ⟨by decide, by decide, by decide, neg_ne_zero.mpr one_ne_zero⟩
  refine ⟨⟨hval, by decide⟩, ?_, by decide, by decide⟩
  simp [rdtParamCrit, rdtCritPoint, rdtParamStableFour]
  ring

/-! ### Subsection 2: Hermitian Moment Map, Equivariance, and Orthogonal Direct Sums -/

/-- Hermitian moment map `T(X) = X† H X` sending an `m × r` frame `X` to its `r × r` Gram matrix. -/
def rdtMoment {E : Type*} [CommRing E] [StarRing E] {m r : ℕ}
    (H : Matrix (Fin m) (Fin m) E) (X : Matrix (Fin m) (Fin r) E) : Matrix (Fin r) (Fin r) E :=
  X.conjTranspose * H * X

/-- Local representability predicate: `β` is represented by `(V, H)` if `X† H X = β`. -/
def IsRdtRepresented {E : Type*} [CommRing E] [StarRing E] {m r : ℕ}
    (H : Matrix (Fin m) (Fin m) E) (β : Matrix (Fin r) (Fin r) E) : Prop :=
  ∃ X : Matrix (Fin m) (Fin r) E, rdtMoment H X = β

/-- Membership predicate `u ∈ U(H)` in the unitary group (`u† H u = H` and `IsUnit u.det`). -/
def IsRdtUnitary {E : Type*} [CommRing E] [StarRing E] {m : ℕ}
    (H u : Matrix (Fin m) (Fin m) E) : Prop := u.conjTranspose * H * u = H ∧ IsUnit u.det

/-- Orthogonal direct sum Gram matrix `H₁ ⊕ H₂` reindexed onto `Fin (m₁ + m₂)`. -/
def rdtDirectSumGram {E : Type*} [Zero E] {m₁ m₂ : ℕ}
    (H₁ : Matrix (Fin m₁) (Fin m₁) E) (H₂ : Matrix (Fin m₂) (Fin m₂) E) :
    Matrix (Fin (m₁ + m₂)) (Fin (m₁ + m₂)) E :=
  Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks H₁ 0 0 H₂)

/-- Vertical stacking of frames `X₁` (`m₁ × r`) and `X₂` (`m₂ × r`) along `finSumFinEquiv`. -/
def rdtStackFrame {E : Type*} {m₁ m₂ r : ℕ}
    (X₁ : Matrix (Fin m₁) (Fin r) E) (X₂ : Matrix (Fin m₂) (Fin r) E) :
    Matrix (Fin (m₁ + m₂)) (Fin r) E :=
  Matrix.of fun i j ↦ Sum.elim X₁ X₂ (finSumFinEquiv.symm i) j

/-- Evaluating the Hermitian moment map at the zero frame yields `0`. -/
@[scoped simp]
theorem rdtMoment_zero {E : Type*} [CommRing E] [StarRing E] {m r : ℕ}
    (H : Matrix (Fin m) (Fin m) E) : rdtMoment H (0 : Matrix (Fin m) (Fin r) E) = 0 := by
  simp [rdtMoment]

/-- For the standard identity form `H = I_m`, the moment map simplifies to `X† X`. -/
@[scoped simp]
theorem rdtMoment_one_gram {E : Type*} [CommRing E] [StarRing E] {m r : ℕ}
    (X : Matrix (Fin m) (Fin r) E) :
    rdtMoment (1 : Matrix (Fin m) (Fin m) E) X = X.conjTranspose * X := by simp [rdtMoment]

/-- Evenness `T(-X) = T(X)` of the quadratic Hermitian moment map. -/
theorem rdtMoment_neg {E : Type*} [CommRing E] [StarRing E] {m r : ℕ}
    (H : Matrix (Fin m) (Fin m) E) (X : Matrix (Fin m) (Fin r) E) :
    rdtMoment H (-X) = rdtMoment H X := by simp [rdtMoment]

/-- Norm-square homogeneity `T(c • X) = (star c * c) • T(X)` under scalar multiplication. -/
theorem rdtMoment_smul {E : Type*} [CommRing E] [StarRing E] {m r : ℕ}
    (H : Matrix (Fin m) (Fin m) E) (c : E) (X : Matrix (Fin m) (Fin r) E) :
    rdtMoment H (c • X) = (star c * c) • rdtMoment H X := by
  simp [rdtMoment, Matrix.conjTranspose_smul, smul_smul, mul_comm]

/-- Whenever `H` is Hermitian, every moment matrix `rdtMoment H X` is Hermitian. -/
theorem rdtMoment_isHermitian {E : Type*} [CommRing E] [StarRing E] {m r : ℕ}
    {H : Matrix (Fin m) (Fin m) E} (hH : H.IsHermitian) (X : Matrix (Fin m) (Fin r) E) :
    (rdtMoment H X).IsHermitian := by
  unfold Matrix.IsHermitian rdtMoment
  simp [Matrix.conjTranspose_mul, Matrix.mul_assoc, hH.eq]

/-- Every matrix represented by a Hermitian form `H` is itself Hermitian. -/
theorem isHermitian_of_represented {E : Type*} [CommRing E] [StarRing E] {m r : ℕ}
    {H : Matrix (Fin m) (Fin m) E} (hH : H.IsHermitian) {β : Matrix (Fin r) (Fin r) E}
    (hβ : IsRdtRepresented H β) : β.IsHermitian := by
  rcases hβ with ⟨X, rfl⟩
  exact rdtMoment_isHermitian hH X

/-- The zero `r × r` matrix is always represented by any `m × m` form `H` via the zero frame. -/
theorem isRdtRepresented_zero {E : Type*} [CommRing E] [StarRing E] {m r : ℕ}
    (H : Matrix (Fin m) (Fin m) E) : IsRdtRepresented H (0 : Matrix (Fin r) (Fin r) E) :=
  ⟨0, rdtMoment_zero H⟩

private theorem congr_inv_cancel {E : Type*} [CommRing E] [StarRing E] {n : ℕ}
    (A g : Matrix (Fin n) (Fin n) E) (hg : IsUnit g.det) :
    (g⁻¹).conjTranspose * (g.conjTranspose * A * g) * g⁻¹ = A := by
  have hconj : (g⁻¹).conjTranspose * g.conjTranspose = 1 := by
    rw [← Matrix.conjTranspose_mul, Matrix.mul_nonsing_inv g hg, Matrix.conjTranspose_one]
  calc
    (g⁻¹).conjTranspose * (g.conjTranspose * A * g) * g⁻¹
      = ((g⁻¹).conjTranspose * g.conjTranspose) * A * (g * g⁻¹) := by simp only [Matrix.mul_assoc]
    _ = 1 * A * 1 := by rw [hconj, Matrix.mul_nonsing_inv g hg]
    _ = A := by simp

/-- The identity matrix belongs to the unitary group `IsRdtUnitary H 1`. -/
theorem isRdtUnitary_one {E : Type*} [CommRing E] [StarRing E] {m : ℕ}
    (H : Matrix (Fin m) (Fin m) E) : IsRdtUnitary H 1 := by
  refine ⟨by simp, ?_⟩
  rw [Matrix.det_one]
  exact isUnit_one

/-- Closure of `IsRdtUnitary H` under matrix multiplication. -/
theorem isRdtUnitary_mul {E : Type*} [CommRing E] [StarRing E] {m : ℕ}
    {H u₁ u₂ : Matrix (Fin m) (Fin m) E} (hu₁ : IsRdtUnitary H u₁) (hu₂ : IsRdtUnitary H u₂) :
    IsRdtUnitary H (u₁ * u₂) := by
  refine ⟨?_, ?_⟩
  · calc
      (u₁ * u₂).conjTranspose * H * (u₁ * u₂)
        = u₂.conjTranspose * (u₁.conjTranspose * H * u₁) * u₂ := by
          simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = H := by rw [hu₁.1, hu₂.1]
  · rw [Matrix.det_mul]
    exact hu₁.2.mul hu₂.2

/-- Closure of `IsRdtUnitary H` under nonsingular matrix inversion. -/
theorem isRdtUnitary_inv {E : Type*} [CommRing E] [StarRing E] {m : ℕ}
    {H u : Matrix (Fin m) (Fin m) E} (hu : IsRdtUnitary H u) : IsRdtUnitary H u⁻¹ := by
  refine ⟨?_, ?_⟩
  · calc
      (u⁻¹).conjTranspose * H * u⁻¹
        = (u⁻¹).conjTranspose * (u.conjTranspose * H * u) * u⁻¹ := by rw [hu.1]
      _ = H := congr_inv_cancel H u hu.2
  · rw [Matrix.det_nonsing_inv]
    exact IsUnit.ringInverse hu.2

/-- Left `U(H)`-invariance of the Hermitian moment map: `T(u X) = T(X)` whenever `u† H u = H`. -/
theorem rdtMoment_unitary_left {E : Type*} [CommRing E] [StarRing E] {m r : ℕ}
    {H u : Matrix (Fin m) (Fin m) E} (hu : u.conjTranspose * H * u = H)
    (X : Matrix (Fin m) (Fin r) E) : rdtMoment H (u * X) = rdtMoment H X := by
  calc
    rdtMoment H (u * X) = X.conjTranspose * (u.conjTranspose * H * u) * X := by
      simp [rdtMoment, Matrix.conjTranspose_mul, Matrix.mul_assoc]
    _ = rdtMoment H X := by rw [hu, rdtMoment]

/-- Right `GL_r(E)` Siegel Levi equivariance `T(X g) = g† T(X) g` of the Hermitian moment map. -/
theorem rdtMoment_congr_right {E : Type*} [CommRing E] [StarRing E] {m r : ℕ}
    (H : Matrix (Fin m) (Fin m) E) (X : Matrix (Fin m) (Fin r) E) (g : Matrix (Fin r) (Fin r) E) :
    rdtMoment H (X * g) = g.conjTranspose * rdtMoment H X * g := by
  simp [rdtMoment, Matrix.conjTranspose_mul, Matrix.mul_assoc]

/-- `GL_r(E)` congruence invariance of local representability `IsRdtRepresented H`. -/
theorem isRdtRepresented_congr_iff {E : Type*} [CommRing E] [StarRing E] {m r : ℕ}
    (H : Matrix (Fin m) (Fin m) E) (β g : Matrix (Fin r) (Fin r) E) (hg : IsUnit g.det) :
    IsRdtRepresented H (g.conjTranspose * β * g) ↔ IsRdtRepresented H β := by
  constructor
  · rintro ⟨X, hX⟩
    refine ⟨X * g⁻¹, ?_⟩
    rw [rdtMoment_congr_right, hX, congr_inv_cancel β g hg]
  · rintro ⟨X, rfl⟩
    exact ⟨X * g, rdtMoment_congr_right H X g⟩

/-- Orthogonal direct sum of two Hermitian Gram matrices is Hermitian. -/
theorem rdtDirectSumGram_isHerm {E : Type*} [CommRing E] [StarRing E] {m₁ m₂ : ℕ}
    {H₁ : Matrix (Fin m₁) (Fin m₁) E} {H₂ : Matrix (Fin m₂) (Fin m₂) E}
    (h₁ : H₁.IsHermitian) (h₂ : H₂.IsHermitian) : (rdtDirectSumGram H₁ H₂).IsHermitian := by
  unfold rdtDirectSumGram Matrix.IsHermitian
  ext i j
  simp only [Matrix.conjTranspose_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
  cases hi : finSumFinEquiv.symm i with
  | inl i₁ =>
    cases hj : finSumFinEquiv.symm j with
    | inl j₁ =>
      simp only [Matrix.fromBlocks_apply₁₁]
      exact h₁.apply i₁ j₁
    | inr j₂ => simp [Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₁₂]
  | inr i₂ =>
    cases hj : finSumFinEquiv.symm j with
    | inl j₁ => simp [Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁]
    | inr j₂ =>
      simp only [Matrix.fromBlocks_apply₂₂]
      exact h₂.apply i₂ j₂

/-- Additivity of the Hermitian moment map along orthogonal direct sums `H₁ ⊕ H₂`. -/
theorem rdtMoment_directSum {E : Type*} [CommRing E] [StarRing E] {m₁ m₂ r : ℕ}
    (H₁ : Matrix (Fin m₁) (Fin m₁) E) (H₂ : Matrix (Fin m₂) (Fin m₂) E)
    (X₁ : Matrix (Fin m₁) (Fin r) E) (X₂ : Matrix (Fin m₂) (Fin r) E) :
    rdtMoment (rdtDirectSumGram H₁ H₂) (rdtStackFrame X₁ X₂) =
      rdtMoment H₁ X₁ + rdtMoment H₂ X₂ := by
  ext i j
  simp only [rdtMoment, Matrix.add_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    rdtDirectSumGram, rdtStackFrame, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.of_apply]
  rw [← finSumFinEquiv.sum_comp]
  simp only [Equiv.symm_apply_apply, Fintype.sum_sum_type]
  congr 1
  · refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [← finSumFinEquiv.sum_comp]
    simp only [Equiv.symm_apply_apply, Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₁,
      Matrix.fromBlocks_apply₂₁, Matrix.zero_apply, mul_zero, Finset.sum_const_zero, add_zero]
    rfl
  · refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [← finSumFinEquiv.sum_comp]
    simp only [Equiv.symm_apply_apply, Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₂,
      Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, mul_zero, Finset.sum_const_zero, zero_add]
    rfl

/-- Orthogonal direct-sum representation additivity: `Rep(H₁) + Rep(H₂) ⊆ Rep(H₁ ⊕ H₂)`. -/
theorem isRdtRepresented_add_sum {E : Type*} [CommRing E] [StarRing E] {m₁ m₂ r : ℕ}
    {H₁ : Matrix (Fin m₁) (Fin m₁) E} {H₂ : Matrix (Fin m₂) (Fin m₂) E}
    {β₁ β₂ : Matrix (Fin r) (Fin r) E} (h₁ : IsRdtRepresented H₁ β₁)
    (h₂ : IsRdtRepresented H₂ β₂) : IsRdtRepresented (rdtDirectSumGram H₁ H₂) (β₁ + β₂) := by
  rcases h₁ with ⟨X₁, rfl⟩
  rcases h₂ with ⟨X₂, rfl⟩
  exact ⟨rdtStackFrame X₁ X₂, rdtMoment_directSum H₁ H₂ X₁ X₂⟩

/-- Isometric subspace monotonicity: `Rep(H₁) ⊆ Rep(H₁ ⊕ H₂)`. -/
theorem isRdtRepresented_inl_sum {E : Type*} [CommRing E] [StarRing E] {m₁ m₂ r : ℕ}
    {H₁ : Matrix (Fin m₁) (Fin m₁) E} (H₂ : Matrix (Fin m₂) (Fin m₂) E)
    {β : Matrix (Fin r) (Fin r) E} (h₁ : IsRdtRepresented H₁ β) :
    IsRdtRepresented (rdtDirectSumGram H₁ H₂) β := by
  simpa using isRdtRepresented_add_sum h₁ (isRdtRepresented_zero H₂)

/-! ### Subsection 3: Matrix Rank Filtration and Strict Rank-Deficit Obstruction -/

/-- The rank of `rdtMoment H X = X† H X` is bounded above by `H.rank`. -/
theorem rdtMoment_rank_le_gram {E : Type*} [Field E] [StarRing E] {m r : ℕ}
    (H : Matrix (Fin m) (Fin m) E) (X : Matrix (Fin m) (Fin r) E) :
    (rdtMoment H X).rank ≤ H.rank :=
  (Matrix.rank_mul_le_left (X.conjTranspose * H) X).trans (Matrix.rank_mul_le_right _ H)

/-- Fundamental dimension bound: for every `m × r` frame `X`, `rank(X† H X) ≤ m`. -/
theorem rdtMoment_rank_le_hermDim {E : Type*} [Field E] [StarRing E] {m r : ℕ}
    (H : Matrix (Fin m) (Fin m) E) (X : Matrix (Fin m) (Fin r) E) : (rdtMoment H X).rank ≤ m :=
  (Matrix.rank_mul_le_right (X.conjTranspose * H) X).trans (Matrix.rank_le_height X)

/-- Combined Kudla–Rallis rank bound: `rank(X† H X) ≤ min(m, r)` for every frame `X`. -/
theorem rdtMoment_rank_le_min {E : Type*} [Field E] [StarRing E] {m r : ℕ}
    (H : Matrix (Fin m) (Fin m) E) (X : Matrix (Fin m) (Fin r) E) :
    (rdtMoment H X).rank ≤ min m r :=
  Nat.le_min.mpr ⟨rdtMoment_rank_le_hermDim H X, Matrix.rank_le_width (rdtMoment H X)⟩

/-- Moment matrix rank is invariant under right `GL_r(E)` frame action (`IsUnit g.det`). -/
theorem rdtMoment_rank_congr {E : Type*} [Field E] [StarRing E] {m r : ℕ}
    (H : Matrix (Fin m) (Fin m) E) (X : Matrix (Fin m) (Fin r) E)
    (g : Matrix (Fin r) (Fin r) E) (hg : IsUnit g.det) :
    (rdtMoment H (X * g)).rank = (rdtMoment H X).rank := by
  rw [rdtMoment_congr_right]
  apply Nat.le_antisymm
  · exact (Matrix.rank_mul_le_left _ g).trans (Matrix.rank_mul_le_right _ _)
  · calc
      (rdtMoment H X).rank
        = ((g⁻¹).conjTranspose * (g.conjTranspose * rdtMoment H X * g) * g⁻¹).rank := by
          rw [congr_inv_cancel (rdtMoment H X) g hg]
      _ ≤ (g.conjTranspose * rdtMoment H X * g).rank :=
          (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)

/-- Every represented matrix `β` satisfies `rank(β) ≤ min(m, r)`. -/
theorem rank_le_min_of_represented {E : Type*} [Field E] [StarRing E] {m r : ℕ}
    {H : Matrix (Fin m) (Fin m) E} {β : Matrix (Fin r) (Fin r) E} (hβ : IsRdtRepresented H β) :
    β.rank ≤ min m r := by
  rcases hβ with ⟨X, rfl⟩
  exact rdtMoment_rank_le_min H X

/-- Every represented matrix `β` satisfies `rank(β) ≤ rank(H)`. -/
theorem rank_le_gram_of_represented {E : Type*} [Field E] [StarRing E] {m r : ℕ}
    {H : Matrix (Fin m) (Fin m) E} {β : Matrix (Fin r) (Fin r) E} (hβ : IsRdtRepresented H β) :
    β.rank ≤ H.rank := by
  rcases hβ with ⟨X, rfl⟩
  exact rdtMoment_rank_le_gram H X

/-- Strict rank-deficit non-representability: if `m < rank(β)`, `β` is not represented by `H`. -/
theorem not_represented_of_rank_gt {E : Type*} [Field E] [StarRing E] {m r : ℕ}
    (H : Matrix (Fin m) (Fin m) E) {β : Matrix (Fin r) (Fin r) E} (hrk : m < β.rank) :
    ¬ IsRdtRepresented H β := fun hrep ↦
  Nat.not_lt_of_ge ((rank_le_min_of_represented hrep).trans (Nat.min_le_left m r)) hrk

private theorem det_eq_zero_of_rank_lt {E : Type*} [Field E] {r : ℕ}
    {β : Matrix (Fin r) (Fin r) E} (hrk : β.rank < r) : β.det = 0 := by
  by_contra hdet
  have h1 : (1 : Matrix (Fin r) (Fin r) E) = β * β⁻¹ :=
    (Matrix.mul_nonsing_inv β (Ne.isUnit hdet)).symm
  have hr : r ≤ β.rank := by
    calc
      r = (1 : Matrix (Fin r) (Fin r) E).rank := by rw [Matrix.rank_one, Fintype.card_fin]
      _ = (β * β⁻¹).rank := by rw [h1]
      _ ≤ β.rank := Matrix.rank_mul_le_left β β⁻¹
  exact Nat.not_lt_of_ge hr hrk

private theorem rank_eq_of_isUnit_det {E : Type*} [Field E] {r : ℕ}
    {β : Matrix (Fin r) (Fin r) E} (hdet : IsUnit β.det) : β.rank = r := by
  apply Nat.le_antisymm (Matrix.rank_le_width β)
  by_contra hlt
  exact hdet.ne_zero (det_eq_zero_of_rank_lt (Nat.lt_of_not_ge hlt))

/-- In the rank-deficit range `m < r`, every represented `r × r` matrix has `det β = 0`. -/
theorem det_eq_zero_of_deficit {E : Type*} [Field E] [StarRing E] {m r : ℕ}
    (hmr : m < r) {H : Matrix (Fin m) (Fin m) E} {β : Matrix (Fin r) (Fin r) E}
    (hβ : IsRdtRepresented H β) : β.det = 0 :=
  det_eq_zero_of_rank_lt
    (Nat.lt_of_le_of_lt ((rank_le_min_of_represented hβ).trans (Nat.min_le_left m r)) hmr)

/-- In the rank-deficit range `m < r`, no nonsingular matrix (`IsUnit β.det`) is represented. -/
theorem not_represented_of_isUnit {E : Type*} [Field E] [StarRing E] {m r : ℕ}
    (hmr : m < r) (H : Matrix (Fin m) (Fin m) E) {β : Matrix (Fin r) (Fin r) E}
    (hdet : IsUnit β.det) : ¬ IsRdtRepresented H β := by
  rw [← rank_eq_of_isUnit_det hdet] at hmr
  exact not_represented_of_rank_gt H hmr

/-! ### Subsection 4: Local Representation Density Over Arbitrary Fields -/

/-- Local representation density `α(Φ, H, β) = ∑_{X : X† H X = β} Φ(X)` of a Schwartz packet `Φ`. -/
def rdtRepDensity {E : Type*} [CommRing E] [StarRing E] [DecidableEq E] {m r : ℕ}
    (H : Matrix (Fin m) (Fin m) E) (Φ : Matrix (Fin m) (Fin r) E →₀ ℂ)
    (β : Matrix (Fin r) (Fin r) E) : ℂ :=
  ∑ X ∈ Φ.support with rdtMoment H X = β, Φ X

/-- Invertible left matrix multiplication equivalence `X ↦ u * X` on `m × r` frames. -/
def rdtLeftMulEquiv {E : Type*} [CommRing E] {m r : ℕ}
    (u : Matrix (Fin m) (Fin m) E) (hu : IsUnit u.det) :
    Matrix (Fin m) (Fin r) E ≃ Matrix (Fin m) (Fin r) E where
  toFun X := u * X
  invFun Y := u⁻¹ * Y
  left_inv X := by
    dsimp only
    rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul u hu, Matrix.one_mul]
  right_inv Y := by
    dsimp only
    rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv u hu, Matrix.one_mul]

/-- Invertible right matrix multiplication equivalence `X ↦ X * g` on `m × r` frames. -/
def rdtRightMulEquiv {E : Type*} [CommRing E] {m r : ℕ}
    (g : Matrix (Fin r) (Fin r) E) (hg : IsUnit g.det) :
    Matrix (Fin m) (Fin r) E ≃ Matrix (Fin m) (Fin r) E where
  toFun X := X * g
  invFun Y := Y * g⁻¹
  left_inv X := by
    dsimp only
    rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv g hg, Matrix.mul_one]
  right_inv Y := by
    dsimp only
    rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul g hg, Matrix.mul_one]

/-- Left unitary pushforward `(u • Φ)(Y) = Φ(u⁻¹ Y)` on finitely supported Schwartz packets. -/
def rdtUnitarySchwartz {E : Type*} [CommRing E] {m r : ℕ}
    (u : Matrix (Fin m) (Fin m) E) (hu : IsUnit u.det)
    (Φ : Matrix (Fin m) (Fin r) E →₀ ℂ) : Matrix (Fin m) (Fin r) E →₀ ℂ :=
  Finsupp.equivMapDomain (rdtLeftMulEquiv u hu) Φ

/-- Right Siegel Levi pushforward `(g • Φ)(Y) = Φ(Y g⁻¹)` on finitely supported Schwartz packets. -/
def rdtLeviSchwartz {E : Type*} [CommRing E] {m r : ℕ}
    (g : Matrix (Fin r) (Fin r) E) (hg : IsUnit g.det)
    (Φ : Matrix (Fin m) (Fin r) E →₀ ℂ) : Matrix (Fin m) (Fin r) E →₀ ℂ :=
  Finsupp.equivMapDomain (rdtRightMulEquiv g hg) Φ

private theorem support_equivMap {α β : Type*} (e : α ≃ β) (Φ : α →₀ ℂ) :
    (Finsupp.equivMapDomain e Φ).support = Φ.support.map e.toEmbedding := by
  ext y
  simp only [Finsupp.mem_support_iff, Finsupp.equivMapDomain_apply, Finset.mem_map,
    Equiv.coe_toEmbedding]
  exact ⟨fun hne ↦ ⟨e.symm y, hne, e.apply_symm_apply y⟩, fun ⟨_, hx, hxy⟩ ↦ by
    subst hxy
    simpa using hx⟩

/-- The local representation density of the zero Schwartz packet vanishes identically. -/
@[scoped simp]
theorem rdtRepDensity_zero {E : Type*} [CommRing E] [StarRing E] [DecidableEq E] {m r : ℕ}
    (H : Matrix (Fin m) (Fin m) E) (β : Matrix (Fin r) (Fin r) E) :
    rdtRepDensity H 0 β = 0 := by simp [rdtRepDensity]

private theorem rdtRepDensity_sum_superset {E : Type*} [CommRing E] [StarRing E] [DecidableEq E]
    {m r : ℕ} (H : Matrix (Fin m) (Fin m) E) (Φ : Matrix (Fin m) (Fin r) E →₀ ℂ)
    (β : Matrix (Fin r) (Fin r) E) {s : Finset (Matrix (Fin m) (Fin r) E)} (hs : Φ.support ⊆ s) :
    rdtRepDensity H Φ β = ∑ X ∈ s with rdtMoment H X = β, Φ X := by
  unfold rdtRepDensity
  refine Finset.sum_subset (Finset.filter_subset_filter _ hs) fun X hXs hXnot ↦ ?_
  rw [Finset.mem_filter] at hXs hXnot
  by_contra hne
  exact hXnot ⟨Finsupp.mem_support_iff.mpr hne, hXs.2⟩

/-- Point-mass evaluation on the matching moment fiber: `α(single(X₀, c), H, X₀† H X₀) = c`. -/
theorem rdtRepDensity_single_eq {E : Type*} [CommRing E] [StarRing E] [DecidableEq E]
    {m r : ℕ} (H : Matrix (Fin m) (Fin m) E) (X₀ : Matrix (Fin m) (Fin r) E) (c : ℂ) :
    rdtRepDensity H (Finsupp.single X₀ c) (rdtMoment H X₀) = c := by
  rw [rdtRepDensity_sum_superset H (Finsupp.single X₀ c) (rdtMoment H X₀)
    Finsupp.support_single_subset]
  simp [Finset.filter_singleton]

/-- Point-mass evaluation off the moment fiber: `α(single(X₀, c), H, β) = 0` (`X₀† H X₀ ≠ β`). -/
theorem rdtRepDensity_single_ne {E : Type*} [CommRing E] [StarRing E] [DecidableEq E]
    {m r : ℕ} (H : Matrix (Fin m) (Fin m) E) (X₀ : Matrix (Fin m) (Fin r) E) (c : ℂ)
    {β : Matrix (Fin r) (Fin r) E} (hβ : rdtMoment H X₀ ≠ β) :
    rdtRepDensity H (Finsupp.single X₀ c) β = 0 := by
  rw [rdtRepDensity_sum_superset H (Finsupp.single X₀ c) β Finsupp.support_single_subset]
  simp [Finset.filter_singleton, hβ]

/-- Additivity of the local representation density `α(Φ₁ + Φ₂, H, β)`. -/
theorem rdtRepDensity_add {E : Type*} [CommRing E] [StarRing E] [DecidableEq E] {m r : ℕ}
    (H : Matrix (Fin m) (Fin m) E) (Φ₁ Φ₂ : Matrix (Fin m) (Fin r) E →₀ ℂ)
    (β : Matrix (Fin r) (Fin r) E) :
    rdtRepDensity H (Φ₁ + Φ₂) β = rdtRepDensity H Φ₁ β + rdtRepDensity H Φ₂ β := by
  rw [rdtRepDensity_sum_superset H (Φ₁ + Φ₂) β Finsupp.support_add,
    rdtRepDensity_sum_superset H Φ₁ β (Finset.subset_union_left (s₂ := Φ₂.support)),
    rdtRepDensity_sum_superset H Φ₂ β (Finset.subset_union_right (s₁ := Φ₁.support))]
  simp [Finset.sum_add_distrib]

/-- Complex linearity `α(c • Φ, H, β) = c * α(Φ, H, β)` of the local representation density. -/
theorem rdtRepDensity_smul {E : Type*} [CommRing E] [StarRing E] [DecidableEq E] {m r : ℕ}
    (H : Matrix (Fin m) (Fin m) E) (c : ℂ) (Φ : Matrix (Fin m) (Fin r) E →₀ ℂ)
    (β : Matrix (Fin r) (Fin r) E) : rdtRepDensity H (c • Φ) β = c * rdtRepDensity H Φ β := by
  rw [rdtRepDensity_sum_superset H (c • Φ) β Finsupp.support_smul, rdtRepDensity, Finset.mul_sum]
  exact Finset.sum_congr rfl fun X _ ↦ by simp

/-- Moment-fiber mass partition recovering the total Schwartz mass `∑ X ∈ Φ.support, Φ X`. -/
theorem rdtRepDensity_fiber_sum {E : Type*} [CommRing E] [StarRing E] [DecidableEq E] {m r : ℕ}
    (H : Matrix (Fin m) (Fin m) E) (Φ : Matrix (Fin m) (Fin r) E →₀ ℂ) :
    ∑ β ∈ Φ.support.image (rdtMoment H), rdtRepDensity H Φ β = ∑ X ∈ Φ.support, Φ X :=
  Finset.sum_fiberwise_of_maps_to (fun _ hX ↦ Finset.mem_image_of_mem (rdtMoment H) hX) _

/-- Left `U(H)`-invariance `α(u • Φ, H, β) = α(Φ, H, β)` of the local representation density. -/
theorem rdtRepDensity_unitary_inv {E : Type*} [CommRing E] [StarRing E] [DecidableEq E] {m r : ℕ}
    {H u : Matrix (Fin m) (Fin m) E} (hu : IsRdtUnitary H u)
    (Φ : Matrix (Fin m) (Fin r) E →₀ ℂ) (β : Matrix (Fin r) (Fin r) E) :
    rdtRepDensity H (rdtUnitarySchwartz u hu.2 Φ) β = rdtRepDensity H Φ β := by
  unfold rdtRepDensity rdtUnitarySchwartz
  set e : Matrix (Fin m) (Fin r) E ≃ Matrix (Fin m) (Fin r) E := rdtLeftMulEquiv u hu.2
  rw [support_equivMap e Φ, Finset.filter_map, Finset.sum_map]
  refine Finset.sum_congr ?_ (fun X _ ↦ by simp [Finsupp.equivMapDomain_apply])
  ext X
  simp only [Finset.mem_filter, Function.comp_apply, Equiv.coe_toEmbedding]
  change X ∈ Φ.support ∧ rdtMoment H (u * X) = β ↔ X ∈ Φ.support ∧ rdtMoment H X = β
  rw [rdtMoment_unitary_left hu.1 X]

/-- Right `GL_r(E)` congruence covariance `α(g • Φ, H, g† β g) = α(Φ, H, β)`. -/
theorem rdtRepDensity_levi_covar {E : Type*} [CommRing E] [StarRing E] [DecidableEq E] {m r : ℕ}
    (H : Matrix (Fin m) (Fin m) E) {g : Matrix (Fin r) (Fin r) E} (hg : IsUnit g.det)
    (Φ : Matrix (Fin m) (Fin r) E →₀ ℂ) (β : Matrix (Fin r) (Fin r) E) :
    rdtRepDensity H (rdtLeviSchwartz g hg Φ) (g.conjTranspose * β * g) = rdtRepDensity H Φ β := by
  have hinj : ∀ A : Matrix (Fin r) (Fin r) E,
      g.conjTranspose * A * g = g.conjTranspose * β * g ↔ A = β := fun A ↦
    ⟨fun heq ↦ by rw [← congr_inv_cancel A g hg, heq, congr_inv_cancel β g hg], fun h ↦ by rw [h]⟩
  unfold rdtRepDensity rdtLeviSchwartz
  set e : Matrix (Fin m) (Fin r) E ≃ Matrix (Fin m) (Fin r) E := rdtRightMulEquiv g hg
  rw [support_equivMap e Φ, Finset.filter_map, Finset.sum_map]
  refine Finset.sum_congr ?_ (fun X _ ↦ by simp [Finsupp.equivMapDomain_apply])
  ext X
  simp only [Finset.mem_filter, Function.comp_apply, Equiv.coe_toEmbedding]
  change X ∈ Φ.support ∧ rdtMoment H (X * g) = g.conjTranspose * β * g ↔
    X ∈ Φ.support ∧ rdtMoment H X = β
  rw [rdtMoment_congr_right H X g, hinj (rdtMoment H X)]

/-- Unrepresented vanishing: if `¬ IsRdtRepresented H β`, then `rdtRepDensity H Φ β = 0`. -/
theorem rdtRepDensity_eq_zero_unrep {E : Type*} [CommRing E] [StarRing E] [DecidableEq E] {m r : ℕ}
    {H : Matrix (Fin m) (Fin m) E} {β : Matrix (Fin r) (Fin r) E}
    (hunrep : ¬ IsRdtRepresented H β) (Φ : Matrix (Fin m) (Fin r) E →₀ ℂ) :
    rdtRepDensity H Φ β = 0 :=
  Finset.sum_eq_zero fun X hX ↦ absurd ⟨X, (Finset.mem_filter.mp hX).2⟩ hunrep

/-- Universal rank-deficit density vanishing over any field `E` when `m < rank(β)`. -/
theorem rdtRepDensity_rank_deficit {E : Type*} [Field E] [StarRing E] [DecidableEq E] {m r : ℕ}
    (H : Matrix (Fin m) (Fin m) E) {β : Matrix (Fin r) (Fin r) E} (hrk : m < β.rank)
    (Φ : Matrix (Fin m) (Fin r) E →₀ ℂ) : rdtRepDensity H Φ β = 0 :=
  rdtRepDensity_eq_zero_unrep (not_represented_of_rank_gt H hrk) Φ

/-- Representability holds if and only if some Schwartz packet `Φ` has `α(Φ, H, β) ≠ 0`. -/
theorem isRdtRepresented_iff_density {E : Type*} [CommRing E] [StarRing E] [DecidableEq E] {m r : ℕ}
    (H : Matrix (Fin m) (Fin m) E) (β : Matrix (Fin r) (Fin r) E) :
    IsRdtRepresented H β ↔ ∃ Φ : Matrix (Fin m) (Fin r) E →₀ ℂ, rdtRepDensity H Φ β ≠ 0 := by
  refine ⟨?_, fun ⟨Φ, hne⟩ ↦ ?_⟩
  · rintro ⟨X₀, rfl⟩
    refine ⟨Finsupp.single X₀ 1, ?_⟩
    rw [rdtRepDensity_single_eq]
    exact one_ne_zero
  · by_contra hunrep
    exact hne (rdtRepDensity_eq_zero_unrep hunrep Φ)

/-! ### Subsection 5: Character Orthogonality and Matrix Trace Fourier Kernel -/

/-- Normalized character average `|A|⁻¹ ∑_{a ∈ A} χ(a)` on a finite additive group `A`. -/
def rdtCharAvg {A : Type*} [AddCommGroup A] [Fintype A] (χ : AddChar A ℂ) : ℂ :=
  (Fintype.card A : ℂ)⁻¹ * ∑ a : A, χ a

/-- Normalized shifted character sum `|E|⁻¹ ∑_{y ∈ E} ψ((u - v) y)` over a finite ring `E`. -/
def rdtShiftAvg {E : Type*} [CommRing E] [Fintype E] (ψ : AddChar E ℂ) (u v : E) : ℂ :=
  (Fintype.card E : ℂ)⁻¹ * ∑ y : E, ψ ((u - v) * y)

/-- Additive character `Y ↦ ψ(tr(M Y))` on `r × r` matrices induced by `ψ` and `M`. -/
def rdtTraceChar {E : Type*} [CommRing E] {r : ℕ}
    (ψ : AddChar E ℂ) (M : Matrix (Fin r) (Fin r) E) : AddChar (Matrix (Fin r) (Fin r) E) ℂ where
  toFun Y := ψ (Matrix.trace (M * Y))
  map_zero_eq_one' := by simp
  map_add_eq_mul' Y₁ Y₂ := by rw [mul_add, Matrix.trace_add, AddChar.map_add_eq_mul]

/-- Unipotent Siegel Fourier kernel `K_ψ(M) = |Mat_{r×r}(E)|⁻¹ ∑_Y ψ(tr(M Y))`. -/
def rdtFourierKernel {E : Type*} [CommRing E] [Fintype E] {r : ℕ}
    (ψ : AddChar E ℂ) (M : Matrix (Fin r) (Fin r) E) : ℂ :=
  (Fintype.card (Matrix (Fin r) (Fin r) E) : ℂ)⁻¹ *
    ∑ Y : Matrix (Fin r) (Fin r) E, ψ (Matrix.trace (M * Y))

/-- Canonical complex additive character `x ↦ exp(2πi x / q)` on `ZMod q`. -/
def rdtModChar (q : ℕ) [NeZero q] : AddChar (ZMod q) ℂ := ZMod.stdAddChar

/-- The normalized average of the trivial character on any finite additive group equals `1`. -/
@[scoped simp]
theorem rdtCharAvg_one {A : Type*} [AddCommGroup A] [Fintype A] :
    rdtCharAvg (1 : AddChar A ℂ) = 1 := by
  unfold rdtCharAvg
  have hne : (Fintype.card A : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  simp [hne]

/-- Orthogonality of nontrivial characters: `rdtCharAvg χ = 0` whenever `χ ≠ 1`. -/
theorem rdtCharAvg_eq_zero_of_ne {A : Type*} [AddCommGroup A] [Fintype A]
    {χ : AddChar A ℂ} (hχ : χ ≠ 1) : rdtCharAvg χ = 0 := by
  unfold rdtCharAvg
  rw [AddChar.sum_eq_zero_of_ne_one hχ, mul_zero]

/-- Diagonal evaluation `rdtShiftAvg ψ u u = 1` of the shifted character average. -/
@[scoped simp]
theorem rdtShiftAvg_self {E : Type*} [CommRing E] [Fintype E] (ψ : AddChar E ℂ) (u : E) :
    rdtShiftAvg ψ u u = 1 := by
  unfold rdtShiftAvg
  have hne : (Fintype.card E : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  simp [hne]

/-- Off-diagonal vanishing `rdtShiftAvg ψ u v = 0` for `u ≠ v` under a primitive character `ψ`. -/
theorem rdtShiftAvg_eq_zero_of_ne {E : Type*} [CommRing E] [Fintype E]
    {ψ : AddChar E ℂ} (hψ : ψ.IsPrimitive) {u v : E} (huv : u ≠ v) : rdtShiftAvg ψ u v = 0 := by
  have hsum : (∑ y : E, ψ ((u - v) * y)) = ∑ y : E, (ψ.mulShift (u - v)) y :=
    Finset.sum_congr rfl fun _ _ ↦ AddChar.mulShift_apply.symm
  unfold rdtShiftAvg
  rw [hsum, AddChar.sum_eq_zero_of_ne_one (hψ (sub_ne_zero.mpr huv)), mul_zero]

/-- Pointwise evaluation formula for `rdtTraceChar`. -/
@[scoped simp]
theorem rdtTraceChar_apply {E : Type*} [CommRing E] {r : ℕ}
    (ψ : AddChar E ℂ) (M Y : Matrix (Fin r) (Fin r) E) :
    rdtTraceChar ψ M Y = ψ (Matrix.trace (M * Y)) := rfl

/-- Nondegeneracy of the matrix trace pairing under a primitive character `ψ`:
`rdtTraceChar ψ M = 1` holds if and only if `M = 0`. -/
theorem rdtTraceChar_eq_one_iff {E : Type*} [CommRing E] {r : ℕ}
    {ψ : AddChar E ℂ} (hψ : ψ.IsPrimitive) (M : Matrix (Fin r) (Fin r) E) :
    rdtTraceChar ψ M = 1 ↔ M = 0 := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · ext i j
    by_contra hij
    have hne : M i j ≠ 0 := hij
    rcases DFunLike.ne_iff.mp (hψ hne) with ⟨c, hc⟩
    have eval_eq : rdtTraceChar ψ M (Matrix.single j i c) = 1 := by
      rw [h]
      rfl
    have trace_eq : Matrix.trace (M * Matrix.single j i c) = M i j * c := by
      unfold Matrix.trace Matrix.diag
      rw [Finset.sum_eq_single i]
      · simp [Matrix.mul_apply, Matrix.single]
      · intro b _ hbi
        simp [Matrix.mul_apply, Matrix.single, Ne.symm hbi]
      · intro hi
        exact absurd (Finset.mem_univ i) hi
    rw [rdtTraceChar_apply, trace_eq] at eval_eq
    rw [AddChar.mulShift_apply, one_apply] at hc
    exact hc eval_eq
  · rintro rfl
    ext Y
    simp [rdtTraceChar]

/-- At `M = 0`, the unipotent Siegel Fourier kernel evaluates to `1`. -/
@[scoped simp]
theorem rdtFourierKernel_zero {E : Type*} [CommRing E] [Fintype E] {r : ℕ}
    (ψ : AddChar E ℂ) : rdtFourierKernel ψ (0 : Matrix (Fin r) (Fin r) E) = 1 := by
  change rdtCharAvg (rdtTraceChar ψ (0 : Matrix (Fin r) (Fin r) E)) = 1
  have h1 : rdtTraceChar ψ (0 : Matrix (Fin r) (Fin r) E) = 1 := by
    ext Y
    simp [rdtTraceChar]
  rw [h1, rdtCharAvg_one]

/-- For every `M ≠ 0` and primitive `ψ`, `rdtFourierKernel ψ M = 0` by character orthogonality. -/
theorem rdtFourierKernel_eq_zero {E : Type*} [CommRing E] [Fintype E] {r : ℕ}
    {ψ : AddChar E ℂ} (hψ : ψ.IsPrimitive) {M : Matrix (Fin r) (Fin r) E} (hM : M ≠ 0) :
    rdtFourierKernel ψ M = 0 :=
  rdtCharAvg_eq_zero_of_ne fun htriv ↦ hM ((rdtTraceChar_eq_one_iff hψ M).mp htriv)

/-- Exact Kronecker delta evaluation of `rdtFourierKernel ψ (A - B)` via character orthogonality. -/
theorem rdtFourierKernel_sub_eq_ite {E : Type*} [CommRing E] [Fintype E] [DecidableEq E] {r : ℕ}
    {ψ : AddChar E ℂ} (hψ : ψ.IsPrimitive) (A B : Matrix (Fin r) (Fin r) E) :
    rdtFourierKernel ψ (A - B) = if A = B then 1 else 0 := by
  by_cases hAB : A = B
  · subst hAB
    simp
  · rw [rdtFourierKernel_eq_zero hψ (sub_ne_zero.mpr hAB)]
    simp [hAB]

/-- Strict nontriviality and primitivity of `rdtModChar q` for every modulus `q` with `2 ≤ q`. -/
theorem rdtModChar_isPrimitive {q : ℕ} [NeZero q] (hq : 2 ≤ q) :
    (rdtModChar q).IsPrimitive ∧ rdtModChar q ≠ 1 := by
  have hprim : (rdtModChar q).IsPrimitive := ZMod.isPrimitive_stdAddChar q
  refine ⟨hprim, fun htriv ↦ ?_⟩
  have h1 : (1 : ZMod q) ≠ 0 := fun hzero ↦ by
    have hle : q ≤ 1 := Nat.le_of_dvd Nat.one_pos
      ((ZMod.natCast_eq_zero_iff 1 q).mp (by simpa using hzero))
    omega
  refine hprim h1 ?_
  ext x
  simp [htriv]

/-! ### Subsection 6: Siegel–Weil Sections and the Kudla–Sweet Whittaker Theorem -/

/-- Bruhat-cell Siegel–Weil section `F_Φ(Y) = γ ∑_{X ∈ supp(Φ)} Φ(X) ψ(tr((X† H X) Y))`. -/
def rdtWeilSection {E : Type*} [CommRing E] [StarRing E] {m r : ℕ}
    (γ : ℂ) (ψ : AddChar E ℂ) (H : Matrix (Fin m) (Fin m) E)
    (Φ : Matrix (Fin m) (Fin r) E →₀ ℂ) (Y : Matrix (Fin r) (Fin r) E) : ℂ :=
  γ * ∑ X ∈ Φ.support, Φ X * ψ (Matrix.trace (rdtMoment H X * Y))

/-- Normalized Siegel Whittaker functional `Wh_β(F) = |Mat_{r×r}(E)|⁻¹ ∑_Y F(Y) ψ(-tr(β Y))`. -/
def rdtWhittaker {E : Type*} [CommRing E] [Fintype E] {r : ℕ}
    (ψ : AddChar E ℂ) (F : Matrix (Fin r) (Fin r) E → ℂ) (β : Matrix (Fin r) (Fin r) E) : ℂ :=
  (Fintype.card (Matrix (Fin r) (Fin r) E) : ℂ)⁻¹ *
    ∑ Y : Matrix (Fin r) (Fin r) E, F Y * ψ (-Matrix.trace (β * Y))

/-- Canonical partial-identity frame `X_k` (`m × r`) with `1` on its first `k` diagonal entries. -/
def rdtRankFrame {E : Type*} [Zero E] [One E] (m r k : ℕ) : Matrix (Fin m) (Fin r) E :=
  Matrix.of fun (i : Fin m) (j : Fin r) ↦ if i.1 = j.1 ∧ j.1 < k then (1 : E) else 0

/-- Canonical rank-`k` Hermitian target matrix `β_k = diag(I_k, 0)` of size `r × r`. -/
def rdtRankTarget {E : Type*} [Zero E] [One E] (r k : ℕ) : Matrix (Fin r) (Fin r) E :=
  Matrix.diagonal fun j : Fin r ↦ if j.1 < k then (1 : E) else 0

/-- The Siegel–Weil section of the zero Schwartz packet vanishes identically. -/
@[scoped simp]
theorem rdtWeilSection_zero_schwartz {E : Type*} [CommRing E] [StarRing E] {m r : ℕ}
    (γ : ℂ) (ψ : AddChar E ℂ) (H : Matrix (Fin m) (Fin m) E) (Y : Matrix (Fin r) (Fin r) E) :
    rdtWeilSection γ ψ H 0 Y = 0 := by simp [rdtWeilSection]

/-- Evaluation at the Bruhat origin `Y = 0`: `F_Φ(0) = γ ∑_{X ∈ supp(Φ)} Φ(X)`. -/
theorem rdtWeilSection_at_zero {E : Type*} [CommRing E] [StarRing E] {m r : ℕ}
    (γ : ℂ) (ψ : AddChar E ℂ) (H : Matrix (Fin m) (Fin m) E)
    (Φ : Matrix (Fin m) (Fin r) E →₀ ℂ) :
    rdtWeilSection γ ψ H Φ 0 = γ * ∑ X ∈ Φ.support, Φ X := by simp [rdtWeilSection]

private theorem rdtWeilSection_sum_superset {E : Type*} [CommRing E] [StarRing E]
    {m r : ℕ} (γ : ℂ) (ψ : AddChar E ℂ) (H : Matrix (Fin m) (Fin m) E)
    (Φ : Matrix (Fin m) (Fin r) E →₀ ℂ) (Y : Matrix (Fin r) (Fin r) E)
    {s : Finset (Matrix (Fin m) (Fin r) E)} (hs : Φ.support ⊆ s) :
    rdtWeilSection γ ψ H Φ Y = γ * ∑ X ∈ s, Φ X * ψ (Matrix.trace (rdtMoment H X * Y)) := by
  classical
  unfold rdtWeilSection
  congr 1
  refine Finset.sum_subset hs fun X _ hXnot ↦ ?_
  rw [Finsupp.notMem_support_iff.mp hXnot, zero_mul]

/-- Additivity `F_{Φ₁ + Φ₂} = F_{Φ₁} + F_{Φ₂}` of the standard Siegel–Weil map. -/
theorem rdtWeilSection_add {E : Type*} [CommRing E] [StarRing E] {m r : ℕ}
    (γ : ℂ) (ψ : AddChar E ℂ) (H : Matrix (Fin m) (Fin m) E)
    (Φ₁ Φ₂ : Matrix (Fin m) (Fin r) E →₀ ℂ) (Y : Matrix (Fin r) (Fin r) E) :
    rdtWeilSection γ ψ H (Φ₁ + Φ₂) Y =
      rdtWeilSection γ ψ H Φ₁ Y + rdtWeilSection γ ψ H Φ₂ Y := by
  classical
  rw [rdtWeilSection_sum_superset γ ψ H (Φ₁ + Φ₂) Y Finsupp.support_add,
    rdtWeilSection_sum_superset γ ψ H Φ₁ Y (Finset.subset_union_left (s₂ := Φ₂.support)),
    rdtWeilSection_sum_superset γ ψ H Φ₂ Y (Finset.subset_union_right (s₁ := Φ₁.support)),
    ← mul_add, ← Finset.sum_add_distrib]
  congr 1
  exact Finset.sum_congr rfl fun X _ ↦ by simp [add_mul]

/-- Scalar homogeneity `F_{c • Φ} = c • F_Φ` of the standard Siegel–Weil map. -/
theorem rdtWeilSection_smul {E : Type*} [CommRing E] [StarRing E] {m r : ℕ}
    (γ c : ℂ) (ψ : AddChar E ℂ) (H : Matrix (Fin m) (Fin m) E)
    (Φ : Matrix (Fin m) (Fin r) E →₀ ℂ) (Y : Matrix (Fin r) (Fin r) E) :
    rdtWeilSection γ ψ H (c • Φ) Y = c * rdtWeilSection γ ψ H Φ Y := by
  classical
  rw [rdtWeilSection_sum_superset γ ψ H (c • Φ) Y Finsupp.support_smul, rdtWeilSection]
  calc
    γ * ∑ X ∈ Φ.support, (c • Φ) X * ψ (Matrix.trace (rdtMoment H X * Y))
      = γ * (c * ∑ X ∈ Φ.support, Φ X * ψ (Matrix.trace (rdtMoment H X * Y))) := by
        congr 1
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun X _ ↦ by simp [mul_assoc]
    _ = c * (γ * ∑ X ∈ Φ.support, Φ X * ψ (Matrix.trace (rdtMoment H X * Y))) := by ring

/-- Unitary `U(H)`-invariance `F_{u • Φ} = F_Φ`, factoring through `R_r(V)`. -/
theorem rdtWeilSection_unitary_inv {E : Type*} [CommRing E] [StarRing E] {m r : ℕ}
    (γ : ℂ) (ψ : AddChar E ℂ) {H u : Matrix (Fin m) (Fin m) E} (hu : IsRdtUnitary H u)
    (Φ : Matrix (Fin m) (Fin r) E →₀ ℂ) (Y : Matrix (Fin r) (Fin r) E) :
    rdtWeilSection γ ψ H (rdtUnitarySchwartz u hu.2 Φ) Y = rdtWeilSection γ ψ H Φ Y := by
  unfold rdtWeilSection rdtUnitarySchwartz
  set e : Matrix (Fin m) (Fin r) E ≃ Matrix (Fin m) (Fin r) E := rdtLeftMulEquiv u hu.2
  rw [support_equivMap e Φ, Finset.sum_map]
  congr 1
  refine Finset.sum_congr rfl fun X _ ↦ ?_
  have heX : (Finsupp.equivMapDomain e Φ) (e X) = Φ X := by simp [Finsupp.equivMapDomain_apply]
  simp only [Equiv.coe_toEmbedding, heX]
  change Φ X * ψ (Matrix.trace (rdtMoment H (u * X) * Y)) =
    Φ X * ψ (Matrix.trace (rdtMoment H X * Y))
  rw [rdtMoment_unitary_left hu.1 X]

/-- Siegel Levi `GL_r(E)` covariance `F_{g • Φ}(Y) = F_Φ(g Y g†)` (`IsUnit g.det`). -/
theorem rdtWeilSection_levi_covar {E : Type*} [CommRing E] [StarRing E] {m r : ℕ}
    (γ : ℂ) (ψ : AddChar E ℂ) (H : Matrix (Fin m) (Fin m) E) {g : Matrix (Fin r) (Fin r) E}
    (hg : IsUnit g.det) (Φ : Matrix (Fin m) (Fin r) E →₀ ℂ) (Y : Matrix (Fin r) (Fin r) E) :
    rdtWeilSection γ ψ H (rdtLeviSchwartz g hg Φ) Y =
      rdtWeilSection γ ψ H Φ (g * Y * g.conjTranspose) := by
  unfold rdtWeilSection rdtLeviSchwartz
  set e : Matrix (Fin m) (Fin r) E ≃ Matrix (Fin m) (Fin r) E := rdtRightMulEquiv g hg
  rw [support_equivMap e Φ, Finset.sum_map]
  congr 1
  refine Finset.sum_congr rfl fun X _ ↦ ?_
  have heX : (Finsupp.equivMapDomain e Φ) (e X) = Φ X := by simp [Finsupp.equivMapDomain_apply]
  simp only [Equiv.coe_toEmbedding, heX]
  change Φ X * ψ (Matrix.trace (rdtMoment H (X * g) * Y)) =
    Φ X * ψ (Matrix.trace (rdtMoment H X * (g * Y * g.conjTranspose)))
  have htr : Matrix.trace (rdtMoment H (X * g) * Y) =
      Matrix.trace (rdtMoment H X * (g * Y * g.conjTranspose)) := by
    calc
      Matrix.trace (rdtMoment H (X * g) * Y)
        = Matrix.trace (g.conjTranspose * (rdtMoment H X * g * Y)) := by
          rw [rdtMoment_congr_right]
          simp only [Matrix.mul_assoc]
      _ = Matrix.trace ((rdtMoment H X * g * Y) * g.conjTranspose) :=
          Matrix.trace_mul_comm g.conjTranspose _
      _ = Matrix.trace (rdtMoment H X * (g * Y * g.conjTranspose)) := by
          simp only [Matrix.mul_assoc]
  rw [htr]

/-- Additivity of the Siegel Whittaker functional `rdtWhittaker ψ`. -/
theorem rdtWhittaker_add {E : Type*} [CommRing E] [Fintype E] {r : ℕ}
    (ψ : AddChar E ℂ) (F₁ F₂ : Matrix (Fin r) (Fin r) E → ℂ) (β : Matrix (Fin r) (Fin r) E) :
    rdtWhittaker ψ (fun Y ↦ F₁ Y + F₂ Y) β = rdtWhittaker ψ F₁ β + rdtWhittaker ψ F₂ β := by
  unfold rdtWhittaker
  rw [← mul_add, ← Finset.sum_add_distrib]
  congr 1
  exact Finset.sum_congr rfl fun Y _ ↦ by ring

/-- Scalar linearity of the Siegel Whittaker functional `rdtWhittaker ψ`. -/
theorem rdtWhittaker_smul {E : Type*} [CommRing E] [Fintype E] {r : ℕ}
    (ψ : AddChar E ℂ) (c : ℂ) (F : Matrix (Fin r) (Fin r) E → ℂ) (β : Matrix (Fin r) (Fin r) E) :
    rdtWhittaker ψ (fun Y ↦ c * F Y) β = c * rdtWhittaker ψ F β := by
  unfold rdtWhittaker
  symm
  rw [← mul_assoc, mul_comm c _, mul_assoc]
  congr 1
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun Y _ ↦ by ring

/-- Unfolding `Wh_β(F_Φ)` into a Schwartz-support sum against `rdtFourierKernel`. -/
theorem rdtWhittaker_eq_kernel_sum {E : Type*} [CommRing E] [StarRing E] [Fintype E] {m r : ℕ}
    (γ : ℂ) (ψ : AddChar E ℂ) (H : Matrix (Fin m) (Fin m) E)
    (Φ : Matrix (Fin m) (Fin r) E →₀ ℂ) (β : Matrix (Fin r) (Fin r) E) :
    rdtWhittaker ψ (rdtWeilSection γ ψ H Φ) β =
      γ * ∑ X ∈ Φ.support, Φ X * rdtFourierKernel ψ (rdtMoment H X - β) := by
  unfold rdtWhittaker rdtWeilSection rdtFourierKernel
  set N : ℂ := (Fintype.card (Matrix (Fin r) (Fin r) E) : ℂ)⁻¹
  have hswap :
      (∑ Y : Matrix (Fin r) (Fin r) E,
        (γ * ∑ X ∈ Φ.support, Φ X * ψ (Matrix.trace (rdtMoment H X * Y))) *
          ψ (-Matrix.trace (β * Y))) =
      γ * ∑ X ∈ Φ.support, Φ X *
        ∑ Y : Matrix (Fin r) (Fin r) E, ψ (Matrix.trace ((rdtMoment H X - β) * Y)) := by
    calc
      (∑ Y : Matrix (Fin r) (Fin r) E,
          (γ * ∑ X ∈ Φ.support, Φ X * ψ (Matrix.trace (rdtMoment H X * Y))) *
            ψ (-Matrix.trace (β * Y)))
        = ∑ Y : Matrix (Fin r) (Fin r) E, ∑ X ∈ Φ.support, γ * (Φ X *
            (ψ (Matrix.trace (rdtMoment H X * Y)) * ψ (-Matrix.trace (β * Y)))) := by
          refine Finset.sum_congr rfl fun Y _ ↦ ?_
          rw [Finset.mul_sum, Finset.sum_mul]
          exact Finset.sum_congr rfl fun X _ ↦ by ring
      _ = ∑ X ∈ Φ.support, ∑ Y : Matrix (Fin r) (Fin r) E, γ * (Φ X *
            (ψ (Matrix.trace (rdtMoment H X * Y)) * ψ (-Matrix.trace (β * Y)))) := Finset.sum_comm
      _ = γ * ∑ X ∈ Φ.support, Φ X *
            ∑ Y : Matrix (Fin r) (Fin r) E, ψ (Matrix.trace ((rdtMoment H X - β) * Y)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun X _ ↦ ?_
          rw [← Finset.mul_sum, ← Finset.mul_sum]
          congr 2
          refine Finset.sum_congr rfl fun Y _ ↦ ?_
          rw [← AddChar.map_add_eq_mul, sub_mul, Matrix.trace_sub, sub_eq_add_neg]
  rw [hswap, ← mul_assoc, mul_comm N γ, mul_assoc]
  congr 1
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun X _ ↦ by ring

/-- **Kudla–Sweet Theorem 4.4(1) (Fourier–Density Matching Identity)**: for any primitive
additive character `ψ`, `Wh_β(F_Φ) = γ * rdtRepDensity H Φ β`. -/
theorem rdtWhittaker_eq_repDensity {E : Type*} [CommRing E] [StarRing E] [Fintype E]
    [DecidableEq E] {m r : ℕ} (γ : ℂ) {ψ : AddChar E ℂ} (hψ : ψ.IsPrimitive)
    (H : Matrix (Fin m) (Fin m) E) (Φ : Matrix (Fin m) (Fin r) E →₀ ℂ)
    (β : Matrix (Fin r) (Fin r) E) :
    rdtWhittaker ψ (rdtWeilSection γ ψ H Φ) β = γ * rdtRepDensity H Φ β := by
  rw [rdtWhittaker_eq_kernel_sum, rdtRepDensity]
  congr 1
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun X _ ↦ ?_
  rw [rdtFourierKernel_sub_eq_ite hψ (rdtMoment H X) β]
  by_cases hX : rdtMoment H X = β
  · simp [hX]
  · simp [hX]

/-- Siegel unipotent Fourier inversion reconstructing `F_Φ(Y)` from `Wh_β(F_Φ)`. -/
theorem rdtFourier_inversion_weil {E : Type*} [CommRing E] [StarRing E] [Fintype E] {m r : ℕ}
    (γ : ℂ) {ψ : AddChar E ℂ} (hψ : ψ.IsPrimitive) (H : Matrix (Fin m) (Fin m) E)
    (Φ : Matrix (Fin m) (Fin r) E →₀ ℂ) (Y : Matrix (Fin r) (Fin r) E) :
    (∑ β : Matrix (Fin r) (Fin r) E,
        rdtWhittaker ψ (rdtWeilSection γ ψ H Φ) β * ψ (Matrix.trace (β * Y))) =
      rdtWeilSection γ ψ H Φ Y := by
  classical
  have hrew : ∀ β : Matrix (Fin r) (Fin r) E,
      rdtWhittaker ψ (rdtWeilSection γ ψ H Φ) β * ψ (Matrix.trace (β * Y)) =
        ∑ X ∈ Φ.support,
          if rdtMoment H X = β then γ * (Φ X * ψ (Matrix.trace (β * Y))) else 0 := fun β ↦ by
    rw [rdtWhittaker_eq_repDensity γ hψ H Φ β, rdtRepDensity, Finset.mul_sum, Finset.sum_mul,
      Finset.sum_filter]
    refine Finset.sum_congr rfl fun X _ ↦ ?_
    by_cases hX : rdtMoment H X = β
    · simp [hX, mul_assoc]
    · simp [hX]
  simp_rw [hrew]
  rw [Finset.sum_comm]
  unfold rdtWeilSection
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun X _ ↦ by simp

/-- **Kudla–Sweet Theorem 4.4(2) (Unrepresented Whittaker Vanishing)**: if `β` is not represented
by `(V, H)`, then `Wh_β(F_Φ) = 0` identically for every Schwartz test packet `Φ`. -/
theorem rdtWhittaker_eq_zero_unrep {E : Type*} [CommRing E] [StarRing E] [Fintype E] {m r : ℕ}
    (γ : ℂ) {ψ : AddChar E ℂ} (hψ : ψ.IsPrimitive) {H : Matrix (Fin m) (Fin m) E}
    {β : Matrix (Fin r) (Fin r) E} (hunrep : ¬ IsRdtRepresented H β)
    (Φ : Matrix (Fin m) (Fin r) E →₀ ℂ) :
    rdtWhittaker ψ (rdtWeilSection γ ψ H Φ) β = 0 := by
  classical
  rw [rdtWhittaker_eq_repDensity γ hψ H Φ β, rdtRepDensity_eq_zero_unrep hunrep Φ, mul_zero]

/-- **Kudla–Sweet Theorem 4.4(3) (Strict Rank-Deficit Whittaker Vanishing)**: whenever
`m < rank(β)`, the Whittaker functional `Wh_β(F_Φ)` vanishes identically for all `Φ`. -/
theorem rdtWhittaker_rank_deficit {E : Type*} [Field E] [StarRing E] [Fintype E] {m r : ℕ}
    (γ : ℂ) {ψ : AddChar E ℂ} (hψ : ψ.IsPrimitive) (H : Matrix (Fin m) (Fin m) E)
    {β : Matrix (Fin r) (Fin r) E} (hrk : m < β.rank) (Φ : Matrix (Fin m) (Fin r) E →₀ ℂ) :
    rdtWhittaker ψ (rdtWeilSection γ ψ H Φ) β = 0 :=
  rdtWhittaker_eq_zero_unrep γ hψ (not_represented_of_rank_gt H hrk) Φ

/-- Non-genericity in the rank-deficit range `m < r`: every nonsingular Fourier coefficient
(`IsUnit β.det`) of `F_Φ ∈ R_r(V)` vanishes identically, and `1 ≤ m` forces `2 ≤ r`. -/
theorem rdtWhittaker_isUnit_deficit {E : Type*} [Field E] [StarRing E] [Fintype E] {m r : ℕ}
    (hm : 1 ≤ m) (hmr : m < r) (γ : ℂ) {ψ : AddChar E ℂ} (hψ : ψ.IsPrimitive)
    (H : Matrix (Fin m) (Fin m) E) {β : Matrix (Fin r) (Fin r) E} (hdet : IsUnit β.det)
    (Φ : Matrix (Fin m) (Fin r) E →₀ ℂ) :
    2 ≤ r ∧ rdtWhittaker ψ (rdtWeilSection γ ψ H Φ) β = 0 := by
  have hr2 : 2 ≤ r := by omega
  have hrk : m < β.rank := by
    rw [rank_eq_of_isUnit_det hdet]
    exact hmr
  exact ⟨hr2, rdtWhittaker_rank_deficit γ hψ H hrk Φ⟩

/-- Rank-truncated Siegel Fourier expansion supported on indices of rank `≤ min(m, r)`. -/
theorem rdtWeilSection_fourier_trunc {E : Type*} [Field E] [StarRing E] [Fintype E] {m r : ℕ}
    (γ : ℂ) {ψ : AddChar E ℂ} (hψ : ψ.IsPrimitive) (H : Matrix (Fin m) (Fin m) E)
    (Φ : Matrix (Fin m) (Fin r) E →₀ ℂ) (Y : Matrix (Fin r) (Fin r) E) :
    rdtWeilSection γ ψ H Φ Y =
      ∑ β ∈ Finset.univ.filter (fun β : Matrix (Fin r) (Fin r) E ↦ β.rank ≤ min m r),
        rdtWhittaker ψ (rdtWeilSection γ ψ H Φ) β * ψ (Matrix.trace (β * Y)) := by
  classical
  rw [← rdtFourier_inversion_weil γ hψ H Φ Y]
  symm
  refine Finset.sum_subset (Finset.filter_subset _ _) fun β _ hnot ↦ ?_
  have hnot_le : ¬ β.rank ≤ min m r := fun hle ↦
    hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ β, hle⟩)
  have hle_r : β.rank ≤ r := Matrix.rank_le_width β
  have hmgt : m < β.rank := by omega
  rw [rdtWhittaker_eq_zero_unrep γ hψ (not_represented_of_rank_gt H hmgt) Φ, zero_mul]

/-- The canonical rank-`k` target matrix `rdtRankTarget r k` is Hermitian. -/
theorem rdtRankTarget_isHermitian {E : Type*} [CommRing E] [StarRing E] (r k : ℕ) :
    (rdtRankTarget (E := E) r k).IsHermitian := by
  unfold rdtRankTarget Matrix.IsHermitian
  ext i j
  simp only [Matrix.conjTranspose_apply, Matrix.diagonal_apply]
  by_cases hij : i = j
  · subst hij
    by_cases hik : i.1 < k
    · simp [hik]
    · simp [hik]
  · simp [hij, Ne.symm hij]

/-- Exact matrix rank `(rdtRankTarget r k).rank = k` for every `k ≤ r` over a field `E`. -/
theorem rdtRankTarget_rank {E : Type*} [Field E] {r k : ℕ} (hk : k ≤ r) :
    (rdtRankTarget (E := E) r k).rank = k := by
  classical
  rw [rdtRankTarget, Matrix.rank_diagonal]
  have hcard : Fintype.card { j : Fin r // (if j.1 < k then (1 : E) else 0) ≠ 0 } =
      Fintype.card (Fin k) := by
    refine Fintype.card_congr
      { toFun := fun x ↦ ⟨x.1.1, by
          by_contra hlt
          exact x.2 (by simp [hlt])⟩
        invFun := fun y ↦ ⟨⟨y.1, Nat.lt_of_lt_of_le y.2 hk⟩, by simp [y.2]⟩
        left_inv := fun _ ↦ Subtype.ext (Fin.ext rfl)
        right_inv := fun _ ↦ Fin.ext rfl }
  rw [hcard, Fintype.card_fin]

/-- General diagonal moment identity on `rdtRankFrame m r k` for `k ≤ m`. -/
theorem rdtMoment_diag_rankFrame {E : Type*} [CommRing E] [StarRing E] {m r k : ℕ}
    (hkm : k ≤ m) (d : Fin m → E) :
    rdtMoment (Matrix.diagonal d) (rdtRankFrame m r k) =
      Matrix.diagonal (fun j : Fin r ↦
        if hj : j.1 < k then d ⟨j.1, Nat.lt_of_lt_of_le hj hkm⟩ else 0) := by
  ext i j
  simp only [rdtMoment, Matrix.mul_apply, Matrix.conjTranspose_apply, rdtRankFrame,
    Matrix.of_apply, Matrix.diagonal_apply]
  by_cases hij : i = j
  · subst hij
    by_cases hik : i.1 < k
    · let i_m : Fin m := ⟨i.1, Nat.lt_of_lt_of_le hik hkm⟩
      simp only [↓reduceIte, hik]
      rw [Finset.sum_eq_single i_m]
      · rw [Finset.sum_eq_single i_m]
        · simp [i_m]
        · exact fun a _ ha ↦ by simp [show a.1 ≠ i.1 from fun heq ↦ ha (Fin.ext heq)]
        · exact fun hm_abs ↦ absurd (Finset.mem_univ _) hm_abs
      · exact fun b _ hb ↦ by simp [show b.1 ≠ i.1 from fun heq ↦ hb (Fin.ext heq)]
      · exact fun hm_abs ↦ absurd (Finset.mem_univ _) hm_abs
    · simp only [↓reduceIte, hik]
      exact Finset.sum_eq_zero fun _ _ ↦ by simp
  · simp only [hij, ↓reduceIte]
    refine Finset.sum_eq_zero fun b _ ↦ ?_
    by_cases hbj : b.1 = j.1
    · simp [show b.1 ≠ i.1 from fun hbi ↦ hij (Fin.ext (hbi.symm.trans hbj))]
    · simp [hbj]

/-- For every `k ≤ m`, the identity form `I_m` maps `rdtRankFrame m r k` to `rdtRankTarget r k`. -/
theorem rdtMoment_one_rankFrame {E : Type*} [CommRing E] [StarRing E] {m r k : ℕ}
    (hkm : k ≤ m) :
    rdtMoment (1 : Matrix (Fin m) (Fin m) E) (rdtRankFrame m r k) = rdtRankTarget r k := by
  rw [← Matrix.diagonal_one, rdtMoment_diag_rankFrame hkm]
  rfl

/-- Every canonical target `rdtRankTarget r k` with `k ≤ min(m, r)` is represented by `I_m`. -/
theorem isRdtRepresented_rankTarget {E : Type*} [CommRing E] [StarRing E] {m r k : ℕ}
    (hk : k ≤ min m r) :
    IsRdtRepresented (1 : Matrix (Fin m) (Fin m) E) (rdtRankTarget r k) :=
  ⟨rdtRankFrame m r k, rdtMoment_one_rankFrame (hk.trans (Nat.min_le_left m r))⟩

/-- Point-mass nonvanishing for represented Fourier indices (`X₀† H X₀ = β` and `γ ≠ 0`). -/
theorem rdtWhittaker_single_rep {E : Type*} [Field E] [StarRing E] [Fintype E] {m r : ℕ}
    {γ : ℂ} (hγ : γ ≠ 0) {ψ : AddChar E ℂ} (hψ : ψ.IsPrimitive) (H : Matrix (Fin m) (Fin m) E)
    (X₀ : Matrix (Fin m) (Fin r) E) {β : Matrix (Fin r) (Fin r) E} (hX₀ : rdtMoment H X₀ = β) :
    β.rank ≤ min m r ∧ rdtWhittaker ψ (rdtWeilSection γ ψ H (Finsupp.single X₀ 1)) β = γ ∧
      rdtWhittaker ψ (rdtWeilSection γ ψ H (Finsupp.single X₀ 1)) β ≠ 0 := by
  classical
  subst hX₀
  have hval : rdtWhittaker ψ (rdtWeilSection γ ψ H (Finsupp.single X₀ 1)) (rdtMoment H X₀) = γ := by
    rw [rdtWhittaker_eq_repDensity γ hψ H (Finsupp.single X₀ 1) (rdtMoment H X₀),
      rdtRepDensity_single_eq, mul_one]
  exact ⟨rdtMoment_rank_le_min H X₀, hval, hval.symm ▸ hγ⟩

/-- **Kudla–Sweet Theorem 4.4(4) (Sharpness of the `min(m, r)` Rank Bound)**: for `H = I_m` and
every `k ≤ min(m, r)`, `β_k = rdtRankTarget r k` has rank `k` and `Wh_{β_k}(F_Φ) = γ ≠ 0`. -/
theorem rdtWhittaker_rankTarget_ne {E : Type*} [Field E] [StarRing E] [Fintype E] {m r k : ℕ}
    (hk : k ≤ min m r) {γ : ℂ} (hγ : γ ≠ 0) {ψ : AddChar E ℂ} (hψ : ψ.IsPrimitive) :
    (rdtRankTarget (E := E) r k).rank = k ∧
      rdtWhittaker ψ (rdtWeilSection γ ψ (1 : Matrix (Fin m) (Fin m) E)
        (Finsupp.single (rdtRankFrame m r k) 1)) (rdtRankTarget r k) = γ ∧
      rdtWhittaker ψ (rdtWeilSection γ ψ (1 : Matrix (Fin m) (Fin m) E)
        (Finsupp.single (rdtRankFrame m r k) 1)) (rdtRankTarget r k) ≠ 0 := by
  have hrep := rdtWhittaker_single_rep hγ hψ (1 : Matrix (Fin m) (Fin m) E) (rdtRankFrame m r k)
    (rdtMoment_one_rankFrame (hk.trans (Nat.min_le_left m r)))
  exact ⟨rdtRankTarget_rank (hk.trans (Nat.min_le_right m r)), hrep.2.1, hrep.2.2⟩

/-- Exact Kudla–Sweet rank threshold dichotomy on `H = I_m`: for `k ≤ r`, `rdtRankTarget r k`
supports a nonvanishing Siegel–Weil Whittaker functional if and only if `k ≤ m`. -/
theorem rdtRankTarget_whittaker_iff {E : Type*} [Field E] [StarRing E] [Fintype E] {m r k : ℕ}
    (hk : k ≤ r) {γ : ℂ} (hγ : γ ≠ 0) {ψ : AddChar E ℂ} (hψ : ψ.IsPrimitive) :
    (∃ Φ : Matrix (Fin m) (Fin r) E →₀ ℂ,
      rdtWhittaker ψ (rdtWeilSection γ ψ (1 : Matrix (Fin m) (Fin m) E) Φ)
        (rdtRankTarget r k) ≠ 0) ↔ k ≤ m := by
  refine ⟨?_, fun hkm ↦ ⟨Finsupp.single (rdtRankFrame m r k) 1,
    (rdtWhittaker_rankTarget_ne (Nat.le_min.mpr ⟨hkm, hk⟩) hγ hψ).2.2⟩⟩
  rintro ⟨Φ, hne⟩
  by_contra hgt
  have hmgt : m < (rdtRankTarget (E := E) r k).rank := by
    rw [rdtRankTarget_rank hk]
    omega
  exact hne (rdtWhittaker_eq_zero_unrep γ hψ
    (not_represented_of_rank_gt (1 : Matrix (Fin m) (Fin m) E) hmgt) Φ)

/-- Left `U(H)`-invariance of the Siegel–Weil Whittaker functional `Wh_β(F_Φ)`. -/
theorem rdtWhittaker_unitary_inv {E : Type*} [CommRing E] [StarRing E] [Fintype E] {m r : ℕ}
    (γ : ℂ) {ψ : AddChar E ℂ} (hψ : ψ.IsPrimitive) {H u : Matrix (Fin m) (Fin m) E}
    (hu : IsRdtUnitary H u) (Φ : Matrix (Fin m) (Fin r) E →₀ ℂ) (β : Matrix (Fin r) (Fin r) E) :
    rdtWhittaker ψ (rdtWeilSection γ ψ H (rdtUnitarySchwartz u hu.2 Φ)) β =
      rdtWhittaker ψ (rdtWeilSection γ ψ H Φ) β := by
  classical
  rw [rdtWhittaker_eq_repDensity γ hψ H (rdtUnitarySchwartz u hu.2 Φ) β,
    rdtWhittaker_eq_repDensity γ hψ H Φ β, rdtRepDensity_unitary_inv hu Φ β]

/-- Right `GL_r(E)` congruence covariance `Wh_{g† β g}(F_{g • Φ}) = Wh_β(F_Φ)`. -/
theorem rdtWhittaker_levi_covar {E : Type*} [CommRing E] [StarRing E] [Fintype E] {m r : ℕ}
    (γ : ℂ) {ψ : AddChar E ℂ} (hψ : ψ.IsPrimitive) (H : Matrix (Fin m) (Fin m) E)
    {g : Matrix (Fin r) (Fin r) E} (hg : IsUnit g.det)
    (Φ : Matrix (Fin m) (Fin r) E →₀ ℂ) (β : Matrix (Fin r) (Fin r) E) :
    rdtWhittaker ψ (rdtWeilSection γ ψ H (rdtLeviSchwartz g hg Φ))
      (g.conjTranspose * β * g) = rdtWhittaker ψ (rdtWeilSection γ ψ H Φ) β := by
  classical
  rw [rdtWhittaker_eq_repDensity γ hψ H (rdtLeviSchwartz g hg Φ) (g.conjTranspose * β * g),
    rdtWhittaker_eq_repDensity γ hψ H Φ β, rdtRepDensity_levi_covar H hg Φ β]

/-! ### Subsection 7: Paired Siegel–Hermitian Configurations and Ground Realizations -/

/-- Paired Hermitian configuration of an `m × m` Gram matrix `gram` and `r × r` `target`. -/
structure RdtSiegelPair (E : Type*) (m r : ℕ) where
  /-- Hermitian Gram matrix `H_V` on the `m`-dimensional theta source space. -/
  gram : Matrix (Fin m) (Fin m) E
  /-- Target `r × r` Hermitian Fourier coefficient matrix `β`. -/
  target : Matrix (Fin r) (Fin r) E

/-- Componentwise extensionality for `RdtSiegelPair`. -/
@[scoped ext]
theorem rdtSiegelPair_ext {E : Type*} {m r : ℕ} {S T : RdtSiegelPair E m r}
    (hg : S.gram = T.gram) (ht : S.target = T.target) : S = T := by
  cases S
  cases T
  congr

/-- Hermitian pair predicate (`2 ≤ m`, `2 ≤ r`, and both `gram` and `target` Hermitian). -/
def IsHermSiegelPair {E : Type*} [CommRing E] [StarRing E] {m r : ℕ}
    (S : RdtSiegelPair E m r) : Prop :=
  2 ≤ m ∧ 2 ≤ r ∧ S.gram.IsHermitian ∧ S.target.IsHermitian

/-- Nonsingular paired Siegel–Hermitian configuration (`IsHermSiegelPair` and `gram` unit det). -/
def IsNonsingSiegelPair {E : Type*} [CommRing E] [StarRing E] {m r : ℕ}
    (S : RdtSiegelPair E m r) : Prop := IsHermSiegelPair S ∧ IsUnit S.gram.det

/-- Rank-deficit paired configuration where `target` has matrix rank strictly exceeding `m`. -/
def IsDeficitSiegelPair {E : Type*} [Field E] [StarRing E] {m r : ℕ}
    (S : RdtSiegelPair E m r) : Prop := IsNonsingSiegelPair S ∧ m < S.target.rank

/-- Represented paired configuration where `target` lies in the image of `rdtMoment S.gram`. -/
def IsRepSiegelPair {E : Type*} [CommRing E] [StarRing E] {m r : ℕ}
    (S : RdtSiegelPair E m r) : Prop := IsNonsingSiegelPair S ∧ IsRdtRepresented S.gram S.target

/-- Mutual exclusion between `IsDeficitSiegelPair` and `IsRepSiegelPair`. -/
theorem not_rep_of_deficitPair {E : Type*} [Field E] [StarRing E] {m r : ℕ}
    {S : RdtSiegelPair E m r} (hS : IsDeficitSiegelPair S) : ¬ IsRepSiegelPair S :=
  fun hrep ↦ not_represented_of_rank_gt S.gram hS.2 hrep.2

/-- Identical Whittaker vanishing for every `IsDeficitSiegelPair` under a primitive character. -/
theorem pair_whittaker_eq_zero {E : Type*} [Field E] [StarRing E] [Fintype E] {m r : ℕ}
    {S : RdtSiegelPair E m r} (hS : IsDeficitSiegelPair S) (γ : ℂ) {ψ : AddChar E ℂ}
    (hψ : ψ.IsPrimitive) (Φ : Matrix (Fin m) (Fin r) E →₀ ℂ) :
    rdtWhittaker ψ (rdtWeilSection γ ψ S.gram Φ) S.target = 0 :=
  rdtWhittaker_rank_deficit γ hψ S.gram hS.2 Φ

/-- Rank upper bound `S.target.rank ≤ min(m, r)` for every `IsRepSiegelPair`. -/
theorem pair_rank_le_of_rep {E : Type*} [Field E] [StarRing E] {m r : ℕ}
    {S : RdtSiegelPair E m r} (hS : IsRepSiegelPair S) : S.target.rank ≤ min m r :=
  rank_le_min_of_represented hS.2

/-- Ground producer 1 for `RdtSiegelPair`: rank-deficit pair over `ZMod 3` (`m=2, r=3`). -/
def rdtPairDeficitZ3 : RdtSiegelPair (ZMod 3) 2 3 :=
  ⟨Matrix.diagonal ![1, 2], Matrix.diagonal ![1, 2, 1]⟩

/-- Explicit `3 × 4` witnessing frame over `ZMod 5` representing `diag(1, 2, 0, 0)`. -/
def rdtFrameRankTwoZ5 : Matrix (Fin 3) (Fin 4) (ZMod 5) := rdtRankFrame 3 4 2

/-- Explicit point-mass Schwartz packet supported at `rdtFrameRankTwoZ5`. -/
def rdtPacketRankTwoZ5 : Matrix (Fin 3) (Fin 4) (ZMod 5) →₀ ℂ :=
  Finsupp.single rdtFrameRankTwoZ5 1

/-- Ground producer 2 for `RdtSiegelPair`: represented rank-`2` pair over `ZMod 5` (`m=3, r=4`). -/
def rdtPairRankTwoZ5 : RdtSiegelPair (ZMod 5) 3 4 :=
  ⟨Matrix.diagonal ![1, 2, 4], Matrix.diagonal ![1, 2, 0, 0]⟩

/-- Explicit `4 × 2` witnessing frame over `ZMod 7` representing `diag(1, 2)`. -/
def rdtFrameStableZ7 : Matrix (Fin 4) (Fin 2) (ZMod 7) := rdtRankFrame 4 2 2

/-- Explicit point-mass Schwartz packet supported at `rdtFrameStableZ7`. -/
def rdtPacketStableZ7 : Matrix (Fin 4) (Fin 2) (ZMod 7) →₀ ℂ :=
  Finsupp.single rdtFrameStableZ7 1

/-- Ground producer 3 for `RdtSiegelPair`: stable full-rank pair over `ZMod 7` (`m=4, r=2`). -/
def rdtPairStableZ7 : RdtSiegelPair (ZMod 7) 4 2 :=
  ⟨Matrix.diagonal ![1, 2, 3, 4], Matrix.diagonal ![1, 2]⟩

/-- Explicit `3 × 3` complex Hermitian matrix with non-real off-diagonal entry `i`. -/
def rdtTargetComplexThree : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of ![![1, Complex.I, 0], ![-Complex.I, 2, 0], ![0, 0, 3]]

private theorem zmod_diagonal_isHerm {q n : ℕ} (d : Fin n → ZMod q) :
    (Matrix.diagonal d).IsHermitian := by
  unfold Matrix.IsHermitian
  ext i j
  by_cases hij : i = j
  · subst hij
    simp only [Matrix.conjTranspose_apply, Matrix.diagonal_apply, ↓reduceIte]
    rfl
  · simp [hij, Ne.symm hij]

/-- Standalone producer theorem verifying `IsHermSiegelPair` on `rdtPairDeficitZ3`. -/
theorem isHerm_pairDeficitZ3 : IsHermSiegelPair rdtPairDeficitZ3 :=
  ⟨by decide, by decide, zmod_diagonal_isHerm _, zmod_diagonal_isHerm _⟩

/-- Standalone producer theorem verifying `IsNonsingSiegelPair` on `rdtPairDeficitZ3`. -/
theorem isNonsing_pairDeficitZ3 : IsNonsingSiegelPair rdtPairDeficitZ3 := by
  refine ⟨isHerm_pairDeficitZ3, Ne.isUnit ?_⟩
  rw [rdtPairDeficitZ3, Matrix.det_diagonal]
  decide

/-- Standalone producer theorem verifying `IsDeficitSiegelPair` on `rdtPairDeficitZ3`. -/
theorem isDeficit_pairZ3 : IsDeficitSiegelPair rdtPairDeficitZ3 := by
  have ht_det : IsUnit rdtPairDeficitZ3.target.det := by
    apply Ne.isUnit
    rw [rdtPairDeficitZ3, Matrix.det_diagonal]
    decide
  refine ⟨isNonsing_pairDeficitZ3, ?_⟩
  rw [rank_eq_of_isUnit_det ht_det]
  decide

/-- Closed ground verification of rank-deficit vanishing for `rdtPairDeficitZ3` (`m=2 < 3`). -/
theorem rdtDeficitZ3_ground :
    IsDeficitSiegelPair rdtPairDeficitZ3 ∧ rdtPairDeficitZ3.target.rank = 3 ∧
      ¬ IsRdtRepresented rdtPairDeficitZ3.gram rdtPairDeficitZ3.target ∧
      ∀ Φ : Matrix (Fin 2) (Fin 3) (ZMod 3) →₀ ℂ,
        rdtWhittaker (rdtModChar 3)
          (rdtWeilSection 1 (rdtModChar 3) rdtPairDeficitZ3.gram Φ)
          rdtPairDeficitZ3.target = 0 := by
  have ht_det : IsUnit rdtPairDeficitZ3.target.det := by
    apply Ne.isUnit
    rw [rdtPairDeficitZ3, Matrix.det_diagonal]
    decide
  exact ⟨isDeficit_pairZ3, rank_eq_of_isUnit_det ht_det,
    not_represented_of_rank_gt rdtPairDeficitZ3.gram isDeficit_pairZ3.2, fun Φ ↦
    pair_whittaker_eq_zero isDeficit_pairZ3 1 (rdtModChar_isPrimitive (by decide)).1 Φ⟩

/-- Standalone producer theorem verifying `IsRepSiegelPair` on `rdtPairRankTwoZ5`. -/
theorem isRep_pairRankTwoZ5 : IsRepSiegelPair rdtPairRankTwoZ5 := by
  have hval : IsHermSiegelPair rdtPairRankTwoZ5 :=
    ⟨by decide, by decide, zmod_diagonal_isHerm _, zmod_diagonal_isHerm _⟩
  have hnonsing : IsNonsingSiegelPair rdtPairRankTwoZ5 := by
    refine ⟨hval, Ne.isUnit ?_⟩
    rw [rdtPairRankTwoZ5, Matrix.det_diagonal]
    decide
  refine ⟨hnonsing, ⟨rdtFrameRankTwoZ5, ?_⟩⟩
  rw [rdtPairRankTwoZ5, rdtFrameRankTwoZ5, rdtMoment_diag_rankFrame (by decide)]
  congr 1
  decide

/-- Closed ground verification of represented rank-`2` matching for `rdtPairRankTwoZ5`. -/
theorem rdtRankTwoZ5_ground :
    IsRepSiegelPair rdtPairRankTwoZ5 ∧ rdtPairRankTwoZ5.target.rank = 2 ∧
      rdtMoment rdtPairRankTwoZ5.gram rdtFrameRankTwoZ5 = rdtPairRankTwoZ5.target ∧
      rdtWhittaker (rdtModChar 5)
        (rdtWeilSection Complex.I (rdtModChar 5) rdtPairRankTwoZ5.gram rdtPacketRankTwoZ5)
        rdtPairRankTwoZ5.target = Complex.I := by
  have hmom : rdtMoment rdtPairRankTwoZ5.gram rdtFrameRankTwoZ5 = rdtPairRankTwoZ5.target := by
    rw [rdtPairRankTwoZ5, rdtFrameRankTwoZ5, rdtMoment_diag_rankFrame (by decide)]
    congr 1
    decide
  have hrk : rdtPairRankTwoZ5.target.rank = 2 := by
    rw [rdtPairRankTwoZ5, Matrix.rank_diagonal]
    decide
  have hwh : rdtWhittaker (rdtModChar 5)
      (rdtWeilSection Complex.I (rdtModChar 5) rdtPairRankTwoZ5.gram rdtPacketRankTwoZ5)
      rdtPairRankTwoZ5.target = Complex.I := by
    rw [rdtWhittaker_eq_repDensity Complex.I (rdtModChar_isPrimitive (by decide)).1,
      ← hmom, rdtPacketRankTwoZ5, rdtRepDensity_single_eq, mul_one]
  exact ⟨isRep_pairRankTwoZ5, hrk, hmom, hwh⟩

/-- Closed ground verification of stable full-rank matching for `rdtPairStableZ7`. -/
theorem rdtStableZ7_ground :
    IsRepSiegelPair rdtPairStableZ7 ∧ rdtPairStableZ7.target.rank = 2 ∧
      rdtMoment rdtPairStableZ7.gram rdtFrameStableZ7 = rdtPairStableZ7.target ∧
      rdtWhittaker (rdtModChar 7)
        (rdtWeilSection (-1) (rdtModChar 7) rdtPairStableZ7.gram rdtPacketStableZ7)
        rdtPairStableZ7.target = -1 := by
  have hval : IsHermSiegelPair rdtPairStableZ7 :=
    ⟨by decide, by decide, zmod_diagonal_isHerm _, zmod_diagonal_isHerm _⟩
  have hnonsing : IsNonsingSiegelPair rdtPairStableZ7 := by
    refine ⟨hval, Ne.isUnit ?_⟩
    rw [rdtPairStableZ7, Matrix.det_diagonal]
    decide
  have hmom : rdtMoment rdtPairStableZ7.gram rdtFrameStableZ7 = rdtPairStableZ7.target := by
    rw [rdtPairStableZ7, rdtFrameStableZ7, rdtMoment_diag_rankFrame (by decide)]
    congr 1
    decide
  have ht_det : IsUnit rdtPairStableZ7.target.det := by
    apply Ne.isUnit
    rw [rdtPairStableZ7, Matrix.det_diagonal]
    decide
  have hrk : rdtPairStableZ7.target.rank = 2 := rank_eq_of_isUnit_det ht_det
  have hwh : rdtWhittaker (rdtModChar 7)
      (rdtWeilSection (-1) (rdtModChar 7) rdtPairStableZ7.gram rdtPacketStableZ7)
      rdtPairStableZ7.target = -1 := by
    rw [rdtWhittaker_eq_repDensity (-1) (rdtModChar_isPrimitive (by decide)).1,
      ← hmom, rdtPacketStableZ7, rdtRepDensity_single_eq, mul_one]
  exact ⟨⟨hnonsing, ⟨rdtFrameStableZ7, hmom⟩⟩, hrk, hmom, hwh⟩

/-- Closed ground verification at rank-deficit `(m = 2, r = 3)` over the infinite field `ℚ`. -/
theorem rdtMinimalDeficit_ground :
    (1 : Matrix (Fin 3) (Fin 3) ℚ).rank = 3 ∧
      ¬ IsRdtRepresented (1 : Matrix (Fin 2) (Fin 2) ℚ) (1 : Matrix (Fin 3) (Fin 3) ℚ) ∧
      ∀ Φ : Matrix (Fin 2) (Fin 3) ℚ →₀ ℂ,
        rdtRepDensity (1 : Matrix (Fin 2) (Fin 2) ℚ) Φ (1 : Matrix (Fin 3) (Fin 3) ℚ) = 0 := by
  have hrk : (1 : Matrix (Fin 3) (Fin 3) ℚ).rank = 3 := by
    rw [Matrix.rank_one, Fintype.card_fin]
  have hgt : 2 < (1 : Matrix (Fin 3) (Fin 3) ℚ).rank := by omega
  exact ⟨hrk, not_represented_of_rank_gt _ hgt, fun Φ ↦ rdtRepDensity_rank_deficit _ hgt Φ⟩

/-- Closed ground verification over `ℂ` with complex conjugation on `rdtTargetComplexThree`. -/
theorem rdtComplexHerm_ground :
    rdtTargetComplexThree.IsHermitian ∧ rdtTargetComplexThree 0 1 = Complex.I ∧
      rdtTargetComplexThree.rank = 3 ∧
      ¬ IsRdtRepresented (1 : Matrix (Fin 2) (Fin 2) ℂ) rdtTargetComplexThree := by
  have hherm : rdtTargetComplexThree.IsHermitian := by
    ext i j
    fin_cases i
    · fin_cases j
      · simp [rdtTargetComplexThree]
      · simp [rdtTargetComplexThree]
      · simp [rdtTargetComplexThree]
    · fin_cases j
      · simp [rdtTargetComplexThree]
      · simp [rdtTargetComplexThree]
      · simp [rdtTargetComplexThree]
    · fin_cases j
      · simp [rdtTargetComplexThree]
      · simp [rdtTargetComplexThree]
      · simp [rdtTargetComplexThree]
  have hdet : rdtTargetComplexThree.det = 3 := by
    rw [Matrix.det_fin_three]
    simp only [rdtTargetComplexThree, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring_nf
    rw [Complex.I_sq]
    norm_num
  have hunit : IsUnit rdtTargetComplexThree.det := hdet ▸ Ne.isUnit (by norm_num)
  have hrk : rdtTargetComplexThree.rank = 3 := rank_eq_of_isUnit_det hunit
  have hgt : 2 < rdtTargetComplexThree.rank := by omega
  exact ⟨hherm, by simp [rdtTargetComplexThree], hrk, not_represented_of_rank_gt _ hgt⟩

end

end PadicGroups.RankDeficitTheta
