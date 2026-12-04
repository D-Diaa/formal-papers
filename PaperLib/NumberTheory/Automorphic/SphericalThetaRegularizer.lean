module

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Central Differential and Spherical Hecke Theta Regularizers

Algebraic and analytic foundations for central enveloping differential regularizers and unramified
spherical Hecke regularizing operators attached to unitary dual pairs `(U(r, r), U(V))` over a
quadratic extension of characteristic-zero fields (`r ≥ 2`, `m = dim_E V ≥ 2`), following
S. S. Kudla and S. Rallis (1994), *A regularized Siegel-Weil formula: the first term identity*,
Ann. of Math. (2) **140**, 1-80, Propositions 5.1.2 and 5.2.1, together with A. Ichino (2001),
*On the regularized Siegel-Weil formula*, J. Reine Angew. Math. **539**, 201-234, Section 1 and
Proposition 1.3:

1. **Unitary Dual Pair Ranks and Siegel Principal Series Parameters**:
   Relative split rank `unitarySplitRank p q = min p q`, absolute rank `unitaryAbsRank p q = p + q`,
   Hermitian Siegel unipotent dimension `siegelUnipDim r = r ^ 2`, Siegel half-sum shift
   `siegelRho F r = r / 2`, the Kudla-Rallis Weil point `weilPoint F r m = (m - r) / 2`, and
   normalized boundary constant-term exponents `boundaryExp F r j = (j - r) / 2`, together with
   characteristic-zero injectivity and exact Weyl-reflection collision characterizations
   `weilPoint F r m = -boundaryExp F r j ↔ j + m = 2 * r`.
2. **Boundary Rank Spectra and Harish-Chandra Central Polynomial Regularizers**:
   Full Siegel boundary ranks `boundaryRanks r m`, Weyl-non-resonant admissible ranks
   `admBoundaryRanks r m`, characteristic-zero exponent spectra `boundaryExps F r m` and
   `admBoundaryExps F r m`, Weyl-even central polynomials
   `regPoly B = ∏ a ∈ B, (X ^ 2 - C (a ^ 2))`,
   monicity, degree `2 * B.card`, Weyl parity, exact nonvanishing criterion, unconditional
   nonvanishing of `krRegPoly F r m` at `weilPoint F r m`, and exact characterization
   `r < m ∧ m ≤ 2 * r` of intermediate-range Weyl resonance on `fullBoundaryPoly F r m`.
3. **Infinitesimal Siegel Levi Differential Operators and Mode Annihilation**:
   Positive multiplicative Siegel Levi norms `IsSiegelLeviNorm`, Weyl group-inversion law on
   Levi character modes `(detNorm g : ℂ) ^ s`, the genuine calculus radial Euler operator
   `leviEulerOp a f g = deriv (fun t : ℝ ↦ f (a t * g)) 1`, iterated powers `leviEulerPow`,
   polynomial differential operators `leviPolyOp`, complete annihilation of boundary mode sums,
   and exact scalar isolation of principal-series eigenmodes.
4. **Ichino Unramified Spherical Hecke Regularizers at a Finite Place (`1 < q`)**:
   Real and complex Satake multipliers `heckeSymSumR`, `heckeFactorR`, `heckeRegR`, `heckeFactorC`,
   and `heckeRegC`, strict monotonicity of `t ↦ q ^ t + q ^ (-t)` on `[0, ∞)` for `1 < q`, exact
   real nonvanishing criterion `|s| ≠ |α|`, and `ℂ`-linear Satake difference endomorphisms
   `heckeRegEnd` annihilating radial boundary modes `k ↦ q ^ (k * β)` on `ℤ`.
5. **Admissibility Predicates, Concrete Ground Ranks, and Sharpness**:
   Axiomatic predicates `IsAdmissibleRegPoly` and `IsSphericalHeckeReg`, closed regularizers at
   `(r, m) ∈ {(2, 6), (2, 2), (3, 8), (4, 10), (2, 3)}` and primes `q ∈ {3, 5}` with exact
   Weil-point evaluations, and sharpness obstructions under intermediate-range Weyl resonance,
   omitted boundary exponents, or degenerate base `q ≤ 1`.
-/

@[expose] public section

noncomputable section

open Polynomial

namespace NumberTheory.Automorphic.SphericalThetaRegularizer

/-! ### 1. Unitary Dual Pair Ranks and Siegel Principal Series Parameters -/

/-- Relative split rank `min p q` of a signature-`(p, q)` unitary group. -/
def unitarySplitRank (p q : ℕ) : ℕ :=
  min p q

/-- Absolute rank `p + q` of a signature-`(p, q)` unitary group. -/
def unitaryAbsRank (p q : ℕ) : ℕ :=
  p + q

/-- Base-field dimension `r ^ 2` of the Hermitian Siegel unipotent radical of `U(r, r)`. -/
def siegelUnipDim (r : ℕ) : ℕ :=
  r ^ 2

/-- On quasi-split `U(r, r)`, the relative split rank equals `r`. -/
@[scoped simp] theorem unitarySplitRank_self (r : ℕ) :
    unitarySplitRank r r = r :=
  min_self r

/-- On quasi-split `U(r, r)`, the absolute rank equals `2 * r`. -/
@[scoped simp] theorem unitaryAbsRank_self (r : ℕ) :
    unitaryAbsRank r r = 2 * r := by
  dsimp [unitaryAbsRank]
  omega

/-- The relative split rank never exceeds the absolute rank. -/
theorem unitarySplitRank_le_abs (p q : ℕ) :
    unitarySplitRank p q ≤ unitaryAbsRank p q := by
  dsimp [unitarySplitRank, unitaryAbsRank]
  omega

/-- Twice the relative split rank never exceeds the absolute rank `p + q`. -/
theorem two_mul_splitRank_le_abs (p q : ℕ) :
    2 * unitarySplitRank p q ≤ unitaryAbsRank p q := by
  dsimp [unitarySplitRank, unitaryAbsRank]
  omega

/-- Twice the relative split rank equals the absolute rank if and only if `p = q`. -/
theorem two_mul_splitRank_eq_abs_iff (p q : ℕ) :
    2 * unitarySplitRank p q = unitaryAbsRank p q ↔ p = q := by
  dsimp [unitarySplitRank, unitaryAbsRank]
  omega

/-- Diagonal and off-diagonal dimension identity `r + r * (r - 1) = r ^ 2` for `r ≥ 1`. -/
theorem hermitianUnip_dim_eq {r : ℕ} (hr : 1 ≤ r) :
    r + r * (r - 1) = siegelUnipDim r := by
  dsimp [siegelUnipDim]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hr
  simp only [Nat.add_sub_cancel_left]
  ring

/-- Siegel half-determinant shift `ρ_F(r) = (r : F) / 2` of `U(r, r)` over a characteristic-zero
field `F`. -/
def siegelRho (F : Type*) [Field F] [CharZero F] (r : ℕ) : F :=
  (r : F) / ((Units.mk0 (2 : F) two_ne_zero : Fˣ) : F)

/-- Unfolding formula for `siegelRho F r`. -/
theorem siegelRho_apply (F : Type*) [Field F] [CharZero F] (r : ℕ) :
    siegelRho F r = (r : F) / 2 :=
  rfl

/-- Kudla-Rallis Weil point `s_{0, F}(r, m) = ((m : F) - (r : F)) / 2` over a characteristic-zero
field `F` for `dim_E V = m`. -/
def weilPoint (F : Type*) [Field F] [CharZero F] (r m : ℕ) : F :=
  ((m : F) - (r : F)) / ((Units.mk0 (2 : F) two_ne_zero : Fˣ) : F)

/-- Unfolding formula for `weilPoint F r m`. -/
theorem weilPoint_apply (F : Type*) [Field F] [CharZero F] (r m : ℕ) :
    weilPoint F r m = ((m : F) - (r : F)) / 2 :=
  rfl

/-- Normalized Siegel boundary constant-term exponent `α_F(r, j) = ((j : F) - (r : F)) / 2` over a
characteristic-zero field `F`. -/
def boundaryExp (F : Type*) [Field F] [CharZero F] (r j : ℕ) : F :=
  ((j : F) - (r : F)) / ((Units.mk0 (2 : F) two_ne_zero : Fˣ) : F)

/-- Unfolding formula for `boundaryExp F r j`. -/
theorem boundaryExp_apply (F : Type*) [Field F] [CharZero F] (r j : ℕ) :
    boundaryExp F r j = ((j : F) - (r : F)) / 2 :=
  rfl

/-- Adding the Siegel shift `ρ_F(r)` to `s_{0, F}(r, m)` recovers the Weil exponent `m / 2`. -/
theorem weilPoint_add_siegelRho (F : Type*) [Field F] [CharZero F] (r m : ℕ) :
    weilPoint F r m + siegelRho F r = (m : F) / 2 := by
  rw [weilPoint_apply, siegelRho_apply]
  ring

/-- At self-dual dimension `m = r`, the Kudla-Rallis Weil point vanishes. -/
@[scoped simp] theorem weilPoint_self (F : Type*) [Field F] [CharZero F] (r : ℕ) :
    weilPoint F r r = 0 := by
  rw [weilPoint_apply]
  ring

/-- The rank-`0` boundary exponent equals `-siegelRho F r`. -/
@[scoped simp] theorem boundaryExp_zero (F : Type*) [Field F] [CharZero F] (r : ℕ) :
    boundaryExp F r 0 = -siegelRho F r := by
  rw [boundaryExp_apply, siegelRho_apply]
  ring

/-- At the critical Weil boundary `m = 2 * r`, `weilPoint F r (2 * r) = siegelRho F r`. -/
theorem weilPoint_two_mul (F : Type*) [Field F] [CharZero F] (r : ℕ) :
    weilPoint F r (2 * r) = siegelRho F r := by
  rw [weilPoint_apply, siegelRho_apply]
  push_cast
  ring

/-- When `r ≤ m` and `m - r` is even, `weilPoint F r m` equals `((m - r) / 2 : ℕ)` in `F`. -/
theorem weilPoint_eq_natCast_half (F : Type*) [Field F] [CharZero F] {r m : ℕ}
    (hle : r ≤ m) (hev : Even (m - r)) :
    weilPoint F r m = (((m - r) / 2 : ℕ) : F) := by
  dsimp [weilPoint]
  obtain ⟨k, hk⟩ := hev
  have hmr : m = r + 2 * k := by omega
  have hdiv : (m - r) / 2 = k := by omega
  rw [hdiv, hmr]
  push_cast
  have h2 : (2 : F) ≠ 0 := two_ne_zero
  field_simp [h2]
  ring

/-- Over a characteristic-zero field, `j ↦ boundaryExp F r j` is injective. -/
theorem boundaryExp_inj {F : Type*} [Field F] [CharZero F] (r : ℕ) {j₁ j₂ : ℕ} :
    boundaryExp F r j₁ = boundaryExp F r j₂ ↔ j₁ = j₂ := by
  dsimp [boundaryExp]
  have h2 : (2 : F) ≠ 0 := two_ne_zero
  constructor
  · intro h
    have hmul : ((j₁ : F) - (r : F)) = ((j₂ : F) - (r : F)) := by
      have h' := congrArg (fun x : F ↦ 2 * x) h
      field_simp [h2] at h'
      exact h'
    have hcast : (j₁ : F) = (j₂ : F) := sub_left_inj.mp hmul
    exact Nat.cast_inj.mp hcast
  · rintro rfl
    rfl

/-- Direct collision `weilPoint F r m = boundaryExp F r j` holds iff `m = j`. -/
theorem weilPoint_eq_boundaryExp_iff {F : Type*} [Field F] [CharZero F] (r m j : ℕ) :
    weilPoint F r m = boundaryExp F r j ↔ m = j :=
  boundaryExp_inj r

/-- Weyl-reflected collision `weilPoint F r m = -boundaryExp F r j` holds iff `j + m = 2 * r`. -/
theorem weilPoint_eq_neg_bExp_iff {F : Type*} [Field F] [CharZero F] (r m j : ℕ) :
    weilPoint F r m = -boundaryExp F r j ↔ j + m = 2 * r := by
  dsimp [weilPoint, boundaryExp]
  have h2 : (2 : F) ≠ 0 := two_ne_zero
  constructor
  · intro h
    have hmul : (m : F) - (r : F) = -((j : F) - (r : F)) := by
      have h' := congrArg (fun x : F ↦ 2 * x) h
      field_simp [h2] at h'
      linear_combination h'
    have hsum : ((j + m : ℕ) : F) = ((2 * r : ℕ) : F) := by
      push_cast
      linear_combination hmul
    exact Nat.cast_inj.mp hsum
  · intro h
    have hcast : ((j + m : ℕ) : F) = ((2 * r : ℕ) : F) := congrArg Nat.cast h
    push_cast at hcast
    field_simp [h2]
    linear_combination hcast

/-- Weil convergence inequality `siegelRho ℝ r < weilPoint ℝ r m` holds iff `2 * r < m`. -/
theorem siegelRho_lt_weilPoint_iff {r m : ℕ} :
    siegelRho ℝ r < weilPoint ℝ r m ↔ 2 * r < m := by
  dsimp [siegelRho, weilPoint]
  constructor
  · intro h
    have hcast : (2 * (r : ℝ)) < (m : ℝ) := by linarith
    exact_mod_cast hcast
  · intro h
    have hcast : (2 * (r : ℝ)) < (m : ℝ) := by exact_mod_cast h
    linarith

/-- The real Weil point `weilPoint ℝ r m` is strictly negative iff `m < r`. -/
theorem weilPoint_neg_iff {r m : ℕ} :
    weilPoint ℝ r m < 0 ↔ m < r := by
  dsimp [weilPoint]
  constructor
  · intro h
    have hcast : (m : ℝ) < (r : ℝ) := by linarith
    exact_mod_cast hcast
  · intro h
    have hcast : (m : ℝ) < (r : ℝ) := by exact_mod_cast h
    linarith

/-- Embedding the real Weil point into `ℂ` recovers `weilPoint ℂ r m`. -/
@[scoped simp] theorem ofReal_weilPoint (r m : ℕ) :
    ((weilPoint ℝ r m : ℝ) : ℂ) = weilPoint ℂ r m := by
  dsimp [weilPoint]
  push_cast
  rfl

/-- Embedding a real boundary exponent into `ℂ` recovers `boundaryExp ℂ r j`. -/
@[scoped simp] theorem ofReal_boundaryExp (r j : ℕ) :
    ((boundaryExp ℝ r j : ℝ) : ℂ) = boundaryExp ℂ r j := by
  dsimp [boundaryExp]
  push_cast
  rfl

/-! ### 2. Boundary Constant-Term Spectra and Central Polynomial Regularizers -/

/-- Full Siegel boundary orbit rank set `{j < r | j ≤ m ∧ j ≠ m}` (Kudla-Rallis Prop. 5.1.2). -/
def boundaryRanks (r m : ℕ) : Finset ℕ :=
  (Finset.range r).filter (fun j ↦ j ≤ m ∧ j ≠ m)

/-- Admissible (Weyl-non-resonant) boundary rank set `{j ∈ boundaryRanks r m | j + m ≠ 2 * r}`. -/
def admBoundaryRanks (r m : ℕ) : Finset ℕ :=
  (boundaryRanks r m).filter (fun j ↦ j + m ≠ 2 * r)

/-- Membership criterion for `boundaryRanks r m`. -/
@[scoped simp] theorem mem_boundaryRanks {r m j : ℕ} :
    j ∈ boundaryRanks r m ↔ j < r ∧ j ≤ m ∧ j ≠ m := by
  simp [boundaryRanks]

/-- For `2 ≤ r`, `j ∈ boundaryRanks r m` iff `j ≤ min (r - 1) m ∧ j ≠ m`. -/
theorem mem_boundaryRanks_min_iff {r m j : ℕ} (hr : 2 ≤ r) :
    j ∈ boundaryRanks r m ↔ j ≤ min (r - 1) m ∧ j ≠ m := by
  rw [mem_boundaryRanks, le_min_iff]
  omega

/-- When `r ≤ m`, every `j < r` lies strictly below `m`, so `boundaryRanks r m = Finset.range r`. -/
theorem boundaryRanks_eq_range_of_le {r m : ℕ} (hrm : r ≤ m) :
    boundaryRanks r m = Finset.range r := by
  ext j
  rw [mem_boundaryRanks, Finset.mem_range]
  omega

/-- When `m < r`, `boundaryRanks r m` coincides with `Finset.range m`. -/
theorem boundaryRanks_eq_range_of_lt {r m : ℕ} (hmr : m < r) :
    boundaryRanks r m = Finset.range m := by
  ext j
  rw [mem_boundaryRanks, Finset.mem_range]
  omega

/-- Membership criterion for `admBoundaryRanks r m`. -/
@[scoped simp] theorem mem_admBoundaryRanks {r m j : ℕ} :
    j ∈ admBoundaryRanks r m ↔ j ∈ boundaryRanks r m ∧ j + m ≠ 2 * r := by
  simp [admBoundaryRanks]

/-- In Weil's convergence range `2 * r < m`, no boundary rank collides under Weyl reflection. -/
theorem admBoundaryRanks_eq_of_gt {r m : ℕ} (hconv : 2 * r < m) :
    admBoundaryRanks r m = boundaryRanks r m := by
  ext j
  rw [mem_admBoundaryRanks, mem_boundaryRanks]
  omega

/-- In the complementary small-dimension range `m ≤ r`, no boundary rank collides either. -/
theorem admBoundaryRanks_eq_of_le {r m : ℕ} (hle : m ≤ r) :
    admBoundaryRanks r m = boundaryRanks r m := by
  ext j
  rw [mem_admBoundaryRanks, mem_boundaryRanks]
  omega

/-- A Weyl-reflected resonant rank `j + m = 2 * r` occurs in `boundaryRanks r m` iff
`r < m ∧ m ≤ 2 * r`. -/
theorem exists_collision_rank_iff (r m : ℕ) :
    (∃ j ∈ boundaryRanks r m, j + m = 2 * r) ↔ r < m ∧ m ≤ 2 * r := by
  constructor
  · rintro ⟨j, hj, hsum⟩
    rw [mem_boundaryRanks] at hj
    omega
  · rintro ⟨hgt, hle⟩
    refine ⟨2 * r - m, ?_, ?_⟩
    · rw [mem_boundaryRanks]
      omega
    · omega

/-- Canonical injection `j ↦ boundaryExp F r j` into a characteristic-zero field `F`. -/
def boundaryExpEmb (F : Type*) [Field F] [CharZero F] (r : ℕ) : ℕ ↪ F :=
  ⟨boundaryExp F r, fun j₁ j₂ h ↦ (boundaryExp_inj (j₁ := j₁) (j₂ := j₂) r).mp h⟩

/-- Full finite set of normalized boundary exponents `α_F(r, j)` for `j ∈ boundaryRanks r m`. -/
def boundaryExps (F : Type*) [Field F] [CharZero F] (r m : ℕ) : Finset F :=
  (boundaryRanks r m).map (boundaryExpEmb F r)

/-- Admissible Weyl-non-resonant set of boundary exponents for `j ∈ admBoundaryRanks r m`. -/
def admBoundaryExps (F : Type*) [Field F] [CharZero F] (r m : ℕ) : Finset F :=
  (admBoundaryRanks r m).map (boundaryExpEmb F r)

/-- Membership in `boundaryExps F r m` via the canonical embedding `boundaryExpEmb F r`. -/
@[scoped simp] theorem mem_boundaryExps_iff {F : Type*} [Field F] [CharZero F]
    {r m : ℕ} {a : F} :
    a ∈ boundaryExps F r m ↔ ∃ j ∈ boundaryRanks r m, boundaryExpEmb F r j = a :=
  Finset.mem_map

/-- `boundaryExps F r m` has the same cardinality as `boundaryRanks r m`. -/
@[scoped simp] theorem card_boundaryExps (F : Type*) [Field F] [CharZero F] (r m : ℕ) :
    (boundaryExps F r m).card = (boundaryRanks r m).card :=
  Finset.card_map _

/-- `admBoundaryExps F r m` has the same cardinality as `admBoundaryRanks r m`. -/
@[scoped simp] theorem card_admBoundaryExps (F : Type*) [Field F] [CharZero F] (r m : ℕ) :
    (admBoundaryExps F r m).card = (admBoundaryRanks r m).card :=
  Finset.card_map _

/-- The Weil point `weilPoint F r m` never collides with `±a` for `a ∈ admBoundaryExps F r m`. -/
theorem weilPoint_not_in_admExps {F : Type*} [Field F] [CharZero F] (r m : ℕ) {a : F}
    (ha : a ∈ admBoundaryExps F r m) :
    weilPoint F r m ≠ a ∧ weilPoint F r m ≠ -a := by
  rw [admBoundaryExps, Finset.mem_map] at ha
  rcases ha with ⟨j, hj, rfl⟩
  rw [mem_admBoundaryRanks, mem_boundaryRanks] at hj
  change weilPoint F r m ≠ boundaryExp F r j ∧ weilPoint F r m ≠ -boundaryExp F r j
  rw [ne_eq, weilPoint_eq_boundaryExp_iff, ne_eq, weilPoint_eq_neg_bExp_iff]
  exact ⟨hj.1.2.2.symm, hj.2⟩

/-- Elementary Weyl-even quadratic polynomial factor `X ^ 2 - C (a ^ 2)`. -/
def weylQuadFactor {F : Type*} [Field F] (a : F) : Polynomial F :=
  X ^ 2 - C (a ^ 2)

/-- Central Weyl-even regularizer polynomial `∏ a ∈ B, (X ^ 2 - C (a ^ 2))` over `F`. -/
def regPoly {F : Type*} [Field F] (B : Finset F) : Polynomial F :=
  ∏ a ∈ B, weylQuadFactor a

/-- Evaluation of `weylQuadFactor a` at `s` equals `s ^ 2 - a ^ 2`. -/
@[scoped simp] theorem eval_weylQuadFactor {F : Type*} [Field F] (a s : F) :
    eval s (weylQuadFactor a) = s ^ 2 - a ^ 2 := by
  simp [weylQuadFactor]

private lemma monic_weylQuadFactor {F : Type*} [Field F] (a : F) :
    Monic (weylQuadFactor a) :=
  monic_X_pow_sub_C (a ^ 2) (by norm_num)

private lemma natDegree_weylQuadFactor {F : Type*} [Field F] (a : F) :
    natDegree (weylQuadFactor a) = 2 :=
  natDegree_X_pow_sub_C (n := 2) (a := a ^ 2)

/-- The regularizer polynomial of the empty exponent set is `1`. -/
@[scoped simp] theorem regPoly_empty {F : Type*} [Field F] :
    regPoly (∅ : Finset F) = 1 := by
  simp [regPoly]

/-- Multiplicativity of `regPoly` across disjoint unions of exponent sets. -/
theorem regPoly_disjUnion {F : Type*} [Field F] {B₁ B₂ : Finset F} (hd : Disjoint B₁ B₂) :
    regPoly (B₁.disjUnion B₂ hd) = regPoly B₁ * regPoly B₂ := by
  simp [regPoly, Finset.prod_disjUnion]

/-- Every central regularizer polynomial `regPoly B` is monic. -/
theorem monic_regPoly {F : Type*} [Field F] (B : Finset F) :
    Monic (regPoly B) :=
  monic_prod_of_monic B weylQuadFactor (fun a _ ↦ monic_weylQuadFactor a)

/-- The natural degree of `regPoly B` equals `2 * B.card`. -/
theorem natDegree_regPoly {F : Type*} [Field F] (B : Finset F) :
    natDegree (regPoly B) = 2 * B.card := by
  rw [regPoly, natDegree_prod_of_monic (h := fun a _ ↦ monic_weylQuadFactor a)]
  have hsum : (∑ a ∈ B, natDegree (weylQuadFactor a)) = ∑ _a ∈ B, 2 :=
    Finset.sum_congr rfl (fun a _ ↦ natDegree_weylQuadFactor a)
  rw [hsum, Finset.sum_const, smul_eq_mul, mul_comm]

/-- The polynomial degree of `regPoly B` in `WithBot ℕ` equals `2 * B.card`. -/
theorem degree_regPoly {F : Type*} [Field F] (B : Finset F) :
    degree (regPoly B) = ((2 * B.card : ℕ) : WithBot ℕ) := by
  rw [degree_eq_natDegree (monic_regPoly B).ne_zero, natDegree_regPoly]

private lemma eval_regPoly_prod {F : Type*} [Field F] (B : Finset F) (s : F) :
    eval s (regPoly B) = ∏ a ∈ B, (s ^ 2 - a ^ 2) := by
  rw [regPoly, eval_prod]
  exact Finset.prod_congr rfl (fun a _ ↦ eval_weylQuadFactor a s)

/-- Weyl reflection invariance `eval (-s) (regPoly B) = eval s (regPoly B)`. -/
@[scoped simp] theorem eval_neg_regPoly {F : Type*} [Field F] (B : Finset F) (s : F) :
    eval (-s) (regPoly B) = eval s (regPoly B) := by
  rw [eval_regPoly_prod, eval_regPoly_prod]
  refine Finset.prod_congr rfl (fun a _ ↦ ?_)
  ring

/-- `regPoly B` vanishes at every `a ∈ B`. -/
theorem eval_regPoly_eq_zero_of_mem {F : Type*} [Field F] {B : Finset F} {a : F} (ha : a ∈ B) :
    eval a (regPoly B) = 0 := by
  rw [eval_regPoly_prod]
  refine Finset.prod_eq_zero ha ?_
  ring

/-- `regPoly B` vanishes at `-a` for every `a ∈ B`. -/
theorem eval_regPoly_neg_zero_of_mem {F : Type*} [Field F] {B : Finset F} {a : F} (ha : a ∈ B) :
    eval (-a) (regPoly B) = 0 := by
  rw [eval_neg_regPoly]
  exact eval_regPoly_eq_zero_of_mem ha

private lemma sq_sub_sq_eq_zero_iff {F : Type*} [Field F] (s a : F) :
    s ^ 2 - a ^ 2 = 0 ↔ s = a ∨ s = -a := by
  have hfac : s ^ 2 - a ^ 2 = (s - a) * (s + a) := by ring
  rw [hfac, mul_eq_zero, sub_eq_zero, add_eq_zero_iff_eq_neg]

/-- Exact nonvanishing criterion: `eval s (regPoly B) ≠ 0 ↔ ∀ a ∈ B, s ≠ a ∧ s ≠ -a`. -/
theorem eval_regPoly_ne_zero_iff {F : Type*} [Field F] (B : Finset F) (s : F) :
    eval s (regPoly B) ≠ 0 ↔ ∀ a ∈ B, s ≠ a ∧ s ≠ -a := by
  rw [eval_regPoly_prod, ne_eq, Finset.prod_eq_zero_iff]
  simp only [not_exists, not_and, sq_sub_sq_eq_zero_iff, not_or]

/-- Kudla-Rallis admissible central regularizer polynomial `regPoly (admBoundaryExps F r m)`. -/
def krRegPoly (F : Type*) [Field F] [CharZero F] (r m : ℕ) : Polynomial F :=
  regPoly (admBoundaryExps F r m)

/-- Unpunctured full-boundary central polynomial `regPoly (boundaryExps F r m)`. -/
def fullBoundaryPoly (F : Type*) [Field F] [CharZero F] (r m : ℕ) : Polynomial F :=
  regPoly (boundaryExps F r m)

/-- Kudla-Rallis Prop. 5.2.1: `krRegPoly F r m` is strictly nonzero at `weilPoint F r m`. -/
theorem eval_weilPoint_krRegPoly_ne {F : Type*} [Field F] [CharZero F] (r m : ℕ) :
    eval (weilPoint F r m) (krRegPoly F r m) ≠ 0 := by
  rw [krRegPoly, eval_regPoly_ne_zero_iff]
  intro a ha
  exact weilPoint_not_in_admExps r m ha

/-- `fullBoundaryPoly F r m` vanishes at `weilPoint F r m` iff `r < m ∧ m ≤ 2 * r`. -/
theorem eval_weil_fullPoly_eq_zero_iff {F : Type*} [Field F] [CharZero F] (r m : ℕ) :
    eval (weilPoint F r m) (fullBoundaryPoly F r m) = 0 ↔ r < m ∧ m ≤ 2 * r := by
  rw [fullBoundaryPoly, ← not_iff_not, ← ne_eq, eval_regPoly_ne_zero_iff,
    ← exists_collision_rank_iff r m]
  simp only [not_exists, not_and]
  constructor
  · intro h j hj
    have hmem : boundaryExp F r j ∈ boundaryExps F r m :=
      Finset.mem_map.mpr ⟨j, hj, rfl⟩
    have hne := (h (boundaryExp F r j) hmem).2
    exact fun hsum ↦ hne ((weilPoint_eq_neg_bExp_iff r m j).mpr hsum)
  · intro h a ha
    rw [boundaryExps, Finset.mem_map] at ha
    rcases ha with ⟨j, hj, rfl⟩
    change weilPoint F r m ≠ boundaryExp F r j ∧ weilPoint F r m ≠ -boundaryExp F r j
    rw [ne_eq, weilPoint_eq_boundaryExp_iff, ne_eq, weilPoint_eq_neg_bExp_iff]
    exact ⟨(mem_boundaryRanks.mp hj).2.2.symm, h j hj⟩

/-! ### 3. Infinitesimal Siegel Levi Euler Operators and Mode Annihilation -/

/-- A positive multiplicative determinant-norm character `detNorm : M → ℝ` on a Levi group `M`. -/
def IsSiegelLeviNorm {M : Type*} [Group M] (detNorm : M → ℝ) : Prop :=
  (∀ g, 0 < detNorm g) ∧ ∀ g₁ g₂, detNorm (g₁ * g₂) = detNorm g₁ * detNorm g₂

/-- Definitional unfolding of `IsSiegelLeviNorm`. -/
@[scoped simp] theorem isSiegelLeviNorm_iff {M : Type*} [Group M] {detNorm : M → ℝ} :
    IsSiegelLeviNorm detNorm ↔
      (∀ g, 0 < detNorm g) ∧ ∀ g₁ g₂, detNorm (g₁ * g₂) = detNorm g₁ * detNorm g₂ :=
  Iff.rfl

/-- Any Siegel Levi norm maps the group identity `1 : M` to `1 : ℝ`. -/
theorem siegelNorm_one {M : Type*} [Group M] {detNorm : M → ℝ} (hN : IsSiegelLeviNorm detNorm) :
    detNorm 1 = 1 := by
  have h1 : detNorm 1 * detNorm 1 = detNorm 1 * 1 := by
    rw [← hN.2 1 1, mul_one, mul_one]
  exact mul_left_cancel₀ (hN.1 1).ne' h1

/-- Multiplicative inverse law: if `g₁ * g₂ = 1` in `M`, then `detNorm g₁ * detNorm g₂ = 1`. -/
theorem siegelNorm_inv {M : Type*} [Group M] {detNorm : M → ℝ} (hN : IsSiegelLeviNorm detNorm)
    {g₁ g₂ : M} (hg : g₁ * g₂ = 1) :
    detNorm g₁ * detNorm g₂ = 1 := by
  rw [← hN.2 g₁ g₂, hg, siegelNorm_one hN]

/-- Complex power Siegel modes `(detNorm g : ℂ) ^ s` are multiplicative on `M`. -/
theorem siegelMode_mul {M : Type*} [Group M] {detNorm : M → ℝ}
    (hpos : ∀ g, 0 < detNorm g) (hmul : ∀ g₁ g₂, detNorm (g₁ * g₂) = detNorm g₁ * detNorm g₂)
    (s : ℂ) (g₁ g₂ : M) :
    (detNorm (g₁ * g₂) : ℂ) ^ s = (detNorm g₁ : ℂ) ^ s * (detNorm g₂ : ℂ) ^ s := by
  rw [hmul g₁ g₂, Complex.ofReal_mul]
  exact Complex.mul_cpow_ofReal_nonneg (hpos g₁).le (hpos g₂).le s

/-- Weyl inversion law: if `g₁ * g₂ = 1`, then `(detNorm g₂ : ℂ)^s = (detNorm g₁ : ℂ)^(-s)`. -/
theorem siegelMode_inv_eq_neg {M : Type*} [Group M] {detNorm : M → ℝ}
    (hpos : ∀ g, 0 < detNorm g) (hmul : ∀ g₁ g₂, detNorm (g₁ * g₂) = detNorm g₁ * detNorm g₂)
    (s : ℂ) {g₁ g₂ : M} (hg : g₁ * g₂ = 1) :
    (detNorm g₂ : ℂ) ^ s = (detNorm g₁ : ℂ) ^ (-s) := by
  have hN : IsSiegelLeviNorm detNorm := ⟨hpos, hmul⟩
  have hmul_one : ((detNorm g₁ : ℂ) ^ s) * ((detNorm g₂ : ℂ) ^ s) = 1 := by
    rw [← siegelMode_mul hpos hmul s g₁ g₂, hg, siegelNorm_one hN]
    simp
  rw [Complex.cpow_neg]
  exact eq_inv_of_mul_eq_one_right hmul_one

/-- Infinitesimal Siegel Levi Euler operator `d/dt|_{t = 1} f(a(t) * g)` along `a : ℝ → M`. -/
def leviEulerOp {M : Type*} [Group M] (a : ℝ → M) (f : M → ℂ) (g : M) : ℂ :=
  deriv (fun t : ℝ ↦ f (a t * g)) 1

/-- `k`-fold iterate `(D_a)^k` of the infinitesimal Siegel Levi Euler operator `leviEulerOp a`. -/
def leviEulerPow {M : Type*} [Group M] (a : ℝ → M) : ℕ → (M → ℂ) → (M → ℂ)
  | 0, f => f
  | k + 1, f => leviEulerOp a (leviEulerPow a k f)

/-- Quadratic Casimir-type differential operator `D_a^2 f - α^2 f` on `M → ℂ`. -/
def leviQuadOp {M : Type*} [Group M] (a : ℝ → M) (α : ℂ) (f : M → ℂ) : M → ℂ :=
  fun g ↦ leviEulerOp a (leviEulerOp a f) g - α ^ 2 * f g

/-- Central polynomial differential operator `P(D_a)` associated to `P : Polynomial ℂ`. -/
def leviPolyOp {M : Type*} [Group M] (a : ℝ → M) (P : Polynomial ℂ) (f : M → ℂ) : M → ℂ :=
  fun g ↦ P.sum fun k c ↦ c * leviEulerPow a k f g

private lemma hasDerivAt_ray_mode {M : Type*} [Group M] {detNorm : M → ℝ}
    (hpos : ∀ g, 0 < detNorm g) (hmul : ∀ g₁ g₂, detNorm (g₁ * g₂) = detNorm g₁ * detNorm g₂)
    {a : ℝ → M} (ha : ∀ t, 0 < t → detNorm (a t) = t) (s : ℂ) (g : M) :
    HasDerivAt (fun t : ℝ ↦ (detNorm (a t * g) : ℂ) ^ s)
      (s * (detNorm g : ℂ) ^ s) 1 := by
  have hev : (fun t : ℝ ↦ (detNorm (a t * g) : ℂ) ^ s) =ᶠ[nhds 1]
      fun t : ℝ ↦ (t : ℂ) ^ s * (detNorm g : ℂ) ^ s := by
    filter_upwards [Ioi_mem_nhds zero_lt_one] with t ht
    rw [hmul (a t) g, ha t ht, Complex.ofReal_mul]
    exact Complex.mul_cpow_ofReal_nonneg ht.le (hpos g).le s
  refine HasDerivAt.congr_of_eventuallyEq ?_ hev
  rcases eq_or_ne s 0 with rfl | hs
  · simpa using hasDerivAt_const (1 : ℝ) ((detNorm g : ℂ) ^ (0 : ℂ))
  · have hd := (hasDerivAt_ofReal_cpow_const (one_ne_zero : (1 : ℝ) ≠ 0) hs).mul_const
      ((detNorm g : ℂ) ^ s)
    simpa using hd

/-- `leviEulerOp a` multiplies the Siegel mode `m ↦ (detNorm m : ℂ) ^ s` by `s`. -/
theorem leviEulerOp_mode {M : Type*} [Group M] {detNorm : M → ℝ}
    (hpos : ∀ g, 0 < detNorm g) (hmul : ∀ g₁ g₂, detNorm (g₁ * g₂) = detNorm g₁ * detNorm g₂)
    {a : ℝ → M} (ha : ∀ t, 0 < t → detNorm (a t) = t) (s : ℂ) :
    leviEulerOp a (fun m ↦ (detNorm m : ℂ) ^ s) = fun m ↦ s * (detNorm m : ℂ) ^ s := by
  funext g
  exact (hasDerivAt_ray_mode hpos hmul ha s g).deriv

private lemma leviEulerOp_const_mul {M : Type*} [Group M] (a : ℝ → M) (c : ℂ) (f : M → ℂ) :
    leviEulerOp a (fun m ↦ c * f m) = fun m ↦ c * leviEulerOp a f m := by
  funext g
  dsimp [leviEulerOp]
  exact deriv_const_mul_field c

/-- `leviEulerPow a k` multiplies the Siegel mode `m ↦ (detNorm m : ℂ) ^ s` by `s ^ k`. -/
theorem leviEulerPow_mode {M : Type*} [Group M] {detNorm : M → ℝ}
    (hpos : ∀ g, 0 < detNorm g) (hmul : ∀ g₁ g₂, detNorm (g₁ * g₂) = detNorm g₁ * detNorm g₂)
    {a : ℝ → M} (ha : ∀ t, 0 < t → detNorm (a t) = t) (k : ℕ) (s : ℂ) :
    leviEulerPow a k (fun m ↦ (detNorm m : ℂ) ^ s) = fun m ↦ s ^ k * (detNorm m : ℂ) ^ s := by
  induction k with
  | zero =>
    funext g
    simp [leviEulerPow]
  | succ k ih =>
    change leviEulerOp a (leviEulerPow a k (fun m ↦ (detNorm m : ℂ) ^ s)) = _
    rw [ih, leviEulerOp_const_mul, leviEulerOp_mode hpos hmul ha s]
    funext g
    ring

/-- `leviQuadOp a α` multiplies the Siegel mode `m ↦ (detNorm m : ℂ) ^ s` by `s ^ 2 - α ^ 2`. -/
theorem leviQuadOp_mode {M : Type*} [Group M] {detNorm : M → ℝ}
    (hpos : ∀ g, 0 < detNorm g) (hmul : ∀ g₁ g₂, detNorm (g₁ * g₂) = detNorm g₁ * detNorm g₂)
    {a : ℝ → M} (ha : ∀ t, 0 < t → detNorm (a t) = t) (α s : ℂ) :
    leviQuadOp a α (fun m ↦ (detNorm m : ℂ) ^ s) =
      fun m ↦ (s ^ 2 - α ^ 2) * (detNorm m : ℂ) ^ s := by
  have h2 := leviEulerPow_mode hpos hmul ha 2 s
  funext g
  dsimp [leviQuadOp]
  have hg := congrFun h2 g
  dsimp [leviEulerPow] at hg
  rw [hg]
  ring

/-- `leviPolyOp a P` multiplies the Siegel mode `m ↦ (detNorm m : ℂ) ^ s` by `eval s P`. -/
theorem leviPolyOp_mode {M : Type*} [Group M] {detNorm : M → ℝ}
    (hpos : ∀ g, 0 < detNorm g) (hmul : ∀ g₁ g₂, detNorm (g₁ * g₂) = detNorm g₁ * detNorm g₂)
    {a : ℝ → M} (ha : ∀ t, 0 < t → detNorm (a t) = t) (P : Polynomial ℂ) (s : ℂ) :
    leviPolyOp a P (fun m ↦ (detNorm m : ℂ) ^ s) =
      fun m ↦ eval s P * (detNorm m : ℂ) ^ s := by
  funext g
  dsimp [leviPolyOp]
  rw [eval_eq_sum]
  simp only [Polynomial.sum_def, Finset.sum_mul]
  refine Finset.sum_congr rfl (fun k _ ↦ ?_)
  have hk := congrFun (leviEulerPow_mode hpos hmul ha k s) g
  rw [hk]
  ring

private lemma leviEulerPow_modeSum {M : Type*} [Group M] {detNorm : M → ℝ}
    (hpos : ∀ g, 0 < detNorm g) (hmul : ∀ g₁ g₂, detNorm (g₁ * g₂) = detNorm g₁ * detNorm g₂)
    {a : ℝ → M} (ha : ∀ t, 0 < t → detNorm (a t) = t)
    (S : Finset ℂ) (c : ℂ → ℂ) (k : ℕ) :
    leviEulerPow a k (fun m ↦ ∑ β ∈ S, c β * (detNorm m : ℂ) ^ β) =
      fun m ↦ ∑ β ∈ S, c β * β ^ k * (detNorm m : ℂ) ^ β := by
  induction k with
  | zero =>
    funext g
    simp [leviEulerPow]
  | succ k ih =>
    change leviEulerOp a (leviEulerPow a k (fun m ↦ ∑ β ∈ S, c β * (detNorm m : ℂ) ^ β)) = _
    rw [ih]
    funext g
    have hd_sum : HasDerivAt
        (∑ β ∈ S, fun t : ℝ ↦ c β * β ^ k * (detNorm (a t * g) : ℂ) ^ β)
        (∑ β ∈ S, c β * β ^ k * (β * (detNorm g : ℂ) ^ β)) 1 :=
      HasDerivAt.sum (fun β _ ↦
        (hasDerivAt_ray_mode hpos hmul ha β g).const_mul (c β * β ^ k))
    have hd : HasDerivAt (fun t : ℝ ↦ ∑ β ∈ S, c β * β ^ k * (detNorm (a t * g) : ℂ) ^ β)
        (∑ β ∈ S, c β * β ^ k * (β * (detNorm g : ℂ) ^ β)) 1 := by
      convert hd_sum with t
      simp [Finset.sum_apply]
    dsimp [leviEulerOp]
    rw [hd.deriv]
    refine Finset.sum_congr rfl (fun β _ ↦ ?_)
    ring

/-- Action of `leviPolyOp a (regPoly B)` across any finite sum of Siegel character modes. -/
theorem leviPolyOp_modeSum {M : Type*} [Group M] {detNorm : M → ℝ}
    (hpos : ∀ g, 0 < detNorm g) (hmul : ∀ g₁ g₂, detNorm (g₁ * g₂) = detNorm g₁ * detNorm g₂)
    {a : ℝ → M} (ha : ∀ t, 0 < t → detNorm (a t) = t)
    (B S : Finset ℂ) (c : ℂ → ℂ) (g : M) :
    leviPolyOp a (regPoly B) (fun m ↦ ∑ β ∈ S, c β * (detNorm m : ℂ) ^ β) g =
      ∑ β ∈ S, c β * eval β (regPoly B) * (detNorm g : ℂ) ^ β := by
  dsimp [leviPolyOp]
  simp only [Polynomial.sum_def]
  have hstep : (∑ k ∈ (regPoly B).support,
      (regPoly B).coeff k *
        leviEulerPow a k (fun m ↦ ∑ β ∈ S, c β * (detNorm m : ℂ) ^ β) g) =
      ∑ k ∈ (regPoly B).support,
        ∑ β ∈ S, (regPoly B).coeff k * (c β * β ^ k * (detNorm g : ℂ) ^ β) := by
    refine Finset.sum_congr rfl (fun k _ ↦ ?_)
    rw [leviEulerPow_modeSum hpos hmul ha S c k, Finset.mul_sum]
  rw [hstep, Finset.sum_comm]
  refine Finset.sum_congr rfl (fun β _ ↦ ?_)
  rw [eval_eq_sum, Polynomial.sum_def, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl (fun k _ ↦ ?_)
  ring

/-- `leviPolyOp a (regPoly B)` annihilates every mode sum supported on `B ∪ (-B)`. -/
theorem leviPolyOp_annihilates_bndry {M : Type*} [Group M] {detNorm : M → ℝ}
    (hpos : ∀ g, 0 < detNorm g) (hmul : ∀ g₁ g₂, detNorm (g₁ * g₂) = detNorm g₁ * detNorm g₂)
    {a : ℝ → M} (ha : ∀ t, 0 < t → detNorm (a t) = t)
    {B S : Finset ℂ} (hB : ∀ β ∈ S, β ∈ B ∨ -β ∈ B) (c : ℂ → ℂ) (g : M) :
    leviPolyOp a (regPoly B) (fun m ↦ ∑ β ∈ S, c β * (detNorm m : ℂ) ^ β) g = 0 := by
  rw [leviPolyOp_modeSum hpos hmul ha B S c g]
  refine Finset.sum_eq_zero (fun β hβ ↦ ?_)
  rcases hB β hβ with hposB | hnegB
  · rw [eval_regPoly_eq_zero_of_mem hposB]
    ring
  · have hz : eval β (regPoly B) = 0 := by
      have hneg := eval_regPoly_neg_zero_of_mem hnegB
      simpa using hneg
    rw [hz]
    ring

private lemma leviEulerPow_add_mode_sum {M : Type*} [Group M] {detNorm : M → ℝ}
    (hpos : ∀ g, 0 < detNorm g) (hmul : ∀ g₁ g₂, detNorm (g₁ * g₂) = detNorm g₁ * detNorm g₂)
    {a : ℝ → M} (ha : ∀ t, 0 < t → detNorm (a t) = t)
    (S : Finset ℂ) (c : ℂ → ℂ) (c₀ s : ℂ) (k : ℕ) :
    leviEulerPow a k
        (fun m ↦ c₀ * (detNorm m : ℂ) ^ s + ∑ β ∈ S, c β * (detNorm m : ℂ) ^ β) =
      fun m ↦ c₀ * s ^ k * (detNorm m : ℂ) ^ s +
        ∑ β ∈ S, c β * β ^ k * (detNorm m : ℂ) ^ β := by
  induction k with
  | zero =>
    funext g
    simp [leviEulerPow]
  | succ k ih =>
    change leviEulerOp a (leviEulerPow a k _) = _
    rw [ih]
    funext g
    have hd₀ : HasDerivAt (fun t : ℝ ↦ c₀ * s ^ k * (detNorm (a t * g) : ℂ) ^ s)
        (c₀ * s ^ k * (s * (detNorm g : ℂ) ^ s)) 1 :=
      (hasDerivAt_ray_mode hpos hmul ha s g).const_mul (c₀ * s ^ k)
    have hdS_sum : HasDerivAt
        (∑ β ∈ S, fun t : ℝ ↦ c β * β ^ k * (detNorm (a t * g) : ℂ) ^ β)
        (∑ β ∈ S, c β * β ^ k * (β * (detNorm g : ℂ) ^ β)) 1 :=
      HasDerivAt.sum (fun β _ ↦ (hasDerivAt_ray_mode hpos hmul ha β g).const_mul (c β * β ^ k))
    have hdS : HasDerivAt (fun t : ℝ ↦ ∑ β ∈ S, c β * β ^ k * (detNorm (a t * g) : ℂ) ^ β)
        (∑ β ∈ S, c β * β ^ k * (β * (detNorm g : ℂ) ^ β)) 1 := by
      convert hdS_sum with t
      simp [Finset.sum_apply]
    have hd_tot : HasDerivAt (fun t : ℝ ↦ c₀ * s ^ k * (detNorm (a t * g) : ℂ) ^ s +
          ∑ β ∈ S, c β * β ^ k * (detNorm (a t * g) : ℂ) ^ β)
        (c₀ * s ^ k * (s * (detNorm g : ℂ) ^ s) +
          ∑ β ∈ S, c β * β ^ k * (β * (detNorm g : ℂ) ^ β)) 1 :=
      hd₀.add hdS
    dsimp [leviEulerOp]
    rw [hd_tot.deriv]
    congr 1
    · ring
    · refine Finset.sum_congr rfl (fun β _ ↦ ?_)
      ring

/-- Kudla-Rallis Prop. 5.2.1 mode isolation: `leviPolyOp a (regPoly B)` kills the boundary tail
and scales the principal-series eigenmode `c₀ * (detNorm g : ℂ) ^ s` by `eval s (regPoly B)`. -/
theorem leviPolyOp_isolates_eigenmode {M : Type*} [Group M] {detNorm : M → ℝ}
    (hpos : ∀ g, 0 < detNorm g) (hmul : ∀ g₁ g₂, detNorm (g₁ * g₂) = detNorm g₁ * detNorm g₂)
    {a : ℝ → M} (ha : ∀ t, 0 < t → detNorm (a t) = t)
    {B S : Finset ℂ} (hB : ∀ β ∈ S, β ∈ B ∨ -β ∈ B) (c : ℂ → ℂ) (c₀ s : ℂ) (g : M) :
    leviPolyOp a (regPoly B)
        (fun m ↦ c₀ * (detNorm m : ℂ) ^ s + ∑ β ∈ S, c β * (detNorm m : ℂ) ^ β) g =
      c₀ * eval s (regPoly B) * (detNorm g : ℂ) ^ s := by
  have hadd : leviPolyOp a (regPoly B)
      (fun m ↦ c₀ * (detNorm m : ℂ) ^ s + ∑ β ∈ S, c β * (detNorm m : ℂ) ^ β) g =
      c₀ * eval s (regPoly B) * (detNorm g : ℂ) ^ s +
        leviPolyOp a (regPoly B) (fun m ↦ ∑ β ∈ S, c β * (detNorm m : ℂ) ^ β) g := by
    dsimp [leviPolyOp]
    simp only [Polynomial.sum_def]
    have hrew : (∑ k ∈ (regPoly B).support,
        (regPoly B).coeff k * leviEulerPow a k
          (fun m ↦ c₀ * (detNorm m : ℂ) ^ s + ∑ β ∈ S, c β * (detNorm m : ℂ) ^ β) g) =
        (∑ k ∈ (regPoly B).support,
          (regPoly B).coeff k * (c₀ * s ^ k * (detNorm g : ℂ) ^ s)) +
        ∑ k ∈ (regPoly B).support,
          (regPoly B).coeff k * leviEulerPow a k
            (fun m ↦ ∑ β ∈ S, c β * (detNorm m : ℂ) ^ β) g := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun k _ ↦ ?_)
      rw [leviEulerPow_add_mode_sum hpos hmul ha S c c₀ s k,
        leviEulerPow_modeSum hpos hmul ha S c k]
      ring
    rw [hrew]
    congr 1
    rw [eval_eq_sum, Polynomial.sum_def, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun k _ ↦ ?_)
    ring
  rw [hadd, leviPolyOp_annihilates_bndry hpos hmul ha hB c g, add_zero]

/-! ### 4. Ichino Unramified Spherical Hecke Regularizers at a Finite Place -/

/-- Real symmetric Satake function `q ^ s + q ^ (-s)` at residue cardinality `q`. -/
def heckeSymSumR (q s : ℝ) : ℝ :=
  q ^ s + q ^ (-s)

/-- Real elementary Satake spherical Hecke factor `q ^ s + q ^ (-s) - (q ^ α + q ^ (-α))`. -/
def heckeFactorR (q α s : ℝ) : ℝ :=
  q ^ s + q ^ (-s) - (q ^ α + q ^ (-α))

/-- Real spherical Hecke product multiplier `∏ α ∈ B, heckeFactorR q α s`. -/
def heckeRegR (q : ℝ) (B : Finset ℝ) (s : ℝ) : ℝ :=
  ∏ α ∈ B, heckeFactorR q α s

/-- Complex elementary Satake spherical Hecke factor `(q : ℂ)^s + (q : ℂ)^(-s) - ...`. -/
def heckeFactorC (q : ℝ) (α s : ℂ) : ℂ :=
  (q : ℂ) ^ s + (q : ℂ) ^ (-s) - ((q : ℂ) ^ α + (q : ℂ) ^ (-α))

/-- Complex spherical Hecke product multiplier `∏ α ∈ B, heckeFactorC q α s` (Ichino Prop. 1.3). -/
def heckeRegC (q : ℝ) (B : Finset ℂ) (s : ℂ) : ℂ :=
  ∏ α ∈ B, heckeFactorC q α s

/-- Weyl symmetry `heckeFactorC q α (-s) = heckeFactorC q α s`. -/
@[scoped simp] theorem heckeFactorC_neg (q : ℝ) (α s : ℂ) :
    heckeFactorC q α (-s) = heckeFactorC q α s := by
  dsimp [heckeFactorC]
  rw [neg_neg]
  ring

/-- Weyl symmetry `heckeRegC q B (-s) = heckeRegC q B s`. -/
@[scoped simp] theorem heckeRegC_neg (q : ℝ) (B : Finset ℂ) (s : ℂ) :
    heckeRegC q B (-s) = heckeRegC q B s := by
  dsimp [heckeRegC]
  refine Finset.prod_congr rfl (fun α _ ↦ ?_)
  exact heckeFactorC_neg q α s

/-- Boundary vanishing `heckeRegC q B α = 0` for `α ∈ B`. -/
theorem heckeRegC_eq_zero_of_mem (q : ℝ) {B : Finset ℂ} {α : ℂ} (hα : α ∈ B) :
    heckeRegC q B α = 0 := by
  dsimp [heckeRegC]
  refine Finset.prod_eq_zero hα ?_
  dsimp [heckeFactorC]
  ring

/-- Weyl-reflected boundary vanishing `heckeRegC q B (-α) = 0` for `α ∈ B`. -/
theorem heckeRegC_neg_zero_of_mem (q : ℝ) {B : Finset ℂ} {α : ℂ} (hα : α ∈ B) :
    heckeRegC q B (-α) = 0 := by
  rw [heckeRegC_neg]
  exact heckeRegC_eq_zero_of_mem q hα

/-- For `1 < q`, `t ↦ q ^ t + q ^ (-t)` is strictly increasing on `[0, ∞)`. -/
theorem strictMonoOn_heckeSymSumR {q : ℝ} (hq : 1 < q) :
    StrictMonoOn (heckeSymSumR q) (Set.Ici 0) := by
  intro t₁ ht₁ t₂ _ htlt
  dsimp [heckeSymSumR]
  have hq0 : 0 < q := zero_lt_one.trans hq
  set u := q ^ t₁
  set v := q ^ t₂
  have hu1 : 1 ≤ u := Real.one_le_rpow hq.le ht₁
  have huv : u < v := Real.rpow_lt_rpow_of_exponent_lt hq htlt
  have hu0 : 0 < u := lt_of_lt_of_le zero_lt_one hu1
  have hv0 : 0 < v := hu0.trans huv
  have huv_gt1 : 1 < u * v := by nlinarith
  rw [Real.rpow_neg hq0.le t₁, Real.rpow_neg hq0.le t₂]
  have hdiff : (v + v⁻¹) - (u + u⁻¹) = (v - u) * (u * v - 1) / (u * v) := by
    field_simp [hu0.ne', hv0.ne']
    ring
  have hpos_diff : 0 < (v + v⁻¹) - (u + u⁻¹) := by
    rw [hdiff]
    exact div_pos (mul_pos (sub_pos.mpr huv) (sub_pos.mpr huv_gt1)) (mul_pos hu0 hv0)
  linarith

private lemma heckeSymSumR_abs (q s : ℝ) :
    heckeSymSumR q |s| = heckeSymSumR q s := by
  rcases abs_choice s with h | h
  · rw [h]
  · rw [h]
    dsimp [heckeSymSumR]
    rw [neg_neg]
    ring

/-- For `1 < q`, `q ^ s + q ^ (-s) = q ^ α + q ^ (-α)` holds over `ℝ` iff `|s| = |α|`. -/
theorem heckeSymSumR_eq_iff_abs_eq {q : ℝ} (hq : 1 < q) (s α : ℝ) :
    heckeSymSumR q s = heckeSymSumR q α ↔ |s| = |α| := by
  rw [← heckeSymSumR_abs q s, ← heckeSymSumR_abs q α]
  exact (strictMonoOn_heckeSymSumR hq).injOn.eq_iff (abs_nonneg s) (abs_nonneg α)

/-- For `1 < q`, `heckeFactorR q α s = 0` holds over `ℝ` iff `|s| = |α|`. -/
theorem heckeFactorR_eq_zero_iff {q : ℝ} (hq : 1 < q) (α s : ℝ) :
    heckeFactorR q α s = 0 ↔ |s| = |α| := by
  dsimp [heckeFactorR]
  rw [sub_eq_zero]
  exact heckeSymSumR_eq_iff_abs_eq hq s α

/-- Exact real nonvanishing criterion for Ichino's spherical Hecke multiplier when `1 < q`. -/
theorem heckeRegR_ne_zero_iff {q : ℝ} (hq : 1 < q) (B : Finset ℝ) (s : ℝ) :
    heckeRegR q B s ≠ 0 ↔ ∀ α ∈ B, |s| ≠ |α| := by
  rw [heckeRegR, ne_eq, Finset.prod_eq_zero_iff]
  simp only [not_exists, not_and]
  refine forall_congr' (fun α ↦ imp_congr_right fun _ ↦ ?_)
  dsimp [heckeFactorR]
  rw [sub_eq_zero]
  change heckeSymSumR q s ≠ heckeSymSumR q α ↔ |s| ≠ |α|
  exact not_congr (heckeSymSumR_eq_iff_abs_eq hq s α)

/-- For `1 < q`, casting `heckeRegR q B s` to `ℂ` gives `heckeRegC` on the cast exponent set. -/
theorem ofReal_heckeRegR {q : ℝ} (hq : 1 < q) (B : Finset ℝ) (s : ℝ) :
    ((heckeRegR q B s : ℝ) : ℂ) =
      heckeRegC q (B.map ⟨Complex.ofReal, Complex.ofReal_injective⟩) (s : ℂ) := by
  have hq0 : 0 ≤ q := (zero_lt_one.trans hq).le
  dsimp [heckeRegR, heckeRegC]
  rw [Complex.ofReal_prod, Finset.prod_map]
  refine Finset.prod_congr rfl (fun α _ ↦ ?_)
  dsimp [heckeFactorR, heckeFactorC]
  push_cast
  rw [Complex.ofReal_cpow hq0, Complex.ofReal_cpow hq0,
    Complex.ofReal_cpow hq0, Complex.ofReal_cpow hq0]
  push_cast
  rfl

private lemma map_ofReal_admBoundaryExps (r m : ℕ) :
    (admBoundaryExps ℝ r m).map ⟨Complex.ofReal, Complex.ofReal_injective⟩ =
      admBoundaryExps ℂ r m := by
  ext z
  simp only [admBoundaryExps, Finset.mem_map, Function.Embedding.coeFn_mk]
  constructor
  · rintro ⟨x, ⟨j, hj, rfl⟩, rfl⟩
    exact ⟨j, hj, (ofReal_boundaryExp r j).symm⟩
  · rintro ⟨j, hj, rfl⟩
    exact ⟨boundaryExp ℝ r j, ⟨j, hj, rfl⟩, ofReal_boundaryExp r j⟩

/-- Ichino Prop. 1.3: for `1 < q`, `heckeRegC q (admBoundaryExps ℂ r m)` is nonzero at
`weilPoint ℂ r m`. -/
theorem heckeRegC_adm_weil_ne_zero {q : ℝ} (hq : 1 < q) (r m : ℕ) :
    heckeRegC q (admBoundaryExps ℂ r m) (weilPoint ℂ r m) ≠ 0 := by
  rw [← map_ofReal_admBoundaryExps r m, ← ofReal_weilPoint r m, ← ofReal_heckeRegR hq]
  rw [Complex.ofReal_ne_zero, heckeRegR_ne_zero_iff hq]
  intro α hα
  have hne := weilPoint_not_in_admExps r m hα
  rw [ne_eq, abs_eq_abs]
  tauto

/-- Unramified radial Siegel character mode `k ↦ (q : ℂ) ^ ((k : ℂ) * s)` on `ℤ`. -/
def unramMode (q : ℝ) (s : ℂ) (k : ℤ) : ℂ :=
  (q : ℂ) ^ ((k : ℂ) * s)

/-- `ℂ`-linear symmetric Frobenius shift endomorphism `(S f)(k) = f(k + 1) + f(k - 1)`. -/
def symShiftEnd : Module.End ℂ (ℤ → ℂ) where
  toFun f k := f (k + 1) + f (k - 1)
  map_add' f₁ f₂ := by
    funext k
    simp only [Pi.add_apply]
    ring
  map_smul' c f := by
    funext k
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

/-- Satake polynomial `∏ α ∈ B, (X - C ((q : ℂ)^α + (q : ℂ)^(-α)))` in `ℂ[X]`. -/
def satakePoly (q : ℝ) (B : Finset ℂ) : Polynomial ℂ :=
  ∏ α ∈ B, (X - C ((q : ℂ) ^ α + (q : ℂ) ^ (-α)))

/-- Elementary Satake-Hecke difference operator `f(k + 1) + f(k - 1) - (q^α + q^(-α)) * f(k)`. -/
def heckeStepOp (q : ℝ) (α : ℂ) (f : ℤ → ℂ) (k : ℤ) : ℂ :=
  f (k + 1) + f (k - 1) - ((q : ℂ) ^ α + (q : ℂ) ^ (-α)) * f k

/-- Spherical Hecke regularizing `ℂ`-linear endomorphism `aeval symShiftEnd (satakePoly q B)`. -/
def heckeRegEnd (q : ℝ) (B : Finset ℂ) : Module.End ℂ (ℤ → ℂ) :=
  aeval symShiftEnd (satakePoly q B)

private lemma symShiftEnd_unramMode {q : ℝ} (hq : 1 < q) (s : ℂ) :
    symShiftEnd (unramMode q s) = ((q : ℂ) ^ s + (q : ℂ) ^ (-s)) • unramMode q s := by
  have hqne : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (zero_lt_one.trans hq).ne'
  funext k
  change unramMode q s (k + 1) + unramMode q s (k - 1) =
    ((q : ℂ) ^ s + (q : ℂ) ^ (-s)) * unramMode q s k
  dsimp [unramMode]
  have hp : ((k + 1 : ℤ) : ℂ) * s = (k : ℂ) * s + s := by
    push_cast
    ring
  have hm : ((k - 1 : ℤ) : ℂ) * s = (k : ℂ) * s + (-s) := by
    push_cast
    ring
  rw [hp, hm, Complex.cpow_add _ _ hqne, Complex.cpow_add _ _ hqne]
  ring

/-- `heckeStepOp q α` scales the radial Siegel mode `unramMode q s` by `heckeFactorC q α s`. -/
theorem heckeStepOp_unramMode {q : ℝ} (hq : 1 < q) (α s : ℂ) (k : ℤ) :
    heckeStepOp q α (unramMode q s) k = heckeFactorC q α s * unramMode q s k := by
  have hsym := congrFun (symShiftEnd_unramMode hq s) k
  change symShiftEnd (unramMode q s) k - ((q : ℂ) ^ α + (q : ℂ) ^ (-α)) * unramMode q s k = _
  rw [hsym]
  simp only [Pi.smul_apply, smul_eq_mul, heckeFactorC]
  ring

/-- `heckeStepOp q α` annihilates the boundary modes `unramMode q α` and `unramMode q (-α)`. -/
theorem heckeStepOp_annihilates {q : ℝ} (hq : 1 < q) (α : ℂ) :
    heckeStepOp q α (unramMode q α) = 0 ∧ heckeStepOp q α (unramMode q (-α)) = 0 := by
  constructor
  · funext k
    rw [heckeStepOp_unramMode hq α α k]
    dsimp [heckeFactorC]
    ring
  · funext k
    rw [heckeStepOp_unramMode hq α (-α) k, heckeFactorC_neg]
    dsimp [heckeFactorC]
    ring

private lemma aeval_end_eigenvector {V : Type*} [AddCommGroup V] [Module ℂ V]
    (T : Module.End ℂ V) {v : V} {μ : ℂ} (hv : T v = μ • v) (P : Polynomial ℂ) :
    (aeval T P) v = eval μ P • v := by
  induction P using Polynomial.induction_on' with
  | add p₁ p₂ ih₁ ih₂ =>
    rw [map_add, LinearMap.add_apply, ih₁, ih₂, eval_add, add_smul]
  | monomial n c =>
    have hpow : (T ^ n) v = (μ ^ n) • v := by
      induction n with
      | zero => simp
      | succ n ihn =>
        rw [pow_succ', mul_apply_eq_comp, ihn, map_smul, hv, smul_smul, pow_succ]
    rw [aeval_monomial, eval_monomial, mul_apply_eq_comp,
      Module.algebraMap_end_apply, hpow, smul_smul]

private lemma eval_satakePoly (q : ℝ) (B : Finset ℂ) (s : ℂ) :
    eval ((q : ℂ) ^ s + (q : ℂ) ^ (-s)) (satakePoly q B) = heckeRegC q B s := by
  rw [satakePoly, eval_prod, heckeRegC]
  refine Finset.prod_congr rfl (fun α _ ↦ ?_)
  simp [heckeFactorC]

/-- For `1 < q`, `satakePoly q (admBoundaryExps ℂ r m)` is nonzero at the Weil Satake parameter. -/
theorem eval_satakePoly_adm_ne_zero {q : ℝ} (hq : 1 < q) (r m : ℕ) :
    eval ((q : ℂ) ^ weilPoint ℂ r m + (q : ℂ) ^ (-weilPoint ℂ r m))
      (satakePoly q (admBoundaryExps ℂ r m)) ≠ 0 := by
  rw [eval_satakePoly]
  exact heckeRegC_adm_weil_ne_zero hq r m

/-- `heckeRegEnd q B` scales `unramMode q s` by the Satake multiplier `heckeRegC q B s`. -/
theorem heckeRegEnd_unramMode {q : ℝ} (hq : 1 < q) (B : Finset ℂ) (s : ℂ) (k : ℤ) :
    heckeRegEnd q B (unramMode q s) k = heckeRegC q B s * unramMode q s k := by
  have heig := aeval_end_eigenvector symShiftEnd (symShiftEnd_unramMode hq s) (satakePoly q B)
  change (aeval symShiftEnd (satakePoly q B)) (unramMode q s) k = _
  rw [heig, eval_satakePoly]
  rfl

/-- Ichino Prop. 1.3 radial mode isolation: `heckeRegEnd q B` kills all boundary radial modes in
`B ∪ (-B)` and scales `c₀ * unramMode q s` by `heckeRegC q B s`. -/
theorem heckeRegEnd_isolates_mode {q : ℝ} (hq : 1 < q) {B S : Finset ℂ}
    (hB : ∀ β ∈ S, β ∈ B ∨ -β ∈ B) (c : ℂ → ℂ) (c₀ s : ℂ) (k : ℤ) :
    heckeRegEnd q B (fun n ↦ c₀ * unramMode q s n + ∑ β ∈ S, c β * unramMode q β n) k =
      c₀ * heckeRegC q B s * unramMode q s k := by
  have hfun : (fun n ↦ c₀ * unramMode q s n + ∑ β ∈ S, c β * unramMode q β n) =
      c₀ • unramMode q s + ∑ β ∈ S, c β • unramMode q β := by
    funext n
    simp [Finset.sum_apply, smul_eq_mul]
  rw [hfun, map_add, map_smul, map_sum]
  simp only [Pi.add_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
  rw [heckeRegEnd_unramMode hq B s k]
  have htail : (∑ β ∈ S, heckeRegEnd q B (c β • unramMode q β) k) = 0 := by
    refine Finset.sum_eq_zero (fun β hβ ↦ ?_)
    rw [map_smul, Pi.smul_apply, smul_eq_mul, heckeRegEnd_unramMode hq B β k]
    rcases hB β hβ with hp | hn
    · rw [heckeRegC_eq_zero_of_mem q hp]
      ring
    · have hz : heckeRegC q B β = 0 := by
        simpa using heckeRegC_neg_zero_of_mem q hn
      rw [hz]
      ring
  rw [htail]
  ring

/-! ### 5. Admissibility Predicates, Concrete Ground Ranks, and Sharpness -/

/-- Axiomatic admissibility predicate for a central regularizer polynomial `P` attached to
boundary exponents `B` and Weil point `s₀` (4 conjuncts). -/
def IsAdmissibleRegPoly {F : Type*} [Field F]
    (B : Finset F) (s₀ : F) (P : Polynomial F) : Prop :=
  Monic P ∧ (∀ s, eval (-s) P = eval s P) ∧
    (∀ a ∈ B, eval a P = 0 ∧ eval (-a) P = 0) ∧ eval s₀ P ≠ 0

/-- Definitional unfolding of `IsAdmissibleRegPoly`. -/
@[scoped simp] theorem isAdmissibleRegPoly_iff {F : Type*} [Field F]
    {B : Finset F} {s₀ : F} {P : Polynomial F} :
    IsAdmissibleRegPoly B s₀ P ↔
      Monic P ∧ (∀ s, eval (-s) P = eval s P) ∧
        (∀ a ∈ B, eval a P = 0 ∧ eval (-a) P = 0) ∧ eval s₀ P ≠ 0 :=
  Iff.rfl

/-- `regPoly B` satisfies `IsAdmissibleRegPoly B s₀` iff `s₀` avoids `±a` for all `a ∈ B`. -/
theorem isAdmissibleRegPoly_regPoly {F : Type*} [Field F] (B : Finset F) (s₀ : F) :
    IsAdmissibleRegPoly B s₀ (regPoly B) ↔ ∀ a ∈ B, s₀ ≠ a ∧ s₀ ≠ -a := by
  rw [isAdmissibleRegPoly_iff, eval_regPoly_ne_zero_iff]
  refine ⟨fun h ↦ h.2.2.2, fun h ↦ ⟨monic_regPoly B, eval_neg_regPoly B, ?_, h⟩⟩
  intro a ha
  exact ⟨eval_regPoly_eq_zero_of_mem ha, eval_regPoly_neg_zero_of_mem ha⟩

/-- `krRegPoly F r m` is always admissible for `(admBoundaryExps F r m, weilPoint F r m)`. -/
theorem isAdmissibleRegPoly_kr {F : Type*} [Field F] [CharZero F] (r m : ℕ) :
    IsAdmissibleRegPoly (admBoundaryExps F r m) (weilPoint F r m) (krRegPoly F r m) := by
  rw [krRegPoly, isAdmissibleRegPoly_regPoly]
  intro a ha
  exact weilPoint_not_in_admExps r m ha

/-- Axiomatic admissibility predicate for an unramified spherical Hecke regularizer `H` at residue
cardinality `q` attached to `B` and `s₀` (4 conjuncts). -/
def IsSphericalHeckeReg (q : ℝ) (B : Finset ℂ) (s₀ : ℂ) (H : ℂ → ℂ) : Prop :=
  1 < q ∧ (∀ s, H (-s) = H s) ∧
    (∀ α ∈ B, H α = 0 ∧ H (-α) = 0) ∧ H s₀ ≠ 0

/-- Definitional unfolding of `IsSphericalHeckeReg`. -/
@[scoped simp] theorem isSphericalHeckeReg_iff {q : ℝ} {B : Finset ℂ} {s₀ : ℂ} {H : ℂ → ℂ} :
    IsSphericalHeckeReg q B s₀ H ↔
      1 < q ∧ (∀ s, H (-s) = H s) ∧
        (∀ α ∈ B, H α = 0 ∧ H (-α) = 0) ∧ H s₀ ≠ 0 :=
  Iff.rfl

/-- For `1 < q`, `heckeRegC q (admBoundaryExps ℂ r m)` satisfies `IsSphericalHeckeReg`. -/
theorem isSphericalHeckeReg_adm {q : ℝ} (hq : 1 < q) (r m : ℕ) :
    IsSphericalHeckeReg q (admBoundaryExps ℂ r m) (weilPoint ℂ r m)
      (heckeRegC q (admBoundaryExps ℂ r m)) :=
  ⟨hq, heckeRegC_neg q _,
    fun _ hα ↦ ⟨heckeRegC_eq_zero_of_mem q hα, heckeRegC_neg_zero_of_mem q hα⟩,
    heckeRegC_adm_weil_ne_zero hq r m⟩

/-- Closed rank-`2` Siegel Levi determinant-norm character on `Fin 2 → Multiplicative ℝ`. -/
def rank2LeviDetNorm (g : Fin 2 → Multiplicative ℝ) : ℝ :=
  Real.exp (Multiplicative.toAdd (g 0) + Multiplicative.toAdd (g 1))

/-- Closed rank-`3` Siegel Levi determinant-norm character on `Fin 3 → Multiplicative ℝ`. -/
def rank3LeviDetNorm (g : Fin 3 → Multiplicative ℝ) : ℝ :=
  Real.exp (Multiplicative.toAdd (g 0) + Multiplicative.toAdd (g 1) +
    Multiplicative.toAdd (g 2))

/-- Concrete group example for `IsSiegelLeviNorm` via `Real.exp` on `Multiplicative ℝ`. -/
theorem isSiegelLeviNorm_mulRealExp :
    IsSiegelLeviNorm (fun g : Multiplicative ℝ ↦ Real.exp (Multiplicative.toAdd g)) := by
  refine ⟨fun g ↦ Real.exp_pos _, fun g₁ g₂ ↦ ?_⟩
  dsimp only
  rw [toAdd_mul, Real.exp_add]

/-- Higher-rank ground realizations of `IsSiegelLeviNorm` on rank-`2` and rank-`3` diagonal
Siegel Levi tori. -/
theorem isSiegelLeviNorm_rank2_rank3 :
    IsSiegelLeviNorm rank2LeviDetNorm ∧ IsSiegelLeviNorm rank3LeviDetNorm := by
  refine ⟨⟨fun g ↦ Real.exp_pos _, fun g₁ g₂ ↦ ?_⟩, ⟨fun g ↦ Real.exp_pos _, fun g₁ g₂ ↦ ?_⟩⟩
  · dsimp [rank2LeviDetNorm]
    rw [← Real.exp_add]
    congr 1
    ring
  · dsimp [rank3LeviDetNorm]
    rw [← Real.exp_add]
    congr 1
    ring

/-- Sharpness: the logarithmic map `Multiplicative.toAdd` on `Multiplicative ℝ` fails
`IsSiegelLeviNorm` because it vanishes at `1`. -/
theorem not_isSiegelLeviNorm_toAdd :
    ¬ IsSiegelLeviNorm (Multiplicative.toAdd : Multiplicative ℝ → ℝ) := by
  intro h
  have h1 : (0 : ℝ) < Multiplicative.toAdd (1 : Multiplicative ℝ) := h.1 1
  simp at h1

/-- Sharpness (intermediate-range Weyl resonance): when `r < m ∧ m ≤ 2 * r`, NO polynomial `P`
satisfies `IsAdmissibleRegPoly` for the unpunctured spectrum `boundaryExps F r m`. -/
theorem not_isAdmissibleRegPoly_inter {F : Type*} [Field F] [CharZero F] {r m : ℕ}
    (hgt : r < m) (hle : m ≤ 2 * r) (P : Polynomial F) :
    ¬ IsAdmissibleRegPoly (boundaryExps F r m) (weilPoint F r m) P := by
  intro hP
  obtain ⟨j, hj, hsum⟩ := (exists_collision_rank_iff r m).mpr ⟨hgt, hle⟩
  have hmem : boundaryExp F r j ∈ boundaryExps F r m := Finset.mem_map.mpr ⟨j, hj, rfl⟩
  have heq : weilPoint F r m = -boundaryExp F r j := (weilPoint_eq_neg_bExp_iff r m j).mpr hsum
  have hz : eval (weilPoint F r m) P = 0 := by
    rw [heq]
    exact (hP.2.2.1 _ hmem).2
  exact hP.2.2.2 hz

/-- Sharpness (omitted boundary exponent): if `a ∈ B` has `a ∉ B₀` and `-a ∉ B₀`, then `regPoly B₀`
fails `IsAdmissibleRegPoly B s₀`. -/
theorem not_isAdmissibleRegPoly_omit {F : Type*} [Field F] {B B₀ : Finset F} {a : F} (s₀ : F)
    (ha : a ∈ B) (hnot : a ∉ B₀) (hnot_neg : -a ∉ B₀) :
    ¬ IsAdmissibleRegPoly B s₀ (regPoly B₀) := by
  intro h
  have hne : eval a (regPoly B₀) ≠ 0 := by
    rw [eval_regPoly_ne_zero_iff]
    intro b hb
    refine ⟨fun hab ↦ hnot (hab ▸ hb), fun hab ↦ hnot_neg ?_⟩
    have hba : b = -a := by linear_combination hab
    exact hba ▸ hb
  exact hne (h.2.2.1 a ha).1

/-- Sharpness (Hecke intermediate-range Weyl resonance): when `r < m ∧ m ≤ 2 * r`, NO multiplier
`H` satisfies `IsSphericalHeckeReg` on the unpunctured spectrum `boundaryExps ℂ r m`. -/
theorem not_isSphericalHeckeReg_inter {r m : ℕ} (hgt : r < m) (hle : m ≤ 2 * r)
    (q : ℝ) (H : ℂ → ℂ) :
    ¬ IsSphericalHeckeReg q (boundaryExps ℂ r m) (weilPoint ℂ r m) H := by
  intro hH
  obtain ⟨j, hj, hsum⟩ := (exists_collision_rank_iff r m).mpr ⟨hgt, hle⟩
  have hmem : boundaryExp ℂ r j ∈ boundaryExps ℂ r m := Finset.mem_map.mpr ⟨j, hj, rfl⟩
  have heq : weilPoint ℂ r m = -boundaryExp ℂ r j := (weilPoint_eq_neg_bExp_iff r m j).mpr hsum
  have hz : H (weilPoint ℂ r m) = 0 := by
    rw [heq]
    exact (hH.2.2.1 _ hmem).2
  exact hH.2.2.2 hz

/-- Sharpness (degenerate residue base): when `q ≤ 1`, no `H` satisfies `IsSphericalHeckeReg`. -/
theorem not_isSphericalHeckeReg_le_one {q : ℝ} (hq : q ≤ 1) (B : Finset ℂ) (s₀ : ℂ) (H : ℂ → ℂ) :
    ¬ IsSphericalHeckeReg q B s₀ H := by
  intro hH
  linarith [hH.1]

/-- Closed central polynomial regularizer for `(r, m) = (2, 6)` over `ℂ` (convergence range). -/
def krPolyRank2Dim6 : Polynomial ℂ :=
  krRegPoly ℂ 2 6

/-- Closed central polynomial regularizer for `(r, m) = (2, 2)` over `ℂ` (self-dual rank). -/
def krPolyRank2Dim2 : Polynomial ℂ :=
  krRegPoly ℂ 2 2

/-- Closed central polynomial regularizer for `(r, m) = (3, 8)` over `ℂ` (convergence range). -/
def krPolyRank3Dim8 : Polynomial ℂ :=
  krRegPoly ℂ 3 8

/-- Closed central polynomial regularizer for `(r, m) = (4, 10)` over `ℂ` (convergence range). -/
def krPolyRank4Dim10 : Polynomial ℂ :=
  krRegPoly ℂ 4 10

/-- Closed central polynomial regularizer for `(r, m) = (2, 3)` over `ℂ` (intermediate range). -/
def krPolyRank2Dim3 : Polynomial ℂ :=
  krRegPoly ℂ 2 3

/-- Closed spherical Hecke regularizer at prime `q = 3` for `(r, m) = (2, 6)`. -/
def heckeRegPrime3Rank2Dim6 : ℂ → ℂ :=
  heckeRegC 3 (boundaryExps ℂ 2 6)

/-- Closed spherical Hecke regularizer at prime `q = 5` for `(r, m) = (3, 8)`. -/
def heckeRegPrime5Rank3Dim8 : ℂ → ℂ :=
  heckeRegC 5 (boundaryExps ℂ 3 8)

private lemma admExps_eq_boundaryExps_of_gt (r m : ℕ) (hconv : 2 * r < m) :
    admBoundaryExps ℂ r m = boundaryExps ℂ r m := by
  simp [admBoundaryExps, boundaryExps, admBoundaryRanks_eq_of_gt hconv]

private lemma admExps_eq_boundaryExps_of_le (r m : ℕ) (hle : m ≤ r) :
    admBoundaryExps ℂ r m = boundaryExps ℂ r m := by
  simp [admBoundaryExps, boundaryExps, admBoundaryRanks_eq_of_le hle]

private lemma eval_krRegPoly_range_eq (r m k : ℕ)
    (heq : admBoundaryRanks r m = Finset.range k) :
    eval (weilPoint ℂ r m) (krRegPoly ℂ r m) =
      ∏ j ∈ Finset.range k, (weilPoint ℂ r m ^ 2 - boundaryExp ℂ r j ^ 2) := by
  rw [krRegPoly, eval_regPoly_prod, admBoundaryExps, heq, Finset.prod_map]
  rfl

private lemma natDegree_krRegPoly_eq (r m : ℕ) :
    natDegree (krRegPoly ℂ r m) = 2 * (admBoundaryRanks r m).card := by
  rw [krRegPoly, natDegree_regPoly, card_admBoundaryExps]

/-- Ground verification for `krPolyRank2Dim6`: admissibility, `P(2) = 45 / 4`, and degree `4`. -/
theorem ground_krPolyRank2Dim6 :
    IsAdmissibleRegPoly (boundaryExps ℂ 2 6) (weilPoint ℂ 2 6) krPolyRank2Dim6 ∧
      eval (weilPoint ℂ 2 6) krPolyRank2Dim6 = 45 / 4 ∧
      natDegree krPolyRank2Dim6 = 4 := by
  have hadm : IsAdmissibleRegPoly (boundaryExps ℂ 2 6) (weilPoint ℂ 2 6) krPolyRank2Dim6 := by
    rw [← admExps_eq_boundaryExps_of_gt 2 6 (by omega)]
    exact isAdmissibleRegPoly_kr 2 6
  have hrng : admBoundaryRanks 2 6 = Finset.range 2 := by
    rw [admBoundaryRanks_eq_of_gt (by omega), boundaryRanks_eq_range_of_le (by omega)]
  refine ⟨hadm, ?_, ?_⟩
  · rw [krPolyRank2Dim6, eval_krRegPoly_range_eq 2 6 2 hrng]
    norm_num [Finset.prod_range_succ, weilPoint, boundaryExp]
  · rw [krPolyRank2Dim6, natDegree_krRegPoly_eq, hrng]
    norm_num

/-- Ground verification for `krPolyRank2Dim2`: admissibility, `P(0) = 1 / 4`, and degree `4`. -/
theorem ground_krPolyRank2Dim2 :
    IsAdmissibleRegPoly (boundaryExps ℂ 2 2) (weilPoint ℂ 2 2) krPolyRank2Dim2 ∧
      eval (weilPoint ℂ 2 2) krPolyRank2Dim2 = 1 / 4 ∧
      natDegree krPolyRank2Dim2 = 4 := by
  have hadm : IsAdmissibleRegPoly (boundaryExps ℂ 2 2) (weilPoint ℂ 2 2) krPolyRank2Dim2 := by
    rw [← admExps_eq_boundaryExps_of_le 2 2 (by omega)]
    exact isAdmissibleRegPoly_kr 2 2
  have hrng : admBoundaryRanks 2 2 = Finset.range 2 := by
    rw [admBoundaryRanks_eq_of_le (by omega), boundaryRanks_eq_range_of_le (by omega)]
  refine ⟨hadm, ?_, ?_⟩
  · rw [krPolyRank2Dim2, eval_krRegPoly_range_eq 2 2 2 hrng]
    norm_num [Finset.prod_range_succ, weilPoint, boundaryExp]
  · rw [krPolyRank2Dim2, natDegree_krRegPoly_eq, hrng]
    norm_num

/-- Ground verification for `krPolyRank3Dim8`: admissibility, `P(5/2) = 126`, and degree `6`. -/
theorem ground_krPolyRank3Dim8 :
    IsAdmissibleRegPoly (boundaryExps ℂ 3 8) (weilPoint ℂ 3 8) krPolyRank3Dim8 ∧
      eval (weilPoint ℂ 3 8) krPolyRank3Dim8 = 126 ∧
      natDegree krPolyRank3Dim8 = 6 := by
  have hadm : IsAdmissibleRegPoly (boundaryExps ℂ 3 8) (weilPoint ℂ 3 8) krPolyRank3Dim8 := by
    rw [← admExps_eq_boundaryExps_of_gt 3 8 (by omega)]
    exact isAdmissibleRegPoly_kr 3 8
  have hrng : admBoundaryRanks 3 8 = Finset.range 3 := by
    rw [admBoundaryRanks_eq_of_gt (by omega), boundaryRanks_eq_range_of_le (by omega)]
  refine ⟨hadm, ?_, ?_⟩
  · rw [krPolyRank3Dim8, eval_krRegPoly_range_eq 3 8 3 hrng]
    norm_num [Finset.prod_range_succ, weilPoint, boundaryExp]
  · rw [krPolyRank3Dim8, natDegree_krRegPoly_eq, hrng]
    norm_num

/-- Ground verification for `krPolyRank4Dim10`: admissibility, `P(3) = 4725 / 2`, and degree `8`. -/
theorem ground_krPolyRank4Dim10 :
    IsAdmissibleRegPoly (boundaryExps ℂ 4 10) (weilPoint ℂ 4 10) krPolyRank4Dim10 ∧
      eval (weilPoint ℂ 4 10) krPolyRank4Dim10 = 4725 / 2 ∧
      natDegree krPolyRank4Dim10 = 8 := by
  have hadm : IsAdmissibleRegPoly (boundaryExps ℂ 4 10) (weilPoint ℂ 4 10) krPolyRank4Dim10 := by
    rw [← admExps_eq_boundaryExps_of_gt 4 10 (by omega)]
    exact isAdmissibleRegPoly_kr 4 10
  have hrng : admBoundaryRanks 4 10 = Finset.range 4 := by
    rw [admBoundaryRanks_eq_of_gt (by omega), boundaryRanks_eq_range_of_le (by omega)]
  refine ⟨hadm, ?_, ?_⟩
  · rw [krPolyRank4Dim10, eval_krRegPoly_range_eq 4 10 4 hrng]
    norm_num [Finset.prod_range_succ, weilPoint, boundaryExp]
  · rw [krPolyRank4Dim10, natDegree_krRegPoly_eq, hrng]
    norm_num

/-- Ground verification for punctured intermediate regularizer `krPolyRank2Dim3` at `(2, 3)`:
admissibility on `admBoundaryExps ℂ 2 3`, `P(1/2) = -3 / 4`, and degree `2`. -/
theorem ground_krPolyRank2Dim3 :
    IsAdmissibleRegPoly (admBoundaryExps ℂ 2 3) (weilPoint ℂ 2 3) krPolyRank2Dim3 ∧
      eval (weilPoint ℂ 2 3) krPolyRank2Dim3 = -3 / 4 ∧
      natDegree krPolyRank2Dim3 = 2 := by
  have hrng : admBoundaryRanks 2 3 = Finset.range 1 := by
    ext j
    rw [mem_admBoundaryRanks, mem_boundaryRanks, Finset.mem_range]
    omega
  refine ⟨isAdmissibleRegPoly_kr 2 3, ?_, ?_⟩
  · rw [krPolyRank2Dim3, eval_krRegPoly_range_eq 2 3 1 hrng]
    norm_num [Finset.prod_range_succ, weilPoint, boundaryExp]
  · rw [krPolyRank2Dim3, natDegree_krRegPoly_eq, hrng]
    norm_num

/-- Ground verification for `symShiftEnd` on `unramMode 2 1` (`5 / 2`) and `unramMode 3 1`
(`10 / 3`) at `k = 0`. -/
theorem ground_symShiftEnd :
    symShiftEnd (unramMode 2 1) 0 = 5 / 2 ∧
      symShiftEnd (unramMode 3 1) 0 = 10 / 3 := by
  constructor
  · have h2 := congrFun (symShiftEnd_unramMode (q := 2) (by norm_num) 1) 0
    rw [h2]
    simp only [Pi.smul_apply, smul_eq_mul, unramMode, Complex.cpow_neg, Complex.cpow_one]
    norm_num
  · have h := congrFun (symShiftEnd_unramMode (q := 3) (by norm_num) 1) 0
    rw [h]
    simp only [Pi.smul_apply, smul_eq_mul, unramMode, Complex.cpow_neg, Complex.cpow_one]
    norm_num

/-- Ground verification for `heckeRegPrime3Rank2Dim6` at prime `q = 3` and `(r, m) = (2, 6)`. -/
theorem ground_heckePrime3Rank2Dim6 :
    IsSphericalHeckeReg 3 (boundaryExps ℂ 2 6) (weilPoint ℂ 2 6) heckeRegPrime3Rank2Dim6 ∧
      heckeRegPrime3Rank2Dim6 (weilPoint ℂ 2 6) ≠ 0 := by
  have hadm : IsSphericalHeckeReg 3 (boundaryExps ℂ 2 6) (weilPoint ℂ 2 6)
      heckeRegPrime3Rank2Dim6 := by
    rw [heckeRegPrime3Rank2Dim6, ← admExps_eq_boundaryExps_of_gt 2 6 (by omega)]
    exact isSphericalHeckeReg_adm (by norm_num) 2 6
  exact ⟨hadm, hadm.2.2.2⟩

/-- Ground verification for `heckeRegPrime5Rank3Dim8` at prime `q = 5` and `(r, m) = (3, 8)`. -/
theorem ground_heckePrime5Rank3Dim8 :
    IsSphericalHeckeReg 5 (boundaryExps ℂ 3 8) (weilPoint ℂ 3 8) heckeRegPrime5Rank3Dim8 ∧
      heckeRegPrime5Rank3Dim8 (weilPoint ℂ 3 8) ≠ 0 := by
  have hadm : IsSphericalHeckeReg 5 (boundaryExps ℂ 3 8) (weilPoint ℂ 3 8)
      heckeRegPrime5Rank3Dim8 := by
    rw [heckeRegPrime5Rank3Dim8, ← admExps_eq_boundaryExps_of_gt 3 8 (by omega)]
    exact isSphericalHeckeReg_adm (by norm_num) 3 8
  exact ⟨hadm, hadm.2.2.2⟩

/-- Closed ground action of `heckeRegEnd` at `(q, r, m) = (3, 2, 6)` and `(5, 3, 8)` on radial Weil
eigenmodes at `k = 0`. -/
theorem ground_heckeRegEnd_weil :
    heckeRegEnd 3 (admBoundaryExps ℂ 2 6) (unramMode 3 (weilPoint ℂ 2 6)) 0 =
        heckeRegPrime3Rank2Dim6 (weilPoint ℂ 2 6) ∧
      heckeRegEnd 5 (admBoundaryExps ℂ 3 8) (unramMode 5 (weilPoint ℂ 3 8)) 0 =
        heckeRegPrime5Rank3Dim8 (weilPoint ℂ 3 8) := by
  constructor
  · rw [heckeRegEnd_unramMode (by norm_num), unramMode, Int.cast_zero, zero_mul,
      Complex.cpow_zero, mul_one, heckeRegPrime3Rank2Dim6,
      admExps_eq_boundaryExps_of_gt 2 6 (by omega)]
  · rw [heckeRegEnd_unramMode (by norm_num), unramMode, Int.cast_zero, zero_mul,
      Complex.cpow_zero, mul_one, heckeRegPrime5Rank3Dim8,
      admExps_eq_boundaryExps_of_gt 3 8 (by omega)]

end NumberTheory.Automorphic.SphericalThetaRegularizer
