module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Field.Rat
public import Mathlib.Algebra.Module.LinearMap.End
public import Mathlib.Algebra.Module.Submodule.Range
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Data.Nat.GCD.Basic
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

namespace NumberTheory.GaloisRepresentations.SimpleShimuraEtale

/-- Arithmetic and PEL signature invariants of a Kottwitz--Harris--Taylor simple unitary Shimura
variety of signature `(1, rank - 1) × (0, rank)^(realDeg - 1)` attached to a division algebra of
degree `rank ≥ 2` over a CM field of totally real degree `realDeg ≥ 1`. -/
structure SimplePelShimura where
  /-- Unitary rank `n ≥ 2` of the central simple CM division algebra (`dim_E B = n^2`). -/
  rank : ℕ
  /-- Totally real degree `g = [F^+ : ℚ] ≥ 1` of the maximal totally real subfield `F^+`. -/
  realDeg : ℕ
  /-- Tame level modulus `N ≥ 1` of the neat open compact subgroup `U ⊂ G(𝔸_f)`. -/
  levelNorm : ℕ
  /-- Odd rational prime `ℓ ≥ 3` of the `ℓ`-adic étale coefficient sheaf `ℒ_ξ`. -/
  ellPrime : ℕ
  /-- Residue cardinality `q_w ≥ 2` of a split good unramified place `w` of the CM field `E`. -/
  goodNorm : ℕ
  /-- Nonnegative algebraic weight shift `m ≥ 0` of the regular algebraic cocharacter `ξ`. -/
  weightShift : ℕ

/-- Coordinatewise extensionality for `SimplePelShimura` across all six invariants. -/
@[scoped ext]
theorem simplePelShimura_ext {X Y : SimplePelShimura}
    (hr : X.rank = Y.rank) (hg : X.realDeg = Y.realDeg) (hl : X.levelNorm = Y.levelNorm)
    (he : X.ellPrime = Y.ellPrime) (hq : X.goodNorm = Y.goodNorm)
    (hw : X.weightShift = Y.weightShift) : X = Y := by
  cases X
  cases Y
  simp only [SimplePelShimura.mk.injEq]
  exact ⟨hr, hg, hl, he, hq, hw⟩

/-- Anisotropic unitary division-algebra bounds `2 ≤ rank`, `1 ≤ realDeg`, `3 ≤ ellPrime`, and
`2 ≤ goodNorm` ensuring compactness of `X_U` and middle étale degree `rank - 1 ≥ 1`. -/
def IsSimpleAnisotropic (X : SimplePelShimura) : Prop :=
  2 ≤ X.rank ∧ 1 ≤ X.realDeg ∧ 3 ≤ X.ellPrime ∧ 2 ≤ X.goodNorm

/-- Tame level and split unramified place condition `1 ≤ N`, `¬ (ℓ ∣ N)`, and `gcd(q_w, N * ℓ) = 1`
at which local base-change and Frobenius-Hecke Satake parameters are unramified. -/
def IsUnramifiedGoodPlace (X : SimplePelShimura) : Prop :=
  1 ≤ X.levelNorm ∧ ¬ X.ellPrime ∣ X.levelNorm ∧
    Nat.Coprime X.goodNorm (X.levelNorm * X.ellPrime)

/-- Relative complex dimension and middle étale cohomological degree `d = rank - 1` of the unitary
PEL Shimura variety of signature `(1, rank - 1) × (0, rank)^(realDeg - 1)`. -/
def shimuraDim (X : SimplePelShimura) : ℕ :=
  X.rank - 1

/-- Dimension `rank ^ 2` of the central simple division algebra over the CM field `E`. -/
def divAlgDim (X : SimplePelShimura) : ℕ :=
  X.rank ^ 2

/-- Effective pure Weil/Tate weight `(rank - 1) + 2 * weightShift` of middle-degree étale
cohomology `H^{rank - 1}_{ét}(X_{U, Ē}, ℒ_ξ)` at good unramified places. -/
def tateShiftExp (X : SimplePelShimura) : ℕ :=
  shimuraDim X + 2 * X.weightShift

/-- Reconstructing `rank = shimuraDim X + 1` for any anisotropic unitary Shimura datum. -/
@[scoped simp]
theorem shimuraDim_add_one {X : SimplePelShimura} (hX : IsSimpleAnisotropic X) :
    shimuraDim X + 1 = X.rank := by
  have hr : 2 ≤ X.rank := hX.1
  rw [shimuraDim]
  omega

/-- Strict positivity `1 ≤ shimuraDim X` of the middle étale degree when `2 ≤ X.rank`. -/
theorem one_le_shimuraDim {X : SimplePelShimura} (hX : IsSimpleAnisotropic X) :
    1 ≤ shimuraDim X := by
  have hr : 2 ≤ X.rank := hX.1
  rw [shimuraDim]
  omega

/-- Lower bound `4 ≤ divAlgDim X` on the `E`-dimension of a division algebra of rank `≥ 2`. -/
theorem four_le_divAlgDim {X : SimplePelShimura} (hX : IsSimpleAnisotropic X) :
    4 ≤ divAlgDim X := by
  have hr : 2 ≤ X.rank := hX.1
  rw [divAlgDim]
  nlinarith

/-- Strict lower bound `1 < X.goodNorm` on the residue cardinality of any good place. -/
theorem one_lt_goodNorm {X : SimplePelShimura} (hX : IsSimpleAnisotropic X) :
    1 < X.goodNorm :=
  Nat.lt_of_lt_of_le (by decide : 1 < 2) hX.2.2.2

/-- Coprimality of `X.goodNorm` to both `X.levelNorm` and `X.ellPrime` at unramified good places. -/
theorem coprime_goodNorm_factors {X : SimplePelShimura} (hU : IsUnramifiedGoodPlace X) :
    Nat.Coprime X.goodNorm X.levelNorm ∧ Nat.Coprime X.goodNorm X.ellPrime :=
  Nat.coprime_mul_iff_right.mp hU.2.2

/-- Real manifold dimension `2 * shimuraDim X` of the complex Shimura variety `X_U(ℂ)`. -/
def realShimuraDim (X : SimplePelShimura) : ℕ := 2 * shimuraDim X

/-- Total negative archimedean Hermitian signature `(rank - 1) + (realDeg - 1) * rank`. -/
def negSigSum (X : SimplePelShimura) : ℕ := X.realDeg * X.rank - 1

/-- Unitary Kottwitz middle-degree sign `(-1) ^ shimuraDim X = (-1) ^ (rank - 1)`. -/
def unitaryKottwitzSign (X : SimplePelShimura) : ℤ := (-1 : ℤ) ^ shimuraDim X

/-- Rank-incremented unitary PEL Shimura datum shifting `rank` to `rank + 1`. -/
def succRankShimura (X : SimplePelShimura) : SimplePelShimura := { X with rank := X.rank + 1 }

/-- Anisotropic Hermitian core rank `rank - 2 * isoRank` of a Witt decomposition. -/
def anisoCoreRank (X : SimplePelShimura) (isoRank : ℕ) : ℕ := X.rank - 2 * isoRank

/-- Reductive Levi block count `isoRank + anisoCoreRank X isoRank` of a rational parabolic. -/
def leviBlockCount (X : SimplePelShimura) (isoRank : ℕ) : ℕ := isoRank + anisoCoreRank X isoRank

/-- Exclusion of `ℓ = 2` for any anisotropic unitary Shimura datum (`3 ≤ X.ellPrime`). -/
theorem ellPrime_ne_two {X : SimplePelShimura} (hX : IsSimpleAnisotropic X) : X.ellPrime ≠ 2 := by
  have he : 3 ≤ X.ellPrime := hX.2.2.1
  omega

/-- Oddness of `X.ellPrime` whenever `X.ellPrime` is prime and `IsSimpleAnisotropic X` holds. -/
theorem odd_ellPrime (X : SimplePelShimura) [Fact X.ellPrime.Prime]
    (hX : IsSimpleAnisotropic X) : Odd X.ellPrime := by
  have hp : X.ellPrime.Prime := Fact.out
  exact hp.odd_of_ne_two (ellPrime_ne_two hX)

/-- Non-divisibility `¬ (X.ellPrime ∣ X.goodNorm)` at a split good place when `X.ellPrime` is
prime, ensuring invertibility of the Frobenius norm `q_w` in `ℚ_ℓ`. -/
theorem not_ellPrime_dvd_goodNorm (X : SimplePelShimura) [Fact X.ellPrime.Prime]
    (hU : IsUnramifiedGoodPlace X) : ¬ X.ellPrime ∣ X.goodNorm := by
  have hp : X.ellPrime.Prime := Fact.out
  have hcop : Nat.Coprime X.ellPrime X.goodNorm := (coprime_goodNorm_factors hU).2.symm
  intro hdvd
  have hgcd : X.ellPrime ∣ Nat.gcd X.ellPrime X.goodNorm := Nat.dvd_gcd dvd_rfl hdvd
  rw [hcop.gcd_eq_one] at hgcd
  exact hp.not_dvd_one hgcd

/-- Strict positivity of the tame level modulus and nonvanishing of the good split residue norm. -/
theorem levelNorm_and_goodNorm_pos {X : SimplePelShimura} (hX : IsSimpleAnisotropic X)
    (hU : IsUnramifiedGoodPlace X) : 0 < X.levelNorm ∧ X.goodNorm ≠ 0 := by
  have hl : 1 ≤ X.levelNorm := hU.1
  have hq : 2 ≤ X.goodNorm := hX.2.2.2
  exact ⟨by omega, by omega⟩

/-- Real dimension lower bound `2 ≤ realShimuraDim X`, parity, and top degree reconstruction
`realShimuraDim X + 2 = 2 * X.rank` for an anisotropic unitary Shimura variety. -/
theorem realShimuraDim_props {X : SimplePelShimura} (hX : IsSimpleAnisotropic X) :
    2 ≤ realShimuraDim X ∧ Even (realShimuraDim X) ∧ realShimuraDim X + 2 = 2 * X.rank := by
  have hd : 1 ≤ shimuraDim X := one_le_shimuraDim hX
  have hr : shimuraDim X + 1 = X.rank := shimuraDim_add_one hX
  rw [realShimuraDim]
  exact ⟨by omega, ⟨shimuraDim X, by rw [two_mul]⟩, by omega⟩

/-- Archimedean signature decomposition splitting `negSigSum X` into `shimuraDim X` at the
distinguished `(1, n - 1)` place plus `(realDeg - 1) * rank` across the compact `(0, n)` places. -/
theorem negSigSum_archimedean_decomp {X : SimplePelShimura} (hX : IsSimpleAnisotropic X) :
    1 ≤ X.realDeg * X.rank ∧
      negSigSum X = shimuraDim X + (X.realDeg - 1) * X.rank ∧
      1 + negSigSum X = X.realDeg * X.rank := by
  have hr : 2 ≤ X.rank := hX.1
  have hg : 1 ≤ X.realDeg := hX.2.1
  have hprod : 2 ≤ X.realDeg * X.rank := by nlinarith
  rw [negSigSum, shimuraDim]
  refine ⟨by omega, ?_, by omega⟩
  have hmul : X.realDeg * X.rank = X.rank + (X.realDeg - 1) * X.rank := by
    cases hdeg : X.realDeg with
    | zero => omega
    | succ k =>
      simp only [Nat.add_sub_cancel]
      ring
  omega

/-- Lower bound `shimuraDim X ≤ tateShiftExp X` and recovery of `2 * X.weightShift`. -/
theorem tateShiftExp_diff_shimuraDim (X : SimplePelShimura) :
    shimuraDim X ≤ tateShiftExp X ∧ tateShiftExp X - shimuraDim X = 2 * X.weightShift := by
  rw [tateShiftExp]
  exact ⟨by omega, by omega⟩

/-- Parity invariance `Even (tateShiftExp X) ↔ Even (shimuraDim X)` of the pure Weil weight. -/
theorem even_tateShiftExp_iff (X : SimplePelShimura) :
    Even (tateShiftExp X) ↔ Even (shimuraDim X) := by
  rw [tateShiftExp]
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨k - X.weightShift, by omega⟩
  · rintro ⟨k, hk⟩
    exact ⟨k + X.weightShift, by omega⟩

/-- Oddness equivalence between `tateShiftExp X` and `shimuraDim X`. -/
theorem odd_tateShiftExp_iff (X : SimplePelShimura) :
    Odd (tateShiftExp X) ↔ Odd (shimuraDim X) := by
  rw [← Nat.not_even_iff_odd, ← Nat.not_even_iff_odd]
  exact not_congr (even_tateShiftExp_iff X)

/-- Joint monotonicity of `tateShiftExp` in `(rank, weightShift)`. -/
theorem tateShiftExp_monotonicity {X Y : SimplePelShimura}
    (hr : X.rank ≤ Y.rank) (hw : X.weightShift ≤ Y.weightShift) :
    tateShiftExp X ≤ tateShiftExp Y := by
  rw [tateShiftExp, tateShiftExp, shimuraDim, shimuraDim]
  omega

/-- Strict increase of `tateShiftExp` by at least `2` when `weightShift` strictly increases. -/
theorem tateShiftExp_strict_step {X Y : SimplePelShimura}
    (hr : X.rank ≤ Y.rank) (hw : X.weightShift < Y.weightShift) :
    tateShiftExp X + 2 ≤ tateShiftExp Y := by
  rw [tateShiftExp, tateShiftExp, shimuraDim, shimuraDim]
  omega

/-- Increment `shimuraDim (succRankShimura X) = shimuraDim X + 1` under rank shift. -/
@[scoped simp]
theorem shimuraDim_succRank {X : SimplePelShimura} (hX : IsSimpleAnisotropic X) :
    shimuraDim (succRankShimura X) = shimuraDim X + 1 := by
  have hr : 2 ≤ X.rank := hX.1
  rw [succRankShimura, shimuraDim, shimuraDim]
  dsimp only
  omega

/-- Anisotropy preservation and division-algebra dimension step `(n + 1)^2 = n^2 + 2n + 1`. -/
theorem succRankShimura_anisotropic_divAlg {X : SimplePelShimura} (hX : IsSimpleAnisotropic X) :
    IsSimpleAnisotropic (succRankShimura X) ∧
      divAlgDim (succRankShimura X) = divAlgDim X + 2 * X.rank + 1 := by
  refine ⟨?_, ?_⟩
  · unfold IsSimpleAnisotropic succRankShimura
    dsimp only
    exact ⟨by linarith [hX.1], hX.2.1, hX.2.2.1, hX.2.2.2⟩
  · rw [divAlgDim, divAlgDim, succRankShimura]
    dsimp only
    ring

/-- Involution property `e(G_∞)^2 = 1` of the unitary Kottwitz sign. -/
theorem unitaryKottwitzSign_sq (X : SimplePelShimura) :
    unitaryKottwitzSign X * unitaryKottwitzSign X = 1 := by
  rw [unitaryKottwitzSign, ← pow_add, ← two_mul, pow_mul]
  norm_num

/-- Exact sign alternation `unitaryKottwitzSign (succRankShimura X) = -unitaryKottwitzSign X`. -/
theorem unitaryKottwitzSign_succRank {X : SimplePelShimura} (hX : IsSimpleAnisotropic X) :
    unitaryKottwitzSign (succRankShimura X) = -unitaryKottwitzSign X := by
  rw [unitaryKottwitzSign, unitaryKottwitzSign, shimuraDim_succRank hX, pow_succ]
  ring

/-- Positivity criterion `unitaryKottwitzSign X = 1 ↔ Even (shimuraDim X)`. -/
theorem unitaryKottwitzSign_eq_one_iff (X : SimplePelShimura) :
    unitaryKottwitzSign X = 1 ↔ Even (shimuraDim X) := by
  rw [unitaryKottwitzSign]
  exact neg_one_pow_eq_one_iff_even (by norm_num : (-1 : ℤ) ≠ 1)

/-- Full anisotropic core `anisoCoreRank X 0 = X.rank` in the division-algebra case. -/
@[scoped simp]
theorem anisoCoreRank_zero (X : SimplePelShimura) : anisoCoreRank X 0 = X.rank := by
  rw [anisoCoreRank]
  omega

/-- Witt rank reconstruction and Levi block identity whenever `2 * isoRank ≤ X.rank`. -/
theorem witt_anisoCore_levi_identities {X : SimplePelShimura} {isoRank : ℕ}
    (hr : 2 * isoRank ≤ X.rank) :
    2 * isoRank + anisoCoreRank X isoRank = X.rank ∧
      leviBlockCount X isoRank + isoRank = X.rank := by
  rw [leviBlockCount, anisoCoreRank]
  exact ⟨by omega, by omega⟩

/-- Strict drop `anisoCoreRank X isoRank < X.rank` for positive isotropic rank `1 ≤ isoRank`. -/
theorem anisoCoreRank_lt_of_pos_isotropic {X : SimplePelShimura} {isoRank : ℕ}
    (hpos : 1 ≤ isoRank) (hr : 2 * isoRank ≤ X.rank) :
    anisoCoreRank X isoRank < X.rank := by
  rw [anisoCoreRank]
  omega

/-- Algebraic PEL cocharacter weight `(a_0, …, a_{n-1}, c)` of `ℒ_ξ`. -/
structure PelWeight (n : ℕ) where
  /-- Standard maximal-torus weight coordinates `(a_0, …, a_{n-1}) ∈ ℤ^n`. -/
  coord : Fin n → ℤ
  /-- Central CM similitude weight `c ∈ ℤ` governing global Weil purity. -/
  centralTwist : ℤ

/-- Extensionality for `PelWeight n` from equality of torus coordinates and central twist. -/
@[scoped ext]
theorem pelWeight_ext {n : ℕ} {w v : PelWeight n}
    (hc : ∀ i : Fin n, w.coord i = v.coord i) (ht : w.centralTwist = v.centralTwist) : w = v := by
  cases w
  cases v
  simp only [PelWeight.mk.injEq]
  exact ⟨funext hc, ht⟩

/-- Dominant weight condition `a_0 ≥ a_1 ≥ … ≥ a_{n-1}` on `PelWeight n`. -/
def IsDominantWeight {n : ℕ} (w : PelWeight n) : Prop :=
  ∀ i j : Fin n, i ≤ j → w.coord j ≤ w.coord i

/-- Strictly regular dominant weight condition `a_0 > a_1 > … > a_{n-1}` inside the Weyl chamber. -/
def IsRegularWeight {n : ℕ} (w : PelWeight n) : Prop :=
  ∀ i j : Fin n, i < j → w.coord j < w.coord i

/-- Harish-Chandra / Hodge-Tate number `a_i + (n - 1 - i)` at index `i ∈ Fin n`. -/
def hodgeTateAt {n : ℕ} (w : PelWeight n) (i : Fin n) : ℤ := w.coord i + ((n : ℤ) - 1 - (i : ℕ))

/-- Contragredient / Poincaré-dual cocharacter weight `ξ^∨` via `Fin.rev` reversal. -/
def dualPelWeight {n : ℕ} (w : PelWeight n) : PelWeight n :=
  { coord := fun i => -w.coord (Fin.rev i), centralTwist := -w.centralTwist }

/-- Uniform Tate shift adding `k` to every torus coordinate and `2 * k` to `centralTwist`. -/
def shiftPelWeight {n : ℕ} (k : ℤ) (w : PelWeight n) : PelWeight n :=
  { coord := fun i => w.coord i + k, centralTwist := w.centralTwist + 2 * k }

/-- Canonical strictly regular staircase weight `a_i = -i` with twist `2 * X.weightShift`. -/
def canonPelWeight (X : SimplePelShimura) : PelWeight X.rank :=
  { coord := fun i => -((i : ℕ) : ℤ), centralTwist := 2 * (X.weightShift : ℤ) }

/-- Every strictly regular weight is dominant. -/
theorem isDominantWeight_of_regular {n : ℕ} {w : PelWeight n}
    (hw : IsRegularWeight w) : IsDominantWeight w := by
  intro i j hij
  rcases lt_or_eq_of_le hij with hlt | rfl
  · exact le_of_lt (hw i j hlt)
  · exact le_rfl

/-- Strict regularity of `canonPelWeight X` for every `X : SimplePelShimura`. -/
theorem isRegularWeight_canon (X : SimplePelShimura) : IsRegularWeight (canonPelWeight X) := by
  intro i j hij
  rw [canonPelWeight]
  dsimp only
  have hlt : (i : ℕ) < (j : ℕ) := hij
  omega

/-- Dominance of `canonPelWeight X` for every `X : SimplePelShimura`. -/
theorem isDominantWeight_canon (X : SimplePelShimura) : IsDominantWeight (canonPelWeight X) :=
  isDominantWeight_of_regular (isRegularWeight_canon X)

/-- Quantitative Weyl gap `hodgeTateAt w i - hodgeTateAt w j ≥ j - i`, strict antitone order, and
injectivity of `hodgeTateAt w` for any dominant weight `w`. -/
theorem hodgeTateAt_gap_and_injective {n : ℕ} {w : PelWeight n} (hw : IsDominantWeight w) :
    (∀ i j : Fin n, i ≤ j → ((j : ℕ) : ℤ) - ((i : ℕ) : ℤ) ≤ hodgeTateAt w i - hodgeTateAt w j) ∧
      (∀ i j : Fin n, i < j → hodgeTateAt w j < hodgeTateAt w i) ∧
      Function.Injective (hodgeTateAt w) := by
  have hgap : ∀ i j : Fin n, i ≤ j →
      ((j : ℕ) : ℤ) - ((i : ℕ) : ℤ) ≤ hodgeTateAt w i - hodgeTateAt w j := by
    intro i j hij
    have hdom : w.coord j ≤ w.coord i := hw i j hij
    rw [hodgeTateAt, hodgeTateAt]
    omega
  have hanti : ∀ i j : Fin n, i < j → hodgeTateAt w j < hodgeTateAt w i := by
    intro i j hij
    have hg := hgap i j (le_of_lt hij)
    have hlt : (i : ℕ) < (j : ℕ) := hij
    omega
  refine ⟨hgap, hanti, fun i j heq => ?_⟩
  rcases lt_trichotomy i j with hij | hij | hji
  · exact absurd heq (ne_of_gt (hanti i j hij))
  · exact hij
  · exact absurd heq (ne_of_lt (hanti j i hji))

/-- Double-duality involution `dualPelWeight (dualPelWeight w) = w`. -/
@[scoped simp]
theorem dualPelWeight_dual {n : ℕ} (w : PelWeight n) : dualPelWeight (dualPelWeight w) = w := by
  apply pelWeight_ext
  · intro i
    simp only [dualPelWeight, Fin.rev_rev, neg_neg]
  · simp only [dualPelWeight, neg_neg]

/-- Contragredient reversal preserves both dominance and strict regularity of PEL weights. -/
theorem dualPelWeight_preserves_chambers {n : ℕ} (w : PelWeight n) :
    (IsDominantWeight w → IsDominantWeight (dualPelWeight w)) ∧
      (IsRegularWeight w → IsRegularWeight (dualPelWeight w)) := by
  refine ⟨fun hw i j hij => ?_, fun hw i j hij => ?_⟩
  · have hle := hw (Fin.rev j) (Fin.rev i) (Fin.rev_le_rev.mpr hij)
    simp only [dualPelWeight]
    omega
  · have hlt := hw (Fin.rev j) (Fin.rev i) (Fin.rev_lt_rev.mpr hij)
    simp only [dualPelWeight]
    omega

/-- Poincaré-duality Hodge-Tate pairing law `hodgeTateAt w^∨ i + hodgeTateAt w (rev i) = n - 1`. -/
theorem hodgeTateAt_dual_sum {n : ℕ} (w : PelWeight n) (i : Fin n) :
    hodgeTateAt (dualPelWeight w) i + hodgeTateAt w (Fin.rev i) = (n : ℤ) - 1 := by
  simp only [hodgeTateAt, dualPelWeight, Fin.val_rev]
  have hi : (i : ℕ) + 1 ≤ n := i.isLt
  omega

/-- Additive action, Hodge-Tate translation, and dual anti-equivariance of `shiftPelWeight`. -/
theorem shiftPelWeight_laws {n : ℕ} (k l : ℤ) (w : PelWeight n) :
    shiftPelWeight 0 w = w ∧
      shiftPelWeight k (shiftPelWeight l w) = shiftPelWeight (k + l) w ∧
      (∀ i : Fin n, hodgeTateAt (shiftPelWeight k w) i = hodgeTateAt w i + k) ∧
      dualPelWeight (shiftPelWeight k w) = shiftPelWeight (-k) (dualPelWeight w) := by
  refine ⟨pelWeight_ext (fun i => add_zero (w.coord i)) (add_zero w.centralTwist), ?_, ?_, ?_⟩
  · exact pelWeight_ext (fun _ => by dsimp only [shiftPelWeight]
                                     ring)
      (by dsimp only [shiftPelWeight]
          ring)
  · intro i
    dsimp only [hodgeTateAt, shiftPelWeight]
    ring
  · exact pelWeight_ext (fun _ => by dsimp only [dualPelWeight, shiftPelWeight]
                                     ring)
      (by dsimp only [dualPelWeight, shiftPelWeight]
          ring)

/-- Preservation of `IsDominantWeight` and `IsRegularWeight` under Tate shifts. -/
theorem shiftPelWeight_preserves_chambers {n : ℕ} (k : ℤ) (w : PelWeight n) :
    (IsDominantWeight w → IsDominantWeight (shiftPelWeight k w)) ∧
      (IsRegularWeight w → IsRegularWeight (shiftPelWeight k w)) := by
  refine ⟨fun hw i j hij => ?_, fun hw i j hij => ?_⟩
  · have hle := hw i j hij
    simp only [shiftPelWeight]
    omega
  · have hlt := hw i j hij
    simp only [shiftPelWeight]
    omega

/-- Global Weil purity identity linking Poincaré-dual Hodge-Tate weights plus `centralTwist` on
`canonPelWeight X` directly to `tateShiftExp X = (rank - 1) + 2 * weightShift`. -/
theorem canonPelWeight_purity_sum {X : SimplePelShimura} (hX : IsSimpleAnisotropic X)
    (i : Fin X.rank) :
    hodgeTateAt (dualPelWeight (canonPelWeight X)) i +
        hodgeTateAt (canonPelWeight X) (Fin.rev i) +
        (canonPelWeight X).centralTwist =
      (tateShiftExp X : ℤ) := by
  rw [hodgeTateAt_dual_sum (canonPelWeight X) i, canonPelWeight]
  dsimp only
  have hr : 2 ≤ X.rank := hX.1
  rw [tateShiftExp, shimuraDim]
  omega

/-- Finite family of `K`-linear Hecke projectors `proj : Fin r → (V →ₗ[K] V)` paired with a
`K`-linear Galois operator `galAct : V →ₗ[K] V` on a `K`-module `V` modeling middle-degree étale
cohomology `H^{n-1}_{ét}(X_{U, Ē}, ℒ_ξ)`. -/
structure IsotypicProjectorFamily (K V : Type*) [Ring K] [AddCommGroup V] [Module K V]
    (r : ℕ) where
  /-- Unramified Hecke idempotent candidates `e_i ∈ End_K(V)` indexed by `i ∈ Fin r`. -/
  proj : Fin r → (V →ₗ[K] V)
  /-- Galois endomorphism `σ_V ∈ End_K(V)` commuting with the Hecke algebra action. -/
  galAct : V →ₗ[K] V

/-- Extensionality for `IsotypicProjectorFamily` across projectors and Galois operator. -/
@[scoped ext]
theorem isotypicProjectorFamily_ext {K V : Type*} [Ring K] [AddCommGroup V] [Module K V]
    {r : ℕ} {F G : IsotypicProjectorFamily K V r}
    (hp : ∀ i : Fin r, F.proj i = G.proj i) (hg : F.galAct = G.galAct) :
    F = G := by
  cases F
  cases G
  simp only [IsotypicProjectorFamily.mk.injEq]
  exact ⟨funext hp, hg⟩

/-- Sum `∑ i : Fin r, F.proj i` of all projectors in an `IsotypicProjectorFamily`. -/
def totalProjector {K V : Type*} [Ring K] [AddCommGroup V] [Module K V] {r : ℕ}
    (F : IsotypicProjectorFamily K V r) : V →ₗ[K] V :=
  ∑ i : Fin r, F.proj i

/-- The `i`-th Hecke-isotypic submodule `im(e_i) ≤ V` cut out by `F.proj i`. -/
def isotypicSubmod {K V : Type*} [Ring K] [AddCommGroup V] [Module K V] {r : ℕ}
    (F : IsotypicProjectorFamily K V r) (i : Fin r) : Submodule K V :=
  LinearMap.range (F.proj i)

/-- Restricted Galois endomorphism `e_i ∘ σ_V` acting on the `i`-th Hecke-isotypic component and
annihilating all complementary components. -/
def pieceGalEndo {K V : Type*} [Ring K] [AddCommGroup V] [Module K V] {r : ℕ}
    (F : IsotypicProjectorFamily K V r) (i : Fin r) : V →ₗ[K] V :=
  (F.proj i).comp F.galAct

/-- Complete commuting Hecke-Galois isotypic decomposition predicate requiring pairwise orthogonal
idempotence `e_i ∘ e_j = δ_{ij} e_i`, resolution of the identity `∑_i e_i = id_V`, and commutation
`σ_V ∘ e_i = e_i ∘ σ_V` for all `i ∈ Fin r`. -/
def IsCompleteIsotypic {K V : Type*} [Ring K] [AddCommGroup V] [Module K V] {r : ℕ}
    (F : IsotypicProjectorFamily K V r) : Prop :=
  (∀ i : Fin r, (F.proj i).comp (F.proj i) = F.proj i) ∧
    (∀ i j : Fin r, i ≠ j → (F.proj i).comp (F.proj j) = 0) ∧
    totalProjector F = LinearMap.id ∧
    (∀ i : Fin r, F.galAct.comp (F.proj i) = (F.proj i).comp F.galAct)

/-- Kronecker-delta composition law `e_i ∘ e_j = if i = j then e_i else 0` and vector resolution
`∑_i e_i(v) = v` for any `IsCompleteIsotypic` projector family. -/
theorem proj_comp_delta_and_sum {K V : Type*} [Ring K] [AddCommGroup V] [Module K V] {r : ℕ}
    {F : IsotypicProjectorFamily K V r} (hF : IsCompleteIsotypic F) :
    (∀ i j : Fin r, (F.proj i).comp (F.proj j) = if i = j then F.proj i else 0) ∧
      (∀ v : V, ∑ i : Fin r, F.proj i v = v) := by
  refine ⟨?_, ?_⟩
  · intro i j
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte]
      exact hF.1 i
    · simp only [hij, ↓reduceIte]
      exact hF.2.1 i j hij
  · intro v
    have htot : totalProjector F v = LinearMap.id v :=
      congrFun (congrArg DFunLike.coe hF.2.2.1) v
    rw [totalProjector, LinearMap.sum_apply, LinearMap.id_apply] at htot
    exact htot

/-- Projector action on isotypic submodules: `e_i` fixes every `v ∈ isotypicSubmod F i` and
annihilates `isotypicSubmod F j` for `j ≠ i`, forcing pairwise disjointness of `isotypicSubmod`. -/
theorem isotypicSubmod_proj_and_disjoint {K V : Type*} [Ring K] [AddCommGroup V] [Module K V]
    {r : ℕ} {F : IsotypicProjectorFamily K V r} (hF : IsCompleteIsotypic F) :
    (∀ (i : Fin r) {v : V}, v ∈ isotypicSubmod F i → F.proj i v = v) ∧
      (∀ {i j : Fin r}, i ≠ j → ∀ {v : V}, v ∈ isotypicSubmod F j → F.proj i v = 0) ∧
      (∀ {i j : Fin r}, i ≠ j → Disjoint (isotypicSubmod F i) (isotypicSubmod F j)) := by
  have hfix : ∀ (i : Fin r) {v : V}, v ∈ isotypicSubmod F i → F.proj i v = v := by
    intro i v hv
    rcases hv with ⟨u, rfl⟩
    have hidem := congrFun (congrArg DFunLike.coe (hF.1 i)) u
    simpa only [LinearMap.comp_apply] using hidem
  have hann : ∀ {i j : Fin r}, i ≠ j → ∀ {v : V}, v ∈ isotypicSubmod F j → F.proj i v = 0 := by
    intro i j hij v hv
    rcases hv with ⟨u, rfl⟩
    have horth := congrFun (congrArg DFunLike.coe (hF.2.1 i j hij)) u
    simpa only [LinearMap.comp_apply, LinearMap.zero_apply] using horth
  refine ⟨hfix, hann, ?_⟩
  intro i j hij
  rw [Submodule.disjoint_def]
  intro v hvi hvj
  have h1 : F.proj i v = v := hfix i hvi
  have h2 : F.proj i v = 0 := hann hij hvj
  rw [← h1, h2]

/-- Direct-sum coordinate extraction and linear independence across `isotypicSubmod F i`: applying
`F.proj i` to `∑ j, w j` with `w j ∈ isotypicSubmod F j` recovers `w i`, so `∑ j, w j = 0` implies
`w i = 0` for every `i`. -/
theorem isotypic_coord_extraction {K V : Type*} [Ring K] [AddCommGroup V] [Module K V] {r : ℕ}
    {F : IsotypicProjectorFamily K V r} (hF : IsCompleteIsotypic F)
    (w : Fin r → V) (hw : ∀ j : Fin r, w j ∈ isotypicSubmod F j) :
    (∀ i : Fin r, F.proj i (∑ j : Fin r, w j) = w i) ∧
      (∑ j : Fin r, w j = 0 → ∀ i : Fin r, w i = 0) := by
  have hsub := isotypicSubmod_proj_and_disjoint hF
  have hextract : ∀ i : Fin r, F.proj i (∑ j : Fin r, w j) = w i := by
    intro i
    rw [map_sum]
    rw [Finset.sum_eq_single i]
    · exact hsub.1 i (hw i)
    · intro j _ hji
      exact hsub.2.1 hji.symm (hw j)
    · intro hi
      exact False.elim (hi (Finset.mem_univ i))
  refine ⟨hextract, ?_⟩
  intro hsum i
  rw [← hextract i, hsum, map_zero]

/-- Galois stability of every Hecke-isotypic piece `isotypicSubmod F i` and decomposition
`F.galAct v = ∑ i, pieceGalEndo F i v` of the Galois action into commuting isotypic blocks. -/
theorem galAct_piece_stability_and_decomp {K V : Type*} [Ring K] [AddCommGroup V] [Module K V]
    {r : ℕ} {F : IsotypicProjectorFamily K V r} (hF : IsCompleteIsotypic F) :
    (∀ (i : Fin r) {v : V}, v ∈ isotypicSubmod F i → F.galAct v ∈ isotypicSubmod F i) ∧
      (∀ v : V, F.galAct v = ∑ i : Fin r, pieceGalEndo F i v) := by
  refine ⟨?_, ?_⟩
  · intro i v hv
    rcases hv with ⟨u, rfl⟩
    have hcomm := congrFun (congrArg DFunLike.coe (hF.2.2.2 i)) u
    simp only [LinearMap.comp_apply] at hcomm
    rw [hcomm]
    exact ⟨F.galAct u, rfl⟩
  · intro v
    have hsum := (proj_comp_delta_and_sum hF).2 (F.galAct v)
    simp only [pieceGalEndo, LinearMap.comp_apply]
    exact hsum.symm

/-- Mutual annihilation `(e_i ∘ σ_V) ∘ (e_j ∘ σ_V) = 0` for `i ≠ j` and Frobenius power law
`(pieceGalEndo F i) ^ k = (F.proj i).comp (F.galAct ^ k)` for all positive exponents `1 ≤ k`. -/
theorem pieceGalEndo_orthog_and_pow {K V : Type*} [Ring K] [AddCommGroup V] [Module K V] {r : ℕ}
    {F : IsotypicProjectorFamily K V r} (hF : IsCompleteIsotypic F) :
    (∀ {i j : Fin r}, i ≠ j → (pieceGalEndo F i).comp (pieceGalEndo F j) = 0) ∧
      (∀ (i : Fin r) (k : ℕ), 1 ≤ k →
        (pieceGalEndo F i : Module.End K V) ^ k =
          (F.proj i).comp ((F.galAct : Module.End K V) ^ k)) := by
  refine ⟨?_, ?_⟩
  · intro i j hij
    ext v
    simp only [pieceGalEndo, LinearMap.comp_apply, LinearMap.zero_apply]
    have hcomm : F.galAct (F.proj j (F.galAct v)) = F.proj j (F.galAct (F.galAct v)) :=
      congrFun (congrArg DFunLike.coe (hF.2.2.2 j)) (F.galAct v)
    rw [hcomm]
    have horth := congrFun (congrArg DFunLike.coe (hF.2.1 i j hij)) (F.galAct (F.galAct v))
    simpa only [LinearMap.comp_apply, LinearMap.zero_apply] using horth
  · intro i k hk
    induction k with
    | zero => omega
    | succ m ih =>
      cases m with
      | zero =>
        rw [zero_add, pow_one, pow_one, pieceGalEndo]
      | succ m' =>
        have hm : 1 ≤ m' + 1 := by omega
        rw [pow_succ' (pieceGalEndo F i : Module.End K V) (m' + 1), ih hm]
        rw [pow_succ' (F.galAct : Module.End K V) (m' + 1)]
        ext v
        simp only [mul_apply_eq_comp, pieceGalEndo, LinearMap.comp_apply]
        have hcomm := congrFun (congrArg DFunLike.coe (hF.2.2.2 i))
          (((F.galAct : Module.End K V) ^ (m' + 1)) v)
        simp only [LinearMap.comp_apply] at hcomm
        rw [hcomm]
        have hidem := congrFun (congrArg DFunLike.coe (hF.1 i))
          (F.galAct (((F.galAct : Module.End K V) ^ (m' + 1)) v))
        simpa only [LinearMap.comp_apply] using hidem

/-- Joint Hecke-Galois Kronecker block operator `A ⊗_K B` on `(Fin m × Fin n) → K`, modeling the
tensor action on `π_{f,i}^U ⊗_K R_ξ(π_{f,i})` of level multiplicity `m` and unitary rank `n`. -/
def heckeGalBlock {m n : ℕ} {K : Type*} [Mul K]
    (A : Matrix (Fin m) (Fin m) K) (B : Matrix (Fin n) (Fin n) K) :
    Matrix (Fin m × Fin n) (Fin m × Fin n) K :=
  Matrix.kroneckerMap (· * ·) A B

/-- Pure Hecke Kronecker operator `A ⊗_K I_n` acting trivially on the `n`-dimensional Galois
representation factor `R_ξ(π_{f,i})`. -/
def heckeLeftKron {m : ℕ} (n : ℕ) {K : Type*} [MulZeroOneClass K]
    (A : Matrix (Fin m) (Fin m) K) :
    Matrix (Fin m × Fin n) (Fin m × Fin n) K :=
  heckeGalBlock A (1 : Matrix (Fin n) (Fin n) K)

/-- Pure Galois Kronecker operator `I_m ⊗_K B` acting diagonally across the `m`-dimensional
automorphic multiplicity factor `π_{f,i}^U`. -/
def galRightKron (m : ℕ) {n : ℕ} {K : Type*} [MulZeroOneClass K]
    (B : Matrix (Fin n) (Fin n) K) :
    Matrix (Fin m × Fin n) (Fin m × Fin n) K :=
  heckeGalBlock (1 : Matrix (Fin m) (Fin m) K) B

/-- Total middle-degree étale cohomology dimension `∑ i, mult i * n` summed over `r` automorphic
isotypic components of level-`U` multiplicities `mult i` and common Galois rank `n`. -/
def isotypicDimSum {r : ℕ} (mult : Fin r → ℕ) (n : ℕ) : ℕ :=
  ∑ i : Fin r, mult i * n

/-- Identity preservation `I_m ⊗_K I_n = I_{m × n}` for `heckeGalBlock`. -/
@[scoped simp]
theorem heckeGalBlock_one (m n : ℕ) {K : Type*} [MulZeroOneClass K] :
    heckeGalBlock (1 : Matrix (Fin m) (Fin m) K) (1 : Matrix (Fin n) (Fin n) K) = 1 :=
  Matrix.one_kronecker_one

/-- Multiplicativity `(A₁ ⊗_K B₁)(A₂ ⊗_K B₂) = (A₁ A₂) ⊗_K (B₁ B₂)` of `heckeGalBlock`. -/
theorem heckeGalBlock_mul {m n : ℕ} {K : Type*} [CommSemiring K]
    (A₁ A₂ : Matrix (Fin m) (Fin m) K) (B₁ B₂ : Matrix (Fin n) (Fin n) K) :
    heckeGalBlock A₁ B₁ * heckeGalBlock A₂ B₂ = heckeGalBlock (A₁ * A₂) (B₁ * B₂) :=
  (Matrix.mul_kronecker_mul A₁ A₂ B₁ B₂).symm

/-- Exact commutativity `(A ⊗_K I_n)(I_m ⊗_K B) = A ⊗_K B = (I_m ⊗_K B)(A ⊗_K I_n)` of the pure
Hecke and pure Galois Kronecker actions on `π_{f,i}^U ⊗_K R_ξ(π_{f,i})`. -/
theorem hecke_galois_kronecker_comm {m n : ℕ} {K : Type*} [CommSemiring K]
    (A : Matrix (Fin m) (Fin m) K) (B : Matrix (Fin n) (Fin n) K) :
    heckeLeftKron n A * galRightKron m B = heckeGalBlock A B ∧
      galRightKron m B * heckeLeftKron n A = heckeGalBlock A B ∧
      heckeLeftKron n A * galRightKron m B = galRightKron m B * heckeLeftKron n A := by
  have h1 : heckeLeftKron n A * galRightKron m B = heckeGalBlock A B := by
    rw [heckeLeftKron, galRightKron, heckeGalBlock_mul, mul_one, one_mul]
  have h2 : galRightKron m B * heckeLeftKron n A = heckeGalBlock A B := by
    rw [heckeLeftKron, galRightKron, heckeGalBlock_mul, one_mul, mul_one]
  exact ⟨h1, h2, h1.trans h2.symm⟩

/-- Multiplicative trace factorization `tr(A ⊗_K B) = tr(A) * tr(B)` together with the pure Galois
and pure Hecke specializations `tr(I_m ⊗_K B) = m * tr(B)` and `tr(A ⊗_K I_n) = tr(A) * n`. -/
theorem trace_heckeGalBlock_factor {m n : ℕ} {K : Type*} [CommSemiring K]
    (A : Matrix (Fin m) (Fin m) K) (B : Matrix (Fin n) (Fin n) K) :
    Matrix.trace (heckeGalBlock A B) = Matrix.trace A * Matrix.trace B ∧
      Matrix.trace (galRightKron m B) = (m : K) * Matrix.trace B ∧
      Matrix.trace (heckeLeftKron n A) = Matrix.trace A * (n : K) := by
  have hfac : Matrix.trace (heckeGalBlock A B) = Matrix.trace A * Matrix.trace B :=
    Matrix.trace_kronecker A B
  refine ⟨hfac, ?_, ?_⟩
  · rw [galRightKron, heckeGalBlock, Matrix.trace_kronecker, Matrix.trace_one, Fintype.card_fin]
  · rw [heckeLeftKron, heckeGalBlock, Matrix.trace_kronecker, Matrix.trace_one, Fintype.card_fin]

/-- Characteristic-zero Galois trace recovery: when `1 ≤ m` and `[Field K] [CharZero K]`, the
multiplicity scalar `(m : K)` is nonzero and `tr(B) = tr(I_m ⊗_K B) / m`, uniquely determining
`tr(B)` from `m * tr(B)`. -/
theorem recover_galois_trace_charZero {m n : ℕ} {K : Type*} [Field K] [CharZero K]
    (hm : 1 ≤ m) (B : Matrix (Fin n) (Fin n) K) :
    (m : K) ≠ 0 ∧
      Matrix.trace B =
        Matrix.trace (heckeGalBlock (1 : Matrix (Fin m) (Fin m) K) B) / (m : K) ∧
      (∀ t₁ t₂ : K, (m : K) * t₁ = (m : K) * t₂ → t₁ = t₂) := by
  have hm_ne : m ≠ 0 := by omega
  have hcast : (m : K) ≠ 0 := Nat.cast_ne_zero.mpr hm_ne
  refine ⟨hcast, ?_, ?_⟩
  · have htr : Matrix.trace (heckeGalBlock (1 : Matrix (Fin m) (Fin m) K) B) =
        (m : K) * Matrix.trace B := by
      rw [heckeGalBlock, Matrix.trace_kronecker, Matrix.trace_one, Fintype.card_fin]
    rw [htr, mul_div_cancel_left₀ (Matrix.trace B) hcast]
  · intro t₁ t₂ heq
    exact mul_left_cancel₀ hcast heq

/-- Dimension factorization `∑_i m_i * n = (∑_i m_i) * n`, divisibility by the unitary rank `n`,
and single-component dimension lower bound `n ≤ isotypicDimSum mult n` when `1 ≤ mult i₀`. -/
theorem isotypicDimSum_dvd_and_bound {r n : ℕ} (mult : Fin r → ℕ) :
    isotypicDimSum mult n = (∑ i : Fin r, mult i) * n ∧
      n ∣ isotypicDimSum mult n ∧
      (∀ i₀ : Fin r, 1 ≤ mult i₀ → n ≤ isotypicDimSum mult n) := by
  have hsum : isotypicDimSum mult n = (∑ i : Fin r, mult i) * n := by
    rw [isotypicDimSum, Finset.sum_mul]
  refine ⟨hsum, ?_, ?_⟩
  · rw [hsum]
    exact ⟨∑ i : Fin r, mult i, by ring⟩
  · intro i₀ hi₀
    rw [isotypicDimSum]
    have hsingle : mult i₀ * n ≤ ∑ i : Fin r, mult i * n :=
      Finset.single_le_sum (fun i _ => Nat.zero_le (mult i * n)) (Finset.mem_univ i₀)
    have hle : 1 * n ≤ mult i₀ * n := Nat.mul_le_mul_right n hi₀
    omega

/-- Alternating graded Euler-Poincaré étale trace `∑_{q = 0}^{2d} (-1)^q tr(T × σ | H^q)` across
degrees `0 ≤ q ≤ 2 * d` on a projective Shimura variety of relative complex dimension `d`. -/
def eulerEtaleTrace {K : Type*} [Ring K] (d : ℕ) (degTrace : ℕ → K) : K :=
  ∑ q ∈ Finset.range (2 * d + 1), (-1 : K) ^ q * degTrace q

/-- Middle-degree cohomology concentration predicate asserting `degTrace q = 0` for every degree
`q ∈ {0, …, 2d}` with `q ≠ d`. -/
def IsMiddleConcentrated {K : Type*} [Zero K] (d : ℕ) (degTrace : ℕ → K) : Prop :=
  ∀ q ∈ Finset.range (2 * d + 1), q ≠ d → degTrace q = 0

/-- Canonical middle-concentrated graded trace placing `midVal` in degree `d` and `0` in all other
cohomological degrees. -/
def pureMiddleTrace {K : Type*} [Zero K] (d : ℕ) (midVal : K) (q : ℕ) : K :=
  if q = d then midVal else 0

/-- Every `pureMiddleTrace d midVal` evaluates to `midVal` in degree `d` and satisfies
`IsMiddleConcentrated d`. -/
theorem isMiddleConcentrated_pure {K : Type*} [Zero K] (d : ℕ) (midVal : K) :
    pureMiddleTrace d midVal d = midVal ∧
      IsMiddleConcentrated d (pureMiddleTrace d midVal) := by
  refine ⟨?_, ?_⟩
  · simp only [pureMiddleTrace, ↓reduceIte]
  · intro q _ hqd
    simp only [pureMiddleTrace, hqd, ↓reduceIte]

/-- Collapse of the alternating Euler-Poincaré sum under `IsMiddleConcentrated d degTrace` to
`(-1)^d * degTrace d`, and unsigned middle-degree trace recovery via `(-1)^d * (-1)^d = 1`. -/
theorem eulerEtaleTrace_collapse {K : Type*} [Ring K] {d : ℕ} {degTrace : ℕ → K}
    (hM : IsMiddleConcentrated d degTrace) :
    (-1 : K) ^ d * (-1 : K) ^ d = 1 ∧
      eulerEtaleTrace d degTrace = (-1 : K) ^ d * degTrace d ∧
      degTrace d = (-1 : K) ^ d * eulerEtaleTrace d degTrace := by
  have hsq : (-1 : K) ^ d * (-1 : K) ^ d = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]
    norm_num
  have hcol : eulerEtaleTrace d degTrace = (-1 : K) ^ d * degTrace d := by
    rw [eulerEtaleTrace]
    rw [Finset.sum_eq_single d]
    · intro q hq hqd
      rw [hM q hq hqd, mul_zero]
    · intro hd
      exfalso
      apply hd
      rw [Finset.mem_range]
      omega
  refine ⟨hsq, hcol, ?_⟩
  rw [hcol, ← mul_assoc, hsq, one_mul]

/-- Specialization of `eulerEtaleTrace_collapse` to `shimuraDim X`, identifying the sign factor
`(-1)^(shimuraDim X)` in `K` with `(unitaryKottwitzSign X : K)`. -/
theorem shimura_eulerEtaleTrace_sign {K : Type*} [Ring K] (X : SimplePelShimura)
    {degTrace : ℕ → K} (hM : IsMiddleConcentrated (shimuraDim X) degTrace) :
    eulerEtaleTrace (shimuraDim X) degTrace =
        (unitaryKottwitzSign X : K) * degTrace (shimuraDim X) ∧
      degTrace (shimuraDim X) =
        (unitaryKottwitzSign X : K) * eulerEtaleTrace (shimuraDim X) degTrace := by
  have hcol := eulerEtaleTrace_collapse hM
  have hcast : (unitaryKottwitzSign X : K) = (-1 : K) ^ shimuraDim X := by
    rw [unitaryKottwitzSign]
    push_cast
    rfl
  rw [hcast]
  exact ⟨hcol.2.1, hcol.2.2⟩

/-- Parametric boundary-cohomology obstruction: if `1 ≤ d`, all degrees outside `{0, d, 2 * d}`
vanish, and `degTrace 0 + degTrace (2 * d) ≠ 0`, then `eulerEtaleTrace d degTrace` differs strictly
from `(-1)^d * degTrace d` by `degTrace 0 + degTrace (2 * d)`. -/
theorem boundary_obstruction_eulerTrace {K : Type*} [CommRing K] {d : ℕ} (hd : 1 ≤ d)
    {degTrace : ℕ → K}
    (hvan : ∀ q ∈ Finset.range (2 * d + 1), q ≠ 0 → q ≠ d → q ≠ 2 * d → degTrace q = 0)
    (hbdry : degTrace 0 + degTrace (2 * d) ≠ 0) :
    eulerEtaleTrace d degTrace =
        degTrace 0 + (-1 : K) ^ d * degTrace d + degTrace (2 * d) ∧
      eulerEtaleTrace d degTrace ≠ (-1 : K) ^ d * degTrace d := by
  have hmem0 : 0 ∈ Finset.range (2 * d + 1) := by
    rw [Finset.mem_range]
    omega
  have hmemd : d ∈ (Finset.range (2 * d + 1)).erase 0 := by
    rw [Finset.mem_erase, Finset.mem_range]
    omega
  have hmem2d : 2 * d ∈ ((Finset.range (2 * d + 1)).erase 0).erase d := by
    rw [Finset.mem_erase, Finset.mem_erase, Finset.mem_range]
    omega
  have hexpand : eulerEtaleTrace d degTrace =
      degTrace 0 + (-1 : K) ^ d * degTrace d + degTrace (2 * d) := by
    rw [eulerEtaleTrace, ← Finset.add_sum_erase _ _ hmem0]
    rw [← Finset.add_sum_erase _ _ hmemd]
    rw [← Finset.add_sum_erase _ _ hmem2d]
    have hrest : ∑ x ∈ (((Finset.range (2 * d + 1)).erase 0).erase d).erase (2 * d),
        (-1 : K) ^ x * degTrace x = 0 := by
      apply Finset.sum_eq_zero
      intro q hq
      rw [Finset.mem_erase] at hq
      rcases hq with ⟨hq2d, hq1⟩
      rw [Finset.mem_erase] at hq1
      rcases hq1 with ⟨hqd, hq0⟩
      rw [Finset.mem_erase] at hq0
      rw [hvan q hq0.2 hq0.1 hqd hq2d, mul_zero]
    have heven : (-1 : K) ^ (2 * d) = 1 := by
      rw [pow_mul]
      norm_num
    rw [hrest, pow_zero, one_mul, heven, one_mul, add_zero]
    ring
  refine ⟨hexpand, ?_⟩
  intro heq
  have hzero : (degTrace 0 + degTrace (2 * d)) + (-1 : K) ^ d * degTrace d =
      0 + (-1 : K) ^ d * degTrace d := by
    calc (degTrace 0 + degTrace (2 * d)) + (-1 : K) ^ d * degTrace d
        = degTrace 0 + (-1 : K) ^ d * degTrace d + degTrace (2 * d) := by ring
      _ = eulerEtaleTrace d degTrace := hexpand.symm
      _ = (-1 : K) ^ d * degTrace d := heq
      _ = 0 + (-1 : K) ^ d * degTrace d := (zero_add _).symm
  exact hbdry (add_right_cancel hzero)

/-- Single Kottwitz geometric triple contribution `(tamagawaVol, orbitalAwayP, twistedAtP)` on the
point-counting side of the Shimura trace formula at a split prime `w`. -/
structure KottwitzOrbitalTerm (K : Type*) where
  /-- Global Tamagawa volume and Kottwitz invariant factor `c(γ_0, γ, δ)`. -/
  tamagawaVol : K
  /-- Tame away-from-`p` orbital integral `O_γ(f^p)` of the Hecke test function. -/
  orbitalAwayP : K
  /-- Twisted local orbital integral `TO_{δσ}(ϕ_r)` times the archimedean trace `tr ξ(γ_0)`. -/
  twistedAtP : K

/-- Extensionality for `KottwitzOrbitalTerm` across its three factors. -/
@[scoped ext]
theorem kottwitzOrbitalTerm_ext {K : Type*} {t₁ t₂ : KottwitzOrbitalTerm K}
    (hv : t₁.tamagawaVol = t₂.tamagawaVol) (ho : t₁.orbitalAwayP = t₂.orbitalAwayP)
    (ht : t₁.twistedAtP = t₂.twistedAtP) : t₁ = t₂ := by
  cases t₁
  cases t₂
  simp only [KottwitzOrbitalTerm.mk.injEq]
  exact ⟨hv, ho, ht⟩

/-- Product evaluation `tamagawaVol * orbitalAwayP * twistedAtP` of a `KottwitzOrbitalTerm`. -/
def orbitalTermVal {K : Type*} [Mul K] (t : KottwitzOrbitalTerm K) : K :=
  t.tamagawaVol * t.orbitalAwayP * t.twistedAtP

/-- Finite Kottwitz geometric orbital sum `∑_{γ ∈ s} orbitalTermVal (terms γ)`. -/
def kottwitzGeomSum {ι K : Type*} [CommRing K] (s : Finset ι)
    (terms : ι → KottwitzOrbitalTerm K) : K := ∑ γ ∈ s, orbitalTermVal (terms γ)

/-- Scalar multiplication of the away-from-`p` Hecke orbital integral. -/
def scaleOrbitalTerm {K : Type*} [Mul K] (c : K) (t : KottwitzOrbitalTerm K) :
    KottwitzOrbitalTerm K := { t with orbitalAwayP := c * t.orbitalAwayP }

/-- Addition of two away-from-`p` Hecke orbital integrals with shared volume and local factor. -/
def addOrbitalTerm {K : Type*} [Add K] (t₁ t₂ : KottwitzOrbitalTerm K) : KottwitzOrbitalTerm K :=
  { tamagawaVol := t₁.tamagawaVol, orbitalAwayP := t₁.orbitalAwayP + t₂.orbitalAwayP,
    twistedAtP := t₁.twistedAtP }

/-- Stabilized geometric trace `kottwitzGeomSum s terms + endoRem`. -/
def stabilizedTrace {ι K : Type*} [CommRing K] (s : Finset ι)
    (terms : ι → KottwitzOrbitalTerm K) (endoRem : K) : K := kottwitzGeomSum s terms + endoRem

/-- Vanishing of proper endoscopy: `stabilizedTrace s terms 0 = kottwitzGeomSum s terms`. -/
@[scoped simp]
theorem stabilizedTrace_zero_endo {ι K : Type*} [CommRing K] (s : Finset ι)
    (terms : ι → KottwitzOrbitalTerm K) :
    stabilizedTrace s terms 0 = kottwitzGeomSum s terms := add_zero (kottwitzGeomSum s terms)

/-- Linearity of `kottwitzGeomSum` under scaling and addition of Hecke orbital integrals. -/
theorem kottwitzGeomSum_hecke_linear {ι K : Type*} [CommRing K] (c : K) (s : Finset ι)
    (t₁ t₂ : ι → KottwitzOrbitalTerm K)
    (hvol : ∀ γ ∈ s, (t₁ γ).tamagawaVol = (t₂ γ).tamagawaVol)
    (htw : ∀ γ ∈ s, (t₁ γ).twistedAtP = (t₂ γ).twistedAtP) :
    kottwitzGeomSum s (fun γ => scaleOrbitalTerm c (t₁ γ)) = c * kottwitzGeomSum s t₁ ∧
      kottwitzGeomSum s (fun γ => addOrbitalTerm (t₁ γ) (t₂ γ)) =
        kottwitzGeomSum s t₁ + kottwitzGeomSum s t₂ := by
  refine ⟨?_, ?_⟩
  · rw [kottwitzGeomSum, kottwitzGeomSum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun γ _ => ?_
    simp only [orbitalTermVal, scaleOrbitalTerm]
    ring
  · rw [kottwitzGeomSum, kottwitzGeomSum, kottwitzGeomSum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun γ hγ => ?_
    simp only [orbitalTermVal, addOrbitalTerm]
    rw [hvol γ hγ, htw γ hγ]
    ring

/-- Spectral automorphic-Galois isotypic piece `(mult, satakeChar, galTrace)`. -/
structure AutomorphicIsoPiece (K : Type*) where
  /-- Dimension `m(π_{f,i}, U) = dim_K π_{f,i}^U` of the `U`-invariant automorphic space. -/
  mult : ℕ
  /-- Scalar Hecke character value `χ_{π_{f,i}}(T) ∈ K` of the unramified test operator `T`. -/
  satakeChar : K
  /-- Galois Frobenius trace `tr(σ | R_ξ(π_{f,i})) ∈ K` on the `n`-dimensional factor. -/
  galTrace : K

/-- Extensionality for `AutomorphicIsoPiece` across multiplicity, Satake character, and trace. -/
@[scoped ext]
theorem automorphicIsoPiece_ext {K : Type*} {P Q : AutomorphicIsoPiece K}
    (hm : P.mult = Q.mult) (hs : P.satakeChar = Q.satakeChar) (hg : P.galTrace = Q.galTrace) :
    P = Q := by
  cases P
  cases Q
  simp only [AutomorphicIsoPiece.mk.injEq]
  exact ⟨hm, hs, hg⟩

/-- Joint spectral trace `(mult : K) * satakeChar * galTrace` on one isotypic summand. -/
def isoPieceTrace {K : Type*} [Mul K] [NatCast K] (P : AutomorphicIsoPiece K) : K :=
  (P.mult : K) * P.satakeChar * P.galTrace

/-- Total middle-degree spectral trace `∑ i, isoPieceTrace (pieces i)` across all `r` pieces. -/
def spectralHeckeSum {r : ℕ} {K : Type*} [CommRing K]
    (pieces : Fin r → AutomorphicIsoPiece K) : K := ∑ i : Fin r, isoPieceTrace (pieces i)

/-- Unramified Hecke idempotent isolation predicate selecting component `i₀`. -/
def IsHeckeIdempotent {r : ℕ} {K : Type*} [Zero K] [One K]
    (pieces : Fin r → AutomorphicIsoPiece K) (i₀ : Fin r) : Prop :=
  (pieces i₀).satakeChar = 1 ∧ ∀ i : Fin r, i ≠ i₀ → (pieces i).satakeChar = 0

/-- Signed endoscopic packet trace difference `m_+ * tr_+ - m_- * tr_-`. -/
def endoSignedDiff {K : Type*} [Ring K] (mPos mNeg : ℕ) (trPos trNeg : K) : K :=
  (mPos : K) * trPos - (mNeg : K) * trNeg

/-- Exact isolation of `((pieces i₀).mult : K) * (pieces i₀).galTrace` from `spectralHeckeSum`. -/
theorem spectralHeckeSum_idempotent_isolate {r : ℕ} {K : Type*} [CommRing K]
    {pieces : Fin r → AutomorphicIsoPiece K} {i₀ : Fin r} (hIdem : IsHeckeIdempotent pieces i₀) :
    spectralHeckeSum pieces = ((pieces i₀).mult : K) * (pieces i₀).galTrace := by
  rw [spectralHeckeSum, Finset.sum_eq_single i₀]
  · rw [isoPieceTrace, hIdem.1, mul_one]
  · intro i _ hi
    rw [isoPieceTrace, hIdem.2 i hi, mul_zero, zero_mul]
  · exact fun hi₀ => False.elim (hi₀ (Finset.mem_univ i₀))

/-- Finite character-orthogonality trace isolation over `[Field K] [CharZero K]`: averaging twisted
spectral sums over a nonempty finite family `s : Finset α` satisfying Schur-type character
orthogonality at `i₀` isolates `(s.card : K) * (mult i₀ : K) * galTr i₀` and recovers `galTr i₀`. -/
theorem character_orthogonality_isolate {α K : Type*} [Field K] [CharZero K] {r : ℕ}
    (s : Finset α) (hs : 1 ≤ s.card) (mult : Fin r → ℕ) (chi : α → Fin r → K)
    (dualWt : α → K) (galTr : Fin r → K) (i₀ : Fin r) (hm : 1 ≤ mult i₀)
    (hdiag : ∑ a ∈ s, dualWt a * chi a i₀ = (s.card : K))
    (horth : ∀ i : Fin r, i ≠ i₀ → ∑ a ∈ s, dualWt a * chi a i = 0) :
    ((s.card : K) * (mult i₀ : K)) ≠ 0 ∧
      (∑ a ∈ s, dualWt a * ∑ i : Fin r, (mult i : K) * chi a i * galTr i) =
        (s.card : K) * (mult i₀ : K) * galTr i₀ ∧
      galTr i₀ =
        (∑ a ∈ s, dualWt a * ∑ i : Fin r, (mult i : K) * chi a i * galTr i) /
          ((s.card : K) * (mult i₀ : K)) := by
  have hcard_ne : (s.card : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hmult_ne : (mult i₀ : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hprod_ne : (s.card : K) * (mult i₀ : K) ≠ 0 := mul_ne_zero hcard_ne hmult_ne
  have havg : (∑ a ∈ s, dualWt a * ∑ i : Fin r, (mult i : K) * chi a i * galTr i) =
      (s.card : K) * (mult i₀ : K) * galTr i₀ := by
    have hexp : (∑ a ∈ s, dualWt a * ∑ i : Fin r, (mult i : K) * chi a i * galTr i) =
        ∑ i : Fin r, (mult i : K) * galTr i * (∑ a ∈ s, dualWt a * chi a i) := by
      trans ∑ a ∈ s, ∑ i : Fin r, dualWt a * ((mult i : K) * chi a i * galTr i)
      · apply Finset.sum_congr rfl
        intro a _
        rw [Finset.mul_sum]
      · rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro i _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro a _
        ring
    rw [hexp, Finset.sum_eq_single i₀]
    · rw [hdiag]
      ring
    · intro i _ hi
      rw [horth i hi, mul_zero]
    · intro hi₀
      exact False.elim (hi₀ (Finset.mem_univ i₀))
  refine ⟨hprod_ne, havg, ?_⟩
  rw [havg, mul_div_cancel_left₀ (galTr i₀) hprod_ne]

/-- Kottwitz-Harris-Taylor Middle-Degree Galois Trace Theorem without Endoscopy: on an anisotropic
unitary Shimura variety `X` over `[Field K] [CharZero K]` with middle-concentrated cohomology, zero
endoscopic remainder, and an unramified Hecke idempotent isolating component `i₀` of positive
multiplicity `1 ≤ (pieces i₀).mult`, the Galois trace `(pieces i₀).galTrace` equals
`((unitaryKottwitzSign X : K) * kottwitzGeomSum s terms) / ((pieces i₀).mult : K)`. -/
theorem kottwitz_harris_taylor_galTrace {ι K : Type*} [Field K] [CharZero K] {r : ℕ}
    (X : SimplePelShimura) {degTrace : ℕ → K} (s : Finset ι)
    (terms : ι → KottwitzOrbitalTerm K) (pieces : Fin r → AutomorphicIsoPiece K)
    (i₀ : Fin r) (hMid : IsMiddleConcentrated (shimuraDim X) degTrace)
    (hTF : eulerEtaleTrace (shimuraDim X) degTrace = stabilizedTrace s terms 0)
    (hSpec : degTrace (shimuraDim X) = spectralHeckeSum pieces)
    (hIdem : IsHeckeIdempotent pieces i₀) (hm : 1 ≤ (pieces i₀).mult) :
    ((pieces i₀).mult : K) ≠ 0 ∧
      ((pieces i₀).mult : K) * (pieces i₀).galTrace =
        (unitaryKottwitzSign X : K) * kottwitzGeomSum s terms ∧
      (pieces i₀).galTrace =
        ((unitaryKottwitzSign X : K) * kottwitzGeomSum s terms) / ((pieces i₀).mult : K) := by
  have hm_ne : ((pieces i₀).mult : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hmid_rec := (shimura_eulerEtaleTrace_sign X hMid).2
  rw [hTF, stabilizedTrace_zero_endo] at hmid_rec
  have hiso := spectralHeckeSum_idempotent_isolate hIdem
  have hprod : ((pieces i₀).mult : K) * (pieces i₀).galTrace =
      (unitaryKottwitzSign X : K) * kottwitzGeomSum s terms := by
    rw [← hiso, ← hSpec, hmid_rec]
  refine ⟨hm_ne, hprod, ?_⟩
  rw [← hprod, mul_div_cancel_left₀ ((pieces i₀).galTrace) hm_ne]

/-- Matrix-induced `IsotypicProjectorFamily` on `Fin d → K` built via `Matrix.toLin'` from a family
`E : Fin r → Matrix (Fin d) (Fin d) K` of Hecke projector matrices and a Galois matrix `G`. -/
def matrixProjFamily {d r : ℕ} {K : Type*} [CommRing K]
    (E : Fin r → Matrix (Fin d) (Fin d) K) (G : Matrix (Fin d) (Fin d) K) :
    IsotypicProjectorFamily K (Fin d → K) r where
  proj i := Matrix.toLin' (E i)
  galAct := Matrix.toLin' G

/-- Criterion lifting pairwise orthogonal matrix idempotents summing to `1` and commuting with `G`
to `IsCompleteIsotypic (matrixProjFamily E G)` and `totalProjector = LinearMap.id`. -/
theorem isCompleteIsotypic_matrix {d r : ℕ} {K : Type*} [CommRing K]
    {E : Fin r → Matrix (Fin d) (Fin d) K} {G : Matrix (Fin d) (Fin d) K}
    (hidem : ∀ i : Fin r, E i * E i = E i)
    (horth : ∀ i j : Fin r, i ≠ j → E i * E j = 0)
    (hsum : ∑ i : Fin r, E i = 1)
    (hcomm : ∀ i : Fin r, G * E i = E i * G) :
    IsCompleteIsotypic (matrixProjFamily E G) ∧
      totalProjector (matrixProjFamily E G) = LinearMap.id := by
  have htot : totalProjector (matrixProjFamily E G) = LinearMap.id := by
    rw [totalProjector, matrixProjFamily]
    dsimp only
    rw [← map_sum Matrix.toLin' E Finset.univ, hsum, Matrix.toLin'_one]
  refine ⟨⟨?_, ?_, htot, ?_⟩, htot⟩
  · intro i
    rw [matrixProjFamily, ← Matrix.toLin'_mul, hidem i]
  · intro i j hij
    rw [matrixProjFamily, ← Matrix.toLin'_mul, horth i j hij, map_zero]
  · intro i
    rw [matrixProjFamily, ← Matrix.toLin'_mul, ← Matrix.toLin'_mul, hcomm i]

/-- Two-block complementary matrix idempotent theorem: any single matrix idempotent `P` (`P^2 = P`)
commuting with `G` induces a complete orthogonal projector pair `![P, 1 - P]` on `Fin d → K`. -/
theorem complementary_matrix_idempotent {d : ℕ} {K : Type*} [CommRing K]
    {P G : Matrix (Fin d) (Fin d) K} (hP : P * P = P) (hG : G * P = P * G) :
    IsCompleteIsotypic (matrixProjFamily ![P, 1 - P] G) ∧
      totalProjector (matrixProjFamily ![P, 1 - P] G) = LinearMap.id := by
  apply isCompleteIsotypic_matrix
  · intro i
    fin_cases i
    · exact hP
    · change (1 - P) * (1 - P) = 1 - P
      rw [mul_sub, sub_mul, sub_mul, mul_one, mul_one, one_mul, hP, sub_self, sub_zero]
  · intro i j hij
    fin_cases i
    · fin_cases j
      · exact False.elim (hij rfl)
      · change P * (1 - P) = 0
        rw [mul_sub, mul_one, hP, sub_self]
    · fin_cases j
      · change (1 - P) * P = 0
        rw [sub_mul, one_mul, hP, sub_self]
      · exact False.elim (hij rfl)
  · rw [Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, add_sub_cancel]
  · intro i
    fin_cases i
    · exact hG
    · change G * (1 - P) = (1 - P) * G
      rw [mul_sub, sub_mul, mul_one, one_mul, hG]

/-- Closed unitary Shimura curve datum of rank `2`, real degree `2`, level `7`, and `ℓ = 3`. -/
def unitaryRankTwoFive : SimplePelShimura :=
  { rank := 2, realDeg := 2, levelNorm := 7, ellPrime := 3, goodNorm := 5, weightShift := 0 }

/-- Closed Picard-type Shimura surface datum of rank `3`, real degree `2`, level `4`, `ℓ = 5`. -/
def unitaryRankThreeSeven : SimplePelShimura :=
  { rank := 3, realDeg := 2, levelNorm := 4, ellPrime := 5, goodNorm := 7, weightShift := 1 }

/-- Closed unitary Shimura threefold datum of rank `4`, real degree `3`, level `9`, `ℓ = 7`. -/
def unitaryRankFourShifted : SimplePelShimura :=
  { rank := 4, realDeg := 3, levelNorm := 9, ellPrime := 7, goodNorm := 11, weightShift := 2 }

/-- Closed strictly regular cocharacter weight `(4, 1, -2)` of rank `3` with central twist `2`. -/
def rankThreeWeight : PelWeight 3 := { coord := ![4, 1, -2], centralTwist := 2 }

/-- Non-scalar `2 × 2` rational Hecke operator matrix `[[3, 1], [0, 5]]` of trace `8`. -/
def ratHeckeTwo : Matrix (Fin 2) (Fin 2) ℚ := Matrix.of ![![3, 1], ![0, 5]]

/-- Non-diagonal `2 × 2` rational Galois Frobenius matrix `[[5, 3], [0, 2]]` of trace `7`. -/
def ratFrobTwo : Matrix (Fin 2) (Fin 2) ℚ := Matrix.of ![![5, 3], ![0, 2]]

/-- Block-coupled `3 × 3` rational Galois Frobenius matrix `[[2, -1, 0], [5, 4, 0], [0, 0, 7]]`. -/
def ratFrobThree : Matrix (Fin 3) (Fin 3) ℚ := Matrix.of ![![2, -1, 0], ![5, 4, 0], ![0, 0, 7]]

/-- Non-diagonal skew-idempotent `IsotypicProjectorFamily` on `Fin 2 → ℚ` commuting with
`ratFrobTwo`. -/
def ratProjTwo : IsotypicProjectorFamily ℚ (Fin 2 → ℚ) 2 :=
  matrixProjFamily ![Matrix.of ![![1, 1], ![0, 0]], 1 - Matrix.of ![![1, 1], ![0, 0]]] ratFrobTwo

/-- Block-idempotent `IsotypicProjectorFamily` on `Fin 3 → ℚ` splitting `ℚ^3` into `2 + 1`
`ratFrobThree`-invariant isotypic summands. -/
def ratProjThree : IsotypicProjectorFamily ℚ (Fin 3 → ℚ) 2 :=
  matrixProjFamily
    ![Matrix.of ![![1, 0, 0], ![0, 1, 0], ![0, 0, 0]],
      1 - Matrix.of ![![1, 0, 0], ![0, 1, 0], ![0, 0, 0]]]
    ratFrobThree

/-- Pair of concrete rational Kottwitz orbital terms with product values `-12` and `16`. -/
def ratOrbitalPair : Fin 2 → KottwitzOrbitalTerm ℚ :=
  ![{ tamagawaVol := 2, orbitalAwayP := 3, twistedAtP := -2 },
    { tamagawaVol := 4, orbitalAwayP := 2, twistedAtP := 2 }]

/-- Pair of rational automorphic-Galois spectral pieces isolated at index `0` (`mult = 2`). -/
def ratSpectralPair : Fin 2 → AutomorphicIsoPiece ℚ :=
  ![{ mult := 2, satakeChar := 1, galTrace := -2 },
    { mult := 3, satakeChar := 0, galTrace := 7 }]

/-- Non-compact split unitary modular curve graded trace `(1, -4, 5, 0, …)` with cusp classes. -/
def splitCuspTrace (q : ℕ) : ℚ :=
  if q = 0 then 1 else if q = 1 then -4 else if q = 2 then 5 else 0

/-- Unipotent `2 × 2` Frobenius matrix `[[1, 1], [0, 1]]` over `ZMod 3` with nonzero trace `2`. -/
def modThreeFrob : Matrix (Fin 2) (Fin 2) (ZMod 3) := Matrix.of ![![1, 1], ![0, 1]]

/-- Closed arithmetic verification of `unitaryRankTwoFive` across anisotropy, unramified good
place, odd coefficient prime, and prime-to-`ℓ` good residue norm. -/
theorem unitaryRankTwoFive_verified :
    IsSimpleAnisotropic unitaryRankTwoFive ∧
      IsUnramifiedGoodPlace unitaryRankTwoFive ∧
      Odd unitaryRankTwoFive.ellPrime ∧
      ¬ unitaryRankTwoFive.ellPrime ∣ unitaryRankTwoFive.goodNorm := by
  have haniso : IsSimpleAnisotropic unitaryRankTwoFive := by
    unfold IsSimpleAnisotropic unitaryRankTwoFive
    dsimp only
    omega
  have hunram : IsUnramifiedGoodPlace unitaryRankTwoFive := by
    unfold IsUnramifiedGoodPlace unitaryRankTwoFive
    dsimp only
    exact ⟨by omega, by omega, by decide⟩
  exact ⟨haniso, hunram, @odd_ellPrime unitaryRankTwoFive ⟨by decide⟩ haniso,
    @not_ellPrime_dvd_goodNorm unitaryRankTwoFive ⟨by decide⟩ hunram⟩

/-- Closed cohomological and signature invariants of `unitaryRankTwoFive`. -/
theorem unitaryRankTwoFive_invariants :
    shimuraDim unitaryRankTwoFive = 1 ∧
      divAlgDim unitaryRankTwoFive = 4 ∧
      tateShiftExp unitaryRankTwoFive = 1 ∧
      unitaryKottwitzSign unitaryRankTwoFive = -1 := by
  simp only [shimuraDim, divAlgDim, tateShiftExp, unitaryKottwitzSign, unitaryRankTwoFive]
  norm_num

/-- Closed verification of `unitaryRankThreeSeven` across anisotropy, unramified level `4`, real
dimension `4`, and positive middle-degree Kottwitz sign `+1`. -/
theorem unitaryRankThreeSeven_verified :
    IsSimpleAnisotropic unitaryRankThreeSeven ∧
      IsUnramifiedGoodPlace unitaryRankThreeSeven ∧
      realShimuraDim unitaryRankThreeSeven = 4 ∧
      unitaryKottwitzSign unitaryRankThreeSeven = 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold IsSimpleAnisotropic unitaryRankThreeSeven
    dsimp only
    omega
  · unfold IsUnramifiedGoodPlace unitaryRankThreeSeven
    dsimp only
    exact ⟨by omega, by omega, by decide⟩
  · simp [realShimuraDim, shimuraDim, unitaryRankThreeSeven]
  · simp [unitaryKottwitzSign, shimuraDim, unitaryRankThreeSeven]

/-- Closed verification of `unitaryRankFourShifted` across anisotropy, unramified level `9`, total
negative archimedean signature `11`, and shifted Weil purity weight `7`. -/
theorem unitaryRankFourShifted_verified :
    IsSimpleAnisotropic unitaryRankFourShifted ∧
      IsUnramifiedGoodPlace unitaryRankFourShifted ∧
      negSigSum unitaryRankFourShifted = 11 ∧
      tateShiftExp unitaryRankFourShifted = 7 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold IsSimpleAnisotropic unitaryRankFourShifted
    dsimp only
    omega
  · unfold IsUnramifiedGoodPlace unitaryRankFourShifted
    dsimp only
    exact ⟨by omega, by omega, by decide⟩
  · simp [negSigSum, unitaryRankFourShifted]
  · simp [tateShiftExp, shimuraDim, unitaryRankFourShifted]

/-- Closed verification of `rankThreeWeight` across strict regularity, dominance, Hodge-Tate
evaluation, and contragredient twist negation. -/
theorem rankThreeWeight_verified :
    IsRegularWeight rankThreeWeight ∧
      IsDominantWeight rankThreeWeight ∧
      hodgeTateAt rankThreeWeight 0 = 6 ∧
      (dualPelWeight rankThreeWeight).centralTwist = -2 := by
  have hreg : IsRegularWeight rankThreeWeight := by
    intro i j hij
    fin_cases i
    · fin_cases j
      · exact absurd hij (by decide)
      · simp [rankThreeWeight]
      · simp [rankThreeWeight]
    · fin_cases j
      · exact absurd hij (by decide)
      · exact absurd hij (by decide)
      · simp [rankThreeWeight]
    · fin_cases j
      all_goals exact absurd hij (by decide)
  refine ⟨hreg, isDominantWeight_of_regular hreg, ?_, ?_⟩
  · simp [hodgeTateAt, rankThreeWeight]
  · simp [dualPelWeight, rankThreeWeight]

/-- Closed Kronecker trace evaluation on `ratHeckeTwo`, `ratFrobTwo`, and `ratFrobThree`. -/
theorem ratMatrices_kronecker_traces :
    Matrix.trace ratHeckeTwo = 8 ∧
      Matrix.trace ratFrobTwo = 7 ∧
      Matrix.trace (heckeGalBlock ratHeckeTwo ratFrobTwo) = 56 ∧
      Matrix.trace ratFrobThree = 13 := by
  have htH : Matrix.trace ratHeckeTwo = 8 := by
    simp only [ratHeckeTwo, Matrix.trace, Matrix.diag, Fin.sum_univ_two, Matrix.of_apply]
    norm_num
  have htF2 : Matrix.trace ratFrobTwo = 7 := by
    simp only [ratFrobTwo, Matrix.trace, Matrix.diag, Fin.sum_univ_two, Matrix.of_apply]
    norm_num
  refine ⟨htH, htF2, ?_, ?_⟩
  · rw [(trace_heckeGalBlock_factor ratHeckeTwo ratFrobTwo).1, htH, htF2]
    norm_num
  · simp only [ratFrobThree, Matrix.trace, Matrix.diag, Fin.sum_univ_three, Matrix.of_apply]
    norm_num

/-- Closed proof that `ratProjTwo` is a non-diagonal `IsCompleteIsotypic` projector family on
`Fin 2 → ℚ` with explicit vector evaluations on both fields. -/
theorem ratProjTwo_verified :
    totalProjector ratProjTwo = LinearMap.id ∧
      IsCompleteIsotypic ratProjTwo ∧
      ratProjTwo.proj 0 ![2, 3] = ![5, 0] ∧
      ratProjTwo.galAct ![1, 0] = ![5, 0] := by
  have hcomp := complementary_matrix_idempotent
    (P := Matrix.of ![![(1 : ℚ), 1], ![0, 0]]) (G := ratFrobTwo) ?_ ?_
  · refine ⟨hcomp.2, hcomp.1, ?_, ?_⟩
    · ext k
      fin_cases k
      · simp only [ratProjTwo, matrixProjFamily, Matrix.toLin'_apply, Matrix.mulVec, dotProduct,
          Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.of_apply]
        norm_num
      · simp [ratProjTwo, matrixProjFamily, Matrix.toLin'_apply, Matrix.mulVec, dotProduct,
          Fin.sum_univ_two]
    · ext k
      fin_cases k
      all_goals
        simp [ratProjTwo, ratFrobTwo, matrixProjFamily, Matrix.toLin'_apply, Matrix.mulVec,
          dotProduct, Fin.sum_univ_two]
  · ext r c
    fin_cases r
    all_goals
      fin_cases c
      all_goals simp [Matrix.mul_apply, Fin.sum_univ_two]
  · ext r c
    fin_cases r
    · fin_cases c
      · simp [ratFrobTwo, Matrix.mul_apply, Fin.sum_univ_two]
      · simp only [ratFrobTwo, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one]
        norm_num
    · fin_cases c
      all_goals simp [ratFrobTwo, Matrix.mul_apply, Fin.sum_univ_two]

/-- Closed proof that `ratProjThree` is a block `IsCompleteIsotypic` projector family on
`Fin 3 → ℚ` with explicit `2 + 1` subspace and Frobenius evaluations. -/
theorem ratProjThree_verified :
    IsCompleteIsotypic ratProjThree ∧
      ratProjThree.proj 0 ![2, 3, 9] = ![2, 3, 0] ∧
      ratProjThree.galAct ![0, 0, 1] = ![0, 0, 7] := by
  have hcomp := complementary_matrix_idempotent
    (P := Matrix.of ![![(1 : ℚ), 0, 0], ![0, 1, 0], ![0, 0, 0]]) (G := ratFrobThree) ?_ ?_
  · refine ⟨hcomp.1, ?_, ?_⟩
    · ext k
      fin_cases k
      all_goals
        simp [ratProjThree, matrixProjFamily, Matrix.toLin'_apply, Matrix.mulVec, dotProduct,
          Fin.sum_univ_three]
    · ext k
      fin_cases k
      all_goals
        simp [ratProjThree, ratFrobThree, matrixProjFamily, Matrix.toLin'_apply, Matrix.mulVec,
          dotProduct, Fin.sum_univ_three]
  · ext r c
    fin_cases r
    all_goals
      fin_cases c
      all_goals simp [Matrix.mul_apply, Fin.sum_univ_three]
  · ext r c
    fin_cases r
    all_goals
      fin_cases c
      all_goals simp [ratFrobThree, Matrix.mul_apply, Fin.sum_univ_three]

/-- Closed evaluation of `ratOrbitalPair` across orbital factors and `kottwitzGeomSum`. -/
theorem ratOrbitalPair_verified :
    (ratOrbitalPair 0).tamagawaVol = 2 ∧
      orbitalTermVal (ratOrbitalPair 0) = -12 ∧
      orbitalTermVal (ratOrbitalPair 1) = 16 ∧
      kottwitzGeomSum Finset.univ ratOrbitalPair = 4 := by
  refine ⟨rfl, ?_, ?_, ?_⟩
  · simp only [orbitalTermVal, ratOrbitalPair, Matrix.cons_val_zero]
    norm_num
  · simp only [orbitalTermVal, ratOrbitalPair, Matrix.cons_val_one]
    norm_num
  · simp only [kottwitzGeomSum, Fin.sum_univ_two, orbitalTermVal, ratOrbitalPair,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num

/-- End-to-end Kottwitz-Harris-Taylor spectral trace isolation on `unitaryRankTwoFive` with
`ratOrbitalPair` and `ratSpectralPair`, recovering `(ratSpectralPair 0).galTrace = -2`. -/
theorem ratSpectralPair_trace_eval :
    isoPieceTrace (ratSpectralPair 0) = -4 ∧
      IsHeckeIdempotent ratSpectralPair 0 ∧
      spectralHeckeSum ratSpectralPair = -4 ∧
      (ratSpectralPair 0).galTrace =
        ((unitaryKottwitzSign unitaryRankTwoFive : ℚ) *
          kottwitzGeomSum Finset.univ ratOrbitalPair) /
          ((ratSpectralPair 0).mult : ℚ) := by
  have hgsum : kottwitzGeomSum Finset.univ ratOrbitalPair = 4 := ratOrbitalPair_verified.2.2.2
  have hidem : IsHeckeIdempotent ratSpectralPair 0 := by
    refine ⟨rfl, ?_⟩
    intro i hi
    fin_cases i
    · exact False.elim (hi rfl)
    · rfl
  have hiso0 : isoPieceTrace (ratSpectralPair 0) = -4 := by
    simp only [isoPieceTrace, ratSpectralPair, Matrix.cons_val_zero]
    norm_num
  have hspec : spectralHeckeSum ratSpectralPair = -4 := by
    rw [spectralHeckeSum_idempotent_isolate hidem]
    simp only [ratSpectralPair, Matrix.cons_val_zero]
    norm_num
  refine ⟨hiso0, hidem, hspec, ?_⟩
  have hmid := isMiddleConcentrated_pure 1 (-4 : ℚ)
  have hd : shimuraDim unitaryRankTwoFive = 1 := unitaryRankTwoFive_invariants.1
  have htf : eulerEtaleTrace (shimuraDim unitaryRankTwoFive) (pureMiddleTrace 1 (-4 : ℚ)) =
      stabilizedTrace Finset.univ ratOrbitalPair 0 := by
    rw [hd, (eulerEtaleTrace_collapse hmid.2).2.1, hmid.1, stabilizedTrace_zero_endo, hgsum]
    norm_num
  have hsp : pureMiddleTrace 1 (-4 : ℚ) (shimuraDim unitaryRankTwoFive) =
      spectralHeckeSum ratSpectralPair := by
    rw [hd, hmid.1, hspec]
  exact (kottwitz_harris_taylor_galTrace unitaryRankTwoFive Finset.univ ratOrbitalPair
    ratSpectralPair 0 hmid.2 htf hsp hidem (by decide)).2.2

/-- Positive boundary sum `splitCuspTrace 0 + splitCuspTrace 2 = 6` and alternating Euler-Poincaré
value `eulerEtaleTrace 1 splitCuspTrace = 10` on the split modular curve trace. -/
theorem splitCuspTrace_euler_eval :
    splitCuspTrace 0 + splitCuspTrace 2 = 6 ∧ eulerEtaleTrace 1 splitCuspTrace = 10 := by
  refine ⟨?_, ?_⟩
  · simp only [splitCuspTrace]
    norm_num
  · simp only [eulerEtaleTrace, Finset.sum_range_succ, Finset.sum_range_zero, splitCuspTrace]
    norm_num

/-- Counterexample 1 (Split Matrix Algebra Boundary Obstruction): for `splitCuspTrace`,
`¬ IsMiddleConcentrated 1 splitCuspTrace` and `eulerEtaleTrace 1 splitCuspTrace ≠ (-1)^1 * (-4)`. -/
theorem splitCuspTrace_boundary_sharpness :
    ¬ IsMiddleConcentrated 1 splitCuspTrace ∧
      eulerEtaleTrace 1 splitCuspTrace ≠ (-1 : ℚ) ^ 1 * splitCuspTrace 1 := by
  refine ⟨fun hM => ?_, ?_⟩
  · have h0 := hM 0 (by decide) (by decide)
    simp only [splitCuspTrace, ↓reduceIte] at h0
    norm_num at h0
  · rw [splitCuspTrace_euler_eval.2]
    simp only [splitCuspTrace]
    norm_num

/-- Counterexample 2 (Endoscopic `U(1) × U(1)` Signed-Multiplicity Cancellation): without
division-algebra simplicity, opposite Kottwitz signs on equal-multiplicity packet members yield
`endoSignedDiff 2 2 3 3 = 0` despite positive multiplicity `2` and nonzero trace `3`, making
distinct traces `t₁ ≠ t₂` indistinguishable. -/
theorem endoscopic_cancellation_sharpness :
    endoSignedDiff 2 2 (3 : ℚ) 3 = 0 ∧
      (3 : ℚ) ≠ 0 ∧
      (∀ (m : ℕ) (t₁ t₂ : ℚ), endoSignedDiff m m t₁ t₁ = endoSignedDiff m m t₂ t₂) := by
  refine ⟨?_, by norm_num, ?_⟩
  · simp only [endoSignedDiff]
    norm_num
  · intro m t₁ t₂
    simp only [endoSignedDiff, sub_self]

/-- Counterexample 3a (General Positive-Characteristic Trace Collapse): over `ZMod p`, whenever
`p ∣ m`, the `m`-fold Hecke identity block `I_m ⊗ B` has trace `0` for every `B`. -/
theorem zmod_heckeBlock_trace_zero {p m n : ℕ} (hm : p ∣ m)
    (B : Matrix (Fin n) (Fin n) (ZMod p)) :
    Matrix.trace (heckeGalBlock (1 : Matrix (Fin m) (Fin m) (ZMod p)) B) = 0 := by
  rw [(trace_heckeGalBlock_factor (1 : Matrix (Fin m) (Fin m) (ZMod p)) B).1]
  rw [Matrix.trace_one, Fintype.card_fin]
  have hcast : (m : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff m p).mpr hm
  rw [hcast, zero_mul]

/-- Counterexample 3b (Closed `ZMod 3` Non-Identifiability): `modThreeFrob` has nonzero trace `2`
in `ZMod 3`, yet at multiplicity `m = 3` (`1 ≤ 3`) its Kronecker block trace collapses to `0`, so
no scalar multiplier `c : ZMod 3` can recover `Matrix.trace modThreeFrob` without `[CharZero K]`. -/
theorem modThreeFrob_collapse_sharpness :
    Matrix.trace modThreeFrob = 2 ∧
      Matrix.trace modThreeFrob ≠ 0 ∧
      Matrix.trace (heckeGalBlock (1 : Matrix (Fin 3) (Fin 3) (ZMod 3)) modThreeFrob) = 0 ∧
      (∀ c : ZMod 3,
        Matrix.trace (heckeGalBlock (1 : Matrix (Fin 3) (Fin 3) (ZMod 3)) modThreeFrob) * c ≠
          Matrix.trace modThreeFrob) := by
  have htr : Matrix.trace modThreeFrob = 2 := by
    simp only [modThreeFrob, Matrix.trace, Matrix.diag, Fin.sum_univ_two, Matrix.of_apply]
    rfl
  have hne : (2 : ZMod 3) ≠ 0 := by decide
  have hcol : Matrix.trace (heckeGalBlock (1 : Matrix (Fin 3) (Fin 3) (ZMod 3)) modThreeFrob) =
      0 :=
    zmod_heckeBlock_trace_zero dvd_rfl modThreeFrob
  refine ⟨htr, ?_, hcol, ?_⟩
  · rw [htr]
    exact hne
  · intro c
    rw [hcol, zero_mul, htr]
    exact hne.symm

end NumberTheory.GaloisRepresentations.SimpleShimuraEtale
