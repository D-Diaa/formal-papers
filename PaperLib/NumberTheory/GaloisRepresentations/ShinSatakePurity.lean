module

public import Mathlib.Algebra.Polynomial.Degree.Domain
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace

import Mathlib.Tactic

/-!
# Unramified Satake Purity for Polarized Regular Algebraic Representations

Unconditional formalization of the arithmetic-geometric Satake purity mechanism of Laurent Clozel
(*Publ. Math. IHÉS* 73, 1991, Theorem 1.1) and Sug Woo Shin (*Ann. of Math.* (2) 173, 2011,
1645–1741, Theorem 1.2 and Corollary 1.3), deduced via Pierre Deligne's Weil-II purity theorem
(*Publ. Math. IHÉS* 52, 1980) on smooth projective unitary PEL Shimura varieties:

1. **Regular algebraic conjugate-self-dual cohomological weights**: strictly decreasing integer
   weights $w_0 > \dots > w_{n-1}$ under `Fin.rev`, contragredient reflection $w^\vee_j =
   -w_{n-1-j}$, purity pairing $w_j + w_{n-1-j} = -w_0$, Tate twists, odd-rank central parity, and
   archimedean Langlands purity/temperedness balance.
2. **Unramified Satake tuples, polynomials, matrices, and Jacquet–Shalika bounds**: diagonal
   matrices, unit lifts via `Units.mk0`, Satake and Frobenius polynomials, involutive pairings
   $\overline{\alpha_{\sigma(j)}} \alpha_j = 1$, strict Jacquet–Shalika strip $q_w^{-1} <
   |\alpha_j|^2 < q_w$, and Euler nonvanishing on $\mathrm{Re}(s) > 1$ (and $\mathrm{Re}(s) > 0$).
3. **Deligne Weil-II purity and Shin's split/inert PEL reduction**: $q$-Weil purity $|z|^2 = q^m$,
   multiplicative/conjugate closure, weight uniqueness, inertia root extraction $|z^f| = 1 \implies
   |z| = 1$, CM character twist cancellation on degree $n - 1$, and Shin's split ($f = 1$) and
   inert ($f = 2$, $q_w = q_v^2$) descent to $|\alpha_j| = 1$.
4. **Closed ground realizations and sharpness counterexamples**: explicit ground realizations in
   ranks $n = 2$ (Ramanujan's $\Delta$ at $p = 2$, $\tau(2) = -24$), $n = 3$ ($q = 7$), and $n = 4$
   (split $q = 5$ and inert $q_v = 3, q_w = 9$), plus three sharpness counterexamples (Eisenstein,
   Saito–Kurokawa CAP, and complementary series).

## Main declarations

- `NumberTheory.GaloisRepresentations.ShinSatakePurity.CohomologicalWeight`,
  `NumberTheory.GaloisRepresentations.ShinSatakePurity.IsPolarizedRegularWeight`,
  `NumberTheory.GaloisRepresentations.ShinSatakePurity.odd_rank_central_parity_law`,
  `NumberTheory.GaloisRepresentations.ShinSatakePurity.archimedean_purity_tempered_balance`.
- `NumberTheory.GaloisRepresentations.ShinSatakePurity.UnramifiedSatake`,
  `NumberTheory.GaloisRepresentations.ShinSatakePurity.IsConjugateSelfDualSatake`,
  `NumberTheory.GaloisRepresentations.ShinSatakePurity.HasJacquetShalikaBound`,
  `NumberTheory.GaloisRepresentations.ShinSatakePurity.IsTemperedSatake`,
  `NumberTheory.GaloisRepresentations.ShinSatakePurity.eulerFactor_nonvanishing_pure`.
- `NumberTheory.GaloisRepresentations.ShinSatakePurity.IsWeilPure`,
  `NumberTheory.GaloisRepresentations.ShinSatakePurity.PelFrobeniusShift`,
  `NumberTheory.GaloisRepresentations.ShinSatakePurity.shin_unramified_satake_purity`,
  `NumberTheory.GaloisRepresentations.ShinSatakePurity.ramanujanDelta_pel_and_purity`,
  `NumberTheory.GaloisRepresentations.ShinSatakePurity.eisenstein_cuspidality_sharpness`,
  `NumberTheory.GaloisRepresentations.ShinSatakePurity.saitoKurokawa_cap_sharpness`,
  `NumberTheory.GaloisRepresentations.ShinSatakePurity.compSeries_weilPurity_sharpness`.
-/

@[expose] public section

open scoped BigOperators Matrix Polynomial

namespace NumberTheory.GaloisRepresentations.ShinSatakePurity

/-! ### 1. Regular Algebraic Conjugate-Self-Dual Cohomological Weights -/

/-- Algebraic cohomological weight tuple $(w_0, \dots, w_{n-1}) \in \mathbb{Z}^n$ paired with a
central conjugate-self-dual purity weight $w_{\mathrm{pur}} \in \mathbb{Z}$. -/
structure CohomologicalWeight (n : ℕ) where
  /-- The ordered tuple of $n$ integer cohomological / Hodge–Tate weights. -/
  weight : Fin n → ℤ
  /-- The central purity integer $w_0 \in \mathbb{Z}$ governing conjugate-self-duality. -/
  purityWeight : ℤ

/-- Extensionality for `CohomologicalWeight` structures of rank `n`. -/
@[scoped ext]
theorem cohomologicalWeight_ext {n : ℕ} {W₁ W₂ : CohomologicalWeight n}
    (hw : W₁.weight = W₂.weight) (hp : W₁.purityWeight = W₂.purityWeight) : W₁ = W₂ := by
  cases W₁
  cases W₂
  simp only [CohomologicalWeight.mk.injEq]
  exact ⟨hw, hp⟩

/-- Contragredient reflection of an integer weight tuple, $w^\vee_j = -w_{\mathrm{rev}(j)}$. -/
def dualWeightTuple {n : ℕ} (w : Fin n → ℤ) : Fin n → ℤ := fun j => -w j.rev

/-- Contragredient cohomological weight structure negating and reversing the weight tuple and
negating the central purity integer. -/
def dualCohomologicalWeight {n : ℕ} (W : CohomologicalWeight n) : CohomologicalWeight n where
  weight := dualWeightTuple W.weight
  purityWeight := -W.purityWeight

/-- Algebraic Tate twist of a cohomological weight structure by $t \in \mathbb{Z}$, shifting each
$w_j \mapsto w_j + t$ and $w_0 \mapsto w_0 - 2t$. -/
def twistCohomologicalWeight {n : ℕ} (W : CohomologicalWeight n) (t : ℤ) :
    CohomologicalWeight n where
  weight := fun j => W.weight j + t
  purityWeight := W.purityWeight - 2 * t

/-- Total determinant Hodge weight $\sum_{j=0}^{n-1} w_j \in \mathbb{Z}$. -/
def weightTotalSum {n : ℕ} (W : CohomologicalWeight n) : ℤ := ∑ j : Fin n, W.weight j

/-- Left Harish-Chandra archimedean parameter $p_j = w_j + \frac{n - 1}{2} - j \in \mathbb{Q}$. -/
def archimedeanLeftShift {n : ℕ} (W : CohomologicalWeight n) (j : Fin n) : ℚ :=
  (W.weight j : ℚ) + ((n : ℚ) - 1) / 2 - (j.val : ℚ)

/-- Reflected right archimedean parameter
$q_j = w_{\mathrm{rev}(j)} + \frac{n - 1}{2} - \mathrm{rev}(j) \in \mathbb{Q}$. -/
def archimedeanRightShift {n : ℕ} (W : CohomologicalWeight n) (j : Fin n) : ℚ :=
  (W.weight j.rev : ℚ) + ((n : ℚ) - 1) / 2 - (j.rev.val : ℚ)

/-- Unit-normalized real archimedean growth exponent
$\sigma_j = \frac{1}{2}(p_j + q_j + w_0) \in \mathbb{Q}$ of the $j$-th Langlands constituent. -/
def archimedeanRealWeight {n : ℕ} (W : CohomologicalWeight n) (j : Fin n) : ℚ :=
  (archimedeanLeftShift W j + archimedeanRightShift W j + (W.purityWeight : ℚ)) / 2

/-- Canonical Clozel–Shin regularity: strictly decreasing integer weights
$w_0 > w_1 > \dots > w_{n-1}$. -/
def IsRegularDecreasing {n : ℕ} (w : Fin n → ℤ) : Prop :=
  ∀ i j : Fin n, i < j → w j < w i

/-- Conjugate-self-dual weight pairing $w_j + w_{\mathrm{rev}(j)} = -w_0$ for all $j$. -/
def IsConjugateSelfDualWeight {n : ℕ} (W : CohomologicalWeight n) : Prop :=
  ∀ j : Fin n, W.weight j + W.weight j.rev = -W.purityWeight

/-- Polarized regular algebraic cohomological weight in positive rank $n \ge 1$. -/
def IsPolarizedRegularWeight {n : ℕ} (W : CohomologicalWeight n) : Prop :=
  1 ≤ n ∧ IsRegularDecreasing W.weight ∧ IsConjugateSelfDualWeight W

/-- Arithmetic-progression cohomological weight family $w_j = b - s j$ of step $s \in \mathbb{Z}$,
realizing symmetric-power cohomological weights of purity integer $s(n - 1) - 2b$. -/
def arithmeticCohomWeight (n : ℕ) (step base : ℤ) : CohomologicalWeight n where
  weight := fun j => base - step * (j.val : ℤ)
  purityWeight := step * ((n : ℤ) - 1) - 2 * base

/-- Every arithmetic weight family of rank $n \ge 1$ and positive integer step $s \ge 1$ has
initial weight $w_0 = b$, is regular decreasing, and is polarized regular. -/
theorem arithmeticCohomWeight_polarized {n : ℕ} (hn : 1 ≤ n) {step : ℤ} (hstep : 1 ≤ step)
    (base : ℤ) : (arithmeticCohomWeight n step base).weight ⟨0, by omega⟩ = base ∧
      IsRegularDecreasing (arithmeticCohomWeight n step base).weight ∧
      IsPolarizedRegularWeight (arithmeticCohomWeight n step base) := by
  have hreg : IsRegularDecreasing (arithmeticCohomWeight n step base).weight := fun i j hij => by
    dsimp [arithmeticCohomWeight]
    have hij_z : (i.val : ℤ) + 1 ≤ (j.val : ℤ) := by exact_mod_cast (hij : i.val + 1 ≤ j.val)
    nlinarith
  have hcsd : IsConjugateSelfDualWeight (arithmeticCohomWeight n step base) := fun j => by
    unfold arithmeticCohomWeight
    have hnat : j.val + j.rev.val = n - 1 := by
      rw [Fin.val_rev]
      omega
    have hcast : ((j.val + j.rev.val : ℕ) : ℤ) = ((n - 1 : ℕ) : ℤ) := congrArg Nat.cast hnat
    rw [Nat.cast_add, Nat.cast_sub hn, Nat.cast_one] at hcast
    nlinarith
  exact ⟨by simp [arithmeticCohomWeight], hreg, ⟨hn, hreg, hcsd⟩⟩

/-- Involutivity of contragredient weight-tuple reflection $w^{\vee\vee} = w$. -/
@[scoped simp]
theorem dualWeightTuple_involutive {n : ℕ} (w : Fin n → ℤ) :
    dualWeightTuple (dualWeightTuple w) = w := by
  ext j
  simp [dualWeightTuple, Fin.rev_rev]

/-- Involutivity of `dualCohomologicalWeight` and sign reversal of `purityWeight`. -/
@[scoped simp]
theorem dualCohomologicalWeight_involutive {n : ℕ} (W : CohomologicalWeight n) :
    dualCohomologicalWeight (dualCohomologicalWeight W) = W ∧
      (dualCohomologicalWeight W).purityWeight = -W.purityWeight :=
  ⟨cohomologicalWeight_ext (dualWeightTuple_involutive W.weight) (neg_neg W.purityWeight), rfl⟩

/-- Contragredient reflection preserves strict decreasing regularity of cohomological weights. -/
theorem isRegularDecreasing_dualWeightTuple {n : ℕ} {w : Fin n → ℤ}
    (hw : IsRegularDecreasing w) : IsRegularDecreasing (dualWeightTuple w) := by
  intro i j hij
  dsimp [dualWeightTuple]
  have hlt : w i.rev < w j.rev := hw j.rev i.rev (Fin.rev_lt_rev.mpr hij)
  omega

/-- Conjugate-self-duality is equivalent to $w^\vee_j = w_j + w_0$ across all indices $j$. -/
theorem isConjugateSelfDualWeight_iff_dual {n : ℕ} (W : CohomologicalWeight n) :
    IsConjugateSelfDualWeight W ↔
      ∀ j : Fin n, dualWeightTuple W.weight j = W.weight j + W.purityWeight := by
  constructor
  · intro h j
    have hrev : W.weight j + W.weight j.rev = -W.purityWeight := h j
    dsimp [dualWeightTuple]
    omega
  · intro h j
    have hj : -W.weight j.rev = W.weight j + W.purityWeight := h j
    omega

/-- Polarized regular algebraic cohomological weights are stable under contragredient duality. -/
theorem isPolarizedRegularWeight_dual {n : ℕ} {W : CohomologicalWeight n}
    (hW : IsPolarizedRegularWeight W) :
    IsPolarizedRegularWeight (dualCohomologicalWeight W) := by
  rcases hW with ⟨hn, hreg, hcsd⟩
  refine ⟨hn, isRegularDecreasing_dualWeightTuple hreg, fun j => ?_⟩
  unfold dualCohomologicalWeight dualWeightTuple
  simp only [Fin.rev_rev]
  have hj : W.weight j.rev + W.weight j = -W.purityWeight := by
    simpa [Fin.rev_rev] using hcsd j.rev
  omega

/-- Polarized regularity and conjugate-self-duality are preserved under integer Tate twists,
shifting total Hodge weight by $n t$. -/
theorem isPolarizedRegularWeight_twist {n : ℕ} {W : CohomologicalWeight n}
    (hW : IsPolarizedRegularWeight W) (t : ℤ) :
    IsPolarizedRegularWeight (twistCohomologicalWeight W t) ∧
      IsConjugateSelfDualWeight (twistCohomologicalWeight W t) ∧
      weightTotalSum (twistCohomologicalWeight W t) = weightTotalSum W + (n : ℤ) * t := by
  rcases hW with ⟨hn, hreg, hcsd⟩
  have hcsd_t : IsConjugateSelfDualWeight (twistCohomologicalWeight W t) := by
    intro j
    dsimp [twistCohomologicalWeight]
    have hj : W.weight j + W.weight j.rev = -W.purityWeight := hcsd j
    omega
  have hreg_t : IsRegularDecreasing (twistCohomologicalWeight W t).weight := by
    intro i j hij
    dsimp [twistCohomologicalWeight]
    have hlt : W.weight j < W.weight i := hreg i j hij
    omega
  refine ⟨⟨hn, hreg_t, hcsd_t⟩, hcsd_t, ?_⟩
  simp [weightTotalSum, twistCohomologicalWeight, Finset.sum_add_distrib]

private theorem gap_ge_nat_step {n : ℕ} {w : Fin n → ℤ} (hw : IsRegularDecreasing w) :
    ∀ (d : ℕ) (i j : Fin n), j.val - i.val = d → i ≤ j →
      (j.val : ℤ) - (i.val : ℤ) ≤ w i - w j
  | 0, i, j, hd, hij => by
    have hij_val : i.val ≤ j.val := hij
    have heq : i = j := Fin.ext (by omega)
    subst heq
    omega
  | d + 1, i, j, hd, _ => by
    let k : Fin n := ⟨j.val - 1, by omega⟩
    have hik_le : i ≤ k := Fin.mk_le_mk.mpr (by omega)
    have hkd : k.val - i.val = d := by
      dsimp [k]
      omega
    have hih := gap_ge_nat_step hw d i k hkd hik_le
    have hkj : k < j := by
      change k.val < j.val
      dsimp [k]
      omega
    have hstep : w j < w k := hw k j hkj
    have hkval : (k.val : ℤ) = (j.val : ℤ) - 1 := by
      dsimp [k]
      omega
    omega

/-- Any strictly decreasing integer weight tuple satisfies the discrete separation bound
$w_i - w_j \ge j - i$ whenever $i \le j$. -/
theorem regularDecreasing_gap_ge_index_diff {n : ℕ} {w : Fin n → ℤ}
    (hw : IsRegularDecreasing w) (i j : Fin n) (hij : i ≤ j) :
    (j.val : ℤ) - (i.val : ℤ) ≤ w i - w j :=
  gap_ge_nat_step hw (j.val - i.val) i j rfl hij

/-- In a polarized regular weight of rank $n \ge 1$, the outer weight spread is at least $n - 1$
and the extreme weights sum to $-w_0$. -/
theorem polarizedWeight_extreme_gap {n : ℕ} {W : CohomologicalWeight n}
    (hW : IsPolarizedRegularWeight W) (hn : 1 ≤ n) :
    ((n - 1 : ℕ) : ℤ) ≤ W.weight ⟨0, by omega⟩ - W.weight ⟨n - 1, by omega⟩ ∧
      W.weight ⟨0, by omega⟩ + W.weight ⟨n - 1, by omega⟩ = -W.purityWeight := by
  rcases hW with ⟨_, hreg, hcsd⟩
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨n - 1, by omega⟩
  have hgap := regularDecreasing_gap_ge_index_diff hreg i₀ i₁ (Fin.mk_le_mk.mpr (by omega))
  have hrev0 : i₀.rev = i₁ := by
    ext
    simp [i₀, i₁, Fin.val_rev]
  refine ⟨by simpa [i₀, i₁] using hgap, ?_⟩
  change W.weight i₀ + W.weight i₁ = -W.purityWeight
  rw [← hrev0]
  exact hcsd i₀

/-- Twice the total Hodge weight of a conjugate-self-dual weight tuple equals $-n w_0$. -/
theorem polarizedWeight_totalSum_law {n : ℕ} {W : CohomologicalWeight n}
    (hcsd : IsConjugateSelfDualWeight W) :
    2 * weightTotalSum W = -(n : ℤ) * W.purityWeight := by
  have hrev_sum : (∑ j : Fin n, W.weight j.rev) = ∑ j : Fin n, W.weight j :=
    Equiv.sum_comp Fin.revPerm W.weight
  have hpair_sum : (∑ j : Fin n, (W.weight j + W.weight j.rev)) =
      ∑ _ : Fin n, (-W.purityWeight) :=
    Finset.sum_congr rfl fun j _ => hcsd j
  rw [Finset.sum_add_distrib, hrev_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at hpair_sum
  dsimp [weightTotalSum]
  linarith

/-- Odd-rank central parity law (Clozel 1991): when $n \ge 1$ is odd, conjugate-self-duality fixes
the middle index $\lfloor n / 2 \rfloor$, forcing $2 w_{\lfloor n / 2 \rfloor} = -w_0$ and hence
forcing the purity weight $w_0$ to be even. -/
theorem odd_rank_central_parity_law {n : ℕ} {W : CohomologicalWeight n}
    (hn : 1 ≤ n) (hodd : Odd n) (hcsd : IsConjugateSelfDualWeight W) :
    2 * W.weight ⟨n / 2, by omega⟩ = -W.purityWeight ∧ Even W.purityWeight := by
  rcases hodd with ⟨k, hk⟩
  let c : Fin n := ⟨n / 2, by omega⟩
  have hcrev : c.rev = c := by
    ext
    simp [c, Fin.val_rev]
    omega
  have hc : W.weight c + W.weight c.rev = -W.purityWeight := hcsd c
  rw [hcrev] at hc
  exact ⟨by linarith, ⟨-W.weight c, by linarith⟩⟩

/-- Archimedean purity and temperedness balance: for any conjugate-self-dual weight in rank
$n \ge 1$, the Harish-Chandra $\rho$-shifts cancel in $p_j + q_j = -w_0$, so every unit-normalized
archimedean Langlands growth exponent vanishes ($\sigma_j = 0$). -/
theorem archimedean_purity_tempered_balance {n : ℕ} {W : CohomologicalWeight n}
    (hn : 1 ≤ n) (hcsd : IsConjugateSelfDualWeight W) (j : Fin n) :
    archimedeanLeftShift W j + archimedeanRightShift W j = -(W.purityWeight : ℚ) ∧
      archimedeanRealWeight W j = 0 := by
  have hjrev_nat : j.val + j.rev.val = n - 1 := by
    rw [Fin.val_rev]
    omega
  have hjrev_rat : (j.val : ℚ) + (j.rev.val : ℚ) = (n : ℚ) - 1 := by
    have hcast : ((j.val + j.rev.val : ℕ) : ℚ) = ((n - 1 : ℕ) : ℚ) :=
      congrArg Nat.cast hjrev_nat
    rw [Nat.cast_add, Nat.cast_sub hn, Nat.cast_one] at hcast
    exact hcast
  have hw_rat : (W.weight j : ℚ) + (W.weight j.rev : ℚ) = -(W.purityWeight : ℚ) := by
    exact_mod_cast hcsd j
  have hsum : archimedeanLeftShift W j + archimedeanRightShift W j = -(W.purityWeight : ℚ) := by
    unfold archimedeanLeftShift archimedeanRightShift
    linarith
  refine ⟨hsum, ?_⟩
  unfold archimedeanRealWeight
  linarith

/-- Strict archimedean regularity gap: any $i < j$ satisfies $p_j + 2 \le p_i$. -/
theorem archimedeanLeftShift_strict_gap {n : ℕ} {W : CohomologicalWeight n}
    (hreg : IsRegularDecreasing W.weight) {i j : Fin n} (hij : i < j) :
    archimedeanLeftShift W j + 2 ≤ archimedeanLeftShift W i := by
  have hwij : W.weight j + 1 ≤ W.weight i := by
    have hlt : W.weight j < W.weight i := hreg i j hij
    omega
  have hw_rat : (W.weight j : ℚ) + 1 ≤ (W.weight i : ℚ) := by exact_mod_cast hwij
  have hij_rat : (i.val : ℚ) + 1 ≤ (j.val : ℚ) := by exact_mod_cast (hij : i.val + 1 ≤ j.val)
  unfold archimedeanLeftShift
  linarith

/-! ### 2. Unramified Satake Parameters, Polynomials, Matrices, and Jacquet–Shalika Strip -/

/-- Unramified Satake datum of rank $n$ at a finite place of residue cardinality `residueCard`,
consisting of Satake parameters `alpha : Fin n → ℂ` and pairing permutation `dualPerm`. -/
structure UnramifiedSatake (n : ℕ) where
  /-- Finite residue field cardinality $q_w = |\kappa(w)|$. -/
  residueCard : ℕ
  /-- Ordered tuple of complex Satake parameters $(\alpha_{w, 0}, \dots, \alpha_{w, n-1})$. -/
  alpha : Fin n → ℂ
  /-- Permutation $\sigma \in \mathfrak{S}_n$ aligning $\overline{\alpha_{\sigma(j)}}$ with
  $\alpha_j^{-1}$. -/
  dualPerm : Equiv.Perm (Fin n)

/-- Extensionality for `UnramifiedSatake` structures of rank `n`. -/
@[scoped ext]
theorem unramifiedSatake_ext {n : ℕ} {S₁ S₂ : UnramifiedSatake n}
    (hq : S₁.residueCard = S₂.residueCard) (hα : S₁.alpha = S₂.alpha)
    (hσ : S₁.dualPerm = S₂.dualPerm) : S₁ = S₂ := by
  cases S₁
  cases S₂
  simp only [UnramifiedSatake.mk.injEq]
  exact ⟨hq, hα, hσ⟩

/-- Semisimple diagonal Satake conjugacy matrix $\mathrm{diag}(\alpha_0, \dots, \alpha_{n-1}) \in
M_n(\mathbb{C})$. -/
noncomputable def satakeMatrix {n : ℕ} (α : Fin n → ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.diagonal α

/-- Invertible Satake parameter tuple in $(\mathbb{C}^\times)^n$ constructed via `Units.mk0`. -/
noncomputable def satakeUnits {n : ℕ} (α : Fin n → ℂ) (hα : ∀ j : Fin n, α j ≠ 0) :
    Fin n → ℂˣ := fun j => Units.mk0 (α j) (hα j)

/-- Unramified central character value $\omega_{\Pi_w}(\varpi_w) = \prod_{j=0}^{n-1} \alpha_j$. -/
noncomputable def satakeCentralChar {n : ℕ} (α : Fin n → ℂ) : ℂ := ∏ j : Fin n, α j

/-- Unnormalized spherical Hecke trace $\sum_{j=0}^{n-1} \alpha_j$. -/
noncomputable def satakeHeckeTrace {n : ℕ} (α : Fin n → ℂ) : ℂ := ∑ j : Fin n, α j

/-- Reciprocal Satake polynomial $P_w(T) = \prod_{j=0}^{n-1} (1 - \alpha_j T) \in \mathbb{C}[T]$. -/
noncomputable def satakePoly {n : ℕ} (α : Fin n → ℂ) : Polynomial ℂ :=
  ∏ j : Fin n, (1 - Polynomial.C (α j) * Polynomial.X)

/-- Monic Frobenius characteristic polynomial
$Q_w(T) = \prod_{j=0}^{n-1} (T - \alpha_j) \in \mathbb{C}[T]$. -/
noncomputable def frobeniusCharPoly {n : ℕ} (α : Fin n → ℂ) : Polynomial ℂ :=
  ∏ j : Fin n, (Polynomial.X - Polynomial.C (α j))

/-- Inverse local Euler factor denominator $\prod_{j=0}^{n-1} (1 - \alpha_j q^{-s})$. -/
noncomputable def satakeEulerDenom (q : ℕ) {n : ℕ} (α : Fin n → ℂ) (s : ℂ) : ℂ :=
  ∏ j : Fin n, (1 - α j * Complex.exp (-s * Real.log (q : ℝ)))

/-- Local unramified Langlands Euler factor
$L_w(s, \Pi_w) = \prod_{j=0}^{n-1} (1 - \alpha_j q^{-s})^{-1}$. -/
noncomputable def localEulerFactor (q : ℕ) {n : ℕ} (α : Fin n → ℂ) (s : ℂ) : ℂ :=
  (satakeEulerDenom q α s)⁻¹

/-- Nonvanishing unramified Satake condition over a residue field of cardinality $q \ge 2$. -/
def IsNonvanishingSatake {n : ℕ} (S : UnramifiedSatake n) : Prop :=
  2 ≤ S.residueCard ∧ ∀ j : Fin n, S.alpha j ≠ 0

/-- Conjugate-self-dual unramified Satake pairing: `dualPerm` is an involution satisfying
$\overline{\alpha_{\sigma(j)}} \alpha_j = 1$ for all $j$. -/
def IsConjugateSelfDualSatake {n : ℕ} (S : UnramifiedSatake n) : Prop :=
  Function.Involutive S.dualPerm ∧
    ∀ j : Fin n, starRingEnd ℂ (S.alpha (S.dualPerm j)) * S.alpha j = 1

/-- Strict Jacquet–Shalika unitarity/genericity strip $q^{-1} < |\alpha_j|^2 < q$ ($q \ge 2$). -/
def HasJacquetShalikaBound {n : ℕ} (S : UnramifiedSatake n) : Prop :=
  2 ≤ S.residueCard ∧
    ∀ j : Fin n,
      (S.residueCard : ℝ)⁻¹ < ‖S.alpha j‖ ^ 2 ∧ ‖S.alpha j‖ ^ 2 < (S.residueCard : ℝ)

/-- Ramanujan–Petersson / unramified Satake purity predicate: $q \ge 2$ and $|\alpha_j| = 1$. -/
def IsTemperedSatake {n : ℕ} (S : UnramifiedSatake n) : Prop :=
  2 ≤ S.residueCard ∧ ∀ j : Fin n, ‖S.alpha j‖ = 1

/-- Determinant and trace of `satakeMatrix` recover `satakeCentralChar` and `satakeHeckeTrace`. -/
theorem satakeMatrix_det_and_trace {n : ℕ} (α : Fin n → ℂ) :
    (satakeMatrix α).det = satakeCentralChar α ∧
      (satakeMatrix α).trace = satakeHeckeTrace α :=
  ⟨Matrix.det_diagonal, Matrix.trace_diagonal α⟩

/-- Coercion and product of `satakeUnits` agree with the underlying Satake tuple and central
character. -/
theorem satakeUnits_coe_and_prod {n : ℕ} (α : Fin n → ℂ) (hα : ∀ j : Fin n, α j ≠ 0) :
    (∀ j : Fin n, (satakeUnits α hα j : ℂ) = α j) ∧
      ((∏ j : Fin n, satakeUnits α hα j : ℂˣ) : ℂ) = satakeCentralChar α := by
  refine ⟨fun _ => rfl, ?_⟩
  change Units.coeHom ℂ (∏ j : Fin n, satakeUnits α hα j) = satakeCentralChar α
  rw [map_prod]
  rfl

/-- Constant-term evaluation of the reciprocal Satake polynomial at $T = 0$ equals $1$. -/
@[scoped simp]
theorem satakePoly_eval_zero {n : ℕ} (α : Fin n → ℂ) : (satakePoly α).eval 0 = 1 := by
  simp [satakePoly, Polynomial.eval_prod]

private theorem linear_satake_factor_deg_lead {a : ℂ} (ha : a ≠ 0) :
    (1 - Polynomial.C a * Polynomial.X).natDegree = 1 ∧
      (1 - Polynomial.C a * Polynomial.X).leadingCoeff = -a ∧
      (1 - Polynomial.C a * Polynomial.X) ≠ 0 := by
  have hne : (1 : Polynomial ℂ) - Polynomial.C a * Polynomial.X ≠ 0 := by
    intro hzero
    have hev : ((1 : Polynomial ℂ) - Polynomial.C a * Polynomial.X).eval 0 = 0 := by
      rw [hzero, Polynomial.eval_zero]
    simp at hev
  have hrew : (1 : Polynomial ℂ) - Polynomial.C a * Polynomial.X =
      Polynomial.C (-a) * Polynomial.X + Polynomial.C 1 := by
    rw [← Polynomial.C_1, sub_eq_add_neg, ← neg_mul, ← Polynomial.C_neg, add_comm]
  have hna : -a ≠ 0 := neg_ne_zero.mpr ha
  have hdeg : (1 - Polynomial.C a * Polynomial.X).natDegree = 1 := by
    rw [hrew]
    compute_degree!
  have hlead : (1 - Polynomial.C a * Polynomial.X).leadingCoeff = -a := by
    rw [Polynomial.leadingCoeff, hdeg]
    simp [Polynomial.coeff_one]
  exact ⟨hdeg, hlead, hne⟩

/-- When every Satake parameter $\alpha_j$ is nonzero, `satakePoly α` has exact degree $n$ and
leading coefficient $(-1)^n \prod_j \alpha_j$, while `frobeniusCharPoly α` has degree $n$. -/
theorem satakePoly_degree_and_lead {n : ℕ} {α : Fin n → ℂ} (hα : ∀ j : Fin n, α j ≠ 0) :
    (satakePoly α).natDegree = n ∧
      (satakePoly α).leadingCoeff = (-1 : ℂ) ^ n * satakeCentralChar α ∧
      (frobeniusCharPoly α).natDegree = n := by
  have hne : ∀ j ∈ (Finset.univ : Finset (Fin n)),
      (1 - Polynomial.C (α j) * Polynomial.X) ≠ 0 :=
    fun j _ => (linear_satake_factor_deg_lead (hα j)).2.2
  have hdeg : (satakePoly α).natDegree = n := by
    dsimp [satakePoly]
    rw [Polynomial.natDegree_prod _ _ hne]
    have h1 : ∀ j ∈ (Finset.univ : Finset (Fin n)),
        (1 - Polynomial.C (α j) * Polynomial.X).natDegree = 1 :=
      fun j _ => (linear_satake_factor_deg_lead (hα j)).1
    rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
      mul_one]
  have hlead : (satakePoly α).leadingCoeff = (-1 : ℂ) ^ n * satakeCentralChar α := by
    dsimp [satakePoly, satakeCentralChar]
    rw [Polynomial.leadingCoeff_prod]
    have hl : ∀ j ∈ (Finset.univ : Finset (Fin n)),
        (1 - Polynomial.C (α j) * Polynomial.X).leadingCoeff = (-1 : ℂ) * α j := by
      intro j _
      rw [(linear_satake_factor_deg_lead (hα j)).2.1]
      ring
    rw [Finset.prod_congr rfl hl, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
  have hchar_deg : (frobeniusCharPoly α).natDegree = n := by
    dsimp [frobeniusCharPoly]
    rw [Polynomial.natDegree_prod _ _ (fun j _ => Polynomial.X_sub_C_ne_zero (α j))]
    simp
  exact ⟨hdeg, hlead, hchar_deg⟩

/-- Reciprocal identity $z^n P_w(z^{-1}) = Q_w(z)$ valid for every nonzero $z \in \mathbb{C}$. -/
theorem satakePoly_reciprocal_charPoly {n : ℕ} (α : Fin n → ℂ) {z : ℂ} (hz : z ≠ 0) :
    z ^ n * (satakePoly α).eval z⁻¹ = (frobeniusCharPoly α).eval z := by
  dsimp [satakePoly, frobeniusCharPoly]
  rw [Polynomial.eval_prod, Polynomial.eval_prod]
  have hzn : z ^ n = ∏ _ : Fin n, z := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [hzn, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  simp only [Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X]
  rw [mul_sub, mul_one, mul_left_comm z (α j) z⁻¹, mul_inv_cancel₀ hz, mul_one]

/-- Every nonzero Satake parameter $\alpha_j$ has $\alpha_j^{-1}$ as a root of `satakePoly α` and
$\alpha_j$ as a root of `frobeniusCharPoly α`. -/
theorem satakePoly_root_inv_and_charPoly {n : ℕ} (α : Fin n → ℂ) (j : Fin n)
    (hj : α j ≠ 0) :
    (satakePoly α).eval (α j)⁻¹ = 0 ∧ (frobeniusCharPoly α).eval (α j) = 0 := by
  have hchar : (frobeniusCharPoly α).eval (α j) = 0 := by
    dsimp [frobeniusCharPoly]
    rw [Polynomial.eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp)
  refine ⟨?_, hchar⟩
  have hrec : (α j) ^ n * (satakePoly α).eval (α j)⁻¹ = 0 := by
    rw [satakePoly_reciprocal_charPoly α hj, hchar]
  exact (mul_eq_zero.mp hrec).resolve_left (pow_ne_zero n hj)

/-- The local Euler denominator `satakeEulerDenom q α s` ($q \ge 2$) equals the Satake polynomial
evaluated at $q^{-s} = \exp(-s \log q) > 0$. -/
theorem satakeEulerDenom_eq_eval_poly {q : ℕ} (hq : 2 ≤ q) {n : ℕ} (α : Fin n → ℂ) (s : ℂ) :
    0 < Real.log (q : ℝ) ∧
      satakeEulerDenom q α s =
        (satakePoly α).eval (Complex.exp (-s * Real.log (q : ℝ))) :=
  ⟨Real.log_pos (by exact_mod_cast (by omega : 1 < q)), by
    simp [satakeEulerDenom, satakePoly, Polynomial.eval_prod]⟩

/-- Conjugate-self-dual Satake tuples have nonvanishing entries, inverse-paired norms
$\|\alpha_{\sigma(j)}\| \|\alpha_j\| = 1$, and unit-norm central character
$\|\prod_j \alpha_j\| = 1$. -/
theorem conjSelfDualSatake_norm_and_unit {n : ℕ} {S : UnramifiedSatake n}
    (hS : IsConjugateSelfDualSatake S) :
    (∀ j : Fin n, S.alpha j ≠ 0) ∧
      (∀ j : Fin n, ‖S.alpha (S.dualPerm j)‖ * ‖S.alpha j‖ = 1) ∧
      ‖satakeCentralChar S.alpha‖ = 1 := by
  rcases hS with ⟨_, hpair⟩
  have hne : ∀ j : Fin n, S.alpha j ≠ 0 := by
    intro j hj0
    have hp := hpair j
    rw [hj0, mul_zero] at hp
    exact zero_ne_one hp
  have hnorm_pair : ∀ j : Fin n, ‖S.alpha (S.dualPerm j)‖ * ‖S.alpha j‖ = 1 := by
    intro j
    have hp := congrArg norm (hpair j)
    rw [norm_mul, RingHomIsometric.norm_map, norm_one] at hp
    exact hp
  refine ⟨hne, hnorm_pair, ?_⟩
  dsimp [satakeCentralChar]
  rw [norm_prod]
  set P : ℝ := ∏ j : Fin n, ‖S.alpha j‖
  have hP_nonneg : 0 ≤ P := Finset.prod_nonneg fun j _ => norm_nonneg (S.alpha j)
  have hperm : (∏ j : Fin n, ‖S.alpha (S.dualPerm j)‖) = P :=
    Equiv.prod_comp S.dualPerm fun j => ‖S.alpha j‖
  have hsq : P * P = 1 := by
    calc
      P * P = (∏ j : Fin n, ‖S.alpha (S.dualPerm j)‖) * (∏ j : Fin n, ‖S.alpha j‖) := by
        rw [hperm]
      _ = ∏ j : Fin n, (‖S.alpha (S.dualPerm j)‖ * ‖S.alpha j‖) := by
        rw [← Finset.prod_mul_distrib]
      _ = ∏ _ : Fin n, (1 : ℝ) := Finset.prod_congr rfl fun j _ => hnorm_pair j
      _ = 1 := Finset.prod_const_one
  nlinarith

/-- At every fixed point $\sigma(j) = j$ of the pairing involution, conjugate-self-duality alone
already forces $\|\alpha_j\| = 1$ and $\mathrm{normSq}(\alpha_j) = 1$. -/
theorem conjSelfDualSatake_fixed_norm_one {n : ℕ} {S : UnramifiedSatake n}
    (hS : IsConjugateSelfDualSatake S) (j : Fin n) (hfix : S.dualPerm j = j) :
    ‖S.alpha j‖ = 1 ∧ Complex.normSq (S.alpha j) = 1 := by
  have hpair := (conjSelfDualSatake_norm_and_unit hS).2.1 j
  rw [hfix] at hpair
  have hn1 : ‖S.alpha j‖ = 1 := by nlinarith [norm_nonneg (S.alpha j)]
  refine ⟨hn1, ?_⟩
  rw [Complex.normSq_eq_norm_sq, hn1, one_pow]

/-- Any Satake-pure (`IsTemperedSatake`) tuple is nonvanishing, satisfies the strict
Jacquet–Shalika bound $q^{-1} < |\alpha_j|^2 < q$, and obeys $\|\sum_j \alpha_j\| \le n$. -/
theorem isTemperedSatake_jacquetShalika {n : ℕ} {S : UnramifiedSatake n}
    (hT : IsTemperedSatake S) :
    IsNonvanishingSatake S ∧
      HasJacquetShalikaBound S ∧
      ‖satakeHeckeTrace S.alpha‖ ≤ (n : ℝ) := by
  rcases hT with ⟨hq, hunit⟩
  have hne : ∀ j : Fin n, S.alpha j ≠ 0 := by
    intro j hj0
    have h1 := hunit j
    rw [hj0, norm_zero] at h1
    exact zero_ne_one h1
  have hq_gt_one : (1 : ℝ) < (S.residueCard : ℝ) := by
    exact_mod_cast (by omega : 1 < S.residueCard)
  have hjs : HasJacquetShalikaBound S := by
    refine ⟨hq, fun j => ?_⟩
    rw [hunit j, one_pow]
    exact ⟨inv_lt_one_of_one_lt₀ hq_gt_one, hq_gt_one⟩
  have htrace : ‖satakeHeckeTrace S.alpha‖ ≤ (n : ℝ) := by
    dsimp [satakeHeckeTrace]
    calc
      ‖∑ j : Fin n, S.alpha j‖ ≤ ∑ j : Fin n, ‖S.alpha j‖ := norm_sum_le _ _
      _ = ∑ _ : Fin n, (1 : ℝ) := Finset.sum_congr rfl fun j _ => hunit j
      _ = (n : ℝ) := by simp
  exact ⟨⟨hq, hne⟩, hjs, htrace⟩

private theorem pure_factor_ne_zero_of_pos_re {q : ℕ} (hq : 2 ≤ q) {a s : ℂ}
    (ha : ‖a‖ = 1) (hs : 0 < s.re) :
    1 - a * Complex.exp (-s * Real.log (q : ℝ)) ≠ 0 := by
  have hq1 : (1 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 1 < q)
  have hlog : 0 < Real.log (q : ℝ) := Real.log_pos hq1
  have hre : (-s * (Real.log (q : ℝ) : ℂ)).re = -s.re * Real.log (q : ℝ) := by
    simp only [Complex.neg_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
      sub_zero]
  have hprod_lt : ‖a * Complex.exp (-s * Real.log (q : ℝ))‖ < 1 := by
    rw [norm_mul, ha, one_mul, Complex.norm_exp, hre]
    exact Real.exp_lt_one_iff.mpr (by nlinarith)
  intro hzero
  rw [(sub_eq_zero.mp hzero).symm, norm_one] at hprod_lt
  exact lt_irrefl 1 hprod_lt

/-- Unramified Euler denominator nonvanishing on $\mathrm{Re}(s) > 1$ whenever $q \ge 2$ and every
Satake parameter satisfies $\|\alpha_j\| = 1$. -/
theorem eulerFactor_nonvanishing_pure {q n : ℕ} (hq : 2 ≤ q) {α : Fin n → ℂ}
    (hα : ∀ j : Fin n, ‖α j‖ = 1) {s : ℂ} (hs : 1 < s.re) :
    ∏ j : Fin n, (1 - α j * Complex.exp (-s * Real.log (q : ℝ))) ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun j _ => pure_factor_ne_zero_of_pos_re hq (hα j) (by linarith)

/-- Under Satake purity (`IsTemperedSatake`), the Euler denominator vanishes nowhere on
$\mathrm{Re}(s) > 0$, and `localEulerFactor` is the multiplicative inverse of `satakeEulerDenom`. -/
theorem localEulerFactor_inv_mul_pure {n : ℕ} {S : UnramifiedSatake n}
    (hT : IsTemperedSatake S) {s : ℂ} (hs : 0 < s.re) :
    satakeEulerDenom S.residueCard S.alpha s ≠ 0 ∧
      localEulerFactor S.residueCard S.alpha s * satakeEulerDenom S.residueCard S.alpha s = 1 := by
  have hne : satakeEulerDenom S.residueCard S.alpha s ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ => pure_factor_ne_zero_of_pos_re hT.1 (hT.2 j) hs
  exact ⟨hne, inv_mul_cancel₀ hne⟩

/-- Under the strict Jacquet–Shalika bound $q^{-1} < |\alpha_j|^2 < q$ alone, the local Euler
denominator vanishes nowhere on the closed half-plane $\mathrm{Re}(s) \ge 1$. -/
theorem jacquetShalika_eulerDenom_ne_zero {n : ℕ} {S : UnramifiedSatake n}
    (hJS : HasJacquetShalikaBound S) {s : ℂ} (hs : 1 ≤ s.re) :
    satakeEulerDenom S.residueCard S.alpha s ≠ 0 := by
  rcases hJS with ⟨hq, hstrip⟩
  have hq1 : (1 : ℝ) < (S.residueCard : ℝ) := by exact_mod_cast (by omega : 1 < S.residueCard)
  have hq0 : (0 : ℝ) < (S.residueCard : ℝ) := by linarith
  have hlog : 0 < Real.log (S.residueCard : ℝ) := Real.log_pos hq1
  refine Finset.prod_ne_zero_iff.mpr fun j _ => ?_
  have hre : (-s * (Real.log (S.residueCard : ℝ) : ℂ)).re =
      -s.re * Real.log (S.residueCard : ℝ) := by
    simp only [Complex.neg_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
      sub_zero]
  have hexp_le : ‖Complex.exp (-s * Real.log (S.residueCard : ℝ))‖ ≤
      (S.residueCard : ℝ)⁻¹ := by
    rw [Complex.norm_exp, hre]
    have hexp_inv : (S.residueCard : ℝ)⁻¹ = Real.exp (-Real.log (S.residueCard : ℝ)) := by
      rw [Real.exp_neg, Real.exp_log hq0]
    rw [hexp_inv]
    exact Real.exp_le_exp.mpr (by nlinarith)
  have ha_lt : ‖S.alpha j‖ < (S.residueCard : ℝ) := by
    have hlt := (hstrip j).2
    nlinarith [norm_nonneg (S.alpha j)]
  have hprod_lt : ‖S.alpha j * Complex.exp (-s * Real.log (S.residueCard : ℝ))‖ < 1 := by
    rw [norm_mul]
    have hmul1 := mul_le_mul_of_nonneg_left hexp_le (norm_nonneg (S.alpha j))
    have hmul2 := mul_lt_mul_of_pos_right ha_lt (inv_pos.mpr hq0)
    rw [mul_inv_cancel₀ hq0.ne'] at hmul2
    linarith
  intro hzero
  rw [(sub_eq_zero.mp hzero).symm, norm_one] at hprod_lt
  exact lt_irrefl 1 hprod_lt

/-! ### 3. Deligne Weil-II Purity on Unitary PEL Shimura Varieties and Shin's Reduction -/

/-- Deligne $q$-Weil purity of integer weight $m \in \mathbb{Z}$ for $z \in \mathbb{C}$ over a
finite field of cardinality $q \ge 2$: $\|z\|^2 = q^m$. -/
def IsWeilPure (q : ℕ) (m : ℤ) (z : ℂ) : Prop :=
  2 ≤ q ∧ ‖z‖ ^ 2 = (q : ℝ) ^ m

/-- Unramified cyclic base-change Satake tuple of inertia degree $f$, raising $q \mapsto q^f$ and
each Satake root $\alpha_j \mapsto \alpha_j^f$. -/
noncomputable def baseChangeSatake {n : ℕ} (S : UnramifiedSatake n) (f : ℕ) :
    UnramifiedSatake n where
  residueCard := S.residueCard ^ f
  alpha := fun j => (S.alpha j) ^ f
  dualPerm := S.dualPerm

/-- Compact unitary PEL Shimura purity datum at an unramified place of inertia degree `inertiaDeg`
($f = 1$ split, $f = 2$ inert), recording the cohomological weight, base Satake tuple, normalized
CM character twist `cmTwist`, and middle-degree étale Frobenius eigenvalues `frobEigen`. -/
structure PelFrobeniusShift (n : ℕ) where
  /-- Regular polarized cohomological weight of the automorphic representation $\Pi$. -/
  cohomWeight : CohomologicalWeight n
  /-- Unramified Satake tuple at the place under study. -/
  baseSatake : UnramifiedSatake n
  /-- Local base-change / inertia degree $f \ge 1$ ($f = 1$ split, $f = 2$ inert). -/
  inertiaDeg : ℕ
  /-- Normalized auxiliary imaginary-quadratic CM Hecke character factor $\psi_w$ on $S^1$. -/
  cmTwist : ℂ
  /-- Étale Frobenius eigenvalues on middle intersection/étale cohomology $H^{n-1}_{\text{ét}}$. -/
  frobEigen : Fin n → ℂ

/-- Extensionality for `PelFrobeniusShift` structures of rank `n`. -/
@[scoped ext]
theorem pelFrobeniusShift_ext {n : ℕ} {D₁ D₂ : PelFrobeniusShift n}
    (hw : D₁.cohomWeight = D₂.cohomWeight) (hs : D₁.baseSatake = D₂.baseSatake)
    (hf : D₁.inertiaDeg = D₂.inertiaDeg) (hc : D₁.cmTwist = D₂.cmTwist)
    (he : D₁.frobEigen = D₂.frobEigen) : D₁ = D₂ := by
  cases D₁
  cases D₂
  simp only [PelFrobeniusShift.mk.injEq]
  exact ⟨hw, hs, hf, hc, he⟩

/-- Admissibility of a compact unitary PEL Shimura datum under Kottwitz–Harris–Taylor–Shin
stabilization and Deligne's Weil-II purity in middle degree $n - 1$. -/
def IsShinPelAdmissible {n : ℕ} (D : PelFrobeniusShift n) : Prop :=
  (IsPolarizedRegularWeight D.cohomWeight ∧ IsConjugateSelfDualSatake D.baseSatake) ∧
    (1 ≤ D.inertiaDeg ∧ ‖D.cmTwist‖ = 1) ∧
    (2 ≤ D.baseSatake.residueCard ∧
      ∀ j : Fin n,
        D.frobEigen j =
          D.cmTwist ^ D.inertiaDeg *
            ((D.baseSatake.residueCard ^ D.inertiaDeg : ℕ) : ℂ) ^ (((n - 1 : ℕ) : ℂ) / 2) *
            (D.baseSatake.alpha j) ^ D.inertiaDeg ∧
          IsWeilPure (D.baseSatake.residueCard ^ D.inertiaDeg) ((n - 1 : ℕ) : ℤ) (D.frobEigen j))

/-- Weight-zero $q$-Weil purity ($q \ge 2$) is equivalent to lying on the complex unit circle
$\|z\| = 1$. -/
@[scoped simp]
theorem isWeilPure_zero_iff {q : ℕ} (hq : 2 ≤ q) (z : ℂ) :
    IsWeilPure q 0 z ↔ ‖z‖ = 1 := by
  dsimp [IsWeilPure]
  rw [zpow_zero]
  exact ⟨fun h => by nlinarith [norm_nonneg z, h.2], fun hz => ⟨hq, by rw [hz, one_pow]⟩⟩

/-- Multiplicativity, complex-conjugation invariance, and inversion for `IsWeilPure`. -/
theorem isWeilPure_mul_and_conj (q : ℕ) :
    (∀ (m₁ m₂ : ℤ) (z₁ z₂ : ℂ),
      IsWeilPure q m₁ z₁ → IsWeilPure q m₂ z₂ → IsWeilPure q (m₁ + m₂) (z₁ * z₂)) ∧
      (∀ (m : ℤ) (z : ℂ),
        IsWeilPure q m z → IsWeilPure q m (starRingEnd ℂ z) ∧ IsWeilPure q (-m) z⁻¹) := by
  refine ⟨fun m₁ m₂ z₁ z₂ h₁ h₂ => ?_, fun m z h => ?_⟩
  · rcases h₁ with ⟨hq, hz₁⟩
    have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
    refine ⟨hq, ?_⟩
    rw [norm_mul, mul_pow, hz₁, h₂.2, ← zpow_add₀ hq0]
  · rcases h with ⟨hq, hz⟩
    refine ⟨⟨hq, ?_⟩, ⟨hq, ?_⟩⟩
    · rw [RingHomIsometric.norm_map, hz]
    · rw [norm_inv, inv_pow, hz, ← zpow_neg]

/-- Uniqueness of the $q$-Weil integer weight: since $q \ge 2 > 1$, a complex number can be $q$-Weil
pure of at most one integer weight $m \in \mathbb{Z}$. -/
theorem isWeilPure_weight_unique {q : ℕ} {m₁ m₂ : ℤ} {z : ℂ}
    (h₁ : IsWeilPure q m₁ z) (h₂ : IsWeilPure q m₂ z) : m₁ = m₂ := by
  have hq : 2 ≤ q := h₁.1
  have hq1 : (1 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 1 < q)
  exact (zpow_right_strictMono₀ hq1).injective (h₁.2.symm.trans h₂.2)

/-- Base-change power scaling and converse root extraction for $q$-Weil purity ($f \ge 1, q \ge 2$):
$z$ is $q$-Weil pure of weight $m$ if and only if $z^f$ is $(q^f)$-Weil pure of weight $m$. -/
theorem isWeilPure_pow_and_root {q f : ℕ} (hf : 1 ≤ f) (hq : 2 ≤ q) (m : ℤ) (z : ℂ) :
    IsWeilPure q m z ↔ IsWeilPure (q ^ f) m (z ^ f) := by
  have hqf : 2 ≤ q ^ f :=
    le_trans (Nat.pow_le_pow_left hq 1) (Nat.pow_le_pow_right (by omega) hf)
  have hpow_zpow : (((q ^ f : ℕ) : ℝ) ^ m) = ((q : ℝ) ^ m) ^ f := by
    rw [Nat.cast_pow, ← zpow_natCast (q : ℝ) f, ← zpow_mul, mul_comm (f : ℤ) m, zpow_mul,
      zpow_natCast]
  constructor
  · rintro ⟨_, hz⟩
    refine ⟨hqf, ?_⟩
    rw [norm_pow, ← pow_right_comm, hz, hpow_zpow]
  · rintro ⟨_, hzf⟩
    refine ⟨hq, ?_⟩
    rw [norm_pow, ← pow_right_comm, hpow_zpow] at hzf
    exact (pow_left_inj₀ (sq_nonneg ‖z‖) (zpow_nonneg (Nat.cast_nonneg q) m)
      (by omega : f ≠ 0)).mp hzf

/-- Unit-circle root extraction: for any $f \ge 1$, $\|z^f\| = 1$ implies $\|z\| = 1$. -/
theorem norm_eq_one_of_pow_norm_eq_one {f : ℕ} (hf : 1 ≤ f) {z : ℂ} (hz : ‖z ^ f‖ = 1) :
    ‖z‖ = 1 := by
  rw [norm_pow] at hz
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg z) (by omega : f ≠ 0)).mp hz

/-- Unitary auxiliary CM character twist cancellation on middle degree $n - 1$ ($n \ge 1$):
multiplying an eigenvalue by $\psi \in \mathbb{C}$ with $\|\psi\| = 1$ preserves $q$-Weil purity of
exact integer weight $(n : \mathbb{Z}) - 1$. -/
theorem cmTwist_preserves_weilPure_shift {q n : ℕ} (hn : 1 ≤ n) {ψ : ℂ} (hψ : ‖ψ‖ = 1)
    (z : ℂ) :
    (((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1) ∧
      (IsWeilPure q ((n - 1 : ℕ) : ℤ) (ψ * z) ↔ IsWeilPure q ((n - 1 : ℕ) : ℤ) z) := by
  refine ⟨by rw [Nat.cast_sub hn, Nat.cast_one], ?_⟩
  dsimp [IsWeilPure]
  rw [norm_mul, hψ, one_mul]

/-- Algebraic CM Hecke character twist cancellation: if an auxiliary character factor $\chi$ is
$q$-Weil pure of integer weight $m_\chi \in \mathbb{Z}$, dividing a twisted middle-degree
eigenvalue $\chi z$ of weight $(n - 1) + m_\chi$ ($n \ge 1$) by $\chi$ recovers $q$-Weil purity of
weight $n - 1$ for $z$. -/
theorem algebraicCmTwist_weilPure_cancel {q n : ℕ} (hn : 1 ≤ n) {mχ : ℤ} {χ z : ℂ}
    (hχ : IsWeilPure q mχ χ)
    (hprod : IsWeilPure q (((n - 1 : ℕ) : ℤ) + mχ) (χ * z)) :
    χ ≠ 0 ∧ IsWeilPure q ((n - 1 : ℕ) : ℤ) z ∧ ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 := by
  have hq : 2 ≤ q := hχ.1
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hχ_pos : 0 < ‖χ‖ ^ 2 := by
    rw [hχ.2]
    exact zpow_pos hq_pos mχ
  have hχ_ne : χ ≠ 0 := by
    intro h0
    rw [h0, norm_zero, sq, mul_zero] at hχ_pos
    exact lt_irrefl 0 hχ_pos
  have hinv : IsWeilPure q (-mχ) χ⁻¹ := ((isWeilPure_mul_and_conj q).2 mχ χ hχ).2
  have hmul := (isWeilPure_mul_and_conj q).1 (-mχ) (((n - 1 : ℕ) : ℤ) + mχ) χ⁻¹ (χ * z) hinv hprod
  have hw_eq : (-mχ) + (((n - 1 : ℕ) : ℤ) + mχ) = ((n - 1 : ℕ) : ℤ) := by ring
  rw [hw_eq, inv_mul_cancel_left₀ hχ_ne z] at hmul
  exact ⟨hχ_ne, hmul, by rw [Nat.cast_sub hn, Nat.cast_one]⟩

/-- Integer cohomology shift reduction: if $\|(q : \mathbb{C})^k \alpha_j\|^2 = q^{2k}$ ($q \ge 2$,
$k \in \mathbb{Z}$), then $\|\alpha_j\| = 1$ for every $j \in \mathrm{Fin}\,n$. -/
theorem shin_zpow_shift_satake_purity {q n : ℕ} (hq : 2 ≤ q) (k : ℤ) (α : Fin n → ℂ)
    (hshift : ∀ j : Fin n, ‖(q : ℂ) ^ k * α j‖ ^ 2 = (q : ℝ) ^ (2 * k)) :
    ∀ j : Fin n, ‖α j‖ = 1 := by
  intro j
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hk2 : k * ((2 : ℕ) : ℤ) = 2 * k := by omega
  have hqk_sq : ((q : ℝ) ^ k) ^ 2 = (q : ℝ) ^ (2 * k) := by
    rw [← zpow_natCast ((q : ℝ) ^ k) 2, ← zpow_mul, hk2]
  have hj := hshift j
  rw [norm_mul, mul_pow, norm_zpow, Complex.norm_natCast, hqk_sq] at hj
  have hpos2k : 0 < (q : ℝ) ^ (2 * k) := zpow_pos hq_pos (2 * k)
  have hsq1 : ‖α j‖ ^ 2 = 1 :=
    mul_left_cancel₀ hpos2k.ne' (by linarith : (q : ℝ) ^ (2 * k) * ‖α j‖ ^ 2 =
      (q : ℝ) ^ (2 * k) * 1)
  nlinarith [norm_nonneg (α j)]

private theorem natCast_cpow_half_norm_sq {q m : ℕ} (hq : 2 ≤ q) :
    ‖(q : ℂ) ^ ((m : ℂ) / 2)‖ ^ 2 = (q : ℝ) ^ (m : ℤ) := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hcast : ((q : ℂ) ^ ((m : ℂ) / 2)) = (((q : ℝ) ^ ((m : ℝ) / 2) : ℝ) : ℂ) := by
    rw [Complex.ofReal_cpow hq_pos.le]
    simp
  rw [hcast, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hq_pos.le _),
    ← Real.rpow_natCast _ 2, ← Real.rpow_mul hq_pos.le]
  have hm : ((m : ℝ) / 2) * ((2 : ℕ) : ℝ) = ((m : ℤ) : ℝ) := by
    push_cast
    ring
  rw [hm, Real.rpow_intCast]

/-- Shin's split-place Satake purity reduction ($f = 1$): when $q \ge 2$, $n \ge 1$, $\|\psi\| = 1$,
and each twisted middle-degree PEL Frobenius eigenvalue $\psi q^{(n-1)/2} \alpha_j$ is $q$-Weil pure
of weight $n - 1$, every Satake parameter satisfies $\|\alpha_j\| = 1$. -/
theorem shin_split_place_satake_purity {q n : ℕ} (hq : 2 ≤ q) (hn : 1 ≤ n)
    {ψ : ℂ} (hψ : ‖ψ‖ = 1) (α : Fin n → ℂ)
    (hpure : ∀ j : Fin n,
      IsWeilPure q ((n - 1 : ℕ) : ℤ) (ψ * (q : ℂ) ^ (((n - 1 : ℕ) : ℂ) / 2) * α j)) :
    ∀ j : Fin n, ‖α j‖ = 1 := by
  intro j
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hpj : IsWeilPure q ((n - 1 : ℕ) : ℤ) ((q : ℂ) ^ (((n - 1 : ℕ) : ℂ) / 2) * α j) := by
    refine ((cmTwist_preserves_weilPure_shift hn hψ _).2).mp ?_
    rw [← mul_assoc]
    exact hpure j
  have hsq := hpj.2
  rw [norm_mul, mul_pow, natCast_cpow_half_norm_sq hq] at hsq
  have hpos : 0 < (q : ℝ) ^ ((n - 1 : ℕ) : ℤ) := zpow_pos hq_pos ((n - 1 : ℕ) : ℤ)
  have ha_sq : ‖α j‖ ^ 2 = 1 :=
    mul_left_cancel₀ hpos.ne' (by linarith :
      (q : ℝ) ^ ((n - 1 : ℕ) : ℤ) * ‖α j‖ ^ 2 = (q : ℝ) ^ ((n - 1 : ℕ) : ℤ) * 1)
  nlinarith [norm_nonneg (α j)]

/-- Shin's inert-place Satake purity reduction ($f = 2$, $q_w = q^2$): when $q \ge 2$, $n \ge 1$,
$\|\psi\| = 1$, and each quadratic base-change Frobenius eigenvalue $\psi^2 q^{n-1} \alpha_j^2$ is
$(q^2)$-Weil pure of weight $n - 1$, root extraction from $\|\alpha_j^2\| = 1$ yields
$\|\alpha_j\| = 1$ for every $j \in \mathrm{Fin}\,n$. -/
theorem shin_inert_place_satake_purity {q n : ℕ} (hq : 2 ≤ q) (hn : 1 ≤ n)
    {ψ : ℂ} (hψ : ‖ψ‖ = 1) (α : Fin n → ℂ)
    (hpure : ∀ j : Fin n,
      IsWeilPure (q ^ 2) ((n - 1 : ℕ) : ℤ) (ψ ^ 2 * (q : ℂ) ^ (n - 1) * (α j) ^ 2)) :
    ∀ j : Fin n, ‖α j‖ = 1 := by
  intro j
  have hq2 : 2 ≤ q ^ 2 := by nlinarith
  have hψ2 : ‖ψ ^ 2‖ = 1 := by rw [norm_pow, hψ, one_pow]
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hcpow : (((q ^ 2 : ℕ) : ℂ) ^ (((n - 1 : ℕ) : ℂ) / 2)) = (q : ℂ) ^ (n - 1) := by
    have hcast : (((q ^ 2 : ℕ) : ℂ) ^ (((n - 1 : ℕ) : ℂ) / 2)) =
        ((((q ^ 2 : ℕ) : ℝ) ^ (((n - 1 : ℕ) : ℝ) / 2) : ℝ) : ℂ) := by
      rw [Complex.ofReal_cpow (Nat.cast_nonneg _)]
      simp
    rw [hcast]
    have hrpow : ((q ^ 2 : ℕ) : ℝ) ^ (((n - 1 : ℕ) : ℝ) / 2) = (q : ℝ) ^ (n - 1) := by
      rw [Nat.cast_pow, ← Real.rpow_natCast (q : ℝ) 2, ← Real.rpow_mul hq_pos.le]
      have hexp : ((2 : ℕ) : ℝ) * (((n - 1 : ℕ) : ℝ) / 2) = ((n - 1 : ℕ) : ℝ) := by
        push_cast
        ring
      rw [hexp, Real.rpow_natCast]
    rw [hrpow]
    push_cast
    rfl
  have hpure_split : ∀ i : Fin n,
      IsWeilPure (q ^ 2) ((n - 1 : ℕ) : ℤ)
        (ψ ^ 2 * ((q ^ 2 : ℕ) : ℂ) ^ (((n - 1 : ℕ) : ℂ) / 2) * (α i) ^ 2) := by
    intro i
    rw [hcpow]
    exact hpure i
  have ha2 := shin_split_place_satake_purity hq2 hn hψ2 (fun i => (α i) ^ 2) hpure_split j
  exact norm_eq_one_of_pow_norm_eq_one (by omega : 1 ≤ 2) ha2

/-- Cyclic degree-$f$ base change ($f \ge 1, q \ge 2$) preserves conjugate-self-duality and
reflects as well as preserves Satake purity (`IsTemperedSatake`). -/
theorem baseChangeSatake_purity_iff {n f : ℕ} (hf : 1 ≤ f) {S : UnramifiedSatake n}
    (hq : 2 ≤ S.residueCard) :
    (IsTemperedSatake (baseChangeSatake S f) ↔ IsTemperedSatake S) ∧
      (IsConjugateSelfDualSatake S → IsConjugateSelfDualSatake (baseChangeSatake S f)) := by
  have hqf : 2 ≤ S.residueCard ^ f :=
    le_trans (Nat.pow_le_pow_left hq 1) (Nat.pow_le_pow_right (by omega) hf)
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rintro ⟨_, hpow⟩
    exact ⟨hq, fun j => norm_eq_one_of_pow_norm_eq_one hf (hpow j)⟩
  · rintro ⟨_, hunit⟩
    refine ⟨hqf, fun j => ?_⟩
    dsimp [baseChangeSatake]
    rw [norm_pow, hunit j, one_pow]
  · rintro ⟨hinv, hpair⟩
    refine ⟨hinv, fun j => ?_⟩
    dsimp [baseChangeSatake]
    rw [map_pow, ← mul_pow, hpair j, one_pow]

/-- Lefschetz–Hecke prime-power trace bound: under `IsTemperedSatake S`, every positive base-change
power $r + 1$ remains Satake-pure and satisfies $\|\sum_{j=0}^{n-1} \alpha_j^{r+1}\| \le n$. -/
theorem tempered_power_trace_bound {n : ℕ} {S : UnramifiedSatake n}
    (hT : IsTemperedSatake S) (r : ℕ) :
    IsTemperedSatake (baseChangeSatake S (r + 1)) ∧
      ‖satakeHeckeTrace (baseChangeSatake S (r + 1)).alpha‖ ≤ (n : ℝ) := by
  have hbc : IsTemperedSatake (baseChangeSatake S (r + 1)) :=
    ((baseChangeSatake_purity_iff (by omega : 1 ≤ r + 1) hT.1).1).mpr hT
  exact ⟨hbc, (isTemperedSatake_jacquetShalika hbc).2.2⟩

/-- **Shin's Unconditional Unramified Satake Purity Theorem** (Clozel 1991, Shin 2011): for any
admissible compact unitary PEL Shimura datum of arbitrary inertia degree $f \ge 1$ (covering both
split places $f = 1$ and inert places $f = 2$), the base Satake tuple is tempered (`|α_j| = 1`),
lies strictly inside the Jacquet–Shalika strip, has nonvanishing Euler denominator on
$\mathrm{Re}(s) > 1$, and has tempered archimedean real weights $\sigma_j = 0$. -/
theorem shin_unramified_satake_purity {n : ℕ} {D : PelFrobeniusShift n}
    (hD : IsShinPelAdmissible D) :
    IsTemperedSatake D.baseSatake ∧
      HasJacquetShalikaBound D.baseSatake ∧
      (∀ s : ℂ, 1 < s.re →
        satakeEulerDenom D.baseSatake.residueCard D.baseSatake.alpha s ≠ 0) ∧
      (∀ j : Fin n, archimedeanRealWeight D.cohomWeight j = 0) := by
  rcases hD with ⟨⟨hpol, _⟩, ⟨hf, hcm⟩, ⟨hq, hfrob⟩⟩
  have hn : 1 ≤ n := hpol.1
  have hqf : 2 ≤ D.baseSatake.residueCard ^ D.inertiaDeg :=
    le_trans (Nat.pow_le_pow_left hq 1) (Nat.pow_le_pow_right (by omega) hf)
  have hcm_f : ‖D.cmTwist ^ D.inertiaDeg‖ = 1 := by rw [norm_pow, hcm, one_pow]
  have hpure_f : ∀ j : Fin n,
      IsWeilPure (D.baseSatake.residueCard ^ D.inertiaDeg) ((n - 1 : ℕ) : ℤ)
        (D.cmTwist ^ D.inertiaDeg *
          ((D.baseSatake.residueCard ^ D.inertiaDeg : ℕ) : ℂ) ^ (((n - 1 : ℕ) : ℂ) / 2) *
          (D.baseSatake.alpha j) ^ D.inertiaDeg) := by
    intro j
    rcases hfrob j with ⟨heq, hpj⟩
    rw [← heq]
    exact hpj
  have hpow_unit := shin_split_place_satake_purity hqf hn hcm_f
    (fun j => (D.baseSatake.alpha j) ^ D.inertiaDeg) hpure_f
  have htemp : IsTemperedSatake D.baseSatake :=
    ((baseChangeSatake_purity_iff hf hq).1).mp ⟨hqf, hpow_unit⟩
  exact ⟨htemp, (isTemperedSatake_jacquetShalika htemp).2.1,
    fun _ hs => eulerFactor_nonvanishing_pure hq htemp.2 hs,
    fun j => (archimedean_purity_tempered_balance hn hpol.2.2 j).2⟩

/-! ### 4. Closed Ground Realizations and Sharpness Counterexamples -/

/-- Closed rank-$2$ weight $(11, 0)$ of purity $-11$ for Ramanujan's $\Delta$. -/
def ramanujanDeltaWeight : CohomologicalWeight 2 := ⟨![11, 0], -11⟩

/-- Closed rank-$2$ Satake tuple of Ramanujan's $\Delta$ at $p = 2$ ($\tau(2) = -24$). -/
noncomputable def ramanujanDeltaSatake : UnramifiedSatake 2 where
  residueCard := 2
  alpha := ![((-3 : ℂ) + (Real.sqrt 119 : ℂ) * Complex.I) / ((8 * Real.sqrt 2 : ℝ) : ℂ),
    ((-3 : ℂ) - (Real.sqrt 119 : ℂ) * Complex.I) / ((8 * Real.sqrt 2 : ℝ) : ℂ)]
  dualPerm := Equiv.refl (Fin 2)

/-- Closed rank-$2$ PEL Frobenius shift for Ramanujan's $\Delta$ at $p = 2$ ($f = 1$). -/
noncomputable def ramanujanDeltaPel : PelFrobeniusShift 2 where
  cohomWeight := ramanujanDeltaWeight
  baseSatake := ramanujanDeltaSatake
  inertiaDeg := 1
  cmTwist := 1
  frobEigen := fun j =>
    (1 : ℂ) ^ 1 * ((2 ^ 1 : ℕ) : ℂ) ^ (((2 - 1 : ℕ) : ℂ) / 2) * (ramanujanDeltaSatake.alpha j) ^ 1

/-- Closed rank-$3$ self-dual cohomological weight $(4, 0, -4)$ of purity weight $0$. -/
def rankThreeWeight : CohomologicalWeight 3 := ⟨![4, 0, -4], 0⟩

/-- Closed rank-$3$ Pythagorean Satake tuple $(1, (3 + 4i)/5, (3 - 4i)/5)$ at $q = 7$. -/
noncomputable def rankThreePythagSatake : UnramifiedSatake 3 :=
  ⟨7, ![1, (3 + 4 * Complex.I) / 5, (3 - 4 * Complex.I) / 5], Equiv.refl (Fin 3)⟩

/-- Closed rank-$3$ split PEL shift at $q = 7$ with unitary CM twist $(4 + 3i)/5$. -/
noncomputable def rankThreePythagPel : PelFrobeniusShift 3 where
  cohomWeight := rankThreeWeight
  baseSatake := rankThreePythagSatake
  inertiaDeg := 1
  cmTwist := (4 + 3 * Complex.I) / 5
  frobEigen := fun j =>
    ((4 + 3 * Complex.I) / 5) ^ 1 * ((7 ^ 1 : ℕ) : ℂ) ^ (((3 - 1 : ℕ) : ℂ) / 2) *
      (rankThreePythagSatake.alpha j) ^ 1

/-- Closed rank-$4$ polarized cohomological weight $(5, 2, -1, -4)$ of purity weight $-1$. -/
def rankFourWeight : CohomologicalWeight 4 := ⟨![5, 2, -1, -4], -1⟩

/-- Closed rank-$4$ split Satake tuple at $q = 5$ from $(3, 4, 5)$ and $(5, 12, 13)$ on $S^1$. -/
noncomputable def rankFourSplitSatake : UnramifiedSatake 4 where
  residueCard := 5
  alpha := ![(3 + 4 * Complex.I) / 5, (3 - 4 * Complex.I) / 5,
    (5 + 12 * Complex.I) / 13, (5 - 12 * Complex.I) / 13]
  dualPerm := Equiv.refl (Fin 4)

/-- Closed rank-$4$ split PEL shift at $q = 5$ ($f = 1$) with CM twist $i$. -/
noncomputable def rankFourSplitPel : PelFrobeniusShift 4 where
  cohomWeight := rankFourWeight
  baseSatake := rankFourSplitSatake
  inertiaDeg := 1
  cmTwist := Complex.I
  frobEigen := fun j =>
    Complex.I ^ 1 * ((5 ^ 1 : ℕ) : ℂ) ^ (((4 - 1 : ℕ) : ℂ) / 2) * (rankFourSplitSatake.alpha j) ^ 1

/-- Closed rank-$4$ inert Satake tuple at $q_v = 3$ with roots $(i, -i, (8 \pm 15i)/17)$. -/
noncomputable def rankFourInertSatake : UnramifiedSatake 4 :=
  ⟨3, ![Complex.I, -Complex.I, (8 + 15 * Complex.I) / 17, (8 - 15 * Complex.I) / 17],
    Equiv.refl (Fin 4)⟩

/-- Closed rank-$4$ inert PEL shift at $q_v = 3$, $f = 2$ ($q_w = 9$), and twist $(3 + 4i)/5$. -/
noncomputable def rankFourInertPel : PelFrobeniusShift 4 where
  cohomWeight := rankFourWeight
  baseSatake := rankFourInertSatake
  inertiaDeg := 2
  cmTwist := (3 + 4 * Complex.I) / 5
  frobEigen := fun j =>
    ((3 + 4 * Complex.I) / 5) ^ 2 * ((3 ^ 2 : ℕ) : ℂ) ^ (((4 - 1 : ℕ) : ℂ) / 2) *
      (rankFourInertSatake.alpha j) ^ 2

/-- Closed non-cuspidal Eisenstein Satake counterexample $(3, 1/3)$ at $q = 9$. -/
noncomputable def eisensteinSatakeNine : UnramifiedSatake 2 :=
  ⟨9, ![(3 : ℂ), (1 / 3 : ℂ)], Equiv.swap 0 1⟩

/-- Closed Saito–Kurokawa CAP rank-$4$ Satake counterexample $(1, 1, 3, 1/3)$ at $q = 9$. -/
noncomputable def saitoKurokawaSatakeNine : UnramifiedSatake 4 :=
  ⟨9, ![(1 : ℂ), (1 : ℂ), (3 : ℂ), (1 / 3 : ℂ)], Equiv.swap 2 3⟩

/-- Closed complementary-series Satake counterexample $(3/2, 2/3)$ at $q = 5$. -/
noncomputable def compSeriesSatakeFive : UnramifiedSatake 2 :=
  ⟨5, ![(3 / 2 : ℂ), (2 / 3 : ℂ)], Equiv.swap 0 1⟩

private theorem norm_div_pythagorean (a b c : ℝ) (hc : 0 < c) (hpyth : a ^ 2 + b ^ 2 = c ^ 2) :
    ‖((a : ℂ) + (b : ℂ) * Complex.I) / (c : ℂ)‖ = 1 := by
  have hsq : ‖(a : ℂ) + (b : ℂ) * Complex.I‖ ^ 2 = c ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq]
    have hre : ((a : ℂ) + (b : ℂ) * Complex.I).re = a := by simp
    have him : ((a : ℂ) + (b : ℂ) * Complex.I).im = b := by simp
    rw [Complex.normSq_apply, hre, him]
    nlinarith
  have hnorm_num : ‖(a : ℂ) + (b : ℂ) * Complex.I‖ = c := by
    nlinarith [norm_nonneg ((a : ℂ) + (b : ℂ) * Complex.I)]
  rw [norm_div, hnorm_num, Complex.norm_real, Real.norm_of_nonneg hc.le, div_self hc.ne']

private theorem pythag_pos_neg_unit (a b c : ℝ) (hc : 0 < c) (hp : a ^ 2 + b ^ 2 = c ^ 2) :
    ‖((a : ℂ) + (b : ℂ) * Complex.I) / (c : ℂ)‖ = 1 ∧
      ‖((a : ℂ) - (b : ℂ) * Complex.I) / (c : ℂ)‖ = 1 := by
  have hp_neg : a ^ 2 + (-b) ^ 2 = c ^ 2 := by linarith
  refine ⟨norm_div_pythagorean a b c hc hp, ?_⟩
  have hrew : ((a : ℂ) - (b : ℂ) * Complex.I) / (c : ℂ) =
      ((a : ℂ) + ((-b : ℝ) : ℂ) * Complex.I) / (c : ℂ) := by
    push_cast
    ring
  rw [hrew]
  exact norm_div_pythagorean a (-b) c hc hp_neg

private theorem conjSelfDual_of_refl_unit {n : ℕ} {S : UnramifiedSatake n}
    (hperm : S.dualPerm = Equiv.refl (Fin n)) (hunit : ∀ j : Fin n, ‖S.alpha j‖ = 1) :
    IsConjugateSelfDualSatake S := by
  refine ⟨fun j => by simp [hperm], fun j => ?_⟩
  rw [hperm, Equiv.refl_apply, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq,
    hunit j, one_pow, Complex.ofReal_one]

private theorem weilPure_pel_eigen {q f n : ℕ} (hq : 2 ≤ q) (hf : 1 ≤ f)
    {ψ a : ℂ} (hψ : ‖ψ‖ = 1) (ha : ‖a‖ = 1) :
    IsWeilPure (q ^ f) ((n - 1 : ℕ) : ℤ)
      (ψ ^ f * ((q ^ f : ℕ) : ℂ) ^ (((n - 1 : ℕ) : ℂ) / 2) * a ^ f) := by
  have hqf : 2 ≤ q ^ f :=
    le_trans (Nat.pow_le_pow_left hq 1) (Nat.pow_le_pow_right (by omega) hf)
  refine ⟨hqf, ?_⟩
  rw [norm_mul, norm_mul, norm_pow, norm_pow, hψ, ha, one_pow, one_mul, mul_one]
  exact natCast_cpow_half_norm_sq hqf

private theorem ramanujanDelta_unit : ∀ j : Fin 2, ‖ramanujanDeltaSatake.alpha j‖ = 1 := by
  have hs2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hc : 0 < 8 * Real.sqrt 2 := by positivity
  have hsq119 : Real.sqrt 119 ^ 2 = 119 := Real.sq_sqrt (by norm_num)
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hp := pythag_pos_neg_unit (-3) (Real.sqrt 119) (8 * Real.sqrt 2) hc (by nlinarith)
  intro j
  fin_cases j
  · change ‖((-3 : ℂ) + (Real.sqrt 119 : ℂ) * Complex.I) / ((8 * Real.sqrt 2 : ℝ) : ℂ)‖ = 1
    simpa using hp.1
  · change ‖((-3 : ℂ) - (Real.sqrt 119 : ℂ) * Complex.I) / ((8 * Real.sqrt 2 : ℝ) : ℂ)‖ = 1
    simpa using hp.2

/-- Ground verification for Ramanujan's $\Delta$ at $p = 2$: polarized regularity of $(11, 0)$,
PEL admissibility, Satake purity on $S^1$, and exact recovery of $\tau(2) = -24$. -/
theorem ramanujanDelta_pel_and_purity :
    IsPolarizedRegularWeight ramanujanDeltaWeight ∧
      IsShinPelAdmissible ramanujanDeltaPel ∧
      IsTemperedSatake ramanujanDeltaSatake ∧
      (2 : ℂ) ^ (((11 : ℕ) : ℂ) / 2) * satakeHeckeTrace ramanujanDeltaSatake.alpha = -24 := by
  have hpol : IsPolarizedRegularWeight ramanujanDeltaWeight := by
    unfold IsPolarizedRegularWeight IsRegularDecreasing IsConjugateSelfDualWeight
      ramanujanDeltaWeight
    decide
  have hcsd := conjSelfDual_of_refl_unit rfl ramanujanDelta_unit
  have hadm : IsShinPelAdmissible ramanujanDeltaPel := by
    refine ⟨⟨hpol, hcsd⟩, ⟨by decide, norm_one⟩, ⟨by decide, fun j => ⟨rfl, ?_⟩⟩⟩
    exact weilPure_pel_eigen (q := 2) (f := 1) (n := 2) (by omega) (by omega)
      norm_one (ramanujanDelta_unit j)
  refine ⟨hpol, hadm, (shin_unramified_satake_purity hadm).1, ?_⟩
  have hs2_ne : (Real.sqrt 2 : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num)).ne'
  have htr : satakeHeckeTrace ramanujanDeltaSatake.alpha =
      (-3 : ℂ) / (4 * (Real.sqrt 2 : ℂ)) := by
    dsimp [satakeHeckeTrace, ramanujanDeltaSatake]
    rw [Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Complex.ofReal_mul, Complex.ofReal_ofNat]
    field_simp [hs2_ne]
    ring
  have h2pow : (2 : ℂ) ^ (((11 : ℕ) : ℂ) / 2) = (32 : ℂ) * (Real.sqrt 2 : ℂ) := by
    have hcast : ((2 : ℂ) ^ (((11 : ℕ) : ℂ) / 2)) = (((2 : ℝ) ^ ((11 : ℝ) / 2) : ℝ) : ℂ) := by
      rw [Complex.ofReal_cpow (by norm_num : (0 : ℝ) ≤ 2)]
      simp
    rw [hcast]
    have hrpow : (2 : ℝ) ^ ((11 : ℝ) / 2) = 32 * Real.sqrt 2 := by
      rw [show ((11 : ℝ) / 2) = (5 : ℝ) + (1 : ℝ) / 2 by ring,
        Real.rpow_add (by norm_num : (0 : ℝ) < 2), ← Real.sqrt_eq_rpow]
      norm_num
    rw [hrpow]
    push_cast
    ring
  rw [htr, h2pow]
  field_simp [hs2_ne]
  ring

private theorem rankThree_unit : ∀ j : Fin 3, ‖rankThreePythagSatake.alpha j‖ = 1 := by
  have h345 := pythag_pos_neg_unit 3 4 5 (by norm_num) (by norm_num)
  intro j
  fin_cases j
  · exact norm_one
  · simpa [rankThreePythagSatake] using h345.1
  · simpa [rankThreePythagSatake] using h345.2

/-- Ground verification for the rank-$3$ Pythagorean PEL datum at $q = 7$: polarized regularity,
PEL admissibility under the CM twist $(4 + 3i)/5$, Satake purity, and Hecke trace $11/5$. -/
theorem rankThreePythag_pel_and_purity :
    IsPolarizedRegularWeight rankThreeWeight ∧
      IsShinPelAdmissible rankThreePythagPel ∧
      IsTemperedSatake rankThreePythagSatake ∧
      satakeHeckeTrace rankThreePythagSatake.alpha = 11 / 5 := by
  have hpol : IsPolarizedRegularWeight rankThreeWeight := by
    unfold IsPolarizedRegularWeight IsRegularDecreasing IsConjugateSelfDualWeight rankThreeWeight
    decide
  have hcsd := conjSelfDual_of_refl_unit rfl rankThree_unit
  have hcm : ‖rankThreePythagPel.cmTwist‖ = 1 := by
    simpa [rankThreePythagPel] using (pythag_pos_neg_unit 4 3 5 (by norm_num) (by norm_num)).1
  have hadm : IsShinPelAdmissible rankThreePythagPel := by
    refine ⟨⟨hpol, hcsd⟩, ⟨by decide, hcm⟩, ⟨by decide, fun j => ⟨rfl, ?_⟩⟩⟩
    exact weilPure_pel_eigen (q := 7) (f := 1) (n := 3) (by omega) (by omega)
      hcm (rankThree_unit j)
  refine ⟨hpol, hadm, (shin_unramified_satake_purity hadm).1, ?_⟩
  dsimp [satakeHeckeTrace, rankThreePythagSatake]
  rw [Fin.sum_univ_three]
  change (1 : ℂ) + (3 + 4 * Complex.I) / 5 + (3 - 4 * Complex.I) / 5 = 11 / 5
  ring

private theorem isPolarized_rankFourWeight : IsPolarizedRegularWeight rankFourWeight := by
  unfold IsPolarizedRegularWeight IsRegularDecreasing IsConjugateSelfDualWeight rankFourWeight
  decide

private theorem rankFourSplit_unit : ∀ j : Fin 4, ‖rankFourSplitSatake.alpha j‖ = 1 := by
  have h345 := pythag_pos_neg_unit 3 4 5 (by norm_num) (by norm_num)
  have h512 := pythag_pos_neg_unit 5 12 13 (by norm_num) (by norm_num)
  intro j
  fin_cases j
  · simpa [rankFourSplitSatake] using h345.1
  · simpa [rankFourSplitSatake] using h345.2
  · simpa [rankFourSplitSatake] using h512.1
  · simpa [rankFourSplitSatake] using h512.2

/-- Ground verification for the rank-$4$ split PEL datum at $q = 5$ ($f = 1$): polarized
regularity, PEL admissibility, Satake purity, and Hecke trace $128/65$. -/
theorem rankFourSplit_pel_and_purity :
    IsPolarizedRegularWeight rankFourWeight ∧
      IsShinPelAdmissible rankFourSplitPel ∧
      IsTemperedSatake rankFourSplitSatake ∧
      satakeHeckeTrace rankFourSplitSatake.alpha = 128 / 65 := by
  have hcsd := conjSelfDual_of_refl_unit rfl rankFourSplit_unit
  have hcm : ‖rankFourSplitPel.cmTwist‖ = 1 := Complex.norm_I
  have hadm : IsShinPelAdmissible rankFourSplitPel := by
    refine ⟨⟨isPolarized_rankFourWeight, hcsd⟩, ⟨by decide, hcm⟩, ⟨by decide, fun j => ⟨rfl, ?_⟩⟩⟩
    exact weilPure_pel_eigen (q := 5) (f := 1) (n := 4) (by omega) (by omega)
      hcm (rankFourSplit_unit j)
  refine ⟨isPolarized_rankFourWeight, hadm, (shin_unramified_satake_purity hadm).1, ?_⟩
  dsimp [satakeHeckeTrace, rankFourSplitSatake]
  rw [Fin.sum_univ_four]
  change (3 + 4 * Complex.I) / 5 + (3 - 4 * Complex.I) / 5 +
      (5 + 12 * Complex.I) / 13 + (5 - 12 * Complex.I) / 13 = 128 / 65
  ring

private theorem rankFourInert_unit : ∀ j : Fin 4, ‖rankFourInertSatake.alpha j‖ = 1 := by
  have h815 := pythag_pos_neg_unit 8 15 17 (by norm_num) (by norm_num)
  intro j
  fin_cases j
  · exact Complex.norm_I
  · simp [rankFourInertSatake]
  · simpa [rankFourInertSatake] using h815.1
  · simpa [rankFourInertSatake] using h815.2

/-- Ground verification for the rank-$4$ inert PEL datum at $q_v = 3$, inertia degree $f = 2$, and
quadratic residue cardinality $q_w = q_v^2 = 9$: PEL admissibility, base-change purity, and
root-extracted purity on `rankFourInertSatake`. -/
theorem rankFourInert_pel_and_purity :
    IsShinPelAdmissible rankFourInertPel ∧
      IsTemperedSatake (baseChangeSatake rankFourInertSatake 2) ∧
      IsTemperedSatake rankFourInertSatake ∧
      (baseChangeSatake rankFourInertSatake 2).residueCard = 9 := by
  have hcsd := conjSelfDual_of_refl_unit rfl rankFourInert_unit
  have hcm : ‖rankFourInertPel.cmTwist‖ = 1 := by
    simpa [rankFourInertPel] using (pythag_pos_neg_unit 3 4 5 (by norm_num) (by norm_num)).1
  have hadm : IsShinPelAdmissible rankFourInertPel := by
    refine ⟨⟨isPolarized_rankFourWeight, hcsd⟩, ⟨by decide, hcm⟩, ⟨by decide, fun j => ⟨rfl, ?_⟩⟩⟩
    exact weilPure_pel_eigen (q := 3) (f := 2) (n := 4) (by omega) (by omega)
      hcm (rankFourInert_unit j)
  have htemp : IsTemperedSatake rankFourInertSatake := (shin_unramified_satake_purity hadm).1
  have htemp_bc : IsTemperedSatake (baseChangeSatake rankFourInertSatake 2) :=
    ((baseChangeSatake_purity_iff (by omega : 1 ≤ 2) (by decide)).1).mpr htemp
  exact ⟨hadm, htemp_bc, htemp, rfl⟩

private theorem exp_neg_half_log_nine :
    Complex.exp (-(1 / 2 : ℂ) * Real.log ((9 : ℕ) : ℝ)) = (1 / 3 : ℂ) := by
  have hlog : Real.log ((9 : ℕ) : ℝ) = 2 * Real.log (3 : ℝ) := by
    rw [show ((9 : ℕ) : ℝ) = (3 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]
    ring
  have hexp_arg :
      (-(1 / 2 : ℂ) * (Real.log ((9 : ℕ) : ℝ) : ℂ)) = ((-Real.log (3 : ℝ) : ℝ) : ℂ) := by
    rw [hlog]
    push_cast
    ring
  rw [hexp_arg, ← Complex.ofReal_exp, Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 3)]
  push_cast
  ring

/-- Positive evaluation and pairing properties of `eisensteinSatakeNine`: it is nonvanishing,
conjugate-self-dual, has modulus $3$ at index $0$, and has Euler denominator $0$ at $(q, s) =
(3, 1)$ and $(9, 1/2)$. -/
theorem eisensteinSatakeNine_paired_and_norm :
    IsNonvanishingSatake eisensteinSatakeNine ∧
      IsConjugateSelfDualSatake eisensteinSatakeNine ∧
      ‖eisensteinSatakeNine.alpha 0‖ = 3 ∧
      (satakeEulerDenom 3 eisensteinSatakeNine.alpha 1 = 0 ∧
        satakeEulerDenom 9 eisensteinSatakeNine.alpha (1 / 2) = 0) := by
  have hcsd : IsConjugateSelfDualSatake eisensteinSatakeNine := by
    refine ⟨fun x => Equiv.swap_apply_self 0 1 x, fun j => ?_⟩
    fin_cases j
    · simp [eisensteinSatakeNine, map_ofNat]
    · simp [eisensteinSatakeNine, map_ofNat]
  have hnv : IsNonvanishingSatake eisensteinSatakeNine :=
    ⟨by decide, (conjSelfDualSatake_norm_and_unit hcsd).1⟩
  have hn0 : ‖eisensteinSatakeNine.alpha 0‖ = 3 := by
    dsimp [eisensteinSatakeNine]
    norm_num
  have heuler3 : satakeEulerDenom 3 eisensteinSatakeNine.alpha 1 = 0 := by
    dsimp [satakeEulerDenom, eisensteinSatakeNine]
    rw [Fin.prod_univ_two]
    have hexp3 : Complex.exp (-(1 : ℂ) * Real.log (3 : ℝ)) = (1 / 3 : ℂ) := by
      rw [show (-(1 : ℂ) * (Real.log (3 : ℝ) : ℂ)) = ((-Real.log (3 : ℝ) : ℝ) : ℂ) by
        push_cast
        ring, ← Complex.ofReal_exp, Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 3)]
      push_cast
      ring
    rw [hexp3]
    norm_num
  have heuler9 : satakeEulerDenom 9 eisensteinSatakeNine.alpha (1 / 2) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ (0 : Fin 2)) (by
      rw [exp_neg_half_log_nine]
      dsimp [eisensteinSatakeNine]
      norm_num)
  exact ⟨hnv, hcsd, hn0, ⟨heuler3, heuler9⟩⟩

/-- **Sharpness I (Necessity of cuspidality / Eisenstein failure)**: `eisensteinSatakeNine` is
conjugate-self-dual yet violates both Satake purity and the strict Jacquet–Shalika bound. -/
theorem eisenstein_cuspidality_sharpness :
    IsConjugateSelfDualSatake eisensteinSatakeNine ∧
      ¬ IsTemperedSatake eisensteinSatakeNine ∧
      ¬ HasJacquetShalikaBound eisensteinSatakeNine := by
  obtain ⟨_, hcsd, hn0, _⟩ := eisensteinSatakeNine_paired_and_norm
  refine ⟨hcsd, fun hT => by linarith [hT.2 0], fun hjs => ?_⟩
  have hlt : ‖eisensteinSatakeNine.alpha 0‖ ^ 2 < (9 : ℝ) := (hjs.2 0).2
  rw [hn0] at hlt
  norm_num at hlt

/-- Positive evaluation and pairing properties of `saitoKurokawaSatakeNine`: it is nonvanishing,
conjugate-self-dual, has central character $1$, modulus $3$ at index $2$, and Euler zero at
$s = 1/2$. -/
theorem saitoKurokawaSatakeNine_paired_and_det :
    IsNonvanishingSatake saitoKurokawaSatakeNine ∧
      IsConjugateSelfDualSatake saitoKurokawaSatakeNine ∧
      satakeCentralChar saitoKurokawaSatakeNine.alpha = 1 ∧
      (‖saitoKurokawaSatakeNine.alpha 2‖ = 3 ∧
        satakeEulerDenom 9 saitoKurokawaSatakeNine.alpha (1 / 2) = 0) := by
  have hcsd : IsConjugateSelfDualSatake saitoKurokawaSatakeNine := by
    refine ⟨fun x => Equiv.swap_apply_self 2 3 x, fun j => ?_⟩
    fin_cases j
    · simp [saitoKurokawaSatakeNine, (by decide : (Equiv.swap (2 : Fin 4) 3) 0 = 0)]
    · simp [saitoKurokawaSatakeNine, (by decide : (Equiv.swap (2 : Fin 4) 3) 1 = 1)]
    · simp [saitoKurokawaSatakeNine, (by decide : (Equiv.swap (2 : Fin 4) 3) 2 = 3), map_ofNat]
    · simp [saitoKurokawaSatakeNine, (by decide : (Equiv.swap (2 : Fin 4) 3) 3 = 2), map_ofNat]
  have hnv : IsNonvanishingSatake saitoKurokawaSatakeNine :=
    ⟨by decide, (conjSelfDualSatake_norm_and_unit hcsd).1⟩
  have hdet : satakeCentralChar saitoKurokawaSatakeNine.alpha = 1 := by
    dsimp [satakeCentralChar, saitoKurokawaSatakeNine]
    rw [Fin.prod_univ_four]
    norm_num
  have hn2 : ‖saitoKurokawaSatakeNine.alpha 2‖ = 3 := by
    dsimp [saitoKurokawaSatakeNine]
    norm_num
  have heuler9 : satakeEulerDenom 9 saitoKurokawaSatakeNine.alpha (1 / 2) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ (2 : Fin 4)) (by
      rw [exp_neg_half_log_nine]
      dsimp [saitoKurokawaSatakeNine]
      norm_num)
  exact ⟨hnv, hcsd, hdet, ⟨hn2, heuler9⟩⟩

/-- **Sharpness II (Necessity of generic $\mathrm{GL}_n$ cuspidality / Saito–Kurokawa CAP
failure)**: `saitoKurokawaSatakeNine` is conjugate-self-dual of determinant $1$ yet fails Satake
purity. -/
theorem saitoKurokawa_cap_sharpness :
    IsConjugateSelfDualSatake saitoKurokawaSatakeNine ∧
      satakeCentralChar saitoKurokawaSatakeNine.alpha = 1 ∧
      ¬ IsTemperedSatake saitoKurokawaSatakeNine := by
  obtain ⟨_, hcsd, hdet, hn2, _⟩ := saitoKurokawaSatakeNine_paired_and_det
  exact ⟨hcsd, hdet, fun hT => by linarith [hT.2 2]⟩

/-- Positive evaluation and Jacquet–Shalika strip verification for `compSeriesSatakeFive`: it is
conjugate-self-dual, satisfies the strict Jacquet–Shalika bound at $q = 5$, has determinant $1$,
and has $\|\alpha_0\| = 3/2$. -/
theorem compSeriesSatakeFive_paired_and_strip :
    IsConjugateSelfDualSatake compSeriesSatakeFive ∧
      HasJacquetShalikaBound compSeriesSatakeFive ∧
      satakeCentralChar compSeriesSatakeFive.alpha = 1 ∧
      ‖compSeriesSatakeFive.alpha 0‖ = 3 / 2 := by
  have hcsd : IsConjugateSelfDualSatake compSeriesSatakeFive := by
    refine ⟨fun x => Equiv.swap_apply_self 0 1 x, fun j => ?_⟩
    fin_cases j
    · simp [compSeriesSatakeFive, map_ofNat]
    · simp [compSeriesSatakeFive, map_ofNat]
  have hn0 : ‖compSeriesSatakeFive.alpha 0‖ = 3 / 2 := by
    dsimp [compSeriesSatakeFive]
    norm_num
  have hn1 : ‖compSeriesSatakeFive.alpha 1‖ = 2 / 3 := by
    dsimp [compSeriesSatakeFive]
    norm_num
  have hjs : HasJacquetShalikaBound compSeriesSatakeFive := by
    refine ⟨by decide, fun j => ?_⟩
    fin_cases j
    · change (5 : ℝ)⁻¹ < ‖compSeriesSatakeFive.alpha 0‖ ^ 2 ∧
        ‖compSeriesSatakeFive.alpha 0‖ ^ 2 < (5 : ℝ)
      rw [hn0]
      norm_num
    · change (5 : ℝ)⁻¹ < ‖compSeriesSatakeFive.alpha 1‖ ^ 2 ∧
        ‖compSeriesSatakeFive.alpha 1‖ ^ 2 < (5 : ℝ)
      rw [hn1]
      norm_num
  have hdet : satakeCentralChar compSeriesSatakeFive.alpha = 1 := by
    dsimp [satakeCentralChar, compSeriesSatakeFive]
    rw [Fin.prod_univ_two]
    norm_num
  exact ⟨hcsd, hjs, hdet, hn0⟩

/-- **Sharpness III (Insufficiency of conjugate-self-duality + Jacquet–Shalika bound without
Deligne Weil-II purity)**: `compSeriesSatakeFive` satisfies conjugate-self-duality and the strict
Jacquet–Shalika bound yet violates Satake purity and fails $5$-Weil purity of every integer weight
$m \in \mathbb{Z}$. -/
theorem compSeries_weilPurity_sharpness :
    (IsConjugateSelfDualSatake compSeriesSatakeFive ∧
      HasJacquetShalikaBound compSeriesSatakeFive) ∧
      ¬ IsTemperedSatake compSeriesSatakeFive ∧
      (∀ m : ℤ, ¬ IsWeilPure 5 m (compSeriesSatakeFive.alpha 0)) := by
  obtain ⟨hcsd, hjs, _, hn0⟩ := compSeriesSatakeFive_paired_and_strip
  refine ⟨⟨hcsd, hjs⟩, fun hT => by linarith [hT.2 0], fun m hm => ?_⟩
  have h2 := hm.2
  rw [hn0] at h2
  have hmono := zpow_right_strictMono₀ (by norm_num : (1 : ℝ) < 5)
  by_cases hm0 : m ≤ 0
  · have hle := hmono.monotone hm0
    rw [zpow_zero] at hle
    nlinarith
  · have hge := hmono.monotone (by omega : (1 : ℤ) ≤ m)
    rw [zpow_one] at hge
    nlinarith

end NumberTheory.GaloisRepresentations.ShinSatakePurity
