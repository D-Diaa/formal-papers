module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Basic

import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Stable-Range Oscillator Matrix-Coefficient Decay and Cartan Convergence

This module develops the local analytic theory of Jian-Shu Li's stable-range oscillator
matrix-coefficient decay and Cartan $K A^+ K$ absolute-convergence estimate for reductive
unitary dual pairs $(U(V_v), U(W_v))$ over a quadratic extension $E_v / F_v$ of local fields
(J.-S. Li, *Invent. Math.* 97 (1989), §3, Lemma 3.2 and Proposition 3.3, and R. Howe,
*J. Amer. Math. Soc.* 2 (1989), §§4–5).

Given a Hermitian space $V_v$ of dimension $n \ge 1$ over $E_v$ with maximal isotropic Witt
split rank $r$ ($1 \le r$ and $2r \le n$) and a skew-Hermitian space $W_v$ of dimension $m$ over
$E_v$ in Roger Howe's strict stable range $2n \le m$, the Schrödinger matrix coefficients of the
local Weil oscillator representation $\omega_v$ decay along the positive Cartan Weyl chamber $A^+$
with exponent $-m \sum_{i=0}^{r-1} u_i$, whereas the Cartan Haar measure Jacobian grows with
restricted-root multiplicity weights $c_n(i) = 2(n - 1 - 2i) \le 2n - 2$. Because every arbitrary
unitary representation $(\pi_v, \mathcal{H})$ satisfies the Cauchy–Schwarz uniform bound
$\|\langle \pi_v(g) v_1, v_2 \rangle\| \le \|v_1\| \, \|v_2\|$ completely independently of
temperedness or matrix-coefficient decay of $\pi_v$, the stable-range root gap
$m - c_n(i) = (m - 2n) + 2 + 4i \ge 2$ forces absolute convergence of the local Cartan-integrated
theta pairing and continuity of the resulting sesquilinear form on $\mathcal{H} \times \mathcal{H}$.

## Main declarations

- `IsWittSplitRank`, `IsStableRange`, `stableMargin`, `anisotropicDim`, `cartanRootCoeff`,
  `siegelUnipotentDim`: rank, strict stable-range, anisotropic kernel, and restricted-root
  multiplicity invariants of $(U(V_v), U(W_v))$, together with `cartanRootCoeff_top`,
  `sum_cartanRootCoeff`, `stableRange_root_dominance`, and `stableRange_top_root_gap`.
- `IsCartanPos`, `IsOrderedChamber`, `oscDecayExp`, `oscHalfScaleExp`, `oscDecayEnv`,
  `cartanJacobianEnv`: Cartan positive Weyl chamber predicates, Schrödinger decay exponents in
  base-field and quadratic-extension scales, product factorizations, and stable-range domination
  (`oscMulJacobian_le_margin`, `oscMulJacobian_le_prod_two`).
- `IsUnitaryAct`, `norm_matrixCoeff_le`, `cartanLatticeHaar`, `oscMatrixIntegrand`,
  `archOscIntegrand`: temperedness-free Cauchy–Schwarz matrix-coefficient bounds for arbitrary
  unitary actions and pointwise domination of $p$-adic and Archimedean Cartan integrands.
- `padicGeomRatio`, `padicCartanBound`, `padicCartanPairing`, `padicThetaPairing`,
  `archRadialBound`, `integral_exp_neg_mul_eq`, `archThetaRayIntegral`: closed-form rank-$r$
  geometric lattice series, finite-horizon Archimedean exponential radial bounds, and sesquilinear
  Lipschitz estimates (`padicCartanPairing_le_bound`, `padicThetaPairing_lipschitz`,
  `norm_archThetaRayIntegral_le`, `archThetaRay_lipschitz`).
- `OscillatorPairCfg`, `IsAdmissiblePairCfg`, `cfgCartanBound`, `splitU11U4Cfg`, `splitU22U9Cfg`,
  `quasiSplitU21U6Cfg`, `hyperbolicScaleAct`: concrete unitary dual-pair ground configurations
  and sharpness theorems below the stable range (`m = 2n - 2`), at degenerate base `q = 1`, and
  for non-unitary hyperbolic scaling actions.
-/

@[expose] public section

namespace RepresentationTheory.WeilRepresentation.MatrixOscillatorDecay

open scoped InnerProductSpace Interval

section RestrictedRootGeometry

/-- Admissibility of the maximal isotropic Witt split rank $r$ ($1 \le r$ and $2r \le n$). -/
def IsWittSplitRank (r n : ℕ) : Prop := 1 ≤ r ∧ 2 * r ≤ n

/-- Unfolding characterization of `IsWittSplitRank`. -/
@[scoped simp] theorem isWittSplitRank_iff (r n : ℕ) :
    IsWittSplitRank r n ↔ 1 ≤ r ∧ 2 * r ≤ n := Iff.rfl

/-- Any Hermitian space with Witt split rank $1 \le r$ and $2r \le n$ satisfies $1 \le n$. -/
theorem hermDim_pos_of_wittRank {r n : ℕ} (hw : IsWittSplitRank r n) : 1 ≤ n := by
  have hr : 1 ≤ r := hw.1
  have hrn : 2 * r ≤ n := hw.2
  omega

/-- The maximal isotropic Witt split rank $r$ never exceeds the Hermitian dimension $n$. -/
theorem wittRank_le_hermDim {r n : ℕ} (hw : IsWittSplitRank r n) : r ≤ n := by
  have hrn : 2 * r ≤ n := hw.2
  omega

/-- Roger Howe's strict stable-range condition $1 \le n$ and $2n \le m$ for $(U(V_v), U(W_v))$. -/
def IsStableRange (n m : ℕ) : Prop := 1 ≤ n ∧ 2 * n ≤ m

/-- Unfolding characterization of `IsStableRange`. -/
@[scoped simp] theorem isStableRange_iff (n m : ℕ) :
    IsStableRange n m ↔ 1 ≤ n ∧ 2 * n ≤ m := Iff.rfl

/-- Every skew-Hermitian dimension $m$ in the strict stable range satisfies $2 \le m$. -/
theorem skewDim_ge_two_of_stable {n m : ℕ} (hs : IsStableRange n m) : 2 ≤ m := by
  have hn : 1 ≤ n := hs.1
  have hmn : 2 * n ≤ m := hs.2
  omega

/-- Monotonicity of `IsStableRange` upon enlarging the skew-Hermitian dimension $m$. -/
theorem isStableRange_mono_right {n m m' : ℕ} (hs : IsStableRange n m) (hmm' : m ≤ m') :
    IsStableRange n m' := ⟨hs.1, le_trans hs.2 hmm'⟩

/-- Excess dimension $m - 2n$ above the strict stable-range threshold $2n \le m$. -/
def stableMargin (n m : ℕ) : ℕ := m - 2 * n

/-- Guarded reconstruction $2n + (m - 2n) = m$ when $2n \le m$. -/
@[scoped simp] theorem add_stableMargin_eq {n m : ℕ} (hmn : 2 * n ≤ m) :
    2 * n + stableMargin n m = m := by
  dsimp only [stableMargin]
  omega

/-- Real cast formula for `stableMargin` without natural-number truncation under $2n \le m$. -/
theorem stableMargin_cast_real {n m : ℕ} (hmn : 2 * n ≤ m) :
    (stableMargin n m : ℝ) = (m : ℝ) - 2 * (n : ℝ) := by
  have hadd : ((2 * n + stableMargin n m : ℕ) : ℝ) = (m : ℝ) :=
    congrArg Nat.cast (add_stableMargin_eq hmn)
  push_cast at hadd
  linarith

/-- Dimension $n_0 = n - 2r$ of the anisotropic Hermitian core $V_{v,0}$ when $2r \le n$. -/
def anisotropicDim (r n : ℕ) : ℕ := n - 2 * r

/-- Exact Witt dimension identity $2r + (n - 2r) = n$ under $2r \le n$. -/
@[scoped simp] theorem wittDecomposition_dim {r n : ℕ} (hrn : 2 * r ≤ n) :
    2 * r + anisotropicDim r n = n := by
  dsimp only [anisotropicDim]
  omega

/-- Unitary restricted-root multiplicity weight $c_n(i) = 2(n - 1 - 2i)$ on the $i$-th Cartan
coordinate ($i \in \{0, \dots, r - 1\}$) of the minimal parabolic modular character of $U(V_v)$. -/
def cartanRootCoeff {r : ℕ} (n : ℕ) (i : Fin r) : ℕ := 2 * (n - 1 - 2 * i.val)

private theorem two_mul_index_add_two_le {r n : ℕ} (hrn : 2 * r ≤ n) (i : Fin r) :
    2 * i.val + 2 ≤ n := by
  have hi : i.val < r := i.isLt
  omega

/-- Under $2r \le n$, every $i \in \mathrm{Fin}\,r$ satisfies $2i + 1 \le n$ (no truncation). -/
theorem two_mul_index_succ_le {r n : ℕ} (hrn : 2 * r ≤ n) (i : Fin r) : 2 * i.val + 1 ≤ n := by
  have h2 : 2 * i.val + 2 ≤ n := two_mul_index_add_two_le hrn i
  omega

/-- Real cast of `cartanRootCoeff` without natural-number subtraction truncation when $2r \le n$. -/
theorem cartanRootCoeff_cast_real {r n : ℕ} (hrn : 2 * r ≤ n) (i : Fin r) :
    (cartanRootCoeff n i : ℝ) = 2 * ((n : ℝ) - 1 - 2 * (i.val : ℝ)) := by
  have hbound : 2 * i.val + 2 ≤ n := two_mul_index_add_two_le hrn i
  have hnat : n - 1 - 2 * i.val + (1 + 2 * i.val) = n := by omega
  have hreal : ((n - 1 - 2 * i.val + (1 + 2 * i.val) : ℕ) : ℝ) = (n : ℝ) :=
    congrArg Nat.cast hnat
  push_cast at hreal
  dsimp only [cartanRootCoeff]
  push_cast
  linarith

/-- Root-space decomposition $c_n(i) = 4(r - 1 - i) + 2(n - 2r) + 2$ into short roots
$e_i \pm e_j$ ($j > i$), middle roots $e_i$ into $V_{v,0}$, and long root $2e_i$. -/
theorem cartanRootCoeff_root_decomp {r n : ℕ} (hrn : 2 * r ≤ n) (i : Fin r) :
    cartanRootCoeff n i = 4 * (r - 1 - i.val) + 2 * anisotropicDim r n + 2 := by
  have hi : i.val < r := i.isLt
  dsimp only [cartanRootCoeff, anisotropicDim]
  omega

/-- Strict decrease of `cartanRootCoeff` across ordered indices $i < j$ when $2r \le n$. -/
theorem cartanRootCoeff_strictAnti {r n : ℕ} (hrn : 2 * r ≤ n) {i j : Fin r} (hij : i < j) :
    cartanRootCoeff n j < cartanRootCoeff n i := by
  have hj : 2 * j.val + 2 ≤ n := two_mul_index_add_two_le hrn j
  have hij_val : i.val < j.val := hij
  dsimp only [cartanRootCoeff]
  omega

/-- Antitonicity of `cartanRootCoeff` across `Fin r` when $2r \le n$. -/
theorem cartanRootCoeff_antitone {r n : ℕ} (hrn : 2 * r ≤ n) :
    Antitone (cartanRootCoeff n : Fin r → ℕ) := by
  intro i j hij
  rcases eq_or_lt_of_le hij with rfl | hlt
  · exact le_rfl
  · exact le_of_lt (cartanRootCoeff_strictAnti hrn hlt)

/-- Exact evaluation of the top restricted-root weight $c_n(0) = 2n - 2$ ($1 \le r$, $2r \le n$). -/
theorem cartanRootCoeff_top {r n : ℕ} (hr : 1 ≤ r) (hrn : 2 * r ≤ n) :
    cartanRootCoeff n ⟨0, hr⟩ = 2 * n - 2 := by
  dsimp only [cartanRootCoeff]
  omega

/-- Upper bound $c_n(i) \le 2n - 2$ for every $i \in \mathrm{Fin}\,r$ when $2r \le n$. -/
theorem cartanRootCoeff_le_top {r n : ℕ} (hrn : 2 * r ≤ n) (i : Fin r) :
    cartanRootCoeff n i ≤ 2 * n - 2 := by
  have h2 : 2 * i.val + 2 ≤ n := two_mul_index_add_two_le hrn i
  dsimp only [cartanRootCoeff]
  omega

/-- Total positive-root trace weight $2r(n - r)$ along the central diagonal Cartan ray. -/
def siegelUnipotentDim (r n : ℕ) : ℕ := 2 * r * (n - r)

private theorem two_mul_sum_range_real (r : ℕ) :
    2 * (∑ k ∈ Finset.range r, (k : ℝ)) = (r : ℝ) * ((r : ℝ) - 1) := by
  induction r with
  | zero => simp
  | succ d ih =>
    rw [Finset.sum_range_succ]
    push_cast
    linarith

/-- Exact closed-form sum $\sum_{i=0}^{r-1} 2(n - 1 - 2i) = 2r(n - r)$ whenever $2r \le n$. -/
theorem sum_cartanRootCoeff {r n : ℕ} (hrn : 2 * r ≤ n) :
    (∑ i : Fin r, cartanRootCoeff n i) = 2 * r * (n - r) := by
  have hr_le : r ≤ n := by omega
  have hcast : ((∑ i : Fin r, cartanRootCoeff n i : ℕ) : ℝ) = ((2 * r * (n - r) : ℕ) : ℝ) := by
    rw [Nat.cast_sum]
    have hcongr : (∑ i : Fin r, (cartanRootCoeff n i : ℝ)) =
        ∑ i : Fin r, (2 * ((n : ℝ) - 1) - 4 * (i.val : ℝ)) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [cartanRootCoeff_cast_real hrn i]
      ring
    rw [hcongr, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    rw [nsmul_eq_mul, ← Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun k : ℕ => (k : ℝ)) r]
    have hsum := two_mul_sum_range_real r
    push_cast [Nat.cast_sub hr_le]
    linarith
  exact Nat.cast_injective hcast

/-- Identification of $\sum_{i=0}^{r-1} c_n(i)$ with `siegelUnipotentDim r n` under $2r \le n$. -/
theorem sum_cartanRootCoeff_siegel {r n : ℕ} (hrn : 2 * r ≤ n) :
    (∑ i : Fin r, cartanRootCoeff n i) = siegelUnipotentDim r n := by
  rw [sum_cartanRootCoeff hrn]
  rfl

/-- Guarded bound $c_n(i) \le m$ across $\mathrm{Fin}\,r$ whenever $2r \le n$ and $2n \le m$. -/
theorem cartanRootCoeff_le_skewDim {r n m : ℕ} (hrn : 2 * r ≤ n) (hmn : 2 * n ≤ m) (i : Fin r) :
    cartanRootCoeff n i ≤ m := by
  have h2 : 2 * i.val + 2 ≤ n := two_mul_index_add_two_le hrn i
  dsimp only [cartanRootCoeff]
  omega

/-- Exact coordinatewise root-decay identity $m - c_n(i) = (m - 2n) + 2 + 4i$ ($2r \le n$,
$2n \le m$). -/
theorem skewDim_sub_cartanRootCoeff {r n m : ℕ} (hrn : 2 * r ≤ n) (hmn : 2 * n ≤ m) (i : Fin r) :
    m - cartanRootCoeff n i = stableMargin n m + 2 + 4 * i.val := by
  have h2 : 2 * i.val + 2 ≤ n := two_mul_index_add_two_le hrn i
  dsimp only [cartanRootCoeff, stableMargin]
  omega

/-- Strict stable-range root dominance gap $2 + 4i \le m - c_n(i)$ ($2r \le n$, $2n \le m$). -/
theorem stableRange_root_dominance {r n m : ℕ} (hrn : 2 * r ≤ n) (hmn : 2 * n ≤ m) (i : Fin r) :
    2 + 2 * i.val * 2 ≤ m - cartanRootCoeff n i := by
  rw [skewDim_sub_cartanRootCoeff hrn hmn i]
  omega

/-- Top-root stable-range gap $2 \le m - (2n - 2)$ under `IsStableRange n m`. -/
theorem stableRange_top_root_gap {n m : ℕ} (hs : IsStableRange n m) : 2 ≤ m - (2 * n - 2) := by
  have hn : 1 ≤ n := hs.1
  have hmn : 2 * n ≤ m := hs.2
  omega

end RestrictedRootGeometry

section CartanChamberAndDecay

/-- Nonnegativity of all Cartan logarithmic coordinates $u_i \ge 0$ in $\mathbb{R}^r$. -/
def IsCartanPos {r : ℕ} (u : Fin r → ℝ) : Prop := ∀ i : Fin r, 0 ≤ u i

/-- The origin $0 \in \mathbb{R}^r$ lies in the positive Cartan cone. -/
theorem isCartanPos_zero {r : ℕ} : IsCartanPos (0 : Fin r → ℝ) := fun _ => le_rfl

/-- Every constant nonnegative vector $(c, \dots, c)$ lies in the positive Cartan cone. -/
theorem isCartanPos_const {r : ℕ} {c : ℝ} (hc : 0 ≤ c) : IsCartanPos (fun _ : Fin r => c) :=
  fun _ => hc

/-- Closure of `IsCartanPos` under vector addition in $\mathbb{R}^r$. -/
theorem isCartanPos_add {r : ℕ} {u v : Fin r → ℝ} (hu : IsCartanPos u) (hv : IsCartanPos v) :
    IsCartanPos (u + v) := fun i => add_nonneg (hu i) (hv i)

/-- Nonnegativity of the coordinate sum $\sum_{i=0}^{r-1} u_i$ on `IsCartanPos`. -/
theorem sum_nonneg_of_isCartanPos {r : ℕ} {u : Fin r → ℝ} (hu : IsCartanPos u) :
    0 ≤ ∑ i : Fin r, u i := Finset.sum_nonneg fun i _ => hu i

/-- Membership in the ordered positive Weyl chamber $u_0 \ge \dots \ge u_{r-1} \ge 0$. -/
def IsOrderedChamber {r : ℕ} (u : Fin r → ℝ) : Prop := IsCartanPos u ∧ Antitone u

/-- Projection from `IsOrderedChamber` to `IsCartanPos`. -/
theorem isCartanPos_of_ordered {r : ℕ} {u : Fin r → ℝ} (hu : IsOrderedChamber u) :
    IsCartanPos u := hu.1

/-- The origin $0 \in \mathbb{R}^r$ belongs to the ordered positive Weyl chamber. -/
theorem isOrderedChamber_zero {r : ℕ} : IsOrderedChamber (0 : Fin r → ℝ) :=
  ⟨isCartanPos_zero, fun _ _ _ => le_rfl⟩

/-- Any constant nonnegative vector belongs to the ordered positive Weyl chamber. -/
theorem isOrderedChamber_const {r : ℕ} {c : ℝ} (hc : 0 ≤ c) :
    IsOrderedChamber (fun _ : Fin r => c) := ⟨isCartanPos_const hc, fun _ _ _ => le_rfl⟩

/-- Closure of `IsOrderedChamber` under chamber addition. -/
theorem isOrderedChamber_add {r : ℕ} {u v : Fin r → ℝ}
    (hu : IsOrderedChamber u) (hv : IsOrderedChamber v) :
    IsOrderedChamber (u + v) := ⟨isCartanPos_add hu.1 hv.1, hu.2.add hv.2⟩

/-- Equivalence of `IsOrderedChamber` with nonnegativity and monotonicity of $i \mapsto -u_i$. -/
theorem isOrderedChamber_neg_mono {r : ℕ} (u : Fin r → ℝ) :
    IsOrderedChamber u ↔ (∀ i : Fin r, 0 ≤ u i) ∧ Monotone (fun i : Fin r => -u i) := by
  refine ⟨fun h => ⟨h.1, fun i j hij => neg_le_neg (h.2 hij)⟩, fun h => ⟨h.1, ?_⟩⟩
  intro i j hij
  exact neg_le_neg_iff.mp (h.2 hij)

/-- Schrödinger oscillator matrix-coefficient logarithmic decay exponent $-m \sum_i u_i$. -/
def oscDecayExp {r : ℕ} (m : ℕ) (u : Fin r → ℝ) : ℝ := -(m : ℝ) * ∑ i : Fin r, u i

/-- Vanishing of `oscDecayExp` at the Cartan origin. -/
@[scoped simp] theorem oscDecayExp_zero {r : ℕ} (m : ℕ) : oscDecayExp m (0 : Fin r → ℝ) = 0 := by
  simp [oscDecayExp]

/-- Additivity of `oscDecayExp` with respect to Cartan coordinate addition. -/
theorem oscDecayExp_add {r : ℕ} (m : ℕ) (u v : Fin r → ℝ) :
    oscDecayExp m (u + v) = oscDecayExp m u + oscDecayExp m v := by
  dsimp only [oscDecayExp]
  rw [Pi.add_def, Finset.sum_add_distrib]
  ring

/-- Nonpositivity of `oscDecayExp` throughout the positive Cartan cone $u_i \ge 0$. -/
theorem oscDecayExp_nonpos {r : ℕ} (m : ℕ) {u : Fin r → ℝ} (hu : IsCartanPos u) :
    oscDecayExp m u ≤ 0 := by
  dsimp only [oscDecayExp]
  have hsum : 0 ≤ ∑ i : Fin r, u i := sum_nonneg_of_isCartanPos hu
  have hm : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  nlinarith

/-- Half-normalized oscillator decay exponent $-(m / 2) \sum_i t_i$ over a field $K$ of
characteristic zero for quadratic-extension norm coordinates $t_i = 2 u_i$. -/
noncomputable def oscHalfScaleExp {K : Type*} [Field K] [CharZero K] {r : ℕ} (m : ℕ)
    (t : Fin r → K) : K :=
  let _ : (2 : K) ≠ 0 := two_ne_zero
  (-(m : K) / 2) * ∑ i : Fin r, t i

/-- Vanishing of `oscHalfScaleExp` at $t = 0$. -/
@[scoped simp] theorem oscHalfScaleExp_zero {K : Type*} [Field K] [CharZero K] {r : ℕ} (m : ℕ) :
    oscHalfScaleExp m (0 : Fin r → K) = 0 := by simp [oscHalfScaleExp]

/-- Additivity of `oscHalfScaleExp` over any field $K$ of characteristic zero. -/
theorem oscHalfScaleExp_add {K : Type*} [Field K] [CharZero K] {r : ℕ} (m : ℕ)
    (t₁ t₂ : Fin r → K) :
    oscHalfScaleExp m (t₁ + t₂) = oscHalfScaleExp m t₁ + oscHalfScaleExp m t₂ := by
  dsimp only [oscHalfScaleExp]
  rw [Pi.add_def, Finset.sum_add_distrib]
  ring

/-- Doubling cancellation $2 \cdot \mathrm{oscHalfScaleExp}(m, t) = -m \sum_i t_i$ over any field
$K$ of characteristic zero ($2 \neq 0$). -/
theorem two_mul_oscHalfScaleExp {K : Type*} [Field K] [CharZero K] {r : ℕ} (m : ℕ)
    (t : Fin r → K) :
    (2 : K) * oscHalfScaleExp m t = -(m : K) * ∑ i : Fin r, t i := by
  dsimp only [oscHalfScaleExp]
  have htwo : (2 : K) ≠ 0 := two_ne_zero
  field_simp [htwo]

/-- Compatibility of `oscHalfScaleExp` at $t_i = 2 u_i$ with `oscDecayExp` over $\mathbb{R}$. -/
theorem oscHalfScaleExp_double {r : ℕ} (m : ℕ) (u : Fin r → ℝ) :
    oscHalfScaleExp m (fun i : Fin r => (2 : ℝ) * u i) = oscDecayExp m u := by
  dsimp only [oscHalfScaleExp, oscDecayExp]
  rw [← Finset.mul_sum]
  have htwo : (2 : ℝ) ≠ 0 := two_ne_zero
  field_simp [htwo]

/-- Exponential oscillator decay envelope $\Phi_{\mathrm{osc}}(m, u) = \exp(-m \sum_i u_i)$. -/
noncomputable def oscDecayEnv {r : ℕ} (m : ℕ) (u : Fin r → ℝ) : ℝ := Real.exp (oscDecayExp m u)

/-- Normalization $\Phi_{\mathrm{osc}}(m, 0) = 1$ at the Cartan identity. -/
@[scoped simp] theorem oscDecayEnv_zero {r : ℕ} (m : ℕ) : oscDecayEnv m (0 : Fin r → ℝ) = 1 := by
  simp [oscDecayEnv]

/-- Strict positivity of the oscillator decay envelope $\Phi_{\mathrm{osc}}(m, u) > 0$. -/
theorem oscDecayEnv_pos {r : ℕ} (m : ℕ) (u : Fin r → ℝ) : 0 < oscDecayEnv m u :=
  Real.exp_pos (oscDecayExp m u)

/-- Multiplicativity of `oscDecayEnv` along Cartan coordinate addition. -/
theorem oscDecayEnv_add {r : ℕ} (m : ℕ) (u v : Fin r → ℝ) :
    oscDecayEnv m (u + v) = oscDecayEnv m u * oscDecayEnv m v := by
  dsimp only [oscDecayEnv]
  rw [oscDecayExp_add, Real.exp_add]

/-- Contraction $\Phi_{\mathrm{osc}}(m, u) \le 1$ on the positive Cartan cone. -/
theorem oscDecayEnv_le_one {r : ℕ} (m : ℕ) {u : Fin r → ℝ} (hu : IsCartanPos u) :
    oscDecayEnv m u ≤ 1 := Real.exp_le_one_iff.mpr (oscDecayExp_nonpos m hu)

/-- Coordinatewise product factorization $\Phi_{\mathrm{osc}}(m, u) = \prod_i \exp(-m u_i)$. -/
theorem oscDecayEnv_eq_prod {r : ℕ} (m : ℕ) (u : Fin r → ℝ) :
    oscDecayEnv m u = ∏ i : Fin r, Real.exp (-(m : ℝ) * u i) := by
  dsimp only [oscDecayEnv, oscDecayExp]
  rw [← Real.exp_sum, Finset.mul_sum]

/-- Cartan $K A^+ K$ Haar Jacobian growth envelope $J_n(u) = \exp(\sum_i c_n(i) u_i)$. -/
noncomputable def cartanJacobianEnv {r : ℕ} (n : ℕ) (u : Fin r → ℝ) : ℝ :=
  Real.exp (∑ i : Fin r, (cartanRootCoeff n i : ℝ) * u i)

/-- Normalization $J_n(0) = 1$ at the Cartan identity. -/
@[scoped simp] theorem cartanJacobianEnv_zero {r : ℕ} (n : ℕ) :
    cartanJacobianEnv n (0 : Fin r → ℝ) = 1 := by simp [cartanJacobianEnv]

/-- Strict positivity of the Cartan Jacobian envelope $J_n(u) > 0$. -/
theorem cartanJacobianEnv_pos {r : ℕ} (n : ℕ) (u : Fin r → ℝ) : 0 < cartanJacobianEnv n u :=
  Real.exp_pos _

/-- Multiplicativity of `cartanJacobianEnv` under Cartan coordinate addition. -/
theorem cartanJacobianEnv_add {r : ℕ} (n : ℕ) (u v : Fin r → ℝ) :
    cartanJacobianEnv n (u + v) = cartanJacobianEnv n u * cartanJacobianEnv n v := by
  dsimp only [cartanJacobianEnv]
  rw [← Real.exp_add]
  refine congrArg Real.exp ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Pi.add_apply]
  ring

/-- Lower bound $1 \le J_n(u)$ throughout the positive Cartan cone $u_i \ge 0$. -/
theorem one_le_cartanJacobianEnv {r : ℕ} (n : ℕ) {u : Fin r → ℝ} (hu : IsCartanPos u) :
    1 ≤ cartanJacobianEnv n u :=
  Real.one_le_exp (Finset.sum_nonneg fun i _ =>
    mul_nonneg (Nat.cast_nonneg (cartanRootCoeff n i)) (hu i))

/-- Coordinatewise product factorization $J_n(u) = \prod_i \exp(c_n(i) u_i)$. -/
theorem cartanJacobianEnv_eq_prod {r : ℕ} (n : ℕ) (u : Fin r → ℝ) :
    cartanJacobianEnv n u = ∏ i : Fin r, Real.exp ((cartanRootCoeff n i : ℝ) * u i) := by
  dsimp only [cartanJacobianEnv]
  rw [← Real.exp_sum]

/-- Combined product factorization of oscillator decay against the Cartan Jacobian. -/
theorem oscMulJacobian_eq_prod {r : ℕ} (n m : ℕ) (u : Fin r → ℝ) :
    oscDecayEnv m u * cartanJacobianEnv n u =
      ∏ i : Fin r, Real.exp (((cartanRootCoeff n i : ℝ) - (m : ℝ)) * u i) := by
  rw [oscDecayEnv_eq_prod, cartanJacobianEnv_eq_prod, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← Real.exp_add]
  refine congrArg Real.exp ?_
  ring

private theorem coeff_sub_skew_le_margin {r n m : ℕ} (hrn : 2 * r ≤ n) (hmn : 2 * n ≤ m)
    (i : Fin r) :
    (cartanRootCoeff n i : ℝ) - (m : ℝ) ≤ -(2 + ((m - 2 * n : ℕ) : ℝ)) := by
  have hgap := skewDim_sub_cartanRootCoeff hrn hmn i
  have hle := cartanRootCoeff_le_skewDim hrn hmn i
  have hnat : cartanRootCoeff n i + ((m - 2 * n) + 2 + 4 * i.val) = m := by
    dsimp only [stableMargin] at hgap
    omega
  have hreal : ((cartanRootCoeff n i + ((m - 2 * n) + 2 + 4 * i.val) : ℕ) : ℝ) = (m : ℝ) :=
    congrArg Nat.cast hnat
  push_cast at hreal
  have hi_nonneg : (0 : ℝ) ≤ (i.val : ℝ) := Nat.cast_nonneg i.val
  linarith

/-- Pointwise stable-range domination of the oscillator-times-Jacobian envelope:
$\Phi_{\mathrm{osc}}(m, u) J_n(u) \le \exp(-(2 + (m - 2n)) \sum_i u_i)$. -/
theorem oscMulJacobian_le_margin {r n m : ℕ} (hrn : 2 * r ≤ n) (hmn : 2 * n ≤ m)
    {u : Fin r → ℝ} (hu : IsCartanPos u) :
    oscDecayEnv m u * cartanJacobianEnv n u ≤
      Real.exp (-(2 + ((m - 2 * n : ℕ) : ℝ)) * ∑ i : Fin r, u i) := by
  dsimp only [oscDecayEnv, cartanJacobianEnv, oscDecayExp]
  rw [← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  have hmul := mul_le_mul_of_nonneg_right (coeff_sub_skew_le_margin hrn hmn i) (hu i)
  linarith

/-- Coordinatewise stable-range exponential decay bound
$\Phi_{\mathrm{osc}}(m, u) J_n(u) \le \prod_{i=0}^{r-1} \exp(-2 u_i)$. -/
theorem oscMulJacobian_le_prod_two {r n m : ℕ} (hrn : 2 * r ≤ n) (hmn : 2 * n ≤ m)
    {u : Fin r → ℝ} (hu : IsCartanPos u) :
    oscDecayEnv m u * cartanJacobianEnv n u ≤ ∏ i : Fin r, Real.exp (-2 * u i) := by
  have hmargin := oscMulJacobian_le_margin hrn hmn hu
  have hprod : (∏ i : Fin r, Real.exp (-2 * u i)) = Real.exp (-2 * ∑ i : Fin r, u i) := by
    rw [← Real.exp_sum, Finset.mul_sum]
  rw [hprod]
  refine le_trans hmargin (Real.exp_le_exp.mpr ?_)
  have hsum : 0 ≤ ∑ i : Fin r, u i := sum_nonneg_of_isCartanPos hu
  have hm_nn : (0 : ℝ) ≤ ((m - 2 * n : ℕ) : ℝ) := Nat.cast_nonneg _
  nlinarith

/-- Strict contraction $\Phi_{\mathrm{osc}}(m, u) J_n(u) < 1$ when $u_0 > 0$ in $\mathfrak{a}^+$. -/
theorem oscMulJacobian_lt_one {r n m : ℕ} (hr : 1 ≤ r) (hrn : 2 * r ≤ n) (hmn : 2 * n ≤ m)
    {u : Fin r → ℝ} (hu : IsOrderedChamber u) (hu0 : 0 < u ⟨0, hr⟩) :
    oscDecayEnv m u * cartanJacobianEnv n u < 1 := by
  have hdom := oscMulJacobian_le_margin hrn hmn hu.1
  have hle : u ⟨0, hr⟩ ≤ ∑ i : Fin r, u i :=
    Finset.single_le_sum (fun i _ => hu.1 i) (Finset.mem_univ (⟨0, hr⟩ : Fin r))
  have hsum_pos : 0 < ∑ i : Fin r, u i := lt_of_lt_of_le hu0 hle
  have hm_nonneg : (0 : ℝ) ≤ ((m - 2 * n : ℕ) : ℝ) := Nat.cast_nonneg _
  exact lt_of_le_of_lt hdom (Real.exp_lt_one_iff.mpr (by nlinarith))

end CartanChamberAndDecay

section UnitaryMatrixCoefficients

/-- Unitary (isometric) operator action $\|\rho(g) v\| = \|v\|$ on a complex inner-product space. -/
def IsUnitaryAct {G H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (ρ : G → H →ₗ[ℂ] H) : Prop := ∀ (g : G) (v : H), ‖ρ g v‖ = ‖v‖

/-- The identity representation $g \mapsto \mathrm{id}_{\mathcal{H}}$ satisfies `IsUnitaryAct`. -/
theorem isUnitaryAct_linearMap_id {G H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] :
    IsUnitaryAct (fun (_ : G) => (LinearMap.id : H →ₗ[ℂ] H)) := fun _ _ => rfl

/-- Any family of linear isometric equivalences induces a unitary action. -/
theorem isUnitaryAct_of_isometry {G H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (U : G → H ≃ₗᵢ[ℂ] H) : IsUnitaryAct (fun g => (U g).toLinearMap) :=
  fun g v => (U g).norm_map v

/-- Precomposing a unitary action $\rho$ with $f : G_1 \to G_2$ preserves `IsUnitaryAct`. -/
theorem isUnitaryAct_comp {G₁ G₂ H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {ρ : G₂ → H →ₗ[ℂ] H} (hρ : IsUnitaryAct ρ) (f : G₁ → G₂) : IsUnitaryAct (ρ ∘ f) :=
  fun g v => hρ (f g) v

/-- Inner-product preservation $\langle \rho(g) v_1, \rho(g) v_2 \rangle = \langle v_1, v_2 \rangle$
for every action satisfying `IsUnitaryAct`. -/
theorem inner_unitaryAct_eq {G H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {ρ : G → H →ₗ[ℂ] H} (hρ : IsUnitaryAct ρ) (g : G) (v₁ v₂ : H) :
    ⟪ρ g v₁, ρ g v₂⟫_ℂ = ⟪v₁, v₂⟫_ℂ :=
  ({ toLinearMap := ρ g, norm_map' := hρ g } : H →ₗᵢ[ℂ] H).inner_map_map v₁ v₂

/-- Temperedness-free uniform matrix-coefficient bound for arbitrary unitary actions:
$\|\langle \rho(g) v_1, v_2 \rangle_{\mathbb{C}}\| \le \|v_1\| \, \|v_2\|$ for all $g \in G$ and
$v_1, v_2 \in \mathcal{H}$, completely independent of matrix-coefficient decay of $\rho$. -/
theorem norm_matrixCoeff_le {G H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {ρ : G → H →ₗ[ℂ] H} (hρ : IsUnitaryAct ρ) (g : G) (v₁ v₂ : H) :
    ‖⟪ρ g v₁, v₂⟫_ℂ‖ ≤ ‖v₁‖ * ‖v₂‖ := by
  calc
    ‖⟪ρ g v₁, v₂⟫_ℂ‖ ≤ ‖ρ g v₁‖ * ‖v₂‖ := norm_inner_le_norm (ρ g v₁) v₂
    _ = ‖v₁‖ * ‖v₂‖ := by rw [hρ g v₁]

/-- Uniform bound for conjugated unitary matrix coefficients
$\|\overline{\langle \rho(g) v_1, v_2 \rangle_{\mathbb{C}}}\| \le \|v_1\| \, \|v_2\|$. -/
theorem norm_star_matrixCoeff_le {G H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {ρ : G → H →ₗ[ℂ] H} (hρ : IsUnitaryAct ρ) (g : G) (v₁ v₂ : H) :
    ‖star ⟪ρ g v₁, v₂⟫_ℂ‖ ≤ ‖v₁‖ * ‖v₂‖ := by
  rw [norm_star]
  exact norm_matrixCoeff_le hρ g v₁ v₂

/-- Uniform matrix-coefficient bound for linear isometric equivalences. -/
theorem norm_isometry_matrixCoeff_le {G H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (U : G → H ≃ₗᵢ[ℂ] H) (g : G) (v₁ v₂ : H) : ‖⟪U g v₁, v₂⟫_ℂ‖ ≤ ‖v₁‖ * ‖v₂‖ :=
  norm_matrixCoeff_le (isUnitaryAct_of_isometry U) g v₁ v₂

/-- Non-archimedean Cartan lattice Haar weight $J_{q, n}(k) = q^{\sum_i c_n(i) k_i}$ on
$\mathbb{N}^r$. -/
noncomputable def cartanLatticeHaar {r : ℕ} (q : ℝ) (n : ℕ) (k : Fin r → ℕ) : ℝ :=
  q ^ (∑ i : Fin r, (cartanRootCoeff n i : ℝ) * (k i : ℝ))

/-- Normalization $J_{q, n}(0) = 1$ at the origin of $\mathbb{N}^r$. -/
@[scoped simp] theorem cartanLatticeHaar_zero {r : ℕ} (q : ℝ) (n : ℕ) :
    cartanLatticeHaar q n (0 : Fin r → ℕ) = 1 := by simp [cartanLatticeHaar]

/-- Strict positivity $J_{q, n}(k) > 0$ when $q > 0$. -/
theorem cartanLatticeHaar_pos {r : ℕ} {q : ℝ} (hq : 0 < q) (n : ℕ) (k : Fin r → ℕ) :
    0 < cartanLatticeHaar q n k := Real.rpow_pos_of_pos hq _

/-- Multiplicativity of `cartanLatticeHaar` under lattice addition $k_1 + k_2$ when $q > 0$. -/
theorem cartanLatticeHaar_add {r : ℕ} {q : ℝ} (hq : 0 < q) (n : ℕ) (k₁ k₂ : Fin r → ℕ) :
    cartanLatticeHaar q n (k₁ + k₂) = cartanLatticeHaar q n k₁ * cartanLatticeHaar q n k₂ := by
  dsimp only [cartanLatticeHaar]
  rw [← Real.rpow_add hq]
  refine congrArg (fun x : ℝ => q ^ x) ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Pi.add_apply, Nat.cast_add]
  ring

private theorem rpow_sum_fin_eq_prod {r : ℕ} {q : ℝ} (hq : 0 < q) (f : Fin r → ℝ) :
    q ^ (∑ i : Fin r, f i) = ∏ i : Fin r, q ^ (f i) := by
  rw [Real.rpow_def_of_pos hq, Finset.mul_sum, Real.exp_sum]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Real.rpow_def_of_pos hq]

/-- Coordinatewise product factorization of `cartanLatticeHaar` when $q > 0$. -/
theorem cartanLatticeHaar_eq_prod {r : ℕ} {q : ℝ} (hq : 0 < q) (n : ℕ) (k : Fin r → ℕ) :
    cartanLatticeHaar q n k = ∏ i : Fin r, q ^ ((cartanRootCoeff n i : ℝ) * (k i : ℝ)) :=
  rpow_sum_fin_eq_prod hq _

/-- Non-archimedean Cartan-weighted absolute matrix-coefficient integrand on $\mathbb{N}^r$. -/
noncomputable def oscMatrixIntegrand {r : ℕ} {G H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (q : ℝ) (n : ℕ) (ωCoeff : (Fin r → ℕ) → ℂ)
    (ρ : G → H →ₗ[ℂ] H) (a : (Fin r → ℕ) → G) (v₁ v₂ : H) (k : Fin r → ℕ) : ℝ :=
  ‖ωCoeff k * star ⟪ρ (a k) v₁, v₂⟫_ℂ‖ * cartanLatticeHaar q n k

/-- Nonnegativity of `oscMatrixIntegrand` for $q \ge 0$. -/
theorem oscMatrixIntegrand_nonneg {r : ℕ} {G H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {q : ℝ} (hq : 0 ≤ q) (n : ℕ) (ωCoeff : (Fin r → ℕ) → ℂ)
    (ρ : G → H →ₗ[ℂ] H) (a : (Fin r → ℕ) → G) (v₁ v₂ : H) (k : Fin r → ℕ) :
    0 ≤ oscMatrixIntegrand q n ωCoeff ρ a v₁ v₂ k := by
  dsimp only [oscMatrixIntegrand, cartanLatticeHaar]
  exact mul_nonneg (norm_nonneg _) (Real.rpow_nonneg hq _)

/-- Vanishing of `oscMatrixIntegrand` when $v_1 = 0$. -/
@[scoped simp] theorem oscMatrixIntegrand_zero_left {r : ℕ} {G H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (q : ℝ) (n : ℕ) (ωCoeff : (Fin r → ℕ) → ℂ)
    (ρ : G → H →ₗ[ℂ] H) (a : (Fin r → ℕ) → G) (v₂ : H) (k : Fin r → ℕ) :
    oscMatrixIntegrand q n ωCoeff ρ a 0 v₂ k = 0 := by simp [oscMatrixIntegrand]

/-- Pointwise stable-range domination of `oscMatrixIntegrand`: for $1 < q$, $2r \le n$, $2n \le m$,
unitary $\rho$, and $\|\omega(k)\| \le C_{\mathrm{osc}} q^{-m \sum_i k_i}$, every lattice term is
bounded by $C_{\mathrm{osc}} \|v_1\| \, \|v_2\| \, q^{-(2 + (m - 2n)) \sum_i k_i}$. -/
theorem oscMatrixIntegrand_le_decay {r n m : ℕ} {G H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (q C_osc : ℝ) (hq : 1 < q) (hrn : 2 * r ≤ n) (hmn : 2 * n ≤ m)
    {ωCoeff : (Fin r → ℕ) → ℂ}
    (hω : ∀ k : Fin r → ℕ, ‖ωCoeff k‖ ≤ C_osc * q ^ (-(m : ℝ) * ∑ i : Fin r, (k i : ℝ)))
    {ρ : G → H →ₗ[ℂ] H} (hρ : IsUnitaryAct ρ) (a : (Fin r → ℕ) → G) (v₁ v₂ : H)
    (k : Fin r → ℕ) :
    oscMatrixIntegrand q n ωCoeff ρ a v₁ v₂ k ≤
      C_osc * ‖v₁‖ * ‖v₂‖ * q ^ (-(2 + ((m - 2 * n : ℕ) : ℝ)) * ∑ i : Fin r, (k i : ℝ)) := by
  have hq0 : 0 < q := lt_trans zero_lt_one hq
  have hC : 0 ≤ C_osc := by
    have h0 := hω 0
    simp only [Pi.zero_apply, Nat.cast_zero, Finset.sum_const_zero, mul_zero, Real.rpow_zero,
      mul_one] at h0
    exact le_trans (norm_nonneg _) h0
  have hprod1 : ‖ωCoeff k * star ⟪ρ (a k) v₁, v₂⟫_ℂ‖ ≤
      (C_osc * q ^ (-(m : ℝ) * ∑ i : Fin r, (k i : ℝ))) * (‖v₁‖ * ‖v₂‖) := by
    rw [norm_mul]
    exact mul_le_mul (hω k) (norm_star_matrixCoeff_le hρ (a k) v₁ v₂) (norm_nonneg _)
      (mul_nonneg hC (Real.rpow_nonneg (le_of_lt hq0) _))
  have hexp_le : -(m : ℝ) * (∑ i : Fin r, (k i : ℝ)) +
      ∑ i : Fin r, (cartanRootCoeff n i : ℝ) * (k i : ℝ) ≤
        -(2 + ((m - 2 * n : ℕ) : ℝ)) * ∑ i : Fin r, (k i : ℝ) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    have hmul := mul_le_mul_of_nonneg_right
      (coeff_sub_skew_le_margin hrn hmn i) (Nat.cast_nonneg (k i))
    linarith
  have hrpow_le : q ^ (-(m : ℝ) * ∑ i : Fin r, (k i : ℝ)) * cartanLatticeHaar q n k ≤
      q ^ (-(2 + ((m - 2 * n : ℕ) : ℝ)) * ∑ i : Fin r, (k i : ℝ)) := by
    dsimp only [cartanLatticeHaar]
    rw [← Real.rpow_add hq0]
    exact Real.rpow_le_rpow_of_exponent_le (le_of_lt hq) hexp_le
  dsimp only [oscMatrixIntegrand]
  have hstep1 := mul_le_mul_of_nonneg_right hprod1 (le_of_lt (cartanLatticeHaar_pos hq0 n k))
  have hcoeff_nn : 0 ≤ C_osc * (‖v₁‖ * ‖v₂‖) :=
    mul_nonneg hC (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  have hstep2 := mul_le_mul_of_nonneg_left hrpow_le hcoeff_nn
  linarith

/-- Continuous Archimedean Cartan-weighted matrix-coefficient integrand on $\mathbb{R}^r$. -/
noncomputable def archOscIntegrand {r : ℕ} {G H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (n : ℕ) (ωRad : (Fin r → ℝ) → ℂ)
    (ρ : G → H →ₗ[ℂ] H) (a : (Fin r → ℝ) → G) (v₁ v₂ : H) (u : Fin r → ℝ) : ℝ :=
  ‖ωRad u * star ⟪ρ (a u) v₁, v₂⟫_ℂ‖ * cartanJacobianEnv n u

/-- Nonnegativity of `archOscIntegrand` at every $u \in \mathbb{R}^r$. -/
theorem archOscIntegrand_nonneg {r : ℕ} {G H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (n : ℕ) (ωRad : (Fin r → ℝ) → ℂ)
    (ρ : G → H →ₗ[ℂ] H) (a : (Fin r → ℝ) → G) (v₁ v₂ : H) (u : Fin r → ℝ) :
    0 ≤ archOscIntegrand n ωRad ρ a v₁ v₂ u :=
  mul_nonneg (norm_nonneg _) (le_of_lt (cartanJacobianEnv_pos n u))

/-- Pointwise Archimedean stable-range domination of `archOscIntegrand` across `IsCartanPos`. -/
theorem archOscIntegrand_le_decay {r n m : ℕ} {G H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (C_osc : ℝ) (hrn : 2 * r ≤ n) (hmn : 2 * n ≤ m)
    {ωRad : (Fin r → ℝ) → ℂ}
    (hω : ∀ u : Fin r → ℝ, IsCartanPos u → ‖ωRad u‖ ≤ C_osc * oscDecayEnv m u)
    {ρ : G → H →ₗ[ℂ] H} (hρ : IsUnitaryAct ρ) (a : (Fin r → ℝ) → G) (v₁ v₂ : H)
    {u : Fin r → ℝ} (hu : IsCartanPos u) :
    archOscIntegrand n ωRad ρ a v₁ v₂ u ≤
      C_osc * ‖v₁‖ * ‖v₂‖ *
        Real.exp (-(2 + ((m - 2 * n : ℕ) : ℝ)) * ∑ i : Fin r, u i) := by
  have hC : 0 ≤ C_osc := by
    have h0 := hω 0 isCartanPos_zero
    rw [oscDecayEnv_zero, mul_one] at h0
    exact le_trans (norm_nonneg _) h0
  have hprod1 : ‖ωRad u * star ⟪ρ (a u) v₁, v₂⟫_ℂ‖ ≤
      (C_osc * oscDecayEnv m u) * (‖v₁‖ * ‖v₂‖) := by
    rw [norm_mul]
    exact mul_le_mul (hω u hu) (norm_star_matrixCoeff_le hρ (a u) v₁ v₂) (norm_nonneg _)
      (mul_nonneg hC (le_of_lt (oscDecayEnv_pos m u)))
  dsimp only [archOscIntegrand]
  have hstep1 := mul_le_mul_of_nonneg_right hprod1 (le_of_lt (cartanJacobianEnv_pos n u))
  have hcoeff_nn : 0 ≤ C_osc * (‖v₁‖ * ‖v₂‖) :=
    mul_nonneg hC (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  have hstep2 := mul_le_mul_of_nonneg_left (oscMulJacobian_le_margin hrn hmn hu) hcoeff_nn
  linarith

end UnitaryMatrixCoefficients

section LatticeSummabilityAndIntegrability

/-- Single-coordinate $p$-adic decay ratio $q^{-\gamma}$ for residue base $q$ and gap $\gamma$. -/
noncomputable def padicGeomRatio (q γ : ℝ) : ℝ := q ^ (-γ)

/-- Strict positivity $0 < q^{-\gamma}$ whenever $1 < q$. -/
theorem padicGeomRatio_pos {q : ℝ} (hq : 1 < q) (γ : ℝ) : 0 < padicGeomRatio q γ :=
  Real.rpow_pos_of_pos (lt_trans zero_lt_one hq) (-γ)

/-- Strict contraction $q^{-\gamma} < 1$ whenever $1 < q$ and $0 < \gamma$. -/
theorem padicGeomRatio_lt_one {q γ : ℝ} (hq : 1 < q) (hγ : 0 < γ) : padicGeomRatio q γ < 1 :=
  Real.rpow_lt_one_of_one_lt_of_neg hq (neg_lt_zero.mpr hγ)

/-- Strict positivity of the geometric denominator $1 - q^{-\gamma} > 0$ ($1 < q$, $0 < \gamma$). -/
theorem one_sub_padicGeomRatio_pos {q γ : ℝ} (hq : 1 < q) (hγ : 0 < γ) :
    0 < 1 - padicGeomRatio q γ := sub_pos.mpr (padicGeomRatio_lt_one hq hγ)

/-- Nonvanishing denominator guard $1 - q^{-\gamma} \neq 0$ for $1 < q$ and $0 < \gamma$. -/
theorem one_sub_padicGeomRatio_ne {q γ : ℝ} (hq : 1 < q) (hγ : 0 < γ) :
    1 - padicGeomRatio q γ ≠ 0 := ne_of_gt (one_sub_padicGeomRatio_pos hq hγ)

private theorem rpow_neg_mul_nat_eq_pow {q : ℝ} (hq0 : 0 ≤ q) (γ : ℝ) (k : ℕ) :
    q ^ (-γ * (k : ℝ)) = (padicGeomRatio q γ) ^ k := by
  dsimp only [padicGeomRatio]
  rw [Real.rpow_mul hq0, Real.rpow_natCast]

/-- Summability of $k \mapsto q^{-\gamma k}$ over $\mathbb{N}$ when $1 < q$ and $0 < \gamma$. -/
theorem summable_rpow_neg_nat {q γ : ℝ} (hq : 1 < q) (hγ : 0 < γ) :
    Summable (fun k : ℕ => q ^ (-γ * (k : ℝ))) := by
  rw [funext (rpow_neg_mul_nat_eq_pow (le_of_lt (lt_trans zero_lt_one hq)) γ)]
  exact (hasSum_geometric_of_lt_one (le_of_lt (padicGeomRatio_pos hq γ))
    (padicGeomRatio_lt_one hq hγ)).summable

/-- Exact closed-form geometric sum $\sum_{k=0}^\infty q^{-\gamma k} = (1 - q^{-\gamma})^{-1}$. -/
theorem tsum_rpow_neg_nat {q γ : ℝ} (hq : 1 < q) (hγ : 0 < γ) :
    (∑' k : ℕ, q ^ (-γ * (k : ℝ))) = (1 - padicGeomRatio q γ)⁻¹ := by
  rw [funext (rpow_neg_mul_nat_eq_pow (le_of_lt (lt_trans zero_lt_one hq)) γ)]
  exact (hasSum_geometric_of_lt_one (le_of_lt (padicGeomRatio_pos hq γ))
    (padicGeomRatio_lt_one hq hγ)).tsum_eq

private theorem rpow_neg_sum_eq_prod_pow {r : ℕ} {q : ℝ} (hq : 0 < q) (γ : ℝ)
    (k : Fin r → ℕ) :
    q ^ (-γ * ∑ i : Fin r, (k i : ℝ)) = ∏ i : Fin r, (padicGeomRatio q γ) ^ (k i) := by
  rw [Finset.mul_sum, rpow_sum_fin_eq_prod hq]
  exact Finset.prod_congr rfl fun i _ => rpow_neg_mul_nat_eq_pow (le_of_lt hq) γ (k i)

private theorem sum_prod_pow_box_le {r : ℕ} {b : ℝ} (hb0 : 0 ≤ b) (hb1 : b < 1) (N : ℕ) :
    (∑ k ∈ Fintype.piFinset (fun _ : Fin r => Finset.range N), ∏ i : Fin r, b ^ (k i)) ≤
      ((1 - b)⁻¹) ^ r := by
  rw [← Finset.sum_pow' (Finset.range N) (fun a : ℕ => b ^ a) r]
  have hgeom := hasSum_geometric_of_lt_one hb0 hb1
  have hpart_le : (∑ a ∈ Finset.range N, b ^ a) ≤ (1 - b)⁻¹ := by
    rw [← hgeom.tsum_eq]
    exact hgeom.summable.sum_le_tsum (Finset.range N) (fun a _ => pow_nonneg hb0 a)
  exact pow_le_pow_left₀ (Finset.sum_nonneg fun a _ => pow_nonneg hb0 a) hpart_le r

private theorem subset_piFinset_range {r : ℕ} (s : Finset (Fin r → ℕ)) :
    ∃ N : ℕ, s ⊆ Fintype.piFinset (fun _ : Fin r => Finset.range N) := by
  refine ⟨s.sup (fun k => Finset.univ.sup k) + 1, fun k hk => ?_⟩
  rw [Fintype.mem_piFinset]
  intro i
  rw [Finset.mem_range]
  have hi : k i ≤ Finset.univ.sup k := Finset.le_sup (f := k) (Finset.mem_univ i)
  have hs : Finset.univ.sup k ≤ s.sup (fun k' => Finset.univ.sup k') :=
    Finset.le_sup (f := fun k' : Fin r → ℕ => Finset.univ.sup k') hk
  omega

private theorem summable_prod_pow_fin {r : ℕ} {b : ℝ} (hb0 : 0 ≤ b) (hb1 : b < 1) :
    Summable (fun k : Fin r → ℕ => ∏ i : Fin r, b ^ (k i)) := by
  refine summable_of_sum_le (c := ((1 - b)⁻¹) ^ r)
    (fun k => Finset.prod_nonneg fun i _ => pow_nonneg hb0 (k i)) fun s => ?_
  rcases subset_piFinset_range s with ⟨N, hN⟩
  exact le_trans (Finset.sum_le_sum_of_subset_of_nonneg hN
    (fun k _ _ => Finset.prod_nonneg fun i _ => pow_nonneg hb0 (k i)))
    (sum_prod_pow_box_le hb0 hb1 N)

private theorem tsum_prod_pow_fin_eq {r : ℕ} {b : ℝ} (hb0 : 0 ≤ b) (hb1 : b < 1) :
    (∑' k : Fin r → ℕ, ∏ i : Fin r, b ^ (k i)) = ((1 - b)⁻¹) ^ r := by
  have hsumm := summable_prod_pow_fin (r := r) hb0 hb1
  have hupper : (∑' k : Fin r → ℕ, ∏ i : Fin r, b ^ (k i)) ≤ ((1 - b)⁻¹) ^ r := by
    refine le_of_tendsto' hsumm.hasSum fun s => ?_
    rcases subset_piFinset_range s with ⟨N, hN⟩
    exact le_trans (Finset.sum_le_sum_of_subset_of_nonneg hN
      (fun k _ _ => Finset.prod_nonneg fun i _ => pow_nonneg hb0 (k i)))
      (sum_prod_pow_box_le hb0 hb1 N)
  have htend := (hasSum_geometric_of_lt_one hb0 hb1).tendsto_sum_nat.pow r
  have hlower : ((1 - b)⁻¹) ^ r ≤ ∑' k : Fin r → ℕ, ∏ i : Fin r, b ^ (k i) := by
    refine le_of_tendsto' htend fun N => ?_
    rw [Finset.sum_pow' (Finset.range N) (fun a : ℕ => b ^ a) r]
    exact hsumm.sum_le_tsum (Fintype.piFinset (fun _ : Fin r => Finset.range N))
      (fun k _ => Finset.prod_nonneg fun i _ => pow_nonneg hb0 (k i))
  exact le_antisymm hupper hlower

/-- Multi-dimensional rank-$r$ lattice summability of $k \mapsto q^{-\gamma \sum_i k_i}$
over $\mathrm{Fin}\,r \to \mathbb{N}$ when $1 < q$ and $0 < \gamma$. -/
theorem summable_rpow_neg_lattice {r : ℕ} {q γ : ℝ} (hq : 1 < q) (hγ : 0 < γ) :
    Summable (fun k : Fin r → ℕ => q ^ (-γ * ∑ i : Fin r, (k i : ℝ))) := by
  rw [funext (rpow_neg_sum_eq_prod_pow (lt_trans zero_lt_one hq) γ)]
  exact summable_prod_pow_fin (le_of_lt (padicGeomRatio_pos hq γ)) (padicGeomRatio_lt_one hq hγ)

/-- Exact closed-form rank-$r$ lattice geometric series
$\sum_{k \in \mathbb{N}^r} q^{-\gamma \sum_{i=0}^{r-1} k_i} = (1 - q^{-\gamma})^{-r}$. -/
theorem tsum_rpow_neg_lattice {r : ℕ} {q γ : ℝ} (hq : 1 < q) (hγ : 0 < γ) :
    (∑' k : Fin r → ℕ, q ^ (-γ * ∑ i : Fin r, (k i : ℝ))) =
      ((1 - padicGeomRatio q γ)⁻¹) ^ r := by
  rw [funext (rpow_neg_sum_eq_prod_pow (lt_trans zero_lt_one hq) γ)]
  exact tsum_prod_pow_fin_eq (le_of_lt (padicGeomRatio_pos hq γ)) (padicGeomRatio_lt_one hq hγ)

/-- Closed-form $p$-adic Cartan convergence factor $M_q(r, n, m) = (1 - q^{-(2 + m - 2n)})^{-r}$. -/
noncomputable def padicCartanBound (q : ℝ) (r n m : ℕ) : ℝ :=
  ((1 - padicGeomRatio q (2 + (stableMargin n m : ℝ)))⁻¹) ^ r

/-- Strict positivity $0 < M_q(r, n, m)$ whenever $1 < q$ and $2n \le m$. -/
theorem padicCartanBound_pos {q : ℝ} (hq : 1 < q) (r : ℕ) {n m : ℕ} (hmn : 2 * n ≤ m) :
    0 < padicCartanBound q r n m :=
  let _ := hmn
  pow_pos (inv_pos.mpr (one_sub_padicGeomRatio_pos hq (by positivity))) r

/-- Exact evaluation of the stable-margin lattice series to `padicCartanBound q r n m`
($1 < q$, $2n \le m$). -/
theorem tsum_margin_eq_cartanBound {r n m : ℕ} {q : ℝ} (hq : 1 < q) (hmn : 2 * n ≤ m) :
    (∑' k : Fin r → ℕ, q ^ (-(2 + ((m - 2 * n : ℕ) : ℝ)) * ∑ i : Fin r, (k i : ℝ))) =
      padicCartanBound q r n m := by
  let _ := hmn
  rw [tsum_rpow_neg_lattice hq (by positivity : 0 < 2 + ((m - 2 * n : ℕ) : ℝ))]
  rfl

/-- J.-S. Li's stable-range $p$-adic Cartan lattice summability (Lemma 3.2 and Prop. 3.3):
for $1 < q$, $2r \le n$, `IsStableRange n m`, and arbitrary unitary $\rho$, `oscMatrixIntegrand`
is summable over $\mathrm{Fin}\,r \to \mathbb{N}$. -/
theorem summable_oscMatrixIntegrand {r n m : ℕ} {G H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {q C_osc : ℝ} (hq : 1 < q) (hrn : 2 * r ≤ n)
    (hs : IsStableRange n m) {ωCoeff : (Fin r → ℕ) → ℂ}
    (hω : ∀ k : Fin r → ℕ, ‖ωCoeff k‖ ≤ C_osc * q ^ (-(m : ℝ) * ∑ i : Fin r, (k i : ℝ)))
    {ρ : G → H →ₗ[ℂ] H} (hρ : IsUnitaryAct ρ) (a : (Fin r → ℕ) → G) (v₁ v₂ : H) :
    Summable (oscMatrixIntegrand q n ωCoeff ρ a v₁ v₂) :=
  Summable.of_nonneg_of_le
    (oscMatrixIntegrand_nonneg (le_of_lt (lt_trans zero_lt_one hq)) n ωCoeff ρ a v₁ v₂)
    (oscMatrixIntegrand_le_decay q C_osc hq hrn hs.2 hω hρ a v₁ v₂)
    ((summable_rpow_neg_lattice hq (by positivity)).mul_left (C_osc * ‖v₁‖ * ‖v₂‖))

/-- Total absolute $p$-adic Cartan pairing on $\mathbb{N}^r$. -/
noncomputable def padicCartanPairing {r : ℕ} {G H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (q : ℝ) (n : ℕ) (ωCoeff : (Fin r → ℕ) → ℂ)
    (ρ : G → H →ₗ[ℂ] H) (a : (Fin r → ℕ) → G) (v₁ v₂ : H) : ℝ :=
  ∑' k : Fin r → ℕ, oscMatrixIntegrand q n ωCoeff ρ a v₁ v₂ k

/-- Nonnegativity of `padicCartanPairing` when $q \ge 0$. -/
theorem padicCartanPairing_nonneg {r : ℕ} {G H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {q : ℝ} (hq : 0 ≤ q) (n : ℕ) (ωCoeff : (Fin r → ℕ) → ℂ)
    (ρ : G → H →ₗ[ℂ] H) (a : (Fin r → ℕ) → G) (v₁ v₂ : H) :
    0 ≤ padicCartanPairing q n ωCoeff ρ a v₁ v₂ :=
  tsum_nonneg (oscMatrixIntegrand_nonneg hq n ωCoeff ρ a v₁ v₂)

/-- Uniform stable-range bound for `padicCartanPairing` against an arbitrary unitary action:
`padicCartanPairing ≤ M_q(r, n, m) * C_osc * ‖v₁‖ * ‖v₂‖`. -/
theorem padicCartanPairing_le_bound {r n m : ℕ} {G H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {q C_osc : ℝ} (hq : 1 < q) (hrn : 2 * r ≤ n)
    (hs : IsStableRange n m) {ωCoeff : (Fin r → ℕ) → ℂ}
    (hω : ∀ k : Fin r → ℕ, ‖ωCoeff k‖ ≤ C_osc * q ^ (-(m : ℝ) * ∑ i : Fin r, (k i : ℝ)))
    {ρ : G → H →ₗ[ℂ] H} (hρ : IsUnitaryAct ρ) (a : (Fin r → ℕ) → G) (v₁ v₂ : H) :
    padicCartanPairing q n ωCoeff ρ a v₁ v₂ ≤
      padicCartanBound q r n m * C_osc * ‖v₁‖ * ‖v₂‖ := by
  have hsumm := summable_oscMatrixIntegrand hq hrn hs hω hρ a v₁ v₂
  have hmaj : Summable (fun k : Fin r → ℕ =>
      (C_osc * ‖v₁‖ * ‖v₂‖) *
        q ^ (-(2 + ((m - 2 * n : ℕ) : ℝ)) * ∑ i : Fin r, (k i : ℝ))) :=
    (summable_rpow_neg_lattice hq (by positivity)).mul_left (C_osc * ‖v₁‖ * ‖v₂‖)
  have hle := hsumm.tsum_le_tsum
    (oscMatrixIntegrand_le_decay q C_osc hq hrn hs.2 hω hρ a v₁ v₂) hmaj
  dsimp only [padicCartanPairing]
  rw [tsum_mul_left, tsum_margin_eq_cartanBound hq hs.2] at hle
  linarith

/-- Complex sesquilinear $p$-adic Cartan theta pairing on $\mathcal{H} \times \mathcal{H}$. -/
noncomputable def padicThetaPairing {r : ℕ} {G H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (q : ℝ) (n : ℕ) (ωCoeff : (Fin r → ℕ) → ℂ)
    (ρ : G → H →ₗ[ℂ] H) (a : (Fin r → ℕ) → G) (v₁ v₂ : H) : ℂ :=
  ∑' k : Fin r → ℕ, (ωCoeff k * star ⟪ρ (a k) v₁, v₂⟫_ℂ) * (cartanLatticeHaar q n k : ℂ)

private theorem norm_padicTheta_term {r : ℕ} {G H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {q : ℝ} (hq0 : 0 ≤ q) (n : ℕ) (ωCoeff : (Fin r → ℕ) → ℂ)
    (ρ : G → H →ₗ[ℂ] H) (a : (Fin r → ℕ) → G) (v₁ v₂ : H) (k : Fin r → ℕ) :
    ‖(ωCoeff k * star ⟪ρ (a k) v₁, v₂⟫_ℂ) * (cartanLatticeHaar q n k : ℂ)‖ =
      oscMatrixIntegrand q n ωCoeff ρ a v₁ v₂ k := by
  dsimp only [oscMatrixIntegrand, cartanLatticeHaar]
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hq0 _)]

/-- Complex summability of the signed $p$-adic Cartan series in the strict stable range. -/
theorem summable_padicThetaSeries {r n m : ℕ} {G H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {q C_osc : ℝ} (hq : 1 < q) (hrn : 2 * r ≤ n)
    (hs : IsStableRange n m) {ωCoeff : (Fin r → ℕ) → ℂ}
    (hω : ∀ k : Fin r → ℕ, ‖ωCoeff k‖ ≤ C_osc * q ^ (-(m : ℝ) * ∑ i : Fin r, (k i : ℝ)))
    {ρ : G → H →ₗ[ℂ] H} (hρ : IsUnitaryAct ρ) (a : (Fin r → ℕ) → G) (v₁ v₂ : H) :
    Summable (fun k : Fin r → ℕ =>
      (ωCoeff k * star ⟪ρ (a k) v₁, v₂⟫_ℂ) * (cartanLatticeHaar q n k : ℂ)) := by
  refine Summable.of_norm ?_
  rw [funext (norm_padicTheta_term (le_of_lt (lt_trans zero_lt_one hq)) n ωCoeff ρ a v₁ v₂)]
  exact summable_oscMatrixIntegrand hq hrn hs hω hρ a v₁ v₂

/-- Boundedness of the complex $p$-adic theta pairing:
$\|I_v(v_1, v_2)\| \le M_q(r, n, m) \, C_{\mathrm{osc}} \, \|v_1\| \, \|v_2\|$. -/
theorem norm_padicThetaPairing_le {r n m : ℕ} {G H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {q C_osc : ℝ} (hq : 1 < q) (hrn : 2 * r ≤ n)
    (hs : IsStableRange n m) {ωCoeff : (Fin r → ℕ) → ℂ}
    (hω : ∀ k : Fin r → ℕ, ‖ωCoeff k‖ ≤ C_osc * q ^ (-(m : ℝ) * ∑ i : Fin r, (k i : ℝ)))
    {ρ : G → H →ₗ[ℂ] H} (hρ : IsUnitaryAct ρ) (a : (Fin r → ℕ) → G) (v₁ v₂ : H) :
    ‖padicThetaPairing q n ωCoeff ρ a v₁ v₂‖ ≤
      padicCartanBound q r n m * C_osc * ‖v₁‖ * ‖v₂‖ := by
  have hq0 : 0 ≤ q := le_of_lt (lt_trans zero_lt_one hq)
  have hnorm_sum : Summable (fun k : Fin r → ℕ =>
      ‖(ωCoeff k * star ⟪ρ (a k) v₁, v₂⟫_ℂ) * (cartanLatticeHaar q n k : ℂ)‖) := by
    rw [funext (norm_padicTheta_term hq0 n ωCoeff ρ a v₁ v₂)]
    exact summable_oscMatrixIntegrand hq hrn hs hω hρ a v₁ v₂
  have h1 := norm_tsum_le_tsum_norm hnorm_sum
  rw [funext (norm_padicTheta_term hq0 n ωCoeff ρ a v₁ v₂)] at h1
  exact le_trans h1 (padicCartanPairing_le_bound hq hrn hs hω hρ a v₁ v₂)

/-- Complex linearity of `padicThetaPairing` in $v_1$ and conjugate-linearity in $v_2$ for
convergent stable-range pairings. -/
theorem padicThetaPairing_smul {r n m : ℕ} {G H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {q C_osc : ℝ} (hq : 1 < q) (hrn : 2 * r ≤ n)
    (hs : IsStableRange n m) {ωCoeff : (Fin r → ℕ) → ℂ}
    (hω : ∀ k : Fin r → ℕ, ‖ωCoeff k‖ ≤ C_osc * q ^ (-(m : ℝ) * ∑ i : Fin r, (k i : ℝ)))
    {ρ : G → H →ₗ[ℂ] H} (hρ : IsUnitaryAct ρ) (a : (Fin r → ℕ) → G) (c : ℂ) (v₁ v₂ : H) :
    padicThetaPairing q n ωCoeff ρ a (c • v₁) v₂ =
        c * padicThetaPairing q n ωCoeff ρ a v₁ v₂ ∧
      padicThetaPairing q n ωCoeff ρ a v₁ (c • v₂) =
        star c * padicThetaPairing q n ωCoeff ρ a v₁ v₂ := by
  let _ := summable_padicThetaSeries hq hrn hs hω hρ a v₁ v₂
  refine ⟨?_, ?_⟩
  · dsimp only [padicThetaPairing]
    rw [← tsum_mul_left]
    refine tsum_congr fun k => ?_
    rw [map_smul, inner_smul_left]
    simp only [Complex.star_def, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply]
    ring
  · dsimp only [padicThetaPairing]
    rw [← tsum_mul_left]
    refine tsum_congr fun k => ?_
    rw [inner_smul_right, star_mul']
    ring

/-- Sesquilinear Lipschitz continuity of `padicThetaPairing` on $\mathcal{H} \times \mathcal{H}$
in the strict stable range (J.-S. Li 1989, Proposition 3.3). -/
theorem padicThetaPairing_lipschitz {r n m : ℕ} {G H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {q C_osc : ℝ} (hq : 1 < q) (hrn : 2 * r ≤ n)
    (hs : IsStableRange n m) {ωCoeff : (Fin r → ℕ) → ℂ}
    (hω : ∀ k : Fin r → ℕ, ‖ωCoeff k‖ ≤ C_osc * q ^ (-(m : ℝ) * ∑ i : Fin r, (k i : ℝ)))
    {ρ : G → H →ₗ[ℂ] H} (hρ : IsUnitaryAct ρ) (a : (Fin r → ℕ) → G)
    (v₁ v₂ w₁ w₂ : H) :
    ‖padicThetaPairing q n ωCoeff ρ a v₁ v₂ - padicThetaPairing q n ωCoeff ρ a w₁ w₂‖ ≤
      padicCartanBound q r n m * C_osc * (‖v₁ - w₁‖ * ‖v₂‖ + ‖w₁‖ * ‖v₂ - w₂‖) := by
  have hs_vv := summable_padicThetaSeries hq hrn hs hω hρ a v₁ v₂
  have hs_ww := summable_padicThetaSeries hq hrn hs hω hρ a w₁ w₂
  have hs_dv := summable_padicThetaSeries hq hrn hs hω hρ a (v₁ - w₁) v₂
  have hs_wd := summable_padicThetaSeries hq hrn hs hω hρ a w₁ (v₂ - w₂)
  have hdecomp : padicThetaPairing q n ωCoeff ρ a v₁ v₂ -
      padicThetaPairing q n ωCoeff ρ a w₁ w₂ =
        padicThetaPairing q n ωCoeff ρ a (v₁ - w₁) v₂ +
          padicThetaPairing q n ωCoeff ρ a w₁ (v₂ - w₂) := by
    dsimp only [padicThetaPairing]
    rw [← hs_vv.tsum_sub hs_ww, ← hs_dv.tsum_add hs_wd]
    refine tsum_congr fun k => ?_
    rw [map_sub, inner_sub_left, inner_sub_right, star_sub, star_sub]
    ring
  rw [hdecomp]
  have hb1 := norm_padicThetaPairing_le hq hrn hs hω hρ a (v₁ - w₁) v₂
  have hb2 := norm_padicThetaPairing_le hq hrn hs hω hρ a w₁ (v₂ - w₂)
  have htri := norm_add_le (padicThetaPairing q n ωCoeff ρ a (v₁ - w₁) v₂)
    (padicThetaPairing q n ωCoeff ρ a w₁ (v₂ - w₂))
  linarith

/-- Uniform Archimedean exponential radial bound $1 / \mu$ for decay rate $\mu > 0$. -/
noncomputable def archRadialBound (μ : ℝ) : ℝ := 1 / μ

/-- Strict positivity $0 < 1 / \mu$ when $0 < \mu$. -/
theorem archRadialBound_pos {μ : ℝ} (hμ : 0 < μ) : 0 < archRadialBound μ := one_div_pos.mpr hμ

/-- Exact finite-horizon Riemann / Bochner integral $\int_0^T \exp(-\mu t)\,dt =
(1 - \exp(-\mu T)) / \mu$ for every $T \in \mathbb{R}$ and $0 < \mu$. -/
theorem integral_exp_neg_mul_eq {μ : ℝ} (hμ : 0 < μ) (T : ℝ) :
    (∫ t in (0 : ℝ)..T, Real.exp (-μ * t)) = (1 - Real.exp (-μ * T)) / μ := by
  have hne : μ ≠ 0 := ne_of_gt hμ
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) T,
      HasDerivAt (fun x : ℝ => -Real.exp (-μ * x) / μ) (Real.exp (-μ * t)) t := by
    intro t _
    have hd1 : HasDerivAt (fun x : ℝ => -μ * x) (-μ) t := by
      simpa using (hasDerivAt_id t).const_mul (-μ)
    have hd3 := hd1.exp.neg.div_const μ
    have hval : -(Real.exp (-μ * t) * (-μ)) / μ = Real.exp (-μ * t) := by field_simp [hne]
    rwa [hval] at hd3
  have hint : IntervalIntegrable (fun t : ℝ => Real.exp (-μ * t)) MeasureTheory.volume 0 T :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 T
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp only [mul_zero, Real.exp_zero]
  ring

/-- Uniform horizon-independent upper bound $\int_0^T \exp(-\mu t)\,dt \le 1 / \mu$ ($0 < \mu$). -/
theorem integral_exp_neg_mul_le {μ : ℝ} (hμ : 0 < μ) (T : ℝ) :
    (∫ t in (0 : ℝ)..T, Real.exp (-μ * t)) ≤ archRadialBound μ := by
  rw [integral_exp_neg_mul_eq hμ T]
  dsimp only [archRadialBound]
  have hexp : 0 < Real.exp (-μ * T) := Real.exp_pos (-μ * T)
  exact div_le_div_of_nonneg_right (by linarith) (le_of_lt hμ)

/-- Finite-horizon complex Archimedean Cartan radial pairing along the diagonal chamber ray
$t \mapsto (t, \dots, t) \in \mathfrak{a}^+$ over $[0, T]$. -/
noncomputable def archThetaRayIntegral {G H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (r n : ℕ) (ωRay : ℝ → ℂ) (ρ : G → H →ₗ[ℂ] H)
    (a : ℝ → G) (v₁ v₂ : H) (T : ℝ) : ℂ :=
  ∫ t in (0 : ℝ)..T,
    (ωRay t * star ⟪ρ (a t) v₁, v₂⟫_ℂ) * (cartanJacobianEnv n (fun _ : Fin r => t) : ℂ)

/-- Uniform horizon-independent bound on `archThetaRayIntegral` in the strict stable range
($1 \le r$, $2r \le n$, $2n \le m$, $T \ge 0$). -/
theorem norm_archThetaRayIntegral_le {r n m : ℕ} {G H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {C_osc T : ℝ} (hr : 1 ≤ r) (hrn : 2 * r ≤ n)
    (hs : IsStableRange n m) (hT : 0 ≤ T) {ωRay : ℝ → ℂ}
    (hω : ∀ t : ℝ, 0 ≤ t → ‖ωRay t‖ ≤ C_osc * oscDecayEnv m (fun _ : Fin r => t))
    {ρ : G → H →ₗ[ℂ] H} (hρ : IsUnitaryAct ρ) (a : ℝ → G) (v₁ v₂ : H) :
    ‖archThetaRayIntegral r n ωRay ρ a v₁ v₂ T‖ ≤
      archRadialBound ((r : ℝ) * (2 + (stableMargin n m : ℝ))) * C_osc * ‖v₁‖ * ‖v₂‖ := by
  let μ : ℝ := (r : ℝ) * (2 + (stableMargin n m : ℝ))
  have hμ : 0 < μ := mul_pos (Nat.cast_pos.mpr hr) (by positivity)
  have hC : 0 ≤ C_osc := by
    have h0 := hω 0 le_rfl
    have hz : (fun _ : Fin r => (0 : ℝ)) = 0 := rfl
    rw [hz, oscDecayEnv_zero, mul_one] at h0
    exact le_trans (norm_nonneg _) h0
  have hint_maj : IntervalIntegrable
      (fun t : ℝ => (C_osc * ‖v₁‖ * ‖v₂‖) * Real.exp (-μ * t)) MeasureTheory.volume 0 T :=
    (continuous_const.mul (Real.continuous_exp.comp
      (continuous_const.mul continuous_id))).intervalIntegrable 0 T
  have hae : ∀ᵐ (t : ℝ) ∂MeasureTheory.volume, t ∈ Set.Ioc (0 : ℝ) T →
      ‖(ωRay t * star ⟪ρ (a t) v₁, v₂⟫_ℂ) * (cartanJacobianEnv n (fun _ : Fin r => t) : ℂ)‖ ≤
        (C_osc * ‖v₁‖ * ‖v₂‖) * Real.exp (-μ * t) := by
    refine Filter.Eventually.of_forall fun t ht => ?_
    have ht0 : 0 ≤ t := le_of_lt ht.1
    rw [norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (le_of_lt (cartanJacobianEnv_pos n (fun _ : Fin r => t)))]
    have hprod1 : ‖ωRay t * star ⟪ρ (a t) v₁, v₂⟫_ℂ‖ ≤
        (C_osc * oscDecayEnv m (fun _ : Fin r => t)) * (‖v₁‖ * ‖v₂‖) := by
      rw [norm_mul]
      exact mul_le_mul (hω t ht0) (norm_star_matrixCoeff_le hρ (a t) v₁ v₂) (norm_nonneg _)
        (mul_nonneg hC (le_of_lt (oscDecayEnv_pos m _)))
    have hmargin := oscMulJacobian_le_margin hrn hs.2 (isCartanPos_const (r := r) ht0)
    have hray_sum : -(2 + ((m - 2 * n : ℕ) : ℝ)) * (∑ _i : Fin r, t) = -μ * t := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      dsimp only [μ, stableMargin]
      ring
    rw [hray_sum] at hmargin
    have hstep1 := mul_le_mul_of_nonneg_right hprod1
      (le_of_lt (cartanJacobianEnv_pos n (fun _ : Fin r => t)))
    have hcoeff_nn : 0 ≤ C_osc * (‖v₁‖ * ‖v₂‖) :=
      mul_nonneg hC (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    have hstep2 := mul_le_mul_of_nonneg_left hmargin hcoeff_nn
    linarith
  have hnorm_int := intervalIntegral.norm_integral_le_of_norm_le hT hae hint_maj
  rw [intervalIntegral.integral_const_mul] at hnorm_int
  have hcoeff_nn : 0 ≤ C_osc * ‖v₁‖ * ‖v₂‖ :=
    mul_nonneg (mul_nonneg hC (norm_nonneg _)) (norm_nonneg _)
  have hub := mul_le_mul_of_nonneg_left (integral_exp_neg_mul_le hμ T) hcoeff_nn
  dsimp only [archThetaRayIntegral]
  linarith

/-- Sesquilinear Lipschitz continuity of `archThetaRayIntegral` uniformly across all horizons
$T \ge 0$ in the strict stable range for strongly continuous $\omega_{\mathrm{ray}}$ and $\rho$. -/
theorem archThetaRay_lipschitz {r n m : ℕ} {G H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {C_osc T : ℝ} (hr : 1 ≤ r) (hrn : 2 * r ≤ n)
    (hs : IsStableRange n m) (hT : 0 ≤ T) {ωRay : ℝ → ℂ} (hcont_ω : Continuous ωRay)
    (hω : ∀ t : ℝ, 0 ≤ t → ‖ωRay t‖ ≤ C_osc * oscDecayEnv m (fun _ : Fin r => t))
    {ρ : G → H →ₗ[ℂ] H} (hρ : IsUnitaryAct ρ) (a : ℝ → G)
    (hcont_ρ : ∀ v : H, Continuous (fun t : ℝ => ρ (a t) v)) (v₁ v₂ w₁ w₂ : H) :
    ‖archThetaRayIntegral r n ωRay ρ a v₁ v₂ T - archThetaRayIntegral r n ωRay ρ a w₁ w₂ T‖ ≤
      archRadialBound ((r : ℝ) * (2 + (stableMargin n m : ℝ))) * C_osc *
        (‖v₁ - w₁‖ * ‖v₂‖ + ‖w₁‖ * ‖v₂ - w₂‖) := by
  have hcont_jac : Continuous (fun t : ℝ => (cartanJacobianEnv n (fun _ : Fin r => t) : ℂ)) := by
    have hfun : (fun t : ℝ => cartanJacobianEnv n (fun _ : Fin r => t)) =
        fun t : ℝ => Real.exp ((∑ i : Fin r, (cartanRootCoeff n i : ℝ)) * t) := by
      ext t
      dsimp only [cartanJacobianEnv]
      rw [Finset.sum_mul]
    rw [show (fun t : ℝ => (cartanJacobianEnv n (fun _ : Fin r => t) : ℂ)) =
        Complex.ofReal ∘ fun t : ℝ => cartanJacobianEnv n (fun _ : Fin r => t) from rfl, hfun]
    exact Complex.continuous_ofReal.comp
      (Real.continuous_exp.comp (continuous_const.mul continuous_id))
  have hint_term : ∀ x y : H, IntervalIntegrable
      (fun t : ℝ => (ωRay t * star ⟪ρ (a t) x, y⟫_ℂ) *
        (cartanJacobianEnv n (fun _ : Fin r => t) : ℂ)) MeasureTheory.volume 0 T := fun x y =>
    ((hcont_ω.mul (continuous_star.comp ((hcont_ρ x).inner continuous_const))).mul
      hcont_jac).intervalIntegrable 0 T
  have hdecomp : archThetaRayIntegral r n ωRay ρ a v₁ v₂ T -
      archThetaRayIntegral r n ωRay ρ a w₁ w₂ T =
        archThetaRayIntegral r n ωRay ρ a (v₁ - w₁) v₂ T +
          archThetaRayIntegral r n ωRay ρ a w₁ (v₂ - w₂) T := by
    dsimp only [archThetaRayIntegral]
    rw [← intervalIntegral.integral_sub (hint_term v₁ v₂) (hint_term w₁ w₂)]
    rw [← intervalIntegral.integral_add (hint_term (v₁ - w₁) v₂) (hint_term w₁ (v₂ - w₂))]
    refine intervalIntegral.integral_congr fun t _ => ?_
    rw [map_sub, inner_sub_left, inner_sub_right, star_sub, star_sub]
    ring
  rw [hdecomp]
  have hb1 := norm_archThetaRayIntegral_le hr hrn hs hT hω hρ a (v₁ - w₁) v₂
  have hb2 := norm_archThetaRayIntegral_le hr hrn hs hT hω hρ a w₁ (v₂ - w₂)
  have htri := norm_add_le (archThetaRayIntegral r n ωRay ρ a (v₁ - w₁) v₂ T)
    (archThetaRayIntegral r n ωRay ρ a w₁ (v₂ - w₂) T)
  linarith

end LatticeSummabilityAndIntegrability

section GroundProducersAndSharpness

/-- Pure-data configuration `(hermDim, wittRank, skewDim, resBase)` for a local unitary dual pair
$(U(V_v), U(W_v))$ over a non-archimedean local field of residue cardinality `resBase`. -/
structure OscillatorPairCfg where
  /-- Dimension $n = \dim_{E_v} V_v$ of the Hermitian space. -/
  hermDim : ℕ
  /-- Maximal isotropic Witt split rank $r$ of $V_v$. -/
  wittRank : ℕ
  /-- Dimension $m = \dim_{E_v} W_v$ of the target skew-Hermitian space. -/
  skewDim : ℕ
  /-- Residue field cardinality $q_v \ge 2$ of the local field. -/
  resBase : ℕ

/-- Admissibility of an `OscillatorPairCfg`: `IsWittSplitRank`, `IsStableRange`, `2 ≤ resBase`. -/
def IsAdmissiblePairCfg (cfg : OscillatorPairCfg) : Prop :=
  IsWittSplitRank cfg.wittRank cfg.hermDim ∧ IsStableRange cfg.hermDim cfg.skewDim ∧
    2 ≤ cfg.resBase

/-- Closed-form $p$-adic Cartan convergence factor attached to an `OscillatorPairCfg`. -/
noncomputable def cfgCartanBound (cfg : OscillatorPairCfg) : ℝ :=
  padicCartanBound (cfg.resBase : ℝ) cfg.wittRank cfg.hermDim cfg.skewDim

/-- Every admissible `OscillatorPairCfg` has strictly positive Cartan convergence bound. -/
theorem cfgCartanBound_pos {cfg : OscillatorPairCfg} (hcfg : IsAdmissiblePairCfg cfg) :
    0 < cfgCartanBound cfg := by
  have hb : 2 ≤ cfg.resBase := hcfg.2.2
  have hq : (1 : ℝ) < (cfg.resBase : ℝ) := by exact_mod_cast (by omega : 1 < cfg.resBase)
  exact padicCartanBound_pos hq cfg.wittRank hcfg.2.1.2

/-- Ground configuration for split rank-$1$ $U(1, 1) \times U(4)$ ($n = 2, r = 1, m = 4, q = 3$). -/
def splitU11U4Cfg : OscillatorPairCfg :=
  { hermDim := 2, wittRank := 1, skewDim := 4, resBase := 3 }

/-- Admissibility of `splitU11U4Cfg`. -/
theorem splitU11U4Cfg_admissible : IsAdmissiblePairCfg splitU11U4Cfg := by
  dsimp only [IsAdmissiblePairCfg, splitU11U4Cfg, IsWittSplitRank, IsStableRange]
  omega

/-- Exact invariants of `splitU11U4Cfg`, including $M_3(1, 2, 4) = 9 / 8$. -/
theorem splitU11U4Cfg_invariants :
    splitU11U4Cfg.hermDim = 2 ∧ splitU11U4Cfg.wittRank = 1 ∧
      stableMargin splitU11U4Cfg.hermDim splitU11U4Cfg.skewDim = 0 ∧
      cfgCartanBound splitU11U4Cfg = 9 / 8 := by
  refine ⟨rfl, rfl, rfl, ?_⟩
  dsimp only [cfgCartanBound, splitU11U4Cfg, padicCartanBound, padicGeomRatio, stableMargin]
  norm_num

/-- Ground configuration for split rank-$2$ $U(2, 2) \times U(9)$ ($n = 4, r = 2, m = 9, q = 5$). -/
def splitU22U9Cfg : OscillatorPairCfg :=
  { hermDim := 4, wittRank := 2, skewDim := 9, resBase := 5 }

/-- Admissibility of `splitU22U9Cfg`. -/
theorem splitU22U9Cfg_admissible : IsAdmissiblePairCfg splitU22U9Cfg := by
  dsimp only [IsAdmissiblePairCfg, splitU22U9Cfg, IsWittSplitRank, IsStableRange]
  omega

/-- Exact invariants of `splitU22U9Cfg`, including `stableMargin = 1`, `siegelUnipotentDim = 8`,
and $M_5(2, 4, 9) = (125 / 124)^2$. -/
theorem splitU22U9Cfg_invariants :
    anisotropicDim splitU22U9Cfg.wittRank splitU22U9Cfg.hermDim = 0 ∧
      stableMargin splitU22U9Cfg.hermDim splitU22U9Cfg.skewDim = 1 ∧
      siegelUnipotentDim splitU22U9Cfg.wittRank splitU22U9Cfg.hermDim = 8 ∧
      cfgCartanBound splitU22U9Cfg = (125 / 124) ^ 2 := by
  refine ⟨rfl, rfl, rfl, ?_⟩
  dsimp only [cfgCartanBound, splitU22U9Cfg, padicCartanBound, padicGeomRatio, stableMargin]
  norm_num

/-- Ground configuration for quasi-split $U(2, 1) \times U(6)$ ($n = 3, r = 1, m = 6, q = 2$). -/
def quasiSplitU21U6Cfg : OscillatorPairCfg :=
  { hermDim := 3, wittRank := 1, skewDim := 6, resBase := 2 }

/-- Admissibility and exact invariants of `quasiSplitU21U6Cfg`, including `anisotropicDim = 1`
and $M_2(1, 3, 6) = 4 / 3$. -/
theorem quasiSplitU21U6Cfg_props :
    IsAdmissiblePairCfg quasiSplitU21U6Cfg ∧
      anisotropicDim quasiSplitU21U6Cfg.wittRank quasiSplitU21U6Cfg.hermDim = 1 ∧
      stableMargin quasiSplitU21U6Cfg.hermDim quasiSplitU21U6Cfg.skewDim = 0 ∧
      cfgCartanBound quasiSplitU21U6Cfg = 4 / 3 := by
  refine ⟨?_, rfl, rfl, ?_⟩
  · dsimp only [IsAdmissiblePairCfg, quasiSplitU21U6Cfg, IsWittSplitRank, IsStableRange]
    omega
  · dsimp only [cfgCartanBound, quasiSplitU21U6Cfg, padicCartanBound, padicGeomRatio, stableMargin]
    norm_num

/-- Concrete strictly ordered Cartan chamber vector $(2, 1) \in \mathbb{R}^2$. -/
def sampleChamber2 : Fin 2 → ℝ := ![2, 1]

/-- Verification that `sampleChamber2` belongs to `IsOrderedChamber` and `IsCartanPos`. -/
theorem isOrderedChamber_sample2 :
    IsOrderedChamber sampleChamber2 ∧ IsCartanPos sampleChamber2 ∧
      sampleChamber2 0 = 2 ∧ sampleChamber2 1 = 1 := by
  have hpos : IsCartanPos sampleChamber2 := by
    intro i
    fin_cases i
    · dsimp only [sampleChamber2]
      norm_num
    · dsimp only [sampleChamber2]
      norm_num
  have hanti : Antitone sampleChamber2 := by
    intro i j hij
    fin_cases i
    · fin_cases j
      · exact le_rfl
      · dsimp only [sampleChamber2]
        norm_num
    · fin_cases j
      · exact absurd hij (by decide)
      · exact le_rfl
  exact ⟨⟨hpos, hanti⟩, hpos, rfl, rfl⟩

/-- Concrete Witt split-rank and strict stable-range inhabitants for $U(1, 1) \times U(4)$ and
$U(2, 2) \times U(9)$. -/
theorem unitGroundPredicates :
    IsWittSplitRank 1 2 ∧ IsWittSplitRank 2 4 ∧ IsStableRange 2 4 ∧ IsStableRange 4 9 := by
  dsimp only [IsWittSplitRank, IsStableRange]
  omega

/-- Sharpness of the stable-range threshold at $n = 2$, $m = 2 = 2n - 2$: `IsStableRange 2 2`
fails, $c_2(0) = 2 = m$, $\exp(-2u + 2u) = 1$, and partial Cartan sums equal $N$. -/
theorem belowStable_u11_u2_gap_zero {r : ℕ} (hr : 1 ≤ r) (u : ℝ) (N : ℕ) :
    ¬ IsStableRange 2 2 ∧ cartanRootCoeff 2 ⟨0, hr⟩ = 2 ∧
      Real.exp (-(2 : ℝ) * u + (2 : ℝ) * u) = 1 ∧ (∑ _k ∈ Finset.range N, (1 : ℝ)) = (N : ℝ) := by
  refine ⟨?_, rfl, ?_, by simp⟩
  · dsimp only [IsStableRange]
    omega
  · have hz : -(2 : ℝ) * u + (2 : ℝ) * u = 0 := by ring
    rw [hz, Real.exp_zero]

private theorem not_summable_const_one_nat : ¬ Summable (fun _ : ℕ => (1 : ℝ)) := by
  intro hs
  have hle : (1 : ℝ) ≤ 0 := ge_of_tendsto' hs.tendsto_atTop_zero fun _ => le_rfl
  linarith

/-- Sharpness of the stable-range hypothesis for temperedness-free convergence: below stable range
at $m = 2n - 2$, the constant unit Cartan series on $\mathbb{N}$ diverges, and at $n = 4$, $r = 2$,
$m = 6 = 2n - 2$ ($1 < q$) `oscMatrixIntegrand` against the identity unitary action diverges. -/
theorem not_summable_below_stable {q : ℝ} (hq : 1 < q) :
    ¬ Summable (fun _ : ℕ => (1 : ℝ)) ∧
      ¬ Summable (oscMatrixIntegrand q 4
        (fun k : Fin 2 → ℕ => ((q ^ (-(6 : ℝ) * ∑ i : Fin 2, (k i : ℝ)) : ℝ) : ℂ))
        (fun _ : ℕ => (LinearMap.id : ℂ →ₗ[ℂ] ℂ)) (fun k => k 0) (1 : ℂ) (1 : ℂ)) := by
  refine ⟨not_summable_const_one_nat, fun hs => ?_⟩
  have hq0 : 0 < q := lt_trans zero_lt_one hq
  let ray : ℕ → (Fin 2 → ℕ) := fun j => ![j, 0]
  have hray_sum := hs.comp_injective (fun a b hab => congrFun hab 0 : Function.Injective ray)
  have hray_eq : (oscMatrixIntegrand q 4
      (fun k : Fin 2 → ℕ => ((q ^ (-(6 : ℝ) * ∑ i : Fin 2, (k i : ℝ)) : ℝ) : ℂ))
      (fun _ : ℕ => (LinearMap.id : ℂ →ₗ[ℂ] ℂ)) (fun k => k 0) (1 : ℂ) (1 : ℂ) ∘ ray) =
      fun _ : ℕ => (1 : ℝ) := by
    ext j
    dsimp only [Function.comp_apply, oscMatrixIntegrand, cartanLatticeHaar, ray]
    rw [Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Nat.cast_zero, add_zero, mul_zero,
      LinearMap.id_apply, RCLike.inner_apply, map_one, mul_one, star_one, Complex.norm_real,
      Real.norm_of_nonneg (le_of_lt (Real.rpow_pos_of_pos hq0 _))]
    have hc0 : (cartanRootCoeff 4 (0 : Fin 2) : ℝ) = 6 := by
      dsimp only [cartanRootCoeff]
      norm_num
    rw [hc0, ← Real.rpow_add hq0]
    have hz : -(6 : ℝ) * (j : ℝ) + 6 * (j : ℝ) = 0 := by ring
    rw [hz, Real.rpow_zero]
  rw [hray_eq] at hray_sum
  exact not_summable_const_one_nat hray_sum

/-- Sharpness of $1 < q$: at base $q = 1$, both $1^{-m j} = 1$ and `cartanLatticeHaar 1 n k = 1`
fail to decay even when `IsStableRange n m` holds. -/
theorem base_one_no_decay {r : ℕ} (n m : ℕ) (j : ℕ) (k : Fin r → ℕ) :
    (1 : ℝ) ^ (-(m : ℝ) * (j : ℝ)) = 1 ∧ cartanLatticeHaar 1 n k = 1 :=
  ⟨Real.one_rpow _, Real.one_rpow _⟩

/-- Failure of lattice summability at base $q = 1$ inside strict stable range ($n = 4, m = 8$). -/
theorem not_summable_base_one :
    IsStableRange 4 8 ∧ ¬ Summable (fun j : ℕ => (1 : ℝ) ^ (-(8 : ℝ) * (j : ℝ))) ∧
      ¬ Summable (oscMatrixIntegrand 1 4 (fun _ : Fin 2 → ℕ => (1 : ℂ))
        (fun _ : ℕ => (LinearMap.id : ℂ →ₗ[ℂ] ℂ)) (fun k => k 0) (1 : ℂ) (1 : ℂ)) := by
  have hs48 : IsStableRange 4 8 := by
    dsimp only [IsStableRange]
    omega
  have hnot_1d : ¬ Summable (fun j : ℕ => (1 : ℝ) ^ (-(8 : ℝ) * (j : ℝ))) := by
    simp only [Real.one_rpow]
    exact not_summable_const_one_nat
  refine ⟨hs48, hnot_1d, fun hs => ?_⟩
  let ray : ℕ → (Fin 2 → ℕ) := fun j => ![j, 0]
  have hsub := hs.comp_injective (fun a b hab => congrFun hab 0 : Function.Injective ray)
  have heq : (oscMatrixIntegrand 1 4 (fun _ : Fin 2 → ℕ => (1 : ℂ))
      (fun _ : ℕ => (LinearMap.id : ℂ →ₗ[ℂ] ℂ)) (fun k => k 0) (1 : ℂ) (1 : ℂ) ∘ ray) =
      fun _ : ℕ => (1 : ℝ) := by
    ext j
    simp [oscMatrixIntegrand, cartanLatticeHaar]
  rw [heq] at hsub
  exact not_summable_const_one_nat hsub

/-- Concrete unimodular non-unitary hyperbolic scaling action $k \mapsto \mathrm{diag}(2^k, 2^{-k})$
on $\mathbb{C}^2 = \mathrm{EuclideanSpace}\,\mathbb{C}\,(\mathrm{Fin}\,2)$. -/
noncomputable def hyperbolicScaleAct (k : ℕ) :
    EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2) where
  toFun v := WithLp.toLp 2 (fun i : Fin 2 =>
    if i = 0 then (2 : ℂ) ^ k * v 0 else ((2 : ℂ)⁻¹) ^ k * v i)
  map_add' u w := by
    ext i
    by_cases hi : i = 0
    · simp [hi, mul_add]
    · simp [hi, mul_add]
  map_smul' c u := by
    ext i
    by_cases hi : i = 0
    · simp [hi]
      ring
    · simp [hi]
      ring

/-- Monoid-action identities $\sigma(0) = \mathrm{id}$ and $\sigma(j + k) = \sigma(j) \circ
\sigma(k)$ for `hyperbolicScaleAct`. -/
theorem hyperbolicScaleAct_hom :
    hyperbolicScaleAct 0 = LinearMap.id ∧
      ∀ j k : ℕ, hyperbolicScaleAct (j + k) =
        (hyperbolicScaleAct j).comp (hyperbolicScaleAct k) := by
  refine ⟨?_, fun j k => ?_⟩
  · ext v i
    by_cases hi : i = 0
    · simp [hyperbolicScaleAct, hi]
    · simp [hyperbolicScaleAct, hi]
  · ext v i
    by_cases hi : i = 0
    · simp [hyperbolicScaleAct, hi, pow_add, mul_assoc]
    · simp [hyperbolicScaleAct, hi, pow_add, mul_assoc]

/-- Unimodularity $2^k \cdot (2^{-1})^k = 1$ and matrix-coefficient growth
$\langle \sigma(k) e_0, e_0 \rangle = 2^k$ along $e_0 = (1, 0) \in \mathbb{C}^2$. -/
theorem hyperbolicScaleAct_coeff (k : ℕ) :
    (2 : ℂ) ^ k * ((2 : ℂ)⁻¹) ^ k = 1 ∧
      ⟪hyperbolicScaleAct k (EuclideanSpace.single 0 (1 : ℂ)),
        EuclideanSpace.single 0 (1 : ℂ)⟫_ℂ = (2 : ℂ) ^ k := by
  refine ⟨?_, ?_⟩
  · rw [← mul_pow, mul_inv_cancel₀ (two_ne_zero : (2 : ℂ) ≠ 0), one_pow]
  · rw [EuclideanSpace.inner_single_right]
    simp only [hyperbolicScaleAct, LinearMap.coe_mk, AddHom.coe_mk, ↓reduceIte, PiLp.single_apply,
      mul_one, one_mul, map_pow, map_ofNat]

/-- Violation of `IsUnitaryAct` and uniform Cauchy–Schwarz matrix-coefficient boundedness by
`hyperbolicScaleAct` at $k = 1$. -/
theorem not_unitary_hyperbolicScale :
    ¬ IsUnitaryAct hyperbolicScaleAct ∧
      ‖EuclideanSpace.single (0 : Fin 2) (1 : ℂ)‖ *
          ‖EuclideanSpace.single (0 : Fin 2) (1 : ℂ)‖ <
        ‖⟪hyperbolicScaleAct 1 (EuclideanSpace.single (0 : Fin 2) (1 : ℂ)),
          EuclideanSpace.single (0 : Fin 2) (1 : ℂ)⟫_ℂ‖ := by
  let e₀ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single (0 : Fin 2) (1 : ℂ)
  have he0 : ‖e₀‖ = 1 := (EuclideanSpace.orthonormal_single (𝕜 := ℂ) (ι := Fin 2)).1 0
  have hmat : ‖⟪hyperbolicScaleAct 1 e₀, e₀⟫_ℂ‖ = 2 := by
    rw [(hyperbolicScaleAct_coeff 1).2]
    norm_num
  have hlt : ‖e₀‖ * ‖e₀‖ < ‖⟪hyperbolicScaleAct 1 e₀, e₀⟫_ℂ‖ := by
    rw [he0, hmat]
    norm_num
  refine ⟨fun hunit => ?_, hlt⟩
  have hle := norm_matrixCoeff_le hunit 1 e₀ e₀
  linarith

/-- Sharpness of unitarity of $\pi_v$ in J.-S. Li's Proposition 3.3: even inside the strict stable
range (`IsStableRange 1 2` at $q = 2, n = 1, m = 2$ and `IsStableRange 4 8` at $q = 2, n = 4,
r = 2, m = 8$), coupling against $k \mapsto \sigma(3k)$ grows as $2^k$ and diverges. -/
theorem not_summable_hyperbolic_u12 :
    IsStableRange 1 2 ∧
      ¬ Summable (fun k : ℕ =>
        (2 : ℝ) ^ (-(2 : ℝ) * (k : ℝ)) *
          ‖⟪hyperbolicScaleAct (3 * k) (EuclideanSpace.single (0 : Fin 2) (1 : ℂ)),
            EuclideanSpace.single (0 : Fin 2) (1 : ℂ)⟫_ℂ‖ *
          (2 : ℝ) ^ ((0 : ℝ) * (k : ℝ))) ∧
      ¬ Summable (oscMatrixIntegrand 2 4
        (fun k : Fin 2 → ℕ => ((2 : ℝ) ^ (-(8 : ℝ) * ∑ i : Fin 2, (k i : ℝ)) : ℝ))
        hyperbolicScaleAct (fun k => 3 * k 0)
        (EuclideanSpace.single (0 : Fin 2) (1 : ℂ))
        (EuclideanSpace.single (0 : Fin 2) (1 : ℂ))) := by
  let e₀ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single (0 : Fin 2) (1 : ℂ)
  have hs12 : IsStableRange 1 2 := by
    dsimp only [IsStableRange]
    omega
  have hnorm_coeff : ∀ m_idx : ℕ, ‖⟪hyperbolicScaleAct m_idx e₀, e₀⟫_ℂ‖ = (2 : ℝ) ^ (m_idx : ℝ) :=
    fun m_idx => by
      rw [(hyperbolicScaleAct_coeff m_idx).2, norm_pow, Complex.norm_ofNat, Real.rpow_natCast]
  have hnot_pow2 : ¬ Summable (fun k : ℕ => (2 : ℝ) ^ (k : ℝ)) := by
    intro hs
    have hge1 : ∀ k : ℕ, (1 : ℝ) ≤ (2 : ℝ) ^ (k : ℝ) := fun k =>
      Real.one_le_rpow (by norm_num : (1 : ℝ) ≤ 2) (Nat.cast_nonneg k)
    have hle0 : (1 : ℝ) ≤ 0 := ge_of_tendsto' hs.tendsto_atTop_zero hge1
    linarith
  refine ⟨hs12, fun hs => ?_, fun hs => ?_⟩
  · have heq : (fun k : ℕ => (2 : ℝ) ^ (-(2 : ℝ) * (k : ℝ)) *
        ‖⟪hyperbolicScaleAct (3 * k) e₀, e₀⟫_ℂ‖ * (2 : ℝ) ^ ((0 : ℝ) * (k : ℝ))) =
          fun k : ℕ => (2 : ℝ) ^ (k : ℝ) := by
      ext k
      rw [hnorm_coeff (3 * k), zero_mul, Real.rpow_zero, mul_one,
        ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      refine congrArg (fun x : ℝ => (2 : ℝ) ^ x) ?_
      push_cast
      ring
    rw [heq] at hs
    exact hnot_pow2 hs
  · let ray : ℕ → (Fin 2 → ℕ) := fun k => ![k, 0]
    have hsub := hs.comp_injective (fun a b hab => congrFun hab 0 : Function.Injective ray)
    have heq2 : (oscMatrixIntegrand 2 4
        (fun k : Fin 2 → ℕ => ((2 : ℝ) ^ (-(8 : ℝ) * ∑ i : Fin 2, (k i : ℝ)) : ℝ))
        hyperbolicScaleAct (fun k => 3 * k 0) e₀ e₀ ∘ ray) =
          fun k : ℕ => (2 : ℝ) ^ (k : ℝ) := by
      ext k
      dsimp only [Function.comp_apply, oscMatrixIntegrand, cartanLatticeHaar, ray]
      rw [Fin.sum_univ_two, Fin.sum_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Nat.cast_zero, add_zero, mul_zero,
        norm_mul, norm_star, Complex.norm_real,
        Real.norm_of_nonneg (le_of_lt (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) _))]
      rw [hnorm_coeff (3 * k)]
      have hc0 : (cartanRootCoeff 4 (0 : Fin 2) : ℝ) = 6 := by
        dsimp only [cartanRootCoeff]
        norm_num
      rw [hc0, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
        ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      refine congrArg (fun x : ℝ => (2 : ℝ) ^ x) ?_
      push_cast
      ring
    rw [heq2] at hsub
    exact hnot_pow2 hsub

end GroundProducersAndSharpness

end RepresentationTheory.WeilRepresentation.MatrixOscillatorDecay
