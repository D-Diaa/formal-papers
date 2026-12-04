module

public import Mathlib.Analysis.Complex.PhragmenLindelof
public import Mathlib.Analysis.Complex.RemovableSingularity
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic

/-!
# Edge-of-Strip Euler Bounds and Phragmén–Lindelöf Convexity for Rankin–Selberg $L$-Functions

This module develops local Euler-product majorants without the Generalized Ramanujan Conjecture
and vertical-strip Phragmén–Lindelöf convexity bounds for Rankin–Selberg $L$-functions
$L(s, \pi_1 \times \tilde{\pi}_2)$ associated with unitary cuspidal automorphic representations on
$\mathrm{GL}_m(\mathbb{A}_F) \times \mathrm{GL}_n(\mathbb{A}_F)$ over a number field $F$:

* **Number field degree and Luo–Rudnick–Sarnak exponents** (`finrank_rat_pos`,
  `four_le_rank_mul_finrank`, `sum_infinitePlace_mult`, `lrsExponent`, `HasSubhalfTheta`):
  positivity of $[F : \mathbb{Q}]$, $\sum_{v \mid \infty} m_v = [F : \mathbb{Q}]$, and
  $\theta_{\mathrm{LRS}}(m) = 1/2 - 1/(m^2 + 1)$.
* **Unramified local Euler factors and Molteni's Cauchy–Schwarz majorant** (`LocalSatakePair`,
  `IsCuspidalSatakePair`, `localEulerFactor`, `partialEulerProd`, `norm_localEuler_sq_le_self`,
  `norm_partialEuler_sq_le_self`): nonvanishing, geometric barriers, and Cauchy–Schwarz bounds on
  $\mathrm{Re}(s) \ge 1$ without assuming $|\alpha_{v, i}| = 1$.
* **Archimedean height and Phragmén–Lindelöf strip convexity** (`RankinSelbergPair`,
  `archHeightFactor`, `stripGauge`, `convexityMaj`, `phragmen_strip_convexity`, `regLFunc`,
  `rankin_selberg_convexity`, `rankin_central_convexity`, `rankin_edge_upper_bound`,
  `contragredientPair`, `scaleConductor`, `groundSatake23`, `groundSatake34`, `groundRankin23`,
  `groundRankin34`): removable-singularity continuation across $s = 1$, strip convexity on
  $0 \le \sigma \le 1$, central/edge specializations, and higher-rank realizations.

## References

* G. Molteni, *Duke Math. J.* **111** (2002), 133–158.
* X. Li, *Int. Math. Res. Not. IMRN* **2010**, no. 4, 727–755.
* W. Luo, Z. Rudnick, and P. Sarnak, *Proc. Sympos. Pure Math.* **66** (1999), Part 2, 301–310.
-/

@[expose] public section

open Complex Filter Finset Function NumberField Real Set Topology

namespace LFunctions.PhragmenRankinBound

/-! ### 1. Number Field Degree and Luo–Rudnick–Sarnak Spectral Exponents -/

section LuoRudnickSarnak
/-- The degree `[F : ℚ]` of any number field `F` is strictly positive. -/
theorem finrank_rat_pos (F : Type*) [Field F] [NumberField F] : 0 < Module.finrank ℚ F :=
  Module.finrank_pos
/-- For a number field `F` and ranks `m, n ≥ 2`, `4 ≤ m * n * [F : ℚ]`. -/
theorem four_le_rank_mul_finrank (F : Type*) [Field F] [NumberField F] {m n : ℕ}
    (hm : 2 ≤ m) (hn : 2 ≤ n) : 4 ≤ m * n * Module.finrank ℚ F := by
  simpa using Nat.mul_le_mul (Nat.mul_le_mul hm hn) (finrank_rat_pos F)
/-- The sum of local multiplicities across all infinite places of `F` equals `[F : ℚ]`. -/
theorem sum_infinitePlace_mult (F : Type*) [Field F] [NumberField F] :
    (∑ v : InfinitePlace F, v.mult) = Module.finrank ℚ F :=
  InfinitePlace.sum_mult_eq
/-- The Luo–Rudnick–Sarnak spectral bound exponent `1 / 2 - 1 / (m^2 + 1)` on `GL_m`. -/
noncomputable def lrsExponent (m : ℕ) : ℝ := 1 / 2 - 1 / ((m : ℝ) ^ 2 + 1)
/-- Predicate asserting that a local spectral exponent `θ` lies in `0 ≤ θ < 1 / 2`. -/
def HasSubhalfTheta (θ : ℝ) : Prop := 0 ≤ θ ∧ θ < 1 / 2
@[scoped simp]
theorem lrsExponent_zero : lrsExponent 0 = -1 / 2 := by norm_num [lrsExponent]
@[scoped simp]
theorem lrsExponent_one : lrsExponent 1 = 0 := by norm_num [lrsExponent]
/-- For every `m ≥ 2`, `lrsExponent m` is strictly positive. -/
theorem lrsExponent_pos {m : ℕ} (hm : 2 ≤ m) : 0 < lrsExponent m := by
  rw [lrsExponent, sub_pos]
  have hmR : (2 : ℝ) ≤ (m : ℝ) := Nat.ofNat_le_cast.mpr hm
  exact one_div_lt_one_div_of_lt (by norm_num) (by nlinarith)
/-- For every `m : ℕ`, `lrsExponent m < 1 / 2`. -/
theorem lrsExponent_lt_half (m : ℕ) : lrsExponent m < 1 / 2 := by
  rw [lrsExponent, sub_lt_self_iff]
  exact one_div_pos.mpr (by positivity)
/-- For every `m ≥ 1`, `lrsExponent m` satisfies `HasSubhalfTheta`. -/
theorem hasSubhalfTheta_lrsExponent {m : ℕ} (hm : 1 ≤ m) : HasSubhalfTheta (lrsExponent m) := by
  refine ⟨?_, lrsExponent_lt_half m⟩
  rw [lrsExponent, sub_nonneg]
  have hmR : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr hm
  exact one_div_le_one_div_of_le (by norm_num) (by nlinarith)
/-- `lrsExponent m` is monotone in the rank `m`. -/
theorem lrsExponent_mono {m₁ m₂ : ℕ} (h : m₁ ≤ m₂) : lrsExponent m₁ ≤ lrsExponent m₂ := by
  rw [lrsExponent, lrsExponent]
  have hm : (m₁ : ℝ) ≤ (m₂ : ℝ) := Nat.cast_le.mpr h
  have hm₀ : (0 : ℝ) ≤ (m₁ : ℝ) := Nat.cast_nonneg m₁
  have hdiv : 1 / ((m₂ : ℝ) ^ 2 + 1) ≤ 1 / ((m₁ : ℝ) ^ 2 + 1) :=
    one_div_le_one_div_of_le (by positivity) (by nlinarith)
  linarith
/-- For any ranks `m, n : ℕ`, `lrsExponent m + lrsExponent n < 1`. -/
theorem lrsExponent_add_lt_one (m n : ℕ) : lrsExponent m + lrsExponent n < 1 := by
  linarith [lrsExponent_lt_half m, lrsExponent_lt_half n]

end LuoRudnickSarnak

/-! ### 2. Unramified Local Euler Factors and Molteni's Cauchy–Schwarz Majorant -/

section LocalMolteniMajorant
private lemma ofReal_cpow_eq_exp {q : ℝ} (hq : 0 < q) (z : ℂ) :
    (q : ℂ) ^ z = Complex.exp ((Real.log q : ℂ) * z) := by
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hq.ne'), ← Complex.ofReal_log hq.le]
private lemma norm_ofReal_cpow_of_pos {q : ℝ} (hq : 0 < q) (z : ℂ) : ‖(q : ℂ) ^ z‖ = q ^ z.re := by
  rw [ofReal_cpow_eq_exp hq z, Complex.norm_exp, Complex.mul_re]
  simp only [Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  rw [Real.rpow_def_of_pos hq]
private lemma ofReal_cpow_neg_re_mul_im {q : ℝ} (hq : 0 < q) (s : ℂ) :
    (q : ℂ) ^ (-s) = ((q ^ (-s.re) : ℝ) : ℂ) * (q : ℂ) ^ (-(s.im : ℂ) * I) := by
  rw [ofReal_cpow_eq_exp hq (-s), ofReal_cpow_eq_exp hq (-(s.im : ℂ) * I)]
  rw [Real.rpow_def_of_pos hq, Complex.ofReal_exp, ← Complex.exp_add]
  congr 1
  nth_rw 1 [← Complex.re_add_im s]
  push_cast
  ring
private lemma norm_ofReal_cpow_pure_im {q : ℝ} (hq : 0 < q) (t : ℝ) :
    ‖(q : ℂ) ^ (-(t : ℂ) * I)‖ = 1 := by
  rw [norm_ofReal_cpow_of_pos hq]
  have hre : (-(t : ℂ) * I).re = 0 := by simp
  rw [hre, Real.rpow_zero]

/-- Unramified local Satake spectral parameters at a prime place of norm `normBase` for ranks `m`
and `n` with spectral bound exponents `leftTheta` and `rightTheta`. -/
structure LocalSatakePair (m n : ℕ) where
  /-- Norm `N𝔭` of the finite prime place (`1 < normBase` is enforced by
  `IsCuspidalSatakePair`). -/
  normBase : ℝ
  /-- Local spectral bound exponent `θ₁` for the rank-`m` representation. -/
  leftTheta : ℝ
  /-- Local spectral bound exponent `θ₂` for the rank-`n` representation. -/
  rightTheta : ℝ
  /-- Local Satake parameters `α_{𝔭, i}` (`i ∈ Fin m`) of the first representation. -/
  leftSatake : Fin m → ℂ
  /-- Local Satake parameters `β_{𝔭, j}` (`j ∈ Fin n`) of the second representation. -/
  rightSatake : Fin n → ℂ
@[scoped ext]
theorem LocalSatakePair.ext {m n : ℕ} {P₁ P₂ : LocalSatakePair m n}
    (h_norm : P₁.normBase = P₂.normBase) (h_lt : P₁.leftTheta = P₂.leftTheta)
    (h_rt : P₁.rightTheta = P₂.rightTheta) (h_ls : P₁.leftSatake = P₂.leftSatake)
    (h_rs : P₁.rightSatake = P₂.rightSatake) : P₁ = P₂ := by
  cases P₁
  cases P₂
  congr
/-- Pointwise non-archimedean spectral bounds `|α_i| ≤ q^{θ₁}` and `|β_j| ≤ q^{θ₂}`. -/
def HasSatakeBounds {m n : ℕ} (P : LocalSatakePair m n) : Prop :=
  (∀ i : Fin m, ‖P.leftSatake i‖ ≤ P.normBase ^ P.leftTheta) ∧
    (∀ j : Fin n, ‖P.rightSatake j‖ ≤ P.normBase ^ P.rightTheta)
/-- Unbundled predicate for a cuspidal unramified local Satake pair without Ramanujan. -/
def IsCuspidalSatakePair {m n : ℕ} (P : LocalSatakePair m n) : Prop :=
  1 < P.normBase ∧ HasSubhalfTheta P.leftTheta ∧
    HasSubhalfTheta P.rightTheta ∧ HasSatakeBounds P
/-- Self-Rankin–Selberg local Satake pair `α × α̃` of rank `(m, m)` from the left factor. -/
def leftSelfSatake {m n : ℕ} (P : LocalSatakePair m n) : LocalSatakePair m m :=
  ⟨P.normBase, P.leftTheta, P.leftTheta, P.leftSatake, P.leftSatake⟩
/-- Self-Rankin–Selberg local Satake pair `β × β̃` of rank `(n, n)` from the right factor. -/
def rightSelfSatake {m n : ℕ} (P : LocalSatakePair m n) : LocalSatakePair n n :=
  ⟨P.normBase, P.rightTheta, P.rightTheta, P.rightSatake, P.rightSatake⟩
/-- `leftSelfSatake P` inherits `IsCuspidalSatakePair` from `P`. -/
theorem isCuspidal_leftSelfSatake {m n : ℕ} {P : LocalSatakePair m n}
    (hP : IsCuspidalSatakePair P) : IsCuspidalSatakePair (leftSelfSatake P) :=
  ⟨hP.1, hP.2.1, hP.2.1, ⟨hP.2.2.2.1, hP.2.2.2.1⟩⟩
/-- `rightSelfSatake P` inherits `IsCuspidalSatakePair` from `P`. -/
theorem isCuspidal_rightSelfSatake {m n : ℕ} {P : LocalSatakePair m n}
    (hP : IsCuspidalSatakePair P) : IsCuspidalSatakePair (rightSelfSatake P) :=
  ⟨hP.1, hP.2.2.1, hP.2.2.1, ⟨hP.2.2.2.2, hP.2.2.2.2⟩⟩
/-- Inverse local Rankin–Selberg Euler polynomial `∏_{i, j} (1 - α_i * conj(β_j) * q^{-s})`. -/
noncomputable def localInvEuler {m n : ℕ} (P : LocalSatakePair m n) (s : ℂ) : ℂ :=
  ∏ i : Fin m, ∏ j : Fin n,
    (1 - P.leftSatake i * starRingEnd ℂ (P.rightSatake j) * (P.normBase : ℂ) ^ (-s))
/-- Local Rankin–Selberg Euler factor `L_v(s, π₁ × π̃₂) = (localInvEuler P s)⁻¹`. -/
noncomputable def localEulerFactor {m n : ℕ} (P : LocalSatakePair m n) (s : ℂ) : ℂ :=
  (localInvEuler P s)⁻¹
/-- Power sum `S_k(α) = ∑_i α_i^k` of a local Satake tuple `α : Fin m → ℂ`. -/
def satakePowerSum {m : ℕ} (α : Fin m → ℂ) (k : ℕ) : ℂ := ∑ i : Fin m, α i ^ k
@[scoped simp]
theorem satakePowerSum_zero {m : ℕ} (α : Fin m → ℂ) : satakePowerSum α 0 = (m : ℂ) := by
  simp [satakePowerSum]
/-- Finite partial Rankin–Selberg Euler product over a finite set `S` of unramified places. -/
noncomputable def partialEulerProd {ι : Type*} {m n : ℕ} (S : Finset ι)
    (P : ι → LocalSatakePair m n) (s : ℂ) : ℂ := ∏ v ∈ S, localEulerFactor (P v) s
@[scoped simp]
theorem partialEulerProd_empty {ι : Type*} {m n : ℕ} (P : ι → LocalSatakePair m n) (s : ℂ) :
    partialEulerProd ∅ P s = 1 := by simp [partialEulerProd]
/-- Pairwise norm bound on `α_i * conj(β_j) * q^{-s}` from `0 < q` and `HasSatakeBounds P`. -/
theorem norm_satake_term_le {m n : ℕ} {P : LocalSatakePair m n}
    (hq : 0 < P.normBase) (hb : HasSatakeBounds P) (s : ℂ) (i : Fin m) (j : Fin n) :
    ‖P.leftSatake i * starRingEnd ℂ (P.rightSatake j) * (P.normBase : ℂ) ^ (-s)‖ ≤
      P.normBase ^ (P.leftTheta + P.rightTheta - s.re) := by
  rw [norm_mul, norm_mul, Complex.norm_conj, norm_ofReal_cpow_of_pos hq]
  have hmul := mul_le_mul (hb.1 i) (hb.2 j) (norm_nonneg _) (Real.rpow_nonneg hq.le _)
  refine (mul_le_mul_of_nonneg_right hmul (Real.rpow_nonneg hq.le _)).trans_eq ?_
  rw [← Real.rpow_add hq, ← Real.rpow_add hq, Complex.neg_re, sub_eq_add_neg]
/-- On `Re(s) ≥ 1`, every pairwise Satake term has norm strictly less than `1` without Ramanujan. -/
theorem norm_satake_term_lt_one {m n : ℕ} {P : LocalSatakePair m n}
    (hP : IsCuspidalSatakePair P) {s : ℂ} (hs : 1 ≤ s.re) (i : Fin m) (j : Fin n) :
    ‖P.leftSatake i * starRingEnd ℂ (P.rightSatake j) * (P.normBase : ℂ) ^ (-s)‖ < 1 := by
  have hexp : P.leftTheta + P.rightTheta - s.re < 0 := by linarith [hP.2.1.2, hP.2.2.1.2]
  exact (norm_satake_term_le (zero_lt_one.trans hP.1) hP.2.2.2 s i j).trans_lt
    (Real.rpow_lt_one_of_one_lt_of_neg hP.1 hexp)
/-- `localInvEuler P s` is nonvanishing throughout `Re(s) ≥ 1` without assuming Ramanujan. -/
theorem localInvEuler_ne_zero {m n : ℕ} {P : LocalSatakePair m n}
    (hP : IsCuspidalSatakePair P) {s : ℂ} (hs : 1 ≤ s.re) : localInvEuler P s ≠ 0 := by
  rw [localInvEuler]
  refine Finset.prod_ne_zero_iff.mpr fun i _ ↦ Finset.prod_ne_zero_iff.mpr fun j _ hzero ↦ ?_
  have hlt := norm_satake_term_lt_one hP hs i j
  have hnorm : (1 : ℝ) =
      ‖P.leftSatake i * starRingEnd ℂ (P.rightSatake j) * (P.normBase : ℂ) ^ (-s)‖ := by
    simpa using congr_arg norm (sub_eq_zero.mp hzero)
  linarith
/-- `localEulerFactor P s` is nonvanishing throughout `Re(s) ≥ 1` without assuming Ramanujan. -/
theorem localEulerFactor_ne_zero {m n : ℕ} {P : LocalSatakePair m n}
    (hP : IsCuspidalSatakePair P) {s : ℂ} (hs : 1 ≤ s.re) : localEulerFactor P s ≠ 0 :=
  inv_ne_zero (localInvEuler_ne_zero hP hs)
/-- Any finite partial Euler product of cuspidal local Satake pairs is nonzero on `Re(s) ≥ 1`. -/
theorem partialEulerProd_ne_zero {ι : Type*} {m n : ℕ} {S : Finset ι}
    {P : ι → LocalSatakePair m n} (hP : ∀ v ∈ S, IsCuspidalSatakePair (P v))
    {s : ℂ} (hs : 1 ≤ s.re) : partialEulerProd S P s ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun v hv ↦ localEulerFactor_ne_zero (hP v hv) hs
/-- Geometric-barrier upper bound on `‖localEulerFactor P s‖` on `Re(s) ≥ 1` without Ramanujan. -/
theorem norm_localEuler_le_geom {m n : ℕ} {P : LocalSatakePair m n}
    (hP : IsCuspidalSatakePair P) {s : ℂ} (hs : 1 ≤ s.re) :
    ‖localEulerFactor P s‖ ≤
      ((1 - P.normBase ^ (P.leftTheta + P.rightTheta - s.re))⁻¹) ^ (m * n) := by
  have hexp : P.leftTheta + P.rightTheta - s.re < 0 := by linarith [hP.2.1.2, hP.2.2.1.2]
  have hgap : 0 < 1 - P.normBase ^ (P.leftTheta + P.rightTheta - s.re) :=
    sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg hP.1 hexp)
  rw [localEulerFactor, norm_inv, localInvEuler]
  simp_rw [norm_prod, ← Finset.prod_inv_distrib]
  have hconst : ((1 - P.normBase ^ (P.leftTheta + P.rightTheta - s.re))⁻¹) ^ (m * n) =
      ∏ _i : Fin m, ∏ _j : Fin n, (1 - P.normBase ^ (P.leftTheta + P.rightTheta - s.re))⁻¹ := by
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul, Nat.mul_comm]
  rw [hconst]
  gcongr with i _ j _
  have hij := norm_satake_term_le (zero_lt_one.trans hP.1) hP.2.2.2 s i j
  have htri : 1 - ‖P.leftSatake i * starRingEnd ℂ (P.rightSatake j) * (P.normBase : ℂ) ^ (-s)‖ ≤
      ‖(1 : ℂ) - P.leftSatake i * starRingEnd ℂ (P.rightSatake j) * (P.normBase : ℂ) ^ (-s)‖ := by
    simpa using norm_sub_norm_le (1 : ℂ)
      (P.leftSatake i * starRingEnd ℂ (P.rightSatake j) * (P.normBase : ℂ) ^ (-s))
  linarith
/-- Geometric-barrier upper bound for a finite partial Euler product on `Re(s) ≥ 1`. -/
theorem norm_partialEuler_le_geom {ι : Type*} {m n : ℕ} {S : Finset ι}
    {P : ι → LocalSatakePair m n} (hP : ∀ v ∈ S, IsCuspidalSatakePair (P v))
    {s : ℂ} (hs : 1 ≤ s.re) :
    ‖partialEulerProd S P s‖ ≤
      ∏ v ∈ S, (((1 - (P v).normBase ^
        ((P v).leftTheta + (P v).rightTheta - s.re))⁻¹) ^ (m * n)) := by
  rw [partialEulerProd, norm_prod]
  gcongr with v hv
  exact norm_localEuler_le_geom (hP v hv) hs
private lemma norm_inv_one_sub_eq_exp_re_neg_log {z : ℂ} (hz : ‖z‖ < 1) :
    (‖1 - z‖)⁻¹ = Real.exp ((-Complex.log (1 - z)).re) := by
  have hslit : 1 - z ∈ Complex.slitPlane := by
    simpa [sub_eq_add_neg] using Complex.mem_slitPlane_of_norm_lt_one (by simpa using hz : ‖-z‖ < 1)
  have hexp : Complex.exp (-Complex.log (1 - z)) = (1 - z)⁻¹ := by
    rw [Complex.exp_neg, Complex.exp_log (Complex.slitPlane_ne_zero hslit)]
  rw [← norm_inv, ← hexp, Complex.norm_exp]
private lemma sum_prod_satake_pow {m n : ℕ} (P : LocalSatakePair m n) (s : ℂ)
    (hq : 0 < P.normBase) (k : ℕ) :
    (∑ i : Fin m, ∑ j : Fin n,
        (P.leftSatake i * starRingEnd ℂ (P.rightSatake j) * (P.normBase : ℂ) ^ (-s)) ^ k) =
      ((P.normBase ^ (-s.re) : ℝ) ^ k : ℂ) * ((P.normBase : ℂ) ^ (-(s.im : ℂ) * I)) ^ k *
        satakePowerSum P.leftSatake k * starRingEnd ℂ (satakePowerSum P.rightSatake k) := by
  rw [satakePowerSum, satakePowerSum, map_sum]
  simp_rw [map_pow, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [ofReal_cpow_neg_re_mul_im hq s]
  ring
/-- Logarithmic power-series expansion of `log ‖localEulerFactor P s‖` on `Re(s) ≥ 1`. -/
theorem hasSum_log_norm_localEuler {m n : ℕ} {P : LocalSatakePair m n}
    (hP : IsCuspidalSatakePair P) {s : ℂ} (hs : 1 ≤ s.re) :
    HasSum (fun k : ℕ ↦
      ((P.normBase ^ (-s.re)) ^ (k + 1) / ((k : ℝ) + 1)) *
        (((P.normBase : ℂ) ^ (-(s.im : ℂ) * I)) ^ (k + 1) *
          satakePowerSum P.leftSatake (k + 1) *
            starRingEnd ℂ (satakePowerSum P.rightSatake (k + 1))).re)
      (∑ i : Fin m, ∑ j : Fin n,
        (-Complex.log (1 - P.leftSatake i * starRingEnd ℂ (P.rightSatake j) *
          (P.normBase : ℂ) ^ (-s))).re) := by
  have hq : 0 < P.normBase := zero_lt_one.trans hP.1
  have hsum := hasSum_sum (s := Finset.univ) fun i _ ↦
    hasSum_sum (s := Finset.univ) fun j _ ↦
      Complex.reCLM.hasSum
        (Complex.hasSum_taylorSeries_neg_log' (norm_satake_term_lt_one hP hs i j))
  refine hsum.congr_fun fun k ↦ ?_
  have hcast : ∀ z : ℂ, (z / ((k : ℂ) + 1)).re = z.re / ((k : ℝ) + 1) := fun z ↦ by
    have hk : (((k : ℂ) + 1)⁻¹) = ((((k : ℝ) + 1)⁻¹ : ℝ) : ℂ) := by
      push_cast
      rfl
    rw [div_eq_mul_inv, div_eq_mul_inv, hk, Complex.mul_re]
    simp only [Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  simp only [Complex.reCLM_apply]
  simp_rw [hcast, ← Finset.sum_div, ← Complex.re_sum]
  rw [sum_prod_satake_pow P s hq (k + 1)]
  set w : ℂ := ((P.normBase : ℂ) ^ (-(s.im : ℂ) * I)) ^ (k + 1) *
    satakePowerSum P.leftSatake (k + 1) * starRingEnd ℂ (satakePowerSum P.rightSatake (k + 1))
  have hcoe : ((P.normBase ^ (-s.re) : ℝ) ^ (k + 1) : ℂ) =
      (((P.normBase ^ (-s.re)) ^ (k + 1) : ℝ) : ℂ) := by
    push_cast
    rfl
  have hreal : ((((P.normBase ^ (-s.re)) ^ (k + 1) : ℝ) : ℂ) * w).re =
      (P.normBase ^ (-s.re)) ^ (k + 1) * w.re := by
    rw [Complex.mul_re]
    simp only [Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  have hassoc : ((P.normBase ^ (-s.re) : ℝ) ^ (k + 1) : ℂ) *
      ((P.normBase : ℂ) ^ (-(s.im : ℂ) * I)) ^ (k + 1) *
      satakePowerSum P.leftSatake (k + 1) *
      starRingEnd ℂ (satakePowerSum P.rightSatake (k + 1)) =
        (((P.normBase ^ (-s.re)) ^ (k + 1) : ℝ) : ℂ) * w := by
    rw [← hcoe]
    simp only [w]
    ring
  rw [hassoc, hreal]
  ring
private lemma norm_localEuler_eq_exp_sum {m n : ℕ} {P : LocalSatakePair m n}
    (hP : IsCuspidalSatakePair P) {s : ℂ} (hs : 1 ≤ s.re) :
    ‖localEulerFactor P s‖ =
      Real.exp (∑ i : Fin m, ∑ j : Fin n,
        (-Complex.log (1 - P.leftSatake i * starRingEnd ℂ (P.rightSatake j) *
          (P.normBase : ℂ) ^ (-s))).re) := by
  rw [localEulerFactor, localInvEuler, norm_inv]
  simp_rw [norm_prod, ← Finset.prod_inv_distrib]
  rw [Real.exp_sum]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [Real.exp_sum]
  exact Finset.prod_congr rfl fun j _ ↦
    norm_inv_one_sub_eq_exp_re_neg_log (norm_satake_term_lt_one hP hs i j)
private lemma two_re_unit_mul_le_norm_sq_add {u A B : ℂ} (hu : ‖u‖ = 1) :
    2 * (u * A * starRingEnd ℂ B).re ≤ ‖A‖ ^ 2 + ‖B‖ ^ 2 := by
  have h1 : (u * A * starRingEnd ℂ B).re ≤ ‖u * A * starRingEnd ℂ B‖ := Complex.re_le_norm _
  have h2 : ‖u * A * starRingEnd ℂ B‖ = ‖A‖ * ‖B‖ := by
    rw [norm_mul, norm_mul, hu, one_mul, Complex.norm_conj]
  nlinarith [sq_nonneg (‖A‖ - ‖B‖)]
private lemma re_self_power_term {r : ℕ} (q σ : ℝ) (γ : Fin r → ℂ) (k : ℕ) :
    ((((q : ℂ) ^ (-((σ : ℂ).im : ℂ) * I)) ^ (k + 1) *
      satakePowerSum γ (k + 1) * starRingEnd ℂ (satakePowerSum γ (k + 1))).re) =
        ‖satakePowerSum γ (k + 1)‖ ^ 2 := by
  simp only [Complex.ofReal_im, Complex.ofReal_zero, neg_zero, zero_mul, Complex.cpow_zero,
    one_pow, one_mul]
  rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
/-- At real argument `σ ≥ 1`, `1 ≤ ‖localEulerFactor (leftSelfSatake P) σ‖`. -/
theorem one_le_norm_localEuler_leftSelf {m n : ℕ} {P : LocalSatakePair m n}
    (hP : IsCuspidalSatakePair P) {σ : ℝ} (hσ : 1 ≤ σ) :
    1 ≤ ‖localEulerFactor (leftSelfSatake P) (σ : ℂ)‖ := by
  have hself := isCuspidal_leftSelfSatake hP
  have hre : 1 ≤ (σ : ℂ).re := by simpa using hσ
  rw [norm_localEuler_eq_exp_sum hself hre]
  refine Real.one_le_exp ((hasSum_log_norm_localEuler hself hre).nonneg fun k ↦ ?_)
  have hq : 0 < (leftSelfSatake P).normBase := zero_lt_one.trans hself.1
  have hpow : 0 ≤ ((leftSelfSatake P).normBase ^ (-(σ : ℂ).re)) ^ (k + 1) / ((k : ℝ) + 1) := by
    positivity
  rw [leftSelfSatake, re_self_power_term]
  exact mul_nonneg hpow (sq_nonneg _)
/-- **Molteni's Local Cauchy–Schwarz Euler Majorant Without Ramanujan**: for `Re(s) ≥ 1`,
`‖L_v(s, π₁ × π̃₂)‖^2 ≤ ‖L_v(Re(s), π₁ × π̃₁)‖ * ‖L_v(Re(s), π₂ × π̃₂)‖`. -/
theorem norm_localEuler_sq_le_self {m n : ℕ} {P : LocalSatakePair m n}
    (hP : IsCuspidalSatakePair P) {s : ℂ} (hs : 1 ≤ s.re) :
    ‖localEulerFactor P s‖ ^ 2 ≤
      ‖localEulerFactor (leftSelfSatake P) (s.re : ℂ)‖ *
        ‖localEulerFactor (rightSelfSatake P) (s.re : ℂ)‖ := by
  have hq : 0 < P.normBase := zero_lt_one.trans hP.1
  have hL := isCuspidal_leftSelfSatake hP
  have hR := isCuspidal_rightSelfSatake hP
  have hs_re : 1 ≤ (s.re : ℂ).re := by simpa using hs
  rw [norm_localEuler_eq_exp_sum hP hs, ← Real.exp_nat_mul, Nat.cast_two]
  rw [norm_localEuler_eq_exp_sum hL hs_re, norm_localEuler_eq_exp_sum hR hs_re, ← Real.exp_add]
  refine Real.exp_le_exp.mpr (hasSum_le (fun k ↦ ?_)
    ((hasSum_log_norm_localEuler hP hs).mul_left 2)
    ((hasSum_log_norm_localEuler hL hs_re).add (hasSum_log_norm_localEuler hR hs_re)))
  have hcoeff : 0 ≤ (P.normBase ^ (-s.re)) ^ (k + 1) / ((k : ℝ) + 1) := by positivity
  have hu : ‖(((P.normBase : ℂ) ^ (-(s.im : ℂ) * I)) ^ (k + 1))‖ = 1 := by
    rw [norm_pow, norm_ofReal_cpow_pure_im hq s.im, one_pow]
  have hcs := two_re_unit_mul_le_norm_sq_add
    (u := ((P.normBase : ℂ) ^ (-(s.im : ℂ) * I)) ^ (k + 1))
    (A := satakePowerSum P.leftSatake (k + 1)) (B := satakePowerSum P.rightSatake (k + 1)) hu
  simp only [leftSelfSatake, rightSelfSatake, re_self_power_term, Complex.ofReal_re]
  linarith [mul_le_mul_of_nonneg_left hcs hcoeff]
/-- **Molteni's Finite Partial Euler Product Cauchy–Schwarz Bound Without Ramanujan**. -/
theorem norm_partialEuler_sq_le_self {ι : Type*} {m n : ℕ} {S : Finset ι}
    {P : ι → LocalSatakePair m n} (hP : ∀ v ∈ S, IsCuspidalSatakePair (P v))
    {s : ℂ} (hs : 1 ≤ s.re) :
    ‖partialEulerProd S P s‖ ^ 2 ≤
      ‖partialEulerProd S (fun v ↦ leftSelfSatake (P v)) (s.re : ℂ)‖ *
        ‖partialEulerProd S (fun v ↦ rightSelfSatake (P v)) (s.re : ℂ)‖ := by
  rw [partialEulerProd, partialEulerProd, partialEulerProd]
  rw [norm_prod, norm_prod, norm_prod, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
  gcongr with v hv
  exact norm_localEuler_sq_le_self (hP v hv) hs

end LocalMolteniMajorant

/-! ### 3. Global Rankin–Selberg Structure and Archimedean Height Conductor -/

section ArchimedeanHeight

/-- Analytic and archimedean invariants of a Rankin–Selberg pair `π₁ × π̃₂` on
`GL_m(𝔸_F) × GL_n(𝔸_F)` over `F`. -/
structure RankinSelbergPair (F : Type*) [Field F] (m n : ℕ) where
  /-- Global analytic conductor `C(π₁ × π̃₂)` (`0 < conductor` is enforced by
  `IsCuspidalRankinPair`). -/
  conductor : ℝ
  /-- Order `δ` of the pole of `L(s, π₁ × π̃₂)` at `s = 1` (`poleOrder ≤ 1` is enforced by
  `IsCuspidalRankinPair`). -/
  poleOrder : ℕ
  /-- Leading Laurent coefficient `lim_{s → 1} (s - 1)^δ L(s, π₁ × π̃₂)`. -/
  leadingAtOne : ℂ
  /-- Meromorphic Rankin–Selberg `L`-function `L(s, π₁ × π̃₂)`. -/
  lFunc : ℂ → ℂ
  /-- Meromorphic contragredient dual `L`-function `L(s, π̃₁ × π₂)`. -/
  dualLFunc : ℂ → ℂ
  /-- Archimedean Langlands shift parameters `μ_{v, i, j}` at the infinite places of `F`. -/
  archShift : InfinitePlace F → Fin m → Fin n → ℂ
@[scoped ext]
theorem RankinSelbergPair.ext {F : Type*} [Field F] {m n : ℕ}
    {R₁ R₂ : RankinSelbergPair F m n}
    (h_cond : R₁.conductor = R₂.conductor) (h_pole : R₁.poleOrder = R₂.poleOrder)
    (h_lead : R₁.leadingAtOne = R₂.leadingAtOne) (h_l : R₁.lFunc = R₂.lFunc)
    (h_dl : R₁.dualLFunc = R₂.dualLFunc) (h_arch : R₁.archShift = R₂.archShift) : R₁ = R₂ := by
  cases R₁
  cases R₂
  congr
/-- Archimedean vertical height conductor over all infinite places of `F`. -/
noncomputable def archHeightFactor {F : Type*} [Field F] [NumberField F] {m n : ℕ}
    (R : RankinSelbergPair F m n) (t : ℝ) : ℝ :=
  ∏ v : InfinitePlace F, ∏ i : Fin m, ∏ j : Fin n,
    (3 + ‖R.archShift v i j + (t : ℂ) * I‖) ^ v.mult
/-- Archimedean spectral bound `-1 / 2 < Re(μ_{v, i, j})` and norm bound `≤ C(π₁ × π̃₂)`.
Note that without Ramanujan, the Luo–Rudnick–Sarnak bound yields `-1 < Re(μ_{v, i, j})`; this
predicate imposes the stronger half-plane bound `-1 / 2 < Re(μ_{v, i, j})`. -/
def HasArchBounds {F : Type*} [Field F] {m n : ℕ} (R : RankinSelbergPair F m n) : Prop :=
  ∀ (v : InfinitePlace F) (i : Fin m) (j : Fin n),
    -1 / 2 < (R.archShift v i j).re ∧ ‖R.archShift v i j‖ ≤ R.conductor
private lemma prod_const_pow_mult {F : Type*} [Field F] [NumberField F] (m n : ℕ) (x : ℝ) :
    (∏ v : InfinitePlace F, ∏ _i : Fin m, ∏ _j : Fin n, x ^ v.mult) =
      x ^ (m * n * Module.finrank ℚ F) := by
  have hinner : ∀ v : InfinitePlace F,
      (∏ _i : Fin m, ∏ _j : Fin n, x ^ v.mult) = x ^ (m * n * v.mult) := fun v ↦ by
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul]
    congr 1
    ring
  simp_rw [hinner]
  rw [Finset.prod_pow_eq_pow_sum, ← Finset.mul_sum, InfinitePlace.sum_mult_eq]
/-- `archHeightFactor R t` is bounded below by `3 ^ (m * n * [F : ℚ])`. -/
theorem three_pow_le_archHeightFactor {F : Type*} [Field F] [NumberField F] {m n : ℕ}
    (R : RankinSelbergPair F m n) (t : ℝ) :
    (3 : ℝ) ^ (m * n * Module.finrank ℚ F) ≤ archHeightFactor R t := by
  rw [← prod_const_pow_mult m n 3, archHeightFactor]
  gcongr with v _ i _ j _
  exact le_add_of_nonneg_right (norm_nonneg _)
/-- Strict positivity of `archHeightFactor R t`. -/
theorem archHeightFactor_pos {F : Type*} [Field F] [NumberField F] {m n : ℕ}
    (R : RankinSelbergPair F m n) (t : ℝ) : 0 < archHeightFactor R t :=
  lt_of_lt_of_le (by positivity) (three_pow_le_archHeightFactor R t)
/-- **Archimedean Height-Aspect Submultiplicativity** across all infinite places of `F`. -/
theorem archHeightFactor_le_deg_pow {F : Type*} [Field F] [NumberField F] {m n : ℕ}
    (R : RankinSelbergPair F m n) (t : ℝ) :
    archHeightFactor R t ≤
      archHeightFactor R 0 * (3 + |t|) ^ (m * n * Module.finrank ℚ F) := by
  rw [archHeightFactor, archHeightFactor, ← prod_const_pow_mult m n (3 + |t|)]
  simp_rw [← Finset.prod_mul_distrib, ← mul_pow]
  gcongr with v _ i _ j _
  have htri : ‖R.archShift v i j + (t : ℂ) * I‖ ≤ ‖R.archShift v i j‖ + |t| := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_I, mul_one]
  have hzero : ‖R.archShift v i j + (0 : ℝ) * I‖ = ‖R.archShift v i j‖ := by simp
  rw [hzero]
  nlinarith [norm_nonneg (R.archShift v i j), abs_nonneg t]
/-- Under `HasArchBounds R`, `archHeightFactor R 0 ≤ (3 + R.conductor) ^ (m * n * [F : ℚ])`. -/
theorem archHeightFactor_zero_le {F : Type*} [Field F] [NumberField F] {m n : ℕ}
    {R : RankinSelbergPair F m n} (hR : HasArchBounds R) :
    archHeightFactor R 0 ≤ (3 + R.conductor) ^ (m * n * Module.finrank ℚ F) := by
  rw [archHeightFactor, ← prod_const_pow_mult m n (3 + R.conductor)]
  gcongr with v _ i _ j _
  have hzero : ‖R.archShift v i j + (0 : ℝ) * I‖ = ‖R.archShift v i j‖ := by simp
  rw [hzero]
  exact (hR v i j).2

end ArchimedeanHeight

/-! ### 4. Vertical-Strip Phragmén–Lindelöf Convexity Interpolation -/

section StripInterpolation
/-- The Phragmén–Lindelöf convexity exponent `(1 - σ) / 2 + ε` on the critical strip. -/
noncomputable def convexityExp (σ ε : ℝ) : ℝ := (1 - σ) / 2 + ε
@[scoped simp]
theorem convexityExp_half (ε : ℝ) : convexityExp (1 / 2) ε = 1 / 4 + ε := by
  linarith [show convexityExp (1 / 2) ε = (1 - 1 / 2) / 2 + ε from rfl]
@[scoped simp]
theorem convexityExp_one (ε : ℝ) : convexityExp 1 ε = ε := by
  linarith [show convexityExp 1 ε = (1 - 1) / 2 + ε from rfl]
@[scoped simp]
theorem convexityExp_zero (ε : ℝ) : convexityExp 0 ε = 1 / 2 + ε := by
  linarith [show convexityExp 0 ε = (1 - 0) / 2 + ε from rfl]
/-- `convexityExp σ ε` is antitone in the abscissa `σ`. -/
theorem convexityExp_antitone {σ₁ σ₂ : ℝ} (hσ : σ₁ ≤ σ₂) (ε : ℝ) :
    convexityExp σ₂ ε ≤ convexityExp σ₁ ε := by
  rw [convexityExp, convexityExp]
  linarith
/-- Exact linear-interpolation identity across `[-(2ε), 1 + 2ε]`. -/
theorem convexityExp_interp_eq (σ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ((1 + 2 * ε - σ) / (1 + 4 * ε)) * (1 / 2 + 2 * ε) = convexityExp σ ε := by
  have hden : 1 + 4 * ε ≠ 0 := by linarith
  rw [convexityExp]
  field_simp [hden]
  ring
/-- The Rankin–Selberg convexity majorant `(C * (3 + |t|)^d) ^ ((1 - σ) / 2 + ε)`. -/
noncomputable def convexityMaj (d : ℕ) (C σ t ε : ℝ) : ℝ :=
  (C * (3 + |t|) ^ d) ^ convexityExp σ ε
/-- Strict positivity of `convexityMaj` for `0 < C`. -/
theorem convexityMaj_pos (d : ℕ) {C : ℝ} (hC : 0 < C) (σ t ε : ℝ) :
    0 < convexityMaj d C σ t ε := Real.rpow_pos_of_pos (by positivity) _
/-- Exact conductor-height factorization of `convexityMaj` for `0 < C`. -/
theorem convexityMaj_eq_mul_rpow (d : ℕ) {C : ℝ} (hC : 0 < C) (σ t ε : ℝ) :
    convexityMaj d C σ t ε =
      C ^ convexityExp σ ε * (3 + |t|) ^ ((d : ℝ) * convexityExp σ ε) := by
  rw [convexityMaj, Real.mul_rpow hC.le (by positivity),
    ← Real.rpow_natCast (3 + |t|) d, ← Real.rpow_mul (by positivity)]
/-- Monotonicity of `convexityMaj` in `0 < C₁ ≤ C₂` when `σ ≤ 1` and `0 ≤ ε`. -/
theorem convexityMaj_mono_cond (d : ℕ) {C₁ C₂ σ t ε : ℝ}
    (hC₁ : 0 < C₁) (hC : C₁ ≤ C₂) (hσ : σ ≤ 1) (hε : 0 ≤ ε) :
    convexityMaj d C₁ σ t ε ≤ convexityMaj d C₂ σ t ε := by
  have hexp : 0 ≤ convexityExp σ ε := by
    rw [convexityExp]
    linarith
  rw [convexityMaj, convexityMaj]
  exact Real.rpow_le_rpow (by positivity) (mul_le_mul_of_nonneg_right hC (by positivity)) hexp
/-- Antitonicity of `convexityMaj` in `σ` whenever `1 ≤ C`. -/
theorem convexityMaj_antitone_sigma (d : ℕ) {C σ₁ σ₂ t ε : ℝ}
    (hC : 1 ≤ C) (hσ : σ₁ ≤ σ₂) : convexityMaj d C σ₂ t ε ≤ convexityMaj d C σ₁ t ε := by
  rw [convexityMaj, convexityMaj]
  have hht : (1 : ℝ) ≤ (3 + |t|) ^ d := one_le_pow₀ (by linarith [abs_nonneg t])
  exact Real.rpow_le_rpow_of_exponent_le
    (one_le_mul_of_one_le_of_one_le hC hht) (convexityExp_antitone hσ ε)
/-- Conductor-ratio comparison between `ε₀` and `ε ≥ ε₀` valid for every `0 < C`. -/
theorem convexityMaj_eps_shift_le (d : ℕ) {C σ t ε₀ ε : ℝ} (hC : 0 < C) (hε : ε₀ ≤ ε) :
    convexityMaj d C σ t ε₀ ≤ max 1 (C ^ (-(ε - ε₀))) * convexityMaj d C σ t ε := by
  rw [convexityMaj_eq_mul_rpow d hC σ t ε₀, convexityMaj_eq_mul_rpow d hC σ t ε]
  have hexp_le : convexityExp σ ε₀ ≤ convexityExp σ ε := by
    rw [convexityExp, convexityExp]
    linarith
  have hht_le : (3 + |t|) ^ ((d : ℝ) * convexityExp σ ε₀) ≤
      (3 + |t|) ^ ((d : ℝ) * convexityExp σ ε) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith [abs_nonneg t])
      (mul_le_mul_of_nonneg_left hexp_le (Nat.cast_nonneg d))
  have hsplit : C ^ convexityExp σ ε₀ = C ^ (-(ε - ε₀)) * C ^ convexityExp σ ε := by
    rw [← Real.rpow_add hC]
    congr 1
    rw [convexityExp, convexityExp]
    ring
  rw [hsplit, mul_assoc]
  exact mul_le_mul (le_max_right 1 _)
    (mul_le_mul_of_nonneg_left hht_le (Real.rpow_nonneg hC.le _))
    (by positivity) (by positivity)
/-- Complex Gaussian-exponential vertical-strip gauge interpolating polynomial boundary bounds. -/
noncomputable def stripGauge (R₀ η t₀ : ℝ) (w : ℂ) : ℂ :=
  Complex.exp ((w - (t₀ : ℂ) * I) ^ 2) *
    Complex.exp (((Real.log R₀ / 2 : ℝ) : ℂ) * (w - ((1 + η : ℝ) : ℂ)))
/-- `stripGauge R₀ η t₀` is entire (`Differentiable ℂ` on all of `ℂ`). -/
theorem differentiable_stripGauge (R₀ η t₀ : ℝ) : Differentiable ℂ (stripGauge R₀ η t₀) :=
  fun _ ↦ DifferentiableAt.mul (((differentiableAt_id.sub_const _).pow 2).cexp)
    (((differentiableAt_id.sub_const _).const_mul _).cexp)
/-- Norm formula for `stripGauge R₀ η t₀ w` for `0 < R₀`. -/
theorem norm_stripGauge_eq {R₀ : ℝ} (hR₀ : 0 < R₀) (η t₀ : ℝ) (w : ℂ) :
    ‖stripGauge R₀ η t₀ w‖ =
      Real.exp (w.re ^ 2 - (w.im - t₀) ^ 2) * R₀ ^ ((w.re - (1 + η)) / 2) := by
  rw [stripGauge, norm_mul, Complex.norm_exp, Complex.norm_exp]
  have hsq : ((w - (t₀ : ℂ) * I) ^ 2).re = w.re ^ 2 - (w.im - t₀) ^ 2 := by
    rw [sq, Complex.mul_re]
    simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, Complex.sub_im, Complex.mul_im, add_zero]
    ring
  have hlin : (((Real.log R₀ / 2 : ℝ) : ℂ) * (w - ((1 + η : ℝ) : ℂ))).re =
      Real.log R₀ * ((w.re - (1 + η)) / 2) := by
    rw [Complex.mul_re]
    simp only [Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.sub_re]
    ring
  rw [hsq, hlin, ← Real.rpow_def_of_pos hR₀]
private lemma rpow_three_add_le_exp_mul {K c : ℝ} (hK : 0 ≤ K) (hc : 0 < c) (y : ℝ) :
    (3 + |y|) ^ K ≤
      (((K + 1) / c) * Real.exp (3 * c / (K + 1))) ^ (K + 1) * Real.exp (c * |y|) := by
  have hstep1 : (3 + |y|) ^ K ≤ (3 + |y|) ^ (K + 1) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith [abs_nonneg y]) (by linarith)
  set lam : ℝ := c / (K + 1)
  have hK1 : 0 < K + 1 := by linarith
  have hlam : 0 < lam := div_pos hc hK1
  have hdiv : 3 + |y| ≤ (lam⁻¹ * Real.exp (3 * lam)) * Real.exp (lam * |y|) := by
    have h1 : 3 + |y| ≤ lam⁻¹ * Real.exp (lam * (3 + |y|)) :=
      (le_inv_mul_iff₀ hlam).mpr (by linarith [Real.add_one_le_exp (lam * (3 + |y|))])
    have hsplit : lam * (3 + |y|) = 3 * lam + lam * |y| := by ring
    refine h1.trans (le_of_eq ?_)
    rw [hsplit, Real.exp_add]
    ring
  have hrpow := Real.rpow_le_rpow (by positivity) hdiv hK1.le
  rw [Real.mul_rpow (by positivity) (Real.exp_pos _).le] at hrpow
  have hexp_pow : (Real.exp (lam * |y|)) ^ (K + 1) = Real.exp (c * |y|) := by
    rw [← Real.exp_mul]
    congr 1
    simp only [lam]
    field_simp [hK1.ne']
  have h3lam : 3 * lam = 3 * c / (K + 1) := by
    simp only [lam]
    ring
  rw [hexp_pow, inv_div c (K + 1), h3lam] at hrpow
  exact hstep1.trans hrpow
private lemma isBigO_stripGauge_mul_of_finiteOrder {a b R₀ η t₀ B₀ K : ℝ} {G : ℂ → ℂ}
    (hab : a < b) (hR₀ : 0 < R₀) (hB₀ : 0 < B₀) (hK : 0 ≤ K)
    (hG : ∀ w : ℂ, a < w.re → w.re < b → ‖G w‖ ≤ B₀ * Real.exp ((3 + |w.im|) ^ K)) :
    ∃ c < Real.pi / (b - a), ∃ B : ℝ,
      (fun w ↦ stripGauge R₀ η t₀ w * G w) =O[
        Filter.comap (abs ∘ Complex.im) Filter.atTop ⊓
          Filter.principal (Complex.re ⁻¹' Set.Ioo a b)]
        fun w ↦ Real.exp (B * Real.exp (c * |w.im|)) := by
  have hwidth : 0 < b - a := sub_pos.mpr hab
  set c : ℝ := Real.pi / (2 * (b - a))
  have hc_pos : 0 < c := div_pos Real.pi_pos (by linarith)
  have hc_lt : c < Real.pi / (b - a) := div_lt_div_of_pos_left Real.pi_pos hwidth (by linarith)
  set B₁ : ℝ := (((K + 1) / c) * Real.exp (3 * c / (K + 1))) ^ (K + 1)
  set M_re : ℝ := max (a ^ 2) (b ^ 2)
  set M_R : ℝ := max (R₀ ^ ((a - (1 + η)) / 2)) (R₀ ^ ((b - (1 + η)) / 2))
  refine ⟨c, hc_lt, B₁, Asymptotics.isBigO_iff.mpr ⟨Real.exp M_re * M_R * B₀, ?_⟩⟩
  rw [Filter.eventually_inf_principal]
  refine Filter.Eventually.of_forall fun w hw ↦ ?_
  rw [Set.mem_preimage, Set.mem_Ioo] at hw
  rw [norm_mul, norm_stripGauge_eq hR₀, Real.norm_of_nonneg (Real.exp_pos _).le]
  have hre_sq : w.re ^ 2 ≤ M_re := by
    rcases le_total 0 w.re with h0 | h0
    · exact (by nlinarith [hw.2] : w.re ^ 2 ≤ b ^ 2).trans (le_max_right _ _)
    · exact (by nlinarith [hw.1] : w.re ^ 2 ≤ a ^ 2).trans (le_max_left _ _)
  have hexp_le : Real.exp (w.re ^ 2 - (w.im - t₀) ^ 2) ≤ Real.exp M_re :=
    Real.exp_le_exp.mpr (by linarith [sq_nonneg (w.im - t₀)])
  have hrpow_le : R₀ ^ ((w.re - (1 + η)) / 2) ≤ M_R := by
    rcases le_or_gt 1 R₀ with hR1 | hR1
    · exact (Real.rpow_le_rpow_of_exponent_le hR1 (by linarith [hw.2])).trans (le_max_right _ _)
    · exact (Real.rpow_le_rpow_of_exponent_ge hR₀ hR1.le (by linarith [hw.1])).trans
        (le_max_left _ _)
  have hK_exp : Real.exp ((3 + |w.im|) ^ K) ≤ Real.exp (B₁ * Real.exp (c * |w.im|)) :=
    Real.exp_le_exp.mpr (rpow_three_add_le_exp_mul hK hc_pos w.im)
  calc
    Real.exp (w.re ^ 2 - (w.im - t₀) ^ 2) * R₀ ^ ((w.re - (1 + η)) / 2) * ‖G w‖
      ≤ (Real.exp M_re * M_R) * (B₀ * Real.exp ((3 + |w.im|) ^ K)) :=
        mul_le_mul (mul_le_mul hexp_le hrpow_le (by positivity) (by positivity))
          (hG w hw.1 hw.2) (norm_nonneg _) (by positivity)
    _ = (Real.exp M_re * M_R * B₀) * Real.exp ((3 + |w.im|) ^ K) := by ring
    _ ≤ (Real.exp M_re * M_R * B₀) * Real.exp (B₁ * Real.exp (c * |w.im|)) :=
        mul_le_mul_of_nonneg_left hK_exp (by positivity)
/-- **Vertical-Strip Phragmén–Lindelöf Polynomial Convexity Theorem** built on
`PhragmenLindelof.vertical_strip` via `stripGauge`. -/
theorem phragmen_strip_convexity (d : ℕ) {C ε M_L M_R : ℝ} {G : ℂ → ℂ} {s : ℂ}
    (hC : 0 < C) (hε : 0 < ε) (hML : 0 ≤ M_L)
    (hd : DiffContOnCl ℂ G (Complex.re ⁻¹' Set.Ioo (-(2 * ε)) (1 + 2 * ε)))
    (hgrow : ∃ B₀ > 0, ∃ K ≥ (0 : ℝ), ∀ w : ℂ, -(2 * ε) < w.re → w.re < 1 + 2 * ε →
      ‖G w‖ ≤ B₀ * Real.exp ((3 + |w.im|) ^ K))
    (hright : ∀ y : ℝ, ‖G (((1 + 2 * ε : ℝ) : ℂ) + (y : ℂ) * I)‖ ≤ M_R)
    (hleft : ∀ y : ℝ,
      ‖G (((-(2 * ε) : ℝ) : ℂ) + (y : ℂ) * I)‖ ≤
        M_L * (C * (3 + |y|) ^ d) ^ (1 / 2 + 2 * ε))
    (hs_lo : -(2 * ε) ≤ s.re) (hs_hi : s.re ≤ 1 + 2 * ε) :
    ‖G s‖ ≤
      max (M_R * Real.exp ((1 + 2 * ε) ^ 2))
        (M_L * Real.exp (4 * ε ^ 2 + ((d : ℝ) * (1 / 2 + 2 * ε)) ^ 2 / 4)) *
        convexityMaj d C s.re s.im ε := by
  set R₀ : ℝ := C * (3 + |s.im|) ^ d
  have hR₀ : 0 < R₀ := by positivity
  set α : ℝ := (d : ℝ) * (1 / 2 + 2 * ε)
  have hα : 0 ≤ α := by positivity
  set C_bd : ℝ := max (M_R * Real.exp ((1 + 2 * ε) ^ 2))
    (M_L * Real.exp (4 * ε ^ 2 + α ^ 2 / 4))
  set H : ℂ → ℂ := fun w ↦ stripGauge R₀ (2 * ε) s.im w * G w
  have hHd : DiffContOnCl ℂ H (Complex.re ⁻¹' Set.Ioo (-(2 * ε)) (1 + 2 * ε)) :=
    (differentiable_stripGauge R₀ (2 * ε) s.im).diffContOnCl.smul hd
  rcases hgrow with ⟨B₀, hB₀, K, hK, hG_grow⟩
  have hHB := isBigO_stripGauge_mul_of_finiteOrder (η := 2 * ε) (t₀ := s.im)
    (by linarith : -(2 * ε) < 1 + 2 * ε) hR₀ hB₀ hK hG_grow
  have hre_im : ∀ (x : ℝ) (w : ℂ), w.re = x → w = ((x : ℝ) : ℂ) + (w.im : ℂ) * I :=
    fun x w hw ↦ Complex.ext (by simpa using hw) (by simp)
  have hH_right : ∀ w : ℂ, w.re = 1 + 2 * ε → ‖H w‖ ≤ C_bd := fun w hw ↦ by
    rw [norm_mul, norm_stripGauge_eq hR₀, hw, sub_self, zero_div, Real.rpow_zero, mul_one,
      congr_arg G (hre_im (1 + 2 * ε) w hw)]
    have hg_le : Real.exp ((1 + 2 * ε) ^ 2 - (w.im - s.im) ^ 2) ≤ Real.exp ((1 + 2 * ε) ^ 2) :=
      Real.exp_le_exp.mpr (by linarith [sq_nonneg (w.im - s.im)])
    have hprod := mul_le_mul hg_le (hright w.im) (norm_nonneg _) (Real.exp_pos _).le
    rw [mul_comm (Real.exp ((1 + 2 * ε) ^ 2)) M_R] at hprod
    exact hprod.trans (le_max_left _ _)
  have hH_left : ∀ w : ℂ, w.re = -(2 * ε) → ‖H w‖ ≤ C_bd := fun w hw ↦ by
    rw [norm_mul, norm_stripGauge_eq hR₀, hw]
    have h1 : (-(2 * ε)) ^ 2 = (2 * ε) ^ 2 := by ring
    have h2 : (-(2 * ε) - (1 + 2 * ε)) / 2 = -(1 / 2 + 2 * ε) := by ring
    rw [h1, h2]
    have hf : ‖G w‖ ≤ M_L * (C * (3 + |w.im|) ^ d) ^ (1 / 2 + 2 * ε) := by
      rw [congr_arg G (hre_im (-(2 * ε)) w hw)]
      exact hleft w.im
    set u : ℝ := w.im - s.im
    have him_le : 3 + |w.im| ≤ Real.exp |u| * (3 + |s.im|) := by
      have hsum : w.im = s.im + u := by ring
      have htri : |w.im| ≤ |s.im| + |u| := hsum ▸ abs_add_le s.im u
      nlinarith [Real.add_one_le_exp |u|, abs_nonneg s.im, abs_nonneg u]
    have hcancel : R₀ ^ (-(1 / 2 + 2 * ε)) * (C * (3 + |w.im|) ^ d) ^ (1 / 2 + 2 * ε) =
        ((3 + |w.im|) / (3 + |s.im|)) ^ α := by
      simp only [R₀, α]
      rw [Real.rpow_neg (by positivity), ← div_eq_inv_mul,
        ← Real.div_rpow (by positivity) (by positivity), mul_div_mul_left _ _ hC.ne',
        ← div_pow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    have hratio_exp : ((3 + |w.im|) / (3 + |s.im|)) ^ α ≤ Real.exp (α * |u|) := by
      have hdiv_le : (3 + |w.im|) / (3 + |s.im|) ≤ Real.exp |u| :=
        (div_le_iff₀ (by positivity)).mpr him_le
      refine (Real.rpow_le_rpow (by positivity) hdiv_le hα).trans ?_
      rw [← Real.exp_mul, mul_comm]
    have hgauss_quad : Real.exp ((2 * ε) ^ 2 - u ^ 2) * Real.exp (α * |u|) ≤
        Real.exp (4 * ε ^ 2 + α ^ 2 / 4) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by nlinarith [sq_nonneg (|u| - α / 2), sq_abs u])
    calc
      Real.exp ((2 * ε) ^ 2 - u ^ 2) * R₀ ^ (-(1 / 2 + 2 * ε)) * ‖G w‖
        ≤ Real.exp ((2 * ε) ^ 2 - u ^ 2) * R₀ ^ (-(1 / 2 + 2 * ε)) *
            (M_L * (C * (3 + |w.im|) ^ d) ^ (1 / 2 + 2 * ε)) :=
          mul_le_mul_of_nonneg_left hf (by positivity)
      _ = M_L * (Real.exp ((2 * ε) ^ 2 - u ^ 2) * ((3 + |w.im|) / (3 + |s.im|)) ^ α) := by
          rw [← hcancel]
          ring
      _ ≤ M_L * (Real.exp ((2 * ε) ^ 2 - u ^ 2) * Real.exp (α * |u|)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hratio_exp (Real.exp_pos _).le) hML
      _ ≤ M_L * Real.exp (4 * ε ^ 2 + α ^ 2 / 4) :=
          mul_le_mul_of_nonneg_left hgauss_quad hML
      _ ≤ C_bd := le_max_right _ _
  have hHs : ‖H s‖ ≤ C_bd :=
    PhragmenLindelof.vertical_strip hHd hHB hH_left hH_right hs_lo hs_hi
  have hcenter : R₀ ^ (-convexityExp s.re ε) ≤ ‖stripGauge R₀ (2 * ε) s.im s‖ := by
    rw [norm_stripGauge_eq hR₀, sub_self]
    have h0 : s.re ^ 2 - (0 : ℝ) ^ 2 = s.re ^ 2 := by ring
    have heq : (s.re - (1 + 2 * ε)) / 2 = -convexityExp s.re ε := by
      rw [convexityExp]
      ring
    rw [h0, heq]
    exact le_mul_of_one_le_left (Real.rpow_nonneg hR₀.le _) (Real.one_le_exp (sq_nonneg s.re))
  have hcomb : R₀ ^ (-convexityExp s.re ε) * ‖G s‖ ≤ C_bd := by
    refine (?_ : R₀ ^ (-convexityExp s.re ε) * ‖G s‖ ≤ ‖H s‖).trans hHs
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right hcenter (norm_nonneg _)
  rw [Real.rpow_neg hR₀.le, inv_mul_le_iff₀ (Real.rpow_pos_of_pos hR₀ _)] at hcomb
  rwa [mul_comm] at hcomb

end StripInterpolation

/-! ### 5. Removable-Singularity Continuation and Molteni–Li Rankin–Selberg Convexity -/

section RankinConvexity
/-- Regularized Rankin–Selberg `L`-function updating `(s - 1)^δ L(s)` at `s = 1`. -/
noncomputable def regLFunc {F : Type*} [Field F] {m n : ℕ}
    (R : RankinSelbergPair F m n) : ℂ → ℂ :=
  Function.update (fun s ↦ (s - 1) ^ R.poleOrder * R.lFunc s) 1 R.leadingAtOne
@[scoped simp]
theorem regLFunc_one {F : Type*} [Field F] {m n : ℕ} (R : RankinSelbergPair F m n) :
    regLFunc R 1 = R.leadingAtOne := by simp [regLFunc]
/-- Away from `s = 1`, `regLFunc R s` coincides with `(s - 1)^δ L(s)`. -/
theorem regLFunc_of_ne_one {F : Type*} [Field F] {m n : ℕ}
    (R : RankinSelbergPair F m n) {s : ℂ} (hs : s ≠ 1) :
    regLFunc R s = (s - 1) ^ R.poleOrder * R.lFunc s := Function.update_of_ne hs _ _
/-- Under `R.poleOrder ≤ 1` and the punctured guard `R.poleOrder = 1 → s ≠ 1`,
`(s - 1)^δ L(s) = regLFunc R s`. -/
theorem regLFunc_eq_mul_of_punc {F : Type*} [Field F] {m n : ℕ}
    (R : RankinSelbergPair F m n) (hpole : R.poleOrder ≤ 1)
    (hzero : R.poleOrder = 0 → R.lFunc 1 = R.leadingAtOne)
    {s : ℂ} (hs : R.poleOrder = 1 → s ≠ 1) :
    (s - 1) ^ R.poleOrder * R.lFunc s = regLFunc R s := by
  rcases eq_or_ne s 1 with rfl | hne
  · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hpole with hp | hp
    · rw [regLFunc_one, hp, pow_zero, one_mul, hzero hp]
    · exact absurd rfl (hs hp)
  · exact (regLFunc_of_ne_one R hne).symm
/-- Meromorphic continuation, leading Laurent limit at `s = 1`, and finite-order vertical growth. -/
def HasStripContinuation {F : Type*} [Field F] {m n : ℕ}
    (R : RankinSelbergPair F m n) : Prop :=
  DifferentiableOn ℂ R.lFunc ({s : ℂ | -1 / 2 < s.re} \ {1}) ∧
    Tendsto (fun s ↦ (s - 1) ^ R.poleOrder * R.lFunc s) (𝓝[≠] 1) (𝓝 R.leadingAtOne) ∧
    (R.poleOrder = 0 → R.lFunc 1 = R.leadingAtOne) ∧
    (∃ B₀ > 0, ∃ K ≥ (0 : ℝ), ∀ s : ℂ, -1 / 2 < s.re → s.re < 2 → s ≠ 1 →
      ‖(s - 1) ^ R.poleOrder * R.lFunc s‖ ≤ B₀ * Real.exp ((3 + |s.im|) ^ K))
/-- Schwarz contragredient symmetry, Molteni's right-edge upper bound, and functional-equation
Stirling shift for all `0 < η ≤ 3 / 8`. -/
def HasEdgeShiftBounds {F : Type*} [Field F] [NumberField F] {m n : ℕ}
    (R : RankinSelbergPair F m n) : Prop :=
  (∀ s : ℂ, s ≠ 1 → R.dualLFunc s = starRingEnd ℂ (R.lFunc (starRingEnd ℂ s))) ∧
    ∀ η : ℝ, 0 < η → η ≤ 3 / 8 → ∃ M_R > 0, ∃ K_FE > 0,
      (∀ t : ℝ,
        ‖(((1 + η : ℝ) : ℂ) + (t : ℂ) * I - 1) ^ R.poleOrder *
          R.lFunc (((1 + η : ℝ) : ℂ) + (t : ℂ) * I)‖ ≤ M_R) ∧
      (∀ t : ℝ,
        ‖(((-η : ℝ) : ℂ) + (t : ℂ) * I - 1) ^ R.poleOrder *
          R.lFunc (((-η : ℝ) : ℂ) + (t : ℂ) * I)‖ ≤
            K_FE * (R.conductor * (3 + |t|) ^ (m * n * Module.finrank ℚ F)) ^ (1 / 2 + η) *
              ‖(((1 + η : ℝ) : ℂ) - (t : ℂ) * I - 1) ^ R.poleOrder *
                R.dualLFunc (((1 + η : ℝ) : ℂ) - (t : ℂ) * I)‖)
/-- Unbundled predicate for a cuspidal Rankin–Selberg pair without assuming Ramanujan. -/
def IsCuspidalRankinPair {F : Type*} [Field F] [NumberField F] {m n : ℕ}
    (R : RankinSelbergPair F m n) : Prop :=
  (2 ≤ m ∧ 2 ≤ n ∧ 0 < R.conductor ∧ R.poleOrder ≤ 1) ∧
    HasArchBounds R ∧ HasStripContinuation R ∧ HasEdgeShiftBounds R
/-- By Riemann's removable singularity theorem, `regLFunc R` is complex-differentiable across
`s = 1` throughout `{s : ℂ | -1 / 2 < s.re}`. -/
theorem differentiableOn_regLFunc {F : Type*} [Field F] {m n : ℕ}
    {R : RankinSelbergPair F m n} (hcont : HasStripContinuation R) :
    DifferentiableOn ℂ (regLFunc R) {s : ℂ | -1 / 2 < s.re} := by
  have hopen : IsOpen {s : ℂ | -1 / 2 < s.re} := isOpen_lt continuous_const Complex.continuous_re
  have hmem : (1 : ℂ) ∈ {s : ℂ | -1 / 2 < s.re} := by
    simp only [Set.mem_ofPred_eq, Complex.one_re]
    norm_num
  refine (Complex.differentiableOn_compl_singleton_and_continuousAt_iff
    (hopen.mem_nhds hmem)).mp ⟨?_, ?_⟩
  · refine (((differentiableOn_id.sub (differentiableOn_const 1)).pow R.poleOrder).mul
      hcont.1).congr fun z hz ↦ regLFunc_of_ne_one R hz.2
  · rw [regLFunc, continuousAt_update_same]
    exact hcont.2.1
/-- For every `0 < η ≤ 3 / 8`, `regLFunc R` is `DiffContOnCl ℂ` on `-η < Re(s) < 1 + η`. -/
theorem diffContOnCl_regLFunc {F : Type*} [Field F] {m n : ℕ}
    {R : RankinSelbergPair F m n} (hcont : HasStripContinuation R)
    {η : ℝ} (hη0 : 0 < η) (hη : η ≤ 3 / 8) :
    DiffContOnCl ℂ (regLFunc R) (Complex.re ⁻¹' Set.Ioo (-η) (1 + η)) := by
  have hdiff := differentiableOn_regLFunc hcont
  have hab : -η < 1 + η := by linarith
  have hsub : closure (Complex.re ⁻¹' Set.Ioo (-η) (1 + η)) ⊆ {s : ℂ | -1 / 2 < s.re} :=
    fun z hz ↦ by
      have hz_cl := Complex.continuous_re.closure_preimage_subset (Set.Ioo (-η) (1 + η)) hz
      rw [closure_Ioo hab.ne, Set.mem_preimage, Set.mem_Icc] at hz_cl
      simp only [Set.mem_ofPred_eq]
      linarith [hz_cl.1]
  exact ⟨hdiff.mono (subset_closure.trans hsub), hdiff.continuousOn.mono hsub⟩
/-- Under `HasEdgeShiftBounds R`, the contragredient right-edge norm at `1 + η - i t` equals the
primal right-edge norm at `1 + η + i t`. -/
theorem norm_dual_right_edge_eq {F : Type*} [Field F] [NumberField F] {m n : ℕ}
    {R : RankinSelbergPair F m n} (hed : HasEdgeShiftBounds R) {η : ℝ} (hη : 0 < η) (t : ℝ) :
    ‖(((1 + η : ℝ) : ℂ) - (t : ℂ) * I - 1) ^ R.poleOrder *
      R.dualLFunc (((1 + η : ℝ) : ℂ) - (t : ℂ) * I)‖ =
        ‖(((1 + η : ℝ) : ℂ) + (t : ℂ) * I - 1) ^ R.poleOrder *
          R.lFunc (((1 + η : ℝ) : ℂ) + (t : ℂ) * I)‖ := by
  set w : ℂ := ((1 + η : ℝ) : ℂ) - (t : ℂ) * I
  have hw_ne : w ≠ 1 := fun h1 ↦ by
    have hre : w.re = 1 := congr_arg Complex.re h1
    simp only [w, Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, mul_one, sub_zero] at hre
    linarith
  have hconj_w : starRingEnd ℂ w = ((1 + η : ℝ) : ℂ) + (t : ℂ) * I := by simp [w]
  rw [hed.1 w hw_ne, hconj_w]
  have hconj_sub : (((1 + η : ℝ) : ℂ) + (t : ℂ) * I - 1) = starRingEnd ℂ (w - 1) := by simp [w]
  rw [norm_mul, norm_mul, Complex.norm_conj, hconj_sub, norm_pow, norm_pow, Complex.norm_conj]
private lemma finiteOrder_regLFunc_on_strip {F : Type*} [Field F] {m n : ℕ}
    {R : RankinSelbergPair F m n} (hcont : HasStripContinuation R) {η : ℝ} (hη : η ≤ 3 / 8) :
    ∃ B₀ > 0, ∃ K ≥ (0 : ℝ), ∀ w : ℂ, -η < w.re → w.re < 1 + η →
      ‖regLFunc R w‖ ≤ B₀ * Real.exp ((3 + |w.im|) ^ K) := by
  rcases hcont.2.2.2 with ⟨B₀, hB₀, K, hK, hbd⟩
  refine ⟨B₀ + ‖R.leadingAtOne‖, by positivity, K, hK, fun w hw_lo hw_hi ↦ ?_⟩
  rcases eq_or_ne w 1 with rfl | hne
  · rw [regLFunc_one]
    have hexp_ge : 1 ≤ Real.exp ((3 + |(1 : ℂ).im|) ^ K) := Real.one_le_exp (by positivity)
    exact (by linarith : ‖R.leadingAtOne‖ ≤ (B₀ + ‖R.leadingAtOne‖) * 1).trans
      (mul_le_mul_of_nonneg_left hexp_ge (by positivity))
  · rw [regLFunc_of_ne_one R hne]
    exact (hbd w (by linarith) (by linarith) hne).trans
      (mul_le_mul_of_nonneg_right (by linarith [norm_nonneg R.leadingAtOne]) (Real.exp_pos _).le)
/-- **Molteni–Li Convexity Bound for `regLFunc R`** across all `0 ≤ Re(s) ≤ 1`. -/
theorem rankin_regLFunc_convexity {F : Type*} [Field F] [NumberField F] {m n : ℕ}
    {R : RankinSelbergPair F m n} (hR : IsCuspidalRankinPair R) {ε : ℝ} (hε : 0 < ε) :
    ∃ c > 0, ∀ s : ℂ, 0 ≤ s.re → s.re ≤ 1 →
      ‖regLFunc R s‖ ≤
        c * convexityMaj (m * n * Module.finrank ℚ F) R.conductor s.re s.im ε := by
  have hC : 0 < R.conductor := hR.1.2.2.1
  set ε₀ : ℝ := min ε (1 / 8)
  have hε₀_pos : 0 < ε₀ := lt_min hε (by norm_num)
  have hε₀_le : ε₀ ≤ ε := min_le_left _ _
  have h2ε₀_le : 2 * ε₀ ≤ 3 / 8 := by linarith [min_le_right ε (1 / 8)]
  obtain ⟨M_R, hMR, K_FE, hKFE, hright_raw, hfe_raw⟩ :=
    hR.2.2.2.2 (2 * ε₀) (by linarith) h2ε₀_le
  set d : ℕ := m * n * Module.finrank ℚ F
  set M_L : ℝ := K_FE * M_R
  have hML_pos : 0 < M_L := mul_pos hKFE hMR
  set C₀ : ℝ := max (M_R * Real.exp ((1 + 2 * ε₀) ^ 2))
    (M_L * Real.exp (4 * ε₀ ^ 2 + ((d : ℝ) * (1 / 2 + 2 * ε₀)) ^ 2 / 4))
  have hC₀_pos : 0 < C₀ := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  set c : ℝ := C₀ * max 1 (R.conductor ^ (-(ε - ε₀)))
  refine ⟨c, mul_pos hC₀_pos (lt_of_lt_of_le zero_lt_one (le_max_left _ _)), fun s hs0 hs1 ↦ ?_⟩
  have hne_line : ∀ (x y : ℝ), x ≠ 1 → ((x : ℝ) : ℂ) + (y : ℂ) * I ≠ 1 := fun x y hx heq ↦
    hx (by simpa using congr_arg Complex.re heq)
  have hright : ∀ y : ℝ, ‖regLFunc R (((1 + 2 * ε₀ : ℝ) : ℂ) + (y : ℂ) * I)‖ ≤ M_R := fun y ↦ by
    rw [regLFunc_of_ne_one R (hne_line _ y (by linarith))]
    exact hright_raw y
  have hleft : ∀ y : ℝ,
      ‖regLFunc R (((-(2 * ε₀) : ℝ) : ℂ) + (y : ℂ) * I)‖ ≤
        M_L * (R.conductor * (3 + |y|) ^ d) ^ (1 / 2 + 2 * ε₀) := fun y ↦ by
    rw [regLFunc_of_ne_one R (hne_line _ y (by linarith))]
    have hfe := hfe_raw y
    rw [norm_dual_right_edge_eq hR.2.2.2 (by linarith) y] at hfe
    refine (hfe.trans (mul_le_mul_of_nonneg_left (hright_raw y) (by positivity))).trans_eq ?_
    simp only [M_L]
    ring
  have hstrip := phragmen_strip_convexity d hC hε₀_pos hML_pos.le
    (diffContOnCl_regLFunc hR.2.2.1 (by linarith) h2ε₀_le)
    (finiteOrder_regLFunc_on_strip hR.2.2.1 h2ε₀_le) hright hleft (by linarith) (by linarith)
  calc
    ‖regLFunc R s‖ ≤ C₀ * convexityMaj d R.conductor s.re s.im ε₀ := hstrip
    _ ≤ C₀ * (max 1 (R.conductor ^ (-(ε - ε₀))) * convexityMaj d R.conductor s.re s.im ε) :=
        mul_le_mul_of_nonneg_left
          (convexityMaj_eps_shift_le d (σ := s.re) (t := s.im) hC hε₀_le) hC₀_pos.le
    _ = c * convexityMaj d R.conductor s.re s.im ε := by
        simp only [c]
        ring
/-- **Molteni–Li Phragmén–Lindelöf Convexity Bound for Rankin–Selberg `L`-Functions** on
`0 ≤ Re(s) ≤ 1` (with `s ≠ 1` when `δ = 1`) without assuming Ramanujan. -/
theorem rankin_selberg_convexity {F : Type*} [Field F] [NumberField F] {m n : ℕ}
    {R : RankinSelbergPair F m n} (hR : IsCuspidalRankinPair R) {ε : ℝ} (hε : 0 < ε) :
    ∃ c > 0, ∀ s : ℂ, 0 ≤ s.re → s.re ≤ 1 → (R.poleOrder = 1 → s ≠ 1) →
      ‖(s - 1) ^ R.poleOrder * R.lFunc s‖ ≤
        c * (R.conductor * (3 + |s.im|) ^ (m * n * Module.finrank ℚ F)) ^
          ((1 - s.re) / 2 + ε) := by
  obtain ⟨c, hc, hbd⟩ := rankin_regLFunc_convexity hR hε
  refine ⟨c, hc, fun s hs0 hs1 hpunc ↦ ?_⟩
  rw [regLFunc_eq_mul_of_punc R hR.1.2.2.2 hR.2.2.1.2.2.1 hpunc]
  exact hbd s hs0 hs1
/-- Upper bound on the leading Laurent coefficient `leadingAtOne` at `s = 1`. -/
theorem rankin_leadingAtOne_bound {F : Type*} [Field F] [NumberField F] {m n : ℕ}
    {R : RankinSelbergPair F m n} (hR : IsCuspidalRankinPair R) {ε : ℝ} (hε : 0 < ε) :
    ∃ c > 0,
      ‖R.leadingAtOne‖ ≤ c * (R.conductor * (3 : ℝ) ^ (m * n * Module.finrank ℚ F)) ^ ε := by
  obtain ⟨c, hc, hbd⟩ := rankin_regLFunc_convexity hR hε
  exact ⟨c, hc, by simpa [convexityMaj] using hbd 1 (by norm_num) (by norm_num)⟩
/-- **Central-Line (`σ = 1 / 2`) Rankin–Selberg Convexity Specialization**. -/
theorem rankin_central_convexity {F : Type*} [Field F] [NumberField F] {m n : ℕ}
    {R : RankinSelbergPair F m n} (hR : IsCuspidalRankinPair R) {ε : ℝ} (hε : 0 < ε) :
    ∃ c > 0, ∀ t : ℝ,
      ‖(((1 / 2 : ℝ) : ℂ) + (t : ℂ) * I - 1) ^ R.poleOrder *
        R.lFunc (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * I)‖ ≤
          c * R.conductor ^ (1 / 4 + ε) *
            (3 + |t|) ^ ((m * n * Module.finrank ℚ F : ℝ) * (1 / 4 + ε)) := by
  obtain ⟨c, hc, hbd⟩ := rankin_selberg_convexity hR hε
  refine ⟨c, hc, fun t ↦ ?_⟩
  set s : ℂ := ((1 / 2 : ℝ) : ℂ) + (t : ℂ) * I
  have hs_re : s.re = 1 / 2 := by simp [s]
  have hs_im : s.im = t := by simp [s]
  have hs_ne : s ≠ 1 := fun heq ↦ by
    have hre := congr_arg Complex.re heq
    rw [hs_re, Complex.one_re] at hre
    norm_num at hre
  have hmain := hbd s (by linarith [hs_re]) (by linarith [hs_re]) (fun _ ↦ hs_ne)
  rw [hs_re, hs_im] at hmain
  have hexp_eq : (1 - (1 / 2 : ℝ)) / 2 + ε = 1 / 4 + ε := by ring
  rw [hexp_eq] at hmain
  have hfac := convexityMaj_eq_mul_rpow (m * n * Module.finrank ℚ F) hR.1.2.2.1 (1 / 2) t ε
  simp only [convexityMaj, convexityExp_half, Nat.cast_mul] at hfac
  rwa [hfac, ← mul_assoc] at hmain
/-- **Edge-of-Strip (`σ = 1`) Molteni–Li Upper Bound** (with `t ≠ 0` when `δ = 1`). -/
theorem rankin_edge_upper_bound {F : Type*} [Field F] [NumberField F] {m n : ℕ}
    {R : RankinSelbergPair F m n} (hR : IsCuspidalRankinPair R) {ε : ℝ} (hε : 0 < ε) :
    ∃ c > 0, ∀ t : ℝ, (R.poleOrder = 1 → t ≠ 0) →
      ‖(((1 : ℝ) : ℂ) + (t : ℂ) * I - 1) ^ R.poleOrder *
        R.lFunc (((1 : ℝ) : ℂ) + (t : ℂ) * I)‖ ≤
          c * (R.conductor * (3 + |t|) ^ (m * n * Module.finrank ℚ F)) ^ ε := by
  obtain ⟨c, hc, hbd⟩ := rankin_selberg_convexity hR hε
  refine ⟨c, hc, fun t ht ↦ ?_⟩
  set s : ℂ := ((1 : ℝ) : ℂ) + (t : ℂ) * I
  have hs_re : s.re = 1 := by simp [s]
  have hs_im : s.im = t := by simp [s]
  have hs_punc : R.poleOrder = 1 → s ≠ 1 := fun hp heq ↦
    ht hp (by simpa [s] using congr_arg Complex.im heq)
  have hmain := hbd s (by linarith [hs_re]) (le_of_eq hs_re) hs_punc
  rw [hs_re, hs_im] at hmain
  have hexp_eq : (1 - (1 : ℝ)) / 2 + ε = ε := by ring
  rwa [hexp_eq] at hmain
/-- Contragredient Rankin–Selberg pair `π̃₁ × π₂` of rank `(n, m)`. -/
def contragredientPair {F : Type*} [Field F] {m n : ℕ}
    (R : RankinSelbergPair F m n) : RankinSelbergPair F n m :=
  ⟨R.conductor, R.poleOrder, starRingEnd ℂ R.leadingAtOne, R.dualLFunc, R.lFunc,
    fun v j i ↦ starRingEnd ℂ (R.archShift v i j)⟩
@[scoped simp]
theorem conductor_contragredient {F : Type*} [Field F] {m n : ℕ}
    (R : RankinSelbergPair F m n) : (contragredientPair R).conductor = R.conductor := rfl
@[scoped simp]
theorem poleOrder_contragredient {F : Type*} [Field F] {m n : ℕ}
    (R : RankinSelbergPair F m n) : (contragredientPair R).poleOrder = R.poleOrder := rfl
/-- Contragredient duality is involutive (`contragredientPair (contragredientPair R) = R`). -/
theorem contragredient_involutive {F : Type*} [Field F] {m n : ℕ}
    (R : RankinSelbergPair F m n) : contragredientPair (contragredientPair R) = R := by
  refine RankinSelbergPair.ext rfl rfl (Complex.conj_conj _) rfl rfl ?_
  funext v i j
  exact Complex.conj_conj _
/-- Contragredient Rankin–Selberg convexity bound on `‖(s - 1)^δ R.dualLFunc s‖` (`s ≠ 1`). -/
theorem rankin_contragredient_bound {F : Type*} [Field F] [NumberField F] {m n : ℕ}
    {R : RankinSelbergPair F m n} (hR : IsCuspidalRankinPair R) {ε : ℝ} (hε : 0 < ε) :
    ∃ c > 0, ∀ s : ℂ, 0 ≤ s.re → s.re ≤ 1 → s ≠ 1 →
      ‖(s - 1) ^ R.poleOrder * (contragredientPair R).lFunc s‖ ≤
        c * convexityMaj (n * m * Module.finrank ℚ F)
          (contragredientPair R).conductor s.re s.im ε := by
  obtain ⟨c, hc, hbd⟩ := rankin_selberg_convexity hR hε
  refine ⟨c, hc, fun s hs0 hs1 hne ↦ ?_⟩
  change ‖(s - 1) ^ R.poleOrder * R.dualLFunc s‖ ≤ _
  rw [hR.2.2.2.1 s hne]
  have hconj_ne : starRingEnd ℂ s ≠ 1 := fun h1 ↦
    hne (by simpa using congr_arg (starRingEnd ℂ) h1)
  have hnorm_eq : ‖(s - 1) ^ R.poleOrder * starRingEnd ℂ (R.lFunc (starRingEnd ℂ s))‖ =
      ‖(starRingEnd ℂ s - 1) ^ R.poleOrder * R.lFunc (starRingEnd ℂ s)‖ := by
    rw [norm_mul, norm_mul, Complex.norm_conj, norm_pow, norm_pow]
    have hsub : starRingEnd ℂ (s - 1) = starRingEnd ℂ s - 1 := by simp
    rw [← hsub, Complex.norm_conj]
  rw [hnorm_eq]
  have hmain := hbd (starRingEnd ℂ s) (by simpa using hs0) (by simpa using hs1)
    (fun _ ↦ hconj_ne)
  have hmaj_eq : (R.conductor * (3 + |(starRingEnd ℂ s).im|) ^
      (m * n * Module.finrank ℚ F)) ^ ((1 - (starRingEnd ℂ s).re) / 2 + ε) =
        convexityMaj (n * m * Module.finrank ℚ F) R.conductor s.re s.im ε := by
    simp [convexityMaj, convexityExp, Nat.mul_comm m n]
  rwa [hmaj_eq] at hmain
/-- Conductor-scaled Rankin–Selberg pair multiplying `conductor` by `κ`. -/
def scaleConductor {F : Type*} [Field F] {m n : ℕ}
    (R : RankinSelbergPair F m n) (κ : ℝ) : RankinSelbergPair F m n :=
  ⟨κ * R.conductor, R.poleOrder, R.leadingAtOne, R.lFunc, R.dualLFunc, R.archShift⟩
@[scoped simp]
theorem conductor_scaleConductor {F : Type*} [Field F] {m n : ℕ}
    (R : RankinSelbergPair F m n) (κ : ℝ) :
    (scaleConductor R κ).conductor = κ * R.conductor := rfl
/-- Exact scaling law of `convexityMaj` under `scaleConductor R κ` for `0 < κ, R.conductor`. -/
theorem convexityMaj_scaleConductor (d : ℕ) {F : Type*} [Field F] {m n : ℕ}
    (R : RankinSelbergPair F m n) {κ : ℝ} (hκ : 0 < κ) (hC : 0 < R.conductor) (σ t ε : ℝ) :
    convexityMaj d (scaleConductor R κ).conductor σ t ε =
      κ ^ convexityExp σ ε * convexityMaj d R.conductor σ t ε := by
  rw [conductor_scaleConductor, convexityMaj, convexityMaj, mul_assoc]
  exact Real.mul_rpow hκ.le (by positivity)
/-- Scaling `conductor` by any factor `κ ≥ 1` preserves `IsCuspidalRankinPair`. -/
theorem isCuspidal_scaleConductor {F : Type*} [Field F] [NumberField F] {m n : ℕ}
    {R : RankinSelbergPair F m n} (hR : IsCuspidalRankinPair R) {κ : ℝ} (hκ : 1 ≤ κ) :
    IsCuspidalRankinPair (scaleConductor R κ) := by
  have hC : 0 < R.conductor := hR.1.2.2.1
  have hC_le : R.conductor ≤ κ * R.conductor := by nlinarith
  refine ⟨⟨hR.1.1, hR.1.2.1, mul_pos (zero_lt_one.trans_le hκ) hC, hR.1.2.2.2⟩,
    fun v i j ↦ ⟨(hR.2.1 v i j).1, (hR.2.1 v i j).2.trans hC_le⟩, hR.2.2.1, ⟨hR.2.2.2.1, ?_⟩⟩
  intro η hη0 hη1
  obtain ⟨M_R, hMR, K_FE, hKFE, hr, hl⟩ := hR.2.2.2.2 η hη0 hη1
  refine ⟨M_R, hMR, K_FE, hKFE, hr, fun t ↦ (hl t).trans ?_⟩
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hKFE.le) (norm_nonneg _)
  exact Real.rpow_le_rpow (by positivity)
    (mul_le_mul_of_nonneg_right hC_le (by positivity)) (by positivity)

end RankinConvexity

/-! ### 6. Closed Higher-Rank Ground Producers and Ground Theorems -/

section GroundProducers
/-- Closed rank-`(2, 3)` local Satake pair at `q = 5` with `|α_0| = 6 / 5 > 1` (non-Ramanujan). -/
noncomputable def groundSatake23 : LocalSatakePair 2 3 where
  normBase := 5
  leftTheta := lrsExponent 2
  rightTheta := lrsExponent 3
  leftSatake := fun i ↦ ((6 : ℂ) / 5) * ((25 : ℂ) / 36) ^ (i : ℕ)
  rightSatake := fun j ↦ ((5 : ℂ) / 4) * (I * (3 : ℂ) / 4) ^ (j : ℕ)
/-- Closed rank-`(3, 4)` local Satake pair at `q = 11` with `|α_0| = 3 / 2 > 1` (non-Ramanujan). -/
noncomputable def groundSatake34 : LocalSatakePair 3 4 where
  normBase := 11
  leftTheta := lrsExponent 3
  rightTheta := lrsExponent 4
  leftSatake := fun i ↦ ((3 : ℂ) / 2) * (I * (2 : ℂ) / 3) ^ (i : ℕ)
  rightSatake := fun j ↦ ((4 : ℂ) / 3) * (I * (3 : ℂ) / 5) ^ (j : ℕ)
private lemma norm_const_mul_pow_le {c B : ℝ} {w : ℂ} (hc : 0 ≤ c) (hcB : c ≤ B)
    (hw : ‖w‖ ≤ 1) (k : ℕ) : ‖((c : ℝ) : ℂ) * w ^ k‖ ≤ B := by
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hc, norm_pow]
  exact (mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg _) hw) hc).trans
    ((mul_one c).trans_le hcB)
private lemma rpow_ge_of_pow_le {c q θ : ℝ} {k : ℕ} (hc : 0 ≤ c) (hq : 0 ≤ q) (hk : 0 < k)
    (hpow : c ^ k ≤ q ^ (θ * (k : ℝ))) : c ≤ q ^ θ := by
  have hkR : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  rw [← Real.rpow_le_rpow_iff hc (Real.rpow_nonneg hq _) hkR, ← Real.rpow_mul hq, Real.rpow_natCast]
  exact hpow
/-- `groundSatake23` violates Ramanujan (`|α_0| = 6 / 5 > 1`) with non-constant Satake tuple. -/
theorem nonRamanujan_groundSatake23 :
    1 < ‖groundSatake23.leftSatake 0‖ ∧
      groundSatake23.leftSatake 0 ≠ groundSatake23.leftSatake 1 := by
  refine ⟨?_, fun heq ↦ ?_⟩
  · simp only [groundSatake23, Fin.val_zero, pow_zero, mul_one]
    norm_num
  · have hre := congr_arg Complex.re heq
    simp only [groundSatake23, Fin.val_zero, Fin.val_one, pow_zero, pow_one, mul_one] at hre
    norm_num at hre
/-- `groundSatake23` is a valid cuspidal local Satake pair (`IsCuspidalSatakePair`). -/
theorem isCuspidalSatake_ground23 : IsCuspidalSatakePair groundSatake23 := by
  refine ⟨by norm_num [groundSatake23], hasSubhalfTheta_lrsExponent (by decide),
    hasSubhalfTheta_lrsExponent (by decide), ⟨fun i ↦ ?_, fun j ↦ ?_⟩⟩
  · have h65 : (6 / 5 : ℝ) ≤ (5 : ℝ) ^ lrsExponent 2 :=
      rpow_ge_of_pow_le (k := 10) (by norm_num) (by norm_num) (by decide)
        (by norm_num [lrsExponent])
    have hw : ‖(25 : ℂ) / 36‖ ≤ 1 := by norm_num
    simpa [groundSatake23] using
      norm_const_mul_pow_le (c := 6 / 5) (w := (25 : ℂ) / 36) (by norm_num) h65 hw (i : ℕ)
  · have h54 : (5 / 4 : ℝ) ≤ (5 : ℝ) ^ lrsExponent 3 :=
      rpow_ge_of_pow_le (k := 5) (by norm_num) (by norm_num) (by decide)
        (by norm_num [lrsExponent])
    have hw : ‖I * (3 : ℂ) / 4‖ ≤ 1 := by
      rw [norm_div, norm_mul, norm_I]
      norm_num
    simpa [groundSatake23] using
      norm_const_mul_pow_le (c := 5 / 4) (w := I * (3 : ℂ) / 4) (by norm_num) h54 hw (j : ℕ)
/-- Explicit Satake spectral bounds witness for `groundSatake23`. -/
theorem hasSatakeBounds_ground23 : HasSatakeBounds groundSatake23 :=
  isCuspidalSatake_ground23.2.2.2
/-- Molteni's Cauchy–Schwarz Euler majorant instantiated on `groundSatake23` at `s = 2 + i`. -/
theorem localEuler_ground23_bound :
    ‖localEulerFactor groundSatake23 (2 + I)‖ ^ 2 ≤
      ‖localEulerFactor (leftSelfSatake groundSatake23) 2‖ *
        ‖localEulerFactor (rightSelfSatake groundSatake23) 2‖ := by
  have hs : 1 ≤ (2 + I : ℂ).re := by norm_num
  have hre : ((2 + I : ℂ).re : ℂ) = 2 := by norm_num
  simpa [hre] using norm_localEuler_sq_le_self isCuspidalSatake_ground23 hs
/-- `groundSatake34` violates Ramanujan (`|α_0| = 3 / 2 > 1`) with distinct norm and exponents. -/
theorem nonRamanujan_groundSatake34 :
    1 < ‖groundSatake34.leftSatake 0‖ ∧
      groundSatake23.normBase ≠ groundSatake34.normBase ∧
      groundSatake34.leftTheta ≠ groundSatake34.rightTheta := by
  refine ⟨?_, by norm_num [groundSatake23, groundSatake34],
    by norm_num [groundSatake34, lrsExponent]⟩
  simp only [groundSatake34, Fin.val_zero, pow_zero, mul_one]
  norm_num
/-- `groundSatake34` is a valid cuspidal local Satake pair (`IsCuspidalSatakePair`). -/
theorem isCuspidalSatake_ground34 : IsCuspidalSatakePair groundSatake34 := by
  have h32 : (3 / 2 : ℝ) ≤ (11 : ℝ) ^ lrsExponent 3 :=
    rpow_ge_of_pow_le (k := 5) (by norm_num) (by norm_num) (by decide)
      (by norm_num [lrsExponent])
  refine ⟨by norm_num [groundSatake34], hasSubhalfTheta_lrsExponent (by decide),
    hasSubhalfTheta_lrsExponent (by decide), ⟨fun i ↦ ?_, fun j ↦ ?_⟩⟩
  · have hw : ‖I * (2 : ℂ) / 3‖ ≤ 1 := by
      rw [norm_div, norm_mul, norm_I]
      norm_num
    simpa [groundSatake34] using
      norm_const_mul_pow_le (c := 3 / 2) (w := I * (2 : ℂ) / 3) (by norm_num) h32 hw (i : ℕ)
  · have h43 : (4 / 3 : ℝ) ≤ (11 : ℝ) ^ lrsExponent 4 :=
      (by norm_num : (4 / 3 : ℝ) ≤ 3 / 2).trans
        (h32.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (lrsExponent_mono (by decide))))
    have hw : ‖I * (3 : ℂ) / 5‖ ≤ 1 := by
      rw [norm_div, norm_mul, norm_I]
      norm_num
    simpa [groundSatake34] using
      norm_const_mul_pow_le (c := 4 / 3) (w := I * (3 : ℂ) / 5) (by norm_num) h43 hw (j : ℕ)
/-- Molteni's Cauchy–Schwarz Euler majorant instantiated on `groundSatake34` at `s = 3 + 2i`. -/
theorem localEuler_ground34_bound :
    ‖localEulerFactor groundSatake34 (3 + 2 * I)‖ ^ 2 ≤
      ‖localEulerFactor (leftSelfSatake groundSatake34) 3‖ *
        ‖localEulerFactor (rightSelfSatake groundSatake34) 3‖ := by
  have hs : 1 ≤ (3 + 2 * I : ℂ).re := by norm_num
  have hre : ((3 + 2 * I : ℂ).re : ℂ) = 3 := by norm_num
  simpa [hre] using norm_localEuler_sq_le_self isCuspidalSatake_ground34 hs
/-- Closed rank-`(2, 3)` holomorphic (`δ = 0`, `C = 5`) Rankin–Selberg realization over `ℚ`. -/
noncomputable def groundRankin23 : RankinSelbergPair ℚ 2 3 where
  conductor := 5
  poleOrder := 0
  leadingAtOne := (3 + I)⁻¹
  lFunc := fun s ↦ (s + 2 + I)⁻¹
  dualLFunc := fun s ↦ (s + 2 - I)⁻¹
  archShift := fun v i j ↦
    ((v ((i : ℕ) + 2 : ℚ) / 10 : ℝ) : ℂ) + (((((j : ℕ) : ℝ) + 1) / 10 : ℝ) : ℂ) * I
/-- Closed rank-`(3, 4)` polar (`δ = 1`, `C = 11`) Rankin–Selberg realization over `ℚ`. -/
noncomputable def groundRankin34 : RankinSelbergPair ℚ 3 4 where
  conductor := 11
  poleOrder := 1
  leadingAtOne := (4 + I)⁻¹
  lFunc := fun s ↦ (s - 1)⁻¹ * (s + 3 + I)⁻¹
  dualLFunc := fun s ↦ (s - 1)⁻¹ * (s + 3 - I)⁻¹
  archShift := fun v i j ↦
    ((v ((i : ℕ) + 3 : ℚ) / 11 : ℝ) : ℂ) + ((2 * (((j : ℕ) : ℝ) + 1) / 11 : ℝ) : ℂ) * I
private lemma inv_dual_shift_lower {c : ℝ} (hc1 : 1 ≤ c) (hc5 : c ≤ 5) (t : ℝ) :
    (3 * (3 + |t|))⁻¹ ≤ ‖(((c : ℝ) : ℂ) - (t : ℂ) * I - I)⁻¹‖ := by
  rw [norm_inv]
  have hz_pos : 0 < ‖(((c : ℝ) : ℂ) - (t : ℂ) * I - I)‖ := by
    have hre : c ≤ (((c : ℝ) : ℂ) - (t : ℂ) * I - I).re := by simp
    exact lt_of_lt_of_le (zero_lt_one.trans_le hc1)
      ((hre.trans (le_abs_self _)).trans (Complex.abs_re_le_norm _))
  refine inv_anti₀ hz_pos ?_
  have htri : ‖(((c : ℝ) : ℂ) - (t : ℂ) * I - I)‖ ≤ c + |t| + 1 := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_I]
    refine (add_le_add_left (norm_sub_le _ _) 1).trans_eq ?_
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith), norm_mul,
      Complex.norm_real, Real.norm_eq_abs, norm_I, mul_one]
  linarith [abs_nonneg t]
private lemma shifted_inv_norm_le_one {a : ℝ} (ha : 2 ≤ a) {s : ℂ} (hs : -1 / 2 ≤ s.re) :
    ‖(s + ((a : ℝ) : ℂ) + I)⁻¹‖ ≤ 1 := by
  rw [norm_inv]
  have hre : (1 : ℝ) ≤ (s + ((a : ℝ) : ℂ) + I).re := by
    simp only [Complex.add_re, Complex.ofReal_re, Complex.I_re, add_zero]
    linarith
  exact inv_le_one_of_one_le₀ ((hre.trans (le_abs_self _)).trans (Complex.abs_re_le_norm _))
private lemma fe_dominates_three_add_abs {d : ℕ} (hd : 2 ≤ d) {C η : ℝ}
    (hC : 1 ≤ C) (hη : 0 < η) (t : ℝ) : 3 + |t| ≤ (C * (3 + |t|) ^ d) ^ (1 / 2 + η) := by
  have ht1 : (1 : ℝ) ≤ 3 + |t| := by linarith [abs_nonneg t]
  have hpow : (3 + |t|) ^ 2 ≤ C * (3 + |t|) ^ d := by
    simpa using mul_le_mul hC (pow_le_pow_right₀ ht1 hd) (by positivity) (by linarith)
  have hsq : 3 + |t| = ((3 + |t|) ^ 2) ^ (1 / 2 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num
  have hbase1 : (1 : ℝ) ≤ C * (3 + |t|) ^ d :=
    one_le_mul_of_one_le_of_one_le hC (one_le_pow₀ ht1)
  exact (hsq.trans_le (Real.rpow_le_rpow (by positivity) hpow (by norm_num))).trans
    (Real.rpow_le_rpow_of_exponent_le hbase1 (by linarith))
private lemma shifted_fe_edge_step {d : ℕ} (hd : 2 ≤ d) {a C η : ℝ}
    (ha2 : 2 ≤ a) (ha3 : a ≤ 3) (hC : 1 ≤ C) (hη0 : 0 < η) (hη1 : η ≤ 3 / 8) (t : ℝ) :
    ‖(((((-η : ℝ) : ℂ) + (t : ℂ) * I) + ((a : ℝ) : ℂ) + I))⁻¹‖ ≤
      3 * (C * (3 + |t|) ^ d) ^ (1 / 2 + η) *
        ‖((((1 + η : ℝ) : ℂ) - (t : ℂ) * I + ((a : ℝ) : ℂ) - I))⁻¹‖ := by
  have hre_ge : -1 / 2 ≤ (((-η : ℝ) : ℂ) + (t : ℂ) * I).re := by
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, mul_one, sub_zero]
    linarith
  have hnorm_l := shifted_inv_norm_le_one ha2 hre_ge
  have hdual_eq : (((1 + η : ℝ) : ℂ) - (t : ℂ) * I + ((a : ℝ) : ℂ) - I) =
      (((1 + a + η : ℝ) : ℂ) - (t : ℂ) * I - I) := by
    push_cast
    ring
  rw [hdual_eq]
  have hdual_low := inv_dual_shift_lower (c := 1 + a + η) (by linarith) (by linarith) t
  have hbase_ge := fe_dominates_three_add_abs hd hC hη0 t
  have hmul : 3 * (3 + |t|) * (3 * (3 + |t|))⁻¹ = 1 := mul_inv_cancel₀ (by positivity)
  refine hnorm_l.trans ?_
  nth_rw 1 [← hmul]
  exact mul_le_mul (mul_le_mul_of_nonneg_left hbase_ge (by norm_num))
    hdual_low (by positivity) (by positivity)
private lemma arch_pair_bound {x y C : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hsum : x + y ≤ C) :
    -1 / 2 < (((x : ℝ) : ℂ) + ((y : ℝ) : ℂ) * I).re ∧
      ‖((x : ℝ) : ℂ) + ((y : ℝ) : ℂ) * I‖ ≤ C := by
  refine ⟨?_, ?_⟩
  · simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero]
    linarith
  · refine (norm_add_le _ _).trans ?_
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hx, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg hy, norm_I, mul_one]
    exact hsum
private lemma hasStripAndEdge_of_rational {m n : ℕ} {R : RankinSelbergPair ℚ m n} {a : ℝ}
    (hd : 2 ≤ m * n * 1) (hC : 1 ≤ R.conductor) (ha2 : 2 ≤ a) (ha3 : a ≤ 3)
    (hl : R.lFunc = fun s ↦ ((s - 1) ^ R.poleOrder)⁻¹ * (s + ((a : ℝ) : ℂ) + I)⁻¹)
    (hdl : R.dualLFunc = fun s ↦ ((s - 1) ^ R.poleOrder)⁻¹ * (s + ((a : ℝ) : ℂ) - I)⁻¹)
    (hlead : R.leadingAtOne = (1 + ((a : ℝ) : ℂ) + I)⁻¹) :
    HasStripContinuation R ∧ HasEdgeShiftBounds R := by
  have hpunc_prod : ∀ s : ℂ, s ≠ 1 →
      (s - 1) ^ R.poleOrder * R.lFunc s = (s + ((a : ℝ) : ℂ) + I)⁻¹ := fun s hs ↦ by
    rw [hl]
    exact mul_inv_cancel_left₀ (pow_ne_zero _ (sub_ne_zero.mpr hs)) _
  have hpunc_dual : ∀ s : ℂ, s ≠ 1 →
      (s - 1) ^ R.poleOrder * R.dualLFunc s = (s + ((a : ℝ) : ℂ) - I)⁻¹ := fun s hs ↦ by
    rw [hdl]
    exact mul_inv_cancel_left₀ (pow_ne_zero _ (sub_ne_zero.mpr hs)) _
  have hne_add : ∀ (x y : ℝ), x ≠ 1 → ((x : ℝ) : ℂ) + (y : ℂ) * I ≠ 1 := fun x y hx heq ↦
    hx (by simpa using congr_arg Complex.re heq)
  have hne_sub : ∀ (x y : ℝ), x ≠ 1 → ((x : ℝ) : ℂ) - (y : ℂ) * I ≠ 1 := fun x y hx heq ↦
    hx (by simpa using congr_arg Complex.re heq)
  refine ⟨⟨?_, ?_, fun hp ↦ ?_, 1, zero_lt_one, 0, le_rfl, fun s hs_lo _ hs1 ↦ ?_⟩,
    ⟨fun s _ ↦ ?_, fun η hη0 hη1 ↦ ⟨1, zero_lt_one, 3, by norm_num, fun t ↦ ?_, fun t ↦ ?_⟩⟩⟩
  · rw [hl]
    refine DifferentiableOn.mul
      (DifferentiableOn.inv ((differentiableOn_id.sub (differentiableOn_const 1)).pow _)
        fun z hz ↦ pow_ne_zero _ (sub_ne_zero.mpr hz.2))
      (DifferentiableOn.inv ((differentiableOn_id.add (differentiableOn_const _)).add
        (differentiableOn_const I)) fun z hz hzero ↦ ?_)
    have hre : (z + ((a : ℝ) : ℂ) + I).re = 0 := by rw [hzero, Complex.zero_re]
    simp only [Set.mem_sdiff, Set.mem_ofPred_eq, Complex.add_re, Complex.ofReal_re,
      Complex.I_re, add_zero] at hz hre
    linarith [hz.1]
  · rw [hlead]
    have hcont : ContinuousAt (fun s : ℂ ↦ (s + ((a : ℝ) : ℂ) + I)⁻¹) 1 := by
      refine ContinuousAt.inv₀ (by fun_prop) fun hzero ↦ ?_
      have hre := congr_arg Complex.re hzero
      simp only [Complex.add_re, Complex.one_re, Complex.ofReal_re, Complex.I_re, add_zero,
        Complex.zero_re] at hre
      linarith
    refine (hcont.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact (hpunc_prod s hs).symm
  · simp [hl, hlead, hp]
  · rw [hpunc_prod s hs1, Real.rpow_zero]
    exact (shifted_inv_norm_le_one ha2 hs_lo.le).trans
      (by linarith [Real.one_le_exp (zero_le_one (α := ℝ))])
  · rw [hl, hdl]
    simp only [map_mul, map_inv₀, map_pow, map_sub, map_one, map_add, Complex.conj_ofReal,
      Complex.conj_I, Complex.conj_conj]
    ring
  · rw [hpunc_prod _ (hne_add (1 + η) t (by linarith))]
    have hre : -1 / 2 ≤ (((1 + η : ℝ) : ℂ) + (t : ℂ) * I).re := by
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
        Complex.ofReal_im, Complex.I_im, mul_one, sub_zero]
      linarith
    exact shifted_inv_norm_le_one ha2 hre
  · rw [hpunc_prod _ (hne_add (-η) t (by linarith)),
      hpunc_dual _ (hne_sub (1 + η) t (by linarith)), Module.finrank_self ℚ]
    simpa using shifted_fe_edge_step hd ha2 ha3 hC hη0 hη1 t
/-- `groundRankin23` satisfies all axioms of `IsCuspidalRankinPair`. -/
theorem isCuspidalRankin_ground23 : IsCuspidalRankinPair groundRankin23 := by
  refine ⟨⟨by decide, by decide, by norm_num [groundRankin23], by decide⟩, ?_,
    hasStripAndEdge_of_rational (a := 2) (by decide) (by norm_num [groundRankin23])
      (by norm_num) (by norm_num) (funext fun s ↦ by simp [groundRankin23])
      (funext fun s ↦ by simp [groundRankin23])
      (by norm_num [groundRankin23])⟩
  intro v i j
  simp only [groundRankin23, Rat.infinitePlace_apply]
  have hi : ((i : ℕ) : ℝ) ≤ 1 := by exact_mod_cast Nat.lt_succ_iff.mp i.isLt
  have hj : ((j : ℕ) : ℝ) ≤ 2 := by exact_mod_cast Nat.lt_succ_iff.mp j.isLt
  rw [abs_of_nonneg (by positivity : (0 : ℚ) ≤ (i : ℕ) + 2)]
  refine arch_pair_bound (by positivity) (by positivity) ?_
  push_cast
  linarith
/-- Explicit archimedean spectral bounds witness for `groundRankin23`. -/
theorem hasArchBounds_ground23 : HasArchBounds groundRankin23 :=
  isCuspidalRankin_ground23.2.1
/-- Explicit strip continuation witness for `groundRankin23`. -/
theorem hasStripContinuation_ground23 : HasStripContinuation groundRankin23 :=
  isCuspidalRankin_ground23.2.2.1
/-- Explicit functional-equation edge-shift bounds witness for `groundRankin23`. -/
theorem hasEdgeShiftBounds_ground23 : HasEdgeShiftBounds groundRankin23 :=
  isCuspidalRankin_ground23.2.2.2
/-- `groundRankin34` satisfies all axioms of `IsCuspidalRankinPair`. -/
theorem isCuspidalRankin_ground34 : IsCuspidalRankinPair groundRankin34 := by
  refine ⟨⟨by decide, by decide, by norm_num [groundRankin34], by decide⟩, ?_,
    hasStripAndEdge_of_rational (a := 3) (by decide) (by norm_num [groundRankin34])
      (by norm_num) (by norm_num) (funext fun s ↦ by simp [groundRankin34])
      (funext fun s ↦ by simp [groundRankin34])
      (by norm_num [groundRankin34])⟩
  intro v i j
  simp only [groundRankin34, Rat.infinitePlace_apply]
  have hi : ((i : ℕ) : ℝ) ≤ 2 := by exact_mod_cast Nat.lt_succ_iff.mp i.isLt
  have hj : ((j : ℕ) : ℝ) ≤ 3 := by exact_mod_cast Nat.lt_succ_iff.mp j.isLt
  rw [abs_of_nonneg (by positivity : (0 : ℚ) ≤ (i : ℕ) + 3)]
  refine arch_pair_bound (by positivity) (by positivity) ?_
  push_cast
  linarith
/-- Non-degeneracy and distinctness across all fields of `groundRankin23` and `groundRankin34`. -/
theorem groundRankin_distinct :
    (groundRankin23.conductor ≠ groundRankin34.conductor ∧
      groundRankin23.poleOrder ≠ groundRankin34.poleOrder ∧
      groundRankin23.leadingAtOne ≠ groundRankin34.leadingAtOne) ∧
    (groundRankin23.lFunc 0 ≠ groundRankin23.dualLFunc 0 ∧
      groundRankin34.lFunc 0 ≠ groundRankin34.dualLFunc 0) ∧
    (groundRankin23.archShift Rat.infinitePlace 0 0 ≠
      groundRankin23.archShift Rat.infinitePlace 1 2 ∧
      groundRankin34.archShift Rat.infinitePlace 0 0 ≠
        groundRankin34.archShift Rat.infinitePlace 2 3) := by
  refine ⟨⟨by simp [groundRankin23, groundRankin34], by decide, fun heq ↦ ?_⟩,
    ⟨fun heq ↦ ?_, fun heq ↦ ?_⟩, ⟨fun heq ↦ ?_, fun heq ↦ ?_⟩⟩
  · have hre := congr_arg Complex.re (inv_inj.mp heq)
    norm_num [groundRankin23, groundRankin34] at hre
  · have him := congr_arg Complex.im (inv_inj.mp heq)
    norm_num [groundRankin23] at him
  · simp only [groundRankin34, zero_sub, zero_add, inv_neg, inv_one, neg_one_mul] at heq
    have him := congr_arg Complex.im (inv_inj.mp (neg_inj.mp heq))
    norm_num at him
  · have hre := congr_arg Complex.re heq
    norm_num [groundRankin23, Rat.infinitePlace_apply] at hre
  · have hre := congr_arg Complex.re heq
    norm_num [groundRankin34, Rat.infinitePlace_apply] at hre
/-- Closed central-line (`σ = 1/2`, `ε = 1/4`) convexity specialization for `groundRankin23`. -/
theorem convexity_groundRankin23 :
    ∃ c > 0, ∀ t : ℝ,
      ‖groundRankin23.lFunc (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * I)‖ ≤
        c * (5 : ℝ) ^ (1 / 2 : ℝ) * (3 + |t|) ^ (3 : ℝ) := by
  obtain ⟨c, hc, hbd⟩ := rankin_central_convexity isCuspidalRankin_ground23
    (by norm_num : (0 : ℝ) < 1 / 4)
  refine ⟨c, hc, fun t ↦ ?_⟩
  have h1 := hbd t
  have hpole : groundRankin23.poleOrder = 0 := rfl
  have hcond : groundRankin23.conductor = 5 := rfl
  rw [hpole, pow_zero, one_mul, hcond, Module.finrank_self ℚ] at h1
  have hexp1 : (1 / 4 + 1 / 4 : ℝ) = 1 / 2 := by norm_num
  have hexp2 : (((2 : ℕ) : ℝ) * (3 : ℕ) * (1 : ℕ) * (1 / 2 : ℝ)) = 3 := by norm_num
  rwa [hexp1, hexp2] at h1
/-- Closed punctured critical-strip (`ε = 1/4`) convexity specialization for `groundRankin34`. -/
theorem convexity_groundRankin34 :
    ∃ c > 0, ∀ s : ℂ, 0 ≤ s.re → s.re ≤ 1 → s ≠ 1 →
      ‖(s - 1) ^ groundRankin34.poleOrder * groundRankin34.lFunc s‖ ≤
        c * ((11 : ℝ) * (3 + |s.im|) ^ 12) ^ ((1 - s.re) / 2 + 1 / 4) := by
  obtain ⟨c, hc, hbd⟩ := rankin_selberg_convexity isCuspidalRankin_ground34
    (by norm_num : (0 : ℝ) < 1 / 4)
  refine ⟨c, hc, fun s hs0 hs1 hne ↦ ?_⟩
  simpa [groundRankin34, Module.finrank_self ℚ] using hbd s hs0 hs1 (fun _ ↦ hne)

end GroundProducers

end LFunctions.PhragmenRankinBound
